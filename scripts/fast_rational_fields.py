"""Bounded-size exact rational intervals for residual-field certificates.

Series operations round outward to 112 binary fractional bits at each step.
This controls denominator growth without introducing floating-point decisions.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm
from residual_certificate import I

BITS=112
def rnd(x):return x.rounded(BITS)

@lru_cache(maxsize=1)
def _power_coefficients(cs):
    """Convert -2 sum c_k U_k to monomials once per trial at scale 2**40."""
    assert cs
    out=[0]*len(cs)
    prev,cur=[],[1]
    for c in cs:
        scaled=c*(1<<40)
        assert scaled.denominator==1
        for j,v in enumerate(cur):
            out[j]-=2*scaled.numerator*v
        # U_{k+1}(x) = 2x U_k(x) - U_{k-1}(x)
        nxt=[0]+[2*v for v in cur]
        for j,v in enumerate(prev):
            nxt[j]-=v
        prev,cur=cur,nxt
    return tuple(out)

def derivative_poly(center,cs):
    """Return exact coefficients at center + y using a shifted Horner step.

    After j steps, term i has implicit denominator 2**40 * b**(j-i).
    Multiplication by a/b + y aligns both contributions to the new term,
    leaving only the constant term to rescale.
    """
    a,b=center.numerator,center.denominator
    coeffs=_power_coefficients(tuple(cs))
    row=[coeffs[-1]]
    powers=[1]
    for c in reversed(coeffs[:-1]):
        powers.append(powers[-1]*b)
        row=[c*powers[-1]+a*row[0]]+[u+a*v for u,v in zip(row,row[1:])]+[row[-1]]
    return [Q(v,d<<40) for v,d in zip(row,reversed(powers))]

def _series(x,n,alternating):
    """Enclose the first n odd powers and return the first omitted power.

    Both series use nonnegative x. Store endpoints in units of 2**-BITS.
    Since the running sum is already on this grid, rounding after adding
    p/d is equivalent to rounding p/d before adding. For negative terms
    subtract the upper bound from the lower sum and vice versa.
    """
    assert x>=0 and n>=0
    scale=1<<BITS
    a=x.numerator*scale
    lo=a//x.denominator
    hi=-(-a//x.denominator)
    square_lo=lo*lo>>BITS
    square_hi=-(-hi*hi>>BITS)
    lower=upper=0
    for k in range(n):
        d=2*k+1
        if alternating and k%2:
            lower+=-hi//d
            upper-=lo//d
        else:
            lower+=lo//d
            upper-=-hi//d
        lo=lo*square_lo>>BITS
        hi=-(-hi*square_hi>>BITS)
    return I(Q(lower,scale),Q(upper,scale)),Q(hi,scale),Q(square_hi,scale)

def log_core(y,n=32):
    assert 1<=y<=2
    s,power,square=_series(Q(y-1,y+1),n,False)
    assert square<1
    tail=2*power/((2*n+1)*(1-square))
    return (2*s+I(Q(0),tail)).rounded()

def _scale(k,v):
    """A point multiplier only needs two products."""
    if k<0:return I(k*v.hi,k*v.lo)
    return I(k*v.lo,k*v.hi)

LOG2=log_core(Q(2))
def log_q(x):
    assert x>0
    # Reduce to [1,2] in one shift. Keep the old convention of using
    # 2 (not 1) for exact powers of two above 1.
    a,b=x.numerator,x.denominator
    k=a.bit_length()-b.bit_length()
    if k>=0:b<<=k
    else:a<<=-k
    if a<b or (a==b and k>0):
        a*=2
        k-=1
    return log_core(Q(a,b))+_scale(k,LOG2)

def atan_small(x,n=48):
    assert abs(x)<=Q(1,2)
    if x<0:return -atan_small(-x,n)
    s,power,_=_series(x,n,True)
    e=power/(2*n+1)
    return (s+(I(Q(0),e) if n%2==0 else I(-e,Q(0)))).rounded()

# log_core and atan_small already return dyadic endpoints on the output
# grid. Adding and subtracting such intervals needs no further rounding.
PI4=_scale(4,atan_small(Q(1,5)))-atan_small(Q(1,239))
PI2=_scale(2,PI4)
PI=_scale(4,PI4)
def atan_q(x):
    if x<0:return -atan_q(-x)
    if x<=Q(1,2):return atan_small(x)
    if x>2:return PI2-atan_q(Q(1,x))
    return PI4+atan_small(Q(x-1,x+1))

def argument_q(ar,ai):
    assert ar!=0 or ai!=0
    if ar>0:return atan_q(Q(ai,ar))
    if ar<0:return (PI if ai>=0 else -PI)+atan_q(Q(ai,ar))
    return PI2 if ai>0 else -PI2

@lru_cache(maxsize=1)
def _weights(cs):
    """Put the rational coefficients c_k/k over a common denominator."""
    terms=[Q(c,k) for k,c in enumerate(cs,1)]
    d=lcm(*(c.denominator for c in terms))
    return d,tuple(c.numerator*(d//c.denominator) for c in terms)

def _finite(x,cs):
    # At step k the Chebyshev term is b**k T_k(a/b), and the sum has
    # denominator d*b**k. Reduce the fraction only once.
    d,weights=_weights(tuple(cs))
    a,b=x.numerator,x.denominator
    prev,cur=1,a
    total=0
    for w in weights:
        total=total*b+w*cur
        prev,cur=cur,2*a*cur-b*b*prev
    return Q(total,d*b**len(cs))

def value(x,cs,tails):
    v=_scale(-Q(53,58),log_q(1+x*x))
    for zr,zi,rr,ri in tails:
        ar=1+zr*zr-zi*zi-2*x*zr;ai=2*zr*zi-2*x*zi
        v+=_scale(Q(rr,2),log_q(ar*ar+ai*ai))-_scale(ri,argument_q(ar,ai))
    # The finite part often has thousands of bits in its denominator.
    return (v-2*_finite(x,cs)).rounded()

def _horner(y,poly):
    if y.lo!=-y.hi:
        v=I.point(0)
        for c in reversed(poly):v=rnd(v*y+c)
        return v
    # On [-h,h], multiplying any interval by y gives [-r,r] with
    # r = h * max(|lo|,|hi|). Form c ± r over a common denominator
    # and round outwards without reducing thousand-bit fractions.
    h=y.hi
    lo=hi=0
    for c in reversed(poly):
        radius=max(-lo,hi)*h.numerator*c.denominator
        mid=(c.numerator<<BITS)*h.denominator
        den=c.denominator*h.denominator
        lo=(mid-radius)//den
        hi=-((-mid-radius)//den)
    return I(Q(lo,1<<BITS),Q(hi,1<<BITS))

@lru_cache(maxsize=128)
def _tail(zr,zi,rr,ri):
    """Coefficients independent of the support cell."""
    ar0=1+zr*zr-zi*zi;ar1=-2*zr;ai0=2*zr*zi;ai1=-2*zi
    pr=rr*zr-ri*zi;pi=rr*zi+ri*zr
    q2=ar1*ar1+ai1*ai1;q1=2*(ar0*ar1+ai0*ai1);q0=ar0*ar0+ai0*ai0
    vertex=Q(-q1,2*q2) if q2>0 else None
    # The two affine terms use independent interval bounds. Keep the
    # slopes split by sign, even when they cancel in exact arithmetic.
    constant=2*(pr*ar0+pi*ai0)
    a,b=2*pr*ar1,2*pi*ai1
    return constant,min(a,0)+min(b,0),max(a,0)+max(b,0),q2,q1,q0,vertex

def derivative(x,center,poly,tails):
    v=_horner(x-center,poly)
    v=rnd(v-Q(106,58)*x/(1+x.square()))
    for tail in tails:
        c,neg,pos,q2,q1,q0,vertex=_tail(*tail)
        num=I(c+neg*x.hi+pos*x.lo,c+neg*x.lo+pos*x.hi)
        f=lambda a:(q2*a+q1)*a+q0
        vals=[f(x.lo),f(x.hi)]
        if vertex is not None and x.lo<=vertex<=x.hi:vals.append(f(vertex))
        den=I(min(vals),max(vals));assert den.lo>0
        v=rnd(v-num/den)
    return v.rounded()
