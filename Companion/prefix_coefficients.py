"""Independent exact interval calculation of the linear forms in PrefixRate.
This checks coefficients, never evolves a finite-amplitude field or chooses
source strength, probe amplitude, or numerical Green values. Standalone,
outside the Lean trust boundary. For endpoint j, require n >= j - 1.
"""
from pathlib import Path
from math import isqrt
import re
import fourth_coefficients as f
from fourth_coefficients import (I, C, D, cache, t, S, lift, pair, expand, o,
                                 well, lap, functional, combine, lat, mirror, rat)

source = Path(f.__file__).with_name("SignedInputs.lean").read_text(encoding="utf8")
boxes = {k: I(int(a), int(b)) for k, a, b in
         re.findall(r'def (\w+) : R := .([-0-9]+),([-0-9]+).', source)}
A = C(boxes['arI'], boxes['aiI'])
B = C(boxes['brI'], boxes['biI'])
E = C(boxes['erI'], boxes['eiI'])
r, b, offset, db, dd = (boxes[k] for k in ('radI','bI','offI','dbI','ddI'))

# Polynomials in the odd kernel differences, modulo degree two.
# Apply the chain rule of AdvanceJet.lean. Remove radial terms only
# from the spring, using Jet.remove_radial away from the origin.
def first(g):
    return (B+E*g)*(b+db*g), A*(r-g), D(0), D(0)

def second(g, u):
    return ((B+E*g)*(B+E*g)-u)*(b+db*g), A*A*(r-g+u*(offset+dd*g)), D(u), D(0)

def compose(X, Y, area, radial, transverse):
    p,c,u,v = Y
    x,y,z,w = X
    m = well(p,c)
    d = 2-t*(p.sq()+c.sq())
    return (d*p-x, m*c-y-2*t*radial,
            m*u-z-2*t*(transverse+t*p.star()*area),
            d*v-w+2*t*t*c.star()*area)

@cache
def support(j):
    return pair if j == 2 else expand(support(j-1))

@cache
def bath(j, i):
    if j == 1: return first(lift(i))
    if j == 2: return second(lift(i), 0)
    return compose(bath(j-2,i),bath(j-1,i),D(0),D(0),D(0))

@cache
def form(j, i):
    if j == 1: return first(lift(i))
    if i not in support(j): return bath(j,i)
    if j == 2: return second(lift(i), 1)
    def excess(x):
        if x not in support(j-1): return D(0)
        return form(j-1,x)[1] - bath(j-1,x)[1]
    def transverse(x):
        return form(j-1,x)[2] if x in support(j-1) else D(0)
    return compose(form(j-2,i), form(j-1,i), lap(lambda x: wedge(j-1,x),i),
                   lap(excess,i), lap(transverse,i))

@cache
def wedge(j, i):
    if i not in support(j): return D(0)
    p,c,u,v = form(j,i)
    return u*p-c*v

def tick_factor(j):
    # Omit common positive calibration. At a=0 the detector reads |chi_2|.
    c = form(j,(1,0,0))[1].v
    m = (c.star()*c).x
    assert m.l > 0
    return I(isqrt(S*m.l), isqrt(S*m.h)+1)

def check(last):
    coefficients = {}
    clock = {}
    duration = I(0)
    assert 4 <= last <= 8
    for j in range(2,last+1):
        f_j = functional(support(j),lambda i:wedge(j,i))
        if j <= 4:
            baseline = (f.f2,f.f3,f.f4)[j-2]
            assert f_j.keys() == baseline.keys()
            for i,v in f_j.items():
                assert max(v.l,baseline[i].l)<=min(v.h,baseline[i].h)
        coefficients = combine(coefficients,f_j)
        tick = tick_factor(j)
        duration += tick
        if j == 2: first_column = f_j[o]
        clock = combine(clock,{i:tick*x for i,x in coefficients.items()})
        assert set(clock) == {i for i in support(j) if lat(i)<1}
        assert all(mirror(i) in support(j) for i in support(j))
        # Only the central column changes under the 9% comparison.
        margin = clock[o] - rat(9,100)*duration*first_column
        # Stronger sufficient test used by RadiusMargin.lean. Retain
        # the signs of the individual currents until after accumulation.
        displacement = coefficients[o] - 2*first_column
        adverse = sum(v.l < 0 for i,v in coefficients.items() if i != o)
        if j >= 4:
            assert displacement.l > 0 and adverse == 0
            assert margin.l > 0
            assert all(v.l >= 0 for v in clock.values())
        # At j=3 signs mix, so use the separate proved detector_ratio.
        if j == 3: assert any(v.h < 0 for v in clock.values())
        if j == 6: assert f_j[o].h < 0
        print("endpoint", j, "columns", len(clock), "home current", f_j[o],
              "home margin", margin, "home minus twice first", displacement,
              "other possible negative endpoints", adverse, "minimum scaled clock coefficient",
              min(x.l for x in clock.values()), flush=True)

if __name__ == '__main__':
    check(8)
