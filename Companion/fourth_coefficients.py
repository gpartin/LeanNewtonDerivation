"""Interval arithmetic on the source derivative of three closed current polynomials.

No finite field evolution or sampled source strengths. Coordinates are offsets
in the source derivative stencil. Linear coefficients multiply the normalized
odd Green difference. All rounding is outwards on an integer grid.
"""
from functools import cache
from itertools import product
from fractions import Fraction as F

S = 10**20
class I:
    def __init__(self,l,h=None):
        self.l,self.h = (l*S,l*S) if h is None else (l,h)
        assert self.l<=self.h
    def __neg__(x): return I(-x.h,-x.l)
    def __add__(x,y):
        if type(y)==int: y=I(y)
        if not isinstance(y,I): return NotImplemented
        return I(x.l+y.l,x.h+y.h)
    __radd__=__add__
    def __sub__(x,y): return x+-y
    def __rsub__(x,y): return -x+y
    def __mul__(x,y):
        if type(y)==int: y=I(y)
        if not isinstance(y,I): return NotImplemented
        a=(x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h)
        return I(min(a)//S,-(-max(a)//S))
    __rmul__=__mul__
    def __repr__(x): return '[%.8g, %.8g]'%(x.l/S,x.h/S)
def box(lo,hi):
    return I(F(lo)*S//1,-(-F(hi)*S//1))
def rat(n,d):return I(n*S//d,-(-n*S//d))
class C:
    def __init__(self,x,y=0): self.x,self.y=x+I(0),y+I(0)
    def __neg__(x):return C(-x.x,-x.y)
    def __add__(x,y):
        if isinstance(y,(int,I)):y=C(y)
        if not isinstance(y,C): return NotImplemented
        return C(x.x+y.x,x.y+y.y)
    __radd__=__add__
    def __sub__(x,y):return x+-y
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):
        if isinstance(y,(int,I)):y=C(y)
        if not isinstance(y,C): return NotImplemented
        return C(x.x*y.x-x.y*y.y,x.x*y.y+x.y*y.x)
    __rmul__=__mul__
    def star(x):return C(x.x,-x.y)
    def __repr__(x):return str(x.x)+' + i'+str(x.y)
def lat(i):return i[1]-i[2]
def mirror(i):return i[0],i[2]+1,i[1]-1
def lift(i):
    if lat(i)==1:return D(0)
    return D(0,{i:C(1)} if lat(i)<1 else {mirror(i):C(-1)})
class D:
    """Constant and linear terms only, in independent reflected variables."""
    def __init__(self,v,c=None):
        self.v,self.c=v+C(0),c or {}
    def __neg__(x):return D(-x.v,{i:-u for i,u in x.c.items()})
    def __add__(x,y):
        if not isinstance(y,D): y=D(y)
        c=x.c.copy()
        for i,u in y.c.items():c[i]=c.get(i,0)+u
        return D(x.v+y.v,c)
    __radd__=__add__
    def __sub__(x,y):return x+-y
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):
        if not isinstance(y,D):y=D(y)
        c={i:u*y.v for i,u in x.c.items()}
        for i,u in y.c.items():c[i]=c.get(i,0)+u*x.v
        return D(x.v*y.v,c)
    __rmul__=__mul__
    def star(x):return D(x.v.star(),{i:u.star() for i,u in x.c.items()})
    def sq(x):
        z=x.star()*x
        return D(z.v.x,{i:C(u.x) for i,u in z.c.items()})
    def fifth(x):
        a=x*x
        return a*a*x
o=(0,0,0)
pair={o,mirror(o)}
dirs={d:3-sum(map(abs,d)) for d in product((-1,0,1),repeat=3) if 1<=sum(map(abs,d))<=2}
def nbr(i):
    for d,w in dirs.items():yield tuple(x+y for x,y in zip(i,d)),w
def expand(p):return p|{j for i in p for j,w in nbr(i)}
one=expand(pair)
two=expand(one)
t=rat(1,361)
h=rat(3,19**8)
A=C(box('.9232001','.9232002'),box('.3843195','.3843196'))
B=C(box('.5962910','.5962911'),box('.8027683','.8027684'))
E=C(box('.0306507','.0306508'),box('-.0227673','-.0227671'))
r=box('15.130465','15.130467')
b=box('7.908657','7.908658')
offset=box('8.63477','8.63478')
db=box('.514061','.514063')
dd=box('1.448','1.449')
@cache
def second(i):
    u=int(i in pair)
    g=lift(i)
    return ((B+E*g)*(B+E*g)-u)*(b+db*g), A*A*(r-g+u*(offset+dd*g)), D(u), D(0)
@cache
def area2(i):
    return second(i)[0] if i in pair else D(0)
@cache
def extra2(i):
    return A*A*(offset+dd*lift(i)) if i in pair else D(0)
def lap(f,i):return 24*f(i)-sum(w*f(j) for j,w in nbr(i))
def well(p,c):return 2-t*(p.sq()+h*(c.sq()-361).fifth())
@cache
def third(i):
    p,c,u,_=second(i)
    g=lift(i)
    f=lap(area2,i)
    m=well(p,c)
    return ((2-t*(p.sq()+c.sq()))*p-(B+E*g)*(b+db*g),
            m*c-A*(r-g)-2*t*lap(extra2,i),
            m*u-2*t*(24*u-sum(w for j,w in nbr(i) if j in pair)+t*p.star()*f),
            2*t*t*c.star()*f)
@cache
def extra3(i):
    if i not in one:return D(0)
    g=lift(i)
    p=(B+E*g)*(B+E*g)*(b+db*g)
    c=A*A*(r-g)
    return third(i)[1]-(well(p,c)*c-A*(r-g))
@cache
def transverse3(i):return third(i)[2] if i in one else D(0)
@cache
def area3(i):
    if i not in one:return D(0)
    p,c,u,v=third(i)
    return u*p-c*v
@cache
def area4(i):
    if i not in two:return D(0)
    p,c,u,v=third(i)
    x,y,z,_=second(i)
    f=lap(area3,i)
    m=well(p,c)
    p4=(2-t*(p.sq()+c.sq()))*p-x
    c4=m*c-y-2*t*lap(extra3,i)
    u4=m*u-z-2*t*(lap(transverse3,i)+t*p.star()*f)
    v4=(2-t*(p.sq()+c.sq()))*v+2*t*t*c.star()*f
    return u4*p4-c4*v4
def functional(support,area):
    out={}
    for i in support:
        y=sum(w*(lat(j)-lat(i))*area(j).v for j,w in nbr(i) if j in support)
        for k,x in area(i).c.items():
            out[k]=out.get(k,I(0))+(x.star()*y).y
    return out
f2=functional(pair,area2)
f3=functional(one,area3)
f4=functional(two,area4)
def combine(*rows):
    return {i:sum(row.get(i,I(0)) for row in rows) for i in set().union(*rows)}
net=combine(f2,f3,f4)

# Compare the four-layer displacement with twice the initial excursion.
# All terms are coefficients of 722 times the source slope at z = 0.

def directed_check(support, area, column):
    # Repeat the projection in the fully directed form. Product rule at
    # both endpoints gives twice the folded result on the odd input.
    test={}
    for i in support:
        assert mirror(i) in support
        for j,w in nbr(i):
            if j not in support:
                assert area(j).v.x.l==area(j).v.x.h==area(j).v.y.l==area(j).v.y.h==0
                assert not area(j).c
                continue
            for k,v in (area(i).star()*area(j)).c.items():
                test[k]=test.get(k,I(0))+w*(lat(j)-lat(i))*v.y
    for i in set(test)|set(column):
        lhs,rhs=test.get(i,I(0)),2*column.get(i,I(0))
        assert max(lhs.l,rhs.l)<=min(lhs.h,rhs.h)
    return test

def check_shell():
    # Constant coefficient of the excess increment after removing
    # the common positive factor 2*a^2/(19*361). At layer two the
    # excess is confined to the pair. Include both later increments.
    def deposit(i,area):
        return sum(w*(area(i).v.star()*area(j).v).y for j,w in nbr(i))
    for shell in [one-pair,two-one]:
        lo=min((deposit(i,area3)+deposit(i,area4)).l for i in shell)
        assert lo>0
        print('Shell size and minimum lower endpoint scaled by 10^20:',len(shell),lo)

def check():
    assert (len(dirs),sum(dirs.values()),len(one),len(two))==(18,24,30,126)
    assert set(net)=={i for i in two if lat(i)<1}
    assert len(net)==55
    assert all(mirror(mirror(i))==i and mirror(i) in two for i in two)
    assert set(f2)=={o} and 24*S<f2[o].l and f2[o].h<25*S
    assert 69*S<net[o].l and net[o].h<72*S
    assert all(v.l>0 for v in net.values())
    # Direct coefficient comparison does not require estimating any Green value.
    for i,v in net.items():
        assert v.l>2*f2.get(i,I(0)).h
    print("C19 derivative stencil:",len(two),"sites,",len(net),"independent gaps")
    print("Home coefficients for the three currents:",f2[o],f3[o],f4[o])
    print("Cumulative home coefficient:",net[o])
    print("Smallest lower endpoint scaled by 10^20:",min(v.l for v in net.values()))
    print("All 55 coefficients strictly positive after subtracting twice the first excursion.")


def rows():
    def literal(n):return str(n) if n>=0 else '('+str(n)+')'
    def row(i):
        values=list(i)
        for table in (f2, f3, f4):
            v=table.get(i,I(0))
            values.extend([v.l,v.h])
        return '    <'+','.join(map(literal,values))+'>'
    return ',\n'.join(row(i) for i in [o]+sorted(set(net)-{o})).replace('<',chr(10216)).replace('>',chr(10217))

def verify_table():
    from pathlib import Path
    src=Path(__file__).with_name('FourthTable.lean').read_text(encoding='utf8')
    assert src.split('def bounds : List Entry := [\n')[1].split('\n  ]')[0]==rows()

if __name__=="__main__":
    check()
    verify_table()
    for support,area,col in ((pair,area2,f2),(one,area3,f3),(two,area4,f4)):
        directed_check(support,area,col)
    check_shell()
