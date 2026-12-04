from fractions import Fraction
from math import factorial, lcm

theta=Fraction(26,25)
B=4500
slopes=[(1,2),(2,3),(2,5)]

def exp_bounds(x, terms=100):
    term=Fraction(1);s=term
    for h in range(1,terms+1):
        term=term*x/h;s+=term
    ratio=x/(terms+1)
    assert ratio<1
    return s,s+term*ratio/(1-ratio)

assert exp_bounds(Fraction(841,100))[1]<B
assert exp_bounds(Fraction(842,100))[0]>B+1
assert exp_bounds(theta)[1]<Fraction(283,100)
assert exp_bounds(Fraction(27,2))[1]<10**6
assert 25*Fraction(27,2)**2>B
for a,b in slopes:
    lhs=Fraction(941,100);increment=theta*(a+b)+Fraction(1046,100*b)
    additive=Fraction(1046*(b-1),100*b)-theta*(a+b)
    assert lhs>increment and 32*(lhs-increment)>additive
    for k in range(2,32):
        h=(k+b-1)//b;R=(a+b)*(k-1)
        assert (k*(B*k)**k*b**h*factorial(h) >
                lcm(*range(1,R+1))*lcm(*range(1,h+1))*((B+1)*k)**h*factorial(k))
print('VERIFIED all three slopes for every k>=2, along with logarithm cutoffs')

B=50000
assert exp_bounds(Fraction(1081,100))[1]<B and exp_bounds(Fraction(1083,100))[0]>B+1
for a,b in [(3,4),(3,5),(3,7),(3,8),(4,5),(4,7),(5,6)]:
    excess=max(Fraction(0),theta+1+Fraction(1083,100)-theta*a*b)
    linear=theta*(a+b)+Fraction(1,2*b)+excess/b
    offset=theta*(a*b-a-b)+excess*(b-1)/b
    assert Fraction(1181,100)>linear and (Fraction(1181,100)-linear)*80>offset
    for k in range(2,80):
        for h in range(1,(k+b-1)//b+1):
            R=(a+b)*(k-1)-a*b*(h-1)
            assert (k*(B*k)**k*b**h*factorial(h) >
                    lcm(*range(1,R+1))*lcm(*range(1,h+1))*((B+1)*k)**h*factorial(k))
print('VERIFIED seven additional slopes with earlier denominators three through five')
