"""Verify the rational bounds and the extremizers for six to eight extra classes."""
from fractions import Fraction as F
from math import gcd, lcm
from even_density273 import certify, isprime


def main():
    for k,b,t,m,expected in [
        (6,90,15,3,'3/14'),(6,72,12,9,'7/90'),(6,72,12,36,'7/135'),
        (7,90,15,3,'1/6'),(7,90,15,9,'8/189'),(7,90,15,36,'13/540'),
        (8,90,15,3,'11/90'),(8,90,15,9,'2/189'),(8,90,15,36,'31/3780'),
    ]:
        bound=certify(b,k,t,{m})[2]; assert bound==F(expected)>F(1,36*2**(k-6))
        print('additional classes',k,'reserved',m,'rational bound',bound)
    no_two=certify(30,10,15,set(),base=1)[2]; assert no_two==F(197,4620)>0
    # For nine extra classes, start with t odd, then condition on one uncovered
    # t mod 6 after using the mandatory half-moduli 3 and 6.
    assert certify(90,9,15,{3})[2]==F(7,90)>0
    assert certify(60,7,10,{3,6,9},base=6)[2]==F(1,15)>0
    assert certify(60,7,10,{3,6,18},base=6)[2]==F(1,15)>0
    assert certify(60,7,10,{3,6,36},base=6)[2]==F(4,315)>0
    core={2,3,6,9,18,36}; used=set(core)
    def possibilities(L,d):
        return {m for m in range(2,L*d+1) if m not in used and
                m//gcd(m,L)==d and isprime(2*m+1)}
    assert not possibilities(36,1) and possibilities(36,2)=={8} and possibilities(36,3)=={54}
    assert possibilities(36,4)=={48}
    used.add(8)
    assert not possibilities(72,1) and possibilities(72,2)=={48} and possibilities(72,3)=={54,216}
    used.add(48)
    assert not possibilities(144,1) and possibilities(144,2)=={96,288}
    rows=[(2,0),(3,1),(6,5),(9,0),(18,3),(36,15),(8,1),(48,45),(96,21),(288,69)]
    for j in [7,8,9,10]:
        part=rows[:j]; L=lcm(*(m for m,r in part)); holes=[s for s in range(L) if all(s%m!=a for m,a in part)]
        assert F(len(holes)*2,L)==[F(1,36),F(1,72),F(1,144),F()][j-7]
    print('exact uncovered fractions on x: 1/36, 1/72, 1/144, 0; no-two bound',no_two)
    print('unique ten-term modulus set:',sorted(m for m,a in rows))


if __name__=='__main__':main()
