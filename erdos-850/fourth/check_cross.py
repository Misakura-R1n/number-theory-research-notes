"""Direct checks of the parameter search and the two power-neighbour lemmas."""

from math import prod
from collections import Counter
from sympy import factorint, integer_nthroot

from cross_powers import one


def rad(n):
    return prod(factorint(n))


def main():
    tests=0
    for a in range(1,7):
        for c in range(a+1,7):
            for d in range(1,7):
                for b in range(d+1,7):
                    if b*c-a*d>9:
                        continue
                    for u in range(2,12):
                        vmax=int(integer_nthroot(u**(c-a)-1,b-d)[0])
                        if vmax>2000:
                            continue
                        exact=[]
                        for v in range(2,vmax+1):
                            x=u**a*v**b
                            y=u**c*v**d
                            if rad(x+1)==rad(y+1):
                                exact.append((u,v,x,y,rad(x+2)==rad(y+2),rad(x-1)==rad(y-1)))
                        assert sorted(one(u,a,b,c,d,Counter()))==exact
                        tests+=1
    print("direct cross-power cases",tests)
    minus=[]
    plus=[]
    for w in range(2,41):
        minus_values={i:rad(w**i-1) for i in range(1,10)}
        plus_values={i:rad(w**i+1) for i in range(1,10)}
        for i in range(1,10):
            for j in range(i+1,10):
                if minus_values[i]==minus_values[j]:
                    minus.append((w,i,j))
                if plus_values[i]==plus_values[j]:
                    plus.append((w,i,j))
    assert minus==[(w,1,2) for w in (3,7,15,31)]
    assert plus==[(2,1,3)]
    print("minus controls",minus,"plus controls",plus)


if __name__=="__main__":
    main()
