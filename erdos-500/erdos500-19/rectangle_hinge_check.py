"""Check the acyclic local cost directly against all interleavings and test the four-block bound."""
from functools import cache
from itertools import product

def local(a, b, a0, b0, t):
    @cache
    def search(i,j):
        if not i and not j:return 0
        costs=[]
        if i:costs.append(max(0,t-b0-j)+search(i-1,j))
        if j:costs.append(max(0,t-a0-i)+search(i,j-1))
        return min(costs)
    return search(a,b)

def direct():
    count=0
    for a,b,a0,b0 in product(range(1,6),range(1,6),range(4),range(4)):
        for t in range(10):
            u=max(0,min(a,t-a0));v=max(0,min(b,t-b0))
            const=a*max(0,t-b0-b)+b*max(0,t-a0-a)
            assert local(a,b,a0,b0,t)==u*v+const
            count+=1
    return count

def charge():
    count=0;tight=0
    for x,y,z,w in product(range(1,7),repeat=4):
        for a0,b0 in product(range(4),repeat=2):
            total=0
            for t in range(max(a0+x+z,b0+y+w)+1):
                u=max(0,min(x+z,t-a0));v=max(0,min(y+w,t-b0))
                h=u*v-x*max(0,v-y)-y*max(0,u-z)-z*max(0,v-w)-w*max(0,u-x)
                assert h<=y*(min(u,x)-max(0,u-z))
                total+=max(0,h)
            cap=x*y*z*w//max(x,y,z,w)
            assert total<=cap
            count+=1;tight+=total==cap
    return count,tight

if __name__=='__main__':
    print('All-order hinge comparisons',direct())
    print('Offset four-block instances and sharp cases',charge())
