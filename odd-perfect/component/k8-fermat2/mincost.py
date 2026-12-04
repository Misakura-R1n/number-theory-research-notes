import json,math,bisect,collections,networkx as nx
from pathlib import Path
def get(cu,cv,cd):
 root=Path(__file__).resolve().parent
 b=json.loads((root/'sharp-merged-5.json').read_text())
 rows=[(i,r) for i,r in enumerate(b) if r['v_hi']-r['v_lo']+1>262144*r['u_lo']]
 us=sorted({n for i,r in rows for n in (r['u_lo'],r['u_hi']+1)})
 vs=sorted({n for i,r in rows for n in (r['v_lo'],r['v_hi']+1)})
 graph=nx.DiGraph()
 U=len(us)-1;V=len(vs)-1;SRC=U+V;SINK=SRC+1
 for i in range(U):graph.add_edge(SRC,i,capacity=max(1,round(cu*(us[i+1]-us[i])*1e4)))
 for j in range(V):graph.add_edge(U+j,SINK,capacity=max(1,round(cv*(vs[j+1]-vs[j])*1e4)))
 edges=[]
 for idx,r in rows:
  for i in range(bisect.bisect_left(us,r['u_lo']),bisect.bisect_left(us,r['u_hi']+1)):
   w=cd*math.log(us[i+1]/us[i])
   for j in range(bisect.bisect_left(vs,r['v_lo']),bisect.bisect_left(vs,r['v_hi']+1)):
    assert not graph.has_edge(i,U+j)
    graph.add_edge(i,U+j,capacity=max(1,round(w*(vs[j+1]-vs[j])*1e4)))
    edges.append((i,j,idx))
 cost,parts=nx.minimum_cut(graph,SRC,SINK,flow_func=nx.algorithms.flow.preflow_push)
 A,B=parts
 def merge(s):
  ans=[]
  for a,b in s:
   if ans and ans[-1][1]+1==a:ans[-1][1]=b
   else:ans.append([a,b])
  return ans
 uir=merge((us[i],us[i+1]-1) for i in range(U) if i in B)
 vir=merge((vs[j],vs[j+1]-1) for j in range(V) if U+j in A)
 drows=[(us[i],us[i+1]-1,vs[j],vs[j+1]-1,t) for i,j,t in edges if i in A and U+j in B]
 uu=sum(b-a+1 for a,b in uir);vv=sum(b-a+1 for a,b in vir);dc=sum(math.log((b+1)/a)*(d-c+1)*cd for a,b,c,d,_ in drows)
 print('CPU hours',round(cost/36e6,2), 'U ints',uu,'prime est',round(0.0313*uu),'V ints',vv,'direct sec',round(dc),len(drows), flush=True)
 (root/'axisplan.json').write_text(json.dumps(dict(ucost=cu,vcost=cv,dcost=cd,uranges=uir,vranges=vir,direct=drows),separators=(',',':')))
if __name__=="__main__":get(0.00010,0.000004,0.000000000014)
