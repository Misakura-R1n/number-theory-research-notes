for(k=3,7,forprime(p=3,2*k-1,if(p^k>2*(p-1)^k,forstep(d=1,((k+p-1)*5187-1)\6561,2,reset_counts();walk([p],p,2*(p-1),d,k);print("COVER ",[k,p,d,branches,leaves,solutions])))));
quit()
