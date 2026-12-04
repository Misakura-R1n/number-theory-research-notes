default(factor_proven,1);
leaf=0;nodes=0;nf=0;cnt=0;
walk(S,A,B,k,d)={
  my(t=k-#S,g=B-A,last=S[#S]);
  if(g<=0 || d%gcd(A,B),return());
  nodes++;
  my(lo=max(last+1,B\g+1));
  if(t==2,
    leaf++;
    my(N=A*B-g*d);
    if(N<=0,return());
    my(hi=(B+sqrtint(N-1))\g);
    if(hi<lo,return());
    if(hi-lo<=800,
      forprime(p=lo,hi,my(x=g*p-B);if(N%x==0 && (B+N/x)%g==0,my(q=(B+N/x)/g);if(q>p && isprime(q),print("S ",concat(S,[p,q])," ",d);cnt++))),
      nf++;my(f=factor(N));if(factorback(f)!=N || !prod(i=1,matsize(f)[1],isprime(f[i,1])),error("factor"));my(Z=divisors(f));
      for(i=1,#Z,my(x=Z[i]);if(x*x>=N,break());if((B+x)%g || (B+N/x)%g,next());my(p=(B+x)/g,q=(B+N/x)/g);if(p>=lo && isprime(p) && q>p && isprime(q),print("S ",concat(S,[p,q])," ",d);cnt++))
    );return();
  );
  my(hi=(t*B-1)\g);
  forprime(p=lo,hi,if(A*p^t<=B*(p-1)^t,break());walk(concat(S,[p]),A*p,B*(p-1),k,d));
};
for(k=3,7,forprime(p=3,2*k-1,if(p^k>2*(p-1)^k,forstep(d=1,k+p-2,2,walk([p],p,2*(p-1),k,d)))));
print("DONE ",[nodes,leaf,nf,cnt]);
quit()
