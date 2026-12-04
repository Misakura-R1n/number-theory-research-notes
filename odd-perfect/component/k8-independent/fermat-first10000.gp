default(factor_proven,1);
default(parisizemax,256000000);
global(nodes,term,small,fs,results,maxN);
record(S,p,q)={my(T=concat(S,[p,q]),R=prod(i=1,#T,T[i]),F=2*prod(i=1,#T,T[i]-1));if(R-F!=3,error("wrong D"));print("SUPPORT ",T);results++;};
walk(S,R,F)={
  nodes++; my(t=8-#S,g=F-R,first=S[#S]+1);
  if(g<=0,error("prefix sign"));
  if(3%gcd(R,F),return());
  my(lo=max(first,F\g+1));
  if(t==2,
    term++; my(hi=(F+sqrtint(F*R))\g);
    if(hi<lo,return());
    if(hi-lo<=1500,
      small++;forprime(p=lo,hi,my(v=g*p-F,z=F*(p-1)-3);if(z%v==0,my(q=z/v);if(q>p && isprime(q),record(S,p,q)))),
      fs++;my(N=F*R-3*g);maxN=max(maxN,N);
      fordiv(N,z,if(z*z>=N,break());if((z+F)%g==0 && (F+N/z)%g==0,my(p=(F+z)/g,q=(F+N/z)/g);if(p>=lo && isprime(p) && isprime(q),record(S,p,q)))));return());
  my(hi=(t*F-1)\g);
  forprime(p=lo,hi,if(R*p^t<=F*(p-1)^t,break());if(3%gcd(R*p,F*(p-1))==0,walk(concat(S,[p]),R*p,F*(p-1))));
};
r0=2^32-1;f0=2^32;nodes=0;term=0;small=0;fs=0;results=0;maxN=0;forprime(p=f0+1,f0+10000,if(3%gcd(r0*p,f0*(p-1))==0,walk([3,5,17,257,65537,p],r0*p,f0*(p-1))));print("COMPLETE six nodes ",nodes," leaves ",term," factor ",fs," support ",results," maxN ",maxN);
quit()
