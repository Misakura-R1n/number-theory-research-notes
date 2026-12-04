default(factor_proven,1);
default(parisizemax,256000000);
global(nodes,term,small,fs,results,maxN);
record(S,p,q)={my(T=concat(S,[p,q]),R=prod(i=1,#T,T[i]),F=2*prod(i=1,#T,T[i]-1));if(R-F!=DD,error("wrong D"));print("SUPPORT ",T);results++;};
walk(S,R,F)={
  nodes++; my(t=8-#S,g=F-R,first=S[#S]+1);
  if(g<=0,error("prefix sign"));
  if(DD%gcd(R,F),return());
  my(lo=max(first,F\g+1));
  if(t==2,
    term++; my(hi=(F+sqrtint(F*R))\g);
    if(hi<lo,return());
    if(hi-lo<=1500,
      small++;forprime(p=lo,hi,my(v=g*p-F,z=F*(p-1)-DD);if(z%v==0,my(q=z/v);if(q>p && isprime(q),record(S,p,q)))),
      fs++;my(N=F*R-DD*g);maxN=max(maxN,N);
      fordiv(N,z,if(z*z>=N,break());if((z+F)%g==0 && (F+N/z)%g==0,my(p=(F+z)/g,q=(F+N/z)/g);if(p>=lo && isprime(p) && isprime(q),record(S,p,q)))));return());
  my(hi=(t*F-1)\g);
  forprime(p=lo,hi,if(R*p^t<=F*(p-1)^t,break());if(DD%gcd(R*p,F*(p-1))==0,walk(concat(S,[p]),R*p,F*(p-1))));
};
forstep(cur=1,5,4,DD=cur;nodes=0;term=0;small=0;fs=0;results=0;maxN=0;walk([5],5,8);print("MIN5 D=",DD," ",[nodes,term,fs,results]));
DD=3;nodes=0;term=0;small=0;fs=0;results=0;maxN=0;forprime(p=7,100,if(3*p^7<=4*(p-1)^7,break());walk([3,p],3*p,4*(p-1)));print("NO5 D=3 ",[nodes,term,fs,results]);
quit()
