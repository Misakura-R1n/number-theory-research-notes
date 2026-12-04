default(factor_proven,1);
default(parisizemax,256000000);
global(branches,leaves,direct_tests,trace_tests,factors,solutions);

reset_counts() = {
  branches=0; leaves=0; direct_tests=0; trace_tests=0; factors=0; solutions=0;
};

record(S,p,q,d) = {
  my(T=concat(S,[p,q]));
  if(p<=S[#S] || q<=p || !isprime(p) || !isprime(q),error("invalid tail"));
  if(prod(i=1,#T,T[i])-2*prod(i=1,#T,T[i]-1)!=d,error("invalid defect"));
  print("SUPPORT ",T," D=",d); solutions++;
};

finish_pair(S,R,F,D) = {
  leaves++;
  my(h=gcd(R,F)); if(D%h,return());
  my(A=F/h,c=(F-R)/h,d=D/h,N=A*(A-c)-c*d);
  if(c<=0 || N<=0,error("invalid prefix"));
  my(lo=max(S[#S]+1,A\c+1), hi=(A+sqrtint(N-1))\c);
  if(hi<lo,return());
  my(cut=min(hi,(A+sqrtint(N\c))\c));
  my(start=max(lo,cut+1),X=c*start-A,bottom=0,top=-1);
  if(start<=hi,
    bottom=(2*A+2*sqrtint(N))\c;
    top=(2*A+X+N\X)\c;
  );
  if(max(0,cut-lo+1)+max(0,(top-bottom)\c)>1400,
    factors++;
    fordiv(N,x,
      if(x*x>=N,break());
      if((A+x)%c || (A+N/x)%c,next);
      my(p=(A+x)/c,q=(A+N/x)/c);
      if(p>=lo && isprime(p) && isprime(q),record(S,p,q,D))
    );
    return()
  );
  forprime(p=lo,cut,
    direct_tests++;
    my(x=c*p-A);
    if(N%x,next);
    my(y=N/x);
    if((A+y)%c,next);
    my(q=(A+y)/c);
    if(q>p && isprime(q),record(S,p,q,D))
  );
  if(start>hi,return());
  my(modulus=4*c,s0=(1+d*lift(Mod(A-c,modulus)^(-1)))%modulus);
  my(s=bottom+(s0-bottom)%modulus);
  forstep(z=s,top,modulus,
    trace_tests++;
    my(product=(A*(z-1)-d)/c,disc=z*z-4*product,y);
    if(disc<=0 || !issquare(disc,&y),next);
    if((z-y)%2,next);
    my(p=(z-y)/2,q=(z+y)/2);
    if(p>=start && p<=hi && isprime(p) && isprime(q),record(S,p,q,D))
  );
};

walk(S,R,F,D,k) = {
  branches++;
  my(t=k-#S,g=F-R);
  if(g<=0,error("unexpected Euler crossing"));
  if(D%gcd(F,R),return());
  if(t==2,finish_pair(S,R,F,D);return());
  my(lo=max(S[#S]+1,F\g+1), hi=(t*F-1)\g);
  forprime(p=lo,hi,
    if(R*p^t<=F*(p-1)^t,break());
    my(M=R*p,C=F*(p-1));
    if(D%gcd(M,C)==0,walk(concat(S,[p]),M,C,D,k))
  );
};

run(S,k=8) = {
  reset_counts();
  walk(S,prod(i=1,#S,S[i]),2*prod(i=1,#S,S[i]-1),3,k);
  print("DONE ",S," nodes=",branches," pairs=",leaves," direct=",direct_tests," trace=",trace_tests," factored=",factors," solutions=",solutions);
};
