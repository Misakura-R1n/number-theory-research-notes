default(factor_proven,1);
default(parisize,256000000);
global(nodes,total,eligible);

record(S,delta)={
  my(R=prod(i=1,#S,S[i]), F=2*prod(i=1,#S,S[i]-1));
  if(R-F!=delta,error("gap identity"));
  my(T=vector(#S,i,my(t=S[i]);while(t<2*R,t*=S[i]);t));
  my(h=prod(i=1,#S,(1-1/T[i])*S[i]/(S[i]-1)));
  my(witness=0);
  for(i=1,#S, if(h*(T[i]-S[i])/(T[i]-1)>=2,witness=S[i];break));
  print("SUPPORT ",S," gap=",delta," obstruction=",witness);
  total++;
  if(!witness,eligible++);
};

walk(S,k,R,F)={
  nodes++;
  my(t=k-#S, low=if(#S,S[#S]+1,3),g=F-R);
  if(g<=0,error("prefix gap"));
  if(t==2 && #S,
    forstep(delta=1,(k+S[1]-2)\2,2,
      my(N=F*R-g*delta);
      if(N>0,fordiv(N, u,
        if(u*u<N && (F+u)%g==0 && (F+N/u)%g==0,
          my(a=(F+u)/g,b=(F+N/u)/g);
          if(a>=low && isprime(a) && isprime(b),
            record(concat(S,[a,b]),delta))))));
    return());
  if(t==1,
    forstep(delta=1,(k+S[1]-2)\2,2,
      if((F-delta)%g==0,
        my(a=(F-delta)/g);
        if(a>=low && isprime(a),record(concat(S,[a]),delta))));
    return());
  my(p=nextprime(low));
  while(1,
    my(P=R,Q=F,q=p);
    for(i=1,t,P*=q;Q*=q-1;q=nextprime(q+1));
    if(P<=Q,break);
    if(g*p>F,walk(concat(S,[p]),k,R*p,F*(p-1)));
    p=nextprime(p+1));
};

for(k=2,7,nodes=0;total=0;eligible=0;walk([],k,1,2);print("AUDIT k=",k," nodes=",nodes," supports=",total," unresolved=",eligible));
quit
