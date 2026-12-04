default(factor_proven,1);
default(parisize,256000000);
global(seen=Map(),queue=List(), tested=0, admitted=0, sizes=vector(16));
put(S)={
  my(key=vecsort(S));
  if(!mapisdefined(seen,key),mapput(seen,key,1);listput(queue,key));
};
forprime(a=3,17, forprime(b=a+1,61, forprime(c=b+1,257, if(abs(a*b*c-2*(a-1)*(b-1)*(c-1))<=71,put([a,b,c])))));
put([3,5,17,257,65537]);
put([3,5,17,257,117163,148727]);
put([3,5,17,353,929,104499937,418600093]);
{
my(j=1);
while(j<=#queue,
  my(S=queue[j],R=prod(i=1,#S,S[i]),F=2*prod(i=1,#S,S[i]-1));
  j++;sizes[#S]++;
  if(#S>=12,next);
  for(i=1,#S,
    my(m=R/S[i], C=F/(S[i]-1),g=C-m, A=setminus(S,[S[i]]));
    if(g<=0 || logint(C*m,2)>143,next);
    forstep(d=-31,31,2,
      if(d%gcd(m,C),next);
      my(N=C*m-g*d);
      if(N<=0,next);
      tested++;
      fordiv(N,x,
        if(x*x>=N || (C+x)%g || (C+N/x)%g,next);
        my(p=(C+x)/g,q=(C+N/x)/g);
        if(p<3 || q<=p || setsearch(A,p) || setsearch(A,q),next);
        if(!isprime(p) || !isprime(q),next);
        my(B=vecsort(concat(A,[p,q])), RR=m*p*q);
        if(d!=RR-2*prod(t=1,#B,B[t]-1),error("incorrect gap"));
        if(!mapisdefined(seen,B) && d>0 && 2*d<#B+B[1]-1,
          admitted++;
          print("CHECK ",B," ",d));
        put(B);
      )
    )
  )
);
print("RESULT ",sizes," factorizations=",tested," checks=",admitted);
}
quit
