default(factor_proven,1);
default(parisizemax,256000000);
done=0;num=0;maxN=0;
go(u,v,w,A,a)={
  my(h=(255*u*v*w)/a,d=3/h,g=A-a,N=A*a-g*d);
  if(h*A!=256*(u-1)*(v-1)*(w-1) || h*a!=255*u*v*w || (h!=1 && h!=3) || gcd(A,a)!=1 || g<=0,error("prefix"));
  my(f=factor(N));if(factorback(f)!=N || !prod(i=1,matsize(f)[1],isprime(f[i,1])),error("factor"));
  my(Z=divisors(f));
  for(i=1,#Z,my(x=Z[i]);if(x*x>=N,break());if((x+A)%g==0,my(p=(x+A)/g,q=(N/x+A)/g);if(p>w && isprime(p) && denominator(q)==1 && isprime(q),if(p*q*g!=A*(p+q-1)-d,error("sign"));print("HIT ",[3,5,17,u,v,w,p,q]); num++)));
  done++;maxN=max(maxN,N);
};
