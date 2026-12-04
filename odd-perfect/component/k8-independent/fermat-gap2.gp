default(factor_proven,1);
r0=2^32-1; f0=r0+1; G=r0*f0; n1=0;n2=0;n3=0;sol=0;
forstep(v=1,100001,2,fordiv(G+v,u,if(u<2*f0,my(p=f0+u);if(3%gcd(r0*p,f0*(p-1))==0 && isprime(p),n1++;my(q=f0+(G+v)/u);if(q>p && isprime(q),n2++;if((r0*p*q-3)%v==0,n3++;my(r=1+(r0*p*q-3)/v);if(r>q && isprime(r),print("SUPPORT ",p," ",q," ",r);sol++)))))));
print("COMPLETE gap2 <=100001 primep ",n1," primepq ",n2," integral r ",n3," support ",sol);
quit()
