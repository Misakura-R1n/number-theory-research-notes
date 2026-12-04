default(factor_proven,1);F=2^32;A=F-1;G=A*F;rows=[[24192574, 24588590], [24635337, 25336531], [25479692, 25482479]];primecnt=0;fact=0;divs=0;hitung=0;sol=0;
go()=
{
 for(i=1,#rows, my(a=rows[i][1],b=rows[i][2]);
 forprime(p=F+a,F+b,primecnt++;
  if(3%gcd(A*p,F*(p-1)),next);
  fact++;my(u=p-F,T=G*p*(p-1)-3*u);
  fordiv(T,v,if(v>4194304 && (G+v)%u==0,divs++;
    my(q=F+(G+v)/u);if(q>p && isprime(q) && (A*p*q-3)%v==0,
     my(r=1+(A*p*q-3)/v);if(r>q,hitung++;if(isprime(r),
      if(A*p*q*r-F*(p-1)*(q-1)*(r-1)!=3,error("bad"));
      sol++;print("SOLUTION ",p," ",q," ",r)))))
  )
 ));
 print("COMPLETE ",21," ",primecnt," ",fact," ",divs," ",hitung," ",sol);
};
go();quit()
