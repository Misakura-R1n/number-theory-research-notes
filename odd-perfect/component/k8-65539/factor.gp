default(factor_proven,1); F=1431699456;A=F-1;G=F*A;rows=[[140, 310], [313, 313], [316, 316], [318, 318], [195502, 216726]];
go()=
{
 my(np=0,nf=0,nv=0,ni=0,ns=0);
 for(i=1,#rows,
   my(a=rows[i][1],b=rows[i][2]);
   forprime(p=F+a,F+b,
     np++;if(gcd(A*p,F*(p-1))!=1,next);
     my(u=p-F,t=G*p*(p-1)-u);nf++;
     fordiv(t,v,
       if((G+v)%u,next);
       my(q=F+(G+v)/u);if(q<=p || !isprime(q),next);
       nv++;if((A*p*q-1)%v,next);
       my(r=1+(A*p*q-1)/v);if(r<=q,next);
       ni++;if(!isprime(r),next);
       if(A*p*q*r-F*(p-1)*(q-1)*(r-1)!=1,error("equation"));
       ns++;print("SOLUTION ",p," ",q," ",r);
     );
   );
   print("ROW ",i," ",nf," ",ns);
 );
 print("COMPLETE ",np," ",nf," ",nv," ",ni," ",ns);
};
go();quit()
