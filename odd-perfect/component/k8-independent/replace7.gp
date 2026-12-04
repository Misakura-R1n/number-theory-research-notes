default(factor_proven,1);
default(parisizemax,256000000);
v=[3,5,17,353,929,104499937,418600093];
for(i=3,#v,my(S=select(x->x!=v[i],v),R=prod(j=1,#S,S[j]),F=2*prod(j=1,#S,S[j]-1),g=F-R,N=F*R-3*g);if(g<=0,error("negative prefix"));my(V=0);iferr(V=alarm(6,factor(N)),E,print("LIMIT ",v[i]));if(type(V)=="t_MAT",my(count=0);fordiv(V,u,if(u*u<N && (F+u)%g==0 && (F+N/u)%g==0,my(p=(F+u)/g,q=(F+N/u)/g);if(isprime(p)&&isprime(q)&&!setsearch(Set(S),p)&&!setsearch(Set(S),q),print("HIT ",v[i]," ",p," ",q);count++)));print("DONE ",v[i]," ",count," factors ",V)));
quit()
