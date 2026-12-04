default(parisizemax, 400000000);
f(t)=(t-1)*(t-9)*(t-25);
for(i=1,4, a=[1,1,1,2][i]; b=[2,5,10,5][i]; e=ellinit(ellfromeqn(a*f(x)-b*f(y))); e=ellminimalmodel(e); print([a,b,e[1..5],elltors(e)[1],ellrank(e)]));
