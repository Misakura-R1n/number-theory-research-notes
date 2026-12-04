E=ellinit([0,-30,0,129,0]);
print(ellglobalred(E));
v=0;Em=ellminimalmodel(E,&v);print(Em[1..5]);print(v);
print(ellrank(E));
