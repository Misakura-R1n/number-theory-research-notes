forprime(p=271,400,if(p!=353 && 3%gcd(255*p,256*(p-1))==0,run([3,5,17,p])));
quit()
