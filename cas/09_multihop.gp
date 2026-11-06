\\ 09_multihop.gp
\\ Integer witnesses for DeFiProofs.route.MultiHop.
\\ hop_num = y2*k2*y1*k1*dx
\\ hop_den = x2*(x1 + k1*dx) + k2*y1*k1*dx
\\ Theorems: two_hop_subadditive. The gap factors as
\\ a*b*k2*y2*k1^2*y1*(x2 + k2*y1)*(2*x2*x1 + (a+b)*k1*(x2 + k2*y1)).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

hnum(y1,k1,y2,k2,dx) = y2*k2*y1*k1*dx;
hden(x1,k1,x2,y1,k2,dx) = x2*(x1 + k1*dx) + k2*y1*k1*dx;

gap(x1,y1,k1,x2,y2,k2,a,b) = \
  (hnum(y1,k1,y2,k2,a)*hden(x1,k1,x2,y1,k2,b) \
   + hnum(y1,k1,y2,k2,b)*hden(x1,k1,x2,y1,k2,a)) \
  * hden(x1,k1,x2,y1,k2,a+b) \
  - hnum(y1,k1,y2,k2,a+b) \
    * (hden(x1,k1,x2,y1,k2,a)*hden(x1,k1,x2,y1,k2,b));

gapfactor(x1,y1,k1,x2,y2,k2,a,b) = \
  a*b*k2*y2*k1*k1*y1*(x2 + k2*y1) \
  * (2*x2*x1 + (a+b)*k1*(x2 + k2*y1));

bad = 0; n = 0;
for(x1=-1, 2, for(y1=-1, 2, for(k1=-1, 2, for(x2=-1, 2, for(y2=-1, 2, for(k2=-1, 2, for(a=-1, 2, for(b=-1, 2, n++; if(gap(x1,y1,k1,x2,y2,k2,a,b) != gapfactor(x1,y1,k1,x2,y2,k2,a,b), bad++)))))))));
check(bad == 0 && n > 0, "two-hop gap factorization");
printf("     [sample] gap rows = %d\n", n);

bad = 0; n = 0;
for(x1=0, 2, for(y1=0, 2, for(k1=0, 2, for(x2=0, 2, for(y2=0, 2, for(k2=0, 2, for(a=0, 2, for(b=0, 2, n++; if(hnum(y1,k1,y2,k2,a+b)*(hden(x1,k1,x2,y1,k2,a)*hden(x1,k1,x2,y1,k2,b)) > (hnum(y1,k1,y2,k2,a)*hden(x1,k1,x2,y1,k2,b) + hnum(y1,k1,y2,k2,b)*hden(x1,k1,x2,y1,k2,a))*hden(x1,k1,x2,y1,k2,a+b), bad++)))))))));
check(bad == 0 && n > 0, "two_hop_subadditive");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("09_multihop: FAILURES present"), print("09_multihop: all probes OK"));
quit(1 - (fail == 0));
