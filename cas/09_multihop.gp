\\ 09_multihop.gp
\\ Integer witnesses for DeFiProofs.route.MultiHop.
\\ hop_num = y2*k2*y1*k1*dx
\\ hop_den = x2*(x1 + k1*dx) + k2*y1*k1*dx
\\ Theorems: two_hop_subadditive, hop_zero_input, hop_den_pos,
\\ hop_monotone, hop_strict_monotone.
\\ The subadditive gap factors as
\\ a*b*k2*y2*k1^2*y1*(x2 + k2*y1)*(2*x2*x1 + (a+b)*k1*(x2 + k2*y1)).
\\ The monotone gap factors as y2*k2*y1*k1*x2*x1*(dx2 - dx1).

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

mdiff(x1,y1,k1,x2,y2,k2,dx1,dx2) = \
  hnum(y1,k1,y2,k2,dx2)*hden(x1,k1,x2,y1,k2,dx1) \
  - hnum(y1,k1,y2,k2,dx1)*hden(x1,k1,x2,y1,k2,dx2);
mfactor(x1,y1,k1,x2,y2,k2,dx1,dx2) = \
  y2*k2*y1*k1*x2*x1*(dx2 - dx1);

bad = 0; n = 0;
for(x1=-1, 1, for(y1=-1, 1, for(k1=-1, 1, for(x2=-1, 1, for(y2=-1, 1, for(k2=-1, 1, for(dx1=-1, 1, for(dx2=-1, 1, n++; if(mdiff(x1,y1,k1,x2,y2,k2,dx1,dx2) != mfactor(x1,y1,k1,x2,y2,k2,dx1,dx2), bad++)))))))));
check(bad == 0 && n > 0, "hop_monotone gap factorization");

bad = 0; n = 0;
for(y1=0, 2, for(k1=0, 2, for(y2=0, 2, for(k2=0, 2, n++; if(hnum(y1,k1,y2,k2,0) != 0, bad++)))));
check(bad == 0 && n > 0 && hnum(1,1,1,1,1) == 1, "hop_zero_input");

bad = 0; n = 0;
for(x1=1, 3, for(x2=1, 3, for(k1=0, 2, for(y1=0, 2, for(k2=0, 2, for(dx=0, 2, n++; if(hden(x1,k1,x2,y1,k2,dx) <= 0, bad++)))))));
check(bad == 0 && n > 0 && hden(1,0,1,0,0,0) == 1, "hop_den_pos");
check(hden(-1,0,1,0,0,0) < 0, "hop_den_pos needs a positive input reserve");

bad = 0; n = 0;
for(x1=0, 2, for(y1=0, 2, for(k1=0, 2, for(x2=0, 2, for(y2=0, 2, for(k2=0, 2, for(dx1=0, 2, for(dx2=dx1, 2, n++; if(hnum(y1,k1,y2,k2,dx1)*hden(x1,k1,x2,y1,k2,dx2) > hnum(y1,k1,y2,k2,dx2)*hden(x1,k1,x2,y1,k2,dx1), bad++)))))))));
check(bad == 0 && n > 0, "hop_monotone");

bad = 0; n = 0;
for(x1=1, 2, for(y1=1, 2, for(k1=1, 2, for(x2=1, 2, for(y2=1, 2, for(k2=1, 2, for(dx1=0, 1, for(dx2=dx1+1, dx1+2, n++; if(hnum(y1,k1,y2,k2,dx1)*hden(x1,k1,x2,y1,k2,dx2) >= hnum(y1,k1,y2,k2,dx2)*hden(x1,k1,x2,y1,k2,dx1), bad++)))))))));
check(bad == 0 && n > 0, "hop_strict_monotone");
check(mdiff(1,1,0,1,1,1,0,1) == 0, "a zero multiplier is not a strict increase");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("09_multihop: FAILURES present"), print("09_multihop: all probes OK"));
quit(1 - (fail == 0));
