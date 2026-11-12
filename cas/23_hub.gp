\\ 23_hub.gp
\\ Integer witnesses for DeFiProofs.route.Hub.
\\ two_hub_num = y3*k3*hop_num
\\ two_hub_den = x3*hop_den + k3*hop_num
\\ The monotone gap factors as
\\ y3*k3*y2*k2*y1*k1*x3*x2*x1*(dx2 - dx1).
\\ Theorems: two_hub_zero, two_hub_den_pos, two_hub_monotone,
\\ two_hub_strict_monotone, label_choice_admits_both,
\\ label_choice_order, added_label_cannot_lower,
\\ label_choice_is_one_candidate, larger_cross_wins,
\\ direction_quotes_differ, hub_winner_depends_on_size,
\\ hub_order_differs, hub_index_misses_outside_bridge.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

hnum(y1,k1,y2,k2,dx) = y2*k2*y1*k1*dx;
hden(x1,k1,x2,y1,k2,dx) = x2*(x1 + k1*dx) + k2*y1*k1*dx;
thnum(y1,k1,y2,k2,y3,k3,dx) = y3*k3*hnum(y1,k1,y2,k2,dx);
thden(x1,k1,x2,y1,k2,y2,x3,k3,dx) = \
  x3*hden(x1,k1,x2,y1,k2,dx) + k3*hnum(y1,k1,y2,k2,dx);
cnum(y,k,dx) = y*k*dx;
cden(x,k,dx) = x + k*dx;

tdiff(x1,y1,k1,x2,y2,k2,x3,y3,k3,dx1,dx2) = \
  thnum(y1,k1,y2,k2,y3,k3,dx2)*thden(x1,k1,x2,y1,k2,y2,x3,k3,dx1) \
  - thnum(y1,k1,y2,k2,y3,k3,dx1)*thden(x1,k1,x2,y1,k2,y2,x3,k3,dx2);
tfactor(x1,y1,k1,x2,y2,k2,x3,y3,k3,dx1,dx2) = \
  y3*k3*y2*k2*y1*k1*x3*x2*x1*(dx2 - dx1);

bad = 0; n = 0;
for(x1=-1, 1, for(y1=-1, 1, for(k1=-1, 1, \
for(x2=-1, 1, for(y2=-1, 1, for(k2=-1, 1, \
for(x3=-1, 1, for(y3=-1, 1, for(k3=-1, 1, \
for(dx1=-1, 1, for(dx2=-1, 1, \
  n++; \
  if(tdiff(x1,y1,k1,x2,y2,k2,x3,y3,k3,dx1,dx2) \
       != tfactor(x1,y1,k1,x2,y2,k2,x3,y3,k3,dx1,dx2), bad++) \
)))))))))));
check(bad == 0 && n > 0, "two_hub_monotone gap factorization");
printf("     [sample] two-hub rows = %d\n", n);

bad = 0; n = 0;
for(y1=0, 2, for(k1=0, 2, for(y2=0, 2, for(k2=0, 2, for(y3=0, 2, for(k3=0, 2, n++; if(thnum(y1,k1,y2,k2,y3,k3,0) != 0, bad++)))))));
check(bad == 0 && n > 0 && thnum(1,1,1,1,1,1,1) == 1, "two_hub_zero");

bad = 0; n = 0;
for(x1=1, 2, for(x2=1, 2, for(x3=1, 2, \
for(k1=0, 1, for(y1=0, 1, for(k2=0, 1, for(y2=0, 1, for(k3=0, 1, for(dx=0, 1, \
  n++; \
  if(thden(x1,k1,x2,y1,k2,y2,x3,k3,dx) <= 0, bad++) \
)))))))));
check(bad == 0 && n > 0 && thden(1,0,1,0,0,0,1,0,0) == 1, "two_hub_den_pos");
check(thden(-1,0,1,0,0,0,1,0,0) < 0, "two_hub_den_pos needs a positive reserve");

bad = 0; n = 0;
for(x1=0, 1, for(y1=0, 1, for(k1=0, 1, \
for(x2=0, 1, for(y2=0, 1, for(k2=0, 1, \
for(x3=0, 1, for(y3=0, 1, for(k3=0, 1, \
for(dx1=0, 1, for(dx2=dx1, 1, \
  n++; \
  if(thnum(y1,k1,y2,k2,y3,k3,dx1)*thden(x1,k1,x2,y1,k2,y2,x3,k3,dx2) \
       > thnum(y1,k1,y2,k2,y3,k3,dx2)*thden(x1,k1,x2,y1,k2,y2,x3,k3,dx1), \
     bad++) \
)))))))))));
check(bad == 0 && n > 0, "two_hub_monotone");

bad = 0; n = 0;
for(dx1=0, 1, for(dx2=dx1+1, dx1+2, \
  n++; \
  if(thnum(1,1,1,1,1,1,dx1)*thden(1,1,1,1,1,1,1,1,dx2) \
       >= thnum(1,1,1,1,1,1,dx2)*thden(1,1,1,1,1,1,1,1,dx1), bad++) \
));
check(bad == 0 && n > 0, "two_hub_strict_monotone");
check(tdiff(1,1,1,1,1,1,1,1,0,0,1) == 0, "a zero outer multiplier is not a strict increase");

choice(a, b, c) = max(a, max(b, c));
bad = 0; n = 0;
for(a=-2, 2, for(b=-2, 2, for(c=-2, 2, \
  n++; \
  if(a > max(a, b) || b > max(a, b), bad++); \
  if(max(a, b) != max(b, a), bad++); \
  if(max(a, b) > choice(a, b, c), bad++); \
  if(choice(a, b, c) != a && choice(a, b, c) != b && choice(a, b, c) != c, bad++) \
)));
check(bad == 0 && n > 0, "label choice admits both, ignores order, and stays one key");

\\ Reserves 10 and 100, input 10, multiplier 1. Forward spends 10.
dkey = cnum(100,1,10)*cden(100,1,10);
vkey = cnum(10,1,10)*cden(10,1,10);
check(dkey == 110000 && vkey == 2000 && dkey != vkey, "direction_quotes_differ");
check(vkey <= dkey && max(dkey, vkey) == dkey, "larger_cross_wins");

\\ Reserves 1000,100 against 10,20. Input 10, then 1000.
smallB = cnum(20,1,10)*cden(1000,1,10);
smallA = cnum(100,1,10)*cden(10,1,10);
largeA = cnum(100,1,1000)*cden(10,1,1000);
largeB = cnum(20,1,1000)*cden(1000,1,1000);
check(smallB == 202000 && smallA == 20000 && smallB > smallA \
   && largeA == 101000000 && largeB == 40000000 && largeA > largeB, \
  "hub_winner_depends_on_size");

\\ Middle 4,16 against middle 16,4. First and outer reserves 8, input 8.
bnum = thnum(8,1,16,1,8,1,8);
bden = thden(8,1,4,8,1,16,8,1,8);
cnumq = thnum(8,1,4,1,8,1,8);
cdenq = thden(8,1,16,8,1,4,8,1,8);
check(bnum == 8192 && bden == 2048 && cnumq == 2048 && cdenq == 2816 \
   && bnum*cdenq != cnumq*bden, "hub_order_differs");

\\ Direct 100,10. Hub legs 50,20 then 50,20. Bridge 10,50. Input 10.
vian = hnum(20,1,20,1,10);
viad = hden(50,1,50,20,1,10);
dirn = cnum(10,1,10);
dird = cden(100,1,10);
brn = cnum(50,1,10);
brd = cden(10,1,10);
check(vian == 4000 && viad == 3200 && dirn == 100 && dird == 110 \
   && brn == 500 && brd == 20 \
   && vian*dird > dirn*viad \
   && brn*viad > vian*brd \
   && brn*dird > dirn*brd, "hub_index_misses_outside_bridge");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("23_hub: FAILURES present"), print("23_hub: all probes OK"));
quit(1 - (fail == 0));
