\\ 05_split.gp
\\ Integer witnesses for DeFiProofs.route.Split and the two-leg
\\ mint in DeFiProofs.route.Leontief.
\\ Two constant-product legs share a budget B.
\\ Theorems: cp_split_ratio_monotone, cp_split_ratio_strict,
\\ leontief_leg_monotone, leontief_below_balance, leontief_above_balance.
\\ The cross difference factors as y1*y2*k1*k2*(s-t)*q with
\\ q = k1*x2*s*t + k2*x1*(B-s)*(B-t) + x1*x2*B.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

cpn(y,k,dx) = y*k*dx;
cpd(x,k,dx) = x + k*dx;

cross(x1,y1,k1,x2,y2,k2,B,s,t) = \
  y1*k1*s*(x1+k1*t)*y2*k2*(B-t)*(x2+k2*(B-s)) \
  - y1*k1*t*(x1+k1*s)*y2*k2*(B-s)*(x2+k2*(B-t));
qpoly(x1,k1,x2,k2,B,s,t) = k1*x2*s*t + k2*x1*(B-s)*(B-t) + x1*x2*B;

bad = 0; n = 0;
for(x1=-1, 2, for(y1=-1, 2, for(k1=-1, 2, for(x2=-1, 2, for(y2=-1, 2, for(k2=-1, 2, \
  for(B=-1, 2, for(s=-1, 2, for(t=-1, 2, \
    n++; \
    if(cross(x1,y1,k1,x2,y2,k2,B,s,t) \
       != y1*y2*k1*k2*(s-t)*qpoly(x1,k1,x2,k2,B,s,t), bad++) \
)))))))));
check(bad == 0 && n > 0, "ratio cross-difference factorization");
printf("     [sample] cross-difference rows = %d\n", n);

side(x1,y1,k1,x2,y2,k2,B,s,t) = \
  cpn(y1,k1,s)*cpd(x1,k1,t)*cpn(y2,k2,B-t)*cpd(x2,k2,B-s);

bad = 0; n = 0;
for(x1=0, 2, for(y1=0, 2, for(k1=0, 2, for(x2=0, 2, for(y2=0, 2, for(k2=0, 2, \
  for(B=0, 3, for(s=0, B, for(t=s, B, \
    n++; \
    if(side(x1,y1,k1,x2,y2,k2,B,s,t) > side(x1,y1,k1,x2,y2,k2,B,t,s), bad++) \
)))))))));
check(bad == 0 && n > 0, "cp_split_ratio_monotone");

bad = 0; n = 0;
for(x1=1, 2, for(y1=1, 2, for(k1=1, 2, for(x2=1, 2, for(y2=1, 2, for(k2=1, 2, \
  for(B=1, 3, for(s=0, B-1, for(t=s+1, B, \
    n++; \
    if(side(x1,y1,k1,x2,y2,k2,B,s,t) >= side(x1,y1,k1,x2,y2,k2,B,t,s), bad++) \
)))))))));
check(bad == 0 && n > 0, "cp_split_ratio_strict");

\\ One leg: a feasible cleared quantity cannot fall when the input grows.
bad = 0; n = 0;
for(x=0, 3, for(y=0, 3, for(k=0, 3, for(dx1=0, 3, for(dx2=dx1, 4, for(r=0, 3, for(Q=-2, 5, \
  if(cpd(x,k,dx1) > 0 && Q*r*cpd(x,k,dx1) <= cpn(y,k,dx1), \
    n++; \
    if(Q*r*cpd(x,k,dx2) > cpn(y,k,dx2), bad++)) \
)))))));
check(bad == 0 && n > 0, "leontief_leg_monotone");

\\ Exact balance points: the matched cap bounds every off-balance leg.
bad = 0; hits = 0;
for(x1=1, 3, for(y1=1, 3, for(k1=1, 2, for(x2=1, 3, for(y2=1, 3, for(k2=1, 2, \
  for(r1=1, 2, for(r2=1, 2, for(B=1, 4, for(sstar=0, B, \
    if(cpd(x2,k2,B-sstar) > 0 && cpd(x1,k1,sstar) > 0 \
       && cpn(y1,k1,sstar)*r2*cpd(x2,k2,B-sstar) \
          == cpn(y2,k2,B-sstar)*r1*cpd(x1,k1,sstar), \
      hits++; \
      for(s=0, sstar, \
        if(cpd(x1,k1,s) > 0 && cpn(y1,k1,s)*cpd(x1,k1,sstar) \
           > cpn(y1,k1,sstar)*cpd(x1,k1,s), bad++)); \
      for(s=sstar, B, \
        if(cpd(x2,k2,B-s) > 0 && cpn(y2,k2,B-s)*r1*cpd(x1,k1,sstar) \
           > cpn(y1,k1,sstar)*r2*cpd(x2,k2,B-s), bad++))) \
))))))))));
check(bad == 0 && hits > 0, "leontief_below_balance and leontief_above_balance");
printf("     [sample] exact balance points = %d\n", hits);

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("05_split: FAILURES present"), print("05_split: all probes OK"));
quit(1 - (fail == 0));
