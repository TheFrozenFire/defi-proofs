\\ 13_conduit.gp
\\ Integer witnesses for DeFiProofs.search.Conduit.
\\ Theorems: best_quote_dominates, corner_split_is_first_leg,
\\ parallel_copies_dominate, parallel_split_beats_corner.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

cpn(y,k,dx) = y*k*dx;
cpd(x,k,dx) = x + k*dx;

bad = 0; n = 0;
for(a=-3, 4, for(b=-3, 4, for(c=-3, 4, \
  my(v = [a, b, c], m = vecmax(v)); \
  n++; \
  if(m != a && m != b && m != c, bad++); \
  if(m < a || m < b || m < c, bad++) \
)));
check(bad == 0 && n > 0, "best_quote_dominates");

bad = 0; n = 0;
for(x1=-2, 3, for(y1=-2, 3, for(k1=-2, 3, for(x2=-2, 3, for(y2=-2, 3, for(k2=-2, 3, for(dx=-2, 3, \
  n++; \
  left = (cpn(y1,k1,dx)*cpd(x2,k2,0) + cpn(y2,k2,0)*cpd(x1,k1,dx)) * cpd(x1,k1,dx); \
  right = cpn(y1,k1,dx) * (cpd(x1,k1,dx) * cpd(x2,k2,0)); \
  if(left != right, bad++) \
)))))));
check(bad == 0 && n > 0, "corner_split_is_first_leg");

bad = 0; n = 0;
for(x=0, 3, for(y=0, 3, for(k=0, 3, for(a=0, 3, for(b=0, 3, \
  n++; \
  if(cpn(y,k,a+b)*(cpd(x,k,a)*cpd(x,k,b)) > (cpn(y,k,a)*cpd(x,k,b) + cpn(y,k,b)*cpd(x,k,a))*cpd(x,k,a+b), bad++) \
)))));
check(bad == 0 && n > 0, "parallel_copies_dominate");

x=10; y=10; k=1; dx=10; s=5;
N = cpn(y,k,s)*cpd(x,k,dx-s) + cpn(y,k,dx-s)*cpd(x,k,s);
D = cpd(x,k,s)*cpd(x,k,dx-s);
check(N * cpd(x,k,dx) > cpn(y,k,dx) * D, "parallel_split_beats_corner");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("13_conduit: FAILURES present"), print("13_conduit: all probes OK"));
quit(1 - (fail == 0));
