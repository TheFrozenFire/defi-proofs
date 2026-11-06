\\ 04_concentrated.gp
\\ Integer witnesses for DeFiProofs.curve.Concentrated.
\\ One tick is the constant-product quote. A scale n/m of the reserves,
\\ with 0 <= n <= m, pays at most the deep quote and at least n/m of it.
\\ Theorems: tick_is_constant_product, tick_subadditive,
\\ scaled_reserves_upper, scaled_reserves_lower.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

cpn(y,k,dx) = y*k*dx;
cpd(x,k,dx) = x + k*dx;
snum(n,y,k,dx) = n*cpn(y,k,dx);
sden(n,m,x,k,dx) = n*x + m*k*dx;

bad = 0;
for(x=-3, 4, for(y=-3, 4, for(k=-3, 4, for(dx=-3, 4, \
  if(cpn(y,k,dx) != y*k*dx || cpd(x,k,dx) != x + k*dx, bad++) \
))));
check(bad == 0, "tick_is_constant_product");

bad = 0;
for(x=0, 3, for(y=0, 3, for(k=0, 3, for(a=0, 3, for(b=0, 3, \
  if(cpn(y,k,a+b)*(cpd(x,k,a)*cpd(x,k,b)) \
     > (cpn(y,k,a)*cpd(x,k,b) + cpn(y,k,b)*cpd(x,k,a))*cpd(x,k,a+b), bad++) \
)))));
check(bad == 0, "tick_subadditive");

bad = 0;
for(n=0, 4, for(m=n, 4, for(x=-2, 3, for(y=0, 3, for(k=0, 3, for(dx=0, 3, \
  my(gap = cpn(y,k,dx)*sden(n,m,x,k,dx) - snum(n,y,k,dx)*cpd(x,k,dx)); \
  if(gap != y*k*dx*k*dx*(m-n), bad++); \
  if(snum(n,y,k,dx)*cpd(x,k,dx) > cpn(y,k,dx)*sden(n,m,x,k,dx), bad++) \
))))));
check(bad == 0, "scaled_reserves_upper");

bad = 0;
for(n=0, 4, for(m=n, 4, for(x=0, 3, for(y=0, 3, for(k=0, 3, for(dx=0, 3, \
  my(gap = n*cpn(y,k,dx)*m*cpd(x,k,dx) - n*cpn(y,k,dx)*sden(n,m,x,k,dx)); \
  if(gap != n*y*k*dx*x*(m-n), bad++); \
  if(n*cpn(y,k,dx)*sden(n,m,x,k,dx) > n*cpn(y,k,dx)*m*cpd(x,k,dx), bad++) \
))))));
check(bad == 0, "scaled_reserves_lower");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("04_concentrated: FAILURES present"), print("04_concentrated: all probes OK"));
quit(1 - (fail == 0));
