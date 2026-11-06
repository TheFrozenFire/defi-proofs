\\ 02_weighted_pool.gp
\\ Integer witnesses for DeFiProofs.WeightedPool.
\\ weight_inv(a,b,x,y) = x^a * y^b.
\\ Theorems: equal_exponents_collapse, unit_weights_are_product,
\\ preserving_output_unique, preserving_output_shrinks.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

w(a,b,x,y) = x^a * y^b;

bad = 0;
for(a=0, 6, for(x=-4, 6, for(y=-4, 6, \
  if((x*y)^a != x^a * y^a, bad++) \
)));
check(bad == 0, "(x*y)^a = x^a * y^a");

bad = 0; n = 0;
for(a=1, 4, for(x=0, 5, for(y=0, 5, for(xp=0, 5, for(yp=0, 5, \
  n++; \
  if(w(a,a,x,y) == w(a,a,xp,yp) && x*y != xp*yp, bad++) \
)))));
check(bad == 0 && n > 0, "equal_exponents_collapse");

bad = 0;
for(x=-5, 5, for(y=-5, 5, if(w(1,1,x,y) != x*y, bad++)));
check(bad == 0, "unit_weights_are_product");

bad = 0; n = 0;
for(a=1, 3, for(b=1, 3, for(x=1, 4, for(y1=0, 5, for(y2=0, 5, \
  n++; \
  if(w(a,b,x,y1) == w(a,b,x,y2) && y1 != y2, bad++) \
)))));
check(bad == 0 && n > 0, "preserving_output_unique");

bad = 0; hits = 0;
for(a=1, 3, for(b=1, 3, for(x=1, 4, for(y=1, 6, for(xp=x+1, 6, for(yp=1, 6, if(w(a,b,x,y) == w(a,b,xp,yp), hits++; if(yp >= y, bad++))))))));
check(bad == 0 && hits > 0, "preserving_output_shrinks");
printf("     [sample] preserving pairs with a smaller output = %d\n", hits);

\\ Constructed family: x' = x*t^b, y' = y/t^a when t^a divides y.
bad = 0; built = 0;
for(a=1, 3, for(b=1, 3, for(t=2, 3, for(x=1, 3, for(u=1, 3, \
  my(y = u * t^a, xp = x * t^b, yp = u); \
  built++; \
  if(w(a,b,x,y) != w(a,b,xp,yp) || yp >= y, bad++) \
)))));
check(bad == 0 && built > 0, "constructed preserving trades shrink y");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("02_weighted_pool: FAILURES present"), print("02_weighted_pool: all probes OK"));
quit(1 - (fail == 0));
