\\ 08_impact.gp
\\ Integer witnesses for DeFiProofs.route.Impact.
\\ Theorems: impact_ceiling_iff, impact_ceiling_input,
\\ impact_ceiling_output, impact_output_under_ceiling.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

bad = 0; n = 0;
for(x=-2, 3, for(k=-2, 3, for(dx=-2, 3, for(nn=-2, 4, for(m=nn, 4, \
  n++; \
  if(nn*x - k*dx*(m-nn) != nn*(x + k*dx) - k*dx*m, bad++) \
)))));
check(bad == 0 && n > 0, "impact_ceiling_iff");

bad = 0; n = 0;
for(x=-3, 4, for(k=-2, 3, for(dx=-2, 4, for(nn=0, 4, for(m=nn, 4, \
  n++; \
  left = (k*dx*(m-nn) <= nn*x); \
  right = (k*dx*m <= nn*(x + k*dx)); \
  if(left != right, bad++) \
)))));
check(bad == 0 && n > 0, "impact_ceiling_input");

\\ At equality k*dx*(m-n) = n*x, the output fraction is n/m.
bad = 0; hits = 0;
for(x=0, 6, for(y=0, 6, for(k=1, 4, for(nn=0, 4, for(m=nn, 5, \
  den = k*(m-nn); \
  if(den == 0, \
    if(nn*x == 0, \
      hits++; \
      if(y*k*0*m != y*nn*(x + k*0), bad++)), \
    if(nn*x % den == 0, \
      dx = nn*x \ den; \
      hits++; \
      if(y*k*dx*m != y*nn*(x + k*dx), bad++))) \
)))));
check(bad == 0 && hits > 0, "impact_ceiling_output");
printf("     [sample] exact ceiling inputs = %d\n", hits);

bad = 0; n = 0;
for(x=0, 4, for(y=0, 4, for(k=0, 3, for(dx=0, 4, for(nn=0, 4, for(m=nn, 4, \
  if(k*dx*(m-nn) <= nn*x, \
    n++; \
    if(y*k*dx*m > y*nn*(x + k*dx), bad++)) \
))))));
check(bad == 0 && n > 0, "impact_output_under_ceiling");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("08_impact: FAILURES present"), print("08_impact: all probes OK"));
quit(1 - (fail == 0));
