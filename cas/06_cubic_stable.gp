\\ 06_cubic_stable.gp
\\ Integer witnesses for DeFiProofs.curve.CubicStable.
\\ cubic_inv(a,b) = a^3*b + a*b^3.
\\ Theorems: cubic_inv_factored, cubic_inv_increasing_a,
\\ cubic_preserving_shrinks.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

cubic(a,b) = a*a*a*b + a*b*b*b;

bad = 0;
for(a=-6, 6, for(b=-6, 6, if(cubic(a,b) != a*b*(a*a + b*b), bad++)));
check(bad == 0, "cubic_inv_factored");

bad = 0; n = 0;
for(a1=0, 5, for(a2=a1+1, 6, for(b=1, 5, \
  n++; \
  if(cubic(a1,b) >= cubic(a2,b), bad++) \
)));
check(bad == 0 && n > 0, "cubic_inv_increasing_a");

bad = 0; hits = 0;
for(a=1, 6, for(b=1, 6, for(ap=a+1, 8, for(bp=1, 8, \
  if(cubic(a,b) == cubic(ap,bp), hits++; if(bp >= b, bad++)) \
))));
check(bad == 0 && hits > 0, "cubic_preserving_shrinks");
printf("     [sample] preserving cubic trades = %d\n", hits);

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("06_cubic_stable: FAILURES present"), print("06_cubic_stable: all probes OK"));
quit(1 - (fail == 0));
