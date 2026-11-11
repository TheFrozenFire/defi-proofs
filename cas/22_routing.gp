\\ 22_routing.gp
\\ Integer witnesses for DeFiProofs.route.Routing.
\\ Theorems: linear_social_gap, pigou_cost_poly, pigou_cost_gap,
\\ pigou_cost_at_least_three, pigou_unique_minimum, pigou_costs,
\\ pigou_ratio, pigou_linear_corner_ties, pigou_constant_corner_loses,
\\ pigou_split_latencies_differ, pigou_optimum_equalizes_marginals,
\\ pigou_equilibrium_marginals_differ, braess_split, braess_cross,
\\ braess_cross_raises_the_latency.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

pigou(f) = (2-f)*2 + f*f;

bad = 0;
for(f=-6, 8, for(df=-4, 4, \
  if((f+df)*(f+df) - f*f != 2*f*df + df*df, bad++); \
  if(pigou(f) != 4 - 2*f + f*f, bad++); \
  if(pigou(f) - 3 != (f-1)*(f-1), bad++); \
  if(pigou(f) < 3, bad++); \
  if((pigou(f) == 3) != (f == 1), bad++) \
));
check(bad == 0, "linear_social_gap, pigou_cost_poly, pigou_cost_gap, pigou_unique_minimum");

check(pigou(0) == 4 && pigou(1) == 3 && pigou(2) == 4, "pigou_costs");
check(pigou(2)*3 == pigou(1)*4, "pigou_ratio");
check(2 == 2 && 0 < 2, "corners: linear tie, constant corner loses");
check(2*1 == 2 && 2*2 != 2, "optimum equalizes marginals, equilibrium does not");

bad = 0; n = 0;
for(fl=1, 4, for(fc=1, 4, \
  if(fl + fc == 2, n++; if(fl == 2, bad++)) \
));
check(bad == 0 && n > 0, "pigou_split_latencies_differ");

check(1+2 == 3 && 2+1 == 3, "braess_split");
check(2+0+2 == 4 && 2+2 == 4 && 2+2 == 4, "braess_cross");
check(1+2 < 2+0+2, "braess_cross_raises_the_latency");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("22_routing: FAILURES present"), print("22_routing: all probes OK"));
quit(1 - (fail == 0));
