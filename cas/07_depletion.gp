\\ 07_depletion.gp
\\ Integer witnesses for the backward quote in
\\ DeFiProofs.curve.ConstantProduct.
\\ The input that buys dy is x*dy / (k*(y-dy)). Cleared comparisons
\\ never divide.
\\ Theorems: depletion_input_reserve, depletion_output_reserve,
\\ depletion_combined.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

bad = 0; n = 0;
for(x1=0, 4, for(x2=x1, 4, for(y=0, 4, for(k=0, 4, for(dy=0, y, \
  n++; \
  if(x1*dy*(k*(y-dy)) > x2*dy*(k*(y-dy)), bad++) \
)))));
check(bad == 0 && n > 0, "depletion_input_reserve");

bad = 0; n = 0;
for(x=0, 4, for(y2=0, 4, for(y1=y2, 5, for(k=0, 4, for(dy=0, y2, \
  n++; \
  if(x*dy*(k*(y2-dy)) > x*dy*(k*(y1-dy)), bad++) \
)))));
check(bad == 0 && n > 0, "depletion_output_reserve");

bad = 0; n = 0;
for(x1=0, 3, for(x2=x1, 3, for(y2=0, 3, for(y1=y2, 4, for(k=0, 3, for(dy=0, y2, \
  n++; \
  if(x1*dy*(k*(y2-dy)) > x2*dy*(k*(y1-dy)), bad++) \
))))));
check(bad == 0 && n > 0, "depletion_combined");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("07_depletion: FAILURES present"), print("07_depletion: all probes OK"));
quit(1 - (fail == 0));
