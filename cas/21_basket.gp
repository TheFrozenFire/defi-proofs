\\ 21_basket.gp
\\ Integer witnesses for DeFiProofs.route.Basket.
\\ Theorems: support_monotone, zero_count_supported,
\\ negative_holding_supports_no_nonnegative, past_last_fails,
\\ nonnegative_count_needs_holding, negative_count_means_negative_holding,
\\ last_count_is_div, div_negative_iff_holding, last_count_monotone,
\\ count_is_min, slack_leg, binding_leg, basket_count_monotone,
\\ fixed_cost_comparison, uneven_split_lowers_the_count.
\\ PARI \\ matches Rocq's floor division for a positive divisor:
\\ the remainder is nonnegative.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

cpn(y,k,dx) = y*k*dx;
cpd(x,k,dx) = x + k*dx;

bad = 0; n = 0;
for(h=-6, 8, for(r=1, 5, \
  n++; \
  my(q = h\r); \
  if(q*r > h, bad++); \
  if((q+1)*r <= h, bad++); \
  if((q < 0) != (h < 0), bad++) \
));
check(bad == 0 && n > 0, "last_count_is_div and div_negative_iff_holding");

bad = 0;
for(h=-4, -1, for(r=1, 4, for(q=0, 6, \
  if(q*r <= h, bad++) \
)));
check(bad == 0, "negative_holding_supports_no_nonnegative");

bad = 0;
for(h1=-4, 6, for(h2=-4, 6, for(r1=1, 4, for(r2=1, 4, \
  my(q = min(h1\r1, h2\r2)); \
  if(q*r1 > h1 || q*r2 > h2, bad++); \
  if((q+1)*r1 <= h1 && (q+1)*r2 <= h2, bad++) \
))));
check(bad == 0, "count_is_min");

bad = 0;
for(h=-3, 5, for(hp=h, 6, for(r=1, 4, \
  if((h\r) > (hp\r), bad++) \
)));
check(bad == 0, "basket_count_monotone");

bad = 0;
for(h=-2, 8, for(r=1, 4, for(q=-2, 4, for(qp=q, 5, \
  my(last = h\r); \
  if(q < last && q*r >= h, bad++); \
  if(qp > last && qp*r <= h, bad++) \
))));
check(bad == 0, "slack_leg and past_last_fails");

bad = 0;
for(qo=-5, 8, for(qc=-5, 8, for(cost=-4, 6, \
  my(left = qo < qc + cost, right = qo - cost < qc); \
  if(left != right, bad++) \
)));
check(bad == 0, "fixed_cost_comparison");

{
  my(bal = cpn(6,1,3), bald = cpd(6,1,3));
  my(red = cpn(6,1,4), redd = cpd(6,1,4));
  my(blue = cpn(6,1,2), blued = cpd(6,1,2));
  check(2*bald == bal && bal < 3*bald, "even leg last count is 2");
  check(2*redd <= red && red < 3*redd, "larger skew leg last count is 2");
  check(1*blued <= blue && blue < 2*blued, "smaller skew leg last count is 1");
  check(min(2,2) == 2 && min(2,1) == 1, "uneven_split_lowers_the_count");
}

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("21_basket: FAILURES present"), print("21_basket: all probes OK"));
quit(1 - (fail == 0));
