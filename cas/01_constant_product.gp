\\ 01_constant_product.gp
\\ Integer witnesses for DeFiProofs.curve.ConstantProduct.
\\ Definitions: cp_num = y*k*dx, cp_den = x + k*dx.
\\ Theorems: cp_zero_input, cp_den_pos, cp_bounded, cp_monotone,
\\ cp_strict_monotone, cp_invariant, cp_inverse_round_trip,
\\ cp_forward_of_inverse, cp_subadditive, cp_midpoint_concave,
\\ cp_spot_upper, cp_gap_exact, cp_gap_quadratic,
\\ cp_average_rate_decreasing, cp_marginal_decreasing,
\\ fee_product_growth, fee_round_trip_shortfall, fee_shortfall_factors,
\\ fee_round_trip_exact.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

cpn(y,k,dx) = y*k*dx;
cpd(x,k,dx) = x + k*dx;
fee_num(y,dx,kept) = y*dx*kept;
fee_den(x,dx,den,kept) = x*den + dx*kept;

check(cpn(5, 3, 0) == 0, "cp_zero_input");

bad = 0;
for(x=-2, 3, for(y=-2, 3, for(k=-2, 3, for(dx=-2, 3, \
  if(cpd(x,k,dx)*(y*cpd(x,k,dx) - cpn(y,k,dx)) != x*y*cpd(x,k,dx), bad++); \
  if(x*cpn(y,k,dx) != dx*k*(y*cpd(x,k,dx) - cpn(y,k,dx)), bad++); \
  if(y*k*dx*cpd(x,k,dx) - cpn(y,k,dx)*x != y*k*k*dx*dx, bad++) \
))));
check(bad == 0, "cp_invariant, cp_inverse_round_trip, cp_gap_exact");

bad = 0;
for(x=-2, 3, for(y=-2, 3, for(k=-2, 3, for(dy=-2, 3, \
  if(y*k*(x*dy) != dy*(x*(k*(y-dy)) + k*(x*dy)), bad++) \
))));
check(bad == 0, "cp_forward_of_inverse");

bad = 0;
for(x=1, 4, for(k=0, 4, for(dx=0, 4, if(cpd(x,k,dx) <= 0, bad++))));
check(bad == 0, "cp_den_pos");

bad = 0;
for(x=1, 4, for(y=1, 4, for(k=0, 4, for(dx=0, 4, \
  if(cpn(y,k,dx) >= y*cpd(x,k,dx), bad++) \
))));
check(bad == 0, "cp_bounded");

bad = 0; n = 0;
for(x=0, 3, for(y=0, 3, for(k=0, 3, for(dx1=0, 4, for(dx2=dx1, 4, \
  n++; \
  if(cpn(y,k,dx1)*cpd(x,k,dx2) > cpn(y,k,dx2)*cpd(x,k,dx1), bad++) \
)))));
check(bad == 0 && n > 0, "cp_monotone");
printf("     [sample] monotone pairs = %d\n", n);

bad = 0; n = 0;
for(x=1, 3, for(y=1, 3, for(k=1, 3, for(dx1=0, 3, for(dx2=dx1+1, 4, \
  n++; \
  if(cpn(y,k,dx1)*cpd(x,k,dx2) >= cpn(y,k,dx2)*cpd(x,k,dx1), bad++) \
)))));
check(bad == 0 && n > 0, "cp_strict_monotone");

bad = 0;
for(x=-2, 3, for(y=-2, 3, for(k=-2, 3, for(a=-2, 3, for(b=-2, 3, \
  my(gap = (cpn(y,k,a)*cpd(x,k,b) + cpn(y,k,b)*cpd(x,k,a))*cpd(x,k,a+b) \
           - cpn(y,k,a+b)*(cpd(x,k,a)*cpd(x,k,b))); \
  if(gap != y*k*k*a*b*(2*x + k*(a+b)), bad++) \
)))));
check(bad == 0, "cp_subadditive gap factorization");

bad = 0;
for(x=0, 3, for(y=0, 3, for(k=0, 3, for(a=0, 3, for(b=0, 3, \
  if(cpn(y,k,a+b)*(cpd(x,k,a)*cpd(x,k,b)) \
     > (cpn(y,k,a)*cpd(x,k,b) + cpn(y,k,b)*cpd(x,k,a))*cpd(x,k,a+b), bad++) \
)))));
check(bad == 0, "cp_subadditive");

bad = 0;
for(x=-2, 2, for(y=-2, 2, for(k=-2, 2, for(a=-2, 2, for(b=-2, 2, \
  my(gap = 2*y*k*(a+b)*(cpd(x,k,a)*cpd(x,k,b)) \
           - (cpn(y,k,a)*cpd(x,k,b) + cpn(y,k,b)*cpd(x,k,a))*(2*x + k*(a+b))); \
  if(gap != y*k*k*(a-b)*(a-b)*x, bad++) \
)))));
check(bad == 0, "cp_midpoint_concave gap is the square");

bad = 0;
for(x=0, 3, for(y=0, 3, for(k=0, 3, for(a=0, 3, for(b=0, 3, \
  if((cpn(y,k,a)*cpd(x,k,b) + cpn(y,k,b)*cpd(x,k,a))*(2*x + k*(a+b)) \
     > 2*y*k*(a+b)*(cpd(x,k,a)*cpd(x,k,b)), bad++) \
)))));
check(bad == 0, "cp_midpoint_concave");

bad = 0;
for(x=0, 4, for(y=0, 4, for(k=0, 4, for(dx=0, 4, \
  if(cpn(y,k,dx)*x > y*k*dx*cpd(x,k,dx), bad++); \
  if(y*k*k*dx*dx*x > y*k*k*dx*dx*cpd(x,k,dx), bad++) \
))));
check(bad == 0, "cp_spot_upper and cp_gap_quadratic");

bad = 0; n = 0;
for(y=0, 3, for(k=0, 3, for(dx1=1, 4, for(dx2=dx1, 4, for(x=-2, 3, \
  n++; \
  if(cpn(y,k,dx1)*dx2*cpd(x,k,dx2) < cpn(y,k,dx2)*dx1*cpd(x,k,dx1), bad++) \
)))));
check(bad == 0 && n > 0, "cp_average_rate_decreasing");

bad = 0;
for(x=0, 3, for(y=0, 3, for(k=0, 3, for(dx1=0, 4, for(dx2=dx1, 4, \
  if(y*k*x*cpd(x,k,dx2)*cpd(x,k,dx2) < y*k*x*cpd(x,k,dx1)*cpd(x,k,dx1), bad++) \
)))));
check(bad == 0, "cp_marginal_decreasing");

bad = 0;
for(x=-2, 3, for(y=-2, 3, for(dx=-2, 3, for(den=-2, 3, for(fee=-2, 3, \
  my(kept = den - fee, \
     growth = (x+dx)*(y*fee_den(x,dx,den,kept) - fee_num(y,dx,kept)) \
              - x*y*fee_den(x,dx,den,kept)); \
  if(growth != y*x*dx*fee, bad++); \
  if(den*den - kept*kept != fee*(den+kept), bad++) \
)))));
check(bad == 0, "fee_product_growth and fee_shortfall_factors");

bad = 0;
for(x=-2, 3, for(y=-2, 3, for(dx=-2, 3, for(den=-2, 3, for(kept=-2, 3, \
  my(short = dx*(y*x*den*den + y*dx*kept*kept) - (x+dx)*y*dx*kept*kept); \
  if(short != dx*y*x*(den*den - kept*kept), bad++) \
)))));
check(bad == 0, "fee_round_trip_shortfall");

bad = 0;
for(x=-2, 3, for(y=-2, 3, for(dx=-2, 3, for(den=-2, 3, \
  if(dx*(y*x*den*den + y*dx*den*den) - (x+dx)*y*dx*den*den != 0, bad++) \
))));
check(bad == 0, "fee_round_trip_exact");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("01_constant_product: FAILURES present"), print("01_constant_product: all probes OK"));
quit(1 - (fail == 0));
