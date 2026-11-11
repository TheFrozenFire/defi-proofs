\\ 20_ledger.gp
\\ Integer witnesses for DeFiProofs.route.Ledger.
\\ Theorems: trading_input_step, trading_set_combines,
\\ trading_set_either_order, trading_set_sum_commutes, trading_set_on_level,
\\ trading_set_round_trip, trading_set_round_trip_exact,
\\ trading_set_round_trip_den_pos, trading_set_round_trip_pos,
\\ separate_quotes_exceed_net, three_coin_orders_differ.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

fee_num(y,dx,kept) = y*dx*kept;
fee_den(x,dx,den,kept) = x*den + dx*kept;
cpn(y,k,dx) = y*k*dx;
cpd(x,k,dx) = x + k*dx;
round_num(x,dx,den,kept) = kept*kept*dx*(x*den + kept*dx);
round_den(x,dx,den,kept) = den*(x*den*den + kept*kept*dx);

bad = 0;
for(x=-3, 3, for(y=-3, 3, for(dx1=-3, 3, for(dx2=-3, 3, for(den=-3, 3, for(kept=-3, 3, \
  my(D1 = fee_den(x,dx1,den,kept), D2 = fee_den(x,dx2,den,kept), \
     Dsum = fee_den(x,dx1+dx2,den,kept)); \
  if(D1 + kept*dx2 != Dsum, bad++); \
  if(fee_num(y,dx1+dx2,kept)*D1 != fee_num(y,dx1,kept)*Dsum + y*x*den*kept*dx2, bad++); \
  if(fee_num(y,dx2+dx1,kept)*D2 != fee_num(y,dx2,kept)*fee_den(x,dx2+dx1,den,kept) + y*x*den*kept*dx1, bad++); \
  if(fee_num(y,dx1+dx2,kept) != fee_num(y,dx2+dx1,kept), bad++); \
  if(Dsum != fee_den(x,dx2+dx1,den,kept), bad++); \
  if(D1*(y*D1 - fee_num(y,dx1,kept)) != (x*den)*y*D1, bad++); \
  my(short = dx1*round_den(x,dx1,den,kept) - round_num(x,dx1,den,kept)); \
  if(short != dx1*(den-kept)*(x*den*(den+kept) + kept*kept*dx1), bad++) \
))))));
check(bad == 0, "trading-set combine, level, and round trip");

bad = 0;
for(x=-2, 2, for(dx=-2, 2, for(den=-2, 2, \
  if(dx*round_den(x,dx,den,den) - round_num(x,dx,den,den) != 0, bad++) \
)));
check(bad == 0, "trading_set_round_trip_exact");

bad = 0;
for(x=1, 3, for(dx=0, 3, for(den=1, 3, for(kept=0, 3, \
  if(round_den(x,dx,den,kept) <= 0, bad++) \
))));
check(bad == 0, "trading_set_round_trip_den_pos");

bad = 0; n = 0;
for(x=1, 3, for(dx=1, 3, for(den=1, 4, for(kept=0, den-1, \
  n++; \
  if(dx*round_den(x,dx,den,kept) - round_num(x,dx,den,kept) <= 0, bad++) \
))));
check(bad == 0 && n > 0, "trading_set_round_trip_pos");

{
  my(x=1000, dx=100, den=1000, kept=997);
  my(short = dx*round_den(x,dx,den,kept) - round_num(x,dx,den,kept));
  check(short / round_den(x,dx,den,kept) == 62892027/109940090, \
        "trading-set round trip of 100 at gamma 997/1000");
  printf("     [boundary] shortfall = %s\n", short / round_den(x,dx,den,kept));
}

bad = 0;
for(x=0, 3, for(y=0, 3, for(a=0, 3, for(b=0, 3, for(den=0, 3, for(kept=0, 3, \
  my(scale = x*den); \
  if(cpn(y,kept,a+b)*(cpd(scale,kept,a)*cpd(scale,kept,b)) \
     > (cpn(y,kept,a)*cpd(scale,kept,b) + cpn(y,kept,b)*cpd(scale,kept,a))*cpd(scale,kept,a+b), \
     bad++) \
))))));
check(bad == 0, "separate_quotes_exceed_net");

check(4*(12+6) == 12*6 && 3*((12+6)+6) == 12*6 && (12-4) != (12-3), \
      "three_coin_orders_differ");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("20_ledger: FAILURES present"), print("20_ledger: all probes OK"));
quit(1 - (fail == 0));
