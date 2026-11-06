\\ 10_leontief.gp
\\ Integer witnesses for DeFiProofs.route.Leontief.
\\ Theorems: list_min bounds, past_the_min_breaks_a_cap,
\\ nleg_balance_maximizes.
\\ A tight leg has y = x/(k*dx) + 1, so Q = 1 at r = 1.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

listmin(v) = vecmin(v);

bad = 0; n = 0;
for(a=-3, 4, for(b=-3, 4, for(c=-3, 4, \
  my(v = [a, b, c], m = listmin(v)); \
  n++; \
  if(m != a && m != b && m != c, bad++); \
  if(m > a || m > b || m > c, bad++) \
)));
check(bad == 0 && n > 0, "list_min is the greatest lower cap");

bad = 0; n = 0;
for(a=0, 3, for(b=0, 3, for(c=0, 3, for(d=0, 3, for(e=0, 3, for(f=0, 3, \
  if(a+b+c <= d+e+f, \
    n++; \
    if(a > d && b > e && c > f, bad++)) \
))))));
check(bad == 0 && n > 0, "exists_component_le");

cpn(y, k, dx) = y*k*dx;
cpd(x, k, dx) = x + k*dx;

\\ Three tight legs at Q = 1, budget 3+2+1.
\\ x, y, k, dxstar: (12, 5, 1, 3), (8, 5, 1, 2), (6, 7, 1, 1).
star = [3, 2, 1];
xs = [12, 8, 6]; ys = [5, 5, 7]; ks = [1, 1, 1]; rs = [1, 1, 1];
Q = 1; B = 6;

bad = 0; n = 0;
for(s1=0, B, for(s2=0, B-s1, \
  s3 = B - s1 - s2; \
  ss = [s1, s2, s3]; \
  for(Qp=0, 4, \
    supported = 1; \
    for(i=1, 3, \
      den = cpd(xs[i], ks[i], ss[i]); \
      if(den <= 0 || Qp*rs[i]*den > cpn(ys[i], ks[i], ss[i]), supported = 0)); \
    if(supported, n++; if(Qp > Q, bad++)) \
  ) \
));
check(bad == 0 && n > 0, "nleg_balance_maximizes");
printf("     [sample] supported three-leg splits = %d\n", n);

\\ The balanced split itself supports Q and no off-cap mint does.
over = 0;
for(i=1, 3, \
  den = cpd(xs[i], ks[i], star[i]); \
  if(Q*rs[i]*den != cpn(ys[i], ks[i], star[i]), over++));
check(over == 0, "constructed legs are tight at Q");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("10_leontief: FAILURES present"), print("10_leontief: all probes OK"));
quit(1 - (fail == 0));
