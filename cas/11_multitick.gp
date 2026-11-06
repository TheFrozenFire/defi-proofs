\\ 11_multitick.gp
\\ Integer witnesses for DeFiProofs.curve.MultiTick.
\\ Theorems: kink_second_tick_under_tangent,
\\ kink_bound_fails_when_slope_rises.
\\ cp_num = y*k*e, cp_den = x + k*e.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

cpn(y, k, dx) = y*k*dx;
cpd(x, k, dx) = x + k*dx;

\\ The Rocq witness: next spot steeper, tangent bound fails.
x0=10; y0=10; k0=1; W=10; x1=1; y1=10; k1=1; e=1;
M = cpd(x0,k0,W)^2;
check(y0*k0*x0*x1 < y1*k1*M, "rising slope beats the ending tangent");
check(y0*k0*x0*e*cpd(x1,k1,e) < cpn(y1,k1,e)*M, "kink_bound_fails_when_slope_rises");

bad = 0; n = 0;
for(x0=0, 3, for(y0=0, 3, for(k0=0, 2, for(W=0, 3, for(x1=1, 3, for(y1=0, 3, for(k1=0, 2, for(e=0, 3, my(M = cpd(x0,k0,W)^2); if(y1*k1*M <= (y0*k0*x0)*x1, n++; if(cpn(y1,k1,e)*M > (y0*k0*x0)*e*cpd(x1,k1,e), bad++))))))))));
check(bad == 0 && n > 0, "kink_second_tick_under_tangent");
printf("     [sample] non-increasing kink rows = %d\n", n);

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("11_multitick: FAILURES present"), print("11_multitick: all probes OK"));
quit(1 - (fail == 0));
