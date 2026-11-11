\\ 12_bisect.gp
\\ Integer witnesses for DeFiProofs.search.Bisect.
\\ Theorems: basket_backward_monotone (cp_backward_monotone is
\\ proved in DeFiProofs.curve.ConstantProduct),
\\ threshold_exists, bisection_shrinks_the_bracket, joint_threshold_is_min.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

bad = 0; n = 0;
for(x=0, 3, for(y=0, 4, for(k=0, 3, for(q1=0, y, for(q2=q1, y, n++; if(x*q1*(k*(y-q2)) > x*q2*(k*(y-q1)), bad++))))));
check(bad == 0 && n > 0, "cp_backward_monotone");

bad = 0; n = 0;
for(x=0, 3, for(y=0, 6, for(k=0, 2, for(r=0, 3, for(Q1=0, 3, for(Q2=Q1, 3, if(Q2*r <= y, n++; if(x*(Q1*r)*(k*(y-Q2*r)) > x*(Q2*r)*(k*(y-Q1*r)), bad++))))))));
check(bad == 0 && n > 0, "basket_backward_monotone");

\\ cost(Q) = Q^2 is strictly increasing on nonnegative Q.
\\ B = 50, so Q* = 7 because 49 <= 50 < 64.
cost(q) = q*q;
B = 50; lo = 0; hi = 20;
while(hi > lo+1, mid = (lo+hi)\2; if(cost(mid) <= B, lo = mid, hi = mid));
check(lo == 7 && cost(lo) <= B && B < cost(lo+1), "bisection reaches the threshold");
check(hi - lo == 1, "bracket shrinks to a unit gap");

\\ Two budgets. I1(Q)=2Q stops at 5, I2(Q)=3Q stops at 3, joint Q* is 3.
Q1 = 5; Q2 = 3; Q = min(Q1, Q2);
check(2*Q <= 10 && 3*Q <= 10 && (10 < 2*(Q+1) || 10 < 3*(Q+1)), "joint_threshold_is_min");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("12_bisect: FAILURES present"), print("12_bisect: all probes OK"));
quit(1 - (fail == 0));
