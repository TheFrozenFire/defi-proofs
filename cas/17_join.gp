\\ 17_join.gp
\\ Integer witnesses for DeFiProofs.fit.Join.
\\ Theorems: linear_kink_cross, hyp_values_meet, hyp_join_slopes.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ Pieces (0,0)-(2,10) and (2,10)-(5,13). Left slope 5, right slope 1.
\\ v=1 sits on the left chord at height 5. w=4 sits on the right at 12.
check(5*(2-0) == 0*(2-1) + 10*(1-0), "left chord");
check(12*(5-2) == 10*(5-4) + 13*(4-2), "right chord");
check((13-10)*(2-0) <= (10-0)*(5-2), "the kink slope falls");
check((12-10)*(2-1) <= (10-5)*(4-2), "a cross secant falls");
\\ The join itself: both sides of the cross inequality are zero.
check((12-10)*(2-2) == 0 && (10-10)*(4-2) == 0, "a secant that starts at the kink is zero on the left");

\\ Hyperbolas A=12,B=6 and A=9,B=3 meet at input 6, output 6.
A1 = 12; B1 = 6; A2 = 9; B2 = 3; c = 6; y = 6;
check(y*(B1+c) == A1*c, "left hyperbola at the join");
check(y*(B2+c) == A2*c, "right hyperbola at the join");
check(A1*(B2+c) == A2*(B1+c), "the cleared parameters meet");
check(A2*B2*((B1+c)*(B1+c)) <= A1*B1*((B2+c)*(B2+c)), "left end-slope is at least the right start-slope");
\\ v=2 on the left, w=8 on the right.
check(A2*B2*((B1+2)*(B1+c)) <= A1*B1*((B2+c)*(B2+8)), "cross secant of the two hyperbolas falls");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("17_join: FAILURES present"), print("17_join: all probes OK"));
quit(1 - (fail == 0));
