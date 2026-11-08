\\ 19_merge.gp
\\ Integer witnesses for DeFiProofs.fit.Merge.
\\ Theorems: cap_increment_bounded, exchange_gain, greedy_dominates_split,
\\ greedy_knots_concave, pointwise_max_values, pointwise_max_kinks_up.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ One cap of slope 5. Growing the input by 4 raises the output by at most 20.
check(5*min(3+4, 5) - 5*min(3, 5) <= 5*4, "a cap grows by at most slope times the input step");
check(5*(2+3) + 3*(4-3) - (5*2 + 3*4) == (5-3)*3, "exchanging one unit onto the steeper slope gains the slope gap");

\\ Steeper cap slope 5 width 2, then slope 3 width 2, at input 4.
sF = 5; a = 2; sG = 3; b = 2; x = 4;
greedy = sF*min(x, a) + sG*min(max(x-a, 0), b);
worst = 0;
for(u=0, 6, for(v=0, 6, if(u+v <= x, worst = max(worst, sF*min(u, a) + sG*min(v, b)))));
check(greedy == 16, "greedy output of the two caps");
check(worst <= greedy, "every split pays at most the greedy merge");
check((16-10)*(2-0) <= (10-0)*((2+2)-2), "the greedy knots are concave");

\\ F is flat after input 1. G is the line of slope 4.
\\ Pointwise max at 0, 1, 2, 3 is 0, 10, 10, 12. Slopes 10, 0, 2.
check(max(0,0) == 0 && max(10,4) == 10 && max(10,8) == 10 && max(10,12) == 12, "pointwise max values");
check((10-0)*(1-0) >= (10-10)*(2-1), "the max falls on its first piece");
check((12-10)*(2-1) > (10-10)*(3-2), "the max kinks upward");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("19_merge: FAILURES present"), print("19_merge: all probes OK"));
quit(1 - (fail == 0));
