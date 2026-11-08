\\ 18_minorant.gp
\\ Integer witnesses for DeFiProofs.fit.Minorant.
\\ Theorems: sample_slopes_rise, ray_is_concave, greedy_is_concave,
\\ ray_and_greedy_incomparable, no_pointwise_greatest_minorant,
\\ binding_average_is_seven, ray_meets_capacity, greedy_below_capacity.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ Samples (0,0), (1,15), (2,18), (3,21), (4,60). The last slope rises.
check((60-21)*(3-2) > (21-18)*(4-3), "the sample slope rises");
check((14-7)*(1-0) <= (7-0)*(2-1), "the ray of slope 7 is concave");
check((28-21)*(3-2) <= (21-14)*(4-3), "the ray's last slope does not rise");
check((18-15)*(1-0) <= (15-0)*(2-1), "the greedy cap is concave at the start");
check((24-21)*(3-2) <= (21-18)*(4-3), "the greedy cap's last slope does not rise");
check(7 <= 15 && 14 <= 18 && 21 <= 21 && 28 <= 60, "the ray sits under the samples");
check(15 <= 15 && 18 <= 18 && 21 <= 21 && 24 <= 60, "the greedy cap sits under the samples");
check(7 < 15 && 24 < 28, "the two minorants are incomparable");
check(21*1 <= 15*3 && 21*2 <= 18*3 && 21*3 <= 21*3 && 21*4 <= 60*3, "every sample average is at least 7");
check(28*3 == 21*4, "the ray meets the binding average");
check(24*3 < 21*4, "the greedy cap is below that capacity");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("18_minorant: FAILURES present"), print("18_minorant: all probes OK"));
quit(1 - (fail == 0));
