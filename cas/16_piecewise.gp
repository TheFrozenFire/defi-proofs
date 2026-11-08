\\ 16_piecewise.gp
\\ Integer witnesses for DeFiProofs.fit.Piecewise.
\\ Theorems: concave_above_chord, interpolant_under_concave,
\\ inverse_on_piece, swap_slopes_rise, flat_tail_slope,
\\ flat_above_capacity, origin_extension.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ Knots (0,0), (2,10), (6,16). Slopes 5 then 3/2.
check((16-10)*(2-0) <= (10-0)*(6-2), "secants fall");
check((2-0)*(16-10) <= (6-2)*(10-0), "swapped slopes rise");
\\ Chord of the outer knots at input 2 is 16/3, under the knot at height 10.
check(0*(6-2) + 16*(2-0) <= 10*(6-0), "chord under a concave curve");
\\ Inverse of output 5 on the first piece is input 1.
check(1*(10-0) == 0*(10-0) + (2-0)*(5-0), "inverse on a piece");
check(5*(2-0) == 0*(2-1) + 10*(1-0), "forward chord recovers that output");

\\ Flat tail of width 3 at height 10. Output 11 is above capacity.
check((10-10)*(6-2) <= (10-0)*3, "a flat tail has slope zero");
check(10*3 == 10*3, "both ends of the tail quote the same output");
check(11*3 != 10*3, "an output above the tail is not a quote");

\\ Origin extension keeps concavity when the first secant is steepest.
check(16*2 <= 10*6, "origin secant is at least the next slope");
check(40*2 > 10*6, "a steeper second piece is not an origin extension");
check((40-10)*(2-0) > (10-0)*(6-2), "that second piece's slope rises");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("16_piecewise: FAILURES present"), print("16_piecewise: all probes OK"));
quit(1 - (fail == 0));
