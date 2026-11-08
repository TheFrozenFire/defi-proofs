\\ 15_hyperbola.gp
\\ Integer witnesses for DeFiProofs.fit.Hyperbola.
\\ Theorems: hyp_below_asymptote, hyp_monotone, hyp_strict_mono,
\\ hyp_secant_identity, hyp_three_concave, hyperbola_third_point,
\\ hyperbola_off_curve, hyp_backward, two_point_backward,
\\ hyp_backward_monotone.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ Curve y*(6+x) = 12*x. Points (2,3), (3,4), (6,6).
A = 12; B = 6;
check(3*(B+2) == A*2, "on the curve at input 2");
check(4*(B+3) == A*3, "on the curve at input 3");
check(6*(B+6) == A*6, "on the curve at input 6");
check(4 < A, "output stays under the asymptote");
check(A*2*(B+3) <= A*3*(B+2), "forward map is monotone");
check(A*2*(B+3) < A*3*(B+2), "forward map is strictly monotone");
check((4-3)*(B+2)*(B+3) == A*B*(3-2), "secant identity");
check((6-4)*(3-2) <= (4-3)*(6-3), "three points on one hyperbola are concave");

\\ Cleared parameters of the endpoints (2,3) and (6,6).
x1 = 2; y1 = 3; x2 = 6; y2 = 6;
D = x2*y1 - x1*y2;
N = x1*x2*(y2-y1);
AA = y1*y2*(x2-x1);
Q(x) = N + D*x;
P(x) = x*AA;
check(D > 0 && N > 0 && AA > 0, "two rising samples give positive parameters");
check(4*Q(3) == P(3), "the middle sample lies on the cleared curve");
check(5*Q(3) != P(3), "one unit off the curve, the residual is nonzero");
check(3*(A-4) == 4*B, "backward map at output 4");
check(3*(AA - 4*D) == 4*N, "cleared backward map at output 4");
check(3*B*(A-4) <= 4*B*(A-3), "backward map is monotone");
check(3*B*(A-4) < 4*B*(A-3), "backward map is strictly monotone below the asymptote");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("15_hyperbola: FAILURES present"), print("15_hyperbola: all probes OK"));
quit(1 - (fail == 0));
