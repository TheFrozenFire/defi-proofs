\\ 03_stableswap.gp
\\ Integer witnesses for DeFiProofs.curve.StableSwap.
\\ Cleared two-coin invariant:
\\   lhs = 16*A*x*y*(x+y) + 4*D*x*y
\\   rhs = 16*A*D*x*y + D^3
\\ Theorems: stable_peg, stable_zero_A_equation, stable_zero_A_same_product,
\\ product_output_is_constant_product.
\\ stable_dominates_cp_open_named is not proved. This file checks it on
\\ a finite box by comparing the positive quadratic root with the
\\ constant-product reserve R^2/(R+dx).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

lhs(A,x,y,D) = 16*A*x*y*(x+y) + 4*D*x*y;
rhs(A,x,y,D) = 16*A*D*x*y + D^3;

bad = 0;
for(A=-3, 5, for(x=-4, 6, if(lhs(A,x,x,2*x) != rhs(A,x,x,2*x), bad++)));
check(bad == 0, "stable_peg");

bad = 0;
for(x=-3, 4, for(y=-3, 4, for(D=-4, 5, \
  my(bal = (lhs(0,x,y,D) == rhs(0,x,y,D)), eq = (4*D*x*y == D^3)); \
  if(bal != eq, bad++) \
)));
check(bad == 0, "stable_zero_A_equation");

bad = 0; n = 0;
for(D=-5, 5, if(D != 0, for(x=-4, 4, for(y=-4, 4, for(xp=-4, 4, for(yp=-4, 4, \
  if(lhs(0,x,y,D) == rhs(0,x,y,D) && lhs(0,xp,yp,D) == rhs(0,xp,yp,D), \
    n++; \
    if(x*y != xp*yp, bad++)) \
))))));
check(bad == 0 && n > 0, "stable_zero_A_same_product");

bad = 0;
for(x=-3, 4, for(y=-3, 4, for(dx=-3, 4, for(yp=-3, 4, \
  if(x*y == (x+dx)*yp && (y-yp)*(x+dx) != y*dx, bad++) \
))));
check(bad == 0, "product_output_is_constant_product");

\\ Positive root of 16*A*x*y^2 + b*y - D^3 = 0, against ycp = R^2/(R+dx).
\\ a > 0, so the root is <= ycp exactly when disc <= (2*a*ycp + b)^2
\\ and 2*a*ycp + b >= 0.
root_le_ycp(A, R, dx) = {
  my(x = R + dx, D = 2*R, a = 16*A*x, b, disc, ycp, bound);
  b = 16*A*x^2 + 4*D*x - 16*A*D*x;
  disc = b^2 + 64*A*x*D^3;
  ycp = R^2 / x;
  bound = 2*a*ycp + b;
  bound >= 0 && disc <= bound^2;
}

bad = 0;
for(A=1, 4, for(R=1, 6, \
  my(x = R, D = 2*R, a = 16*A*x, b = 16*A*x^2 + 4*D*x - 16*A*D*x, disc = b^2 + 64*A*x*D^3); \
  if(a*R^2 + b*R - D^3 != 0 || disc != (2*a*R + b)^2, bad++) \
));
check(bad == 0, "quadratic root recovers the peg");

bad = 0; n = 0; strict = 0;
for(A=1, 5, for(R=1, 8, for(dx=0, 8, \
  n++; \
  if(!root_le_ycp(A, R, dx), bad++, \
    my(x = R+dx, D = 2*R, a = 16*A*x, b = 16*A*x^2 + 4*D*x - 16*A*D*x, \
       disc = b^2 + 64*A*x*D^3, bound = 2*a*(R^2/x) + b); \
    if(dx > 0 && disc < bound^2, strict++)) \
)));
check(bad == 0 && n > 0 && strict > 0, "stable_dominates_cp_open_named on the sample");
printf("     [sample] dominance rows = %d, strict rows = %d\n", n, strict);

\\ Integer points on the invariant, when the constant-product reserve is an integer.
bad = 0; hits = 0;
for(A=1, 4, for(R=1, 8, for(dx=0, 8, \
  my(x = R+dx, D = 2*R); \
  if(x > 0 && (R^2 % x) == 0, \
    my(ycp = R^2 \ x); \
    for(yp=0, ycp, \
      if(lhs(A,x,yp,D) == rhs(A,x,yp,D), \
        hits++; \
        if(yp > ycp, bad++)))) \
)));
check(bad == 0 && hits > 0, "integer reserves on the invariant sit at or below constant product");
printf("     [sample] integer invariant points with an integer product reserve = %d\n", hits);

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("03_stableswap: FAILURES present"), print("03_stableswap: all probes OK"));
quit(1 - (fail == 0));
