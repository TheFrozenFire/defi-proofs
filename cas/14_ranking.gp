\\ 14_ranking.gp
\\ Integer witnesses for DeFiProofs.search.Ranking.
\\ Theorems: capacity_efficiency_diverge, multileg_beats_direct,
\\ candidate_order_irrelevant, dropping_a_better_candidate_loses.

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

cpn(y,k,dx) = y*k*dx;
cpd(x,k,dx) = x + k*dx;
hnum(y1,k1,y2,k2,dx) = y2*k2*y1*k1*dx;
hden(x1,k1,x2,y1,k2,dx) = x2*(x1 + k1*dx) + k2*y1*k1*dx;

\\ Deep pool A (1000, 100), generous pool B (10, 20).
xA=1000; yA=100; kA=1; xB=10; yB=20; kB=1; small=10; large=1000;
check(yB < yA, "deep pool has the larger output reserve");
check(cpn(yB,kB,small)*cpd(xA,kA,small) > cpn(yA,kA,small)*cpd(xB,kB,small), "generous pool wins the small trade");
check(cpn(yA,kA,large)*cpd(xB,kB,large) > cpn(yB,kB,large)*cpd(xA,kA,large), "deep pool wins the large trade");

\\ Direct (100, 10) versus two hops (10, 10) then (10, 50), input 10.
x=100; y=10; k=1; dx=10; x1=10; y1=10; k1=1; x2=10; y2=50; k2=1;
check(hnum(y1,k1,y2,k2,dx)*cpd(x,k,dx) > cpn(y,k,dx)*hden(x1,k1,x2,y1,k2,dx), "multileg_beats_direct");

check(max(3, 7) == max(7, 3), "candidate_order_irrelevant");
check(max(3, 3) < max(3, 7), "dropping_a_better_candidate_loses");

printf("%d ok, %d fail\n", ok, fail);
if(fail, print("14_ranking: FAILURES present"), print("14_ranking: all probes OK"));
quit(1 - (fail == 0));
