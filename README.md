# beaver-foundations

Formalizing Busy Beaver values in weak arithmetical theories (such as $I\Delta_0$, $\mathsf{EFA}$, $I\Sigma_1$) using Lean 4 and [`FormalizedFormalLogic/Foundation`](https://github.com/FormalizedFormalLogic/Foundation).

## Auditability

To minimize the trusted surface area for auditors, the general problem statement (`BeaverFoundations/Statement.lean`) is kept in a dedicated file containing **only definitions**—no proofs or lemmas—built as directly as possible on top of `Foundation`'s standard definitions of first-order arithmetic and provability. Individual `BB(n)` proofs live in separate files (e.g., `BeaverFoundations/BB1.lean`).
