= Design of continuations and effects

== Proviledged cleanup method

Currently we have, sadly, privileged cleanups, which forced us to create the multi-method continuation, and invented some infrastructures for it. But trying to extend/generalize it, again, sadly, faces many more problems.

We have ping-pong continuations, i.e. the handler and the body can freely create and send the continuations to each other, which involves bidirectional constraints, and what's worse, the constraints are determined by the control flow, thus for static typing, this is the classical session type problem, which either requires a fixed interface set that doesn't fit the actual session, or introducing a complex protocol that's analogous to the actual control flow, and inevitably introducing SMT solvers for the high-order constraints.

On the other hand, other cleanup implementations also have problems:

- rust/c++: no general effects, but effectful operations like exceptions/panics would terminate the descruction and the process. However our system is similar to the c++ coroutines idea of providing a specialized cleanup function.
- koka/ocaml/etc.: no linear resources at all, and relies on gc
- racket: uses in to replay the resource creation, which is... too math idealism, and inefficient.
