= Design of continuations and effects

== Proviledged cleanup method

Currently we have, sadly, privileged cleanups, which forced us to create the multi-method continuation, and invented some infrastructures for it. But trying to extend/generalize it, again, sadly, faces many more problems.

We have ping-pong continuations, i.e. the handler and the body can freely create and send the continuations to each other, which involves bidirectional constraints, and what's worse, the constraints are determined by the control flow, thus for static typing, this is the classical session type problem, which either requires a fixed interface set that doesn't fit the actual session, or introducing a complex protocol that's analogous to the actual control flow, and inevitably introducing SMT solvers for the high-order constraints.

On the other hand, other cleanup implementations also have problems:

- rust/c++: no general effects, but effectful operations like exceptions/panics would terminate the descruction and the process. However our system is similar to the c++ coroutines idea of providing a specialized cleanup function.
- koka/ocaml/etc.: no linear resources at all, and relies on gc
- racket: uses in to replay the resource creation, which is... too math idealism, and inefficient.

Therefore... That's the conclusion:

= Sugars

== Drop

Rust drop has the problem that, if passing by value to drop, drop has to either be priviledged to check whether the value is properly dropped, or rely on correct code by the user to avoid inf loops in drop body, bringing the pass by ref design of drop, and many problems along with it.

Luckily, irinquia has linear types, and simply limiting the drop value be linear resolves the problem: the value has to be used, or typck would be mad. And so that auto drop can be implemented too, making affine values truly affine, i.e. can be trivially dropped without running any code, and linear resources possible to be used affinely.
