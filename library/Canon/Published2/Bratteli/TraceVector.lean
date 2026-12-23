/-
The trace vector of a trace on a finite-dimensional star-algebra.
-/
import Canon.LambdaLattice.PrincipalGraph

/-!
# Trace vectors

The simple summands of a finite-dimensional C*-algebra, which are the vertices of one level of a
Bratteli diagram, correspond to the classes of its minimal projections.  A trace has the same value
on all minimal projections of a class.  So it gives a number to each vertex, and these numbers
determine it.

## Main definitions

* `Published2.Bratteli.MinimalClass B`: the classes of minimal projections of the star-algebra `B`.
* `Published2.Bratteli.traceVector B tr h`: the values of the trace `tr` on these classes.
-/

namespace Published2.Bratteli

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The classes of minimal projections of the star-algebra `B`.  A projection `p ≠ 0` of `B` is
minimal if `p x p` is a multiple of `p` for every `x` in `B`, and two projections `p` and `q` are
in one class if `p = v* v` and `q = v v*` for some `v` in `B`.  For a finite-dimensional C*-algebra
these classes are its simple summands.

See more: standard textbooks -/
def MinimalClass (B : StarSubalgebra ℂ 𝔄) : Type _ :=
  Quot fun p q : {p : 𝔄 // LambdaLattice.IsMinimalProjection B p} =>
    LambdaLattice.ProjectionEquiv B p.1 q.1

/-- The *trace vector* of a trace `tr` on the star-algebra `B`, a linear functional with
`tr (x y) = tr (y x)` on `B`: its entry at a class of minimal projections is the value of the trace
on the projections of the class.

See more: jones-penneys-embedding-theorem-finite p.15
Convention: the trace may be any tracial functional, positive and normalised or not. -/
def traceVector (B : StarSubalgebra ℂ 𝔄) (tr : 𝔄 →ₗ[ℂ] ℂ)
    (h : ∀ x ∈ B, ∀ y ∈ B, tr (x * y) = tr (y * x)) : MinimalClass B → ℂ :=
  Quot.lift (fun p => tr p.1) fun p q ⟨v, hv, hp, hq⟩ => by
    rw [← hp, ← hq, h _ (star_mem hv) _ hv]

end Published2.Bratteli
