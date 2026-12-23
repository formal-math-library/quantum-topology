/-
The universal invariant of links for a ribbon Hopf algebra.
-/
import Canon.Published3.Hopf.BeadDecoration
import Canon.Published3.Hopf.UniversalQuantumTrace

/-!
# The universal invariant of links

Let `A` be a ribbon Hopf algebra, and let `A ⧸ N` be the module of coinvariants of its adjoint
action.  A link with `n` components is a tangle without arcs, and its universal invariant is an
element of the `n`-th tensor power of `A ⧸ N`.

* `Published3.universalLinkInvariant k R v w g`: the universal invariant of the link drawn by `w`.
-/

open TensorProduct

namespace Published3

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The **universal invariant** `J_L` of an ordered and directed framed link `L` with `n`
components, for a ribbon Hopf algebra `A` with universal R-matrix `R`, ribbon element `v` and
balancing element `κ`.  It is the universal invariant of `L` as a tangle without arcs
(`Published3.universalTangleInvariant`), an element of `A^{⊗ 0} ⊗ (A ⧸ N)^{⊗ n}`, seen in
`(A ⧸ N)^{⊗ n}`: `J_L = ∑ tr_q (κ⁻¹ x₁) ⊗ ⋯ ⊗ tr_q (κ⁻¹ xₙ)`, where `xᵢ` is the product of the
elements that are put on the `i`-th component of a diagram of `L`, and `tr_q` is the universal
quantum trace.

The diagram is the sliced word `w` with its blackboard framing, and `g i` is a point of the `i`-th
component, an end at which the component enters a piece of the diagram.  It gives the direction of
the component and the place from which the component is read; `J_L` does not depend on this place.

See more: habiro-bottom-tangles p.43
See more: habiro-bottom-tangles p.44
See more: cks-relation-between-wrt p.4
Convention: `R`, `v` are any elements and inverses are `Ring.inverse`; if `w` is not a link diagram or `g` does not give one point on every component, the same formula is taken. -/
noncomputable def universalLinkInvariant (R : A ⊗[k] A) (v : A)
    (w : List (List Diagram.Elementary)) {n : ℕ} (g : Fin n → ℕ × Bool × ℕ) :
    PiTensorProduct k (fun _ : Fin n => A ⧸ adjointRelations k A) :=
  TensorProduct.lid k _ (TensorProduct.map (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap
    LinearMap.id (universalTangleInvariant k R v w Fin.elim0 g))

end Published3
