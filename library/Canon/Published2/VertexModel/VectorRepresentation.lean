/-
The vertex models of the vector representations of the orthogonal and symplectic quantum groups.
-/
import Canon.Published2.VertexModel
import Canon.YangBaxter.VectorRep

/-!
# The vertex models of the vector representations

The vector representations of the quantum groups of `so_N` and `sp_N` are their own duals, so that
the Reshetikhin–Turaev invariants that they give do not need directions on the strands.  They are
the state sums of the vertex models of this file, and specialisations of the Kauffman polynomial in
its Dubrovnik form.

* `Published2.VertexModel.vectorRepresentation ε N q`: the vertex model.
-/

namespace Published2.VertexModel

open Diagram YangBaxter

/-- The **vertex model of the vector representation** `V` of the quantum group of the orthogonal Lie
algebra `so_N` (for `ε = 1`) or of the symplectic Lie algebra `sp_N` (for `ε = -1` and `N` even),
with parameter `q`.  The labels are the indices of the basis `e₀, …, e_{N-1}` of `V`.  The crossings
have the braiding of `V ⊗ V` and its inverse as their operators.  A minimum has the invariant vector
`∑ γ_i • e_{i'} ⊗ e_i`, and a maximum the invariant bilinear form, whose values are `1 / γ_i` at
`e_i ⊗ e_{i'}` and zero at the other pairs; here `i' = N - 1 - i` and `γ = vectorWeight ε N q`.

See more: cdm-vassiliev-book p.54
See more: cdm-vassiliev-book p.60
See more: Isaev, Lectures on quantum groups and Yang-Baxter equations, arXiv:2206.08902, Section 3.10
(after Reshetikhin, Takhtajan and Faddeev, 1990)
Convention: the source takes the vector representation of `sl_2` as its example; `q` is an element of a field, not zero and with `q ^ 2 ≠ 1`, and other values of `q` as well as odd `N` for `ε = -1` get the values of the same formulas, without a meaning. -/
noncomputable def vectorRepresentation {K : Type*} [Field K] (ε : ℤˣ) (N : ℕ) (q : K) :
    VertexModel (Fin N) K where
  weight
    | .id => fun (x y : Fin 1 → Fin N) => if x 0 = y 0 then 1 else 0
    | .crossPos => fun (x y : Fin 2 → Fin N) => vectorBraiding ε N q (x 0, x 1) (y 0, y 1)
    | .crossNeg => fun (x y : Fin 2 → Fin N) => (vectorBraiding ε N q)⁻¹ (x 0, x 1) (y 0, y 1)
    | .max => fun _ (y : Fin 2 → Fin N) =>
      if y 1 = Fin.rev (y 0) then (vectorWeight ε N q (y 0))⁻¹ else 0
    | .min => fun (x : Fin 2 → Fin N) _ =>
      if x 0 = Fin.rev (x 1) then vectorWeight ε N q (x 1) else 0
  weight_id _ _ := rfl

end Published2.VertexModel
