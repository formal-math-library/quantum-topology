/-
The pull-back of a group cocycle to the base of a principal bundle with discrete structure group.
-/
import Canon.FiniteGauge.CharClass
import Canon.Lemmas.FiniteGauge.CharClass

/-!
# The pull-back of a group cocycle to the base of a principal bundle

Let `α` be a cocycle of degree `n` of a group `Γ` with values in the circle group, and `P` a
principal `Γ`-bundle over a space `X`.  The action of finite gauge theory is the value on the
fundamental class of the pull-back of `α` along a classifying map of `P`.  In the simplicial
model of the classifying space, the nerve of `Γ`, the `n`-simplices are the `n`-tuples of group
elements, so that `α` is a cochain of it, and a choice of a point in every fibre of `P` is a
classifying map: it sends a singular simplex of `X` to the tuple of the transports of `P` along
the successive edges of the simplex.

## Main definitions

* `Published2.FiniteGauge.pullbackCocycle P α hα S`: the pull-back of `α` along the classifying
  map of the points `S`, a singular cocycle of `X`.
-/

universe u v

namespace Published2.FiniteGauge

open _root_.FiniteGauge

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The **pull-back `F̄^*α` of a group cocycle along a classifying map** of a principal
`Γ`-bundle `P` over a space `X`: a singular cocycle of `X` with values in the circle group.

Here `α` is a cocycle of `Γ` of degree `n` with values in the circle group, with the trivial
action of `Γ`, and the classifying map `F̄` is given by a choice `S` of a point in every fibre
of `P`.  On a singular `n`-simplex of `X` with vertices `x₀, …, xₙ` the pull-back has the value
`α (g₁, …, gₙ)`, where `gᵢ` is the label of the edge from `xᵢ₋₁` to `xᵢ`: the lift of this edge
to the total space that starts at the point `S xᵢ₋₁` ends at the point `e` with `e · gᵢ = S xᵢ`.

See more: freed-quinn-finite-gauge-group p.5
See more: freed-quinn-finite-gauge-group p.6
Convention: the classifying space is the nerve of `Γ`, whose `n`-simplices are the `n`-tuples of group elements, so a classifying map is a choice of a point in every fibre and a cocycle a function of `n` group elements; `Γ` is any discrete group and `X` any space; the circle group is written additively. -/
noncomputable def pullbackCocycle (P : PrincipalBundleB Γ X) {n : ℕ} (α : (Fin n → Γ) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) α) (S : ∀ x, P.proj ⁻¹' {x}) :
    AlgebraicTopology.singularCocyclesB ℤ X (Additive Circle) n :=
  ⟨fun σ => Additive.ofMul
      (α fun i => P.transport S (SingularSimplex.vertexPath σ i.castSucc i.succ)),
    P.transportCochain_mem_singularCocycles S hα⟩

end Published2.FiniteGauge
