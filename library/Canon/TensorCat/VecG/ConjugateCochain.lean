/-
Conjugates of twisted group algebras and of their cochains.
-/
import Canon.CategoryTheory.Monoidal.ConjugateMon
import Canon.Lemmas.TensorCat.VecG.Rigid
import Canon.TensorCat.VecG.TwistedGroupAlgebra
import Mathlib.Algebra.Group.End

/-!
# Conjugate cochains

Let `ω` be a 3-cocycle on a group `G` with values in the units of a field, `g` an element of `G`
and `δ_g` its one-dimensional object of `Vec_G^ω`, with dual `δ_g^* = δ_{g⁻¹}`.

* `TensorCat.VecG.conjugateAlgebra g A`: the algebra `δ_g^* ⊗ A ⊗ δ_g`.
* `TensorCat.VecG.conjugateCochain ω g ψ hL`: for a cochain `ψ` on a subgroup `L` its conjugate
  on `g⁻¹ L g`: `ψ` at the conjugated arguments times a product of values of `ω`. Its twisted
  group algebra is isomorphic to `δ_g^* ⊗ A(L, ψ) ⊗ δ_g`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type} [Group G]

variable {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The conjugate `δ_g^* ⊗ A ⊗ δ_g` of an algebra `A` of `Vec_G^ω`, with the dual
`δ_g^* = δ_{g⁻¹}`: the product inserts the evaluation `δ_g ⊗ δ_g^* ⟶ 𝟙` and multiplies in `A`,
and the unit is the coevaluation `𝟙 ⟶ δ_g^* ⊗ δ_g` followed by the unit of `A`.

See more: egno-tensor-categories p.304
Convention: conjugation is by the dual on the left, so the object is `δ_g^* ⊗ A ⊗ δ_g` with `δ_g^* = δ_{g⁻¹}` and a basis vector of degree `a` of `A` gets degree `g⁻¹ a g`; the coevaluation is the identity on basis vectors and the evaluation is the scalar for which the zigzag identities hold. -/
def conjugateAlgebra (g : G) (A : Mon (VecG k ω)) : Mon (VecG k ω) :=
  letI := exactPairingLeft (single k ω g)
  conjugateMon (dual (single k ω g)) (single k ω g) A.X

variable (ω)

theorem conj_mem {L L' : Subgroup G} {g : G}
    (hL : L' ≤ L.map (MulAut.conj g⁻¹).toMonoidHom) (a : L') : g * a * g⁻¹ ∈ L := by
  obtain ⟨x, hx, hxa⟩ := hL a.2
  rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hxa
  rw [← hxa]
  simpa [mul_assoc] using hx

/-- The conjugate `ψ_g` of a 2-cochain `ψ` on a subgroup `L`, on a subgroup `L'` of `g⁻¹ L g`: at
`(a, b)` it is `ψ (g a g⁻¹) (g b g⁻¹)` times the inverse of
`Υ_g (a, b) = ω (g a g⁻¹, g b g⁻¹, g) ω (g, a, b) / ω (g a g⁻¹, g, b)`; so `ψ ↦ ψ_g` sends cochains
that make `A(L, ψ)` associative to cochains that make `A(L', ψ_g)` associative. In terms of
`μ = ψ⁻¹` it is `μ ↦ μ^g Υ_g`. The correcting factor depends on `ω`, `g`, `a` and `b` alone and
is `1` for `ω = 1`.

See more: naidu-nikshych-lagrangian-subcategories-braided p.8
See more: egno-tensor-categories p.304
Convention: EGNO's coboundary sign is taken, associativity of `A(L, ψ)` (9.15): `ψ(a,b) ψ(ab,c) = ω(a,b,c) ψ(b,c) ψ(a,bc)`; Naidu–Nikshych's `δ²μ = ω` is this for `μ = ψ⁻¹`, so their `μ^g Υ_g` reads `ψ^g / Υ_g`; `L` is any subgroup; EGNO's bare `ψ^g` lacks the `ω`-factor. -/
def conjugateCochain {L L' : Subgroup G} (g : G) (ψ : L → L → kˣ)
    (hL : L' ≤ L.map (MulAut.conj g⁻¹).toMonoidHom) : L' → L' → kˣ :=
  fun a b => ψ ⟨g * a * g⁻¹, conj_mem hL a⟩ ⟨g * b * g⁻¹, conj_mem hL b⟩ *
    (ω.1 (g * a * g⁻¹) g b * (ω.1 g a b * ω.1 (g * a * g⁻¹) (g * b * g⁻¹) g)⁻¹)

end VecG

end TensorCat
