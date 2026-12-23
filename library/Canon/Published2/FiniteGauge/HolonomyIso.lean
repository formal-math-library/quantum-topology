/-
The isomorphism of two principal bundles with chosen points and the same holonomy.
-/
import Canon.FiniteGauge.Holonomy
import Canon.Lemmas.FiniteGauge.Sections

/-!
# The isomorphism of based principal bundles with the same holonomy

Over a path-connected and locally path-connected space a principal `Γ`-bundle with a chosen point
over the base point is determined by its holonomy: two such bundles with the same holonomy have a
unique isomorphism that carries the chosen point of the first to that of the second.

## Main definitions

* `Published2.FiniteGauge.isoOfHolonomyEq`: this isomorphism.
-/

universe u v

open CategoryTheory FiniteGauge.PrincipalBundleB

namespace Published2.FiniteGauge

open _root_.FiniteGauge

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] {x : X} {P Q : PrincipalBundleB Γ X} {e : P.proj ⁻¹' {x}}
  {e' : Q.proj ⁻¹' {x}}

/-- Two principal bundles with chosen points over one point of the base and with the same holonomy
at these points have exactly one isomorphism that carries the first point to the second. -/
theorem existsUnique_iso_apply_eq (h : P.holonomy e = Q.holonomy e') :
    ∃! φ : P ≅ Q, φ.hom.toFun e = e' := by
  obtain ⟨φ, hφ⟩ := (exists_hom_apply_eq_smul_iff P Q e e' 1).2 fun γ => by
    rw [h, one_mul, inv_one, mul_one]
  rw [MulOpposite.op_one, one_smul] at hφ
  have := isIso_hom φ
  exact ⟨asIso φ, hφ, fun ψ hψ => Iso.ext (hom_ext_of_apply_eq _ _ e (hψ.trans hφ.symm))⟩

/-- **The isomorphism of two based principal bundles with the same holonomy.**  Let `P` and `Q` be
principal `Γ`-bundles over a path-connected and locally path-connected space `X`, with points `e` of
`P` and `e'` of `Q` over the same point `x` of `X`.  If the holonomy homomorphisms `π₁(X, x) → Γ` of
`P` at `e` and of `Q` at `e'` are equal, there is exactly one isomorphism from `P` to `Q` which
carries `e` to `e'`, and this is it.

See more: freed-quinn-finite-gauge-group p.14
Convention: over any path-connected and locally path-connected space, where the source has the circle; `Γ` is any group with the discrete topology. -/
noncomputable def isoOfHolonomyEq (h : P.holonomy e = Q.holonomy e') : P ≅ Q :=
  (existsUnique_iso_apply_eq h).choose

end Published2.FiniteGauge
