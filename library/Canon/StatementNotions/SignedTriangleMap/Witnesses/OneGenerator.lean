/-
The maps between two hat groups with one generator.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.ScalarMaps
import Canon.Models.StatementNotions.SignedTriangleMap.OneGenerator

/-!
# Multiples of an isomorphism of hat groups with one generator

Where nothing is counted the hat group of a complex with one generator is infinite cyclic, so the
maps between two such groups are the multiples of any isomorphism.

## Main results

* `StatementNotions.eq_smul_of_bijective`: the multiples, with the factor.
* `StatementNotions.eq_zero_of_smul_eq_zero`: they differ.
-/

open scoped Polynomial
open FloerAnalysis HeegaardFloer
open FarFloer.ContactIndependence.ScalarMaps (inducesOnHomology_smul_id smul_id_injective)

noncomputable section

namespace StatementNotions

variable {G G' : Type} [Unique G] [Unique G']

omit [Unique G] in
/-- Where nothing is counted the multiples of a surjective map differ. -/
theorem eq_zero_of_smul_eq_zero {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
    (h' : ∀ x y, c' x y 0 = 0)
    {e : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (hs : Function.Surjective e) {k : ℤ} (hk : k • e = 0) : k = 0 :=
  smul_id_injective (levelDifferential_hat_eq_zero h')
    (default, ⟨0, rfl⟩) (LinearMap.ext fun a => by
      obtain ⟨b, rfl⟩ := hs a
      rw [zero_smul]
      exact LinearMap.congr_fun hk b)

omit [Unique G'] in
/-- Where nothing is counted only the units multiply the hat group of one generator onto itself. -/
theorem isUnit_of_surjective_smul {c : G → G → ℤ → ℤ}
    (hd : levelDifferential c Flavour.hat.levels = 0) {k : ℤ}
    (hk : ∀ a : levelHomology c Flavour.hat.levels, ∃ b, k • b = a) : IsUnit k := by
  let p : G × Flavour.hat.levels := (default, ⟨0, rfl⟩)
  have hbot : Submodule.span ℤ[X] (Module.AEval'.of (lowerLevel ℤ G Flavour.hat.levels) ''
      (LinearMap.range (levelDifferential c Flavour.hat.levels) :
        Set (G × Flavour.hat.levels →₀ ℤ))) = ⊥ := by
    rw [hd, LinearMap.range_zero, Submodule.bot_coe, Set.image_singleton, map_zero]
    exact Submodule.span_zero_singleton _
  obtain ⟨q, hq⟩ := hk (Submodule.Quotient.mk ⟨Module.AEval'.of (lowerLevel ℤ G Flavour.hat.levels)
    (Finsupp.single p 1), fun P => LinearMap.congr_fun hd _⟩)
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have e := Submodule.mem_comap.1 ((Submodule.Quotient.eq _).1
    ((Submodule.Quotient.mk_smul _ k v).trans hq))
  rw [hbot] at e
  have e' := congrArg (fun w => (Module.AEval'.of (lowerLevel ℤ G Flavour.hat.levels)).symm w p)
    (sub_eq_zero.1 ((Submodule.mem_bot _).1 e))
  refine IsUnit.of_mul_eq_one ((Module.AEval'.of (lowerLevel ℤ G Flavour.hat.levels)).symm v p) ?_
  simpa using e'

/-- **The maps between two hat groups of one generator**, where nothing is counted, are multiples of
each isomorphism: the coefficient of an isomorphism is a unit, and the quotient of the coefficients
is the factor. -/
theorem eq_smul_of_bijective {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ} (h : ∀ x y, c x y 0 = 0)
    (h' : ∀ x y, c' x y 0 = 0) {F F' : G → G' → ℤ → ℤ}
    {e e' : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (he : InducesOnHomology (levelMap F Flavour.hat.levels) e) (hb : Function.Bijective e)
    (he' : InducesOnHomology (levelMap F' Flavour.hat.levels) e') :
    IsUnit (F default default 0) ∧ e' = (F' default default 0 * F default default 0) • e := by
  obtain ⟨e₁, he₁, -, -⟩ := exists_bijective_of_unique h h' (F := fun _ _ _ => 1) (ε := 1) rfl
  have key : ∀ (F : G → G' → ℤ → ℤ)
      (e : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels),
      InducesOnHomology (levelMap F Flavour.hat.levels) e → e = F default default 0 • e₁ :=
    fun F e he => he.unique (by
      have h2 := (inducesOnHomology_smul_id
        (F default default 0)).comp he₁
      have h3 : levelMap F Flavour.hat.levels = (F default default 0 • LinearMap.id) ∘ₗ
          levelMap (fun (_ : G) (_ : G') _ => 1) Flavour.hat.levels := by
        refine Finsupp.lhom_ext fun p r => ?_
        obtain ⟨x, i, hi⟩ := p
        obtain rfl : i = 0 := hi
        obtain rfl := Subsingleton.elim default x
        rw [LinearMap.comp_apply, levelMap_single_of_unique, levelMap_single_of_unique, mul_one,
          LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_single, smul_eq_mul, mul_comm]
      rw [h3]
      exact h2)
  have hu : IsUnit (F default default 0) := isUnit_of_surjective_smul (c := c')
    (levelDifferential_hat_eq_zero h') fun a => by
      obtain ⟨b, rfl⟩ := hb.2 a
      exact ⟨e₁ b, by rw [key F e he]; rfl⟩
  refine ⟨hu, ?_⟩
  rw [key F' e' he', key F e he, smul_smul, mul_assoc]
  rcases Int.isUnit_iff.1 hu with h1 | h1 <;> rw [h1] <;> norm_num

end StatementNotions

end
