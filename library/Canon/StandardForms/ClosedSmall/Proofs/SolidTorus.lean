/-
The skein module at `A = -1` of a solid torus, and the π₁-injective closed surfaces in one.
-/
import Canon.Lemmas.CharacterVariety.CharRingRestriction
import Canon.Lemmas.CharacterVariety.CharRingTraces
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Surface.FirstHomology
import Canon.Skein.CharacterRing.Proofs
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Solid tori

A solid torus has infinite cyclic fundamental group.  So its skein module at `A = -1`, the
character ring of that group, is the polynomial ring in one variable, of infinite dimension, and
no closed surface of positive genus is π₁-injective in it, as a subgroup of an infinite cyclic
group has abelianisation of rank at most one.

## Main results

* `StandardForms.ClosedSmall.not_finite_skeinModule_of_homeomorph_solidTorus`.
* `StandardForms.ClosedSmall.not_isPi1Injective_of_homeomorph_solidTorus`.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.ClosedSmall

open CharacterVariety

/-- The fundamental group of a space homeomorphic to `D² × S¹` is infinite cyclic. -/
theorem nonempty_fundamentalGroup_equiv_of_homeomorph_solidTorus {V : Type*} [TopologicalSpace V]
    (e : V ≃ₜ closedBall (0 : ℂ) 1 × Circle) (x : V) :
    Nonempty (FundamentalGroup V x ≃* Multiplicative ℤ) := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  exact ⟨FundamentalGroup.homeoCircleProdEquiv (e.trans (Homeomorph.prodComm _ _)) x⟩

/-- The character ring of an infinite cyclic group is infinite-dimensional. -/
theorem not_finite_charRing_of_equiv {G : Type*} [Group G] (e : G ≃* Multiplicative ℤ) :
    ¬ Module.Finite ℂ (CharRing ℂ G) := fun hfin => by
  have hsurj : Function.Surjective (CharRing.map ℂ e.toMonoidHom) := fun y =>
    ⟨CharRing.map ℂ e.symm.toMonoidHom y, by
      rw [← AlgHom.comp_apply, ← CharRing.map_comp, show e.toMonoidHom.comp e.symm.toMonoidHom =
        MonoidHom.id _ from MonoidHom.ext e.apply_symm_apply, CharRing.map_id, AlgHom.id_apply]⟩
  have := Module.Finite.of_surjective (CharRing.map ℂ e.toMonoidHom).toLinearMap hsurj
  exact Polynomial.not_finite (R := ℂ)
    (Module.Finite.equiv (CharRing.equivPolynomial ℂ).toLinearEquiv)

/-- The skein module at `A = -1` of a solid torus is infinite-dimensional. -/
theorem not_finite_skeinModule_of_homeomorph_solidTorus {V : Type*} [TopologicalSpace V] [T2Space V]
    [ChartedSpace (EuclideanHalfSpace 3) V] [IsManifold (𝓡∂ 3) ∞ V] [CompactSpace V]
    (o : Manifold.Orientation (𝓡∂ 3) V) (e : V ≃ₜ closedBall (0 : ℂ) 1 × Circle) :
    ¬ Module.Finite ℂ (Skein.SkeinModule o ℂ (-1)) := fun hfin => by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) V
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
  have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    { toNonempty := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩ }
  have : ConnectedSpace V := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨ψ, -, -⟩ := Skein.exists_skeinModule_equiv_charRing_of_eq_one_or_eq_neg_one_proved
    (by simp) o x (-1) (Or.inr rfl)
  obtain ⟨d⟩ := nonempty_fundamentalGroup_equiv_of_homeomorph_solidTorus e x
  exact not_finite_charRing_of_equiv d (Module.Finite.equiv ψ)

/-- No closed orientable surface of positive genus is π₁-injective in a solid torus. -/
theorem not_isPi1Injective_of_homeomorph_solidTorus {V : Type*} [TopologicalSpace V]
    (e : V ≃ₜ closedBall (0 : ℂ) 1 × Circle) {S : Set V} {g : ℕ} (hg : 1 ≤ g)
    (hS : Surface.IsOfType S g 0 0) : ¬ Manifold3.IsPi1Injective S := fun hinj => by
  have := hS.connectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨a⟩ := hS.nonempty_addEquiv_abelianization_of_closed x
  obtain ⟨d⟩ := nonempty_fundamentalGroup_equiv_of_homeomorph_solidTorus e (x : V)
  let j : FundamentalGroup S x →* Multiplicative ℤ :=
    d.toMonoidHom.comp (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, V)) x)
  have hj : Function.Injective j := d.injective.comp (hinj x)
  have hab : Function.Injective (Abelianization.lift j) := fun u v huv => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective v
    exact congrArg _ (hj huv)
  let ψ : (Fin (2 * g) → ℤ) →+ ℤ :=
    (AddMonoidHom.comp (MonoidHom.toAdditive (Abelianization.lift j)) a.symm.toAddMonoidHom :
      (Fin (2 * g) → ℤ) →+ Additive (Multiplicative ℤ))
  have hψ : Function.Injective ψ := hab.comp a.symm.injective
  have h := LinearMap.finrank_le_finrank_of_injective (f := ψ.toIntLinearMap) hψ
  rw [Module.finrank_fin_fun, Module.finrank_self] at h
  omega

end StandardForms.ClosedSmall
