/-
The Roger–Yang map of every punctured surface is injective: proof.
-/
import Canon.Skein.RogerYang.Injectivity.Proofs

/-!
# The Roger–Yang map of all punctured surfaces

## Main results

* `Skein.RogerYang.existsUnique_rogerYangMap_injective_proved`.
-/

open scoped Manifold ContDiff
open Teichmuller Set

noncomputable section

universe u

namespace Skein.RogerYang

variable (Sbar : Type u) [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- **The Roger–Yang conjecture for all punctured surfaces.**

Route: the generalized traces of Roger–Yang are extended to all links as products over bands of
traces and end determinants of spinor lifts (`linkValues_of_isPuncturedSurface`); reduced links
span (`Span.span_reduced_of_isPuncturedSurface`), and their values are independent through the
leading exponents of their doubled systems of loops (`independent_values_of_isPuncturedSurface`),
which gives injectivity and with it commutativity (`exists_injectiveMap_of_values`) on the skein
module at `q ^ (1/2) = 1`.  This module is that of the classical limit, as the relations are stable
under stacking (`ClassicalLimit.exists_linearEquiv_skeinModule`).  Departure: Moon and Wong deduce
injectivity from the theorem that the curve algebra is a domain, which they show by cluster
algebras; neither is used here. -/
theorem existsUnique_rogerYangMap_injective_proved (o : Manifold.Orientation (𝓡 2) Sbar)
    (U : TopologicalSpace.Opens Sbar) (g n : ℕ)
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) :
    let ι : U → Sbar := Subtype.val
    let V : Set Sbar := (Set.range ι)ᶜ
    ∀ (u : V → (AddMonoidAlgebra ℂ (V →₀ ℤ))ˣ),
      (∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) →
    let R := AddMonoidAlgebra ℂ (V →₀ ℤ)
    let A := ClassicalLimit o R u
    let p₁ : SkeinModule o R 1 u →ₗ[R] A :=
      ClassicalLimit.projection o (RingHom.id R) rfl fun _ => rfl
    Function.Bijective p₁ ∧
    (∀ α β : Link V, p₁ (SkeinModule.mk o R 1 u (α.stack β)) =
      p₁ (SkeinModule.mk o R 1 u α) * p₁ (SkeinModule.mk o R 1 u β)) ∧
    p₁ (SkeinModule.mk o R 1 u (Link.empty V)) = 1 ∧
    (∀ a b : A, a * b = b * a) ∧
    ∃ φ : R →ₐ[ℂ] DecoratedSpace ι → ℂ,
      (∀ (v : V) x, φ (u v).val x = ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ)) ∧
    letI : Algebra R (DecoratedSpace ι → ℂ) := φ.toRingHom.toAlgebra
    let P : (A →ₐ[R] DecoratedSpace ι → ℂ) → Prop := fun Φ =>
      (∀ a, DecoratedSpace.IsSmooth (Φ a)) ∧
      ∀ (L : Link V) (p q : ℕ) (k : Fin p → ℝ × ℝ → Sbar × ℝ) (w : Fin q → ℝ × ℝ → Sbar × ℝ),
        L.IsCrossingless k w →
        ∀ x, Φ (p₁ (SkeinModule.mk o R 1 u L)) x = classicalValue x k w
    ∃ Φ, P Φ ∧ (∀ Φ', P Φ' → Φ' = Φ) ∧ Function.Injective Φ := by
  intro ι V u hu R A p₁
  obtain ⟨mul, ⟨hmul, -⟩, -⟩ := existsUnique_stacking_product_proved o (V := V) hU.2.2.1 R 1 u
  have hspan := Span.span_reduced_of_isPuncturedSurface o R 1 u hU
  obtain ⟨hcomm, Φ, hz, hv, hm, h1, hsm, hval, hinj, huniq⟩ :=
    exists_injectiveMap_of_values (o := o) hU (RingHom.id ℂ) hu
      (linkValues_of_isPuncturedSurface o hU hn)
      (Quantum.span_essential_of_span_reduced hspan)
      (fun Φ hz hv hval => injective_of_span_reduced (RingHom.id ℂ) Function.injective_id hu hspan
        (independent_values_of_isPuncturedSurface o hU hn hgn) Φ hz hv hval) mul hmul
  obtain ⟨e, he⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o R u
  have hem : ∀ a b, e (a * b) = mul (e a) (e b) :=
    ClassicalLimit.map_mul_of_mk o R u e.toLinearMap mul fun α β => by
      simp only [LinearEquiv.coe_coe, he, hmul]
  have he1 : e 1 = SkeinModule.mk o R 1 u (Link.empty V) := by
    rw [← ClassicalLimit.mk_empty o R u, he]
  have hp₁ : ∀ L, p₁ (SkeinModule.mk o R 1 u L) = ClassicalLimit.mk o R u L := fun L =>
    FurtherTheory.RogerYang.projection_mk o (RingHom.id R) rfl (fun _ => rfl) L
  have hpe : ∀ a, e.symm a = p₁ a :=
    FurtherTheory.RogerYang.eq_projection o (RingHom.id R) rfl (fun _ => rfl) e.symm
      (map_add e.symm) (map_smul e.symm) fun L => by rw [← he, e.symm_apply_apply]
  refine ⟨funext hpe ▸ e.symm.bijective, fun α β => ?_, ?_,
    fun a b => e.injective (by rw [hem, hem, hcomm]), ?_⟩
  · rw [hp₁, hp₁, hp₁, ClassicalLimit.mk_stack]
  · rw [hp₁, ClassicalLimit.mk_empty]
  let ψ : A →+* DecoratedSpace ι → ℂ :=
    { toFun := fun a => Φ (e a)
      map_one' := by rw [he1, h1]
      map_mul' := fun a b => by rw [hem, hm]
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hψ : ∀ r : R, ψ (algebraMap R A r) = Φ (r • SkeinModule.mk o R 1 u (Link.empty V)) :=
    fun r => by
      show Φ (e (algebraMap R _ r)) = _
      rw [Algebra.algebraMap_eq_smul_one, map_smul, he1]
  have halg : ∀ z : ℂ, algebraMap ℂ R z = AddMonoidAlgebra.single 0 z := fun z => by simp [R]
  let φ : R →ₐ[ℂ] DecoratedSpace ι → ℂ :=
    { ψ.comp (algebraMap R A) with
      commutes' := fun z => funext fun x => by
        show ψ (algebraMap R A (algebraMap ℂ R z)) x = z
        rw [hψ, halg, hz, h1]
        simp }
  have hφ : ∀ (v : V) x, φ (u v).val x = ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) := fun v x => by
    show ψ (algebraMap R A (u v).val) x = _
    rw [hψ, hv, h1]
    simp
  refine ⟨φ, hφ, ?_⟩
  let _ : Algebra R (DecoratedSpace ι → ℂ) := φ.toRingHom.toAlgebra
  intro P
  refine ⟨{ ψ with commutes' := fun _ => rfl }, ⟨fun a => hsm _, fun L p q k w h x => ?_⟩,
    fun Φ' hΦ' => AlgHom.ext fun a => ?_, hinj.comp e.injective⟩
  · show Φ (e (p₁ _)) x = _
    rw [hp₁, he]
    exact hval L p q k w h x
  · have key : ∀ (r : R) a, Φ' (e.symm (r • a)) = φ r * Φ' (e.symm a) := fun r a => by
      rw [map_smul, Algebra.smul_def, map_mul, Φ'.commutes]
      rfl
    have h := huniq (Φ'.toRingHom.toAddMonoidHom.comp e.symm.toLinearMap.toAddMonoidHom)
      (fun z a x => ?_) (fun v a x => ?_) fun L p q c a h _ x => ?_
    · show Φ' a = Φ (e a)
      rw [← h]
      exact congrArg Φ' (e.symm_apply_apply a).symm
    · show Φ' (e.symm (_ • a)) x = z * Φ' (e.symm a) x
      rw [← halg, key, φ.commutes]
      simp
    · show Φ' (e.symm (_ • a)) x = _ * Φ' (e.symm a) x
      rw [key, Pi.mul_apply, hφ]
    · show Φ' (e.symm _) x = _
      rw [hpe]
      exact hΦ'.2 L p q c a h x

end Skein.RogerYang
