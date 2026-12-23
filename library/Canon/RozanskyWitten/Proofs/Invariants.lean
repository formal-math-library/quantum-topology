/-
Rozansky–Witten invariants of rational homology spheres.
-/
import Canon.Lemmas.RozanskyWitten.ProductWeightSystem
import Canon.RozanskyWitten.Proofs.LMOValues
import Canon.RozanskyWitten.Proofs.WeightSystem
import Canon.Aarhus.Proofs.SurgerySide

/-!
# Rozansky–Witten invariants of rational homology spheres

* `RozanskyWitten.invariant_of_rationalHomologySphere_proved`: the ring of Dolbeault classes, the
  properties of the weight system and the invariants it gives.
-/

open scoped Manifold ContDiff DirectSum

noncomputable section

namespace RozanskyWitten

open Manifold

/-- The classes form a graded-commutative ring vanishing above the dimension, the weight system is
a map of graded algebras, and through either normalisation of the LMO invariant it gives
invariants of rational homology spheres.

Route: Theorem (5.4) of Kapranov with the universal invariant of Le, Murakami and Ohtsuki in
place of the perturbative series.  The weight system is that of
`RozanskyWitten.exists_weightSystem_proved`, where the orientations of Lemma (5.3.2), the symmetry
of the Atiyah class and the IHX relation, which is (5.2.3) there, are treated.  The ring laws come
from the Leibniz rule for `∂̄` (`Manifold.DolbeaultCohomology.exists_cup`), and above the complex
dimension there are no forms
(`Manifold.DolbeaultCohomology.subsingleton_of_finrank_lt`).  For orderings built from those of
the parts the sign of the shuffle is multiplicative, so the form of a disjoint union is the wedge
product (`RozanskyWitten.exists_choices_closedSum`) and the weight system is multiplicative
(`RozanskyWitten.IsWeightSystem.exists_apply_mul`).  A value of the LMO invariant exists by the
Lickorish–Wallace theorem and a Morse representative of the link, and is a topological invariant
by Kirby's theorem and the invariance of `Ω_n`
(`Aarhus.exists_isSurgery_det_ne_zero`, `LMO.IsValue.eq_of_homeomorphPreserves`). -/
theorem invariant_of_rationalHomologySphere_proved (n : ℕ) (X : Type) [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℂ (Fin (2 * n))) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin (2 * n))) ω X]
    (σ : (x : X) →
      TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin (2 * n))) x [⋀^Fin 2]→L[ℂ] ℂ)
    (hσ : IsHolomorphicSymplecticForm σ) :
    (∀ p q r : ℕ, p + q = r → ∃ cup :
        DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X p →ₗ[ℂ]
        DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X q →ₗ[ℂ]
          DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X r,
      ∀ a b, DolbeaultCohomology.IsWedgeProduct a b (cup a b)) ∧
    (∀ (p q r : ℕ) (a : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X p)
      (b : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X q)
      (c : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X r),
      DolbeaultCohomology.IsWedgeProduct a b c →
        DolbeaultCohomology.IsWedgeProduct b a ((-1 : ℂ) ^ (p * q) • c)) ∧
    (∀ (p q r s t u : ℕ) (a : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X p)
      (b : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X q)
      (c : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X r)
      (ab : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X s)
      (bc : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X t)
      (d : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X u),
      DolbeaultCohomology.IsWedgeProduct a b ab → DolbeaultCohomology.IsWedgeProduct b c bc →
        DolbeaultCohomology.IsWedgeProduct ab c d → DolbeaultCohomology.IsWedgeProduct a bc d) ∧
    (∃ e : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X 0,
      DolbeaultCohomology.IsClassOf (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (EuclideanSpace ℂ (Fin (2 * n))) (Fin 0) 1) e ∧
        ∀ (q : ℕ) (a : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X q),
          DolbeaultCohomology.IsWedgeProduct e a a) ∧
    (∀ j, 2 * n < j → Subsingleton (DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X j)) ∧
    (∃ W, IsWeightSystem σ W) ∧
    ∀ W, IsWeightSystem σ W →
      (∀ k, ∀ x ∈ Jacobi.Space.degreePart ℂ k, ∃ a,
        W x = DirectSum.lof ℂ ℕ (fun k =>
            DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k)) k a) ∧
      (∃ a : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * 0),
        DolbeaultCohomology.IsClassOf
          (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
            (EuclideanSpace ℂ (Fin (2 * n))) (Fin 0) 1) a ∧
        W 1 = DirectSum.lof ℂ ℕ (fun k =>
            DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k)) 0 a) ∧
      (∀ (k l : ℕ) (x y : Jacobi.Space ℂ Empty) a b,
        W x = DirectSum.lof ℂ ℕ
            (fun k => DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k)) k a →
        W y = DirectSum.lof ℂ ℕ
            (fun k => DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k)) l b →
        ∃ c : DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * (k + l)),
          DolbeaultCohomology.IsWedgeProduct a b c ∧
          W (x * y) = DirectSum.lof ℂ ℕ
            (fun k => DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X (2 * k)) (k + l) c) ∧
      ∀ Val : BordismB.ClosedOrientedManifold 3 → Jacobi.Space.Completed ℂ → Prop,
        (Val = LMO.IsValue ∨ Val = LMO.IsNormalizedValue) →
        (∀ M : BordismB.ClosedOrientedManifold 3,
          Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
            (∃ z, Val M z) ∧ ∀ z, Val M z → ∀ k, n < k →
              W (PowerSeries.coeff k (z : PowerSeries (Jacobi.Space ℂ Empty))) = 0) ∧
        ∀ M M' : BordismB.ClosedOrientedManifold 3,
          Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
          Manifold3.IsRationalHomologySphere (𝓡 3) M'.carrier →
          (∃ h : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation h) →
          ∀ z z', Val M z → Val M' z' →
            ∑ k ∈ Finset.range (n + 1),
                W (PowerSeries.coeff k (z : PowerSeries (Jacobi.Space ℂ Empty))) =
              ∑ k ∈ Finset.range (n + 1),
                W (PowerSeries.coeff k (z' : PowerSeries (Jacobi.Space ℂ Empty))) := by
  obtain ⟨hrep, -, -, -, W₀, hW₀, -⟩ := exists_weightSystem_proved n X σ hσ.1
  have hdim : ∀ j, 2 * n < j →
      Subsingleton (DolbeaultCohomology (EuclideanSpace ℂ (Fin (2 * n))) X j) := fun j hj =>
    DolbeaultCohomology.subsingleton_of_finrank_lt (by rwa [finrank_euclideanSpace_fin])
  refine ⟨fun p q r h => DolbeaultCohomology.exists_cup h, fun p q r a b c h => h.symm,
    fun p q r s t u a b c ab bc d hab hbc hd => hab.assoc hbc hd, ?_, hdim, ⟨W₀, hW₀⟩, fun W hW =>
      ⟨fun k x hx => hW.exists_eq_lof hrep hx, hW.exists_apply_one hrep,
        fun k l x y a b hx hy => hW.exists_apply_mul hrep hx hy, fun Val hVal => ⟨fun M hM => ?_,
          fun M M' hM hM' ⟨f, hf⟩ z z' hz hz' => ?_⟩⟩⟩
  · obtain ⟨e, he, -⟩ := hW₀.exists_apply_one hrep
    exact ⟨e, he, fun q a => DolbeaultCohomology.isWedgeProduct_one he a⟩
  · refine ⟨?_, fun z _ k hk =>
      hW.apply_eq_zero_of_lt hrep (Nat.mul_lt_mul_of_pos_left hk two_pos) (z.2 k)⟩
    have hv : ∃ z, LMO.IsValue M z := by
      obtain ⟨m, L, hL, -⟩ := Aarhus.exists_isSurgery_det_ne_zero hM
      obtain ⟨L₀, hMorse, hi⟩ := LMO.exists_isMorse_isotopicB L.toSphere
      exact ⟨_, m, L₀, hMorse, hL.of_isotopicB hi, rfl⟩
    obtain rfl | rfl := hVal
    · exact hv
    · obtain ⟨w, hw⟩ := hv
      have := hM.2.2.2.2.2
      have hne : (Manifold3.firstHomologyOrder M.carrier : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.2 Nat.card_pos.ne'
      refine ⟨⟨PowerSeries.mk fun d => ((Manifold3.firstHomologyOrder M.carrier : ℂ) ^ d)⁻¹ •
          PowerSeries.coeff d (w : PowerSeries (Jacobi.Space ℂ Empty)), fun d => ?_⟩,
        hM, w, hw, fun d => ?_⟩
      · rw [PowerSeries.coeff_mk]
        exact Submodule.smul_mem _ _ (w.2 d)
      · simp only [PowerSeries.coeff_mk, smul_smul, mul_inv_cancel₀ (pow_ne_zero d hne), one_smul]
  · obtain rfl | rfl := hVal
    · rw [LMO.IsValue.eq_of_homeomorphPreserves hf hz hz']
    · rw [LMO.IsNormalizedValue.eq_of_homeomorphPreserves hf hz hz']

end RozanskyWitten

end
