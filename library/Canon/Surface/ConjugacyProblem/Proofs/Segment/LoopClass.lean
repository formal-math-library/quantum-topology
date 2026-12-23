/-
Simple loops and the lifts of the curves that they are homotopic to.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.DisjointMembers
import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Bridge.Proofs.Surface.CutSystem.Crossings

/-!
# Simple loops

A continuous loop without double points, missing a closed set, is freely homotopic up to
direction to a smooth simple closed curve missing that set, in the same part of its complement.
The parameters of a period at which a loop is in a set are as many as those of the reversed loop.
A loop homotopic up to direction to a curve gives, for each deck transformation that moves a lift
of the loop by a period, a lift of the curve moved in the same way.

## Main results

* `NormalSurfaces.Conjugacy.exists_smooth_of_injective_mod`: the smooth curve.
* `NormalSurfaces.Conjugacy.exists_lift_of_loopHomotopic`: the lift that is moved.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology unitInterval

namespace NormalSurfaces.Conjugacy

/-- Reversing a loop keeps the number of parameters of a period in a set. -/
theorem encard_preimage_comp_mul {X : Type*} {ψ : ℝ → X} (hψ : Periodic ψ 1) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (A : Set X) :
    (Ico (0 : ℝ) 1 ∩ (fun t => ψ (ε * t)) ⁻¹' A).encard ≤ (Ico (0 : ℝ) 1 ∩ ψ ⁻¹' A).encard := by
  refine encard_le_encard_of_injOn (f := fun t => Int.fract (ε * t)) ?_ ?_
  · rintro t ⟨-, ht⟩
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    show ψ (Int.fract (ε * t)) ∈ A
    rw [Int.fract, show ε * t - (⌊ε * t⌋ : ℝ) = ε * t - ⌊ε * t⌋ * 1 by ring,
      hψ.sub_int_mul_eq]
    exact ht
  · intro t ht t' ht' e
    obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 e
    have hn0 : n = 0 := int_eq_zero_of_abs_lt (by
      rw [← hn, ← mul_sub, abs_mul]
      rcases hε with rfl | rfl <;>
        simpa using abs_sub_lt_iff.2
          ⟨by linarith [ht.1.2, ht'.1.1], by linarith [ht.1.1, ht'.1.2]⟩)
    rcases hε with rfl | rfl <;> (rw [hn0, Int.cast_zero] at hn; linarith)

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- A loop without double points which misses a closed set is homotopic up to direction to a
smooth curve missing it, in the same part of the complement. -/
theorem exists_smooth_of_injective_mod {ψ : ℝ → F} (hψ : Continuous ψ) (hψp : Periodic ψ 1)
    (hψi : ∀ s t, ψ s = ψ t → ∃ n : ℤ, t = s + n) {P : Set F} (hP : IsClosed P)
    (hoff : ∀ t, ψ t ∉ P) :
    ∃ (s : SimpleClosedCurve (𝓡 2) F) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      LoopHomotopic s.toFun (fun t => ψ (ε * t)) ∧ Disjoint s.range P ∧
      ∃ x ∈ s.range, JoinedIn Pᶜ x (ψ 0) := by
  obtain ⟨s, G, hG, hG0, hfix, hG1⟩ := exists_isotopy_image_eq_smooth hP
    (isSimpleClosedCurve_range_of_periodic hψ hψp hψi)
    (disjoint_left.2 (by rintro _ ⟨t, rfl⟩; exact hoff t))
  have hout : ∀ u x, x ∉ P → G u x ∉ P := fun u x hx h =>
    hx ((G u).injective (hfix u _ h) ▸ h)
  obtain ⟨ε, hε, hh⟩ := exists_sign_loopHomotopic_of_isotopicB s.contMDiff_toFun.continuous
    s.periodic s.injective_mod hψ hψp hψi
    (Equivalence.symm IsotopicB.equivalence (show IsotopicB (range ψ) s.range from
      hG1 ▸ isotopicB_image_of_family hG hG0 (range ψ)))
  refine ⟨s, ε, hε, hh, disjoint_left.2 fun x hx => ?_, G 1 (ψ 0), hG1 ▸ ⟨_, ⟨0, rfl⟩, rfl⟩, ?_⟩
  · rw [← hG1] at hx
    obtain ⟨y, ⟨t, rfl⟩, rfl⟩ := hx
    exact hout 1 _ (hoff t)
  · refine JoinedIn.symm ⟨⟨⟨fun u => G u (ψ 0), ?_⟩, ?_, rfl⟩, fun u => hout u _ (hoff 0)⟩
    · exact hG.comp (continuous_id.prodMk continuous_const)
    · show G 0 (ψ 0) = ψ 0
      rw [hG0]
      rfl

omit [T2Space F] [CompactSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] in
/-- Along a homotopy of a loop up to direction to a curve, the deck transformation that moves a
lift of the loop by a period moves a lift of the curve alike. -/
theorem exists_lift_of_loopHomotopic {E : Type} [TopologicalSpace E] {p : E → F}
    (hp : IsCoveringMap p) {ψ : ℝ → F} {δ : C(ℝ, E)} {k : deckTransformations p}
    (hδ : ∀ t, p (δ t) = ψ t) (hk : ∀ t, δ (t + 1) = k • δ t) {γ : ℝ → F} {ε : ℝ}
    (hψ : LoopHomotopic ψ fun t => γ (ε * t)) :
    ∃ L : C(ℝ, E), (∀ t, p (L t) = γ (ε * t)) ∧ ∀ t, L (t + 1) = k • L t := by
  obtain ⟨H, hH, hH0, hH1, hHp⟩ := hψ
  obtain ⟨Ĥ, ⟨hĤ0, hĤ⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    (⟨H, hH⟩ : C(ℝ × ℝ, F)) ((0 : ℝ), (0 : ℝ)) (δ 0) (by simp [hδ, hH0])
  have hĤp : ∀ q, p (Ĥ q) = H q := congrFun hĤ
  have hstart : ∀ t, Ĥ (0, t) = δ t := congrFun (hp.eq_of_comp_eq (g₁ := fun t : ℝ => Ĥ (0, t))
    (by fun_prop) δ.continuous (funext fun t => by
      show p (Ĥ (0, t)) = p (δ t)
      rw [hĤp, hH0, hδ]) 0 hĤ0)
  refine ⟨⟨fun t => Ĥ (1, t), by fun_prop⟩, fun t => (hĤp _).trans (hH1 t), fun t => ?_⟩
  exact congrFun (hp.eq_of_comp_eq (g₁ := fun q : ℝ × ℝ => Ĥ (q.1, q.2 + 1))
    (g₂ := fun q => k • Ĥ q) (by fun_prop) (k.1.continuous.comp Ĥ.continuous) (funext fun q => by
      show p (Ĥ (q.1, q.2 + 1)) = p (k • Ĥ q)
      rw [show p (k • Ĥ q) = p (Ĥ q) from k.2 _, hĤp, hĤp, hHp])
    ((0 : ℝ), (0 : ℝ)) (by
      show Ĥ (0, 0 + 1) = k • Ĥ (0, 0)
      rw [hstart, hstart, hk])) (1, t)

end NormalSurfaces.Conjugacy

end
