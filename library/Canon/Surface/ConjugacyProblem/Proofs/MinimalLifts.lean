/-
Lifts of curves in minimal position meet at most once.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.MinimalPosition

/-!
# Lifts of curves in minimal position

Let two transverse simple closed curves, the first not null-homotopic, be in minimal position in
both orders.  Then a lift of the second to a simply connected covering meets each component over
the first at most once: otherwise a surgery along a return gives a loop homotopic to the first
curve with fewer parameters on a parallel of the second.

## Main results

* `NormalSurfaces.Conjugacy.eq_of_mem_component`: the uniqueness of the meeting parameter.
-/

noncomputable section

open Set Function Filter Topology Canon Surface
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] {E : Type} [TopologicalSpace E]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → F}

/-- A lift of a curve in minimal position with another meets each component over that curve at
most once. -/
theorem eq_of_mem_component (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b)
    (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) (hab : b.IsMinimalWith a)
    (hp : IsCoveringMap p) (hps : Surjective p) {β : C(ℝ, E)} {g : deckTransformations p}
    (hβ : ∀ s, p (β s) = b s) (hg : ∀ s, β (s + 1) = g • β s) {t t' : ℝ} (hta : b t ∈ a.range)
    (htt : β t' ∈ connectedComponentIn (p ⁻¹' a.range) (β t)) : t = t' := by
  rcases ncard_le_encard_preimage_or_exists_return o ht hp hβ hg
    (LoopHomotopic.refl b.contMDiff_toFun.continuous b.periodic) with ⟨honce, -⟩ | hret
  · exact honce t t' hta htt
  exfalso
  obtain ⟨φ₀, φ₁, hφ, hφ', ⟨u, hu⟩, -, hfree₀, hC⟩ := hret
  obtain ⟨A₀, ⟨hA₀u, hA₀'⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨a.toFun, a.contMDiff_toFun.continuous⟩ u (β φ₀) (by rw [hβ]; exact hu.symm)
  have hA₀ : ∀ t, p (A₀ t) = a t := congrFun hA₀'
  rw [← hA₀u, a.component_eq_range hp A₀.continuous hA₀] at hC
  obtain ⟨v, hv⟩ := hC
  obtain ⟨A, Â, x₀, x₁, ε, hε, hAr, hAfun, hÂ, hx, hx', he₀, he₁⟩ :=
    SimpleClosedCurve.exists_segment_of_return o ht hp hps ha hβ hA₀ hφ hφ' hfree₀ hA₀u hv
  have hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ A.range := hAr ▸ hfree₀
  have hAb : A.IsTransverse b := ht.of_range_eq hAr rfl
  have hA₀b : A x₀ = b φ₀ := by rw [← hÂ, ← he₀, hβ]
  have hA₁b : A x₁ = b φ₁ := by
    rw [← hβ, he₁, hÂ, show A.toFun (x₁ - 1) = A x₁ from A.periodic.sub_eq x₁]
  -- a parallel of the second curve which the kept arc of the first meets less often
  obtain ⟨f, hf, hfb, -⟩ := exists_annularBand_subset o isOpen_univ (subset_univ b.range)
  obtain ⟨r, hr, -, hrA, hrcard⟩ := hf.exists_parallel_arc o (g := A)
    (hfb.symm ▸ hAb.symm) hx hx' (hfb.symm ▸ ⟨φ₀, hA₀b.symm⟩) (δ := 1) one_pos
  set b' := hf.parallel r
  have hbb' : Disjoint b.range b'.range := hfb ▸ hf.disjoint_parallel (Ne.symm hr)
  obtain ⟨γ, -, hγK, -, j, hj, hγA, -⟩ := exists_surgery_loopHomotopic_pow o isOpen_univ
    (subset_univ A.range) (subset_univ b.range) hAb hp hps hβ hÂ (m := 1) hx hx' hφ hφ' he₀
    (by simpa using he₁) hfree b'.isCompact_range.isClosed
    (fun h => disjoint_left.1 hbb' ⟨φ₀, hA₀b.symm⟩ h)
    (fun h => disjoint_left.1 hbb' ⟨φ₁, hA₁b.symm⟩ h)
  rw [union_inter_distrib_right, (hbb'.mono_left (image_subset_range b.toFun _)).inter_eq,
    union_empty] at hγK
  have hafin := finite_inter_range o ht.symm
  have hlt : (γ.range ∩ b'.range).ncard < (b.range ∩ a.range).ncard := by
    rw [hγK, inter_comm]
    refine hrcard.trans_lt ?_
    rw [hfb, ← hAr]
    refine ncard_lt_ncard ⟨inter_subset_inter_right _ (image_subset_range _ _), fun h => ?_⟩
      (hAr.symm ▸ hafin)
    obtain ⟨t, htI, hta⟩ := (h ⟨⟨φ₀, rfl⟩, x₀, hA₀b⟩).2
    linarith [A.injOn_Ico x₀ ⟨le_rfl, by linarith⟩ ⟨htI.1.le, htI.2.trans_lt hx'⟩
      (hA₀b.trans hta.symm), htI.1]
  obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_parallel o isOpen_univ hf (subset_univ _) r 0
  obtain ⟨Φ, hΦ, -, hΦ0, rfl, -⟩ := hh.isCompactlyIsotopicToId
  have hwall : ∀ z, Φ 1 z ∈ b.range → z ∈ b'.range := by
    rintro z ⟨s, hs⟩
    exact ⟨s, (Φ 1).injective ((hmove s).trans (by rw [hfb]; exact hs))⟩
  -- a loop homotopic to the first curve in its own direction
  obtain ⟨e, he, hγa⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      LoopHomotopic a.toFun fun s => γ (e * s) := by
    obtain ⟨e, he, hje⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ s, ε * ((j : ℝ) * (e * s)) = s := by
      rw [Int.natAbs_one] at hj
      obtain rfl | rfl := show j = 1 ∨ j = -1 by omega
      · exact ⟨ε, hε, fun s => by rcases hε with rfl | rfl <;> simp⟩
      · exact ⟨-ε, by rcases hε with rfl | rfl <;> norm_num, fun s => by
          rcases hε with rfl | rfl <;> simp⟩
    refine ⟨e, he, LoopHomotopic.symm ?_⟩
    have := hγA.comp_mul he
    simpa only [hAfun, hje] using this
  set ψ : ℝ → F := fun s => Φ 1 (γ (e * s)) with hψ
  have hγc : Continuous fun s => γ.toFun (e * s) :=
    γ.contMDiff_toFun.continuous.comp (by fun_prop)
  have hγp : Periodic (fun s => γ.toFun (e * s)) 1 := fun s => by
    show γ.toFun (e * (s + 1)) = γ.toFun (e * s)
    rcases he with rfl | rfl
    · simpa using γ.periodic s
    · simp only [neg_mul, one_mul, neg_add_rev]
      rw [add_comm, ← sub_eq_add_neg]
      exact γ.periodic.sub_eq _
  have hψa : LoopHomotopic a.toFun ψ := hγa.trans
    ⟨fun q => Φ q.1 (γ (e * q.2)), hΦ.continuous.comp (continuous_fst.prodMk
      (hγc.comp continuous_snd)), fun s => hΦ0 _, fun s => rfl,
      fun u s => congrArg (Φ u) (hγp s)⟩
  have hγi : InjOn (fun s => γ.toFun (e * s)) (Ico (0 : ℝ) 1) := by
    intro s hs s' hs' heq
    obtain ⟨n, hn⟩ := γ.injective_mod _ _ heq
    have hn0 : n = 0 := int_eq_zero_of_abs_lt (by
      rw [show (n : ℝ) = e * (s' - s) by linarith, abs_mul]
      rcases he with rfl | rfl <;>
        simpa using abs_sub_lt_iff.2 ⟨by linarith [hs'.2, hs.1], by linarith [hs.2, hs'.1]⟩)
    rw [hn0, Int.cast_zero, add_zero] at hn
    rcases he with rfl | rfl <;> linarith
  have hcount : (Ico (0 : ℝ) 1 ∩ ψ ⁻¹' b.range).encard ≤ (γ.range ∩ b'.range).encard := by
    rw [← (hγi.mono inter_subset_left).encard_image]
    exact encard_le_encard (image_subset_iff.2 fun s hs => ⟨⟨_, rfl⟩, hwall _ hs.2⟩)
  have hle := (hab ψ hψa).trans hcount
  rw [← (((finite_inter_range o hrA.symm).subset (hγK.subset.trans
    (inter_subset_inter_left _ (image_subset_range _ _))))).cast_ncard_eq, Nat.cast_le] at hle
  omega

end NormalSurfaces.Conjugacy

end
