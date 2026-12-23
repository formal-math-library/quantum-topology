import Canon.Bridge.Proofs.HigherBord.Comparison.Retraction
import Canon.Bridge.Proofs.HigherBord.Smoothing.Hyperplanes
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extending smooth data from the standard simplex and the face hyperplanes

A smooth map on the standard simplex, given by an extension to the ambient space, and smooth maps
on the face hyperplanes which agree with it and with each other extend to one smooth map of the
extended simplex.  If their values lie in an open set, so do those of the extension.  Near a point
of the union the local extension is the given one plus the alternating sum of the differences
retracted onto the hyperplanes through the point: the retractions keep the standard simplex.

## Main results

* `TangleGeneral.exists_isSmooth_extension`
-/

open HigherBord Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace TangleGeneral

variable {l : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points of the standard simplex and of the face hyperplanes. -/
def simplexUnion (l : ℕ) : Set (ExtSimplex l) :=
  {s | (∀ i, 0 ≤ s.1 i) ∨ ∃ j, s.1 j = 0}

/-- The union of the standard simplex and the hyperplanes is closed. -/
theorem isClosed_simplexUnion (l : ℕ) : IsClosed (simplexUnion l) := by
  have hc : ∀ i, Continuous fun s : ExtSimplex l ↦ s.1 i := fun i ↦
    (continuous_apply i).comp continuous_subtype_val
  simp only [simplexUnion, ofPred_or, ofPred_forall, ofPred_exists]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (hc i)).union
    (isClosed_iUnion_of_finite fun j ↦ isClosed_eq (hc j) continuous_const)

/-- The alternating sum over the non-empty parts of a set, of a function which does not see one
of its elements, is the value at the part of that element. -/
theorem sum_erase_empty_neg_one_pow_smul {A : Type*} [AddCommGroup A] [Module ℝ A] {ι : Type*}
    [DecidableEq ι] {J : Finset ι} {j : ι} (hj : j ∈ J) (f : Finset ι → A)
    (hf : ∀ I ⊆ J.erase j, I.Nonempty → f (insert j I) = f I) :
    ∑ I ∈ J.powerset.erase ∅, ((-1 : ℝ) ^ (I.card + 1)) • f I = f {j} := by
  let g : Finset ι → A := fun I ↦ if I = ∅ then f {j} else f I
  have hsum : ∑ I ∈ J.powerset, ((-1 : ℝ) ^ (I.card + 1)) • g I = 0 := by
    rw [← Finset.insert_erase hj, Finset.sum_powerset_insert (Finset.notMem_erase j J),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    have hI' := Finset.mem_powerset.1 hI
    have hg : g (insert j I) = g I := by
      rcases I.eq_empty_or_nonempty with rfl | hne
      · simp [g]
      · simpa [g, hne.ne_empty] using hf I hI' hne
    rw [hg, Finset.card_insert_of_notMem fun h ↦ Finset.notMem_erase j J (hI' h),
      ← add_smul, pow_succ (-1 : ℝ) (I.card + 1), mul_neg_one, add_neg_cancel, zero_smul]
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset J)] at hsum
  simp only [g, if_pos, Finset.card_empty, zero_add, pow_one, neg_smul, one_smul] at hsum
  rw [neg_add_eq_zero.1 hsum]
  exact Finset.sum_congr rfl fun I hI ↦ by simp [(Finset.mem_erase.1 hI).1]

variable {G : (Fin (l + 1) → ℝ) → E} {b : Fin (l + 1) → ExtSimplex l → E}

/-- **A local extension** near any point, of data on the standard simplex and on the
hyperplanes. -/
theorem exists_local_extension (hG : ContDiff ℝ ∞ G) (hb : ∀ j, ExtSimplex.IsSmooth (b j))
    (hbb : ∀ (j k : Fin (l + 1)) (s : ExtSimplex l), s.1 j = 0 → s.1 k = 0 → b j s = b k s)
    (hGb : ∀ (j : Fin (l + 1)) (s : ExtSimplex l),
      (∀ i, 0 ≤ s.1 i) → s.1 j = 0 → b j s = G s.1)
    (s₀ : ExtSimplex l) :
    ∃ (O : Set (ExtSimplex l)) (g : (Fin l → ℝ) → E), IsOpen O ∧ s₀ ∈ O ∧ ContDiff ℝ ∞ g ∧
      ∀ s ∈ O, ((∀ i, 0 ≤ s.1 i) → g (ExtSimplex.chart l s) = G s.1) ∧
        ∀ j, s.1 j = 0 → g (ExtSimplex.chart l s) = b j s := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, s₀.1 k ≠ 0 := by
    by_contra h
    exact one_ne_zero (s₀.2.symm.trans (Finset.sum_eq_zero fun i _ ↦
      not_not.1 fun hi ↦ h ⟨i, hi⟩))
  let J₀ : Finset (Fin (l + 1)) := Finset.univ.filter fun j ↦ s₀.1 j = 0
  have hkJ₀ : k ∉ J₀ := fun h ↦ hk (Finset.mem_filter.1 h).2
  -- the difference retracted onto the hyperplanes of a part
  let c : Finset (Fin (l + 1)) → ExtSimplex l → E := fun J s ↦
    if hJ : J.Nonempty then
      b hJ.choose (faceProjection J k s) - G (faceProjection J k s).1 else 0
  have hc : ∀ J, ContDiff ℝ ∞ fun v ↦ c J ((ExtSimplex.chart l).symm v) := fun J ↦ by
    by_cases hJ : J.Nonempty
    · simp only [c, dif_pos hJ]
      exact ((hb _).contDiff_comp contDiff_faceProjection).sub (hG.comp contDiff_faceProjection)
    · simp only [c, dif_neg hJ]
      exact contDiff_const
  refine ⟨{s | ∀ i, s₀.1 i ≠ 0 → s.1 i ≠ 0},
    fun v ↦ G ((ExtSimplex.chart l).symm v).1 +
      ∑ J ∈ J₀.powerset.erase ∅, ((-1 : ℝ) ^ (J.card + 1)) • c J ((ExtSimplex.chart l).symm v),
    ?_, fun i hi ↦ hi, (hG.comp ExtSimplex.contDiff_chart_symm).add
      (ContDiff.sum fun J _ ↦ (hc J).const_smul _), fun s hs ↦ ?_⟩
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const
  simp only [Homeomorph.symm_apply_apply]
  have hkJ : ∀ J ⊆ J₀, k ∉ J := fun J hJ h ↦ hkJ₀ (hJ h)
  refine ⟨fun hpos ↦ ?_, fun j hj ↦ ?_⟩
  · rw [add_eq_left]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    obtain ⟨hne, hJ₀⟩ := Finset.mem_erase.1 hJ
    have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.2 hne
    have h0 : ∀ i, 0 ≤ (faceProjection J k s).1 i := fun i ↦
      add_nonneg (by split_ifs <;> simp [hpos])
        (by split_ifs <;> simp [Finset.sum_nonneg, hpos])
    simp only [c, dif_pos hJne]
    rw [hGb _ _ h0 (faceProjection_apply_mem (hkJ J (Finset.mem_powerset.1 hJ₀)) _
      hJne.choose_spec), sub_self, smul_zero]
  · have hjJ₀ : j ∈ J₀ := Finset.mem_filter.2
      ⟨Finset.mem_univ j, not_not.1 fun h ↦ hs j h hj⟩
    have hfix : faceProjection ({j} : Finset (Fin (l + 1))) k s = s := by
      rw [← insert_empty_eq, faceProjection_insert (by
        simpa using fun (h : k = j) ↦ hkJ₀ (h ▸ hjJ₀)) hj]
      exact ExtSimplex.ext (funext fun i ↦ by simp [faceProjection])
    rw [sum_erase_empty_neg_one_pow_smul hjJ₀ (fun J ↦ c J s) fun J hJ hne ↦ ?_]
    · simp only [c, dif_pos (Finset.singleton_nonempty j)]
      have hch : (Finset.singleton_nonempty j).choose = j :=
        Finset.mem_singleton.1 (Finset.singleton_nonempty j).choose_spec
      rw [hch, hfix, add_sub_cancel]
    · have hkins : k ∉ insert j J := by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h ↦ hkJ₀ (h ▸ hjJ₀), hkJ J (hJ.trans (Finset.erase_subset _ _))⟩
      simp only [c, dif_pos hne, dif_pos (Finset.insert_nonempty j J)]
      have hproj := faceProjection_insert hkins hj
      rw [hproj, hbb _ hne.choose _ (hproj ▸ faceProjection_apply_mem hkins s
          (Finset.insert_nonempty j J).choose_spec)
        (faceProjection_apply_mem (fun h ↦ hkins (Finset.mem_insert_of_mem h)) s hne.choose_spec)]

/-- The values within a radius at which a closed ball about a point stays in a set form a convex
set. -/
theorem convex_setOf_closedBall_subset (x : E) (P : Set E) :
    Convex ℝ {e | Metric.closedBall x (dist e x) ⊆ P} := by
  intro e he e' he' a a' ha ha' haa
  have hle : dist (a • e + a' • e') x ≤ max (dist e x) (dist e' x) :=
    Metric.mem_closedBall.1 ((convex_closedBall x _) (Metric.mem_closedBall.2 (le_max_left _ _))
      (Metric.mem_closedBall.2 (le_max_right _ _)) ha ha' haa)
  intro z hz
  rcases le_total (dist e x) (dist e' x) with h | h
  · exact he' (Metric.mem_closedBall.2 ((Metric.mem_closedBall.1 hz).trans
      (hle.trans_eq (max_eq_right h))))
  · exact he (Metric.mem_closedBall.2 ((Metric.mem_closedBall.1 hz).trans
      (hle.trans_eq (max_eq_left h))))

/-- A continuous map with values in an open set, which near each point of a closed set is there
the restriction of a smooth map, is there the restriction of a smooth map with values in the open
set. -/
theorem exists_contDiff_eqOn_mem {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {f : X → E} (hf : Continuous f) {P : Set E}
    (hP : IsOpen P) (hfP : ∀ v, f v ∈ P) {Cl : Set X} (hCl : IsClosed Cl)
    (hloc : ∀ v ∈ Cl, ∃ W ∈ 𝓝 v, ∃ g : X → E, ContDiff ℝ ∞ g ∧ EqOn g f (W ∩ Cl)) :
    ∃ F : X → E, ContDiff ℝ ∞ F ∧ EqOn F f Cl ∧ ∀ v, F v ∈ P := by
  classical
  let t : X → Set E := fun v ↦
    if v ∈ Cl then {f v} else {e | Metric.closedBall (f v) (dist e (f v)) ⊆ P}
  have ht : ∀ v, Convex ℝ (t v) := fun v ↦ by
    simp only [t]
    split_ifs
    exacts [convex_singleton _, convex_setOf_closedBall_subset _ _]
  -- values close to the given map are allowed
  have hnear : ∀ v₀, ∃ δ > 0, ∀ᶠ v in 𝓝 v₀, ∀ e, dist e (f v₀) < δ →
      Metric.closedBall (f v) (dist e (f v)) ⊆ P := fun v₀ ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hP _ (hfP v₀)
    refine ⟨ε / 4, by linarith, ?_⟩
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ (show 0 < ε / 4 by linarith))] with v hv e he z hz
    refine hball (Metric.mem_ball.2 ?_)
    have h₁ := dist_triangle z (f v) (f v₀)
    have h₂ := dist_triangle e (f v₀) (f v)
    have h₃ : dist (f v) (f v₀) < ε / 4 := hv
    rw [dist_comm (f v₀) (f v)] at h₂
    linarith [Metric.mem_closedBall.1 hz]
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (𝓘(ℝ, X)) (n := ⊤) ht fun v₀ ↦ by
      obtain ⟨δ, hδ, hev⟩ := hnear v₀
      by_cases hv₀ : v₀ ∈ Cl
      · obtain ⟨W, hW, g, hg, hgW⟩ := hloc v₀ hv₀
        have hg₀ : g v₀ = f v₀ := hgW ⟨mem_of_mem_nhds hW, hv₀⟩
        refine ⟨_, inter_mem hW (inter_mem hev (hg.continuous.continuousAt.preimage_mem_nhds
          (by rw [hg₀]; exact Metric.ball_mem_nhds _ hδ))), g, hg.contMDiff.contMDiffOn,
            fun v hv ↦ ?_⟩
        obtain ⟨hvW, hve, hvb⟩ := hv
        simp only [t]
        split_ifs with hvC
        · exact mem_singleton_iff.2 (hgW ⟨hvW, hvC⟩)
        · exact hve _ (Metric.mem_ball.1 hvb)
      · refine ⟨_, inter_mem (hCl.isOpen_compl.mem_nhds hv₀) hev, fun _ ↦ f v₀,
          contMDiffOn_const, fun v hv ↦ ?_⟩
        simp only [t, if_neg (show v ∉ Cl from hv.1)]
        exact hv.2 _ (by simpa using hδ)
  refine ⟨F, contMDiff_iff_contDiff.1 F.contMDiff, fun v hv ↦ ?_, fun v ↦ ?_⟩
  · simpa [t, hv] using hF v
  · have h := hF v
    simp only [t] at h
    split_ifs at h with hC
    · exact mem_of_eq_of_mem (mem_singleton_iff.1 h) (hfP v)
    · exact h (Metric.mem_closedBall.2 le_rfl)

/-- **Smooth data on the standard simplex and on the face hyperplanes extend smoothly**, with
values in an open set which holds those of the data. -/
theorem exists_isSmooth_extension (hG : ContDiff ℝ ∞ G)
    (hb : ∀ j, ExtSimplex.IsSmooth (b j))
    (hbb : ∀ (j k : Fin (l + 1)) (s : ExtSimplex l), s.1 j = 0 → s.1 k = 0 → b j s = b k s)
    (hGb : ∀ (j : Fin (l + 1)) (s : ExtSimplex l),
      (∀ i, 0 ≤ s.1 i) → s.1 j = 0 → b j s = G s.1)
    {P : Set E} (hP : IsOpen P) (hGP : ∀ s : ExtSimplex l, (∀ i, 0 ≤ s.1 i) → G s.1 ∈ P)
    (hbP : ∀ (j : Fin (l + 1)) (s : ExtSimplex l), s.1 j = 0 → b j s ∈ P) :
    ∃ F : ExtSimplex l → E, ExtSimplex.IsSmooth F ∧
      (∀ s : ExtSimplex l, (∀ i, 0 ≤ s.1 i) → F s = G s.1) ∧
      (∀ (j : Fin (l + 1)) (s : ExtSimplex l), s.1 j = 0 → F s = b j s) ∧ ∀ s, F s ∈ P := by
  classical
  choose O g hO hs₀ hg hgO using exists_local_extension hG hb hbb hGb
  obtain ⟨r, hr, hfix⟩ := ExtSimplex.exists_retraction_boundary l
  -- the data, and their continuous extension
  let f : ExtSimplex l → E := fun s ↦
    if ∀ i, 0 ≤ s.1 i then G s.1 else if h : ∃ j, s.1 j = 0 then b h.choose s else G s.1
  have hfG : ∀ s : ExtSimplex l, (∀ i, 0 ≤ s.1 i) → f s = G s.1 := fun s hs ↦ if_pos hs
  have hfb : ∀ (j : Fin (l + 1)) (s : ExtSimplex l), s.1 j = 0 → f s = b j s := fun j s hj ↦ by
    simp only [f]
    split_ifs with h h'
    · exact (hGb j s h hj).symm
    · exact hbb _ _ _ h'.choose_spec hj
    · exact absurd ⟨j, hj⟩ h'
  have hgf : ∀ s₁ s, s ∈ O s₁ → s ∈ simplexUnion l → g s₁ (ExtSimplex.chart l s) = f s := by
    rintro s₁ s hs (hp | ⟨j, hj⟩)
    · rw [hfG s hp, (hgO s₁ s hs).1 hp]
    · rw [hfb j s hj, (hgO s₁ s hs).2 j hj]
  have hf0 : Continuous fun s ↦ f (r s) := by
    refine continuous_iff_continuousAt.2 fun s ↦ ?_
    refine ((hg (r s)).continuous.comp
      ((ExtSimplex.chart l).continuous.comp r.continuous)).continuousAt.congr ?_
    filter_upwards [((hO (r s)).preimage r.continuous).mem_nhds (hs₀ (r s))] with u hu
    exact hgf _ _ hu (hr u)
  have hfP : ∀ s, f (r s) ∈ P := fun s ↦ by
    rcases hr s with hp | ⟨j, hj⟩
    · exact (hfG _ hp).symm ▸ hGP _ hp
    · exact (hfb j _ hj).symm ▸ hbP j _ hj
  obtain ⟨F, hF, hFC, hFP⟩ := exists_contDiff_eqOn_mem
    (f := fun v ↦ f (r ((ExtSimplex.chart l).symm v)))
    (hf0.comp (ExtSimplex.chart l).symm.continuous) hP (fun v ↦ hfP _)
    ((isClosed_simplexUnion l).preimage (ExtSimplex.chart l).symm.continuous) fun v hv ↦
      ⟨_, ((hO ((ExtSimplex.chart l).symm v)).preimage
        (ExtSimplex.chart l).symm.continuous).mem_nhds (hs₀ _), _, hg _, fun u hu ↦ by
          have h := hgf _ _ hu.1 hu.2
          rw [Homeomorph.apply_symm_apply] at h
          exact h.trans (congrArg f (hfix _ hu.2).symm)⟩
  have hF' : ∀ s ∈ simplexUnion l, F (ExtSimplex.chart l s) = f s := fun s hs ↦ by
    have h := hFC (x := ExtSimplex.chart l s) (by simpa using hs)
    simp only [Homeomorph.symm_apply_apply] at h
    rwa [hfix s hs] at h
  exact ⟨fun s ↦ F (ExtSimplex.chart l s),
    ⟨fun x ↦ F (fun i ↦ x i.succ),
      hF.comp (contDiff_pi.2 fun i ↦ contDiff_apply ℝ ℝ i.succ), fun s ↦ rfl⟩,
    fun s hs ↦ (hF' s (Or.inl hs)).trans (hfG s hs),
    fun j s hj ↦ (hF' s (Or.inr ⟨j, hj⟩)).trans (hfb j s hj), fun s ↦ hFP _⟩

end TangleGeneral
