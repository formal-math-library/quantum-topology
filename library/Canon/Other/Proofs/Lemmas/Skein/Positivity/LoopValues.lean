import Canon.Other.Proofs.Lemmas.Skein.Positivity.LoopSelection
import Canon.Other.Proofs.Lemmas.Topology.SegmentHomotopy

/-!
# The values of a closed curve over whole periods

The value of a closed curve over `j` periods is conjugate to the `j`-th power of its value over
one period. Closed curves related by a homotopy or by a change of parameter of degree `±1` run in
the same components and have values over a period that are conjugate up to inversion.

## Main results

* `Canon.segmentValue_affine`, `Canon.isConj_segmentValue_periods`;
* `Canon.HasSameLoopValue.of_homotopy`, `Canon.HasSameLoopValue.of_reparam`.
-/

noncomputable section

open Set Function

namespace Canon

variable {Y : Type*} [TopologicalSpace Y] {U : Set Y} {x₀ : U} {f g h : ℝ → Y}

/-- An affine change of parameter of a curve defined for all times. -/
lemma RunsIn.affine (hf : RunsIn x₀ f univ) (θ k : ℝ) :
    RunsIn x₀ (fun t => f (θ + k * t)) univ :=
  ⟨hf.1.comp (Continuous.continuousOn (by fun_prop)) fun _ _ => trivial,
    fun t _ => hf.2 (θ + k * t) trivial⟩

/-- The values of a curve defined for all times after a continuous change of parameter. -/
lemma segmentValue_comp_continuous (hf : RunsIn x₀ f univ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (a b : ℝ) : segmentValue x₀ (f ∘ φ) a b = segmentValue x₀ f (φ a) (φ b) := by
  obtain ⟨l, hl⟩ := (isCompact_uIcc.image hφ).bddBelow (s := φ '' uIcc a b)
  obtain ⟨u, hu⟩ := (isCompact_uIcc.image hφ).bddAbove (s := φ '' uIcc a b)
  have ha : φ a ∈ φ '' uIcc a b := mem_image_of_mem φ left_mem_uIcc
  exact segmentValue_comp ((hl ha).trans (hu ha)) (hf.mono (subset_univ _)) hφ.continuousOn
    fun t ht => ⟨hl (mem_image_of_mem φ ht), hu (mem_image_of_mem φ ht)⟩

/-- The values of a curve after an affine change of parameter. -/
lemma segmentValue_affine (hf : RunsIn x₀ f univ) (θ k a b : ℝ) :
    segmentValue x₀ (fun t => f (θ + k * t)) a b =
      segmentValue x₀ f (θ + k * a) (θ + k * b) :=
  segmentValue_comp_continuous hf (φ := fun t => θ + k * t) (by fun_prop) a b

/-- The value of a closed curve over a period does not depend on its start up to conjugation. -/
lemma isConj_segmentValue_period (hf : RunsIn x₀ f univ) (hper : Periodic f 1) (a : ℝ) :
    IsConj (segmentValue x₀ f 0 1) (segmentValue x₀ f a (a + 1)) := by
  refine isConj_iff.2 ⟨segmentValue x₀ f a 0, ?_⟩
  have e := segmentValue_add_one hf hper 0 a
  rw [zero_add] at e
  rw [← segmentValue_inv' hf, ← e, segmentValue_mul' hf, segmentValue_mul' hf]

/-- Over whole periods the values are powers of the value over one period. -/
lemma segmentValue_add_natCast (hf : RunsIn x₀ f univ) (hper : Periodic f 1) (a : ℝ) (j : ℕ) :
    segmentValue x₀ f a (a + j) = segmentValue x₀ f a (a + 1) ^ j := by
  induction j with
  | zero => simp [segmentValue_self (hf.mono (subset_univ _))]
  | succ j ih =>
    rw [pow_succ', ← ih, ← segmentValue_add_one hf hper a (a + j), segmentValue_mul' hf,
      Nat.cast_add, Nat.cast_one, add_assoc]

/-- The value over `j` periods is conjugate to the `j`-th power of the value over one. -/
lemma isConj_segmentValue_periods (hf : RunsIn x₀ f univ) (hper : Periodic f 1) (a : ℝ) (j : ℕ) :
    IsConj (segmentValue x₀ f 0 1 ^ j) (segmentValue x₀ f a (a + j)) :=
  segmentValue_add_natCast hf hper a j ▸ (isConj_segmentValue_period hf hper a).pow j

/-- Inverses of conjugate elements are conjugate. -/
lemma isConj_inv_of_isConj {G : Type*} [Group G] {a b : G} (hab : IsConj a b) :
    IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 hab
  exact isConj_iff.2 ⟨c, (conj_inv).symm⟩

/-- Two curves run in the same path components of `U`, and there their values over a period are
conjugate to each other or to the inverses. -/
def HasSameLoopValue (U : Set Y) (f g : ℝ → Y) : Prop :=
  ∀ x₀ : U, (RunsIn x₀ f univ ↔ RunsIn x₀ g univ) ∧ (RunsIn x₀ f univ →
    IsConj (segmentValue x₀ f 0 1) (segmentValue x₀ g 0 1) ∨
      IsConj (segmentValue x₀ f 0 1) (segmentValue x₀ g 0 1)⁻¹)

namespace HasSameLoopValue

lemma refl (f : ℝ → Y) : HasSameLoopValue U f f := fun _ => ⟨.rfl, fun _ => .inl (.refl _)⟩

lemma symm (hfg : HasSameLoopValue U f g) : HasSameLoopValue U g f := fun x₀ =>
  ⟨(hfg x₀).1.symm, fun hg => ((hfg x₀).2 ((hfg x₀).1.2 hg)).imp IsConj.symm fun e => by
    simpa using (isConj_inv_of_isConj e).symm⟩

lemma trans (hfg : HasSameLoopValue U f g) (hgh : HasSameLoopValue U g h) :
    HasSameLoopValue U f h := fun x₀ => by
  refine ⟨(hfg x₀).1.trans (hgh x₀).1, fun hf => ?_⟩
  rcases (hfg x₀).2 hf with e | e <;> rcases (hgh x₀).2 ((hfg x₀).1.1 hf) with e' | e'
  · exact .inl (e.trans e')
  · exact .inr (e.trans e')
  · exact .inr (e.trans (isConj_inv_of_isConj e'))
  · exact .inl (e.trans (by simpa using isConj_inv_of_isConj e'))

/-- Closed curves homotopic through closed curves in `U`. -/
theorem of_homotopy {H : ℝ → ℝ → Y}
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ univ))
    (hU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H u t ∈ U)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, Periodic (H u) 1) : HasSameLoopValue U (H 0) (H 1) := by
  intro x₀
  have hback : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine ⟨⟨fun h₀ => RunsIn.of_family hH (fun u hu t _ => hU u hu t) h₀
    (right_mem_Icc.2 zero_le_one), fun h₁ => ?_⟩, fun h₀ => .inl ?_⟩
  · have := RunsIn.of_family (H := fun u => H (1 - u))
      (hH.comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2)) (Continuous.continuousOn (by fun_prop))
        fun p hp => ⟨hback _ hp.1, trivial⟩)
      (fun u hu t _ => hU _ (hback u hu) t) (by simpa using h₁) (right_mem_Icc.2 zero_le_one)
    simpa using this
  · exact isConj_segmentValue_of_homotopy
      (hH.mono (prod_mono_right (subset_univ _))) (fun u hu t _ => hU u hu t)
      (h₀.mono (subset_univ _)) fun u hu => by simpa using (hper u hu 0).symm

/-- A change of parameter of degree `±1`. -/
theorem of_reparam {φ : ℝ → ℝ} {d : ℝ} (hφ : Continuous φ) (hd : d = 1 ∨ d = -1)
    (hφd : ∀ t, φ (t + 1) = φ t + d) (hg : Continuous g) (hgU : ∀ t, g t ∈ U)
    (hgp : Periodic g 1) (he : ∀ t, g (φ t) = f t) : HasSameLoopValue U f g := by
  obtain rfl : f = g ∘ φ := funext fun t => (he t).symm
  intro x₀
  refine ⟨⟨fun hf => RunsIn.of_joined hg.continuousOn isPreconnected_univ (fun t _ => hgU t)
    (t₀ := φ 0) trivial (hf.2 0 trivial).2,
    fun hr => ⟨(hg.comp hφ).continuousOn, fun t _ => hr.2 (φ t) trivial⟩⟩, fun hf => ?_⟩
  have hr : RunsIn x₀ g univ := RunsIn.of_joined hg.continuousOn isPreconnected_univ
    (fun t _ => hgU t) (t₀ := φ 0) trivial (hf.2 0 trivial).2
  have e : φ 1 = φ 0 + d := by simpa using hφd 0
  rw [segmentValue_comp_continuous hr hφ, e]
  rcases hd with rfl | rfl
  · exact .inl (isConj_segmentValue_period hr hgp _).symm
  · have := isConj_segmentValue_period hr hgp (φ 0 + -1)
    rw [neg_add_cancel_right] at this
    exact .inr (segmentValue_inv' hr (φ 0 + -1) (φ 0) ▸ isConj_inv_of_isConj this.symm)

end HasSameLoopValue

end Canon
