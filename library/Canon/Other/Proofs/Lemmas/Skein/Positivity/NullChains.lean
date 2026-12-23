import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Basic
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SupportedMove
import Canon.Other.Proofs.Lemmas.Skein.Positivity.LoopSelection

/-!
# Null chains and signed classes of curve diagrams

A self crossing of a diagram has a null chain when one of the two closed segments that it cuts off
its curve, for an arc the middle one, is null-homotopic in the free points. With the parity of
their number as a sign, the class of a diagram depends only on its curves up to deformation.

## Main definitions

* `Canon.MarkedSurface.CurveDiagram.nullCrossings`, `signedClass`;
* `Canon.MarkedSurface.CurveDiagram.Deforms`: the curves of a diagram move continuously through
  the free points, the arcs fixed near their ends, onto those of another one;
* `Canon.MarkedSurface.CurveDiagram.IsTaut`: no loop is null-homotopic and no deformation has
  fewer crossings;
* `Canon.MarkedSurface.CurveDiagram.HasNoNullSegment`, `HasSingularBigon`: what tautness excludes;
* `Canon.MarkedSurface.CurveDiagram.HasCyclicCrossings`: the diagrams at the end of the induction.
-/

noncomputable section

open Set

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} (D : CurveDiagram S)

/-- The self crossings of `D` with a null chain. -/
def nullCrossings : Set S.carrier :=
  {x | ∃ i, ∃ s ∈ innerDomain (D.isArc i), ∃ t ∈ innerDomain (D.isArc i),
    IsLoopCrossing (D.curve i) s t ∧ D.curve i s = x ∧
      IsNullSegment S.freePoints (D.curve i) s t}

lemma nullCrossings_subset : D.nullCrossings ⊆ D.crossingPoints := by
  rintro x ⟨i, s, hs, t, ht, ⟨h₁, h₂, h₃⟩, rfl, -⟩
  refine ⟨i, i, s, hs, t, ht, rfl, h₃.symm, ?_⟩
  rintro ⟨-, k, rfl⟩
  have hk₀ : 0 < k := by exact_mod_cast (lt_add_iff_pos_right s).1 h₁
  have hk₁ : k < 1 := by exact_mod_cast (add_lt_add_iff_left s).1 h₂
  omega

/-- The class of a diagram with the parity of its crossings with a null chain as a sign. -/
def signedClass : ClassicalSkeinAlgebra S :=
  (-1 : ℤ) ^ D.nullCrossings.ncard • ClassicalSkeinAlgebra.mk D

lemma signedClass_eq_mk (h : D.nullCrossings = ∅) :
    D.signedClass = ClassicalSkeinAlgebra.mk D := by
  simp [signedClass, h]

/-- The curves of `D` move continuously, inner parameters through the free points, loops as closed
curves and arcs fixed near their ends, to end as curves `c` of the same kinds. -/
def IsDeformation (c : Fin D.numCurves → ℝ → S.carrier)
    (H : Fin D.numCurves → ℝ → ℝ → S.carrier) : Prop :=
  (∀ i, ContinuousOn (fun p : ℝ × ℝ => H i p.1 p.2) (Icc 0 1 ×ˢ paramDomain (D.isArc i))) ∧
  (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ innerDomain (D.isArc i), H i u t ∈ S.freePoints) ∧
  (∀ i, D.isArc i = false → ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (H i u) 1) ∧
  (∀ i, D.isArc i = true → ∃ δ > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (t ≤ δ ∨ 1 - δ ≤ t) → H i u t = D.curve i t) ∧
  (∀ i, EqOn (H i 0) (D.curve i) (paramDomain (D.isArc i))) ∧
  ∀ i, EqOn (H i 1) (c i) (paramDomain (D.isArc i))

/-- `D` deforms to `D'`: up to the numbering, its curves are deformed to those of `D'`. -/
def Deforms (D' : CurveDiagram S) : Prop :=
  ∃ e : Fin D.numCurves ≃ Fin D'.numCurves, (∀ i, D'.isArc (e i) = D.isArc i) ∧
    ∃ H, D.IsDeformation (fun i => D'.curve (e i)) H

lemma deforms_refl : D.Deforms D := by
  refine ⟨Equiv.refl _, fun i => rfl, fun i _ => D.curve i, fun i => ?_,
    fun i u _ t ht => D.isTransverse.mem_freePoints ht, fun i hi u _ => D.isTransverse.1 i hi,
    fun i _ => ⟨1, one_pos, fun u _ t _ _ => rfl⟩, fun i => eqOn_refl _ _,
    fun i => eqOn_refl _ _⟩
  exact (D.isTransverse.2.1 i).continuousOn.comp continuousOn_snd fun p hp => hp.2

variable {D}

/-- Deformations compose. -/
theorem Deforms.trans {D' D'' : CurveDiagram S} (h : D.Deforms D') (h' : D'.Deforms D'') :
    D.Deforms D'' := by
  obtain ⟨e, he, H, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  obtain ⟨e', he', K, k₁, k₂, k₃, k₄, k₅, k₆⟩ := h'
  have hl : ∀ u ∈ Icc (0 : ℝ) 1, u ≤ 1 / 2 → 2 * u ∈ Icc (0 : ℝ) 1 := fun u hu h =>
    ⟨by linarith [hu.1], by linarith⟩
  have hr : ∀ u ∈ Icc (0 : ℝ) 1, ¬u ≤ 1 / 2 → 2 * u - 1 ∈ Icc (0 : ℝ) 1 := fun u hu h =>
    ⟨by linarith [not_le.1 h], by linarith [hu.2]⟩
  refine ⟨e.trans e', fun i => (he' (e i)).trans (he i),
    fun i u t => if u ≤ 1 / 2 then H i (2 * u) t else K (e i) (2 * u - 1) t, fun i => ?_,
    fun i u hu t ht => ?_, fun i hi u hu => ?_, fun i hi => ?_, fun i t ht => ?_,
    fun i t ht => ?_⟩
  · have hp : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ paramDomain (D.isArc i), p.1 = 1 / 2 →
        H i (2 * p.1) p.2 = K (e i) (2 * p.1 - 1) p.2 := fun p hp hp' => by
      rw [show 2 * p.1 = 1 by linarith, sub_self, h₆ i hp.2, k₅ (e i) (by rw [he i]; exact hp.2)]
    refine ContinuousOn.if (fun p hp' => hp p hp'.1 ?_) ?_ ?_
    · exact frontier_le_subset_eq continuous_fst continuous_const hp'.2
    · refine ((h₁ i).comp (f := fun p : ℝ × ℝ => (2 * p.1, p.2))
        (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨?_, hp.1.2⟩).mono
        (inter_subset_inter_right _ (closure_le_eq continuous_fst continuous_const).subset)
      exact hl _ hp.1.1 hp.2
    · refine ((k₁ (e i)).comp (f := fun p : ℝ × ℝ => (2 * p.1 - 1, p.2))
        (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨?_, by rw [he i]; exact hp.1.2⟩).mono
        (inter_subset_inter_right _ (closure_minimal (fun p hp => ?_)
          (isClosed_le (f := fun _ : ℝ × ℝ => (1 / 2 : ℝ)) continuous_const continuous_fst)))
      · exact ⟨show (0 : ℝ) ≤ 2 * p.1 - 1 by linarith [show (1 : ℝ) / 2 ≤ p.1 from hp.2],
          show 2 * p.1 - 1 ≤ (1 : ℝ) by linarith [hp.1.1.2]⟩
      · exact (not_le.1 hp).le
  · show (if _ then _ else _) ∈ S.freePoints
    split
    · exact h₂ i _ (hl u hu ‹_›) t ht
    · exact k₂ (e i) _ (hr u hu ‹_›) t (by rw [he i]; exact ht)
  · intro t
    show (if _ then _ else _) = if _ then _ else _
    split
    · exact h₃ i hi _ (hl u hu ‹_›) t
    · exact k₃ (e i) ((he i).trans hi) _ (hr u hu ‹_›) t
  · obtain ⟨δ, hδ, hd⟩ := h₄ i hi
    obtain ⟨δ', hδ', hd'⟩ := k₄ (e i) ((he i).trans hi)
    refine ⟨min δ δ', lt_min hδ hδ', fun u hu t ht htδ => ?_⟩
    have e₁ := min_le_left δ δ'
    have e₂ := min_le_right δ δ'
    have ht₁ : t ≤ δ ∨ 1 - δ ≤ t := htδ.imp (fun h => h.trans e₁) fun h => by linarith
    have ht₂ : t ≤ δ' ∨ 1 - δ' ≤ t := htδ.imp (fun h => h.trans e₂) fun h => by linarith
    show (if _ then _ else _) = _
    split
    · exact hd _ (hl u hu ‹_›) t ht ht₁
    · exact (hd' _ (hr u hu ‹_›) t ht ht₂).trans <| (h₆ i (by rw [hi]; exact ht)).symm.trans
        (hd 1 ⟨zero_le_one, le_rfl⟩ t ht ht₁)
  · show (if _ then _ else _) = _
    rw [if_pos (by norm_num), mul_zero]; exact h₅ i ht
  · show (if _ then _ else _) = _
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact k₆ (e i) (by rw [he i]; exact ht)

variable (D) in
/-- No loop of `D` is null-homotopic and every diagram to which it deforms has at least as many
crossings. -/
def IsTaut : Prop :=
  (∀ i, D.isArc i = false → ¬IsNullSegment S.freePoints (D.curve i) 0 1) ∧
    ∀ D', D.Deforms D' → D.crossingPoints.ncard ≤ D'.crossingPoints.ncard

/-- Every diagram deforms to one with the fewest crossings among those to which it deforms. -/
theorem exists_deforms_minimal (D : CurveDiagram S) :
    ∃ T, D.Deforms T ∧ T.crossingPoints.ncard ≤ D.crossingPoints.ncard ∧
      ∀ T', T.Deforms T' → T.crossingPoints.ncard ≤ T'.crossingPoints.ncard := by
  classical
  have hne : ∃ n, ∃ T, D.Deforms T ∧ T.crossingPoints.ncard = n := ⟨_, D, D.deforms_refl, rfl⟩
  obtain ⟨T, hT, hn⟩ := Nat.find_spec hne
  exact ⟨T, hT, hn.le.trans (Nat.find_min' hne ⟨D, D.deforms_refl, rfl⟩),
    fun T' h => hn.le.trans (Nat.find_min' hne ⟨T', hT.trans h, rfl⟩)⟩

variable (D) in
/-- No closed segment of a curve of `D`, of length at most a period, is null-homotopic: this says
that no loop is null-homotopic and no crossing has a null chain. -/
def HasNoNullSegment : Prop :=
  ∀ i s t, s < t → t ≤ s + 1 → s ∈ innerDomain (D.isArc i) → t ∈ innerDomain (D.isArc i) →
    ¬IsNullSegment S.freePoints (D.curve i) s t

lemma HasNoNullSegment.nullCrossings_eq (h : D.HasNoNullSegment) : D.nullCrossings = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨i, s, hs, t, ht, hc, _, hn⟩ =>
    h i s t hc.1 hc.2.1.le hs ht hn

lemma HasNoNullSegment.signedClass_eq (h : D.HasNoNullSegment) :
    D.signedClass = ClassicalSkeinAlgebra.mk D :=
  D.signedClass_eq_mk h.nullCrossings_eq

variable (D) in
/-- Two disjoint segments of curves of `D` between two different points are homotopic with fixed
ends in the free points. -/
def HasSingularBigon : Prop :=
  ∃ i j a b c d, |b - a| < 1 ∧ |d - c| < 1 ∧ uIcc a b ⊆ innerDomain (D.isArc i) ∧
    uIcc c d ⊆ innerDomain (D.isArc j) ∧ D.curve i a = D.curve j c ∧ D.curve i b = D.curve j d ∧
    D.curve i a ≠ D.curve i b ∧
    (i = j → ∀ r ∈ uIcc a b, ∀ r' ∈ uIcc c d, ∀ z : ℤ, r' ≠ r + z) ∧
    ∃ x₀ : S.freePoints, RunsIn x₀ (D.curve i) (uIcc a b) ∧ RunsIn x₀ (D.curve j) (uIcc c d) ∧
      segmentValue x₀ (D.curve i) a b = segmentValue x₀ (D.curve j) c d

variable (D) in
/-- Only loops cross, and at each crossing the two loops, for a self crossing its two chains, lie
in one cyclic subgroup of the fundamental group at any base point. -/
def HasCyclicCrossings : Prop :=
  (∀ i j, ∀ s ∈ innerDomain (D.isArc i), ∀ t ∈ innerDomain (D.isArc j),
    D.curve i s = D.curve j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) →
    D.isArc i = false ∧ D.isArc j = false) ∧
  (∀ i, D.isArc i = false → ∀ s t, IsLoopCrossing (D.curve i) s t →
    ∀ x₀ : S.freePoints, RunsIn x₀ (D.curve i) univ →
      InCyclic (segmentValue x₀ (D.curve i) s t) (segmentValue x₀ (D.curve i) t (s + 1))) ∧
  ∀ i j, i ≠ j → D.isArc i = false → D.isArc j = false → ∀ s t, D.curve i s = D.curve j t →
    ∀ x₀ : S.freePoints, RunsIn x₀ (D.curve i) univ → RunsIn x₀ (D.curve j) univ →
      InCyclic (segmentValue x₀ (D.curve i) s (s + 1)) (segmentValue x₀ (D.curve j) t (t + 1))

end Canon.MarkedSurface.CurveDiagram
