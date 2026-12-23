import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Replace
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.WindowCore

/-!
# A diagram at the rim of a disc of a window

A diagram is transverse to the rim of a disc of a window when no crossing lies on the rim and at
every point of a curve there the distance from the centre has non-zero derivative. Then a point of
a curve inside the disc lies on a loop inside the disc or on an interval of parameters that crosses
the disc from rim to rim, and two such intervals are equal or have no inner parameter in common.

## Main definitions

* `Canon.MarkedSurface.CurveDiagram.IsRimTransverse`;
* `Canon.MarkedSurface.CurveDiagram.IsDiscInterval`.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {r : ℝ}

/-- No crossing of `D` lies on the rim of the disc of radius `r` of the window, and at the rim
every curve runs inwards or outwards with non-zero speed. -/
def IsRimTransverse (D : CurveDiagram S) (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (r : ℝ) :
    Prop :=
  (∀ z ∈ sphere 0 r, φ z ∉ D.crossingPoints) ∧
    ∀ i, ∀ t ∈ innerDomain (D.isArc i), D.curve i t ∈ φ '' sphere 0 r →
      deriv (fun u => ‖invFun φ (D.curve i u)‖ ^ 2) t ≠ 0

/-- The parameters from `a` to `b` cross the disc of radius `r` of the window from rim to rim. -/
def IsDiscInterval (D : CurveDiagram S) (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (r : ℝ)
    (i : Fin D.numCurves) (a b : ℝ) : Prop :=
  a < b ∧ Icc a b ⊆ innerDomain (D.isArc i) ∧ MapsTo (D.curve i) (Ioo a b) (φ '' ball 0 r) ∧
    D.curve i a ∈ φ '' sphere 0 r ∧ D.curve i b ∈ φ '' sphere 0 r

variable (hφ : IsPlanarWindow S φ) {D : CurveDiagram S} {i : Fin D.numCurves}

include hφ

lemma disjoint_image_ball_sphere : Disjoint (φ '' ball 0 r) (φ '' sphere 0 r) :=
  (disjoint_image_iff hφ.2.1).2 sphere_disjoint_ball.symm

lemma isOpen_image_ball : IsOpen (φ '' ball 0 r) := hφ.isOpenMap _ isOpen_ball

/-- The coordinates of a curve of a diagram are smooth in the window. -/
lemma contDiffAt_coord {t : ℝ} (ht : t ∈ innerDomain (D.isArc i))
    (hx : D.curve i t ∈ range φ) : ContDiffAt ℝ ∞ (fun u => invFun φ (D.curve i u)) t := by
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (D.curve i) t :=
    (D.isTransverse.2.1 i).contMDiffAt (mem_of_superset ((isOpen_innerDomain _).mem_nhds ht)
      (innerDomain_subset _))
  obtain ⟨z, hz⟩ := hx
  exact contMDiffAt_iff_contDiffAt.1 ((hz ▸ hφ.contMDiffAt_invFun z).comp t hc)

omit hφ in
lemma continuousOn_curve (D : CurveDiagram S) (i : Fin D.numCurves) :
    ContinuousOn (D.curve i) (paramDomain (D.isArc i)) :=
  (D.isTransverse.2.1 i).continuousOn

/-- The rim points of a curve are those on the boundary of its part in the disc. -/
lemma mem_sphere_of_boundary {b : ℝ} (hb : b ∈ paramDomain (D.isArc i))
    (hout : D.curve i b ∉ φ '' ball 0 r) {T : Set ℝ} (hT : T ⊆ paramDomain (D.isArc i))
    (hin : MapsTo (D.curve i) T (φ '' ball 0 r)) (hcl : b ∈ closure T) :
    D.curve i b ∈ φ '' sphere 0 r := by
  have hcl' : D.curve i b ∈ φ '' closedBall 0 r := by
    have hK : IsClosed (φ '' closedBall 0 r) :=
      ((isCompact_closedBall 0 r).image hφ.1.continuous).isClosed
    refine hK.closure_subset (closure_mono ?_
      (((D.continuousOn_curve i b hb).mono hT).mem_closure_image hcl))
    exact image_subset_iff.2 fun t ht => image_mono ball_subset_closedBall (hin ht)
  obtain ⟨z, hz, he⟩ := hcl'
  rcases (mem_closedBall.1 hz).eq_or_lt with h | h
  · exact ⟨z, mem_sphere.2 h, he⟩
  · exact absurd ⟨z, mem_ball.2 h, he⟩ hout

/-- A parameter with point inside the disc lies on a loop inside the disc or on an interval that
crosses the disc. -/
theorem exists_isDiscInterval {t : ℝ} (ht : t ∈ innerDomain (D.isArc i))
    (hin : D.curve i t ∈ φ '' ball 0 r) :
    (D.isArc i = false ∧ ∀ s, D.curve i s ∈ φ '' ball 0 r) ∨
      ∃ a b, D.IsDiscInterval φ r i a b ∧ t ∈ Ioo a b := by
  refine or_iff_not_imp_left.2 fun hnot => ?_
  -- a parameter outside on either side
  obtain ⟨l, u, hlt, htu, hlu, hl, hu⟩ : ∃ l u, l ≤ t ∧ t ≤ u ∧
      Icc l u ⊆ paramDomain (D.isArc i) ∧ D.curve i l ∉ φ '' ball 0 r ∧
        D.curve i u ∉ φ '' ball 0 r := by
    cases hA : D.isArc i
    · rw [not_and, not_forall] at hnot
      obtain ⟨s, hs⟩ := hnot hA
      have hper : ∀ k : ℤ, D.curve i (s + k) = D.curve i s := fun k => by
        simpa using (D.isTransverse.1 i hA).int_mul k s
      refine ⟨s + (⌊t - s⌋ : ℤ), s + (⌊t - s⌋ + 1 : ℤ), by linarith [Int.floor_le (t - s)], ?_,
        fun x _ => trivial, by rwa [hper], by rwa [hper]⟩
      push_cast
      linarith [Int.lt_floor_add_one (t - s)]
    · rw [hA] at ht
      have hend : ∀ b, D.curve i (endParam b) ∉ φ '' ball 0 r := fun b ⟨z, _, hz⟩ =>
        (hφ.2.2 z).2.1 (hz ▸ (D.isTransverse.2.2.2.1 i hA b).1)
      exact ⟨0, 1, ht.1.le, ht.2.le, subset_rfl, hend false, hend true⟩
  have hc := (D.continuousOn_curve i).mono hlu
  set C := Icc l u ∩ D.curve i ⁻¹' (φ '' ball 0 r)ᶜ
  have hC : IsCompact C :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      (isOpen_image_ball hφ).isClosed_compl) inter_subset_left
  obtain ⟨a, ha⟩ := (hC.inter_right isClosed_Iic).exists_isGreatest
    (s := C ∩ Iic t) ⟨l, ⟨left_mem_Icc.2 (hlt.trans htu), hl⟩, hlt⟩
  obtain ⟨b, hb⟩ := (hC.inter_right isClosed_Ici).exists_isLeast
    (s := C ∩ Ici t) ⟨u, ⟨right_mem_Icc.2 (hlt.trans htu), hu⟩, htu⟩
  have hat : a < t := ha.1.2.lt_of_ne fun e => ha.1.1.2 (e ▸ hin)
  have htb : t < b := hb.1.2.lt_of_ne fun e => hb.1.1.2 (e.symm ▸ hin)
  have hIcc : Icc a b ⊆ Icc l u := Icc_subset_Icc ha.1.1.1.1 hb.1.1.1.2
  have hmid : MapsTo (D.curve i) (Ioo a b) (φ '' ball 0 r) := fun s hs => by
    by_contra hout
    rcases le_total s t with h | h
    · exact (ha.2 ⟨⟨hIcc (Ioo_subset_Icc_self hs), hout⟩, h⟩).not_gt hs.1
    · exact (hb.2 ⟨⟨hIcc (Ioo_subset_Icc_self hs), hout⟩, h⟩).not_gt hs.2
  have hsub : Ioo a b ⊆ paramDomain (D.isArc i) :=
    fun s hs => hlu (hIcc (Ioo_subset_Icc_self hs))
  have hrim : ∀ x ∈ ({a, b} : Set ℝ), D.curve i x ∈ φ '' sphere 0 r := fun x hx => by
    have hxI : x ∈ Icc a b := by rcases hx with rfl | rfl <;> constructor <;> linarith
    refine mem_sphere_of_boundary hφ (hlu (hIcc hxI)) ?_ hsub hmid ?_
    · rcases hx with rfl | rfl
      exacts [ha.1.1.2, hb.1.1.2]
    · rwa [closure_Ioo (hat.trans htb).ne]
  refine ⟨a, b, ⟨hat.trans htb, fun s hs => ?_, hmid, hrim a (by simp), hrim b (by simp)⟩, hat, htb⟩
  have hp := hlu (hIcc hs)
  cases hA : D.isArc i
  · trivial
  · rw [hA] at hp
    obtain ⟨z, -, hz⟩ : D.curve i s ∈ φ '' closedBall 0 r := by
      rcases hs.1.eq_or_lt with rfl | h
      · exact image_mono sphere_subset_closedBall (hrim _ (by simp))
      rcases hs.2.eq_or_lt with rfl | h'
      · exact image_mono sphere_subset_closedBall (hrim _ (by simp))
      exact image_mono ball_subset_closedBall (hmid ⟨h, h'⟩)
    have hend : ∀ b, s ≠ endParam b := fun b e => (hφ.2.2 z).2.1
      (hz.trans (congrArg (D.curve i) e) ▸ (D.isTransverse.2.2.2.1 i hA b).1)
    exact ⟨hp.1.lt_of_ne' (hend false), hp.2.lt_of_ne (hend true)⟩

omit hφ in
/-- An interval across the disc does not contain a whole period. -/
theorem IsDiscInterval.lt_add_one (hD : D.IsRimTransverse φ r) (hφ : IsPlanarWindow S φ) {a b : ℝ}
    (h : D.IsDiscInterval φ r i a b) : b < a + 1 := by
  obtain ⟨hab, hI, hmid, ha, hb⟩ := h
  cases hA : D.isArc i
  swap
  · have h1 := hI (left_mem_Icc.2 hab.le)
    have h2 := hI (right_mem_Icc.2 hab.le)
    rw [hA] at h1 h2
    linarith [h1.1, h2.2]
  have hper := D.isTransverse.1 i hA
  have hdisj := disjoint_image_ball_sphere (r := r) hφ
  by_contra! hle
  rcases hle.lt_or_eq with hlt | rfl
  · exact hdisj.le_bot ⟨hmid ⟨(_root_.lt_add_one a), hlt⟩, (hper a).symm ▸ ha⟩
  set g : ℝ → ℝ := fun u => ‖invFun φ (D.curve i u)‖ ^ 2
  have hin : ∀ u ∈ Ioo (a - 1) (a + 1), g u ≤ g a := by
    intro u hu
    have hga : g a = r ^ 2 := by
      obtain ⟨z, hz, he⟩ := ha
      simp only [g, ← he, leftInverse_invFun hφ.2.1 z, mem_sphere_zero_iff_norm.1 hz]
    rcases eq_or_ne u a with rfl | hne
    · rfl
    obtain ⟨z, hz, he⟩ : D.curve i u ∈ φ '' ball 0 r := by
      rcases hne.lt_or_gt with h | h
      · rw [← hper u]
        exact hmid ⟨by linarith [hu.1], by linarith⟩
      · exact hmid ⟨h, hu.2⟩
    rw [hga]
    simp only [g, ← he, leftInverse_invFun hφ.2.1 z]
    nlinarith [mem_ball_zero_iff.1 hz, norm_nonneg z]
  exact hD.2 i a (hI (left_mem_Icc.2 hab.le)) ha
    (IsLocalMax.deriv_eq_zero (Filter.eventually_of_mem
      (Ioo_mem_nhds (by linarith) ((_root_.lt_add_one a))) hin))

/-- Two intervals across the disc with a common inner parameter are equal. -/
theorem IsDiscInterval.eq_of_mem {a b a' b' t : ℝ} (h : D.IsDiscInterval φ r i a b)
    (h' : D.IsDiscInterval φ r i a' b') (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo a' b') :
    a = a' ∧ b = b' := by
  have hdisj := disjoint_image_ball_sphere (r := r) hφ
  have key : ∀ {a b a' b'}, D.IsDiscInterval φ r i a b → D.IsDiscInterval φ r i a' b' →
      t ∈ Ioo a b → t ∈ Ioo a' b' → a ≤ a' ∧ b' ≤ b := fun h h' ht ht' => by
    constructor <;> by_contra! hlt
    · exact hdisj.le_bot ⟨h'.2.2.1 ⟨hlt, ht.1.trans ht'.2⟩, h.2.2.2.1⟩
    · exact hdisj.le_bot ⟨h'.2.2.1 ⟨ht'.1.trans ht.2, hlt⟩, h.2.2.2.2⟩
  exact ⟨(key h h' ht ht').1.antisymm (key h' h ht' ht).1,
    (key h' h ht' ht).2.antisymm (key h h' ht ht').2⟩

end Canon.MarkedSurface.CurveDiagram

end
