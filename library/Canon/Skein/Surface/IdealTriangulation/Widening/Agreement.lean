import Canon.Skein.Surface.IdealTriangulation
import Mathlib.Analysis.Convex.GaugeRescale


open Set CombinatorialTriangulation

namespace IdealTriangulationAgreement

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

theorem fin3_trichotomy (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by revert i j; decide

theorem coords (x : stdSimplex ℝ (Fin 3)) :
    0 ≤ x.1 0 ∧ 0 ≤ x.1 1 ∧ 0 ≤ x.1 2 ∧ x.1 0 + x.1 1 + x.1 2 = 1 := by
  obtain ⟨h0, hs⟩ := x.2
  rw [Fin.sum_univ_three] at hs
  exact ⟨h0 0, h0 1, h0 2, hs⟩

theorem mem_idealTriangleSide_iff (i : Fin 3) (x : stdSimplex ℝ (Fin 3)) :
    x ∈ idealTriangleSide i ↔ x.1 (i + 2) = 0 ∧ 0 < x.1 i ∧ x.1 i < 1 := by
  obtain ⟨h0, h1, h2, hs⟩ := coords x
  constructor
  · rintro ⟨hx, hi⟩
    have a0 := hx 0
    have a1 := hx 1
    have a2 := hx 2
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceAdd] at hi ⊢ <;>
      refine ⟨hi, lt_of_le_of_ne (by assumption) ?_, lt_of_le_of_ne (by linarith) ?_⟩ <;>
      intro h <;>
      first | exact a0 (by linarith) | exact a1 (by linarith) | exact a2 (by linarith)
  · rintro ⟨hi, hp, hl⟩
    refine ⟨fun j hj => ?_, hi⟩
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceAdd] at hi hp hl hj <;> linarith

theorem triangleEdge_coords (i : Fin 3) (t : unitInterval) :
    (triangleEdge i t).1 i = 1 - (t : ℝ) ∧ (triangleEdge i t).1 (i + 1) = t ∧
      (triangleEdge i t).1 (i + 2) = 0 := by
  show ((1 - (t : ℝ)) • Pi.single i 1 + (t : ℝ) • Pi.single (i + 1) 1 : Fin 3 → ℝ) i = _ ∧
    ((1 - (t : ℝ)) • Pi.single i 1 + (t : ℝ) • Pi.single (i + 1) 1 : Fin 3 → ℝ) (i + 1) = _ ∧
    ((1 - (t : ℝ)) • Pi.single i 1 + (t : ℝ) • Pi.single (i + 1) 1 : Fin 3 → ℝ) (i + 2) = _
  rcases fin3_cases i with rfl | rfl | rfl <;> simp

theorem triangleEdge_eq_of_mem (i : Fin 3) (x : stdSimplex ℝ (Fin 3))
    (hx : x ∈ idealTriangleSide i) (t : unitInterval) (ht : (t : ℝ) = 1 - x.1 i) :
    triangleEdge i t = x := by
  obtain ⟨h0, h1, h2, hs⟩ := coords x
  obtain ⟨hi, -, -⟩ := (mem_idealTriangleSide_iff i x).1 hx
  obtain ⟨e0, e1, e2⟩ := triangleEdge_coords i t
  apply Subtype.ext
  funext j
  rcases fin3_trichotomy i j with rfl | rfl | rfl
  · rw [e0, ht]; ring
  · rw [e1, ht]
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceAdd] at hi ⊢ <;> linarith
  · rw [e2, hi]

theorem triangleEdge_mem_idealTriangleSide (i : Fin 3) (t : unitInterval)
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) : triangleEdge i t ∈ idealTriangleSide i := by
  obtain ⟨e0, -, e2⟩ := triangleEdge_coords i t
  rw [mem_idealTriangleSide_iff, e0, e2]
  exact ⟨rfl, by linarith [ht.2], by linarith [ht.1]⟩

theorem exists_homeomorph_idealTriangleSide_Ioo (i : Fin 3) :
    ∃ e : idealTriangleSide i ≃ₜ Ioo (0 : ℝ) 1, (∀ x, (e x : ℝ) = x.1.1 i) ∧
      ∀ (s : Ioo (0 : ℝ) 1) (t : unitInterval), (t : ℝ) = 1 - s →
        (e.symm s : stdSimplex ℝ (Fin 3)) = triangleEdge i t := by
  let par : Ioo (0 : ℝ) 1 → unitInterval := fun s =>
    ⟨1 - (s : ℝ), by linarith [s.2.2], by linarith [s.2.1]⟩
  have hpar : Continuous par := Continuous.subtype_mk (by fun_prop) _
  have hmem : ∀ s : Ioo (0 : ℝ) 1, triangleEdge i (par s) ∈ idealTriangleSide i := fun s =>
    triangleEdge_mem_idealTriangleSide i _ ⟨by simp [par]; exact s.2.2, by simp [par]; exact s.2.1⟩
  let e : idealTriangleSide i ≃ₜ Ioo (0 : ℝ) 1 :=
    { toFun := fun x => ⟨x.1.1 i, ((mem_idealTriangleSide_iff i x.1).1 x.2).2⟩
      invFun := fun s => ⟨triangleEdge i (par s), hmem s⟩
      left_inv := fun x => Subtype.ext (triangleEdge_eq_of_mem i x.1 x.2 _ rfl)
      right_inv := fun s => Subtype.ext (by
        show (triangleEdge i (par s)).1 i = s
        rw [(triangleEdge_coords i _).1]
        simp [par])
      continuous_toFun := Continuous.subtype_mk
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk ((triangleEdge i).continuous.comp hpar) _ }
  refine ⟨e, fun x => rfl, fun s t ht => ?_⟩
  show triangleEdge i (par s) = triangleEdge i t
  congr 1
  exact Subtype.ext ht.symm

theorem image_triangleEdge_eq_idealTriangleSide (i : Fin 3) :
    triangleEdge i '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} = idealTriangleSide i ∧
      InjOn (triangleEdge i) {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
  refine ⟨subset_antisymm ?_ fun x hx => ?_, fun s _ t _ hst => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact triangleEdge_mem_idealTriangleSide i t ht
  · obtain ⟨-, hp, hl⟩ := (mem_idealTriangleSide_iff i x).1 hx
    refine ⟨⟨1 - x.1 i, by linarith, by linarith⟩, ⟨by simp; exact hl, by simp; exact hp⟩, ?_⟩
    exact triangleEdge_eq_of_mem i x hx _ rfl
  · have h := congrArg (fun y : stdSimplex ℝ (Fin 3) => y.1 i) hst
    simp only [(triangleEdge_coords i _).1] at h
    exact Subtype.ext (by linarith)

theorem isConnected_idealTriangleSide (i : Fin 3) : IsConnected (idealTriangleSide i) := by
  obtain ⟨e, -⟩ := exists_homeomorph_idealTriangleSide_Ioo i
  have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Ioo (by norm_num))
  exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)

theorem connectedComponentIn_boundary_eq_idealTriangleSide (i : Fin 3)
    (x : stdSimplex ℝ (Fin 3)) (hx : x ∈ idealTriangleSide i) :
    connectedComponentIn {y | y ∈ idealTriangle ∧ ∃ j, y.1 j = 0} x = idealTriangleSide i := by
  have hsub : idealTriangleSide i ⊆ {y | y ∈ idealTriangle ∧ ∃ j, y.1 j = 0} :=
    fun y hy => ⟨hy.1, i + 2, hy.2⟩
  refine subset_antisymm ?_
    ((isConnected_idealTriangleSide i).isPreconnected.subset_connectedComponentIn hx hsub)
  have hC := isPreconnected_connectedComponentIn (F := {y | y ∈ idealTriangle ∧ ∃ j, y.1 j = 0})
    (x := x)
  have hCB := connectedComponentIn_subset {y | y ∈ idealTriangle ∧ ∃ j, y.1 j = 0} x
  have hxC : x ∈ connectedComponentIn {y | y ∈ idealTriangle ∧ ∃ j, y.1 j = 0} x :=
    mem_connectedComponentIn (hsub hx)
  have hcl : ∀ k : Fin 3, IsClosed {y : stdSimplex ℝ (Fin 3) | y.1 k = 0} := fun k =>
    isClosed_eq ((continuous_apply k).comp continuous_subtype_val) continuous_const
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hC {y | y.1 (i + 2) = 0}
      ({y | y.1 i = 0} ∪ {y | y.1 (i + 1) = 0}) (hcl _) ((hcl _).union (hcl _))
      (fun y hy => by
        obtain ⟨-, j, hj⟩ := hCB hy
        rcases fin3_trichotomy i j with rfl | rfl | rfl
        · exact Or.inr (Or.inl hj)
        · exact Or.inr (Or.inr hj)
        · exact Or.inl hj)
      (Set.eq_empty_iff_forall_notMem.2 fun y ⟨hy, h2, h01⟩ => by
        obtain ⟨hyT, -⟩ := hCB hy
        obtain ⟨g0, g1, g2, gs⟩ := coords y
        simp only [Set.mem_ofPred_eq, mem_union] at h2 h01
        have a0 := hyT 0
        have a1 := hyT 1
        have a2 := hyT 2
        rcases fin3_cases i with rfl | rfl | rfl <;>
          simp only [Fin.isValue, Fin.reduceAdd] at h2 h01 <;>
          rcases h01 with h | h <;>
          first | exact a0 (by linarith) | exact a1 (by linarith) | exact a2 (by linarith))
    with h | h
  · exact fun y hy => ⟨(hCB hy).1, h hy⟩
  · exfalso
    obtain ⟨hxT, -⟩ := hsub hx
    obtain ⟨g0, g1, g2, gs⟩ := coords x
    have a0 := hxT 0
    have a1 := hxT 1
    have a2 := hxT 2
    have h2 := hx.2
    have h01 := h hxC
    simp only [Set.mem_ofPred_eq, mem_union] at h01
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceAdd] at h2 h01 <;>
      rcases h01 with h | h <;>
      first | exact a0 (by linarith) | exact a1 (by linarith) | exact a2 (by linarith)

section Disc

open Metric

theorem convex_chartTriangle :
    Convex ℝ {z : ℂ | -1/3 ≤ z.re ∧ -1/3 ≤ z.im ∧ z.re + z.im ≤ 1/3} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero] at hx hy ⊢
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]

theorem isClosed_chartTriangle :
    IsClosed {z : ℂ | -1/3 ≤ z.re ∧ -1/3 ≤ z.im ∧ z.re + z.im ≤ 1/3} :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const))

theorem isOpen_chartTriangle_strict :
    IsOpen {z : ℂ | -1/3 < z.re ∧ -1/3 < z.im ∧ z.re + z.im < 1/3} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))

theorem chartTriangle_mem_nhds :
    {z : ℂ | -1/3 ≤ z.re ∧ -1/3 ≤ z.im ∧ z.re + z.im ≤ 1/3} ∈ nhds (0 : ℂ) :=
  Filter.mem_of_superset (isOpen_chartTriangle_strict.mem_nhds (by norm_num))
    fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩

theorem isBounded_chartTriangle :
    Bornology.IsBounded {z : ℂ | -1/3 ≤ z.re ∧ -1/3 ≤ z.im ∧ z.re + z.im ≤ 1/3} := by
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
  rw [mem_closedBall, dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  obtain ⟨h1, h2, h3⟩ := hz
  have a1 : |z.re| ≤ 2 / 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |z.im| ≤ 2 / 3 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

theorem interior_chartTriangle :
    interior {z : ℂ | -1/3 ≤ z.re ∧ -1/3 ≤ z.im ∧ z.re + z.im ≤ 1/3} =
      {z : ℂ | -1/3 < z.re ∧ -1/3 < z.im ∧ z.re + z.im < 1/3} := by
  refine subset_antisymm (fun z hz => ?_)
    (interior_maximal (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) isOpen_chartTriangle_strict)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  have hm : ∀ w : ℂ, ‖w‖ < ε → -1/3 ≤ (z + w).re ∧ -1/3 ≤ (z + w).im ∧
      (z + w).re + (z + w).im ≤ 1/3 := fun w hw =>
    hb (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hw)
  have h2 : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; exact half_lt_self hε
  have e1 := hm (-((ε / 2 : ℝ) : ℂ)) (by rw [norm_neg]; exact h2)
  have e2 := hm (-(((ε / 2 : ℝ) : ℂ) * Complex.I))
    (by rw [norm_neg, norm_mul, Complex.norm_I, mul_one]; exact h2)
  have e3 := hm ((ε / 2 : ℝ) : ℂ) h2
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero, neg_zero] at e1 e2 e3
  exact ⟨by linarith [e1.1], by linarith [e2.2.1], by linarith [e3.2.2]⟩

theorem chart_re (x : stdSimplex ℝ (Fin 3)) :
    (((x.1 0 - 1/3 : ℝ) : ℂ) + ((x.1 1 - 1/3 : ℝ) : ℂ) * Complex.I).re = x.1 0 - 1/3 := by
  simp

theorem chart_im (x : stdSimplex ℝ (Fin 3)) :
    (((x.1 0 - 1/3 : ℝ) : ℂ) + ((x.1 1 - 1/3 : ℝ) : ℂ) * Complex.I).im = x.1 1 - 1/3 := by
  simp

theorem exists_homeomorph_stdSimplex_closedBall :
    ∃ Φ : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1,
      (∀ x, (∃ j, x.1 j = 0) ↔ (Φ x : ℂ) ∈ sphere (0 : ℂ) 1) ∧
      (∀ x, x ∈ idealTriangle ↔ ∀ k, x ≠ ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩) ∧
      0 < ((Φ ⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩ : ℂ) -
            Φ ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩).re *
          ((Φ ⟨Pi.single 2 1, single_mem_stdSimplex ℝ 2⟩ : ℂ) -
            Φ ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩).im -
        ((Φ ⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩ : ℂ) -
            Φ ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩).im *
          ((Φ ⟨Pi.single 2 1, single_mem_stdSimplex ℝ 2⟩ : ℂ) -
            Φ ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩).re := by
  set S : Set ℂ := {z : ℂ | -1/3 ≤ z.re ∧ -1/3 ≤ z.im ∧ z.re + z.im ≤ 1/3} with hSdef
  let h := gaugeRescaleHomeomorph S (closedBall (0 : ℂ) 1) convex_chartTriangle
    chartTriangle_mem_nhds (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_chartTriangle)
    (convex_closedBall 0 1) (closedBall_mem_nhds 0 one_pos)
    (NormedSpace.isVonNBounded_closedBall ℝ ℂ 1)
  have hS : h '' S = closedBall 0 1 := by
    have := image_gaugeRescaleHomeomorph_closure convex_chartTriangle chartTriangle_mem_nhds
      (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_chartTriangle)
      (convex_closedBall (0 : ℂ) 1) (closedBall_mem_nhds 0 one_pos)
      (NormedSpace.isVonNBounded_closedBall ℝ ℂ 1)
    rwa [isClosed_chartTriangle.closure_eq, isClosed_closedBall.closure_eq] at this
  have hF : h '' frontier S = sphere 0 1 := by
    rw [h.image_frontier, hS, frontier_closedBall' 0 1]
  let P : stdSimplex ℝ (Fin 3) → ℂ := fun x =>
    ((x.1 0 - 1/3 : ℝ) : ℂ) + ((x.1 1 - 1/3 : ℝ) : ℂ) * Complex.I
  have hPS : ∀ x, P x ∈ S := fun x => by
    obtain ⟨g0, g1, g2, gs⟩ := coords x
    show -1/3 ≤ (P x).re ∧ -1/3 ≤ (P x).im ∧ (P x).re + (P x).im ≤ 1/3
    rw [chart_re, chart_im]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hPinj : Function.Injective P := fun x y hxy => by
    have hr := congrArg Complex.re hxy
    have hi := congrArg Complex.im hxy
    rw [chart_re, chart_re] at hr
    rw [chart_im, chart_im] at hi
    obtain ⟨-, -, -, xs⟩ := coords x
    obtain ⟨-, -, -, ys⟩ := coords y
    apply Subtype.ext
    funext j
    rcases fin3_cases j with rfl | rfl | rfl <;> linarith
  have hPsurj : ∀ z ∈ S, ∃ x, P x = z := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hz
    refine ⟨⟨![z.re + 1/3, z.im + 1/3, 1/3 - z.re - z.im], fun j => ?_, ?_⟩, ?_⟩
    · rcases fin3_cases j with rfl | rfl | rfl <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; ring
    · apply Complex.ext <;> simp [P]
  have hΦmem : ∀ x, h (P x) ∈ closedBall (0 : ℂ) 1 := fun x => hS ▸ mem_image_of_mem h (hPS x)
  let f : stdSimplex ℝ (Fin 3) → closedBall (0 : ℂ) 1 := fun x => ⟨h (P x), hΦmem x⟩
  have hfc : Continuous f := by
    refine Continuous.subtype_mk (h.continuous.comp ?_) _
    have hc : ∀ j : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j := fun j =>
      (continuous_apply j).comp continuous_subtype_val
    exact (Complex.continuous_ofReal.comp ((hc 0).sub continuous_const)).add
      ((Complex.continuous_ofReal.comp ((hc 1).sub continuous_const)).mul continuous_const)
  have hfb : Function.Bijective f := by
    refine ⟨fun x y hxy => hPinj (h.injective (congrArg Subtype.val hxy)), fun w => ?_⟩
    obtain ⟨z, hz, hzw⟩ := (hS.symm ▸ w.2 : (w : ℂ) ∈ h '' S)
    obtain ⟨x, rfl⟩ := hPsurj z hz
    exact ⟨x, Subtype.ext hzw⟩
  let Φ : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1 :=
    hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
  have hΦ : ∀ x, (Φ x : ℂ) = h (P x) := fun x => rfl
  have hbd : ∀ x, (∃ j, x.1 j = 0) ↔ P x ∈ frontier S := fun x => by
    obtain ⟨g0, g1, g2, gs⟩ := coords x
    rw [frontier, isClosed_chartTriangle.closure_eq, interior_chartTriangle]
    show _ ↔ P x ∈ S ∧ ¬(-1/3 < (P x).re ∧ -1/3 < (P x).im ∧ (P x).re + (P x).im < 1/3)
    rw [chart_re, chart_im]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨hPS x, fun ⟨a, b, c⟩ => ?_⟩
      rcases fin3_cases j with rfl | rfl | rfl <;> linarith
    · rintro ⟨-, hn⟩
      by_contra hne
      push Not at hne
      exact hn ⟨by linarith [lt_of_le_of_ne g0 (hne 0).symm],
        by linarith [lt_of_le_of_ne g1 (hne 1).symm],
        by linarith [lt_of_le_of_ne g2 (hne 2).symm]⟩
  have hsph : ∀ x, (∃ j, x.1 j = 0) ↔ (Φ x : ℂ) ∈ sphere (0 : ℂ) 1 := fun x => by
    rw [hbd, hΦ, ← hF, h.injective.mem_set_image]
  refine ⟨Φ, hsph, fun x => ?_, ?_⟩
  · obtain ⟨g0, g1, g2, gs⟩ := coords x
    constructor
    · rintro hx k rfl
      exact hx k (Pi.single_eq_same k 1)
    · intro hx j hj
      apply hx j
      apply Subtype.ext
      funext k
      rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
        simp <;> linarith
  · have hw : ∀ k : Fin 3, (Φ ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩ : ℂ) =
        (gauge S (P ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩) /
          gauge (closedBall (0 : ℂ) 1) (P ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩)) •
          P ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩ := fun k => rfl
    have hc : ∀ k : Fin 3, 0 < gauge S (P ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩) /
        gauge (closedBall (0 : ℂ) 1) (P ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩) := by
      intro k
      refine lt_of_le_of_ne (div_nonneg (gauge_nonneg _) (gauge_nonneg _)) fun h0 => ?_
      have hs := (hsph ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩).1
        ⟨k + 1, by rcases fin3_cases k with rfl | rfl | rfl <;> simp⟩
      rw [hw k, ← h0, zero_smul, mem_sphere_iff_norm, sub_zero, norm_zero] at hs
      exact zero_ne_one hs
    rw [hw 0, hw 1, hw 2]
    have c0 := hc 0
    have c1 := hc 1
    have c2 := hc 2
    generalize gauge S (P ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩) /
        gauge (closedBall (0 : ℂ) 1) (P ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩) = a at c0 ⊢
    generalize gauge S (P ⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩) /
        gauge (closedBall (0 : ℂ) 1) (P ⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩) = b at c1 ⊢
    generalize gauge S (P ⟨Pi.single 2 1, single_mem_stdSimplex ℝ 2⟩) /
        gauge (closedBall (0 : ℂ) 1) (P ⟨Pi.single 2 1, single_mem_stdSimplex ℝ 2⟩) = c at c2 ⊢
    simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, P]
    simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num
    nlinarith [mul_pos c0 c1, mul_pos c1 c2, mul_pos c0 c2]

theorem exists_homeomorph_idealTriangle_closedBall_diff :
    ∃ w : Fin 3 → ℂ, (∀ k, w k ∈ sphere (0 : ℂ) 1) ∧
      0 < (w 1 - w 0).re * (w 2 - w 0).im - (w 1 - w 0).im * (w 2 - w 0).re ∧
      Nonempty (idealTriangle ≃ₜ (closedBall (0 : ℂ) 1 \ range w : Set ℂ)) := by
  obtain ⟨Φ, hsph, hid, hor⟩ := exists_homeomorph_stdSimplex_closedBall
  let w : Fin 3 → ℂ := fun k => Φ ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩
  refine ⟨w, fun k => (hsph _).1 ⟨k + 1, ?_⟩, hor, ?_⟩
  · rcases fin3_cases k with rfl | rfl | rfl <;> simp
  let g : idealTriangle → ℂ := fun x => Φ x.1
  have hg : Topology.IsEmbedding g :=
    (Topology.IsEmbedding.subtypeVal.comp Φ.isEmbedding).comp Topology.IsEmbedding.subtypeVal
  have hr : range g = closedBall (0 : ℂ) 1 \ range w := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(Φ x.1).2, ?_⟩
      rintro ⟨k, hk⟩
      exact (hid x.1).1 x.2 k (Φ.injective (Subtype.ext hk)).symm
    · rintro ⟨hz, hw⟩
      refine ⟨⟨Φ.symm ⟨z, hz⟩, (hid _).2 fun k hk => hw ⟨k, ?_⟩⟩, ?_⟩
      · show (Φ ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩ : ℂ) = z
        rw [← hk, Φ.apply_symm_apply]
      · show (Φ (Φ.symm ⟨z, hz⟩) : ℂ) = z
        rw [Φ.apply_symm_apply]
  exact ⟨hg.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

end Disc

end IdealTriangulationAgreement
