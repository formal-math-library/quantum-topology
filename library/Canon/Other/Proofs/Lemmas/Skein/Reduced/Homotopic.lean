import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.StatedDetermines
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerArcShape
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerEdge
import Canon.Other.Proofs.Lemmas.Skein.Reduced.ShrunkArc

/-!
# Chords are parallel to their corner

The chords about a marked point are homotopic to its corner arc with ends moving in the boundary,
so arcs over them are parallel to that corner, and all corner arcs at one point are homotopic.

## Main results

* `Canon.Skein.IsCornerChart.areHomotopicArcs_chordArc`
* `Canon.Skein.IsCornerArc.areHomotopicArcs`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.Skein

namespace Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T T' : Tangle F} {i : Fin T.numArcs} {j : Fin T'.numArcs}

/-- Arcs with one projection, up to turning round, are homotopic. -/
lemma AreHomotopicArcs.of_eqOn (r : Bool)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).proj.1 = (T'.arc j (if r then 1 - t else t)).proj.1) :
    T.AreHomotopicArcs i T' j := by
  refine ⟨r, fun q => (T.arc i q.2).proj.1, ?_, fun _ _ => rfl, h,
    fun b _ _ => T.isTangleBand.end_boundary i b⟩
  exact (continuous_fst.comp_continuousOn
    ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ) _).comp_continuousOn
      (T.isTangleBand.smooth i).continuousOn)).comp continuous_snd.continuousOn fun _ hq => hq.2

end Tangle

namespace IsCornerChart

variable {S : MarkedSurface} {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}
  (hψ : IsCornerChart S p ψ)

/-- The shadow of the corner arc is the half circle of radius `1 / 2`. -/
lemma proj_cornerArc (ε ε' : ℤˣ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((hψ.cornerArc ε ε').arc (0 : Fin 1) t).proj.1 = hψ.wedgePoint (1 - t) (-log 2) := by
  refine Subtype.ext ?_
  rw [hψ.val_wedgePoint ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩]
  show (insertPoint ψ (1 / 2) (1 / 2) (cornerBand (projIcc 0 1 zero_le_one t))).proj.1 = _
  rw [projIcc_of_mem _ ht, cornerBand, hψ.insertPoint_verticalPoint]
  simp only [wedgeX, wedgeY, exp_neg, exp_log two_pos, show π * (1 - t) = π - π * t by ring,
    sin_pi_sub, cos_pi_sub]
  show ψ (planeCoords _ _) = _
  congr 2 <;> ring

/-- A chord about a marked point is homotopic to the corner arc there. -/
lemma areHomotopicArcs_chordArc (y : ℝ) {hb ha : ℝ} (hhb : hb ∈ Ioo (0 : ℝ) 1)
    (hha : ha ∈ Ioo (0 : ℝ) 1) (hne : hb ≠ ha) (ε ε' δ δ' : ℤˣ) :
    (hψ.cornerArc ε ε').toTangle.AreHomotopicArcs (0 : Fin 1)
      (hψ.chordArc y hhb hha hne δ δ').toTangle (0 : Fin 1) := by
  set H : ℝ × ℝ → S.punctured := fun q =>
    hψ.wedgePoint (1 - q.2) ((1 - q.1) * -log 2 + q.1 * y)
  refine ⟨true, H, ?_, fun t ht => ?_, fun t ht => ?_, fun b s hs => ?_⟩
  · exact (hψ.contMDiffOn_wedgePoint (P := ℝ × ℝ) (x := fun q => 1 - q.2)
      (y := fun q => (1 - q.1) * -log 2 + q.1 * y) (by fun_prop) (by fun_prop)
      fun q hq => ⟨sub_nonneg.2 hq.2.2, sub_le_self _ hq.2.1⟩).continuousOn
  · rw [hψ.proj_cornerArc ε ε' ht]
    simp [H]
  · simp [H, wedgeFrame, Bigon.StripCurve.coord, Bigon.chordCurve]
  · have hb' : (1 - endTime b) = 0 ∨ (1 - endTime b) = 1 := by cases b <;> simp [endTime]
    have hm : 1 - endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
    rw [(𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val, hψ.val_wedgePoint hm,
      hψ.chart.isBoundaryPoint_iff, isBoundaryPoint_halfPlane,
      planeCoords_zero (wedgeX_nonneg hm _)]
    exact wedgeX_of_edge hb' _

private lemma wedge_arccos {X Y : ℝ} (hX : 0 ≤ X) (h : X ^ 2 + Y ^ 2 ≠ 0) :
    wedgeX (arccos (Y / √(X ^ 2 + Y ^ 2)) / π) (log √(X ^ 2 + Y ^ 2)) = X ∧
      wedgeY (arccos (Y / √(X ^ 2 + Y ^ 2)) / π) (log √(X ^ 2 + Y ^ 2)) = Y := by
  have h0 : 0 < √(X ^ 2 + Y ^ 2) := sqrt_pos.2 (lt_of_le_of_ne (by positivity) h.symm)
  have hY : |Y| ≤ √(X ^ 2 + Y ^ 2) := abs_le_sqrt (by nlinarith)
  obtain ⟨hY₁, hY₂⟩ := abs_le.1 hY
  simp only [wedgeX, wedgeY, exp_log h0, mul_div_cancel₀ _ pi_ne_zero, sin_arccos]
  rw [cos_arccos (by rw [le_div_iff₀ h0]; linarith) (by rw [div_le_one h0]; linarith)]
  refine ⟨?_, mul_div_cancel₀ _ h0.ne'⟩
  conv_rhs => rw [← sqrt_sq hX]
  rw [← sqrt_mul (by positivity)]
  congr 1
  rw [div_pow, sq_sqrt (by positivity)]
  field_simp
  ring

include hψ in
/-- Corner arcs of two charts at one marked point are homotopic. -/
theorem areHomotopicArcs_cornerArc {ψ' : EuclideanHalfSpace 2 → S.carrier}
    (hψ' : IsCornerChart S p ψ') (ε ε' δ δ' : ℤˣ) :
    (hψ.cornerArc ε ε').toTangle.AreHomotopicArcs (0 : Fin 1)
      (hψ'.cornerArc δ δ').toTangle (0 : Fin 1) := by
  have h13 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  -- a radius up to which the first chart stays in the range of the second
  obtain ⟨y, hy⟩ : ∃ y : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ u ≤ y,
      (hψ.wedgePoint x u : S.carrier) ∈ range ψ' := by
    obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1
      ((hψ'.chart.1.isOpen_range).preimage hψ.chart.1.continuous)
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hU (halfPlanePoint 0).1
      (hUe.ge (show ψ (halfPlanePoint 0) ∈ range ψ' from
        ⟨halfPlanePoint 0, hψ'.origin.trans hψ.origin.symm⟩))
    refine ⟨log (d / 2), fun x hx u hu => ?_⟩
    rw [hψ.val_wedgePoint hx]
    refine hUe.le (hball ?_)
    have he : exp u ≤ d / 2 := (exp_le_exp.2 hu).trans (exp_log (by linarith)).le
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two,
      planeCoords_zero (wedgeX_nonneg hx u), planeCoords_one (wedgeX_nonneg hx u)]
    have h2 := sq_wedge x u
    simp [halfPlanePoint, h2, sqrt_sq (exp_pos u).le]
    linarith
  set c : ℝ → S.punctured := fun t => hψ.wedgePoint t y
  set g : ℝ → EuclideanHalfSpace 2 := fun t => Function.invFun ψ' (c t).1
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, ψ' (g t) = (c t).1 := fun t ht =>
    Function.invFun_eq (hy t ht y le_rfl)
  have hinv : ∀ z ∈ range ψ', ContinuousAt (Function.invFun ψ') z := by
    rintro _ ⟨v, rfl⟩
    exact (hψ'.chart.contMDiffAt_invFun v).continuousAt
  set X : ℝ → ℝ := fun t => (g t).1 0
  set Y : ℝ → ℝ := fun t => (g t).1 1
  have hgc : ContinuousOn g (Icc 0 1) := fun t ht =>
    (hinv _ (hy t ht y le_rfl)).comp_continuousWithinAt (f := fun t => (c t).1)
      ((continuous_subtype_val.comp_continuousOn (hψ.contMDiffOn_wedgePoint (P := ℝ)
        (x := fun s => s) (y := fun _ => y) contDiff_id contDiff_const
        fun s hs => hs).continuousOn) t ht)
  have hXc : ∀ k : Fin 2, ContinuousOn (fun t => (g t).1 k) (Icc 0 1) := fun k =>
    ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val).comp_continuousOn hgc
  have hX : ∀ t, 0 ≤ X t := fun t => (g t).2
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, X t ^ 2 + Y t ^ 2 ≠ 0 := by
    intro t ht e
    have e0 : X t = 0 ∧ Y t = 0 := by
      constructor <;> nlinarith [sq_nonneg (X t), sq_nonneg (Y t)]
    refine (c t).2 ?_
    rw [← hg t ht, show g t = halfPlanePoint 0 from Subtype.ext (by
      ext i; fin_cases i <;> simp [halfPlanePoint] <;> [exact e0.1; exact e0.2]), hψ'.origin]
    exact hψ.mem
  set A : ℝ → ℝ := fun t => arccos (Y t / √(X t ^ 2 + Y t ^ 2)) / π
  set B : ℝ → ℝ := fun t => log √(X t ^ 2 + Y t ^ 2)
  have hA : ∀ t, A t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨div_nonneg (arccos_nonneg _) pi_pos.le, (div_le_one pi_pos).2 (arccos_le_pi _)⟩
  have hsc : ContinuousOn (fun t => √(X t ^ 2 + Y t ^ 2)) (Icc 0 1) :=
    (((hXc 0).pow 2).add ((hXc 1).pow 2)).sqrt
  have hs0 : ∀ t ∈ Icc (0 : ℝ) 1, √(X t ^ 2 + Y t ^ 2) ≠ 0 := fun t ht =>
    (sqrt_pos.2 (lt_of_le_of_ne (by positivity) (hne t ht).symm)).ne'
  have hAc : ContinuousOn A (Icc 0 1) :=
    (continuous_arccos.comp_continuousOn ((hXc 1).div hsc hs0)).div_const _
  have hBc : ContinuousOn B (Icc 0 1) := hsc.log hs0
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, hψ'.wedgePoint (A t) (B t) = c t := fun t ht => by
    refine Subtype.ext ?_
    rw [hψ'.val_wedgePoint (hA t), (wedge_arccos (hX t) (hne t ht)).1,
      (wedge_arccos (hX t) (hne t ht)).2, ← hg t ht]
    congr 1
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact planeCoords_zero (hX t)
    · exact planeCoords_one (hX t)
  -- the two ends lie on the two sides of the marked point
  set f : ℝ → ℝ := fun v => (Function.invFun ψ' (ψ (edgePoint v))).1 1
  set d : ℝ := exp y
  have hfr : ∀ v ∈ Icc (-d) d, ψ (edgePoint v) ∈ range ψ' := by
    intro v hv
    rcases lt_trichotomy v 0 with h | rfl | h
    · have := hy 1 (by simp) (log (-v)) ((log_le_iff_le_exp (by linarith)).2 (by linarith [hv.1]))
      rwa [(hψ.val_wedgePoint_edge _).1, exp_log (by linarith), neg_neg] at this
    · exact ⟨edgePoint 0, by rw [edgePoint_zero]; exact hψ'.origin.trans hψ.origin.symm⟩
    · have := hy 0 (by simp) (log v) ((log_le_iff_le_exp h).2 hv.2)
      rwa [(hψ.val_wedgePoint_edge _).2, exp_log h] at this
  have hfe : ∀ v ∈ Icc (-d) d, ψ' (edgePoint (f v)) = ψ (edgePoint v) ∧
      (Function.invFun ψ' (ψ (edgePoint v))).1 0 = 0 := by
    intro v hv
    have e : ψ' (Function.invFun ψ' (ψ (edgePoint v))) = ψ (edgePoint v) :=
      Function.invFun_eq (hfr v hv)
    have h0 : (Function.invFun ψ' (ψ (edgePoint v))).1 0 = 0 :=
      (isBoundaryPoint_halfPlane _).1 (hψ'.chart.isBoundaryPoint_iff.1 (by
        rw [e]; exact hψ.chart.isBoundaryPoint_iff.2 ((isBoundaryPoint_halfPlane _).2
          (by simp [edgePoint_val]))))
    refine ⟨?_, h0⟩
    conv_rhs => rw [← e]
    congr 1
    refine Subtype.ext ?_
    rw [edgePoint_val]
    ext i
    fin_cases i
    · simpa using h0.symm
    · simp [f]
  have hd : 0 < d := exp_pos y
  have hfi : InjOn f (Icc (-d) d) := fun v hv w hw e => by
    have := hψ.chart.1.injective ((hfe v hv).1.symm.trans ((congrArg (fun r => ψ' (edgePoint r))
      e).trans (hfe w hw).1))
    simpa [edgePoint_val] using congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) this
  have hfc : ContinuousOn f (Icc (-d) d) := fun v hv =>
    (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).continuousAt.comp
      (hinv _ (hfr v hv))).comp_continuousWithinAt (f := fun v => ψ (edgePoint v))
        ((hψ.chart.1.continuous.comp continuous_edgePoint).continuousWithinAt)
  have hf0 : f 0 = 0 := by
    simp only [f, edgePoint_zero, hψ.origin, ← hψ'.origin,
      Function.leftInverse_invFun hψ'.chart.1.injective (halfPlanePoint 0)]
    simp [halfPlanePoint]
  have hsign : (f (-d) < 0 ∧ 0 < f d) ∨ (f d < 0 ∧ 0 < f (-d)) := by
    have h0m : (0 : ℝ) ∈ Icc (-d) d := ⟨by linarith, hd.le⟩
    rcases hfc.strictMonoOn_of_injOn_Icc' (by linarith) hfi with h | h
    · exact .inl ⟨hf0 ▸ h (left_mem_Icc.2 (by linarith)) h0m (by linarith),
        hf0 ▸ h h0m (right_mem_Icc.2 (by linarith)) hd⟩
    · exact .inr ⟨hf0 ▸ h h0m (right_mem_Icc.2 (by linarith)) hd,
        hf0 ▸ h (left_mem_Icc.2 (by linarith)) h0m (by linarith)⟩
  have hYe : Y 0 = f d ∧ Y 1 = f (-d) :=
    ⟨by simp only [Y, g, c, f, d, (hψ.val_wedgePoint_edge y).2],
      by simp only [Y, g, c, f, d, (hψ.val_wedgePoint_edge y).1]⟩
  have hXe : X 0 = 0 ∧ X 1 = 0 := by
    constructor
    · simp only [X, g, c, (hψ.val_wedgePoint_edge y).2]
      exact (hfe d (right_mem_Icc.2 (by linarith))).2
    · simp only [X, g, c, (hψ.val_wedgePoint_edge y).1]
      exact (hfe (-d) (left_mem_Icc.2 (by linarith))).2
  have hApos : ∀ t, X t = 0 → 0 < Y t → A t = 0 := fun t h0 h => by
    simp [A, h0, sqrt_sq h.le, h.ne']
  have hAneg : ∀ t, X t = 0 → Y t < 0 → A t = 1 := fun t h0 h => by
    simp [A, h0, sqrt_sq_eq_abs, abs_of_neg h, h.ne, pi_ne_zero]
  obtain ⟨r, hr⟩ : ∃ r : Bool, A 0 = (if r then 0 else 1) ∧ A 1 = (if r then 1 else 0) := by
    rcases hsign with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨true, hApos _ hXe.1 (hYe.1 ▸ h₂), hAneg _ hXe.2 (hYe.2 ▸ h₁)⟩
    · exact ⟨false, hAneg _ hXe.1 (hYe.1 ▸ h₁), hApos _ hXe.2 (hYe.2 ▸ h₂)⟩
  set L : ℝ → ℝ := fun t => if r then t else 1 - t with hL
  have hLI : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    cases r <;> simp_all
  have hM : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (1 - q.1) * A q.2 + q.1 * L q.2 ∈ Icc (0 : ℝ) 1 := fun q hq =>
    convex_Icc (0 : ℝ) 1 (hA _) (hLI _ hq.2) (by linarith [hq.1.2]) hq.1.1 (by ring)
  refine (hψ.areHomotopicArcs_chordArc y h13.1 h13.2 (by norm_num) ε ε' ε ε').trans
    ⟨r, fun q => hψ'.wedgePoint ((1 - q.1) * A q.2 + q.1 * L q.2)
      ((1 - q.1) * B q.2 + q.1 * -log 2), ?_, fun t ht => ?_, fun t ht => ?_, fun b s hs => ?_⟩
  · have hLc : Continuous L := by cases r <;> simp only [hL, Bool.false_eq_true, if_false,
      if_true] <;> fun_prop
    refine (hψ'.contMDiffOn_wedgePoint (P := ℝ × ℝ) (x := fun v => v.1) (y := fun v => v.2)
      (s := Icc (0 : ℝ) 1 ×ˢ univ) contDiff_fst contDiff_snd fun v hv => hv.1).continuousOn.comp
      (f := fun q : ℝ × ℝ => ((1 - q.1) * A q.2 + q.1 * L q.2,
        (1 - q.1) * B q.2 + q.1 * -log 2)) (ContinuousOn.prodMk ?_ ?_) fun q hq =>
          ⟨hM q hq, mem_univ _⟩
    · exact ((continuous_const.sub continuous_fst).continuousOn.mul
        (hAc.comp continuous_snd.continuousOn fun q hq => hq.2)).add
          (continuous_fst.mul (hLc.comp continuous_snd)).continuousOn
    · exact ((continuous_const.sub continuous_fst).continuousOn.mul
        (hBc.comp continuous_snd.continuousOn fun q hq => hq.2)).add
          (continuous_fst.mul continuous_const).continuousOn
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    rw [hc t ht]
    simp [c, wedgeFrame, Bigon.StripCurve.coord, Bigon.chordCurve]
  · simp only [sub_self, zero_mul, zero_add, one_mul]
    rw [hψ'.proj_cornerArc δ δ' (by cases r <;> simp_all)]
    cases r <;> simp [hL]
  · have hAL : A (endTime b) = L (endTime b) := by
      cases b <;> cases r <;> simp_all [endTime]
    dsimp only
    rw [hAL, show (1 - s) * L (endTime b) + s * L (endTime b) = L (endTime b) by ring]
    have hb' : L (endTime b) = 0 ∨ L (endTime b) = 1 := by
      cases b <;> cases r <;> simp [hL, endTime]
    have hm : L (endTime b) ∈ Icc (0 : ℝ) 1 := hLI _ (endTime_mem b)
    rw [(𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val, hψ'.val_wedgePoint hm,
      hψ'.chart.isBoundaryPoint_iff, isBoundaryPoint_halfPlane,
      planeCoords_zero (wedgeX_nonneg hm _)]
    exact wedgeX_of_edge hb' _

end IsCornerChart

/-- All corner arcs at one marked point are homotopic. -/
theorem IsCornerArc.areHomotopicArcs {S : MarkedSurface} {p : S.carrier} {ε ε' δ δ' : ℤˣ}
    {α β : StatedTangle S.punctured} (hα : IsCornerArc S p ε ε' α) (hβ : IsCornerArc S p δ δ' β)
    (i : Fin α.numArcs) (j : Fin β.numArcs) :
    α.toTangle.AreHomotopicArcs i β.toTangle j := by
  have key : ∀ {ε ε' : ℤˣ} {α : StatedTangle S.punctured}, IsCornerArc S p ε ε' α →
      ∀ i : Fin α.numArcs, ∃ ψ, ∃ hψ : IsCornerChart S p ψ,
        α.toTangle.AreHomotopicArcs i (hψ.cornerArc ε ε').toTangle (0 : Fin 1) := by
    intro ε ε' α h i
    have he := h.isEmbeddedDiagram
    obtain ⟨hp, ψ, hc, h0, hm, hsupp, -⟩ := h
    have hψ : IsCornerChart S p ψ := ⟨hp, hc, h0, hm⟩
    refine ⟨ψ, hψ, Tangle.areHomotopicArcs_of_mapsTo he
      (hψ.isCornerArc ε ε').isEmbeddedDiagram fun t ht => ?_⟩
    obtain ⟨z, hz, e⟩ := (hsupp.trans (hψ.image_support_cornerArc ε ε').symm).le
      (mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)))
    rcases hz with hz | hz
    · exact (mem_iUnion.1 hz).choose.elim0
    · obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hz
      obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨u, hu, Subtype.ext (congrArg (fun v => v.1.1) e)⟩
  obtain ⟨ψ, hψ, h₁⟩ := key hα i
  obtain ⟨ψ', hψ', h₂⟩ := key hβ j
  exact h₁.trans ((hψ.areHomotopicArcs_cornerArc hψ' ε ε' δ δ').trans h₂.symm)

end Canon.Skein

end
