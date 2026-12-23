import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscArcs
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LoopImage
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CoordsMove
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Spanning
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscPieces

/-!
# Diagrams that differ in a disc by a motion

Without crossings and loops in a disc of a window the runs of a diagram are disjoint smooth arcs
across the disc. So two such diagrams that agree near the rim and pair the rim points alike are
carried onto each other by a motion supported in the disc.

## Main statements

* `Canon.MarkedSurface.CurveDiagram.IsSpan.isSmoothDiscArc`;
* `Canon.MarkedSurface.CurveDiagram.mk_eq_of_runs`.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {r : ℝ}
  {D : CurveDiagram S} {i : Fin D.numCurves}

omit D i in
/-- The coordinate in the disc is injective on the window. -/
lemma injOn_discCoord (hr : r ≠ 0) : InjOn (discCoord φ r) (range φ) := fun x hx y hy e => by
  rw [← invFun_eq hx, ← invFun_eq hy, Complex.orthonormalBasisOneI.repr.symm.injective
    (smul_right_injective ℂ (inv_ne_zero hr) e)]

/-- A span across the disc stays in the closed disc. -/
lemma IsSpan.mapsTo_closedBall {s t : ℝ}
    (h : D.IsSpan (φ '' ball 0 r) (φ '' ball 0 r) (φ '' ball 0 r) i s t)
    (hs : D.curve i s ∈ φ '' sphere 0 r) (ht : D.curve i t ∈ φ '' sphere 0 r) :
    MapsTo (D.curve i) (uIcc s t) (φ '' closedBall 0 r) := fun x hx => by
  by_cases h1 : x = s
  · exact h1 ▸ image_mono sphere_subset_closedBall hs
  by_cases h2 : x = t
  · exact h2 ▸ image_mono sphere_subset_closedBall ht
  refine image_mono ball_subset_closedBall (h.2.2.1 ?_)
  rw [← Ioo_min_max]
  refine ⟨hx.1.lt_of_ne' fun e => ?_, hx.2.lt_of_ne fun e => ?_⟩
  · rcases min_choice s t with e' | e' <;> rw [e'] at e
    exacts [h1 e, h2 e]
  · rcases max_choice s t with e' | e' <;> rw [e'] at e
    exacts [h1 e, h2 e]

/-- **Without crossings in the disc a run across it is a smooth arc across the disc.** -/
theorem IsSpan.isSmoothDiscArc (hD : D.IsRimTransverse φ r) (hφ : IsPlanarWindow S φ) (hr : 0 < r)
    (hc : Disjoint (φ '' ball 0 r) D.crossingPoints) {s t : ℝ}
    (h : D.IsSpan (φ '' ball 0 r) (φ '' ball 0 r) (φ '' ball 0 r) i s t)
    (hs : D.curve i s ∈ φ '' sphere 0 r) (ht : D.curve i t ∈ φ '' sphere 0 r)
    (hne : D.curve i s ≠ D.curve i t) :
    PlaneCurves.IsSmoothDiscArc (pieceCoord φ r (D.curve i) s t) := by
  obtain ⟨hcont, hin, h0, h1⟩ := h.chord hφ hr hs ht
  have hout : ∀ {x}, x ∈ φ '' sphere 0 r → x ∉ φ '' ball 0 r := fun hx hx' =>
    (disjoint_image_ball_sphere hφ).le_bot ⟨hx', hx⟩
  have hI : ∀ x ∈ Icc (0 : ℝ) 1, s + (t - s) * x ∈ uIcc s t := fun x hx => by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨x, hx, by simp [mul_comm]⟩
  have hrange : ∀ x ∈ Icc (0 : ℝ) 1, D.curve i (s + (t - s) * x) ∈ range φ := fun x hx =>
    image_subset_range _ _ (h.mapsTo_closedBall hs ht (hI x hx))
  have hlt := h.abs_sub_lt_one (hout hs) (hout ht) hne
  set g : ℝ → ℝ := fun u => ‖invFun φ (D.curve i u)‖ ^ 2
  refine
    { continuousOn := hcont
      injOn := fun x hx y hy e => ?_
      norm_zero := h0
      norm_one := h1
      mapsTo := fun x hx => mem_ball_zero_iff.2 (hin x hx).2
      smooth := ⟨{x | s + (t - s) * x ∈ innerDomain (D.isArc i)} ∩
          (fun x => D.curve i (s + (t - s) * x)) ⁻¹' range φ, ?_, fun x hx => ⟨h.2.1 (hI x hx),
            hrange x hx⟩, fun x hx => ?_⟩
      deriv_ne := fun x hx => ?_
      transverse := fun x hx => ?_ }
  · have hinner : ∀ {x y}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
        D.curve i (s + (t - s) * x) = D.curve i (s + (t - s) * y) → x = y := fun {x y} hx hy e => by
      have hxU := h.2.2.1 (hin x hx).1
      obtain ⟨-, k, -, hk⟩ := place_unique (h.2.1 (hI x (Ioo_subset_Icc_self hx)))
        (h.2.1 (hI y hy)) (disjoint_left.1 hc hxU) e
      have hxy : |y - x| ≤ 1 := abs_le.2 ⟨by linarith [hy.1, hx.2], by linarith [hy.2, hx.1]⟩
      have hk1 : |(k : ℝ)| < 1 := by
        rw [show (k : ℝ) = (t - s) * (y - x) by linarith, abs_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hxy) hlt
      obtain rfl : k = 0 := by
        rw [← Int.cast_abs] at hk1
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
      simpa [sub_ne_zero.2 h.1.symm] using hk.symm
    have e' := injOn_discCoord hr.ne' (hrange x hx) (hrange y hy) e
    rcases eq_or_ne x 0 with rfl | hx0
    · rcases eq_or_ne y 0 with rfl | hy0
      · rfl
      rcases eq_or_ne y 1 with rfl | hy1
      · exact absurd (by simpa using e') hne
      exact (hinner ⟨hy.1.lt_of_ne' hy0, hy.2.lt_of_ne hy1⟩ hx e'.symm).symm
    rcases eq_or_ne x 1 with rfl | hx1
    · rcases eq_or_ne y 0 with rfl | hy0
      · exact absurd (by simpa using e'.symm) hne
      rcases eq_or_ne y 1 with rfl | hy1
      · rfl
      exact (hinner ⟨hy.1.lt_of_ne' hy0, hy.2.lt_of_ne hy1⟩ hx e'.symm).symm
    exact hinner ⟨hx.1.lt_of_ne' hx0, hx.2.lt_of_ne hx1⟩ hy e'
  · have hsub : MapsTo (fun x => s + (t - s) * x)
        {x | s + (t - s) * x ∈ innerDomain (D.isArc i)} (innerDomain (D.isArc i)) := fun x hx => hx
    exact (((D.continuousOn_curve i).mono (innerDomain_subset _)).comp (by fun_prop)
      hsub).isOpen_inter_preimage ((isOpen_innerDomain _).preimage (by fun_prop))
      hφ.isOpenMap.isOpen_range
  · have hcoord := (contDiffAt_coord hφ hx.1 hx.2).comp x
      (f := fun x : ℝ => s + (t - s) * x) (by fun_prop)
    exact ((Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      x hcoord).const_smul r⁻¹).contDiffWithinAt
  · rw [(hasDerivAt_pieceCoord hφ (h.2.1 (hI x hx)) (hrange x hx)).deriv]
    refine smul_ne_zero (inv_ne_zero hr.ne') fun e => ?_
    have hv := (smul_eq_zero.1 (Complex.orthonormalBasisOneI.repr.symm.map_eq_zero_iff.1 e))
      |>.resolve_left (sub_ne_zero.2 h.1.symm)
    exact D.isTransverse.2.2.1 i _ (innerDomain_subset _ (h.2.1 (hI x hx)))
      (hφ.coords.injective_differential (hrange x hx) (hv.trans (map_zero _).symm))
  · have hxI : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> simp
    have hrim : D.curve i (s + (t - s) * x) ∈ φ '' sphere 0 r := by
      rcases hx with rfl | rfl
      · rwa [mul_zero, add_zero]
      · rwa [mul_one, add_sub_cancel]
    have hg : HasDerivAt g (deriv g (s + (t - s) * x)) (s + (t - s) * x) :=
      (((contDiffAt_coord hφ (h.2.1 (hI x hxI)) (hrange x hxI)).differentiableAt
        (by simp)).norm_sq ℝ).hasDerivAt
    have hcomp := (hg.comp x ((hasDerivAt_const_mul (t - s)).const_add s)).div_const (r ^ 2)
    rw [show (fun y => Complex.normSq (pieceCoord φ r (D.curve i) s t y)) =
      fun y => g (s + (t - s) * y) / r ^ 2 from funext fun y => by
        rw [Complex.normSq_eq_norm_sq, pieceCoord, norm_discCoord hr.le, div_pow]]
    exact hcomp.deriv ▸ div_ne_zero (mul_ne_zero (hD.2 i _ (h.2.1 (hI x hxI)) hrim)
      (sub_ne_zero.2 h.1.symm)) (pow_ne_zero 2 hr.ne')

variable (D) in
/-- Without crossings and loops in the disc, the part of a diagram in it consists of one smooth
arc for each pair of rim points joined by a run. -/
theorem exists_discArcs (hφ : IsPlanarWindow S φ) (hr : 0 < r) (hD : D.IsRimTransverse φ r)
    (hc : Disjoint (φ '' ball 0 r) D.crossingPoints) (hl : D.loopsIn (φ '' ball 0 r) = 0) {l n : ℕ}
    {P : Fin l → S.carrier} (hP : Injective P) (hrim : range P = D.image ∩ φ '' sphere 0 r)
    {π : Fin l → Fin l} (hne : ∀ a, π a ≠ a)
    (hruns : ∀ a, D.Runs (φ '' ball 0 r) (φ '' ball 0 r) (φ '' ball 0 r) (P a) (P (π a)))
    {e : Fin n → Fin l} (he : ∀ c, ∃! k, c = e k ∨ c = π (e k)) :
    ∃ u : Fin n → ℝ → ℂ, (∀ k, PlaneCurves.IsSmoothDiscArc (u k)) ∧
      Pairwise (Disjoint on fun k => u k '' Icc 0 1) ∧
      (∀ k, u k 0 = discCoord φ r (P (e k)) ∧ u k 1 = discCoord φ r (P (π (e k)))) ∧
      ⋃ k, u k '' Icc 0 1 = discCoord φ r '' (D.image ∩ φ '' closedBall 0 r) := by
  have hS : ∀ c, P c ∈ φ '' sphere 0 r := fun c => (hrim.subset ⟨c, rfl⟩).2
  have hout : ∀ c, P c ∉ φ '' ball 0 r := fun c hx =>
    (disjoint_image_ball_sphere hφ).le_bot ⟨hx, hS c⟩
  choose i s t hspan es et using fun k => hruns (e k)
  have hs : ∀ k, D.curve (i k) (s k) ∈ φ '' sphere 0 r := fun k => es k ▸ hS _
  have ht : ∀ k, D.curve (i k) (t k) ∈ φ '' sphere 0 r := fun k => et k ▸ hS _
  have hmaps : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1,
      D.curve (i k) (s k + (t k - s k) * x) ∈ φ '' closedBall 0 r := fun k x hx =>
    (hspan k).mapsTo_closedBall (hs k) (ht k) (by
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨x, hx, by simp [mul_comm]⟩)
  refine ⟨fun k => pieceCoord φ r (D.curve (i k)) (s k) (t k), fun k =>
      (hspan k).isSmoothDiscArc hD hφ hr hc (hs k) (ht k) fun h =>
        hne (e k) (hP ((et k).symm.trans (h.symm.trans (es k)))),
    fun k k' hkk => ?_, fun k => ⟨by simp [pieceCoord, es], by simp [pieceCoord, et]⟩, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e'⟩
    have hxy := injOn_discCoord hr.ne' (image_subset_range _ _ (hmaps k' y hy))
      (image_subset_range _ _ (hmaps k x hx)) e'
    have hin : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, x ∈ Ioo 0 1 ∧ D.curve (i k) (s k + (t k - s k) * x) ∈
        φ '' ball 0 r ∨ ∃ c, (c = e k ∨ c = π (e k)) ∧
          D.curve (i k) (s k + (t k - s k) * x) = P c := fun k x hx => by
      rcases hx.1.eq_or_lt with rfl | h0
      · exact .inr ⟨e k, .inl rfl, by simp [es]⟩
      rcases hx.2.eq_or_lt with rfl | h1
      · exact .inr ⟨π (e k), .inr rfl, by simp [et]⟩
      exact .inl ⟨⟨h0, h1⟩,
        (hspan k).2.2.1 ((hspan k).chord hφ hr (hs k) (ht k) |>.2.1 x ⟨h0, h1⟩).1⟩
    rcases hin k x hx with ⟨hx', hxU⟩ | ⟨c, hc', ec⟩ <;>
      rcases hin k' y hy with ⟨hy', hyU⟩ | ⟨c', hc'', ec'⟩
    · have := (hspan k).ends_eq_of_meet (hspan k')
        ((hspan k).chord hφ hr (hs k) (ht k) |>.2.1 x hx').1
        ((hspan k').chord hφ hr (hs k') (ht k') |>.2.1 y hy').1 hxy.symm
        (disjoint_left.1 hc hxU) (by rw [es]; exact hout _) (by rw [et]; exact hout _)
        (by rw [es]; exact hout _) (by rw [et]; exact hout _)
      rw [es, es, et, hP.eq_iff, hP.eq_iff] at this
      exact hkk ((he (e k)).unique (.inl rfl) this)
    · exact hout c' (ec' ▸ hxy.symm ▸ hxU)
    · exact hout c (ec ▸ hxy ▸ hyU)
    · obtain rfl : c = c' := hP (ec.symm.trans (hxy.symm.trans ec'))
      exact hkk ((he c).unique hc' hc'')
  · refine Subset.antisymm ?_ ?_
    · rw [iUnion_subset_iff]
      rintro k _ ⟨x, hx, rfl⟩
      refine mem_image_of_mem _ ⟨apply_mem_image (i k) (innerDomain_subset _
        ((hspan k).2.1 ?_)), hmaps k x hx⟩
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨x, hx, by simp [mul_comm]⟩
    rintro _ ⟨x, ⟨hxD, z, hz, rfl⟩, rfl⟩
    rw [mem_iUnion]
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz' | hz'
    swap
    · obtain ⟨c, hc'⟩ := hrim.symm.subset
        ⟨hxD, mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 hz')⟩
      obtain ⟨k, hk, -⟩ := he c
      rw [← hc']
      rcases hk with rfl | rfl
      · exact ⟨k, 0, by simp, by simp [pieceCoord, es]⟩
      · exact ⟨k, 1, by simp, by simp [pieceCoord, et]⟩
    obtain ⟨j, w, hw, hjw⟩ := mem_iUnion.1 hxD
    have hwU : D.curve j w ∈ φ '' ball 0 r := hjw ▸ ⟨z, mem_ball_zero_iff.2 hz', rfl⟩
    have hw' := mem_innerDomain_of_mem_range hφ hw (hjw ▸ mem_range_self z)
    rcases exists_isDiscInterval hφ hw' hwU with ⟨hA, hall⟩ | ⟨a, b, hab, hwab⟩
    · rw [loopsIn, ncard_eq_zero] at hl
      exact absurd hl (nonempty_iff_ne_empty.1 ⟨j, hA, hall⟩)
    have haI := hab.2.1 (left_mem_Icc.2 hab.1.le)
    obtain ⟨c, hc'⟩ := hrim.symm.subset
      ⟨apply_mem_image j (innerDomain_subset _ haI), hab.2.2.2.1⟩
    obtain ⟨k, hk, -⟩ := he c
    -- the interval is the chord of its first end
    obtain ⟨p, hp, hpe⟩ : ∃ p, (p = s k ∨ p = t k) ∧ D.curve (i k) p = D.curve j a := by
      rcases hk with rfl | rfl
      exacts [⟨_, .inl rfl, (es k).trans hc'⟩, ⟨_, .inr rfl, (et k).trans hc'⟩]
    have hpI : p ∈ innerDomain (D.isArc (i k)) :=
        (hspan k).2.1 (by rcases hp with rfl | rfl <;> simp)
    obtain ⟨rfl, m, hm, rfl⟩ := place_unique hpI haI (by
      obtain ⟨y, hy, e'⟩ := hab.2.2.2.1
      rw [hpe, ← e']
      exact hD.1 y hy) hpe
    have hsh := (hspan k).shift hm
    have hint : D.IsDiscInterval φ r (i k) (min (s k + m) (t k + m)) (max (s k + m) (t k + m)) := by
      have e₁ := D.isTransverse.apply_add_int hm (s k)
      have e₂ := D.isTransverse.apply_add_int hm (t k)
      refine ⟨min_lt_max.2 hsh.1, hsh.2.1, by rw [Ioo_min_max]; exact hsh.2.2.1, ?_, ?_⟩
      · rcases min_choice (s k + (m : ℝ)) (t k + m) with e | e <;> rw [e]
        exacts [e₁ ▸ hs k, e₂ ▸ ht k]
      · rcases max_choice (s k + (m : ℝ)) (t k + m) with e | e <;> rw [e]
        exacts [e₁ ▸ hs k, e₂ ▸ ht k]
    obtain ⟨⟨a₀, b₀⟩, -, huniq⟩ := hD.existsUnique_isDiscInterval hφ hr.le haI hab.2.2.2.1
    have he' : min (s k + m) (t k + m) = p + m ∨ max (s k + m) (t k + m) = p + m := by
      rcases hp with rfl | rfl <;> rcases le_total (s k) (t k) with h | h <;> simp [h]
    have h1 := huniq (_, _) ⟨hab, .inl rfl⟩
    rw [← huniq (_, _) ⟨hint, he'⟩, Prod.mk.injEq] at h1
    rw [h1.1, h1.2, min_add_add_right, max_add_add_right] at hwab
    have hts := sub_ne_zero.2 (hspan k).1.symm
    refine ⟨k, (w - m - s k) / (t k - s k), ?_, ?_⟩
    · rcases (hspan k).1.lt_or_gt with h | h
      · rw [min_eq_left h.le, max_eq_right h.le] at hwab
        exact ⟨div_nonneg (by linarith [hwab.1]) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [hwab.2])⟩
      · rw [min_eq_right h.le, max_eq_left h.le] at hwab
        exact ⟨div_nonneg_of_nonpos (by linarith [hwab.2]) (by linarith),
          (div_le_one_of_neg (by linarith)).2 (by linarith [hwab.1])⟩
    · simp only [pieceCoord]
      rw [mul_div_cancel₀ _ hts, add_sub_cancel, ← hjw,
        ← D.isTransverse.apply_add_int hm (w - m), sub_add_cancel]

/-- **Diagrams without crossings and loops in a disc that agree near its rim and join the rim
points alike have the same class.** -/
theorem mk_eq_of_runs (hφ : IsPlanarWindow S φ) (hr : 0 < r) {D' : CurveDiagram S}
    (hD : D.IsRimTransverse φ r) (hD' : D'.IsRimTransverse φ r)
    (hc : Disjoint (φ '' ball 0 r) D.crossingPoints)
    (hc' : Disjoint (φ '' ball 0 r) D'.crossingPoints)
    (hl : D.loopsIn (φ '' ball 0 r) = 0) (hl' : D'.loopsIn (φ '' ball 0 r) = 0) {l : ℕ}
    {P : Fin l → S.carrier} (hP : Injective P) (hrim : range P = D.image ∩ φ '' sphere 0 r)
    {ρ : ℝ} (hρ : ρ < r) (himg : D.image \ φ '' closedBall 0 ρ = D'.image \ φ '' closedBall 0 ρ)
    (hruns : ∀ a b, D.Runs (φ '' ball 0 r) (φ '' ball 0 r) (φ '' ball 0 r) (P a) (P b) →
      D'.Runs (φ '' ball 0 r) (φ '' ball 0 r) (φ '' ball 0 r) (P a) (P b)) :
    ClassicalSkeinAlgebra.mk D = ClassicalSkeinAlgebra.mk D' := by
  have hoff : ∀ z, ρ < ‖z‖ → (φ z ∈ D.image ↔ φ z ∈ D'.image) := fun z hz => by
    have hn : φ z ∉ φ '' closedBall 0 ρ := fun h =>
      (mem_closedBall_zero_iff.1 ((hφ.2.1.mem_set_image).1 h)).not_gt hz
    exact ⟨fun h => (himg.subset ⟨h, hn⟩).1, fun h => (himg.symm.subset ⟨h, hn⟩).1⟩
  have hrim' : range P = D'.image ∩ φ '' sphere 0 r := by
    refine hrim.trans ?_
    ext x
    refine and_congr_left fun ⟨z, hz, e⟩ => e ▸ hoff z ?_
    rwa [mem_sphere_zero_iff_norm.1 hz]
  obtain ⟨π, hπ, hne, hπr⟩ := (hD.isBoundary hφ hP hrim).exists_pairing
  -- one arc for each pair
  let ψ := (Fintype.equivFin {a : Fin l // a < π a}).symm
  have he : ∀ c, ∃! k, c = (ψ k).1 ∨ c = π (ψ k).1 := fun c => by
    rcases (hne c).symm.lt_or_gt with h | h
    · refine ⟨ψ.symm ⟨c, h⟩, .inl (by simp), fun k hk => ψ.injective (Subtype.ext ?_)⟩
      rcases hk with hk | hk
      · simp [← hk]
      · have h3 := (ψ k).2
        rw [hk, hπ] at h
        exact absurd h3 h.asymm
    · have hlt : π c < π (π c) := by rwa [hπ]
      refine ⟨ψ.symm ⟨π c, hlt⟩, .inr (by simp [hπ c]), fun k hk => ψ.injective (Subtype.ext ?_)⟩
      rcases hk with hk | hk
      · have h3 := (ψ k).2
        rw [← hk] at h3
        exact absurd h3 h.asymm
      · simp [hk, hπ (ψ k).1]
  obtain ⟨u, hu, hdu, hu01, huU⟩ := exists_discArcs D hφ hr hD hc hl hP hrim hne hπr he
  obtain ⟨v, hv, hdv, hv01, hvU⟩ :=
    exists_discArcs D' hφ hr hD' hc' hl' hP hrim' hne (fun a => hruns _ _ (hπr a)) he
  let f : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
  have hf : ∀ z, discCoord φ r (φ z) = f z := fun z => by
    simp [discCoord, f, leftInverse_invFun hφ.2.1 z, Units.smul_def]
  have hfn : ∀ z, ‖f z‖ = ‖z‖ / r := fun z => by
    rw [← hf, norm_discCoord hr.le, leftInverse_invFun hφ.2.1 z]
  have hmem : ∀ (E : CurveDiagram S) (z), ‖z‖ ≤ r →
      (φ z ∈ E.image ↔ f z ∈ discCoord φ r '' (E.image ∩ φ '' closedBall 0 r)) := fun E z hz => by
    refine ⟨fun h => ⟨φ z, ⟨h, z, mem_closedBall_zero_iff.2 hz, rfl⟩, hf z⟩, ?_⟩
    rintro ⟨_, ⟨hy, w, -, rfl⟩, e⟩
    rwa [← f.injective ((hf w).symm.trans e)]
  have hset : (⋃ k, u k '' Icc 0 1) \ closedBall 0 (ρ / r) =
      (⋃ k, v k '' Icc 0 1) \ closedBall 0 (ρ / r) := by
    ext y
    obtain ⟨z, rfl⟩ := f.surjective y
    simp only [Set.mem_sdiff, huU, hvU, mem_closedBall_zero_iff, hfn,
      div_le_div_iff_of_pos_right hr, not_le]
    refine and_congr_left fun hz => ?_
    by_cases hzr : ‖z‖ ≤ r
    · rw [← hmem D z hzr, ← hmem D' z hzr]
      exact hoff z hz
    · refine iff_of_false ?_ ?_ <;>
      · rintro ⟨_, ⟨-, w, hw, rfl⟩, e⟩
        rw [f.injective ((hf w).symm.trans e)] at hw
        exact hzr (mem_closedBall_zero_iff.1 hw)
  obtain ⟨T, K, hK, hKb, hTK, hT⟩ := PlaneCurves.exists_motion_discArcs hu hv hdu hdv
    (fun k => (hv01 k).1.trans (hu01 k).1.symm) (fun k => (hv01 k).2.trans (hu01 k).2.symm)
    ((div_lt_one hr).2 hρ) hset
  let G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun τ z => f.symm (T.toFun τ (f z))
  have hGinj : ∀ τ, Injective (G τ) := fun τ =>
    f.symm.injective.comp ((LeftInverse.injective (T.left_inv τ)).comp f.injective)
  have hGoff : ∀ τ, ∀ z ∉ f.symm '' K, G τ z = z := fun τ z hz => by
    show f.symm (T.toFun τ (f z)) = z
    rw [hTK τ _ fun h => hz ⟨f z, h, f.symm_apply_apply z⟩, f.symm_apply_apply]
  have hGimm : ∀ τ z, Injective (fderiv ℝ (G τ) z) := fun τ z => by
    have hd : DifferentiableAt ℝ (T.toFun τ) (f z) :=
      (T.contMDiff_toFun_apply τ).contDiff.differentiable (by simp) _
    have hG : HasFDerivAt (G τ) _ z :=
      f.symm.hasFDerivAt.comp z (hd.hasFDerivAt.comp z f.hasFDerivAt)
    rw [hG.fderiv]
    exact f.symm.injective.comp ((PlaneCurves.injective_fderiv_motion T τ _).comp f.injective)
  have hTc : ContDiff ℝ ∞ fun p : ℝ × ℂ => T.toFun p.1 p.2 := by
    have h := T.contMDiff_toFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  obtain ⟨E, hiso, hEoff, hEon⟩ := D.exists_isIsotopic_coords hφ.coords isOpen_univ
    (range_subset_iff.2 hφ.mem_freePoints) (hK.image f.symm.continuous) (subset_univ _)
    (G := G) (fun z => by simp [G, T.zero])
    (f.symm.contDiff.comp (hTc.comp (contDiff_fst.prodMk (f.contDiff.comp contDiff_snd))))
    hGinj hGimm hGoff
  refine Ideal.Quotient.eq.2 (Ideal.subset_span (.inl ⟨D, D',
    hiso.trans _ _ _ (IsIsotopic.of_image_eq ?_), rfl⟩))
  have hbig : ∀ z, r < ‖z‖ → z ∉ f.symm '' K := by
    rintro _ hz ⟨y, hy, rfl⟩
    have := mem_ball_zero_iff.1 (hKb hy)
    rw [← f.apply_symm_apply y, hfn, div_lt_one hr] at this
    linarith
  ext x
  by_cases hx : x ∈ range φ
  swap
  · have hx' : x ∉ φ '' closedBall 0 ρ := fun h => hx (image_subset_range _ _ h)
    exact ⟨fun h => (himg.subset ⟨(hEoff.subset ⟨h, hx⟩).1, hx'⟩).1,
      fun h => (hEoff.symm.subset ⟨(himg.symm.subset ⟨h, hx'⟩).1, hx⟩).1⟩
  obtain ⟨z, rfl⟩ := hx
  have hE : φ z ∈ E.image ↔ ∃ w, φ w ∈ D.image ∧ G 1 w = z := by
    refine ⟨fun h => ?_, fun ⟨w, hw, e⟩ => ?_⟩
    · obtain ⟨_, ⟨w, ⟨-, hw⟩, rfl⟩, e⟩ := hEon.subset ⟨h, mem_range_self z⟩
      exact ⟨w, hw, hφ.2.1 e⟩
    · exact (hEon.symm.subset ⟨_, ⟨w, ⟨trivial, hw⟩, e⟩, rfl⟩).1
  rw [hE]
  by_cases hz : ‖z‖ ≤ r
  · constructor
    · rintro ⟨w, hw, rfl⟩
      have hwr : ‖w‖ ≤ r := by
        by_contra! hgt
        rw [hGoff 1 w (hbig w hgt)] at hz
        linarith
      obtain ⟨k, hk⟩ := mem_iUnion.1 (huU.symm ▸ (hmem D w hwr).1 hw)
      refine (hmem D' _ hz).2 (hvU ▸ mem_iUnion.2 ⟨k, hT k ▸ ⟨f w, hk, ?_⟩⟩)
      exact (f.apply_symm_apply _).symm
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hvU.symm ▸ (hmem D' z hz).1 h)
      obtain ⟨y, hy, e⟩ := (hT k).symm ▸ hk
      obtain ⟨w, rfl⟩ := f.surjective y
      have hGw : G 1 w = z := by simp [G, e]
      have hwr : ‖w‖ ≤ r := by
        by_contra! hgt
        rw [← hGw, hGoff 1 w (hbig w hgt)] at hz
        linarith
      exact ⟨w, (hmem D w hwr).2 (huU ▸ mem_iUnion.2 ⟨k, hy⟩), hGw⟩
  · rw [← hoff z (by linarith)]
    refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨z, h, hGoff 1 z (hbig z (by linarith))⟩⟩
    rwa [← hGinj 1 (e.trans (hGoff 1 z (hbig z (by linarith))).symm)]

end Canon.MarkedSurface.CurveDiagram

end
