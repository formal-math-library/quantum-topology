import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.CapSide
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Domain
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.NetRays
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Pants
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PlanarComp
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.TransportInSpace

/-!
# Pants of opposite degrees in the shell with adapted radial collars

Pants of opposite non-zero degrees are diffeomorphic to pants that lie planar in the shell with
the net as their graph and with adapted collars, radial in the shell at the two small spheres and
radial in space at the large one.

## Main results

* `Canon.PantsShell.exists_pantsSide`
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Manifold ContDiff Topology

namespace Canon.PantsShell

open RoundPants (slot slots label colour leftCentre rightCentre region source)
open DecoratedSurface (gradingSphere)
open Canon.Manifold

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem toShell_apply_one (y : E3) : toShell y 1 = 2 * √3 / ‖y - focus‖ ^ 2 * y 1 := by
  simp [toShell, middle, flip_apply, focus]

theorem toShell_apply_two (y : E3) : toShell y 2 = 2 * √3 / ‖y - focus‖ ^ 2 * y 2 := by
  simp [toShell, middle, flip_apply, focus]

theorem toShell_two_pos_iff {y : E3} (hy : y ≠ focus) : 0 < toShell y 2 ↔ 0 < y 2 := by
  have := norm_pos_iff.2 (sub_ne_zero.2 hy)
  rw [toShell_apply_two, mul_pos_iff_of_pos_left (by positivity)]

theorem ne_focus_of_mem_region {y : E3} (hy : y ∈ region) : y ≠ focus :=
  ne_focus_of_one_le (RoundPants.mem_region.1 hy).2.2

theorem toShell_slicePoint_netSquare (p : ℝ × ℝ) :
    toShell (slicePoint (netSquare p)) = slicePoint (shellSquare p) := by
  have h := im_shellSquare_pos p
  rw [netSquare, toShell_slicePoint fun e ↦ (im_ofShellSlice_pos h).ne' (by rw [e]; simp),
    toShellSlice_ofShellSlice (ne_neg_one_of_im_pos h)]

theorem toShell_slicePoint_netArc {i : Fin 6} (hi : i ≠ 3) (t : ℝ) :
    toShell (slicePoint (netArc i t)) = slicePoint (shellArc i t) := by
  have h := im_shellArc_pos hi t
  rw [netArc, toShell_slicePoint fun e ↦ (im_ofShellSlice_pos h).ne' (by rw [e]; simp),
    toShellSlice_ofShellSlice (ne_neg_one_of_im_pos h)]

/-- The changed coordinates take the velocities of the net to those of the net in the shell. -/
theorem fderiv_toShell_deriv_netArc {i : Fin 6} (hi : i ≠ 3) (t : ℝ) :
    fderiv ℝ toShell (slicePoint (netArc i t)) (slicePoint (deriv (netArc i) t)) =
      slicePoint (deriv (shellArc i) t) := by
  have hne : slicePoint (netArc i t) ≠ focus := fun e ↦ by
    have h := congrArg (fun v : E3 ↦ v 2) e
    simp [focus] at h
    exact (im_ofShellSlice_pos (im_shellArc_pos hi t)).ne' h
  refine (((contDiffAt_toShell hne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (slicePoint.hasFDerivAt.comp_hasDerivAt t
      ((contDiff_netArc hi).differentiable (by simp) t).hasDerivAt)).unique ?_
  exact (slicePoint.hasFDerivAt.comp_hasDerivAt t ((contDiff_shellArc i).differentiable
    (by simp) t).hasDerivAt).congr_of_eventuallyEq
      (.of_forall fun s ↦ toShell_slicePoint_netArc hi s)

/-- The points of a small sphere are not at distance four from the origin. -/
private theorem small_sphere {c : E3} (hc : c = leftCentre ∨ c = rightCentre) (y : UnitSphere 2) :
    ‖c + (y : E3)‖ < 4 ∧ c + (y : E3) ∈ region ∧ 0 < c 0 * (c + (y : E3)) 0 := by
  have hy : ‖(y : E3)‖ = 1 := norm_eq_of_mem_sphere y
  have h0 := abs_le.1 ((PiLp.norm_apply_le (y : E3) 0).trans hy.le)
  have hn := norm_add_le c (y : E3)
  rcases hc with rfl | rfl
  · rw [RoundPants.norm_leftCentre, hy] at hn
    refine ⟨by linarith, RoundPants.mem_region.2 ⟨by linarith, by simp [hy], ?_⟩, ?_⟩
    · have h := RoundPants.norm_sq_sub_rightCentre (leftCentre + (y : E3))
      simp [leftCentre] at h
      have hv := norm_sq (y : E3)
      rw [hy] at hv
      have h' : ‖leftCentre + (y : E3) - rightCentre‖ ^ 2 ≥ 1 := by
        simp only [leftCentre]
        nlinarith
      nlinarith [norm_nonneg (leftCentre + (y : E3) - rightCentre)]
    · simp [leftCentre]; linarith
  · rw [RoundPants.norm_rightCentre, hy] at hn
    refine ⟨by linarith, RoundPants.mem_region.2 ⟨by linarith, ?_, by simp [hy]⟩, ?_⟩
    · have h := RoundPants.norm_sq_sub_leftCentre (rightCentre + (y : E3))
      simp [rightCentre] at h
      have hv := norm_sq (y : E3)
      rw [hy] at hv
      have h' : ‖rightCentre + (y : E3) - leftCentre‖ ^ 2 ≥ 1 := by
        simp only [rightCentre]
        nlinarith
      nlinarith [norm_nonneg (rightCentre + (y : E3) - leftCentre)]
    · simp [rightCentre]; linarith

variable {r : ℕ} [r.AtLeastTwo] {l n : ℤ}

/-- Pants of opposite non-zero degrees carried onto the round pants collared for the shell and
seen in the shell. -/
private theorem exists_shellReading (hl : l ≠ 0)
    {Q : DecoratedCobordism (source l (-l) r) (gradingSphere r (l + -l))}
    (hQ : Q.IsPants l (-l)) :
    ∃ (P : DecoratedCobordism (source l (-l) r) (gradingSphere r (l + -l))) (ι : P.Carrier → E3)
      (e : Fin (RoundPants.slots l (-l)).length ≃ Fin P.graph.numEdges),
      Q.IsDiffeomorphic P ∧ P.IsPlanarIn (toShell '' region) ι ∧
      (∀ y z, ι (P.bordism.inCollar (Sum.inl y, z)) =
        RadialCollar.radius (1 / 4) 1 (halfLineCoord z) • toShell (leftCentre + Subtype.val y)) ∧
      (∀ y z, ι (P.bordism.inCollar (Sum.inr y, z)) =
        RadialCollar.radius (-1 / 4) 1 (halfLineCoord z) • toShell (rightCentre + Subtype.val y)) ∧
      (∀ p, ι (P.bordism.outCollar p) =
        toShell (RadialCollar.radius (-1) 4 (halfLineCoord p.2) • Subtype.val p.1)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ι (P.graph.curve (Sum.inr (e i)) t) =
        slicePoint (shellArc (slot l (-l) i) t)) ∧
      ι '' P.graph.image = slicePoint '' (shellSquare '' Icc 0 1 ∪
        ⋃ i, shellArc (slot l (-l) i) '' Icc 0 1) ∧
      P.graph.couponsAlong ι = {(label l (-l) r, fun p ↦ slicePoint (shellSquare p.1))} ∧
      ∀ q ∈ P.graph.strandsAlong (𝓡 3) ι univ, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1,
        q.2.1.proj = slicePoint (shellArc (slot l (-l) i) t) ∧
        q.1 = colour l (-l) r (slot l (-l) i) ∧
        slicePoint (deriv (shellArc (slot l (-l) i)) t) ∈ q.2.2 := by
  obtain ⟨M, g, e, pos, hQM, hg, hgl, hgr, hgo, hread⟩ := hQ.exists_netReading hl
  obtain ⟨-, -, hL, hC, -⟩ := hQ
  obtain ⟨hL', hC'⟩ : M.graph.numLoops = 0 ∧ M.graph.numCoupons = 1 := by
    obtain ⟨-, φ, -, -, -, ⟨eL, eE, eC, -⟩, -⟩ := hQM
    exact ⟨((Fin.equiv_iff_eq.1 ⟨eL⟩).symm.trans hL), ((Fin.equiv_iff_eq.1 ⟨eC⟩).symm.trans hC)⟩
  have : IsEmpty (Fin M.graph.numLoops) := by rw [hL']; infer_instance
  -- the pants on the round pants collared for the shell
  have hinl : ∀ y, domain.val (inCollar (Sum.inl y, 0)) = leftCentre + (y : E3) := fun y ↦ by
    show collarMap (Sum.inl (Sum.inl y), halfLineCoord 0) = _
    rw [halfLineCoord_zero, collarMap_zero]
    simp [RoundPants.collarMap, RadialCollar.collarMap_zero]
  have hinr : ∀ y, domain.val (inCollar (Sum.inr y, 0)) = rightCentre + (y : E3) := fun y ↦ by
    show collarMap (Sum.inl (Sum.inr y), halfLineCoord 0) = _
    rw [halfLineCoord_zero, collarMap_zero]
    simp [RoundPants.collarMap, RadialCollar.collarMap_zero]
  have hoc : ∀ p, domain.val (outCollar p) =
      RadialCollar.radius (-1) 4 (halfLineCoord p.2) • (p.1 : E3) := fun p ↦ by
    simp [val_outCollar, RadialCollar.halfCollar, RadialCollar.collarMap]
  have houtF : ∀ y, domain.val (outCollar (y, 0)) = (4 : ℝ) • (y : E3) := fun y ↦ by
    rw [hoc, halfLineCoord_zero, RadialCollar.radius_zero]
  have hvd : ∀ x, Injective (differential (collarModel 2) (𝓡 3) domain.val x) := fun x ↦
    (domain.bijective_differential_val x).1
  obtain ⟨φ, hor, hin, hout, hφ⟩ := M.exists_diffeomorph_inSpace bordism hg.1 hg.2.1 hg.2.2.1
    hg.2.2.2.1 domain.contMDiff_val domain.val_injective hvd domain.isOrientationPreserving_val
    (hg.2.2.2.2.1.trans domain.range_val.symm)
    (by
      rintro (y | y)
      · exact (hgl y).trans (hinl y).symm
      · exact (hgr y).trans (hinr y).symm)
    fun y ↦ (hgo y).trans (houtF y).symm
  let P := DecoratedCobordism.transportAlong φ hor hin hout
  let ι : P.Carrier → E3 := toShell ∘ domain.val
  have hval := hg.transportAlong φ hor hin hout (k := domain.val) domain.contMDiff_val
    domain.val_injective hvd domain.isOrientationPreserving_val hφ
  have hs : ∀ y ∈ region, ContDiffAt ℝ ∞ toShell y := fun y hy ↦
    contDiffAt_toShell (ne_focus_of_mem_region hy)
  have hP : P.IsPlanarIn (toShell '' region) ι :=
    hval.comp hs injective_toShell.injOn
      (fun y hy ↦ (bijective_fderiv_toShell (ne_focus_of_mem_region hy)).1)
      (fun y hy ↦ preservesOrientationAt_toShell (ne_focus_of_mem_region hy))
      (fun y hy h1 h2 ↦ ⟨by rw [toShell_apply_one, h1, mul_zero],
        (toShell_two_pos_iff (ne_focus_of_mem_region hy)).2 h2,
        fun w hw ↦ (planeFraming_fderiv_toShell (ne_focus_of_mem_region hy) h1 hw).symm⟩)
      fun y hy h ↦ not_lt.1 fun h' ↦
        h.not_gt ((toShell_two_pos_iff (ne_focus_of_mem_region hy)).2 h')
  -- what the graph of the round pants covers
  have himm : ∀ x, Injective (mfderiv (collarModel 2) (collarModel 2) φ x) := fun x ↦
    (φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hmap : P.graph.strandsAlong (𝓡 3) ι univ =
      M.graph.strandsAlong (𝓡 3) (toShell ∘ g) univ := by
    rw [show toShell ∘ g = ι ∘ φ from funext fun x ↦ congrArg toShell (hφ x).symm]
    exact M.graph.strandsAlong_map φ.contMDiff φ.injective himm fun x ↦
      hP.1.mdifferentiableAt (by simp)
  have himage : g '' M.graph.image = slicePoint '' (netSquare '' Icc 0 1 ∪
      ⋃ i, netArc (slot l (-l) i) '' Icc 0 1) := by
    ext v
    simp only [EmbeddedRibbonGraph.image, image_union, image_iUnion, mem_union, mem_iUnion,
      mem_image, exists_exists_and_eq_and]
    constructor
    · rintro (⟨s, t, ht, rfl⟩ | ⟨c, q, hq, rfl⟩)
      · rcases s with s | s
        · exact isEmptyElim s
        obtain ⟨i, rfl⟩ := e.surjective s
        exact .inr ⟨i, t, ht, (hread.curve_eq i t ht).symm⟩
      · exact .inl ⟨q, hq, (hread.coupon_eq c q hq).symm⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨i, t, ht, rfl⟩)
      · exact .inr ⟨⟨0, by omega⟩, q, hq, hread.coupon_eq _ q hq⟩
      · exact .inl ⟨Sum.inr (e i), t, ht, hread.curve_eq i t ht⟩
  have hι : ∀ x, ι (φ x) = toShell (g x) := fun x ↦ congrArg toShell (hφ x)
  refine ⟨P, ι, e, hQM.trans (DecoratedCobordism.isDiffeomorphic_transportAlong φ hor hin hout), hP,
    fun y z ↦ toShell_collarMap_left y _, fun y z ↦ toShell_collarMap_right y _,
    fun p ↦ congrArg toShell (hoc p), fun i t ht ↦ ?_, ?_, ?_, ?_⟩
  · exact (hι _).trans ((congrArg toShell (hread.curve_eq i t ht)).trans
      (toShell_slicePoint_netArc (slot_ne_three l i) t))
  · refine (congrArg (ι '' ·) (M.graph.image_map φ.contMDiff φ.injective himm)).trans ?_
    rw [image_image]
    refine (image_congr fun x _ ↦ hι x).trans ?_
    rw [← image_image toShell g, himage]
    simp only [image_union, image_iUnion, image_image, toShell_slicePoint_netSquare,
      toShell_slicePoint_netArc (slot_ne_three l _)]
  · ext ⟨L, F⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨c, h⟩
      refine h.symm.trans (Prod.ext (hread.label_eq c) (funext fun q ↦ ?_))
      exact (hι _).trans ((congrArg toShell (hread.coupon_eq c q.1 q.2)).trans
        (toShell_slicePoint_netSquare _))
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨0, lt_of_lt_of_eq zero_lt_one hC'.symm⟩, Prod.ext (hread.label_eq _)
        (funext fun q ↦ ?_)⟩
      exact (hι _).trans ((congrArg toShell (hread.coupon_eq _ q.1 q.2)).trans
        (toShell_slicePoint_netSquare _))
  · intro q hq
    obtain ⟨s', t', ht', -, rfl⟩ := hmap.subset hq
    obtain s' | s' := s'
    · exact isEmptyElim s'
    obtain ⟨i, rfl⟩ := e.surjective s'
    refine ⟨i, t', ht', ?_, hread.edgeColour_eq i, ?_⟩
    · exact (congrArg toShell (hread.curve_eq i t' ht')).trans
        (toShell_slicePoint_netArc (slot_ne_three l i) _)
    · refine ⟨1, mem_Ioi.2 one_pos, (one_smul ℝ _).trans ?_⟩
      refine (DecoratedCobordism.differential_comp_planar hg hs _ _).trans ?_
      rw [hread.curve_eq i t' ht', hread.velocity_eq i t' ht']
      exact fderiv_toShell_deriv_netArc (slot_ne_three l i) t'


section

variable {P : DecoratedCobordism (source l (-l) r) (gradingSphere r (l + -l))} {ι : P.Carrier → E3}
  (hP : P.IsPlanarIn (toShell '' region) ι)
  {e : Fin (RoundPants.slots l (-l)).length ≃ Fin P.graph.numEdges}
  (hcurve : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ι (P.graph.curve (Sum.inr (e i)) t) =
    slicePoint (shellArc (slot l (-l) i) t))
include hP hcurve

/-- The arcs run along the lines of collars radial in the shell at the small spheres. -/
private theorem runsAlongLines_in
    (hleft : ∀ y z, ι (P.bordism.inCollar (Sum.inl y, z)) =
      RadialCollar.radius (1 / 4) 1 (halfLineCoord z) • toShell (leftCentre + Subtype.val y))
    (hright : ∀ y z, ι (P.bordism.inCollar (Sum.inr y, z)) =
      RadialCollar.radius (-1 / 4) 1 (halfLineCoord z) • toShell (rightCentre + Subtype.val y)) :
    P.bordism.reverse.RunsAlongLines P.graph (source l (-l) r).startPoints ι := by
  intro j i b x hx hp
  obtain ⟨i, rfl⟩ := e.surjective i
  have hs : ∀ y ∈ region, ContDiffAt ℝ ∞ toShell y := fun y hy ↦
    contDiffAt_toShell (ne_focus_of_mem_region hy)
  let U : UnitSphere 2 ⊕ UnitSphere 2 → E3 :=
    Sum.elim (fun y ↦ toShell (leftCentre + (y : E3))) fun y ↦ toShell (rightCentre + (y : E3))
  have hU : ContMDiff (𝓡 2) (𝓡 3) ∞ U := by
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hc : ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : UnitSphere 2 → E3) := contMDiff_coe_sphere
    refine ContMDiff.sumElim (fun y ↦ ?_) fun y ↦ ?_
    · exact ContMDiffAt.comp (f := fun z : UnitSphere 2 ↦ leftCentre + (z : E3)) y
        (hs _ (small_sphere (.inl rfl) y).2.1).contMDiffAt ((contMDiff_const.add hc) y)
    · exact ContMDiffAt.comp (f := fun z : UnitSphere 2 ↦ rightCentre + (z : E3)) y
        (hs _ (small_sphere (.inr rfl) y).2.1).contMDiffAt ((contMDiff_const.add hc) y)
  generalize hxy : (source l (-l) r).startPoints.point j = p at hp
  obtain ⟨c, σ, hσ, hsign, ⟨y, hc, hy⟩, hcol⟩ : ∃ (c : E3) (σ : ℝ), σ ≠ 0 ∧ c 0 * σ < 0 ∧
      (∃ y : UnitSphere 2, (c = leftCentre ∨ c = rightCentre) ∧ U p = toShell (c + (y : E3))) ∧
      ∀ᶠ q in 𝓝 (p, (0 : EuclideanHalfSpace 1)), ι (P.bordism.inCollar q) =
        RadialCollar.radius σ 1 (halfLineCoord q.2) • U q.1 := by
    rcases p with y | y
    · refine ⟨leftCentre, 1 / 4, by norm_num, by simp, ⟨y, .inl rfl, rfl⟩, ?_⟩
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (isOpen_range_inl.mem_nhds ⟨y, rfl⟩)] with q hq
      obtain ⟨q₁, q₂⟩ := q
      obtain ⟨y', rfl⟩ := hq
      exact hleft y' _
    · refine ⟨rightCentre, -1 / 4, by norm_num, by norm_num, ⟨y, .inr rfl, rfl⟩, ?_⟩
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (isOpen_range_inr.mem_nhds ⟨y, rfl⟩)] with q hq
      obtain ⟨q₁, q₂⟩ := q
      obtain ⟨y', rfl⟩ := hq
      exact hright y' _
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  have hi := slot_ne_three l i
  have hUp : U p = slicePoint (shellArc (slot l (-l) i) (b : ℕ)) := by
    rw [← hcurve i _ hb]
    refine Eq.trans ?_ (congrArg ι hp).symm
    refine Eq.trans ?_ (hcol.self_of_nhds).symm
    rw [halfLineCoord_zero, RadialCollar.radius_zero, one_smul]
  have hend : slicePoint (netArc (slot l (-l) i) (b : ℕ)) = c + (y : E3) := injective_toShell <| by
    rw [toShell_slicePoint_netArc hi, ← hUp, hy]
  obtain ⟨hlt, -, hre⟩ := small_sphere hc y
  rw [← hend, slicePoint_zero] at hre
  rcases netArc_ends hi b with h | ⟨-, f, hf, f0, hfd, hev⟩ | ⟨h4, -⟩
  · obtain ⟨-, -, h2, h3⟩ := RoundPants.mem_slice.1 h
    exfalso
    rcases hc with rfl | rfl
    · have h2' := congrArg (fun v : E3 ↦ ‖v - leftCentre‖) hend
      rw [add_sub_cancel_left, norm_eq_of_mem_sphere,
        (RoundPants.norm_slicePoint_sub _).1] at h2'
      linarith
    · have h3' := congrArg (fun v : E3 ↦ ‖v - rightCentre‖) hend
      rw [add_sub_cancel_left, norm_eq_of_mem_sphere,
        (RoundPants.norm_slicePoint_sub _).2] at h3'
      linarith
  · have hpos : 0 < σ * deriv f 0 := by
      nlinarith [mul_pos_of_neg_of_neg hsign hfd, mul_self_pos.2 hσ]
    obtain ⟨h, hh, h0, hh0, hev'⟩ := RadialCollar.exists_contDiff_radius_eq one_pos hσ hf f0 hpos
    subst hxy
    refine P.hasGraphEnds_reverse.exists_line_of_radial hP.1 hP.2.1 hP.2.2.2.2.2.2.1 hp
      (Φ := id) (ρ := RadialCollar.radius σ 1) hU
      (contDiff_const.mul (((contDiff_const.mul contDiff_collarProfile).div_const 4).exp))
      (by rw [RadialCollar.radius_zero]; exact one_pos) ?_ hh h0 hh0
      (by rw [hUp, slicePoint_one]) ?_ ?_ hcol ?_
    · rw [RadialCollar.deriv_radius, collarProfile_zero]
      have := deriv_collarProfile_pos 0
      simp [hσ, this.ne']
    · exact .of_forall fun x ↦ ⟨differentiableAt_id, fun _ w _ ↦ by simp⟩
    · rw [fderiv_id]; exact injective_id
    · filter_upwards [Icc_mem_nhdsGE (zero_lt_one' ℝ), nhdsWithin_le_nhds hev,
        nhdsWithin_le_nhds hev'] with u hu hu₁ hu₂
      refine (hcurve i _ (Bordism.endTime_mem hu)).trans ?_
      rw [hu₁, hUp, hu₂, map_smul]
      rfl
  · rw [← norm_slicePoint, hend] at h4
    exact absurd h4 hlt.ne

/-- The arcs run along the lines of a collar radial in space at the large sphere. -/
private theorem runsAlongLines_out
    (hout : ∀ p, ι (P.bordism.outCollar p) =
      toShell (RadialCollar.radius (-1) 4 (halfLineCoord p.2) • Subtype.val p.1)) :
    P.bordism.RunsAlongLines P.graph (gradingSphere r (l + -l)).endPoints ι := by
  intro j i b x hx hp
  obtain ⟨i, rfl⟩ := e.surjective i
  have hi := slot_ne_three l i
  set y : UnitSphere 2 := (gradingSphere r (l + -l)).endPoints.point j with hydef
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  have hend : slicePoint (netArc (slot l (-l) i) (b : ℕ)) = (4 : ℝ) • (y : E3) :=
    injective_toShell <| by
      rw [toShell_slicePoint_netArc hi, ← hcurve i _ hb]
      refine (congrArg ι hp).trans ((hout _).trans ?_)
      rw [halfLineCoord_zero, RadialCollar.radius_zero]
  have hn : ‖netArc (slot l (-l) i) (b : ℕ)‖ = 4 := by
    rw [← norm_slicePoint, hend, norm_smul, norm_eq_of_mem_sphere y]; norm_num
  rcases netArc_ends hi b with h | ⟨hne, -⟩ | ⟨-, f, hf, f0, hfd, hev⟩
  · exact absurd hn (RoundPants.mem_slice.1 h).2.1.ne
  · exact absurd hn hne
  obtain ⟨h, hh, h0, hh0, hev'⟩ := RadialCollar.exists_contDiff_radius_eq (σ := -1) (a := 4)
    (f := fun u ↦ 4 * f u) (by norm_num) (by norm_num) (contDiff_const.mul hf)
    (by simp [f0]) (by rw [deriv_const_mul _ (hf.differentiable (by simp) 0)]; linarith)
  have hne : RadialCollar.radius (-1) 4 0 • (y : E3) ≠ focus := fun e' ↦ by
    rw [RadialCollar.radius_zero, ← hend] at e'
    have := congrArg norm e'
    rw [norm_slicePoint, hn,
      show ‖focus‖ = √3 by simp [focus, EuclideanSpace.norm_eq, Fin.sum_univ_three]] at this
    linarith [sqrt_three_lt_two]
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine P.hasGraphEnds.exists_line_of_radial hP.1 hP.2.1 hP.2.2.2.2.2.2.1 hp
    (Φ := toShell) (ρ := RadialCollar.radius (-1) 4) (U := Subtype.val) contMDiff_coe_sphere
    (contDiff_const.mul (((contDiff_const.mul contDiff_collarProfile).div_const 4).exp))
    (by rw [RadialCollar.radius_zero]; norm_num) ?_ hh h0 hh0 ?_ ?_
    (bijective_fderiv_toShell hne).1 (.of_forall hout) ?_
  · rw [RadialCollar.deriv_radius, collarProfile_zero]
    have := deriv_collarProfile_pos 0
    simp [this.ne']
  · have := congrArg (fun v : E3 ↦ v 1) hend
    simpa using this.symm
  · filter_upwards [isOpen_ne.eventually_mem hne] with z hz
    exact ⟨(contDiffAt_toShell hz).differentiableAt (by simp),
      fun h1 w hw ↦ planeFraming_fderiv_toShell hz h1 hw⟩
  · filter_upwards [Icc_mem_nhdsGE (zero_lt_one' ℝ), nhdsWithin_le_nhds hev,
      nhdsWithin_le_nhds hev'] with u hu hu₁ hu₂
    refine (hcurve i _ (Bordism.endTime_mem hu)).trans ?_
    rw [← toShell_slicePoint_netArc hi, hu₁, hu₂, map_smul, hend, smul_smul, mul_comm 4 (f u)]

end

/-- Pants of opposite non-zero degrees are diffeomorphic to pants planar in the shell, with the
net as graph and adapted radial collars. -/
theorem exists_pantsSide (hl : l ≠ 0)
    {Q : DecoratedCobordism (source l (-l) r) (gradingSphere r n)} (hQ : Q.IsPants l (-l)) :
    ∃ (P : DecoratedCobordism (source l (-l) r) (gradingSphere r n)) (ι : P.Carrier → E3),
      Q.IsDiffeomorphic P ∧ P.IsPlanarIn (toShell '' region) ι ∧
      P.HasAdaptedCollar ∧ P.HasAdaptedInCollar ∧
      (∀ y, ι (P.bordism.inFace (Sum.inl y)) = toShell (leftCentre + Subtype.val y)) ∧
      (∀ y, ι (P.bordism.inFace (Sum.inr y)) = toShell (rightCentre + Subtype.val y)) ∧
      (∀ y, ι (P.bordism.outFace y) = toShell ((4 : ℝ) • Subtype.val y)) ∧
      (∀ y, ∀ᶠ p in 𝓝 (y, 0), ι (P.bordism.inCollar (Sum.inl p.1, p.2)) =
        RadialCollar.radius (1 / 4) 1 (halfLineCoord p.2) •
          toShell (leftCentre + Subtype.val p.1)) ∧
      (∀ y, ∀ᶠ p in 𝓝 (y, 0), ι (P.bordism.inCollar (Sum.inr p.1, p.2)) =
        RadialCollar.radius (-1 / 4) 1 (halfLineCoord p.2) •
          toShell (rightCentre + Subtype.val p.1)) ∧
      (∀ y, ∀ᶠ p in 𝓝 (y, 0), ι (P.bordism.outCollar p) =
        toShell (RadialCollar.radius (-1) 4 (halfLineCoord p.2) • Subtype.val p.1)) ∧
      ι '' P.graph.image = slicePoint '' (shellSquare '' Icc 0 1 ∪
        ⋃ i, shellArc (slot l (-l) i) '' Icc 0 1) ∧
      P.graph.couponsAlong ι = {(label l (-l) r, fun p ↦ slicePoint (shellSquare p.1))} ∧
      ∀ q ∈ P.graph.strandsAlong (𝓡 3) ι univ, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1,
        q.2.1.proj = slicePoint (shellArc (slot l (-l) i) t) ∧
        q.1 = colour l (-l) r (slot l (-l) i) ∧
        slicePoint (deriv (shellArc (slot l (-l) i)) t) ∈ q.2.2 := by
  obtain rfl : n = l + -l := hQ.1
  obtain ⟨P, ι, e, hQP, hP, hleft, hright, hout, hcurve, himg, hcoup, hstr⟩ :=
    exists_shellReading hl hQ
  obtain ⟨f, hf, η, hη, hAo, hAi, hPl⟩ := hP.exists_adapted
    (runsAlongLines_in hP hcurve hleft hright) (runsAlongLines_out hP hcurve hout)
  have hface := P.bordism.areCollars_shrink hη
  have hnear : ∀ y : UnitSphere 2, ∀ᶠ p : UnitSphere 2 × EuclideanHalfSpace 1 in 𝓝 (y, 0),
      shrinkCoord η p.2 = p.2 := fun y ↦ by
    have h0 : ∀ᶠ p : UnitSphere 2 × EuclideanHalfSpace 1 in 𝓝 (y, 0),
        halfLineCoord p.2 < η / 8 :=
      ((contMDiff_halfLineCoord (n := 1)).continuous.comp continuous_snd).continuousAt.eventually
        (eventually_lt_nhds (by simpa using (show (0 : ℝ) < η / 8 by linarith)))
    exact h0.mono fun p hp ↦ shrinkCoord_of_le hη hp.le
  refine ⟨(P.rescale hf).shrinkCollars hη, ι,
    hQP.trans ((DecoratedCobordism.isDiffeomorphic_rescale _ _).trans
      ((P.rescale hf).isDiffeomorphic_withCollars hface)),
    hPl, hAo, hAi, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_,
    (congrArg (ι '' ·) (P.graph.image_rescale hf)).trans himg, hcoup, ?_⟩
  · refine (congrArg ι (congrFun (Bordism.inFace_withCollars hface) _)).trans
      ((hleft y 0).trans ?_)
    rw [halfLineCoord_zero, RadialCollar.radius_zero, one_smul]
  · refine (congrArg ι (congrFun (Bordism.inFace_withCollars hface) _)).trans
      ((hright y 0).trans ?_)
    rw [halfLineCoord_zero, RadialCollar.radius_zero, one_smul]
  · refine (congrArg ι (congrFun (Bordism.outFace_withCollars hface) _)).trans
      ((hout (y, 0)).trans ?_)
    rw [halfLineCoord_zero, RadialCollar.radius_zero]
  · filter_upwards [hnear y] with p hp
    show ι (P.bordism.inCollar (Sum.inl p.1, shrinkCoord η p.2)) = _
    rw [hp]
    exact hleft _ _
  · filter_upwards [hnear y] with p hp
    show ι (P.bordism.inCollar (Sum.inr p.1, shrinkCoord η p.2)) = _
    rw [hp]
    exact hright _ _
  · filter_upwards [hnear y] with p hp
    show ι (P.bordism.outCollar (p.1, shrinkCoord η p.2)) = _
    rw [hp]
    exact hout p
  · rintro q ⟨s, t, ht, -, rfl⟩
    obtain ⟨i, t', ht', h1, h2, h3⟩ := hstr _ ⟨s, t, ht, mem_univ _, rfl⟩
    rcases s with s | s <;> exact ⟨i, t', ht', h1, h2, h3⟩

end Canon.PantsShell

end
