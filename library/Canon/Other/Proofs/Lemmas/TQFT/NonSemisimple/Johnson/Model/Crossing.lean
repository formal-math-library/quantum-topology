import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Level

/-!
# Where the model graph crosses the surface

The model graph meets the surface of the handlebody in one point for each point of the layout. The
leg there has the colour of the point, runs out of the handlebody exactly if it is read upwards,
and is framed along the row of the points, against the row exactly if it is read upwards.

## Main definitions

* `Canon.JohnsonModel.crossPoint`: the crossing of the leg through a point, on the surface.
* `Canon.JohnsonModel.crossVec`: the vector along the row there.

## Main results

* `Canon.JohnsonModel.image_inter_level`, `Canon.JohnsonModel.coupon_level_ne_zero`
* `Canon.JohnsonModel.rise_strand`, `Canon.JohnsonModel.crossing`
-/

noncomputable section

open Real Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.JohnsonModel

open HandlebodyProfile (Surface edge edge_pos rounded regular)
open RegularFunction (incl contMDiff_incl contMDiff_of_incl isEmbedding_incl)
open SphereThree
open StandardSurface (Space)

universe u v

variable (l : Layout)

/-- The row of the points on the top sheet, swung about point `j`. -/
def crossLine (j : Fin l.points) (s : ℝ) : Surface l.genus :=
  ⟨turn.symm (rowPlace l j (sin s)),
    (neg_eq_zero.1 (spaceLevel_rowPlace j (abs_sin_le_one s)) :)⟩

/-- Where the leg through a point meets the surface. -/
def crossPoint (j : Fin l.points) : Surface l.genus := crossLine l j 0

/-- The vector along the row at a crossing. -/
def crossVec (j : Fin l.points) : EuclideanSpace ℝ (Fin 2) :=
  differential 𝓘(ℝ) (𝓡 2) (crossLine l j) 0 1

lemma incl_crossLine (j : Fin l.points) :
    incl ∘ crossLine l j = fun s => turn.symm (rowPlace l j (sin s)) := rfl

/-- The crossing in the coordinates of drawings. -/
theorem turn_incl_crossPoint (j : Fin l.points) :
    turn (incl (crossPoint l j)) = crossPlace l j := by
  show turn (turn.symm (rowPlace l j (sin 0))) = _
  simp

theorem param_crossPoint (j : Fin l.points) :
    param l.genus (crossPoint l j) = toSphereThree (crossPlace l j) := by
  rw [param, turn_incl_crossPoint]

theorem crossPlace_injective : Injective fun j : Fin l.points => crossPlace l j := fun i j h => by
  have h0 : l.pointTrack i = l.pointTrack j := by
    simpa [crossPlace] using congrArg (fun q : Space => q 0) h
  rcases lt_trichotomy i.1 j.1 with hlt | he | hlt
  · linarith [l.pointTrack_lt hlt]
  · exact Fin.ext he
  · linarith [l.pointTrack_lt hlt]

theorem crossPoint_injective : Injective (crossPoint l) := fun i j h => by
  refine crossPlace_injective l ?_
  simp only
  rw [← turn_incl_crossPoint, h, turn_incl_crossPoint]

lemma contMDiff_crossLine (j : Fin l.points) : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (crossLine l j) := by
  refine contMDiff_of_incl ?_
  rw [incl_crossLine]
  exact (turn.symm.contDiff.comp (RibbonGraphExamples.contDiff_vec
    (contDiff_const.add contDiff_sin) contDiff_const contDiff_const)).contMDiff

/-- The vector along the row points along the row. -/
theorem turn_differential_crossVec (j : Fin l.points) :
    turn (differential (𝓡 2) (𝓡 3) incl (crossPoint l j) (crossVec l j)) =
      EuclideanSpace.single 0 1 := by
  have h := DFunLike.congr_fun (mfderiv_comp (0 : ℝ)
    ((contMDiff_incl (f := regular l.genus)).mdifferentiableAt (x := crossLine l j 0) (by simp))
    ((contMDiff_crossLine l j).mdifferentiableAt (by simp))) (1 : ℝ)
  rw [incl_crossLine, mfderiv_eq_fderiv] at h
  refine (congrArg turn h.symm).trans ?_
  have hd : HasDerivAt (fun s => turn.symm (rowPlace l j (sin s)))
      (turn.symm (EuclideanSpace.single 0 1 : Space)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => rowPlace l j (sin s))
        (EuclideanSpace.single 0 1 : Space) 0 := by
      have e : (fun s : ℝ => rowPlace l j (sin s)) = fun s =>
          crossPlace l j + sin s • (EuclideanSpace.single 0 1 : Space) := funext fun s => by
        ext i
        fin_cases i <;> simp [rowPlace, crossPlace]
      rw [e]
      simpa using ((Real.hasDerivAt_sin 0).smul_const
        (EuclideanSpace.single 0 1 : Space)).const_add (crossPlace l j)
    exact (turn.symm : Space →L[ℝ] Space).hasFDerivAt.comp_hasDerivAt 0 h1
  show turn ((fderiv ℝ (fun s => turn.symm (rowPlace l j (sin s))) 0) 1) = _
  rw [fderiv_apply_one_eq_deriv, hd.deriv, ContinuousLinearEquiv.apply_symm_apply]

theorem crossVec_ne_zero (j : Fin l.points) : crossVec l j ≠ 0 := fun h => by
  have := turn_differential_crossVec l j
  rw [h] at this
  erw [map_zero, map_zero] at this
  simpa using congrArg (fun q : Space => q 0) this.symm

/-- The parametrisation carries the vector along the row to the first axis. -/
theorem differential_param_crossVec (j : Fin l.points) :
    differential (𝓡 2) (𝓡 3) (param l.genus) (crossPoint l j) (crossVec l j) =
      differential (𝓡 3) (𝓡 3) toSphereThree (crossPlace l j) (EuclideanSpace.single 0 1) := by
  rw [differential_param, turn_differential_crossVec, turn_incl_crossPoint]

/-- At a crossing the level grows with the depth. -/
theorem differential_level_crossPlace (j : Fin l.points) (v : Space) :
    differential (𝓡 3) 𝓘(ℝ, ℝ) (level l.genus) (param l.genus (crossPoint l j))
      (differential (𝓡 3) (𝓡 3) toSphereThree (crossPlace l j) v) = 2 * √edge * v 2 := by
  have h := differential_level_param l.genus (crossPoint l j) v
  rw [turn_incl_crossPoint] at h
  refine h.trans ?_
  have hp : crossPlace l j = turn (incl (crossPoint l j)) := (turn_incl_crossPoint l j).symm
  have hs : HasFDerivAt (spaceLevel l.genus) (-(fderiv ℝ (rounded l.genus)
      (incl (crossPoint l j))).comp (turn.symm : Space →L[ℝ] Space)) (crossPlace l j) := by
    rw [hp]
    have := ((HandlebodyProfile.contDiff_rounded l.genus).differentiable (by simp)
      (turn.symm (turn (incl (crossPoint l j))))).hasFDerivAt
    have h := (this.comp (turn (incl (crossPoint l j))) turn.symm.hasFDerivAt).neg
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact h
  have hz : HasFDerivAt (fun p : Space => p 2 ^ 2 - edge)
      ((2 * √edge) • (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ)) (crossPlace l j) := by
    refine ((((EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).hasFDerivAt).pow 2).sub_const
      edge).congr_fderiv ?_
    ext w
    simp [crossPlace]
  have hev : spaceLevel l.genus =ᶠ[𝓝 (crossPlace l j)] fun p => p 2 ^ 2 - edge := by
    have hm := l.pointTrack_mem j.2
    have hc : ∀ i : Fin 3, Tendsto (fun p : Space => p i) (𝓝 (crossPlace l j))
        (𝓝 (crossPlace l j i)) := fun i =>
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.tendsto _)
    filter_upwards [(hc 0).eventually (Icc_mem_nhds (a := -2) (b := 2)
        (by simp [crossPlace]; linarith [hm.1]) (by simp [crossPlace]; linarith [hm.2])),
      (hc 1).eventually (Icc_mem_nhds (a := -1) (b := 3 / 2)
        (by simp [crossPlace]; norm_num) (by simp [crossPlace]; norm_num))] with p h0 h1
    exact spaceLevel_eq_of_strip h0 h1
  have := DFunLike.congr_fun (hs.unique (hz.congr_of_eventuallyEq hev)) v
  simpa using this

variable {l} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (C : Colouring l κ) (B : Boxes C Coupon)

/-- The coupons of the graph are off the surface. -/
theorem coupon_level_ne_zero (c : Fin (graph C B).1.numCoupons) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    level l.genus (toSphereThree ((graph C B).1.coupon c q)) ≠ 0 := fun h =>
  spaceLevel_couponSquare_ne_zero c hq ((level_toSphereThree_eq_zero_iff _).1 h)

/-- A strand on the surface is a leg at its crossing. -/
lemma exists_of_spaceLevel_curve_eq_zero {s : (graph C B).1.Strand} {t : ℝ}
    (ht : t ∈ (graph C B).1.domain s) (h : spaceLevel l.genus ((graph C B).1.curve s t) = 0) :
    ∃ j : Fin l.points, ∃ e : Fin (pieces C B).numEdges, s = .inr e ∧
      arcOf C B e = .inr (.inr j) ∧ arcCore C (arcOf C B e) t = crossPlace l j := by
  rcases s with i | e
  · exact absurd h (spaceLevel_ring_pos (l := l) i t).ne'
  · obtain ⟨j, he, hj⟩ := spaceLevel_arcPath_eq_zero (arcCore_mem C (arcOf C B e) ht) h
    exact ⟨j, e, rfl, he, hj⟩

/-- Every crossing place is on the graph. -/
theorem crossPlace_mem_image (j : Fin l.points) : crossPlace l j ∈ (graph C B).1.image := by
  obtain ⟨t, ht, he, -⟩ := exists_crossTime (l := l) j
  refine .inl (mem_iUnion.2 ⟨.inr (Fintype.equivFin (Arc l) (.inr (.inr j))),
    bif (arcEnd C (.inr (.inr j))).2 then t else 1 - t,
    arcCore_mem C _ (Ioo_subset_Icc_self ht), ?_⟩)
  show arcCore C ((Fintype.equivFin (Arc l)).symm (Fintype.equivFin (Arc l) _)) _ = _
  rw [Equiv.symm_apply_apply, ← he]
  unfold arcCore
  cases (arcEnd C (.inr (.inr j))).2 <;> simp

/-- The graph meets the surface in the crossings. -/
theorem image_inter_level :
    toSphereThree '' (graph C B).1.image ∩ level l.genus ⁻¹' {0} =
      param l.genus '' range (crossPoint l) := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, h⟩
    have h0 : spaceLevel l.genus p = 0 := (level_toSphereThree_eq_zero_iff _).1 h
    rcases hp with hp | hp
    · obtain ⟨s, t, ht, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨j, e, rfl, -, hj⟩ := exists_of_spaceLevel_curve_eq_zero C B ht h0
      exact ⟨_, ⟨j, rfl⟩, (param_crossPoint l j).trans (congrArg toSphereThree hj).symm⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact absurd h0 (spaceLevel_couponSquare_ne_zero c hq)
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨⟨_, crossPlace_mem_image C B j, (param_crossPoint l j).symm⟩, ?_⟩
    rw [← range_param]
    exact ⟨_, rfl⟩

/-- Across the top sheet the strand at a leg through a point has its colour, runs up exactly if it
is
read upwards, and is framed along the row, against it exactly if it is read upwards. -/
theorem rise_strand (j : Fin l.points) {h : ℝ} (hh : h ∈ Ioo (1 / 10 : ℝ) (1 / 2))
    {s : (graph C B).1.Strand} {t : ℝ} (ht : t ∈ (graph C B).1.domain s)
    (he : (graph C B).1.curve s t = !₂[l.pointTrack j, h, Layout.lift h]) :
    (graph C B).1.strandColour s = (C.point j).1 ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ((graph C B).1.velocity s t : Space) =
        (if (C.point j).2 then (1 : ℝ) else -1) • (!₂[0, a, b] : Space) ∧
      (((graph C B).1.band s t).2 : EuclideanSpace ℝ (Fin 3)) =
        (a * if (C.point j).2 then -1 else 1) • EuclideanSpace.single 0 1 := by
  obtain ⟨t₀, ht₀, hval, a, b, ha, hb, hd⟩ := exists_riseTime (l := l) j hh
  rcases s with i | e
  · exact absurd (he.trans hval.symm) (ring_ne_arcPath i t _ (Ioo_subset_Icc_self ht₀))
  obtain ⟨hae, htt⟩ := arcPath_inj (arcCore_mem C (arcOf C B e) ht) (Ioo_subset_Icc_self ht₀)
    (show arcPath l (arcOf C B e) _ = arcPath l (.inr (.inr j)) t₀ from he.trans hval.symm)
  have hdir : (arcEnd C (arcOf C B e)).2 = (C.point j).2 := by rw [hae]; rfl
  set v : Space := deriv (arcCore C (arcOf C B e)) t with hvdef
  have hv : v = (if (C.point j).2 then (1 : ℝ) else -1) • (!₂[0, a, b] : Space) := by
    rw [hvdef, deriv_arcCore, hdir]
    rw [hdir] at htt
    cases hp : (C.point j).2 <;> rw [hp] at htt <;> simp only [cond_false, cond_true] at htt ⊢ <;>
      rw [hae, htt, hd] <;> simp
  refine ⟨?_, a, b, ha, hb,
    (velocityWithin_leftBand (contDiff_arcCore C (arcOf C B e)) ht).trans hv,
    ?_⟩
  · show (arcEnd C (arcOf C B e)).1 = _
    rw [hae]
    rfl
  · show leftField v = (a * if (C.point j).2 then -1 else 1) •
      (EuclideanSpace.single 0 1 : Space)
    rw [hv]
    ext i
    cases (C.point j).2 <;> fin_cases i <;> simp [leftField]

/-- At a crossing the strand is the leg through the point, running out of the handlebody exactly if
it is read upwards, framed along the row, against it exactly if it is read upwards. -/
theorem crossing (j : Fin l.points) {s : (graph C B).1.Strand} {t : ℝ}
    (ht : t ∈ (graph C B).1.domain s) (h : (graph C B).1.curve s t = crossPlace l j) :
    (graph C B).1.strandColour s = (C.point j).1 ∧
      0 < (if (C.point j).2 then (1 : ℝ) else -1) *
        differential (𝓡 3) 𝓘(ℝ, ℝ) (level l.genus) (param l.genus (crossPoint l j))
          (differential (𝓡 3) (𝓡 3) toSphereThree (crossPlace l j)
            ((graph C B).1.velocity s t)) ∧
      ∃ a : ℝ, 0 < a ∧ (((graph C B).1.band s t).2 : EuclideanSpace ℝ (Fin 3)) =
        (a * if (C.point j).2 then -1 else 1) • EuclideanSpace.single 0 1 := by
  obtain ⟨hcol, a, b, ha, hb, hvel, hband⟩ :=
    rise_strand C B j (h := 3 / 10) (by norm_num) ht (by rw [h, lift_three_tenths]; rfl)
  refine ⟨hcol, ?_, a, ha, hband⟩
  rw [hvel, differential_level_crossPlace]
  have := Real.sqrt_pos.2 edge_pos
  cases (C.point j).2 <;> simp <;> positivity

end Canon.JohnsonModel

end
