import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Small
import Canon.TangleGeneral.Higher.Proofs.Charts.Projections
import Canon.TangleGeneral.Higher.Proofs.Members.Frame

/-!
# Small bowls as graphs over their centre planes

With a smooth frame of the planes at the centres, the points of a family of small bowls are
indexed by the coordinates of their feet: over an open set of coordinates and parameters the
family is the values of one smooth lift, whose differentials along the planes are the tangent
vectors with the given coordinates.

## Main definitions

* `TangleGeneral.Higher.IsFramedBowl σ c e`: small bowls with a frame.
* `TangleGeneral.Higher.planeFoot`: the coordinates of the feet.
* `TangleGeneral.Higher.footRegion`, `TangleGeneral.Higher.footLift`: their values and the lift.

## Main results

* `TangleGeneral.Higher.IsFramedBowl.isOpen_footRegion`, `contDiffOn_footLift`.
* `TangleGeneral.Higher.IsFramedBowl.mem_iff`: the family is the values of the lift.
* `TangleGeneral.Higher.IsFramedBowl.fderiv_footLift_mem`: its differentials are tangent.
-/

open Set Filter Function HigherBord Module Metric
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

section LeftInverse

variable {m N : ℕ}

/-- The pairings depend smoothly on the frame. -/
theorem contDiff_pairing :
    ContDiff ℝ ∞ (pairing : ((Fin m → ℝ) →L[ℝ] (Fin N → ℝ)) → _) := by
  refine contDiff_clm_apply_iff.2 fun w ↦ contDiff_pi.2 fun j ↦ ?_
  simp only [pairing, ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  fun_prop

/-- **The left inverse is smooth at injective frames.** -/
theorem contDiffAt_leftInverse {L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)} (hL : Injective L) :
    ContDiffAt ℝ ∞ leftInverse L := by
  obtain ⟨u, hu⟩ := isUnit_pairing_comp hL
  have hg : ContDiffAt ℝ ∞ (fun L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ) ↦
      Ring.inverse ((pairing L).comp L)) L :=
    ContDiffAt.comp (g := Ring.inverse) (f := fun L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ) ↦
      (pairing L).comp L) L (by rw [← hu]; exact contDiffAt_ringInverse ℝ u)
      (contDiff_pairing.clm_comp contDiff_id).contDiffAt
  exact hg.clm_comp contDiff_pairing.contDiffAt

/-- The residue of the left inverse pairs to zero with the frame. -/
theorem pairing_sub_leftInverse {L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)} (hL : Injective L)
    (w : Fin N → ℝ) : pairing L (w - L (leftInverse L w)) = 0 := by
  rw [map_sub, sub_eq_zero]
  exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (isUnit_pairing_comp hL)) (pairing L w)).symm

/-- **The frame after its left inverse is the orthogonal projection** onto its image. -/
theorem euclidVectorL_leftInverse {L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)} (hL : Injective L)
    (w : Fin N → ℝ) :
    euclidVectorL N (L (leftInverse L w)) =
      ((euclidVectorL N).comp L).range.starProjection (euclidVectorL N w) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨leftInverse L w, rfl⟩ ?_
  rintro _ ⟨v, rfl⟩
  rw [← map_sub, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
  have h := congrArg (fun p ↦ ∑ j, v j * p j) (pairing_sub_leftInverse hL w)
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
  refine Eq.trans ?_ h
  have hv : ∀ i, L v i = ∑ j, v j * L (Pi.single j 1) i := fun i ↦ by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, euclidVectorL_inr, hv,
    pairing, ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end LeftInverse

variable {n d l : ℕ} {K : Fin (d + 1) → ℕ} {σ : PBordSimplex 0 n (d + 1) K l}
  {c : ExtSimplex l → Fin (d + 1) → ℝ} {e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)}

/-- **Small bowls with a frame** of the planes at their centres. -/
structure IsFramedBowl (σ : PBordSimplex 0 n (d + 1) K l) (c : ExtSimplex l → Fin (d + 1) → ℝ)
    (e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) : Prop extends IsSmallBowl σ c where
  /-- The frame is smooth. -/
  smooth_frame : ExtSimplex.IsSmooth e
  /-- It is a frame. -/
  injective_frame : ∀ s, Injective (e s)
  /-- It spans the planes at the centres. -/
  frame_range : ∀ s, ((euclidVectorL (d + 1)).comp (e s)).range = centrePlane σ c s

/-- The coordinates of the foot of a point. -/
def planeFoot (c : ExtSimplex l → Fin (d + 1) → ℝ)
    (e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) (x : Total 0 (d + 1) l) : Fin n → ℝ :=
  leftInverse (e x.2.2) (x.2.1 - c x.2.2)

/-- The coordinates and parameters of feet. -/
def footRegion (σ : PBordSimplex 0 n (d + 1) K l) (c : ExtSimplex l → Fin (d + 1) → ℝ)
    (e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) :
    Set ((Fin n → ℝ) × (Fin (l + 1) → ℝ)) :=
  {q | ∃ x ∈ σ.M, x.2.2 = toSimplex q.2 ∧ planeFoot c e x = q.1}

open Classical in
/-- The point with the given coordinates of the foot. -/
def footLift (σ : PBordSimplex 0 n (d + 1) K l) (c : ExtSimplex l → Fin (d + 1) → ℝ)
    (e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin (d + 1) → ℝ))
    (q : (Fin n → ℝ) × (Fin (l + 1) → ℝ)) : Fin (d + 1) → ℝ :=
  if h : q ∈ footRegion σ c e then h.choose.2.1 else c (toSimplex q.2)

namespace IsFramedBowl

variable (h : IsFramedBowl σ c e)
include h

/-- The frame at the coordinates is the projection onto the plane at the centre. -/
theorem frame_leftInverse (s : ExtSimplex l) (w : Fin (d + 1) → ℝ) :
    e s (leftInverse (e s) w) = centreProj σ c s w := by
  refine euclidVectorL_injective _ ?_
  rw [euclidVectorL_centreProj, euclidVectorL_leftInverse (h.injective_frame s)]
  simp only [h.frame_range s]

/-- The coordinates read the frame. -/
theorem leftInverse_frame (s : ExtSimplex l) (v : Fin n → ℝ) : leftInverse (e s) (e s v) = v :=
  leftInverse_apply (h.injective_frame s) v

/-- The foot of a point is given by its coordinates. -/
theorem centreFoot_eq (x : Total 0 (d + 1) l) :
    centreFoot σ c x = c x.2.2 + e x.2.2 (planeFoot c e x) := by
  rw [planeFoot, h.frame_leftInverse]
  rfl

/-- A point is given by the coordinates of its foot. -/
theorem eq_of_planeFoot_eq {x y : Total 0 (d + 1) l} (hx : x ∈ σ.M) (hy : y ∈ σ.M)
    (hs : x.2.2 = y.2.2) (hf : planeFoot c e x = planeFoot c e y) : x = y :=
  h.injective x hx y hy hs (by rw [h.centreFoot_eq, h.centreFoot_eq, hf, hs])

/-- The lift of the coordinates of a point is the point. -/
theorem footLift_eq {x : Total 0 (d + 1) l} (hx : x ∈ σ.M) {q : (Fin n → ℝ) × (Fin (l + 1) → ℝ)}
    (hs : x.2.2 = toSimplex q.2) (hf : planeFoot c e x = q.1) : footLift σ c e q = x.2.1 := by
  have hq : q ∈ footRegion σ c e := ⟨x, hx, hs, hf⟩
  rw [footLift, dif_pos hq]
  obtain ⟨hy, hys, hyf⟩ := hq.choose_spec
  rw [h.eq_of_planeFoot_eq hy hx (hys.trans hs.symm) (hyf.trans hf.symm)]

/-- The values of the lift are points of the family with these coordinates. -/
theorem footLift_mem {q : (Fin n → ℝ) × (Fin (l + 1) → ℝ)} (hq : q ∈ footRegion σ c e) :
    ((0 : Fin 0 → ℝ), footLift σ c e q, toSimplex q.2) ∈ σ.M ∧
      leftInverse (e (toSimplex q.2)) (footLift σ c e q - c (toSimplex q.2)) = q.1 := by
  obtain ⟨x, hx, hs, hf⟩ := hq
  rw [h.footLift_eq hx hs hf, ← hs]
  exact ⟨(Prod.ext (Subsingleton.elim _ _) rfl : x = ((0 : Fin 0 → ℝ), x.2.1, x.2.2)) ▸ hx, hf⟩

/-- **The family is the values of the lift.** -/
theorem mem_iff (x : Total 0 (d + 1) l) :
    x ∈ σ.M ↔ (planeFoot c e x, x.2.2.1) ∈ footRegion σ c e ∧
      x.2.1 = footLift σ c e (planeFoot c e x, x.2.2.1) := by
  refine ⟨fun hx ↦ ⟨⟨x, hx, (toSimplex_val _).symm, rfl⟩,
    (h.footLift_eq hx (toSimplex_val _).symm rfl).symm⟩, fun ⟨hq, hx⟩ ↦ ?_⟩
  have hm := (h.footLift_mem hq).1
  rwa [← hx, toSimplex_val, ← (Prod.ext (Subsingleton.elim _ _) rfl :
    x = ((0 : Fin 0 → ℝ), x.2.1, x.2.2))] at hm

omit h in
/-- The coordinates of the centres. -/
theorem planeFoot_centre (s : ExtSimplex l) : planeFoot c e ((0 : Fin 0 → ℝ), c s, s) = 0 := by
  simp [planeFoot]

/-- The origins are coordinates of feet, those of the centres. -/
theorem zero_mem_footRegion (y : Fin (l + 1) → ℝ) : ((0 : Fin n → ℝ), y) ∈ footRegion σ c e :=
  ⟨_, h.mem _, rfl, planeFoot_centre _⟩

/-- They lift to the centres. -/
theorem footLift_zero (y : Fin (l + 1) → ℝ) : footLift σ c e (0, y) = c (toSimplex y) :=
  h.footLift_eq (h.mem _) rfl (planeFoot_centre _)

/-- The projections to the coordinates at a parameter are bijective on tangent spaces. -/
theorem bijective_coord {x : Total 0 (d + 1) l} (hx : x ∈ σ.M) :
    Bijective (((leftInverse (e x.2.2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin (d + 1) → ℝ))).toLinearMap.domRestrict
        (verticalSpace σ.M x)) := by
  set f := ((leftInverse (e x.2.2)).comp
    (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin (d + 1) → ℝ))).toLinearMap.domRestrict
      (verticalSpace σ.M x)
  have hinj : Injective f := (injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext
    (h.transverse x hx v.1 v.2 (by
      rw [← h.frame_leftInverse, show leftInverse (e x.2.2) v.1.2 = 0 from hv, map_zero]))
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [σ.finrank_verticalSpace hx, Module.finrank_fin_fun]

/-- **Near coordinates of a foot the lift is smooth and all coordinates are those of feet.** -/
theorem eventually_mem_and_contDiffAt {q : (Fin n → ℝ) × (Fin (l + 1) → ℝ)}
    (hq : q ∈ footRegion σ c e) :
    (∀ᶠ b in 𝓝 q, b ∈ footRegion σ c e) ∧ ContDiffAt ℝ ∞ (footLift σ c e) q := by
  obtain ⟨x, hx, hxs, hxf⟩ := hq
  let p : (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (d + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    fun y ↦ (leftInverse (e (toSimplex y))).comp (ContinuousLinearMap.snd ℝ _ _)
  have hL : ContDiff ℝ ∞ fun y : Fin (l + 1) → ℝ ↦ leftInverse (e (toSimplex y)) :=
    contDiff_iff_contDiffAt.2 fun y ↦ ContDiffAt.comp (g := leftInverse)
      (f := fun y : Fin (l + 1) → ℝ ↦ e (toSimplex y)) y
      (contDiffAt_leftInverse (h.injective_frame _))
      (contDiff_toSimplex_of_isSmooth h.smooth_frame).contDiffAt
  have hc : ContDiff ℝ ∞ fun y : Fin (l + 1) → ℝ ↦ c (toSimplex y) :=
    contDiff_pi.2 fun i ↦ (contDiff_toSimplex_of_isSmooth (h.smooth i))
  have hps : ∀ (t : ExtSimplex l) v, p t.1 v = leftInverse (e t) v.2 := fun t v ↦ by
    simp only [p, toSimplex_val]
    rfl
  obtain ⟨ψ, hψ, -, hev, -⟩ := exists_projectionInverse σ (q := p)
    (hL.clm_comp contDiff_const) (Module.finrank_fin_fun ℝ) hx fun v hv hv0 ↦
      congrArg Subtype.val ((h.bijective_coord hx).1
        (a₁ := ⟨v, hv⟩) (a₂ := 0) (((hps x.2.2 v).symm.trans hv0).trans (map_zero _).symm))
  -- coordinates of feet are those of the projection moved by those of the centres
  let A : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → (Fin n → ℝ) × (Fin (l + 1) → ℝ) :=
    fun b ↦ (b.1 + leftInverse (e (toSimplex b.2)) (c (toSimplex b.2)), (toSimplex b.2).1)
  have hA : ContDiff ℝ ∞ A := (contDiff_fst.add ((hL.clm_apply hc).comp contDiff_snd)).prodMk
    (contDiff_toSimplex.comp contDiff_snd)
  have hA₀ : A q = (p x.2.2.1 (x.1, x.2.1), x.2.2.1) := by
    simp [A, hps, ← hxs, ← hxf, planeFoot]
  have hall : ∀ᶠ b in 𝓝 q, b ∈ footRegion σ c e ∧ footLift σ c e b = (ψ (A b)).2 := by
    filter_upwards [hA.continuous.continuousAt.tendsto.eventually (hA₀.symm ▸ hev)]
      with b ⟨hb, hb'⟩
    simp only [A, toSimplex_val] at hb hb'
    rw [hps] at hb'
    have hf : planeFoot c e ((ψ (A b)).1, (ψ (A b)).2, toSimplex b.2) = b.1 := by
      simp only [A, planeFoot, map_sub, hb', add_sub_cancel_right]
    exact ⟨⟨_, hb, rfl, hf⟩, h.footLift_eq hb rfl hf⟩
  exact ⟨hall.mono fun _ hb ↦ hb.1, (contDiff_snd.contDiffAt.comp _ (ContDiffAt.comp (g := ψ) _
    (hA₀.symm ▸ hψ) hA.contDiffAt)).congr_of_eventuallyEq (hall.mono fun _ hb ↦ hb.2)⟩

/-- **The coordinates of feet form an open set.** -/
theorem isOpen_footRegion : IsOpen (footRegion σ c e) :=
  isOpen_iff_mem_nhds.2 fun _ hq ↦ (h.eventually_mem_and_contDiffAt hq).1

/-- **The lift is smooth.** -/
theorem contDiffOn_footLift : ContDiffOn ℝ ∞ (footLift σ c e) (footRegion σ c e) :=
  fun _ hq ↦ (h.eventually_mem_and_contDiffAt hq).2.contDiffWithinAt

/-- **The differentials of the lift along the planes are tangent vectors** with the given
coordinates. -/
theorem fderiv_footLift_mem {v : Fin n → ℝ} {s : ExtSimplex l}
    (hq : (v, s.1) ∈ footRegion σ c e) (w : Fin n → ℝ) :
    ((0 : Fin 0 → ℝ), fderiv ℝ (footLift σ c e) (v, s.1) (w, 0)) ∈
        verticalSpace σ.M ((0 : Fin 0 → ℝ), footLift σ c e (v, s.1), s) ∧
      leftInverse (e s) (fderiv ℝ (footLift σ c e) (v, s.1) (w, 0)) = w := by
  have hd := ((h.eventually_mem_and_contDiffAt hq).2.differentiableAt (by simp)).hasFDerivAt
  have hcurve : HasDerivAt (fun t : ℝ ↦ ((v + t • w, s.1) : _ × _)) ((w, 0) : _ × _) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v).prodMk (hasDerivAt_const 0 s.1)
      |>.congr_deriv (by simp)
  have hL : HasDerivAt (fun t : ℝ ↦ footLift σ c e (v + t • w, s.1))
      (fderiv ℝ (footLift σ c e) (v, s.1) (w, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := footLift σ c e)
      (f := fun t : ℝ ↦ ((v + t • w, s.1) : _ × _)) 0
      (by rw [zero_smul, add_zero]; exact hd) hcurve
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (v + t • w, s.1) ∈ footRegion σ c e :=
    hcurve.continuousAt.preimage_mem_nhds (h.isOpen_footRegion.mem_nhds (by simpa using hq))
  constructor
  · refine mem_tangentSpace_of_hasDerivAt
      (γ := fun t ↦ ((0 : Fin 0 → ℝ), footLift σ c e (v + t • w, s.1), s.1))
      ((hasDerivAt_const (0 : ℝ) (0 : Fin 0 → ℝ)).prodMk
        (hL.prodMk (hasDerivAt_const (0 : ℝ) s.1))) ?_ ?_
    · simp [Total.toAmbient]
    · filter_upwards [hev] with t ht
      have hm := (h.footLift_mem ht).1
      rw [toSimplex_val] at hm
      exact ⟨_, hm, rfl⟩
  · have h1 : HasDerivAt (fun t : ℝ ↦ leftInverse (e s)
        (footLift σ c e (v + t • w, s.1) - c s))
        (leftInverse (e s) (fderiv ℝ (footLift σ c e) (v, s.1) (w, 0))) 0 :=
      (leftInverse (e s)).hasFDerivAt.comp_hasDerivAt 0 (hL.sub_const (c s))
    have h2 : HasDerivAt (fun t : ℝ ↦ leftInverse (e s)
        (footLift σ c e (v + t • w, s.1) - c s)) w 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v).congr_deriv
        (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht
      have hm := (h.footLift_mem ht).2
      rwa [toSimplex_val] at hm
    exact h1.unique h2

/-- **At the centres the differentials are the frame.** -/
theorem fderiv_footLift_zero (s : ExtSimplex l) (w : Fin n → ℝ) :
    fderiv ℝ (footLift σ c e) (0, s.1) (w, 0) = e s w := by
  obtain ⟨hm, hw⟩ := h.fderiv_footLift_mem (h.zero_mem_footRegion s.1) w
  rw [h.footLift_zero, toSimplex_val] at hm
  calc fderiv ℝ (footLift σ c e) (0, s.1) (w, 0)
      = centreProj σ c s (fderiv ℝ (footLift σ c e) (0, s.1) (w, 0)) :=
        (centreProj_of_mem hm).symm
    _ = e s w := by rw [← h.frame_leftInverse, hw]

end IsFramedBowl

end TangleGeneral.Higher
