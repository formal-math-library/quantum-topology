import Canon.Lemmas.Skein.TransverseFamily
import Canon.Manifold.Models.ClosedBallRoundCircle

/-!
# Curves in the closed unit disc

The closed unit disc `Manifold.ClosedBall 2` is a compact surface with boundary. Its points are
given by a complex coordinate, and a map to the disc is smooth as soon as its coordinate is. A
path of the complex plane which stays in the unit disc, has nowhere vanishing velocity and meets
the marked points as a curve should is followed by a curve of the disc, and every curve of the
disc arises in this way.
-/

noncomputable section

open Set Manifold Manifold.ClosedBall EuclideanGeometry Function
open scoped Manifold ContDiff

namespace Skein.DiscCurves

open HomotopicMulticurves TransverseFamily

/-- The vector space of the closed half-plane has dimension two. -/
theorem fact_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩

attribute [local instance] fact_finrank

section Coordinate

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map to the closed ball is smooth on a set where its composition with the inclusion into
Euclidean space is smooth. -/
theorem contMDiffOn_of_val {n : ℕ} [NeZero n] {f : N → ClosedBall n} {s : Set N}
    (hf : ContMDiffOn I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun x => (f x).val) s) :
    ContMDiffOn I' (𝓡∂ n) ∞ f s := by
  intro p hp
  obtain ⟨U, hU⟩ : ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U (f p).val ≠ pole n := by
    by_cases h : (f p).val = pole n
    · exact ⟨LinearIsometryEquiv.neg ℝ, by simpa [h] using neg_pole_ne_pole⟩
    · exact ⟨LinearIsometryEquiv.refl ℝ _, by simpa using h⟩
  have hcont : ContinuousWithinAt f s p := isEmbedding_val.continuousWithinAt_iff.2
    (hf p hp).continuousWithinAt
  rw [contMDiffWithinAt_iff_target_of_mem_maximalAtlas (chart_mem_maximalAtlas U) hU]
  refine ⟨hcont, ?_⟩
  have h1 : ContMDiffWithinAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      ((fun v : EuclideanSpace ℝ (Fin n) => inversion (pole n) (Real.sqrt 2) (U v)) ∘
        fun x => (f x).val) s p :=
    ContDiffAt.comp_contMDiffWithinAt (f := fun x => (f x).val)
      (ContDiffAt.inversion contDiffAt_const contDiffAt_const U.contDiff.contDiffAt hU) (hf p hp)
  refine h1.congr_of_eventuallyEq ?_ ?_
  · have hopen : {v : ClosedBall n | U v.val ≠ pole n} ∈ nhds (f p) :=
      (isOpen_ne_fun (U.continuous.comp continuous_val) continuous_const).mem_nhds hU
    filter_upwards [hcont hopen] with z hz
    exact val_chart_apply U hz
  · exact val_chart_apply U hU

/-- The complex coordinate of a point of the closed unit disc. -/
def coord (p : ClosedBall 2) : ℂ := planeEquiv.symm p.val

theorem contMDiff_coord : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ coord :=
  planeEquiv.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_val

theorem norm_coord (p : ClosedBall 2) : ‖coord p‖ = ‖p.val‖ := planeEquiv.symm.norm_map _

theorem norm_coord_le (p : ClosedBall 2) : ‖coord p‖ ≤ 1 := (norm_coord p).trans_le p.norm_val_le

theorem coord_injective : Injective coord := fun _ _ h =>
  ClosedBall.ext (planeEquiv.symm.injective h)

/-- The point of the disc with the complex coordinate `z`; the centre if `z` is not in the
disc. -/
def point (z : ℂ) : ClosedBall 2 :=
  if h : ‖z‖ ≤ 1 then mk (planeEquiv z) ((planeEquiv.norm_map z).trans_le h) else mk 0 (by simp)

theorem coord_point {z : ℂ} (h : ‖z‖ ≤ 1) : coord (point z) = z := by
  rw [point, dif_pos h]
  exact planeEquiv.symm_apply_apply z

theorem point_coord (p : ClosedBall 2) : point (coord p) = p :=
  coord_injective (coord_point (norm_coord_le p))

/-- The point of the disc depends smoothly on the coordinate. -/
theorem contMDiffOn_point {g : N → ℂ} {s : Set N} (hg : ContMDiffOn I' 𝓘(ℝ, ℂ) ∞ g s)
    (h : ∀ x ∈ s, ‖g x‖ ≤ 1) : ContMDiffOn I' (𝓡∂ 2) ∞ (fun x => point (g x)) s := by
  refine contMDiffOn_of_val ((planeEquiv.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
    hg).congr fun x hx => ?_)
  rw [point, dif_pos (h x hx)]
  rfl

end Coordinate

section Paths

variable {B : Set (ClosedBall 2)} {loop : Bool} {γ : ℝ → ℂ}

/-- The parameter in the domain of a curve which is nearest to a real number. -/
def clamp (loop : Bool) (t : ℝ) : ℝ := if loop then t else projIcc 0 1 zero_le_one t

theorem clamp_mem (loop : Bool) (t : ℝ) : clamp loop t ∈ MarkedCurve.domain loop := by
  cases loop
  · exact (projIcc 0 1 zero_le_one t).2
  · exact mem_univ _

theorem clamp_of_mem {loop : Bool} {t : ℝ} (ht : t ∈ MarkedCurve.domain loop) :
    clamp loop t = t := by
  cases loop
  · exact congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  · rfl

/-- A path of the complex plane which a curve of the disc with the set `B` of marked points
can follow. -/
structure IsDiscPath (B : Set (ClosedBall 2)) (loop : Bool) (γ : ℝ → ℂ) : Prop where
  periodic : loop = true → Periodic γ 1
  contDiffOn : ContDiffOn ℝ ∞ γ (MarkedCurve.domain loop)
  derivWithin_ne_zero : ∀ t ∈ MarkedCurve.domain loop, derivWithin γ (MarkedCurve.domain loop) t ≠ 0
  norm_le : ∀ t ∈ MarkedCurve.domain loop, ‖γ t‖ ≤ 1
  mem_marked : loop = false → point (γ 0) ∈ B ∧ point (γ 1) ∈ B
  notMem_marked : ∀ t, (loop = true ∨ t ∈ Ioo 0 1) → point (γ t) ∉ B

/-- The velocity of a curve which follows a path is the velocity of the path. -/
theorem mfderivWithin_ne_zero {f : ℝ → ClosedBall 2} {s : Set ℝ} {t : ℝ}
    (hf : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) f s t) (hs : UniqueDiffWithinAt ℝ s t)
    (h : derivWithin (fun t => coord (f t)) s t ≠ 0) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) f s t ≠ 0 := by
  intro h0
  have k := mfderiv_comp_mfderivWithin t ((contMDiff_coord _).mdifferentiableAt (by simp)) hf
    hs.uniqueMDiffWithinAt
  rw [h0, mfderivWithin_eq_fderivWithin] at k
  refine h ?_
  have k1 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) k
  rw [← fderivWithin_derivWithin]
  exact k1.trans (map_zero (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) coord (f t)))

/-- The curve of the disc which follows a path. -/
def curve (h : IsDiscPath B loop γ) : MarkedCurve (𝓡∂ 2) (ClosedBall 2) B :=
  ⟨(loop, fun t => point (γ (clamp loop t))), by
    have hsm : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (fun t => point (γ (clamp loop t)))
        (MarkedCurve.domain loop) :=
      (contMDiffOn_point h.contDiffOn.contMDiffOn h.norm_le).congr fun t ht => by
        rw [clamp_of_mem ht]
    refine ⟨fun hl t => ?_, fun hl t => ?_, hsm, fun t ht => ?_, fun hl => ?_, fun t ht => ?_⟩
    · dsimp only at hl
      subst hl
      exact congrArg point (h.periodic rfl t)
    · dsimp only at hl
      subst hl
      simp only [clamp, Bool.false_eq_true, if_false, projIcc_val]
    · refine mfderivWithin_ne_zero ((hsm t ht).mdifferentiableWithinAt (by simp))
        (uniqueDiffOn_domain loop t ht) ?_
      have hcongr : ∀ u ∈ MarkedCurve.domain loop, coord (point (γ (clamp loop u))) = γ u :=
        fun u hu => by rw [clamp_of_mem hu, coord_point (h.norm_le u hu)]
      rw [derivWithin_congr hcongr (hcongr t ht)]
      exact h.derivWithin_ne_zero t ht
    · dsimp only at hl
      subst hl
      simpa [clamp] using h.mem_marked rfl
    · have hd : t ∈ MarkedCurve.domain loop := by
        rcases ht with hl | ht
        · dsimp only at hl
          subst hl
          exact mem_univ t
        · cases loop
          · exact Ioo_subset_Icc_self ht
          · exact mem_univ t
      dsimp only
      rw [clamp_of_mem hd]
      exact h.notMem_marked t ht⟩

theorem curve_loop (h : IsDiscPath B loop γ) : (curve h).loop = loop := rfl

theorem coord_curve (h : IsDiscPath B loop γ) {t : ℝ} (ht : t ∈ MarkedCurve.domain loop) :
    coord ((curve h).toFun t) = γ t := by
  show coord (point (γ (clamp loop t))) = γ t
  rw [clamp_of_mem ht, coord_point (h.norm_le t ht)]

/-- The coordinates of a curve of the disc form a path which the curve follows. -/
theorem isDiscPath_coord (c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) B) :
    IsDiscPath B c.loop fun t => coord (c.toFun t) where
  periodic hl t := congrArg coord (c.2.1 hl t)
  contDiffOn := contMDiffOn_iff_contDiffOn.1 (contMDiff_coord.comp_contMDiffOn c.2.2.2.1)
  derivWithin_ne_zero t ht := by
    have hs := uniqueDiffOn_domain c.loop t ht
    have hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (coord ∘ c.toFun) (MarkedCurve.domain c.loop) :=
      contMDiff_coord.comp_contMDiffOn c.2.2.2.1
    have hpt : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ point {z | ‖z‖ ≤ 1} :=
      contMDiffOn_point contMDiffOn_id fun z hz => hz
    intro h0
    refine c.2.2.2.2.1 t ht ?_
    have hcomp : c.toFun = point ∘ coord ∘ c.toFun := funext fun u => (point_coord _).symm
    have k := mfderivWithin_comp t
      ((hpt _ (norm_coord_le (c.toFun t))).mdifferentiableWithinAt (by simp))
      ((hγ t ht).mdifferentiableWithinAt (by simp))
      (show MarkedCurve.domain c.loop ⊆ (coord ∘ c.toFun) ⁻¹' {z | ‖z‖ ≤ 1} from
        fun u _ => norm_coord_le (c.toFun u)) hs.uniqueMDiffWithinAt
    have h1 : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℂ) (coord ∘ c.toFun) (MarkedCurve.domain c.loop) t = 0 := by
      rw [mfderivWithin_eq_fderivWithin]
      refine ContinuousLinearMap.ext_ring ?_
      rw [fderivWithin_derivWithin]
      exact h0
    rw [h1, ← hcomp] at k
    exact k.trans (ContinuousLinearMap.comp_zero _)
  norm_le t _ := norm_coord_le _
  mem_marked hl := by
    rw [point_coord, point_coord]
    exact c.2.2.2.2.2.1 hl
  notMem_marked t ht := by
    rw [point_coord]
    exact c.2.2.2.2.2.2 t ht

/-- Every curve of the disc is the curve which follows its coordinates. -/
theorem curve_coord (c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) B) : curve (isDiscPath_coord c) = c := by
  refine Subtype.ext (Prod.ext rfl (funext fun t => ?_))
  show point (coord (c.toFun (clamp c.loop t))) = c.toFun t
  rw [point_coord]
  cases hl : c.loop
  · exact (c.2.2.1 hl t).symm
  · rfl

/-- A smooth family of paths, with fixed ends in the case of arcs, is a homotopy of curves. -/
theorem curve_homotopic {Γ : ℝ → ℝ → ℂ} (h : ∀ s ∈ Icc (0 : ℝ) 1, IsDiscPath B loop (Γ s))
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Γ p.1 p.2) (Icc 0 1 ×ˢ MarkedCurve.domain loop))
    (hends : loop = false → ∀ s ∈ Icc (0 : ℝ) 1, Γ s 0 = Γ 0 0 ∧ Γ s 1 = Γ 0 1) :
    (curve (h 0 (left_mem_Icc.2 zero_le_one))).Homotopic
      (curve (h 1 (right_mem_Icc.2 zero_le_one))) := by
  refine ⟨fun s => curve (h s s.2), ⟨fun _ => rfl, ?_, fun hl s => ?_⟩, rfl, Or.inl rfl⟩
  · refine (contMDiffOn_point hsm.contMDiffOn fun p hp => (h p.1 hp.1).norm_le p.2 hp.2).congr
      fun p hp => ?_
    show point (Γ (projIcc 0 1 zero_le_one p.1 : unitInterval) (clamp loop p.2)) = _
    rw [projIcc_of_mem _ hp.1, clamp_of_mem hp.2]
  · have hl' : loop = false := hl
    subst hl'
    have e := hends rfl s s.2
    constructor
    · show point (Γ s (clamp false 0)) = point (Γ (0 : unitInterval) (clamp false 0))
      simp [clamp, e.1]
    · show point (Γ s (clamp false 1)) = point (Γ (0 : unitInterval) (clamp false 1))
      simp [clamp, e.2]

end Paths

end Skein.DiscCurves

end
