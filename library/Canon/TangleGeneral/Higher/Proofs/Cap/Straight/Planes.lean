import Canon.Lemmas.Tangle.Higher.VerticalFibre
import Canon.Lemmas.TangleGeneral.PlaneShear
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Placed

/-!
# The framings of a straightened bowl

The planes of the framing of a small bowl are first sheared back onto the planes at the centres,
read at contracted feet, and then sheared onto the tangent planes of the straightened bowl, the
shears fading along the paths.  So each stage of the straightening is a family of framed tangles.

## Main definitions

* `TangleGeneral.Higher.StraightBowl.shift`: the shears onto the tangent planes.
* `TangleGeneral.Higher.StraightBowl.oldPlane`: the framing sheared back onto the centre planes.
* `TangleGeneral.Higher.StraightBowl.straighten`: the families of framed tangles.

## Main results

* `TangleGeneral.Higher.StraightBowl.toSubmodule_planeAt_zero`: the planes are normal.
-/

open Set Filter Function HigherBord HigherTangle Module
open TangleGeneral.Continuous (Plane)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher.StraightBowl

variable {k n : ℕ} {K : Fin (k + (n + 1)) → ℕ}
  {g : ∀ i, Fin (K i + 1) →o Fin (capLengths k n i + 1)} {l : ℕ} (B : StraightBowl g l)
  (ξ : Progress l)

/-- The shear onto the tangent plane at given coordinates, less the identity. -/
def shift (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) :=
  (euclidVectorL (k + (n + 1))).comp
    ((B.dispSlope ξ v s).comp ((leftInverse (B.frame s)).comp (boxCoords (k + (n + 1)))))

/-- The coordinates of a Euclidean vector of given coordinates. -/
theorem boxCoords_euclidVectorL (w : Fin (k + (n + 1)) → ℝ) :
    boxCoords (k + (n + 1)) (euclidVectorL (k + (n + 1)) w) = w :=
  euclidVectorL_injective _ (euclidVectorL_boxCoords _)

/-- The shear on a Euclidean vector of given coordinates. -/
theorem shift_euclidVectorL (v : Fin (n + 1) → ℝ) (s : ExtSimplex l)
    (w : Fin (k + (n + 1)) → ℝ) :
    B.shift ξ v s (euclidVectorL _ w) =
      euclidVectorL _ (B.dispSlope ξ v s (leftInverse (B.frame s) w)) := by
  simp [shift, boxCoords_euclidVectorL]

/-- The differentials of the offsets have no coordinates along the planes. -/
theorem leftInverse_dispSlope {v : Fin (n + 1) → ℝ} {s : ExtSimplex l} (h : B.InDom ξ v s)
    (w : Fin (n + 1) → ℝ) : leftInverse (B.frame s) (B.dispSlope ξ v s w) = 0 := by
  simp only [dispSlope, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    map_sub, B.leftInverse_lastUnit, smul_zero, add_zero, B.framed.leftInverse_frame]
  rcases h with h | h
  · rw [(B.framed.fderiv_footLift_mem h w).2, sub_self, smul_zero]
  · rw [step_one_of_shift ξ h, sub_self, zero_smul]

/-- **The shears square to zero.** -/
theorem shift_mul_shift {v : Fin (n + 1) → ℝ} {s : ExtSimplex l} (h : B.InDom ξ v s) :
    B.shift ξ v s * B.shift ξ v s = 0 :=
  ContinuousLinearMap.ext fun x ↦ by
    simp [shift, boxCoords_euclidVectorL, B.leftInverse_dispSlope ξ h]

/-- At the start all coordinates which occur are those of feet. -/
theorem inDom_upTo_zero {v : Fin (n + 1) → ℝ} {s : ExtSimplex l}
    (h : (v, s.1) ∈ footRegion B.tangle.toPBordSimplex B.centre B.frame) :
    B.InDom (Progress.upTo l 0) v s :=
  Or.inl h

/-- At the start the differential of the offset is that of the rest. -/
theorem dispSlope_upTo_zero (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    B.dispSlope (Progress.upTo l 0) v s =
      (fderiv ℝ (footLift B.tangle.toPBordSimplex B.centre B.frame) (v, s.1)).comp
        (ContinuousLinearMap.inl ℝ _ _) - B.frame s := by
  simp [dispSlope, Progress.upTo]

/-- A shear is injective on any plane. -/
theorem shear_ne_zero {v : Fin (n + 1) → ℝ} {s : ExtSimplex l} (h : B.InDom ξ v s) (t : ℝ)
    (P : Plane k (n + 1)) :
    ∀ w, P.1 w = 0 → (1 + t • B.shift ξ v s) w = 0 → w = 0 :=
  fun _ _ hw ↦ injective_shear (B.shift_mul_shift ξ h) t (hw.trans (map_zero _).symm)

/-- The point of the member with given coordinates of the foot. -/
def footPoint (v : Fin (n + 1) → ℝ) (s : ExtSimplex l)
    (h : (v, s.1) ∈ footRegion B.tangle.toPBordSimplex B.centre B.frame) : MemberPoint B.tangle :=
  ⟨(euclidVectorL _ (footLift B.tangle.toPBordSimplex B.centre B.frame (v, s.1)), s), by
    have hm := (B.framed.footLift_mem h).1
    rw [toSimplex_val] at hm
    rwa [Subsingleton.elim (0 : Fin 0 → ℝ) (fun i ↦ (euclidVectorL (k + (n + 1))
      (footLift B.tangle.toPBordSimplex B.centre B.frame (v, s.1))) (Sum.inl i))] at hm⟩

/-- **The framing sheared back onto the plane at the centre.** -/
def oldPlane (v : Fin (n + 1) → ℝ) (s : ExtSimplex l)
    (h : (v, s.1) ∈ footRegion B.tangle.toPBordSimplex B.centre B.frame) (t : unitInterval) :
    Plane k (n + 1) :=
  pushPlane (1 + (-(1 - (t : ℝ))) • B.shift (Progress.upTo l 0) v s)
    (memberFramingPath B.tangle (B.footPoint v s h, t))
    (B.shear_ne_zero _ (B.inDom_upTo_zero h) _ _)

/-- The tangent plane of the member at a foot is the image of the differential of the lift. -/
theorem tangentSpace_footPoint {v : Fin (n + 1) → ℝ} {s : ExtSimplex l}
    (h : (v, s.1) ∈ footRegion B.tangle.toPBordSimplex B.centre B.frame) :
    tangentSpace (fibre B.tangle.M s) (B.footPoint v s h).1.1 =
      ((euclidVectorL (k + (n + 1))).comp
        ((fderiv ℝ (footLift B.tangle.toPBordSimplex B.centre B.frame) (v, s.1)).comp
          (ContinuousLinearMap.inl ℝ _ _))).range := by
  have he : ∀ w : Fin (k + (n + 1)) → ℝ,
      euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), w) = euclidVectorL _ w := fun w ↦ by
    ext (i | i)
    exacts [i.elim0, rfl]
  have hm := (B.framed.footLift_mem h).1
  rw [toSimplex_val] at hm
  have hpl := B.tangle.tangentSpace_fibre_eq hm
  rw [he] at hpl
  refine hpl.trans (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨w, rfl⟩
    exact ⟨((0 : Fin 0 → ℝ), _), (B.framed.fderiv_footLift_mem h w).1, he _⟩
  · rw [B.tangle.finrank_verticalPlane hm, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
    exact (euclidVectorL_injective _).comp
      (Function.LeftInverse.injective (g := leftInverse (B.frame s))
        fun w ↦ (B.framed.fderiv_footLift_mem h w).2)

/-- **Sheared back, the tangent planes are the planes at the centres.** -/
theorem toSubmodule_oldPlane_zero {v : Fin (n + 1) → ℝ} {s : ExtSimplex l}
    (h : (v, s.1) ∈ footRegion B.tangle.toPBordSimplex B.centre B.frame) :
    (B.oldPlane v s h 0).toSubmodule =
      ((euclidVectorL (k + (n + 1))).comp (B.frame s)).rangeᗮ := by
  rw [oldPlane, toSubmodule_pushPlane,
    show (memberFramingPath B.tangle (B.footPoint v s h, 0)).toSubmodule =
      (tangentSpace (fibre B.tangle.M s) (B.footPoint v s h).1.1)ᗮ from
        (B.tangle.framing s).map_zero_eq _,
    Submodule.orthogonal_orthogonal, B.tangentSpace_footPoint h]
  congr 1
  have key : ∀ w, (1 + (-(1 - ((0 : unitInterval) : ℝ))) • B.shift (Progress.upTo l 0) v s)
      (euclidVectorL _ (fderiv ℝ (footLift B.tangle.toPBordSimplex B.centre B.frame) (v, s.1)
        (w, 0))) = euclidVectorL _ (B.frame s w) := fun w ↦ by
    simp [B.shift_euclidVectorL, B.dispSlope_upTo_zero, (B.framed.fderiv_footLift_mem h w).2]
  ext x
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, (key w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, key w⟩

/-- Sheared back, the framing ends at the base plane. -/
theorem toSubmodule_oldPlane_one {v : Fin (n + 1) → ℝ} {s : ExtSimplex l}
    (h : (v, s.1) ∈ footRegion B.tangle.toPBordSimplex B.centre B.frame) :
    (B.oldPlane v s h 1).toSubmodule = basePlane 0 k (n + 1) := by
  rw [oldPlane, pushPlane_of_fixed _ _ fun w _ ↦ by simp]
  exact (B.tangle.framing s).map_one _

/-! ### The straightened family -/

variable (p : (B.graph ξ).Points (B.intervalsAt ξ))

/-- The coordinates of a point of the straightened family. -/
def coordsOf : Fin (n + 1) → ℝ :=
  B.coord ξ (fun i ↦ p.1.1 (Sum.inr i)) p.1.2

/-- Its coordinates occur, and it is their point. -/
theorem coordsOf_spec : B.InDom ξ (B.coordsOf ξ p) p.1.2 ∧
    (fun i ↦ p.1.1 (Sum.inr i)) = B.point ξ (B.coordsOf ξ p) p.1.2 :=
  ((B.mem_carrierIn_iff ξ _).1 p.2).2

/-- **The contracted coordinates of a point are those of a foot.** -/
theorem contract_mem_footRegion :
    ((1 - ξ.step 2 p.1.2) • B.coordsOf ξ p, p.1.2.1) ∈
      footRegion B.tangle.toPBordSimplex B.centre B.frame := by
  obtain ⟨hd, he⟩ := B.coordsOf_spec ξ p
  rcases eq_or_ne (ξ.step 2 p.1.2) 0 with h₂ | h₂
  · rw [h₂, sub_zero, one_smul]
    exact hd.resolve_right fun h₃ ↦
      one_ne_zero ((ξ.eq_one_of_ne_zero (i := 2) (by decide) h₃).symm.trans h₂)
  rcases eq_or_ne (ξ.step 2 p.1.2) 1 with h₂' | h₂'
  · rw [h₂', sub_self, zero_smul]
    exact B.framed.zero_mem_footRegion _
  have hθ := ξ.chain 2 3 _ (by decide) h₂'
  have hη := ξ.chain 2 4 _ (by decide) h₂'
  have htop : B.point ξ (B.coordsOf ξ p) p.1.2 (Fin.last (k + n)) <
      (B.intervalsAt ξ (Fin.last (k + n))).b (Fin.last _) p.1.2 :=
    he ▸ (((B.mem_carrierIn_iff ξ _).1 p.2).1 (Fin.last (k + n))).2
  have hp := B.paraboloid_lt ξ hd htop
  rw [ξ.eq_one_of_ne_zero (i := 0) (j := 2) (by decide) h₂, hθ, one_mul, sub_zero, one_mul,
    zero_mul, add_zero] at hp
  simp only [sizeAt, hη, zero_mul, add_zero] at hp
  refine (B.isBowlSize p.1.2).mem_footRegion _ (le_trans ?_ hp.le)
  obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 2 p.1.2
  refine mul_le_mul_of_nonneg_left ?_ (B.isBowlSize _).pos.le
  show sqLength (B.frame p.1.2 _) ≤ _
  simp only [map_smul, sqLength, Pi.smul_apply, smul_eq_mul, mul_pow]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (sub_nonneg.2 h₁) (sub_le_self _ h₀))

/-- **The planes of the straightened family.** -/
def planeAt (t : unitInterval) : Plane k (n + 1) :=
  pushPlane (1 + (1 - (t : ℝ)) • B.shift ξ (B.coordsOf ξ p) p.1.2)
    (B.oldPlane _ _ (B.contract_mem_footRegion ξ p) t)
    (B.shear_ne_zero ξ (B.coordsOf_spec ξ p).1 _ _)

/-- **They start normal to the straightened family.** -/
theorem toSubmodule_planeAt_zero :
    (B.planeAt ξ p 0).toSubmodule =
      ((euclidVectorL (k + (n + 1))).comp ((B.graph ξ).tangentAt p)).rangeᗮ := by
  obtain ⟨hd, -⟩ := B.coordsOf_spec ξ p
  rw [planeAt, toSubmodule_pushPlane, B.toSubmodule_oldPlane_zero, Submodule.orthogonal_orthogonal,
    Graph.tangentAt, B.tangentMap_graph ξ hd]
  congr 1
  have key : ∀ w, (1 + (1 - ((0 : unitInterval) : ℝ)) • B.shift ξ (B.coordsOf ξ p) p.1.2)
      (euclidVectorL _ (B.frame p.1.2 w)) =
      euclidVectorL _ (B.frame p.1.2 w + B.dispSlope ξ (B.coordsOf ξ p) p.1.2 w) := fun w ↦ by
    simp [B.shift_euclidVectorL, B.framed.leftInverse_frame, map_add]
  ext x
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, (key w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, key w⟩

/-- **They end at the base plane.** -/
theorem toSubmodule_planeAt_one : (B.planeAt ξ p 1).toSubmodule = basePlane 0 k (n + 1) := by
  rw [planeAt, pushPlane_of_fixed _ _ fun w _ ↦ by simp, B.toSubmodule_oldPlane_one]

omit p

/-- The coordinates of the points move continuously. -/
theorem continuous_coordsOf :
    Continuous fun p : (B.graph ξ).Points (B.intervalsAt ξ) ↦ (B.coordsOf ξ p, p.1.2.1) :=
  (B.continuous_coord ξ).comp
    (g := fun x ↦ (B.coord ξ x.2.1 x.2.2, x.2.2.1))
    (f := fun p : (B.graph ξ).Points (B.intervalsAt ξ) ↦
      (((0 : Fin 0 → ℝ), (fun i ↦ p.1.1 (Sum.inr i)), p.1.2) : Total 0 (k + (n + 1)) l))
    (continuous_const.prodMk (((continuous_pi fun i ↦ ((EuclideanSpace.proj (Sum.inr i) :
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ] ℝ).continuous.comp
        (continuous_fst.comp continuous_subtype_val)))).prodMk
          (continuous_snd.comp continuous_subtype_val)))

/-- **The planes move continuously.** -/
theorem continuous_planeAt :
    Continuous fun q : (B.graph ξ).Points (B.intervalsAt ξ) × unitInterval ↦
      B.planeAt ξ q.1 q.2 := by
  let P := (B.graph ξ).Points (B.intervalsAt ξ)
  have hs : Continuous fun p : P ↦ p.1.2 := continuous_snd.comp continuous_subtype_val
  have hy : Continuous fun p : P ↦ p.1.2.1 := continuous_subtype_val.comp hs
  have hfr : Continuous fun p : P ↦ B.frame p.1.2 := B.framed.continuous_frame.comp hs
  have hli : Continuous fun p : P ↦ leftInverse (B.frame p.1.2) :=
    (B.contDiff_leftInverse_frame.continuous.comp hy).congr fun p ↦ by simp
  have hshift : ∀ {ζ : Progress l} {v : P → Fin (n + 1) → ℝ},
      Continuous (fun p ↦ B.dispSlope ζ (v p) p.1.2) →
        Continuous fun p ↦ B.shift ζ (v p) p.1.2 := fun h ↦
    continuous_const.clm_comp (h.clm_comp (hli.clm_comp continuous_const))
  have hnew : Continuous fun p : P ↦ B.dispSlope ξ (B.coordsOf ξ p) p.1.2 := by
    have hp : Continuous fun p : P ↦ (B.graph ξ).param (fun i ↦ p.1.1 (Sum.inr i), p.1.2.1) :=
      (B.graph ξ).contDiff_param.continuous.comp ((continuous_pi fun i ↦
        ((EuclideanSpace.proj (Sum.inr i) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ]
          ℝ).continuous.comp (continuous_fst.comp continuous_subtype_val))).prodMk hy)
    refine ((((B.graph ξ).continuousOn_tangentMap.comp_continuous hp
      fun p ↦ p.2.2.1).sub hfr)).congr fun p ↦ ?_
    simp [B.tangentMap_graph ξ (B.coordsOf_spec ξ p).1, coordsOf]
  have hv : Continuous fun p : P ↦ ((1 - ξ.step 2 p.1.2) • B.coordsOf ξ p, p.1.2.1) :=
    ((continuous_const.sub ((ExtSimplex.IsSmooth.continuous (ξ.smooth 2)).comp hs)).smul
      (continuous_fst.comp (B.continuous_coordsOf ξ))).prodMk hy
  have hfoot : Continuous fun p : P ↦ footLift B.tangle.toPBordSimplex B.centre B.frame
      ((1 - ξ.step 2 p.1.2) • B.coordsOf ξ p, p.1.2.1) :=
    B.framed.contDiffOn_footLift.continuousOn.comp_continuous hv (B.contract_mem_footRegion ξ)
  have hold : Continuous fun p : P ↦ B.dispSlope (Progress.upTo l 0)
      ((1 - ξ.step 2 p.1.2) • B.coordsOf ξ p) p.1.2 := by
    simp only [B.dispSlope_upTo_zero]
    exact (((B.framed.contDiffOn_footLift.continuousOn_fderiv_of_isOpen
      B.framed.isOpen_footRegion (by simp)).comp_continuous hv
        (B.contract_mem_footRegion ξ)).clm_comp continuous_const).sub hfr
  have ht : Continuous fun q : P × unitInterval ↦ 1 - (q.2 : ℝ) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_snd)
  exact continuous_pushPlane
    (continuous_const.add (ht.smul ((hshift hnew).comp continuous_fst)))
    (continuous_pushPlane
      (continuous_const.add (ht.neg.smul ((hshift hold).comp continuous_fst)))
      ((memberFramingPath B.tangle).continuous.comp
        (((((euclidVectorL (k + (n + 1))).continuous.comp hfoot).prodMk hs).subtype_mk
          fun p ↦ (B.footPoint _ _ (B.contract_mem_footRegion ξ p)).2).comp
            continuous_fst |>.prodMk continuous_snd))
      _) _

/-- **The straightened family of framed tangles.** -/
def straighten : TangSimplex 0 k (n + 1) K l :=
  (B.graph ξ).tangle (B.isPlacedIn_graph ξ) ⟨_, B.continuous_planeAt ξ⟩
    (B.toSubmodule_planeAt_zero ξ) (B.toSubmodule_planeAt_one ξ)

end TangleGeneral.Higher.StraightBowl
