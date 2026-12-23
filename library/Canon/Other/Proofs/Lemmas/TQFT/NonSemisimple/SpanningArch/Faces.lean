import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsFaces
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SpanningArch.Class

/-!
# Spheres crossed by the arch

Where the arch crosses a round sphere in the boundary of a piece, it does so at the two marked
points of `Ŝ₀`, with the colour, sign and vector of these points, and the piece meets the sphere
nowhere else.

## Main results

* `Canon.SpanningArch.Piece.isMarkedEnd_crossing`, `Canon.SpanningArch.Piece.image_inter_sphere`.
-/

noncomputable section

open Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.SpanningArch

open RoundPants (planePoint couponPoint)
open DecoratedSurface (gradingSphere gradingPoint coe_gradingPoint)

/-- The abscissa at which the arch crosses the sphere of radius `k` about `(cx, 0, 0)` at the
first or second point. -/
def crossingAbscissa (cx k : ℝ) (b : Fin 2) : ℝ := cx + (if b = 0 then -1 else 1) * (4 / 5 * k)

theorem gradingPoint_plane (b : Fin 2) :
    ((gradingPoint (![0, 2] b)).proj : EuclideanSpace ℝ (Fin 3)) =
        planePoint ((if b = 0 then -1 else 1) * (4 / 5)) (3 / 5) ∧
      sphereIncl (gradingPoint (![0, 2] b)).proj (gradingPoint (![0, 2] b)).2 =
        planePoint (24 / 25) ((if b = 0 then 1 else -1) * (32 / 25)) := by
  obtain ⟨h1, h2⟩ := RoundPants.gradingPoint_plane (![0, 2] b)
  rw [h1, h2]
  fin_cases b <;> simp [RoundPants.planePoint_inj] <;> norm_num

namespace Crossing

variable {cx k : ℝ} (hC : Crossing cx k)
include hC

theorem crossingAbscissa_spec (b : Fin 2) :
    height (crossingAbscissa cx k b) = 3 / 5 * k ∧
      deriv height (crossingAbscissa cx k b) = (if b = 0 then -1 else 1) * (3 / 4) := by
  fin_cases b
  · have e : crossingAbscissa cx k 0 = cx - 4 / 5 * k := by simp [crossingAbscissa]; ring
    simp only [Fin.zero_eta, e, hC.height_left, hC.slope_left, if_true]
    norm_num
  · have e : crossingAbscissa cx k 1 = cx + 4 / 5 * k := by simp [crossingAbscissa]
    simp only [Fin.mk_one, e, hC.height_right, hC.slope_right, Fin.one_eq_zero_iff]
    norm_num

theorem archPoint_crossingAbscissa (b : Fin 2) :
    archPoint (crossingAbscissa cx k b) = planePoint cx 0 +
      k • ((gradingPoint (![0, 2] b)).proj : EuclideanSpace ℝ (Fin 3)) := by
  rw [(gradingPoint_plane b).1, archPoint, (hC.crossingAbscissa_spec b).1]
  fin_cases b <;> ext i <;> fin_cases i <;>
    simp [planePoint, crossingAbscissa] <;> ring

/-- The band of the arch at a crossing is a positive multiple of the vector of the point times
its sign. -/
theorem planeFraming_crossing (b : Fin 2) :
    planeFraming (archTangent (crossingAbscissa cx k b)) = (25 / (32 * k)) • k •
      (if decide (b = 0) then (1 : ℝ) else -1) •
        sphereIncl (gradingPoint (![0, 2] b)).proj (gradingPoint (![0, 2] b)).2 := by
  have hk := hC.pos.ne'
  rw [(gradingPoint_plane b).2, archTangent, (hC.crossingAbscissa_spec b).2,
    RoundPants.planeFraming_planePoint, RoundPants.smul_planePoint, RoundPants.smul_planePoint,
    RoundPants.smul_planePoint, RoundPants.planePoint_inj]
  fin_cases b <;> simp <;> constructor <;> field_simp <;> ring

theorem inner_archTangent_ne_zero (b : Fin 2) :
    inner ℝ ((gradingPoint (![0, 2] b)).proj : EuclideanSpace ℝ (Fin 3))
      (archTangent (crossingAbscissa cx k b)) ≠ 0 := by
  rw [(gradingPoint_plane b).1, archTangent, (hC.crossingAbscissa_spec b).2]
  fin_cases b <;> simp [PiLp.inner_apply, Fin.sum_univ_three, planePoint] <;> norm_num

end Crossing

namespace Piece

variable {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
  [IsManifold (𝓡 2) ∞ B] [Nonempty B] (P : Piece B) (r : ℕ) [r.AtLeastTwo] {cx k : ℝ}

omit [Nonempty B] in
/-- The differential of a round parametrisation of a sphere in the boundary, read in space. -/
theorem differential_val_round {f : UnitSphere 2 → P.domain.Space}
    (hf : MDifferentiable (𝓡 2) (collarModel 2) f) {c : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ y, P.domain.val (f y) = c + k • (y : EuclideanSpace ℝ (Fin 3))) (y : UnitSphere 2)
    (v : EuclideanSpace ℝ (Fin 2)) :
    differential (collarModel 2) (𝓡 3) P.domain.val (f y)
      (differential (𝓡 2) (collarModel 2) f y v) = k • sphereIncl y v := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 := mfderiv_comp y ((P.domain.contMDiff_val (f y)).mdifferentiableAt (by simp)) (hf y)
  rw [show P.domain.val ∘ f =
    (fun x ↦ c + k • x) ∘ (Subtype.val : UnitSphere 2 → EuclideanSpace ℝ (Fin 3)) from
      funext h] at h1
  have hA : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ c + k • x)
      (k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (y : EuclideanSpace ℝ (Fin 3)) :=
    ((hasFDerivAt_id _).const_smul k).const_add c
  have e := (hA.hasMFDerivAt.comp y
    (f := (Subtype.val : UnitSphere 2 → EuclideanSpace ℝ (Fin 3)))
    ((contMDiff_coe_sphere (m := ∞) (E := EuclideanSpace ℝ (Fin 3)) (n := 2) y).mdifferentiableAt
      (by simp)).hasMFDerivAt).mfderiv
  exact DFunLike.congr_fun (h1.symm.trans e) v

/-- An end of a segment at a crossing is the marked point with its sign, colour and vector. -/
theorem isMarkedEnd_crossing (hC : Crossing cx k) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {face : X → P.domain.Space}
    {p : TangentBundle (𝓡 2) X} (j : Fin 2)
    (hface : P.domain.val (face p.proj) =
      planePoint cx 0 + k • ((gradingPoint (![0, 2] j)).proj : EuclideanSpace ℝ (Fin 3)))
    (hd : ∀ v : EuclideanSpace ℝ (Fin 2), differential (collarModel 2) (𝓡 3) P.domain.val
      (face p.proj) (differential (𝓡 2) (collarModel 2) face p.proj v) =
        k • sphereIncl (gradingPoint (![0, 2] j)).proj v)
    (hp2 : (p.2 : EuclideanSpace ℝ (Fin 2)) = (gradingPoint (![0, 2] j)).2)
    {i : Fin P.numArcs} {b : Fin 2}
    (hx : P.abscissa i ((b : ℕ) : ℝ) = crossingAbscissa cx k j) {pos : Bool}
    (hpos : pos = decide (j = 0)) {col : UnrolledWeightModule r}
    (hcol : col = UnrolledWeightModule.highestWeightModule r 0) :
    IsMarkedEnd (P.graph r) face p pos col i b := by
  subst hpos hcol
  have ht : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
  have hp : (P.band i ((b : ℕ) : ℝ)).proj = face p.proj :=
    P.domain.val_injective ((P.val_band ht).trans
      (((congrArg archPoint hx).trans (hC.archPoint_crossingAbscissa j)).trans hface.symm))
  refine ⟨rfl, hp, ?_, 25 / (32 * k), by have := hC.pos; positivity, ?_⟩
  · rintro ⟨v, hv⟩
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have h1 : (P.right i - P.left i) • archTangent (crossingAbscissa cx k j) =
        k • sphereIncl (gradingPoint (![0, 2] j)).proj v := by
      rw [← hx, ← hd v]
      refine (P.differential_val_velocity ht).symm.trans ?_
      exact (congrArg (fun z ↦ differential (collarModel 2) (𝓡 3) P.domain.val z _) hp).trans
        (congrArg _ hv.symm)
    have hm : k • sphereIncl (gradingPoint (![0, 2] j)).proj v ∈
        (ℝ ∙ ((gradingPoint (![0, 2] j)).proj : EuclideanSpace ℝ (Fin 3)))ᗮ :=
      Submodule.smul_mem _ _
        ((range_mvfderiv_subtypeVal (n := 2) (gradingPoint (![0, 2] j)).proj).le
          (LinearMap.mem_range_self _ v))
    rw [← h1, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right] at hm
    exact hC.inner_archTangent_ne_zero j
      ((mul_eq_zero.1 hm).resolve_left (sub_ne_zero.2 (P.left_lt i).ne'))
  · refine (P.domain.bijective_differential_val (face p.proj)).1 ?_
    refine ((congrArg (fun z ↦ differential (collarModel 2) (𝓡 3) P.domain.val z _) hp).symm.trans
      ((P.differential_val_band ht).trans
        ((congrArg (fun x ↦ planeFraming (archTangent x)) hx).trans
          (hC.planeFraming_crossing j)))).trans ?_
    erw [map_smul, hd, map_smul, hp2]

/-- A piece meets a crossed sphere in the two points alone. -/
theorem image_inter_sphere (hC : Crossing cx k) {f : UnitSphere 2 → P.domain.Space}
    (hf : ∀ y, P.domain.val (f y) = planePoint cx 0 + k • (y : EuclideanSpace ℝ (Fin 3)))
    (hoff : 0 < P.numCoupons →
      ∀ q ∈ Icc (0 : ℝ × ℝ) 1, ‖couponPoint q - planePoint cx 0‖ ≠ k)
    (y : UnitSphere 2) :
    f y ∈ (P.graph r).image ↔ y ∈ (gradingSphere r 0).points := by
  have hp : y ∈ (gradingSphere r 0).points ↔
      y = (gradingPoint 0).proj ∨ y = (gradingPoint 2).proj := by
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨b, rfl⟩ := (BallArc.pointIndex r).surjective i
      have e := congrArg Bundle.TotalSpace.proj (BallArc.gradingSphere_pointIndex r b).1
      fin_cases b
      exacts [Or.inl e, Or.inr e]
    · rintro (rfl | rfl)
      exacts [⟨BallArc.pointIndex r 0,
          congrArg Bundle.TotalSpace.proj (BallArc.gradingSphere_pointIndex r 0).1⟩,
        ⟨BallArc.pointIndex r 1,
          congrArg Bundle.TotalSpace.proj (BallArc.gradingSphere_pointIndex r 1).1⟩]
  rw [hp, P.mem_image r, hf, hC.archFunction_eq_zero_iff]
  refine ⟨fun h ↦ h.resolve_right ?_, Or.inl⟩
  rintro ⟨hc, q, hq, e⟩
  refine hoff hc q hq ?_
  rw [e, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
    abs_of_pos hC.pos]

end Piece

end Canon.SpanningArch

end
