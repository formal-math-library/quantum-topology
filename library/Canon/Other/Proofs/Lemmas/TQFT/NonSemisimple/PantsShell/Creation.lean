import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedDiffeomorph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedReverse
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyParts
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Cylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Picture
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ReversePlanar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.TransportInSpace
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A pair of opposite spheres created in the shell

The shell picture turned over the large sphere and read backwards creates the pair of opposite
spheres: the outer sphere keeps its place, the inner one moves to three times the height.

## Main definitions

* `Canon.PantsShell.turnedLabel`, `Canon.PantsShell.IsCreationPicture`.

## Main results

* `Canon.PantsShell.IsShellPicture.exists_isCreationPicture`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.PantsShell

open RoundPants (slot slots label colour leftCentre rightCentre)
open DecoratedSurface (gradingSphere)
open DecoratedSurface.Relabelling (sumComm)
open Canon.Manifold

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {l : ℤ}

/-- The coupon of the pants turned over, from the two lines to the line of degree zero. -/
abbrev turnedLabel (l : ℤ) (r : ℕ) [r.AtLeastTwo] :
    CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  UnrolledWeightModule.lineFusionLabel r
    (([-l, l].filter (· ≠ 0)).map fun j ↦ if Even r then j else 2 * j)
    (([l + -l].filter (· ≠ 0)).map fun j ↦ if Even r then j else 2 * j)
    (RoundPants.sum_line_indices l (-l) r).symm

/-- The shell between the heights of the large sphere and three times that. -/
def turnedRegion : Set E3 :=
  {y | ‖y‖ ∈ Icc (Real.exp sphereHeight) (Real.exp (3 * sphereHeight))}

theorem turn_mem_turnedRegion {y : E3} : turn y ∈ turnedRegion ↔ y ∈ shellRegion := by
  rcases eq_or_ne y 0 with rfl | hy
  · have h0 : turn (0 : E3) = 0 := turn_eq_zero.2 rfl
    simp [turnedRegion, shellRegion, h0, ← exp_neg_sphereHeight, (Real.exp_pos _).not_ge]
  obtain ⟨u, hu⟩ : ∃ u, Real.exp u = ‖y‖ := ⟨_, Real.exp_log (norm_pos_iff.2 hy)⟩
  simp only [turnedRegion, shellRegion, mem_ofPred_eq, mem_Icc, norm_turn,
    ← exp_sphereHeight, ← exp_neg_sphereHeight, ← hu, ← Real.exp_nat_mul, ← Real.exp_sub,
    Real.exp_le_exp]
  push_cast
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

/-- `E` creates the pair planar in the turned shell by `ι`, with radial collars; its graph is the
turned graph of the shell picture, each arc with its colour and running backwards. -/
structure IsCreationPicture
    (E : DecoratedCobordism (DecoratedSurface.empty r)
      ((gradingSphere r (-l)).disjointUnion (gradingSphere r l)))
    (ι : E.Carrier → E3) : Prop where
  isPlanarIn : E.IsPlanarIn turnedRegion ι
  hasAdaptedCollar : E.HasAdaptedCollar
  outFace_inl : ∀ x, ι (E.bordism.outFace (Sum.inl x)) = toShell (rightCentre + Subtype.val x)
  outFace_inr : ∀ x, ι (E.bordism.outFace (Sum.inr x)) =
    leftShell (3 * sphereHeight) (Subtype.val x)
  outCollar_inl : ∀ x, ∀ᶠ p in nhds (x, 0), ι (E.bordism.outCollar (Sum.inl p.1, p.2)) =
    RadialCollar.radius (1 / 4) 1 (halfLineCoord p.2) •
      toShell (rightCentre + Subtype.val p.1)
  outCollar_inr : ∀ x, ∀ᶠ p in nhds (x, 0), ι (E.bordism.outCollar (Sum.inr p.1, p.2)) =
    RadialCollar.radius (-1 / 4) 1 (halfLineCoord p.2) •
      leftShell (3 * sphereHeight) (Subtype.val p.1)
  image_eq : ι '' E.graph.image = slicePoint '' (turnSlice '' (shellSquare '' Icc 0 1 ∪
    (⋃ i, shellArc (slot l (-l) i) '' Icc 0 1) ∪ shellCap '' Icc 0 1))
  coupons_eq : E.graph.couponsAlong ι =
    {(turnedLabel l r, fun p ↦
      slicePoint (turnSlice (shellSquare (EmbeddedRibbonGraph.turnOver p.1))))}
  strands : ∀ q ∈ E.graph.strandsAlong (𝓡 3) ι univ,
    (∃ i, ∃ t ∈ Icc (0 : ℝ) 1,
      q.2.1.proj = slicePoint (turnSlice (shellArc (slot l (-l) i) t)) ∧
      q.1 = colour l (-l) r (slot l (-l) i) ∧
      -(fderiv ℝ turn (slicePoint (shellArc (slot l (-l) i) t))
        (slicePoint (deriv (shellArc (slot l (-l) i)) t))) ∈ q.2.2) ∨
    ∃ t ∈ Icc (0 : ℝ) 1, q.2.1.proj = slicePoint (turnSlice (shellCap t)) ∧
      q.1 = colour l (-l) r 0 ∧
      -(fderiv ℝ turn (slicePoint (shellCap t)) (slicePoint (deriv shellCap t))) ∈ q.2.2

theorem radius_inv (σ s : ℝ) :
    (RadialCollar.radius σ 1 s)⁻¹ = RadialCollar.radius (-σ) 1 s := by
  rw [RadialCollar.radius, RadialCollar.radius, one_mul, one_mul, ← Real.exp_neg]
  congr 1
  ring

theorem norm_toShell_right (x : UnitSphere 2) :
    ‖toShell (rightCentre + (x : E3))‖ = 2 + √3 := by
  have hn : ‖(x : E3)‖ = 1 := norm_eq_of_mem_sphere x
  have hne : rightCentre + (x : E3) ≠ focus :=
    ne_focus_of_one_le (by simp [hn])
  have h := norm_toShell_sq hne
  have hN : ‖rightCentre + (x : E3) - focus‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using hne
  have hv := norm_sq (x : E3)
  rw [norm_sq (rightCentre + (x : E3) - focus), norm_sq (rightCentre + (x : E3) + focus)] at h
  rw [norm_sq (rightCentre + (x : E3) - focus)] at hN
  simp [focus, hn] at h hN hv
  rw [← sq_eq_sq₀ (norm_nonneg _) two_add_sqrt_three_pos.le]
  refine mul_right_cancel₀ hN ?_
  rw [h]
  linear_combination (6 + 4 * √3) * hv +
    (-(2 + (x : E3) 0 - √3) ^ 2 - (x : E3) 1 ^ 2 - (x : E3) 2 ^ 2 + 8 * (x : E3) 0 + 10 -
      4 * √3) * sqrt_three_sq

theorem turn_toShell_right (x : UnitSphere 2) :
    turn (toShell (rightCentre + (x : E3))) = toShell (rightCentre + (x : E3)) := by
  rw [turn_apply, norm_toShell_right, div_self (pow_ne_zero _ two_add_sqrt_three_pos.ne'),
    one_smul]

/-- Two grading spheres have a point with a projective colour. -/
theorem exists_projective_colour (k l : ℤ) :
    ∃ j, CategoryTheory.Projective
      (((gradingSphere r k).disjointUnion (gradingSphere r l)).colour j) := by
  obtain ⟨i, hi⟩ := List.get_of_mem (DecoratedSurface.zero_two_mem_gradingSlots k).1
  refine ⟨finSumFinEquiv (Sum.inl i), ?_⟩
  have e : ((gradingSphere r k).disjointUnion (gradingSphere r l)).colour
      (finSumFinEquiv (Sum.inl i)) = DecoratedSurface.gradingColour r k 0 :=
    (congrArg (Sum.elim (gradingSphere r k).colour (gradingSphere r l).colour)
      (finSumFinEquiv.symm_apply_apply _)).trans (congrArg (DecoratedSurface.gradingColour r k) hi)
  rw [e]
  have h := UnrolledWeightModule.projective_highestWeightModule_of_mul (r := r) 0
  rwa [Int.cast_zero, zero_mul] at h

theorem isPreconnected_shellRegion : IsPreconnected shellRegion := by
  have : ConnectedSpace (UnitSphere 2) := SpherePlane.connectedSpace
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
  have hH := sphereHeight_pos
  have h : range (cylinderMap (-sphereHeight) sphereHeight) = shellRegion := by
    rw [range_cylinderMap (by
      have : 1 ≤ sphereHeight := by
        rw [sphereHeight, Real.le_log_iff_exp_le two_add_sqrt_three_pos]
        have := Real.exp_one_lt_three
        have h3 : (3 : ℝ) / 2 < √3 := by rw [Real.lt_sqrt] <;> norm_num
        linarith
      linarith), exp_neg_sphereHeight, exp_sphereHeight]
    rfl
  rw [← h]
  exact isPreconnected_range (contMDiff_cylinderMap _ _).continuous

theorem bijective_fderiv_turn {y : E3} (h : y ≠ 0) : Bijective (fderiv ℝ turn y) := by
  exact (LinearMap.equivOfDetNeZero (fderiv ℝ turn y).toLinearMap
    (det_fderiv_turn_neg h).ne).bijective

theorem preservesOrientationAt_turn {y : E3} (h : y ≠ 0) :
    PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) turn y := by
  refine (preservesOrientation_or_neg ?_ _ _).resolve_left (not_preservesOrientationAt_turn h)
  rw [Skein.Closure.differential_eq_fderiv]
  exact bijective_fderiv_turn h

/-- The shell picture read backwards and turned over is a creation picture, of opposite weight. -/
theorem IsShellPicture.exists_isCreationPicture
    {R : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r (-l)))
      (DecoratedSurface.empty r)}
    {ι : R.Carrier → E3} (h : IsShellPicture R ι) :
    ∃ (E : DecoratedCobordism (DecoratedSurface.empty r)
        ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))) (ι' : E.Carrier → E3),
      IsCreationPicture E ι' ∧ E.weight = -R.weight := by
  let R' := R.relabelIn (sumComm (gradingSphere r (-l)) (gradingSphere r l))
  have hp : R'.IsPlanarIn shellRegion ι := h.isPlanarIn.relabelIn _
  have hlabel : ∀ c, R.graph.label c = label l (-l) r := fun c ↦
    congrArg Prod.fst (h.coupons_eq.subset ⟨c, rfl⟩ :
      (R.graph.label c, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) ↦ ι (R.graph.coupon c p)) ∈ _)
  have hb : ∀ c, (turnedLabel l r).bottom = (R'.graph.label c).top := fun c ↦ by
    rw [show R'.graph.label c = _ from hlabel c]
    rfl
  have ht : ∀ c, (turnedLabel l r).top = (R'.graph.label c).bottom := fun c ↦ by
    rw [show R'.graph.label c = _ from hlabel c]
    rfl
  have hconn : PreconnectedSpace R.Carrier := by
    refine ⟨?_⟩
    have hc : Continuous ι := h.isPlanarIn.1.continuous
    rw [← (hc.isClosedEmbedding h.isPlanarIn.2.1).isInducing.isPreconnected_image, image_univ]
    exact h.isPlanarIn.2.2.2.2.1.symm ▸ isPreconnected_shellRegion
  have hproj : ∀ x : R'.Carrier, Disjoint (connectedComponent x) R'.bordism.outBoundary →
      ∃ i, CategoryTheory.Projective (R'.graph.edgeColour i) ∧
        (R'.graph.edge i 0).proj ∈ connectedComponent x := fun x _ ↦ by
    obtain ⟨j, hj⟩ := exists_projective_colour (r := r) l (-l)
    obtain ⟨i, b, e, -, hcol, -⟩ := R.hasGraphEnds_reverse.marked j
    refine ⟨i, ?_, ?_⟩
    · rw [show R'.graph.edgeColour i = _ from hcol]
      exact hj
    · rw [show connectedComponent x = univ from
        @PreconnectedSpace.connectedComponent_eq_univ _ _ hconn x]
      trivial
  let E := R'.reverseWith (fun _ ↦ turnedLabel l r) hb ht hproj
  have h0 : ∀ y ∈ shellRegion, y ≠ 0 := fun y hy e ↦ by
    rw [e, shellRegion, mem_ofPred_eq, norm_zero, mem_Icc, ← exp_neg_sphereHeight] at hy
    exact (Real.exp_pos _).not_ge hy.1
  have himage : turn '' shellRegion = turnedRegion := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨turn y, turn_mem_turnedRegion.1 (by rwa [turn_turn]), turn_turn y⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact turn_mem_turnedRegion.2 hz
  have hs : ∀ y ∈ shellRegion, ContDiffAt ℝ ∞ turn y := fun y hy ↦ contDiffAt_turn (h0 y hy)
  refine ⟨E, turn ∘ ι, ⟨himage ▸ hp.reverseWith_comp hb ht hproj hs injective_turn.injOn
      (fun y hy ↦ (bijective_fderiv_turn (h0 y hy)).1)
      (fun y hy ↦ preservesOrientationAt_turn (h0 y hy))
      (fun y hy h1 h2 ↦ ⟨turn_one y h1, turn_two_pos h2,
        fun w _ ↦ fderiv_turn_planeFraming (h0 y hy) h1 w⟩)
      (fun _ _ ↦ turn_two_nonpos),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact (h.hasAdaptedInCollar.relabelIn _).reverseWith hb ht hproj
  · exact fun x ↦ (congrArg turn (h.inFace_right x)).trans (turn_toShell_right x)
  · intro x
    refine (congrArg turn (h.inFace_left x)).trans ?_
    rw [← leftShell_neg_sphereHeight, turn_leftShell _ (norm_eq_of_mem_sphere x)]
    congr 1
    ring
  · intro x
    filter_upwards [h.inCollar_right x] with p hp
    refine (congrArg turn hp).trans ((turn_smul (RadialCollar.radius_pos one_pos _).ne' _).trans ?_)
    refine (congrArg ((RadialCollar.radius (-1 / 4) 1 (halfLineCoord p.2))⁻¹ • ·)
      (turn_toShell_right p.1)).trans ?_
    rw [radius_inv]
    norm_num
  · intro x
    filter_upwards [h.inCollar_left x] with p hp
    refine (congrArg turn hp).trans ?_
    rw [turn_smul (RadialCollar.radius_pos one_pos _).ne', ← leftShell_neg_sphereHeight,
      turn_leftShell _ (norm_eq_of_mem_sphere p.1), radius_inv]
    congr 1
    · norm_num
    · congr 1
      ring
  · refine (congrArg (turn ∘ ι '' ·) (EmbeddedRibbonGraph.image_reverseWith _ hb ht)).trans ?_
    refine (image_comp turn ι _).trans ((congrArg (turn '' ·) h.image_eq).trans ?_)
    rw [image_image, image_image]
    exact image_congr fun q _ ↦ turn_slicePoint q
  · ext ⟨L, f⟩
    have hc : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
        ι (R.graph.coupon c p) = slicePoint (shellSquare p) := fun c p hp' ↦
      congrFun (congrArg Prod.snd (h.coupons_eq.subset ⟨c, rfl⟩ :
        (R.graph.label c, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) ↦
          ι (R.graph.coupon c p)) ∈ _)) ⟨p, hp'⟩
    constructor
    · rintro ⟨c, e⟩
      rw [← e]
      refine Prod.ext rfl (funext fun p ↦ ?_)
      show turn (ι (R.graph.coupon c (EmbeddedRibbonGraph.turnOver p.1))) = _
      rw [hc c _ (EmbeddedRibbonGraph.mapsTo_turnOver p.2), turn_slicePoint]
    · rintro e
      obtain ⟨c, -⟩ : (label l (-l) r, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) ↦
          slicePoint (shellSquare p.1)) ∈ R.graph.couponsAlong ι := h.coupons_eq.superset rfl
      rw [mem_singleton_iff] at e
      refine ⟨c, ?_⟩
      rw [e]
      refine Prod.ext rfl (funext fun p ↦ ?_)
      show turn (ι (R.graph.coupon c (EmbeddedRibbonGraph.turnOver p.1))) = _
      rw [hc c _ (EmbeddedRibbonGraph.mapsTo_turnOver p.2), turn_slicePoint]
  · intro q hq
    obtain ⟨q₀, hq₀, hc, hpr, hray⟩ :=
      DecoratedCobordism.exists_strand_reverseWith_comp hb ht hproj hp hs hq
    rcases h.strands q₀ hq₀ with ⟨j, s, hs, hproj', hcol, hv⟩ | ⟨s, hs, hproj', hcol, hv⟩
    · refine Or.inl ⟨j, s, hs, hpr.trans ((congrArg turn hproj').trans (turn_slicePoint _)),
        hc.trans hcol, ?_⟩
      have := hray _ hv
      rwa [hproj'] at this
    · refine Or.inr ⟨s, hs, hpr.trans ((congrArg turn hproj').trans (turn_slicePoint _)),
        hc.trans hcol, ?_⟩
      have := hray _ hv
      rwa [hproj'] at this

end Canon.PantsShell

end
