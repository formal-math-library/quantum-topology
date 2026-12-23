import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CollarAvoiding
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Colours
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.CylinderDrawing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.HoleBall
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Space
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitArcs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.TransportInSpace

/-!
# Pants with a ball in the right hole in space

Round pants glued to the cylinder of a sphere in the left hole and to a ball in the right one lie
planar in space as the ball of radius four without one ball of radius `1/4`. The move of the
nesting carries this region to where the move of the cylinder carries the shell, and there short
collars of the two cobordisms coincide.

## Main definitions

* `Canon.RoundPants.unitRegion`

## Main results

* `Canon.RoundPants.exists_unitSpace`
* `Canon.RoundPants.rightMove_shellMap`, `Canon.RoundPants.rightMove_halfCollar`
* `Canon.RoundPants.nontrivial_unitStrandColour`
-/

noncomputable section

open Set Metric Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open DecoratedSurface (gradingSphere Relabelling)
open DecoratedCobordism
open Skein (RibbonPicture SpacePicture)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The ball of radius four without the ball of radius `1/4` about `(-2, 0, 0)`. -/
def unitRegion : RoundRegion where
  numHoles := 1
  centre := 0
  radius := 4
  holeCentre _ := planePoint (-2) 0
  holeRadius _ := 1 / 4
  radius_pos := by norm_num
  holeRadius_pos _ := by norm_num
  inside _ := by
    rw [dist_zero_right, norm_planePoint_zero]
    norm_num
  apart i j h := absurd (Subsingleton.elim i j) h

theorem closed_unitRegion :
    unitRegion.closed = closedBall 0 4 \ ball (planePoint (-2) 0) (1 / 4) := by
  ext v
  simp [RoundRegion.closed, unitRegion]

/-- The pants with the shell in the left hole and the ball in the right one fill the region. -/
theorem unit_union : shellSet (-2) ∪ closedBall (planePoint 2 0) 1 ∪ region = unitRegion.closed :=
    by
  rw [closed_unitRegion]
  have h22 : ‖planePoint (-2) 0 - planePoint 2 0‖ = 4 := by
    rw [planePoint_zero_sub, norm_planePoint_zero]
    norm_num
  have hc : ∀ x : ℝ, |x| ≤ 2 → ∀ v : E3, ‖v - planePoint x 0‖ ≤ 1 → ‖v‖ ≤ 4 := fun x hx v h ↦ by
    have := norm_le_insert' v (planePoint x 0)
    rw [norm_planePoint_zero] at this
    linarith
  have hp : ∀ x : ℝ, planePoint x 0 = !₂[x, 0, 0] := fun _ ↦ rfl
  ext v
  have h3 : 4 ≤ ‖v - planePoint (-2) 0‖ + ‖v - planePoint 2 0‖ := h22 ▸
    (norm_sub_le_norm_sub_add_norm_sub _ v _).trans_eq (by rw [norm_sub_rev (planePoint (-2) 0) v])
  simp only [shellSet, mem_union, mem_ofPred_eq, mem_Icc, mem_sdiff, mem_closedBall,
    dist_eq_norm, sub_zero, mem_ball, not_or, not_lt, hp, leftCentre, rightCentre] at h3 hc ⊢
  constructor
  · rintro ((⟨h1, h2⟩ | h) | ⟨h1, h2, h3'⟩)
    · exact ⟨hc (-2) (by norm_num) v h2, h1⟩
    · exact ⟨hc 2 (by norm_num) v h, by linarith⟩
    · exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    by_cases hl : ‖v - planePoint (-2) 0‖ ≤ 1
    · exact .inl (.inl ⟨h2, hl⟩)
    by_cases hr : ‖v - planePoint 2 0‖ ≤ 1
    · exact .inl (.inr hr)
    exact .inr ⟨h1, (not_le.1 hl).le, (not_le.1 hr).le⟩

variable (r : ℕ) [r.AtLeastTwo]

/-- Pants glued to the cylinder of a sphere and a ball in space, the target of any equal degree. -/
theorem exists_unitSpace {l n : ℤ} (hn : n = l + 0) :
    ∃ (M : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r 0))
        (gradingSphere r n))
      (X : DecoratedCobordism (DecoratedSurface.empty r) (gradingSphere r 0))
      (R : DecoratedCobordism ((gradingSphere r l).disjointUnion (DecoratedSurface.empty r))
        (gradingSphere r n)) (ι : R.Carrier → EuclideanSpace ℝ (Fin 3)),
      M.IsPants l 0 ∧ X.IsUnitBall ∧
      IsComposite ((gradingSphere r l).identityCylinder.disjointSum X) M R ∧
      R.IsPlanarIn unitRegion.closed ι ∧ R.weight = 0 ∧
      R.HasAdaptedCollar ∧ R.HasAdaptedInCollar ∧
      ((RibbonPicture.ofGraph R.graph).map ι : SpacePicture _ _) = unitPicture r l ∧
      (∀ y z, ι (R.bordism.inCollar (Sum.inl y, z)) =
        shellMap (-2) ((gradingSphere r l).identityBordism.inCollar (y, z))) ∧
      ∀ p, ι (R.bordism.outCollar p) = RadialCollar.halfCollar 0 (-1 / 4) 4 p := by
  subst hn
  obtain ⟨X, j, hX, hB, hpicX⟩ := exists_isHolePiece_holeBall r
  obtain ⟨R, ι, hR, hP, hw, ho, hi, hpic, hl, -, hout⟩ := exists_nested
    (isHolePiece_shell (r := r) l (-2)) hB (by
      rw [unit_union]
      exact unitRegion.isSimplyConnected_lowerHalf (by simp [unitRegion])
        fun i ↦ by simp [unitRegion])
  rw [unit_union] at hP
  refine ⟨cobordism l 0 r, X, R, ι, isPants_cobordism l 0 r, hX, hR, hP, hw, ho, hi, ?_,
    fun y z ↦ hl y z, hout⟩
  rw [hpic, hpicX]
  rfl

/-- A graph with the picture of the pants with the ball has strands coloured by nonzero modules. -/
theorem nontrivial_unitStrandColour {l : ℤ} {M : Type*} [TopologicalSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M}
    {ι : M → EuclideanSpace ℝ (Fin 3)}
    (h : ((RibbonPicture.ofGraph G).map ι : SpacePicture _ _) = unitPicture r l)
    (e : G.Strand) : Nontrivial (G.strandColour e).obj := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ G.domain e := by
    rcases e with i | i
    exacts [⟨0, mem_univ _⟩, ⟨0, left_mem_Icc.2 zero_le_one⟩]
  rcases (mem_ribbons_unitPicture l r).1
    ((congrArg RibbonPicture.ribbons h).subset ⟨_, ⟨e, t, ht, 1, one_pos, rfl⟩, rfl⟩) with
    ⟨q, u, -, a, -, hq⟩ | ⟨u, -, a, -, hq⟩
  · rw [show G.strandColour e = bandColour false l 0 0 r q.1.1 from
      (Prod.ext_iff.1 (Prod.ext_iff.1 hq).2).2]
    exact nontrivial_bandColour false l 0 0 r q.1.1
  · rw [show G.strandColour e = DecoratedSurface.gradingColour r 0 0 from
      (Prod.ext_iff.1 (Prod.ext_iff.1 hq).2).2]
    exact inferInstanceAs (Nontrivial (Fin r → ℂ))

private theorem norm_radial {ρ : ℝ} (hρ : 0 ≤ ρ) (y : UnitSphere 2) : ‖ρ • (y : E3)‖ = ρ := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ]

/-- About the inner sphere the moved shell of the left hole is the moved cylinder. -/
theorem rightMove_shellMap (y : UnitSphere 2) {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) ≤ 1 / 20) :
    rightMove (shellMap (-2) (y, t)) = cylinderMove (shellMap 0 (y, t)) := by
  set ρ := shellRadius t with hρ
  have h0 : 1 / 4 ≤ ρ := (shellRadius_mem t.2).1
  have h1 : ρ ≤ 51 / 200 := by
    have e : ρ = Real.exp ((t : ℝ) / 16) / 4 := by
      rw [hρ, shellRadius, shellLog, step_of_le (by linarith), sub_zero, one_mul, zero_mul,
        add_zero, Real.exp_sub, Real.exp_log (by norm_num)]
    rw [e]
    have := Real.exp_bound_div_one_sub_of_interval (x := (t : ℝ) / 16)
      (div_nonneg t.2.1 (by norm_num)) (by linarith)
    have h2 : 1 / (1 - (t : ℝ) / 16) ≤ 51 / 50 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hn : ‖ρ • (y : E3)‖ = ρ := norm_radial (by linarith) y
  have hm := rightMove_centre_add 0 (w := ρ • (y : E3)) (hn.trans_le (by linarith))
  rw [hn, nestScale_of_le (by nlinarith)] at hm
  show rightMove (planePoint (rightCentres 0) 0 + ρ • (y : E3)) =
    cylinderMove (planePoint 0 0 + ρ • (y : E3))
  rw [hm, show planePoint (0 : ℝ) 0 = 0 by ext i; fin_cases i <;> simp [planePoint], zero_add,
    cylinderMove_apply, hn, cylinderStretch_of_le (by nlinarith), smul_smul,
    cylinderSlide_of_norm_le (by rw [norm_radial (by linarith)]; linarith), add_comm]
  rfl

/-- About the large sphere the moved collar of the pants is that of the moved cylinder. -/
theorem rightMove_halfCollar (l : ℤ) (y : UnitSphere 2) {z : EuclideanHalfSpace 1}
    (hz : halfLineCoord z ≤ 1 / 20) :
    rightMove (RadialCollar.halfCollar 0 (-1 / 4) 4 (y, z)) =
      cylinderMove (shellMap 0 ((gradingSphere r l).identityBordism.outCollar (y, z))) := by
  set u := halfLineCoord z
  have hu := halfLineCoord_nonneg z
  have hc : collarProfile u = u := collarProfile_of_le (by linarith)
  set ρ := Real.exp (-u / 16) with hρ
  have h1 : ρ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h0 : 319 / 320 ≤ ρ := by linarith [Real.add_one_le_exp (-u / 16)]
  have eL : RadialCollar.halfCollar 0 (-1 / 4) 4 (y, z) = (4 * ρ) • (y : E3) := by
    show (0 : E3) + RadialCollar.radius (-1 / 4) 4 u • (y : E3) = _
    rw [zero_add, RadialCollar.radius, hc, hρ]
    ring_nf
  have eR : shellMap 0 ((gradingSphere r l).identityBordism.outCollar (y, z)) = ρ • (y : E3) := by
    show planePoint 0 0 + shellRadius (1 - collarProfile u) • (y : E3) = _
    rw [show planePoint (0 : ℝ) 0 = 0 by ext i; fin_cases i <;> simp [planePoint], zero_add,
      hc, shellRadius, shellLog, step_of_ge (by linarith), hρ]
    congr 2
    ring
  rw [eL, eR, rightMove_of_far (by rw [norm_radial (by linarith)]; linarith),
    norm_radial (by linarith), outerScale_of_ge (by nlinarith), cylinderMove_apply,
    norm_radial (by linarith), cylinderStretch_of_ge (by nlinarith), smul_smul, smul_smul,
    cylinderSlide_of_far (by rw [norm_radial (by linarith)]; linarith)]
  congr 1
  ring

/-- The move of the nesting takes the region to where the move of the cylinder takes the shell. -/
theorem image_rightMove_unitRegion :
    rightMove '' unitRegion.closed = cylinderMove '' shellSet 0 := by
  have hs : shellSet 0 = {v : E3 | ‖v‖ ∈ Icc (1 / 4 : ℝ) 1} := by
    ext v
    simp [shellSet, show planePoint (0 : ℝ) 0 = 0 by ext i; fin_cases i <;> simp [planePoint]]
  have hball : ∀ i, rightMove '' ball (planePoint (rightCentres i) 0) (1 / 4) =
      ball (nestCentre i) (1 / 8) := fun i ↦ by
    have e : rightMove '' ball (planePoint (rightCentres i) 0) (1 / 4) =
        (fun v ↦ nestCentre i + (1 / 2 : ℝ) • (v - planePoint (rightCentres i) 0)) ''
          ball (planePoint (rightCentres i) 0) (1 / 4) := image_congr fun v hv ↦ by
      rw [mem_ball, dist_eq_norm] at hv
      have h := rightMove_centre_add i (w := v - planePoint (rightCentres i) 0) (by linarith)
      rwa [add_sub_cancel, nestScale_of_le (by nlinarith [norm_nonneg (v - planePoint
        (rightCentres i) 0)])] at h
    rw [e]
    ext w
    simp only [mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_ball, dist_eq_norm] at hv
      rw [add_sub_cancel_left, norm_smul]
      norm_num
      linarith
    · exact fun hw ↦ ⟨planePoint (rightCentres i) 0 + (2 : ℝ) • (w - nestCentre i),
        by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]; norm_num; linarith,
        by simp [smul_smul]⟩
  have hbig : rightMove '' closedBall (0 : E3) 4 = closedBall 0 5 := by
    have h4 : ⋃ i, ball (planePoint (rightCentres i) 0) (1 / 4) ⊆ closedBall (0 : E3) 4 :=
      iUnion_subset fun i ↦ ball_subset_closedBall.trans (closedBall_subset_closedBall' (by
        rw [dist_zero_right, norm_planePoint_zero]
        fin_cases i <;> norm_num [rightCentres]))
    have h5 : ⋃ i, ball (nestCentre i) (1 / 8) ⊆ closedBall (0 : E3) 5 :=
      iUnion_subset fun i ↦ ball_subset_closedBall.trans (closedBall_subset_closedBall' (by
        rw [dist_zero_right]
        linarith [norm_nestCentre_le i]))
    rw [← sdiff_union_of_subset h4, image_union, image_rightMove, image_iUnion]
    simp only [hball]
    exact sdiff_union_of_subset h5
  rw [closed_unitRegion, image_sdiff (f := ⇑rightMove) rightMove.injective, hbig, hs,
    image_cylinderMove,
    show planePoint (-2) 0 = planePoint (rightCentres 0) 0 by simp [rightCentres], hball]
  rfl

end Canon.RoundPants

end
