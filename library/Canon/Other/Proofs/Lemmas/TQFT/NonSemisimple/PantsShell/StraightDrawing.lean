import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRowPicture
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.CylinderPlanar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Evaluation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.SnakeChart
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.LinearAlgebra.Lagrange

/-!
# The lanes of a sphere in the cube across the snake

The arcs of a cylinder of a grading sphere are, in the cube across the snake, vertical over the
places of the lanes, downwards at a positive point, and framed to the left with a width that does
not depend on the height.

## Main results

* `Canon.PantsShell.mem_ribbons_cylinderMap`: the picture of a cylinder in lanes.
* `Canon.PantsShell.leftShell_snakePlace`, `Canon.PantsShell.exists_width_laneStrand`.
* `Canon.PantsShell.exists_straightDrawing`: the cylinder between the heights of the snake is, in
  a column of the cube, the image of a drawing of the identity with straight rows below and
  above.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.PantsShell

open RoundPants (leftCentre)
open DecoratedSurface (gradingSphere gradingPoint gradingSlots)
open Skein.RibbonExamples (framedPoint)
open Skein.RibbonLevel (lineFraming)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {a b : ℝ} {r : ℕ} [r.AtLeastTwo] {k : ℤ}

/-- The ribbons of a cylinder in the shell are its lanes at the heights between the two. -/
theorem mem_ribbons_cylinderMap (hab : a + 1 / 16 ≤ b)
    {d : Skein.RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3} :
    d ∈ ((Skein.RibbonPicture.ofGraph (gradingSphere r k).identityCylinder.graph).map
        fun q : (gradingSphere r k).identityCylinder.Carrier ↦ cylinderMap a b q :
          Skein.SpacePicture (UnrolledWeightModule r)
            (CouponColour (UnrolledWeightModule r))).ribbons ↔
      ∃ i, ∃ w ∈ Icc a b,
        d.framed = (laneStrand k i w).2.1 ∧ d.colour = (laneStrand k i w).1 ∧
        d.direction.proj = d.framed.proj ∧ (d.direction.2 : E3) ∈ (laneStrand k i w).2.2 := by
  set G := Skein.RibbonPicture.ofGraph (gradingSphere r k).identityCylinder.graph
  rw [show G = G.restrict univ by simp [Skein.RibbonPicture.restrict],
    EmbeddedRibbonGraph.ribbons_map_restrict_ofGraph, strandsAlong_cylinderMap hab]
  constructor
  · rintro ⟨_, ⟨i, w, hw, rfl⟩, hf, hc, hp, hv⟩
    exact ⟨i, w, hw, hf, hc, hp.trans (congrArg _ hf).symm, hv⟩
  · rintro ⟨i, w, hw, hf, hc, hp, hv⟩
    exact ⟨_, ⟨i, w, hw, rfl⟩, hf, hc, hp.trans (congrArg _ hf), hv⟩

/-- A cylinder of a sphere has no coupons. -/
theorem coupons_cylinderMap :
    ((Skein.RibbonPicture.ofGraph (gradingSphere r k).identityCylinder.graph).map
      fun q : (gradingSphere r k).identityCylinder.Carrier ↦ cylinderMap a b q :
        Skein.SpacePicture (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r))).coupons = ∅ :=
  image_eq_empty.2 (range_eq_empty_iff.2 ⟨Fin.elim0⟩)

/-- The points of the middle line of the cube are on the lanes. -/
theorem snakeChart_line (x y : ℝ) :
    snakeChart !₂[x, y, 0] = slicePoint (planePos (4 - 4 * x) (snakeHeight y)) := by
  rw [planePos, ← chart_slice, snakeChart, snakeCoords]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The marked point of a slot lies at a height on the lane over the place of the slot. -/
theorem leftShell_snakePlace (j : Fin 3) (y : ℝ) :
    leftShell (snakeHeight y) (gradingPoint j).proj.1 = snakeChart !₂[snakePlace j, y, 0] := by
  set c : ℂ := ![-4 / 5 + 3 / 5 * Complex.I, Complex.I, 4 / 5 + 3 / 5 * Complex.I] j with hc
  have hp : (gradingPoint j).proj.1 = slicePoint c := by
    rw [DecoratedSurface.coe_gradingPoint]
    ext i
    fin_cases j <;> fin_cases i <;> simp [c]
  have hn : ‖c‖ = 1 := by rw [← norm_slicePoint, ← hp, norm_eq_of_mem_sphere]
  rw [snakeChart_line, hp, leftShell_slicePoint _ hn, ← map_smul, Complex.real_smul,
    Real.exp_add, planePos, Complex.ofReal_mul, mul_assoc]
  congr 2
  rw [exp_sphereHeight, toShellSlice, laneDirection, mul_div_assoc']
  rw [div_eq_div_iff (sub_ne_zero.2 (left_ne hn).symm) (one_sub_mul_I_ne_zero _)]
  have hs := sqrt_three_sq
  have h3 : √(3 : ℝ) ^ 3 = 3 * √3 := by rw [pow_succ, hs]
  apply Complex.ext <;> fin_cases j <;> simp [c, snakePlace] <;> ring_nf <;> simp [hs, h3] <;> ring

/-- At a height the chart carries the vertical direction to a positive multiple of the radial
one. -/
theorem fderiv_snakeChart_vertical (x y : ℝ) :
    fderiv ℝ snakeChart !₂[x, y, 0] (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      deriv snakeHeight y • snakeChart !₂[x, y, 0] := by
  have hc : HasDerivAt (fun t : ℝ ↦ (!₂[x, t, 0] : E3))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) y := by
    have h := ((hasDerivAt_id' y).smul_const
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add
      (!₂[x, 0, 0] : E3)
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (.of_forall fun t ↦ by ext i; fin_cases i <;> simp)
  have hs := slicePoint.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_planePos
    (hasDerivAt_const y (4 - 4 * x)) (contDiff_snakeHeight.differentiable (by simp) y).hasDerivAt)
  have hd : DifferentiableAt ℝ snakeChart !₂[x, y, 0] :=
    (contDiff_chart.comp contDiff_snakeCoords).differentiable (by simp) _
  have h := (hd.hasFDerivAt.comp_hasDerivAt y hc).unique
    (hs.congr_of_eventuallyEq (f₁ := snakeChart ∘ fun t : ℝ ↦ (!₂[x, t, 0] : E3))
      (.of_forall fun t ↦ snakeChart_line x t))
  refine h.trans ?_
  rw [snakeChart_line, ← map_smul]
  simp [Complex.real_smul]

/-- The chart carries the direction to the right to a turned lane direction. -/
theorem fderiv_snakeChart_right (x y : ℝ) :
    fderiv ℝ snakeChart !₂[x, y, 0] (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      slicePoint (((-8 / (1 + (4 - 4 * x) ^ 2) : ℝ) : ℂ) * Complex.I *
        planePos (4 - 4 * x) (snakeHeight y)) := by
  have hc : HasDerivAt (fun t : ℝ ↦ (!₂[t, y, 0] : E3))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) x := by
    have h := ((hasDerivAt_id' x).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add
      (!₂[0, y, 0] : E3)
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (.of_forall fun t ↦ by ext i; fin_cases i <;> simp)
  have hs := slicePoint.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_planePos
    (((hasDerivAt_id' x).const_mul 4).const_sub 4) (hasDerivAt_const x (snakeHeight y)))
  have hd : DifferentiableAt ℝ snakeChart !₂[x, y, 0] :=
    (contDiff_chart.comp contDiff_snakeCoords).differentiable (by simp) _
  have h := (hd.hasFDerivAt.comp_hasDerivAt x hc).unique
    (hs.congr_of_eventuallyEq (f₁ := snakeChart ∘ fun t : ℝ ↦ (!₂[t, y, 0] : E3))
      (.of_forall fun t ↦ snakeChart_line t y))
  refine h.trans (congrArg slicePoint ?_)
  push_cast
  ring

/-- The framing of a marked point is carried from a vector to the right of the middle line, of
a length that does not depend on the height. -/
private theorem exists_width : ∃ μ : Fin 3 → ℝ, (∀ j, 0 < μ j) ∧ ∀ j y,
    fderiv ℝ snakeChart !₂[snakePlace j, y, 0]
        (μ j • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      differential (𝓡 2) (𝓡 3) (fun p : UnitSphere 2 ↦ leftShell (snakeHeight y) p)
        (gradingPoint j).proj (gradingPoint j).2 := by
  choose c v hc _ hv hp hvec using exists_gradingPoint_plane
  choose κ hκ hmob using fun j ↦ exists_mobius_deriv (hc j)
  refine ⟨fun j ↦ v j * κ j * (1 + (4 - 4 * snakePlace j) ^ 2) / 8,
    fun j ↦ div_pos (mul_pos (mul_pos (hv j) (hκ j)) (by positivity)) (by norm_num),
    fun j y ↦ ?_⟩
  set u := 4 - 4 * snakePlace j
  set E := Real.exp (snakeHeight y + sphereHeight)
  have hE : (E : ℂ) * toShellSlice (-2 + c j) = planePos u (snakeHeight y) := by
    refine slicePoint_injective (((congrArg slicePoint Complex.real_smul).symm.trans
      ((slicePoint.map_smul E _).trans ?_)).trans (snakeChart_line (snakePlace j) y))
    rw [← leftShell_slicePoint _ (hc j), ← hp, leftShell_snakePlace]
  refine Eq.trans ?_ (differential_leftShell _ _ _).symm
  rw [map_smul, fderiv_snakeChart_right, hvec, map_smul,
    show leftCentre + ((gradingPoint j).proj : E3) = slicePoint (-2 + c j) by
      rw [hp]; ext i; fin_cases i <;> simp [leftCentre_eq],
    fderiv_toShell_slicePoint (left_ne (hc j)), ← map_smul, ← map_smul, ← map_smul]
  congr 1
  simp only [Complex.real_smul]
  rw [show -(Complex.I * c j) = -Complex.I * c j by ring, mul_left_comm _ (-Complex.I), hmob,
    ← hE]
  simp only [E]
  generalize 4 - 4 * snakePlace j = v'
  have hu : (1 : ℂ) + (v' : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + v' ^ 2).ne'
  push_cast
  field_simp

/-- **The lanes in the cube**: at a height they are the images of vectors of the middle line,
downwards at a positive point, of the colour of its slot and framed to the left with a width that
does not depend on the height. -/
theorem exists_width_laneStrand : ∃ μ : Fin 3 → ℝ, (∀ j, 0 < μ j) ∧
    ∀ (k : ℤ) (r : ℕ) [r.AtLeastTwo] (i : Fin (gradingSphere r k).numPoints) (y : ℝ),
      let z : E3 := !₂[snakePlace ((gradingSlots k).get i), y, 0]
      (laneStrand k i (snakeHeight y)).2.1 = tangentMap (𝓡 3) (𝓡 3) snakeChart (framedPoint z
          (μ ((gradingSlots k).get i) • lineFraming (!(gradingSphere r k).sign i))) ∧
        (laneStrand k i (snakeHeight y)).2.2 = (fun c : ℝ ↦ c • fderiv ℝ snakeChart z
          ((if (gradingSphere r k).sign i then -1 else 1 : ℝ) •
            EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) '' Ioi 0 := by
  obtain ⟨μ, hμ, h⟩ := exists_width
  refine ⟨μ, hμ, fun k r _ i y ↦ ⟨?_, ?_⟩⟩
  · refine Bundle.TotalSpace.ext (leftShell_snakePlace _ y) (heq_of_eq ?_)
    show differential (𝓡 2) (𝓡 3) (fun p : UnitSphere 2 ↦ leftShell (snakeHeight y) p)
        (gradingPoint ((gradingSlots k).get i)).proj
        ((if (gradingSphere r k).sign i then (1 : ℝ) else -1) •
          (gradingPoint ((gradingSlots k).get i)).2) =
      (mfderiv (𝓡 3) (𝓡 3) snakeChart !₂[snakePlace ((gradingSlots k).get i), y, 0]
        (μ ((gradingSlots k).get i) • lineFraming (!(gradingSphere r k).sign i)) : E3)
    refine ((ContinuousLinearMap.map_smul _ _ _).trans
      (congrArg (_ • ·) (h _ y).symm)).trans ?_
    rw [mfderiv_eq_fderiv, lineFraming]
    cases (gradingSphere r k).sign i <;> simp
    · exact ((fderiv ℝ snakeChart _).map_neg _).trans
        (congrArg Neg.neg ((fderiv ℝ snakeChart _).map_smul _ _)) |>.symm
    · exact ((fderiv ℝ snakeChart _).map_smul _ _).symm
  · simp only [laneStrand, map_smul, fderiv_snakeChart_vertical]
    rw [show leftShell (snakeHeight y) (Subtype.val ((gradingSphere r k).point i).proj) =
      snakeChart !₂[snakePlace ((gradingSlots k).get i), y, 0] from leftShell_snakePlace _ y]
    refine (image_smul_smul_Ioi _ (deriv_snakeHeight_pos y)).symm.trans ?_
    exact image_congr fun c _ ↦ congrArg (c • ·) (smul_comm _ _ _)

/-! ### The straight drawing -/

section Scaled

open Skein

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A picture with the framing at every point multiplied by a function of the point. -/
private def scaleFraming (g : E3 → ℝ) (P : SpacePicture κ Coupon) : SpacePicture κ Coupon :=
  ((fun d ↦ (framedPoint d.framed.proj (g d.framed.proj • (d.framed.2 : E3)), d.direction,
    d.colour)) '' P.ribbons, P.coupons)

/-- Multiplied framings commute with cutting out a region. -/
private theorem restrict_scaleFraming (g : E3 → ℝ) (P : SpacePicture κ Coupon) (U : Set E3) :
    (scaleFraming g P).restrict U = scaleFraming g (P.restrict U) := by
  refine Prod.ext (Set.ext fun d ↦ ⟨?_, ?_⟩) rfl
  · rintro ⟨⟨e, he, rfl⟩, hU⟩
    exact ⟨e, ⟨he, hU⟩, rfl⟩
  · rintro ⟨e, ⟨he, hU⟩, rfl⟩
    exact ⟨⟨e, he, rfl⟩, hU⟩

/-- A coordinate of a multiplied vector. -/
private theorem coord_smul (i : Fin 3) (c : ℝ) (v : TangentBundle (𝓡 3) E3) :
    coord i (framedPoint v.proj (c • (v.2 : E3))) = c * coord i v := by
  simp only [coord, framedPoint]
  exact (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).map_smul c _

/-- A straight row framed with other lengths is a straight row. -/
private theorem isStraightRow_scaleFraming {P : SpacePicture κ Coupon} {s : List (TangleEnd κ)}
    {x : Fin s.length → ℝ} {a b : ℝ} (h : IsStraightRow P s x a b) {g : E3 → ℝ}
    (hg : ∀ j, ∀ z : E3, z 0 = x j → 0 < g z) :
    IsStraightRow (scaleFraming g P) s x a b where
  strictMono := h.strictMono
  abs_lt := h.abs_lt
  coupons := h.coupons
  covered j y hy := by
    obtain ⟨d, hd, he⟩ := h.covered j y hy
    exact ⟨_, ⟨d, hd, rfl⟩, he⟩
  straight := by
    rintro _ ⟨d, hd, rfl⟩ hm
    obtain ⟨j, h0, h2, hf, he, hd0, hd2⟩ := h.straight d hd hm
    refine ⟨j, h0, h2, ⟨?_, ?_⟩, he, hd0, hd2⟩
    · exact (coord_smul 2 _ d.framed).trans (by rw [hf.1, mul_zero])
    · refine (mul_pos (hg j _ h0) hf.2).trans_eq ?_
      show _ = coord 0 d.direction * coord 1 (framedPoint d.framed.proj _) -
        coord 1 d.direction * coord 0 (framedPoint d.framed.proj _)
      erw [coord_smul, coord_smul]
      ring

/-- A picture of arcs framed with other lengths is one. -/
private theorem isOfArcs_scaleFraming {P : SpacePicture κ Coupon} (h : P.IsOfArcs) {g : E3 → ℝ}
    (hg : ContDiff ℝ ∞ g) : (scaleFraming g P).IsOfArcs := by
  obtain ⟨n, b, x, hb, hone, hP⟩ := h
  refine ⟨n, fun i t ↦ framedPoint (b i t).proj (g (b i t).proj • ((b i t).2 : E3)), x,
    fun i ↦ ?_, fun i j s hs t ht e ↦ ?_, ?_⟩
  · have h₀ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E3 × E3) ∞
        (fun t ↦ ((b i t).proj, ((b i t).2 : E3))) (Icc 0 1) :=
      (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓡 3) (n := ∞)).comp_contMDiffOn (hb i)
    have h' := contMDiffOn_iff_contDiffOn.1 h₀
    exact
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp_contMDiffOn
      (contMDiffOn_iff_contDiffOn.2 (h'.fst.prodMk ((hg.comp_contDiffOn h'.fst).smul h'.snd)) :
        ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E3 × E3) ∞
          (fun t ↦ ((b i t).proj, g (b i t).proj • ((b i t).2 : E3))) (Icc 0 1))
  · show framedPoint _ _ = framedPoint _ _
    rw [hone i j s hs t ht e]
  · show _ '' P.ribbons = _
    rw [hP, image_iUnion]
    refine iUnion_congr fun i ↦ Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨t, ht, c, hc, rfl⟩, rfl⟩
      exact ⟨t, ht, c, hc, rfl⟩
    · rintro _ ⟨t, ht, c, hc, rfl⟩
      exact ⟨_, ⟨t, ht, c, hc, rfl⟩, rfl⟩

/-- In the cube straight segments framed with other lengths draw the identity of the row. -/
private theorem isDrawing_scaleFraming {s : List (TangleEnd κ)} {x : Fin s.length → ℝ}
    (hx : StrictMono x) (hlt : ∀ j, |x j| < 1) {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ j, ∀ z : E3, z 0 = x j → 0 < g z) :
    IsDrawing (scaleFraming g (straightLines s x (Icc (-1) 1)) : SpacePicture κ Coupon)
      (SlicedTangle.id s) := by
  obtain ⟨hp, -, harcs⟩ := isDrawing_straightLines (Coupon := Coupon) hx hlt
  set L : SpacePicture κ Coupon := straightLines s x (Icc (-1) 1)
  refine ⟨fun z hz ↦ hp z ?_, ?_, isOfArcs_scaleFraming harcs hg⟩
  · refine hz.imp_left ?_
    rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨d, hd, rfl⟩
  · show IsVertical _ _ _ _
    have h := (isStraightRow_scaleFraming
      (isStraightRow_straightLines (Coupon := Coupon) hx hlt (S := Icc (-1) 1) subset_rfl)
      hg').isVertical le_rfl le_rfl
    rw [restrict_scaleFraming] at h ⊢
    convert h using 2
    refine Prod.ext
      (Set.ext fun d ↦ ⟨fun hd ↦ ⟨hd.1, ?_⟩, fun hd ↦ ⟨hd.1, hd.2.2.2⟩⟩)
      (Set.ext fun c ↦ ⟨fun hc ↦ hc.1.elim, fun hc ↦ hc.1.elim⟩)
    obtain ⟨h₀, -, h₂⟩ := hp _ (.inl ⟨d, hd.1, rfl⟩)
    exact ⟨h₀.le, h₂.le, hd.2⟩

end Scaled

/-- **The straight drawing**: between the heights of the snake the cylinder of a sphere of degree
`l ≠ 0` is, in a column over the cube, the image of a drawing of the identity of the ends of the
snake with straight rows below and above. -/
theorem exists_straightDrawing {l : ℤ} (hl : l ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Skein.SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)),
      Skein.IsDrawing (P.restrict Skein.closedBox) (SlicedTangle.id (snakeEnds l r)) ∧
        Skein.IsStraightRow P (snakeEnds l r) snakePlace (-(1 + δ)) (-1) ∧
        Skein.IsStraightRow P (snakeEnds l r) snakePlace 1 (1 + δ) ∧
        ((Skein.RibbonPicture.ofGraph (gradingSphere r l).identityCylinder.graph).map
          fun q : (gradingSphere r l).identityCylinder.Carrier ↦
            cylinderMap snakeLow snakeHigh q).restrict
              (snakeChart '' Skein.columnBox (-(1 + δ)) (1 + δ)) =
                (P.map snakeChart : Skein.SpacePicture (UnrolledWeightModule r)
                  (CouponColour (UnrolledWeightModule r))) := by
  obtain ⟨μ, hμ, hlane⟩ := exists_width_laneStrand
  let p : Polynomial ℝ := Lagrange.interpolate Finset.univ snakePlace μ
  let g : E3 → ℝ := fun z ↦ p.eval (z 0)
  have hg : ∀ j, ∀ z : E3, z 0 = snakePlace j → g z = μ j := fun j z hz ↦ by
    show p.eval (z 0) = _
    rw [hz]
    exact Lagrange.eval_interpolate_at_node _ strictMono_snakePlace.injective.injOn
      (Finset.mem_univ j)
  have hgs : ContDiff ℝ ∞ g := by
    have h := p.contDiff_aeval (𝕜 := ℝ) (n := ∞) |>.comp
      (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
    exact h
  have hsub : ∀ {c d : ℝ}, -(1 + δ) ≤ c → d ≤ 1 + δ →
      Icc c d ⊆ Icc (-(1 + δ)) (1 + δ) :=
    fun hc hd ↦ Icc_subset_Icc hc hd
  set P : Skein.SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
    scaleFraming g (Skein.straightLines (snakeEnds l r) snakePlace (Icc (-(1 + δ)) (1 + δ)))
  have hpos : ∀ j, ∀ z : E3, z 0 = snakePlace j → 0 < g z := fun j z hz ↦
    hg j z hz ▸ hμ j
  have hrow : ∀ {c d : ℝ}, Icc c d ⊆ Icc (-(1 + δ)) (1 + δ) →
      Skein.IsStraightRow P (snakeEnds l r) snakePlace c d := fun h ↦
    isStraightRow_scaleFraming (s := snakeEnds l r)
      (Skein.isStraightRow_straightLines (s := snakeEnds l r) (x := snakePlace)
        strictMono_snakePlace abs_snakePlace_lt h) hpos
  refine ⟨P, ?_, hrow (hsub le_rfl (by linarith)), hrow (hsub (by linarith) le_rfl),
    Prod.ext (Set.ext fun d ↦ ?_) ?_⟩
  · rw [restrict_scaleFraming,
      Skein.restrict_straightLines (s := snakeEnds l r) (x := snakePlace) abs_snakePlace_lt
        (hsub (by linarith) (by linarith))]
    exact isDrawing_scaleFraming (s := snakeEnds l r) (x := snakePlace) strictMono_snakePlace
      abs_snakePlace_lt hgs hpos
  rotate_left
  · exact (eq_empty_of_subset_empty fun c hc ↦ coupons_cylinderMap.subset hc.1).trans
      (image_eq_empty.2 rfl).symm
  have hab : snakeLow + 1 / 16 ≤ snakeHigh := by
    linarith [snakeLow_lt, lt_snakeHigh, sphereHeight_pos]
  have hs : gradingSlots l = [0, 1, 2] := if_neg hl
  have hend : ∀ j : Fin 3, (snakeEnds l r).get j =
      (DecoratedSurface.gradingColour r l j, !(![true, true, false] j)) := fun j ↦ by
    fin_cases j <;> rfl
  have hframed : ∀ i y, tangentMap (𝓡 3) (𝓡 3) snakeChart
      (framedPoint !₂[snakePlace ((gradingSlots l).get i), y, 0]
        (g !₂[snakePlace ((gradingSlots l).get i), y, 0] •
          lineFraming ((snakeEnds l r).get ((gradingSlots l).get i)).2)) =
      (laneStrand (r := r) l i (snakeHeight y)).2.1 := fun i y ↦ by
    rw [hend, hg ((gradingSlots l).get i) _ (by simp)]
    exact ((hlane l r i y).1).symm
  have hrs : ∀ i : Fin (gradingSphere r l).numPoints,
      (if (gradingSphere r l).sign i then -1 else 1 : ℝ) =
        Skein.rowSign ((snakeEnds l r).get ((gradingSlots l).get i)) := fun i ↦ by
    rw [hend]
    show (if ![true, true, false] ((gradingSlots l).get i) then (-1 : ℝ) else 1) = _
    cases ![true, true, false] ((gradingSlots l).get i) <;> rfl
  have hray : ∀ (i : Fin (gradingSphere r l).numPoints) (y c : ℝ),
      (mfderiv (𝓡 3) (𝓡 3) snakeChart !₂[snakePlace ((gradingSlots l).get i), y, 0]
        ((c * Skein.rowSign ((snakeEnds l r).get ((gradingSlots l).get i))) •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : E3) : E3) =
      c • fderiv ℝ snakeChart !₂[snakePlace ((gradingSlots l).get i), y, 0]
        ((if (gradingSphere r l).sign i then -1 else 1 : ℝ) •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := fun i y c ↦ by
    rw [mfderiv_eq_fderiv, hrs, ← map_smul, smul_smul]
    rfl
  show d ∈ Skein.RibbonPicture.ribbons _ ∧ _ ↔ _
  rw [mem_ribbons_cylinderMap hab]
  constructor
  · rintro ⟨⟨i, w, -, hf, hc, hp, hv⟩, z, hz, he⟩
    obtain rfl : w = snakeHeight (z 1) := Real.exp_injective <| by
      rw [← norm_snakeChart, he, hf]
      exact (norm_leftShell w (norm_eq_of_mem_sphere _)).symm
    set j := (gradingSlots l).get i
    have hz' : z = !₂[snakePlace j, z 1, 0] := injective_snakeChart <| by
      rw [he, hf]
      exact leftShell_snakePlace _ _
    have hy : z 1 ∈ Icc (-(1 + δ)) (1 + δ) := hz.2.2
    generalize z 1 = y at hz' hy hf hc hv
    subst hz'
    rw [(hlane l r i _).2] at hv
    obtain ⟨c, hc', hv⟩ := hv
    refine ⟨_, ⟨_, ⟨j, _, hy, c, hc', rfl⟩, rfl⟩, Prod.ext ?_ (Prod.ext
      (Bundle.TotalSpace.ext ((congrArg (fun q ↦ q.proj)
        ((hframed i y).trans hf.symm)).trans hp.symm) (heq_of_eq ?_)) ?_)⟩
    · exact (hframed i y).trans hf.symm
    · exact (hray i y c).trans hv
    · exact (congrArg Prod.fst (hend j)).trans hc.symm
  · rintro ⟨_, ⟨_, ⟨j, y, hy, c, hc, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show (j : Fin 3) ∈ gradingSlots l by
      rw [hs]; exact (by decide : ∀ j : Fin 3, j ∈ ([0, 1, 2] : List (Fin 3))) j)
    subst hi
    refine ⟨⟨i, snakeHeight y, Ioo_subset_Icc_self (snakeHeight_mem y), ?_,
      congrArg Prod.fst (hend _), rfl, ?_⟩, _,
      (hrow subset_rfl).mem_columnBox _ hy, rfl⟩
    · exact hframed i y
    · rw [(hlane l r i y).2]
      exact ⟨c, hc, (hray i y c).symm⟩

end Canon.PantsShell

end
