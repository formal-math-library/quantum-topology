/-
Two balls continued through the handle of a fusion.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.SeamFigure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Composite
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.ExtendedCube

/-!
# The cubes of two balls through a handle

When two balls are followed by a handle, the cube of each ball goes on through the handle up to
the height `2`.  The continued cubes are regular below the seam, along the lines over the points
of the rows and in the column of the arc, and the figure of the composite is the two drawings
with straight lines on them and the column.

## Main definitions

* `BordismPresentation.ModularFunctor.leftExt`, `rightExt`: the continued cubes of two balls.
* `BordismPresentation.ModularFunctor.leftTail`, `rightTail`: the lines through the handle.

## Main results

* `BordismPresentation.ModularFunctor.apply_leftExt`, `apply_rightExt`: the continued cubes
  followed by the homeomorphism of the composite with the fused ball.
* `BordismPresentation.ModularFunctor.figure_extended`: the figure of the composite.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Manifold BordismB BordismB.ParametrizedSurface
open CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {M} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {n m : ℕ} {S S' X T : ParametrizedSurface}
  {P : StandardSphere S (n + 1)} {P' : StandardSphere S' (m + 1)} {U : Union S S' X}
  {G : Gluing X (leftFoot P U) (rightFoot P' U) T} {Y : SmoothModel T}
  {lS : S.index → C} {lS' : S'.index → C} {lX : X.index → C} {hn : lX = unionLab U lS lS'}
  {E₁ E₂ : Boundary C} {D₁ : Diagram (Boundary.empty : Boundary C) E₁}
  {D₂ : Diagram (Boundary.empty : Boundary C) E₂}
  {h₁ : E₁.pts = range fun k : Fin (n + 1) =>
    ((((1 / 2 : ℝ), (leftPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), lS (P.order k), true) :
      (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)}
  {h₂ : E₂.pts = range fun k : Fin (m + 1) =>
    ((((1 / 2 : ℝ), (wordPlacement (m + 1)).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
      lS' (P'.order k), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)}
  {l : T.index → C} {p p' : C} {E : RibbonDiagramB C (.of (p', true)) (.of (p, false))}
  {W : DecoratedCobordism ((fusionModel P P' U).decorate lX) (Y.decorate l)}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) (Y.decorate l)}
  {q : (fusionModel P P' U).surface.carrier × ℝ → W.toBordismB.carrier}
  {j₁ : (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB.carrier → Z.toBordismB.carrier}
  {j₂ : W.toBordismB.carrier → Z.toBordismB.carrier}

/-- The disc of a point of a row, read on the face. -/
theorem spherePoint_discMap {N : ℕ} (π : Placement N) {k : ℕ} (hk : k < N) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (1 / 4)) :
    spherePoint (π.discMap hk z) =
      facePoint (1 / 2 - z.im, π.pos k + 1 / 2 + π.slope k / 2 * z.re) := by
  have e : faceCoord (1 / 2 - z.im, π.pos k + 1 / 2 + π.slope k / 2 * z.re) = π.discMap hk z := by
    rw [π.discMap_apply]
    apply Complex.ext <;> simp [faceCoord]
    ring
  refine (congrArg spherePoint e.symm).trans (facePoint_eq_spherePoint ?_).symm
  rw [e, π.discMap_apply]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hz' := mem_ball_zero_iff.1 hz
  obtain ⟨hp1, hp2⟩ := π.pos_mem k hk
  obtain ⟨hs1, hs2⟩ := π.slope_mem k hk
  obtain ⟨hr1, hr2⟩ := abs_le.1 ((Complex.abs_re_le_norm z).trans hz'.le)
  have h1 : |π.pos k + π.slope k / 2 * z.re| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h2 := (Complex.abs_im_le_norm z).trans hz'.le
  show |π.pos k + π.slope k / 2 * z.re| + |z.im| ≤ 2
  linarith

variable (M) in
/-- The cube of the left ball continued through the handle up to the height `2`. -/
def leftExt (j₁ : (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB.carrier →
      Z.toBordismB.carrier) (j₂ : W.toBordismB.carrier → Z.toBordismB.carrier)
    (q : (fusionModel P P' U).surface.carrier × ℝ → W.toBordismB.carrier) (p : ℝ × ℝ × ℝ) :
    Z.toBordismB.carrier :=
  extCube M j₁ j₂ q Sum.inl Sum.inl p

variable (M) in
/-- The cube of the right ball continued through the handle up to the height `2`. -/
def rightExt (j₁ : (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB.carrier →
      Z.toBordismB.carrier) (j₂ : W.toBordismB.carrier → Z.toBordismB.carrier)
    (q : (fusionModel P P' U).surface.carrier × ℝ → W.toBordismB.carrier) (p : ℝ × ℝ × ℝ) :
    Z.toBordismB.carrier :=
  extCube M j₁ j₂ q Sum.inr Sum.inr p

/-- The lines over the points of the left row through the handle, the last one up to the foot. -/
def leftTail (P : StandardSphere S (n + 1)) (lS : S.index → C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  ⋃ k : Fin (n + 1), ⋃ H ∈ (if k = Fin.last n then Icc 1 (5 / 4) else Ico 1 (2 : ℝ)),
    ribbonFibre (1 / 2, (leftPlacement n).pos k + 1 / 2, H) ((0 : ℝ), (0 : ℝ), (1 : ℝ))
      (lS (P.order k))

/-- The lines over the points of the right row through the handle, the first one up to the foot. -/
def rightTail (P' : StandardSphere S' (m + 1)) (lS' : S'.index → C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  ⋃ k : Fin (m + 1), ⋃ H ∈ (if k = 0 then Icc 1 (5 / 4) else Ico 1 (2 : ℝ)),
    ribbonFibre (1 / 2, (wordPlacement (m + 1)).pos k + 1 / 2, H) ((0 : ℝ), (0 : ℝ), (1 : ℝ))
      (lS' (P'.order k))

/-- The left ball is a part of the two. -/
theorem isBallPart_inl :
    IsBallPart M (B₀ := (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB)
      (X₀ := fusionModel P P' U) Sum.inl Sum.inl where
  regular _ := isLocalDiffeomorphAt_inl _
  injective := Sum.inl_injective
  outCollar _ _ := rfl
  mem_range t y := by
    rintro ⟨w, hw⟩
    rcases y with y | y
    · exact ⟨y, rfl⟩
    · exact absurd (show (Sum.inl w : M.W.carrier ⊕ M.W.carrier) = Sum.inr (M.W.outCollar (t, y))
        from hw) (by simp)

/-- The right ball is a part of the two. -/
theorem isBallPart_inr :
    IsBallPart M (B₀ := (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB)
      (X₀ := fusionModel P P' U) Sum.inr Sum.inr where
  regular _ := isLocalDiffeomorphAt_inr _
  injective := Sum.inr_injective
  outCollar _ _ := rfl
  mem_range t y := by
    rintro ⟨w, hw⟩
    rcases y with y | y
    · exact absurd (show (Sum.inr w : M.W.carrier ⊕ M.W.carrier) = Sum.inl (M.W.outCollar (t, y))
        from hw) (by simp)
    · exact ⟨y, rfl⟩

/-- The disc of a point of the left row in the plane of the face. -/
theorem disc_leftRow (k : Fin (n + 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 4)) :
    (fusionModel P P' U).disc (U.indexEquiv.symm (.inl (P.order k))) z =
      Sum.inl (facePoint (1 / 2 - z.im,
        (leftPlacement n).pos k + 1 / 2 + (leftPlacement n).slope k / 2 * z.re)) := by
  have hz' : z ∈ closedBall (0 : ℂ) 1 :=
    ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
  refine (unionHomeo_disc_inl U _ _ _ hz').trans (congrArg Sum.inl ?_)
  rw [(leftPlacement n).model_disc P k (mem_closedBall_zero_iff.1 hz')]
  exact spherePoint_discMap _ k.2 hz

/-- The disc of a point of the right row in the plane of the face. -/
theorem disc_rightRow (k : Fin (m + 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 4)) :
    (fusionModel P P' U).disc (U.indexEquiv.symm (.inr (P'.order k))) z =
      Sum.inr (facePoint (1 / 2 - z.im,
        (wordPlacement (m + 1)).pos k + 1 / 2 + (wordPlacement (m + 1)).slope k / 2 * z.re)) := by
  have hz' : z ∈ closedBall (0 : ℂ) 1 :=
    ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
  refine (unionHomeo_disc_inr U _ _ _ hz').trans (congrArg Sum.inr ?_)
  rw [(wordPlacement (m + 1)).model_disc P' k (mem_closedBall_zero_iff.1 hz')]
  exact spherePoint_discMap _ k.2 hz

variable (hg : BordismB.IsGluing (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB
    W.toBordismB Z.toBordismB j₁ j₂)
  (hq : IsHandleMap G (fusionModel P P' U) Y W.toBordismB q (1 / 4))

include hg hq

/-- **The homeomorphism in the cube of the left ball.** -/
theorem apply_leftExt {π : BallPair n m} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 64)
    (F : Z.toBordismB.carrier → M.W.carrier)
    (hF : ∀ w : M.W.carrier ⊕ M.W.carrier,
      F (absorb (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB j₁ (j₂ ∘ q) δ w) =
        pairMap M π w)
    (x y : ℝ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    F (leftExt M j₁ j₂ q (x, y, topShift δ t)) = M.σ (π.left (cubeSpace (x, y, t))) := by
  show F (extCube M j₁ j₂ q Sum.inl Sum.inl _) = _
  refine ((congrArg F (isBallPart_inl.absorb_faceChart hg hq hδ hδ' x y ht)).symm.trans
    (hF (Sum.inl (faceChart M (x, y, t))))).trans ?_
  show M.σ (π.left (M.ι (faceChart M (x, y, t)))) = _
  rw [ι_faceChart M (Ioc_subset_Icc_self ht)]
  congr 2
  simp [cubeSpace, ballCone_eq, coneTime, facePoint, squarePoint, quarterTurn, turnSpace]

/-- **The homeomorphism in the cube of the right ball.** -/
theorem apply_rightExt {π : BallPair n m} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 64)
    (F : Z.toBordismB.carrier → M.W.carrier)
    (hF : ∀ w : M.W.carrier ⊕ M.W.carrier,
      F (absorb (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB j₁ (j₂ ∘ q) δ w) =
        pairMap M π w)
    (x y : ℝ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    F (rightExt M j₁ j₂ q (x, y, topShift δ t)) = M.σ (π.right (cubeSpace (x, y, t))) := by
  show F (extCube M j₁ j₂ q Sum.inr Sum.inr _) = _
  refine ((congrArg F (isBallPart_inr.absorb_faceChart hg hq hδ hδ' x y ht)).symm.trans
    (hF (Sum.inr (faceChart M (x, y, t))))).trans ?_
  show M.σ (π.right (M.ι (faceChart M (x, y, t)))) = _
  rw [ι_faceChart M (Ioc_subset_Icc_self ht)]
  congr 2
  simp [cubeSpace, ballCone_eq, coneTime, facePoint, squarePoint, quarterTurn, turnSpace]

omit hq in
/-- The left cube is regular below the seam. -/
theorem regular_leftExt {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (leftExt M j₁ j₂ q) p :=
  isBallPart_inl.regular_extCube hg hp

omit hq in
/-- The right cube is regular below the seam. -/
theorem regular_rightExt {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rightExt M j₁ j₂ q) p :=
  isBallPart_inr.regular_extCube hg hp

/-- The left cube is regular along the lines over the points of the row. -/
theorem regular_leftExt_line (k : Fin (n + 1)) {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (leftExt M j₁ j₂ q)
      (1 / 2, (leftPlacement n).pos k + 1 / 2, H) :=
  isBallPart_inl.regular_extCube_line hg hq
    (half_pos ((leftPlacement n).slope_mem k k.2).1) (fun _ hz => disc_leftRow k hz) hH

/-- The right cube is regular along the lines over the points of the row. -/
theorem regular_rightExt_line (k : Fin (m + 1)) {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rightExt M j₁ j₂ q)
      (1 / 2, (wordPlacement (m + 1)).pos k + 1 / 2, H) :=
  isBallPart_inr.regular_extCube_line hg hq
    (half_pos ((wordPlacement (m + 1)).slope_mem k k.2).1) (fun _ hz => disc_rightRow k hz) hH

/-- The column of the arc is regular in the composite. -/
theorem regular_arcExt {z : ℝ × ℝ × ℝ} (hz : z ∈ column) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (j₂ ∘ arcChart (fusionModel P P' U) (leftFoot P U) (rightFoot P' U) q (1 / 4)) z := by
  have hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (arcPlace (1 / 4)) z := by
    rw [arcPlace_eq_tubePlace]
    exact (tubeDiffeo (1 / 2, 1 / 2) (3 / 4) (by norm_num : (1 / 4 / 4 : ℝ) ≠ 0)
      (by norm_num : (1 / 2 : ℝ) ≠ 0)).isLocalDiffeomorph z
  have hm := arcPlace_mem (by norm_num : (0 : ℝ) < 1 / 4) hz
  refine (hP.comp _ _ (hq.regular_arc _ hm)).comp _ _ (hg.isLocalDiffeomorphAt_right _ fun h => ?_)
  obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h
  obtain ⟨-, hu0, hu2⟩ := hm
  revert hy
  simp only [Function.comp_apply, arcMap]
  split_ifs with hu <;> intro hy
  · exact hq.notMem_range_inEnd (p := (_, (arcPlace (1 / 4) z).2)) ⟨hu0, hu⟩ ⟨y, hy.symm⟩
  · exact hq.notMem_range_inEnd (p := (_, 2 - (arcPlace (1 / 4) z).2))
      ⟨by linarith, by linarith⟩ ⟨y, hy.symm⟩

omit hg hq in
/-- **The column in the two cubes**: the first half of the arc continues the last line of the left
cube, the second the first line of the right one. -/
theorem arcExt_eq (z : ℝ × ℝ × ℝ) (hw : ‖(arcPlace (1 / 4) z).1‖ < 1 / 4)
    (hu : (arcPlace (1 / 4) z).2 ∈ Ioo (0 : ℝ) 2) :
    j₂ (arcChart (fusionModel P P' U) (leftFoot P U) (rightFoot P' U) q (1 / 4) z) =
      if (arcPlace (1 / 4) z).2 ≤ 1 then
        leftExt M j₁ j₂ q (1 / 2 - (arcPlace (1 / 4) z).1.im,
          3 / 4 + (arcPlace (1 / 4) z).1.re / 16, 1 + (arcPlace (1 / 4) z).2)
      else rightExt M j₁ j₂ q (1 / 2 - (arcPlace (1 / 4) z).1.im,
          1 / 4 - (arcPlace (1 / 4) z).1.re / 16, 3 - (arcPlace (1 / 4) z).2) := by
  have hz : (arcPlace (1 / 4) z).1 ∈ ball (0 : ℂ) (1 / 4) := mem_ball_zero_iff.2 hw
  simp only [arcChart, Function.comp_apply, arcMap]
  split_ifs with h
  · refine Eq.trans ?_ (extCube_of_ge (X₀ := fusionModel P P' U) (q := q) (j₁ := j₁) (j₂ := j₂)
      (show (1 : ℝ) ≤ 1 + (arcPlace (1 / 4) z).2 by linarith [hu.1])).symm
    refine congrArg₂ (fun x t => j₂ (q (x, t))) ((disc_leftRow (Fin.last n) hz).trans ?_) (by ring)
    refine congrArg (Sum.inl ∘ facePoint) (Prod.ext rfl ?_)
    simp [leftPlacement]
    ring
  · refine Eq.trans ?_ (extCube_of_ge (X₀ := fusionModel P P' U) (q := q) (j₁ := j₁) (j₂ := j₂)
      (show (1 : ℝ) ≤ 3 - (arcPlace (1 / 4) z).2 by linarith [hu.2])).symm
    refine congrArg₂ (fun x t => j₂ (q (x, t))) ((disc_rightRow 0
      (by rwa [mem_ball_zero_iff, norm_seamReflection])).trans ?_) (by ring)
    refine congrArg (Sum.inr ∘ facePoint) (Prod.ext ?_ ?_) <;>
      simp [seamReflection, wordPlacement, wordPos]
    ring

/-- **The figure of the composite**: the two drawings and the lines on them in the continued cubes
and the column of the arc. -/
theorem figure_extended (hfig : W.graph.figure =
      handleFigure (fusionModel P P' U) (leftFoot P U) (rightFoot P' U) q
        (range G.keep) lX (1 / 4) E)
    (hsupp : Z.graph.support =
      j₁ '' (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).graph.support ∪
        j₂ '' W.graph.support)
    (hfst : {z ∈ Z.graph.figure.1 | z.1 ∉ range
        (j₁ ∘ (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB.outEnd)} =
      ((twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).graph.figure.map j₁).1 ∪
        (W.graph.figure.map j₂).1)
    (hsnd : Z.graph.figure.2 =
      ((twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).graph.figure.map j₁).2 ∪
        (W.graph.figure.map j₂).2)
    (hp' : lX (leftFoot P U) = p') (hp : lX (rightFoot P' U) = p) :
    Z.graph.figure.1 =
      pushPoint (leftExt M j₁ j₂ q) '' ({z ∈ D₁.figure.1 | z.1 ∈ openCube} ∪ leftTail P lS) ∪
      pushPoint (rightExt M j₁ j₂ q) '' ({z ∈ D₂.figure.1 | z.1 ∈ openCube} ∪ rightTail P' lS') ∪
      (Figure.image (𝓡∂ (2 + 1))
        (j₂ ∘ arcChart (fusionModel P P' U) (leftFoot P U) (rightFoot P' U) q (1 / 4))
        (columnFigure E)).1 ∧
    Z.graph.figure.2 =
      (Figure.image (𝓡∂ (2 + 1)) (leftExt M j₁ j₂ q) D₁.figure).2 ∪
      (Figure.image (𝓡∂ (2 + 1)) (rightExt M j₁ j₂ q) D₂.figure).2 ∪
      (Figure.image (𝓡∂ (2 + 1))
        (j₂ ∘ arcChart (fusionModel P P' U) (leftFoot P U) (rightFoot P' U) q (1 / 4))
        (columnFigure E)).2 := by
  classical
  subst hp hp'
  -- the drawings
  have hdraw : ∀ {Q : Boundary C} (D : Diagram (Boundary.empty : Boundary C) Q),
      (∀ z ∈ ({z ∈ D.figure.1 | z.1 ∈ openCube}, D.figure.2).1, z.1 ∈ coneSlab) ∧
      ∀ w ∈ ({z ∈ D.figure.1 | z.1 ∈ openCube}, D.figure.2).2, ∀ s, w.1 s ∈ coneSlab :=
    fun D => ⟨fun z hz => hz.2.2, fun w hw s => by
      obtain ⟨c, rfl⟩ := hw
      exact (D.plaque_mem_openCube c s s.2).2⟩
  have hL : BordismFigure.map j₁ (BordismFigure.map
      (Sum.inl : M.W.carrier → (M.W.sum M.W).carrier) (drawnGraph M D₁).figure) =
      Figure.image (𝓡∂ (2 + 1)) (leftExt M j₁ j₂ q)
        ({z ∈ D₁.figure.1 | z.1 ∈ openCube}, D₁.figure.2) := by
    rw [figure_drawnGraph]
    exact isBallPart_inl.map_drawing hg (hdraw D₁).1 (hdraw D₁).2
  have hR : BordismFigure.map j₁ (BordismFigure.map
      (Sum.inr : M.W.carrier → (M.W.sum M.W).carrier) (drawnGraph M D₂).figure) =
      Figure.image (𝓡∂ (2 + 1)) (rightExt M j₁ j₂ q)
        ({z ∈ D₂.figure.1 | z.1 ∈ openCube}, D₂.figure.2) := by
    rw [figure_drawnGraph]
    exact isBallPart_inr.map_drawing hg (hdraw D₂).1 (hdraw D₂).2
  -- the column
  have hcol := map_figureImage
    (arcChart (fusionModel P P' U) (leftFoot P U) (rightFoot P' U) q (1 / 4)) j₂ (columnFigure E)
    (fun z hz => mdifferentiableAt_arcChart (fusionModel P P' U)
      (fun p hp => (hq.regular_arc p ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩)
        |>.mdifferentiableAt (by simp)) (columnSlab_subset_column hz.2))
    fun z _ => (hg.contMDiff_right _).mdifferentiableAt (by simp)
  refine ⟨?_, ?_⟩
  swap
  · rw [hsnd, hfig, handleFigure]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    swap
    · refine Eq.trans (congrArg (image _) ?_) (congrArg Prod.snd hcol)
      exact (congrArg₂ (· ∪ ·) (empty_union ∅) rfl).trans (empty_union _)
    show _ '' _ = _
    rw [(figure_twoBalls M D₁ D₂ _).2]
    refine (image_union _ _ _).trans ?_
    exact congrArg₂ (· ∪ ·) (congrArg Prod.snd hL) (congrArg Prod.snd hR)
  -- the ribbons
  have hseam := (DecoratedCobordism.figure_seam hg Z.graph hsupp hfst).trans
    (ribbonsOver_marks (fusionModel P P' U) _ lX 0 fun i =>
      (regular_seamCoord (X₀ := fusionModel P P' U) hg i).mdifferentiableAt (by simp))
  have hsplit : Z.graph.figure.1 =
      {z ∈ Z.graph.figure.1 | z.1 ∉ range
        (j₁ ∘ (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB.outEnd)} ∪
      {z ∈ Z.graph.figure.1 | z.1 ∈ range
        (j₁ ∘ (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB.outEnd)} := by
    ext z
    simp only [mem_union, mem_ofPred_eq]
    tauto
  have hkl : ∀ k, U.indexEquiv.symm (.inl (P.order k)) = leftFoot P U ∨
      U.indexEquiv.symm (.inl (P.order k)) = rightFoot P' U ↔ k = Fin.last n := fun k => by
    simp
  have hkr : ∀ k, U.indexEquiv.symm (.inr (P'.order k)) = leftFoot P U ∨
      U.indexEquiv.symm (.inr (P'.order k)) = rightFoot P' U ↔ k = 0 := fun k => by
    simp
  have hI01 : ∀ i, (if i = leftFoot P U ∨ i = rightFoot P' U then Ioc (0 : ℝ) (1 / 4)
      else Ioo 0 1) ⊆ Ioo 0 1 := fun i t ht => by
    split_ifs at ht
    exacts [⟨ht.1, by linarith [ht.2]⟩, ht]
  have hins : ∀ i, insert (1 : ℝ) ((fun t => t + 1) '' (if i = leftFoot P U ∨ i = rightFoot P' U
      then Ioc (0 : ℝ) (1 / 4) else Ioo 0 1)) =
      if i = leftFoot P U ∨ i = rightFoot P' U then Icc 1 (5 / 4) else Ico 1 2 := fun i => by
    split_ifs
    · rw [image_add_const_Ioc, zero_add, show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num,
        Ioc_insert_left (by norm_num)]
    · rw [image_add_const_Ioo, zero_add, show (1 : ℝ) + 1 = 2 by norm_num,
        Ioo_insert_left one_lt_two]
  have htail₁ := fun k : Fin (n + 1) => isBallPart_inl.image_line hg hq
    (half_pos ((leftPlacement n).slope_mem k k.2).1) (fun _ hz => disc_leftRow k hz)
    (hI01 (U.indexEquiv.symm (.inl (P.order k)))) (lX (U.indexEquiv.symm (.inl (P.order k))))
  have htail₂ := fun k : Fin (m + 1) => isBallPart_inr.image_line hg hq
    (half_pos ((wordPlacement (m + 1)).slope_mem k k.2).1) (fun _ hz => disc_rightRow k hz)
    (hI01 (U.indexEquiv.symm (.inr (P'.order k)))) (lX (U.indexEquiv.symm (.inr (P'.order k))))
  have e₁ : (⋃ k : Fin (n + 1), pushPoint (leftExt M j₁ j₂ q) ''
      ⋃ H ∈ insert (1 : ℝ) ((fun t => t + 1) '' (if U.indexEquiv.symm (.inl (P.order k)) =
        leftFoot P U ∨ U.indexEquiv.symm (.inl (P.order k)) = rightFoot P' U
          then Ioc (0 : ℝ) (1 / 4) else Ioo 0 1)),
        ribbonFibre (1 / 2, (leftPlacement n).pos k + 1 / 2, H) (0, 0, 1)
          (lX (U.indexEquiv.symm (.inl (P.order k))))) =
      pushPoint (leftExt M j₁ j₂ q) '' leftTail P lS := by
    rw [leftTail, image_iUnion]
    refine iUnion_congr fun k => ?_
    rw [hins]
    simp only [hkl, hn, unionLab, Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inl]
  have e₂ : (⋃ k : Fin (m + 1), pushPoint (rightExt M j₁ j₂ q) ''
      ⋃ H ∈ insert (1 : ℝ) ((fun t => t + 1) '' (if U.indexEquiv.symm (.inr (P'.order k)) =
        leftFoot P U ∨ U.indexEquiv.symm (.inr (P'.order k)) = rightFoot P' U
          then Ioc (0 : ℝ) (1 / 4) else Ioo 0 1)),
        ribbonFibre (1 / 2, (wordPlacement (m + 1)).pos k + 1 / 2, H) (0, 0, 1)
          (lX (U.indexEquiv.symm (.inr (P'.order k))))) =
      pushPoint (rightExt M j₁ j₂ q) '' rightTail P' lS' := by
    rw [rightTail, image_iUnion]
    refine iUnion_congr fun k => ?_
    rw [hins]
    simp only [hkr, hn, unionLab, Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inr]
  have hre : ∀ f : X.index → Set (Σ x : Z.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C),
      (⋃ i, f i) = (⋃ k, f (U.indexEquiv.symm (.inl (P.order k)))) ∪
        ⋃ k, f (U.indexEquiv.symm (.inr (P'.order k))) := fun f => by
    rw [← U.indexEquiv.symm.surjective.iUnion_comp f, iUnion_sum,
      ← P.order.surjective.iUnion_comp, ← P'.order.surjective.iUnion_comp]
  have hlines := (hre fun i =>
      rod (fun w => bicollar (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB W.toBordismB
        j₁ j₂ (w.2, (fusionModel P P' U).disc i w.1)) {0} (lX i) ∪
      (fun z : Σ x : W.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C =>
        (⟨j₂ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 z.2.1,
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : Z.toBordismB.carrier,
            TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord (fusionModel P P' U) i q)
          (if i = leftFoot P U ∨ i = rightFoot P' U then Ioc 0 (1 / 4) else Ioo 0 1) (lX i)).trans
    (congrArg₂ (· ∪ ·) ((iUnion_congr htail₁).trans e₁) ((iUnion_congr htail₂).trans e₂))
  have hballs : ((twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).graph.figure.map j₁).1 =
      pushPoint (leftExt M j₁ j₂ q) '' {z ∈ D₁.figure.1 | z.1 ∈ openCube} ∪
        pushPoint (rightExt M j₁ j₂ q) '' {z ∈ D₂.figure.1 | z.1 ∈ openCube} := by
    show _ '' _ = _
    rw [(figure_twoBalls M D₁ D₂ _).1]
    refine (image_union _ _ _).trans ?_
    exact congrArg₂ (· ∪ ·) (congrArg Prod.fst hL) (congrArg Prod.fst hR)
  have hhandle : (W.graph.figure.map j₂).1 = (⋃ i, (fun z : Σ x : W.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C =>
        (⟨j₂ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 z.2.1,
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : Z.toBordismB.carrier,
            TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord (fusionModel P P' U) i q)
          (if i = leftFoot P U ∨ i = rightFoot P' U then Ioc 0 (1 / 4) else Ioo 0 1) (lX i)) ∪
      (Figure.image (𝓡∂ (2 + 1))
        (j₂ ∘ arcChart (fusionModel P P' U) (leftFoot P U) (rightFoot P' U) q (1 / 4))
        (columnFigure E)).1 := by
    rw [hfig, handleFigure, ← image_iUnion, ← hq.verticals_eq lX]
    exact (image_union _ _ _).trans (congrArg₂ (· ∪ ·) rfl (congrArg Prod.fst hcol))
  have hrows := (iUnion_union_distrib _ _).symm.trans hlines
  rw [hsplit, hseam, hfst, hballs, hhandle, image_union, image_union]
  have key : ∀ {α : Type _} {bL bR lines col seam LT RT : Set α}, seam ∪ lines = LT ∪ RT →
      bL ∪ bR ∪ (lines ∪ col) ∪ seam = bL ∪ LT ∪ (bR ∪ RT) ∪ col :=
    fun {_ bL bR lines col seam LT RT} h =>
      calc bL ∪ bR ∪ (lines ∪ col) ∪ seam = bL ∪ bR ∪ (seam ∪ lines) ∪ col := by ac_rfl
        _ = bL ∪ LT ∪ (bR ∪ RT) ∪ col := by rw [h]; ac_rfl
  exact key hrows

end BordismPresentation.ModularFunctor

end
