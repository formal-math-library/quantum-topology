import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Maps
import Canon.TangleGeneral.Higher.Proofs.Meets.OldShear
import Canon.TangleGeneral.Higher.Proofs.Meets.TailZooms
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndValues
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkMove

/-!
# Moving the values of graphs to carried marks

Natural marks of parameters, sheared and carried by the chosen maps of a meet with their shears,
are the marks at which turning the waited graphs ends.  Over graphs at the end of a deformation
with parameters for their simplices the marks at the source points move straight to given natural
marks, and what is linear in marks, such as their weights and the values of their covectors on
vectors, is kept on the way.

## Main definitions

* `TangleGeneral.Higher.carriedMarks`: **the carried marks.**
* `TangleGeneral.Higher.GraphChoice.lineValues`: **the marks moving straight to natural ones.**

## Main results

* `TangleGeneral.Higher.GraphChoice.lineValues_keep`: no weights and the values read are kept.
* `TangleGeneral.Higher.carriedMarks_signedMarks_rows`: **carried signed marks read the rows.**
* `TangleGeneral.Higher.GraphChoice.lineValues_signedMarks_rows`: moving to them, so do all marks.
-/

open CategoryTheory CartesianMonoidalCategory Opposite Matrix Set Function HigherBord HigherTangle
open HigherCat (extSimplexTop)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ}

section Carried

variable {p : Fin (m + 2)} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} (hone : ∃ a, g a = 1)

/-- The chosen map after its shear is invertible. -/
theorem isUnit_meetValue_comp_axisShift {L : SimplexCategoryᵒᵖ}
    (z : (meetFrameSet p g : SSet.{0}).obj L) (y : Fin (L.unop.len + 1) → ℝ) :
    IsUnit ((meetValue hone z y).comp (axisShift (meetValue hone z y))) := by
  have h := (ContinuousLinearMap.isUnit_iff_bijective.1
    (isUnit_squeezeLinear_meetValue hone z y)).1
  have hinj : Injective ((meetValue hone z y).comp (axisShift (meetValue hone z y))) :=
    fun a b e ↦ h (funext fun r ↦ by
      simp only [squeezeLinear_apply]
      rw [show meetValue hone z y (axisShift (meetValue hone z y) a) =
        meetValue hone z y (axisShift (meetValue hone z y) b) from e])
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, (LinearMap.injective_iff_surjective
      (f := ((meetValue hone z y).comp (axisShift (meetValue hone z y))).toLinearMap)).1 hinj⟩

variable (p) in
/-- A mark sheared for a map and carried by it after the shear. -/
def carriedMark (A : (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ))
    (v : Mark k (m + 1)) : Mark k (m + 1) :=
  (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift (A.comp (axisShift A))))
    (shearRowMark p A v)

/-- It is continuous along the chosen maps. -/
theorem continuous_carriedMark_meetValue {L : SimplexCategoryᵒᵖ}
    (z : (meetFrameSet p g : SSet.{0}).obj L) {v : ExtSimplex L.unop.len → Mark k (m + 1)}
    (hv : Continuous v) :
    Continuous fun s : ExtSimplex L.unop.len ↦ carriedMark p (meetValue hone z s.1) (v s) := by
  have hA : Continuous fun s : ExtSimplex L.unop.len ↦ meetValue hone z s.1 :=
    (contDiff_meetValue hone z).continuous.comp continuous_subtype_val
  have hU : Continuous fun s : ExtSimplex L.unop.len ↦ axisShift (meetValue hone z s.1) :=
    continuous_iff_continuousAt.2 fun s ↦ (contDiffAt_axisShift
      (exists_isRowPositive_meetValue hone z s.1).choose_spec).continuousAt.comp
        (f := fun s : ExtSimplex L.unop.len ↦ meetValue hone z s.1) hA.continuousAt
  have hH : Continuous fun B : (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ) ↦
      horizontalLift B := by
    unfold horizontalLift
    fun_prop
  exact (markTwistAction k (m + 1)).continuous_act
    (continuous_timesEuclid.comp (hH.comp (hA.clm_comp hU)))
    (fun _ ↦ isUnit_timesEuclid (isUnit_horizontalLift
      (isUnit_meetValue_comp_axisShift hone _ _)))
    (continuous_iff_continuousAt.2 fun s ↦
      (continuousAt_shearRowMark_pair
        (exists_isRowPositive_meetValue hone z s.1).choose_spec _).comp
        (f := fun s : ExtSimplex L.unop.len ↦ (meetValue hone z s.1, v s))
        (hA.continuousAt.prodMk hv.continuousAt))

variable {T : SSet.{0}} (θ : T ⟶ (meetFrameSet p g : SSet.{0}))
  (μ : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)))

/-- **The marks of parameters carried by the chosen maps after their shears.** -/
def carriedMarks : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)) where
  app L := ↾fun z ↦ (⟨fun s ↦ carriedMark p (meetValue hone (θ.app L z) s.1)
      ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L z) s),
    continuous_carriedMark_meetValue hone _
      (map_continuous (show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L z))⟩ :
    C(ExtSimplex L.unop.len, Mark k (m + 1)))
  naturality L L' φ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ContinuousMap.ext fun s ↦ ?_
    have h₁ : θ.app L' (T.map φ z) = (meetFrameSet p g : SSet.{0}).map φ (θ.app L z) :=
      NatTrans.naturality_apply θ φ z
    have h₂ := meetValue_map hone (θ.app L z) φ s
    rw [← h₁] at h₂
    have h₃ : (show C(ExtSimplex L'.unop.len, Mark k (m + 1)) from μ.app L' (T.map φ z)) s =
        (show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L z)
          (ExtSimplex.map φ.unop.toOrderHom s) :=
      congrArg (fun a : C(ExtSimplex L'.unop.len, Mark k (m + 1)) ↦ a s)
        (NatTrans.naturality_apply μ φ z)
    show carriedMark p (meetValue hone (θ.app L' (T.map φ z)) s.1) _ =
      carriedMark p (meetValue hone (θ.app L z) (ExtSimplex.map φ.unop.toOrderHom s).1) _
    exact congrArg₂ (carriedMark p) h₂ h₃

/-- At a parameter they are the carried ones. -/
theorem carriedMarks_apply {L : SimplexCategoryᵒᵖ} (z : T.obj L) (s : ExtSimplex L.unop.len) :
    (show C(ExtSimplex L.unop.len, Mark k (m + 1)) from (carriedMarks hone θ μ).app L z) s =
      (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift
        ((meetValue hone (θ.app L z) s.1).comp (axisShift (meetValue hone (θ.app L z) s.1)))))
        (shearRowMark p (meetValue hone (θ.app L z) s.1)
          ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L z) s)) :=
  rfl

/-- Carrying keeps the weights. -/
theorem weights_carriedMarks {L : SimplexCategoryᵒᵖ} (z : T.obj L) (s : ExtSimplex L.unop.len) :
    ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from (carriedMarks hone θ μ).app L z) s).2.2 =
      ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L z) s).2.2 :=
  rfl

end Carried

namespace GraphChoice

variable {n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 2))}
  {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  {ax : Fin (k + (n + 1))} (G : GraphChoice S ax) {T : SSet.{0}} (u : (Z : SSet) ⟶ T)
  (μ : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)))

/-- The natural mark of a simplex of data. -/
abbrev targetMark {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    C(ExtSimplex L.unop.len, Mark k (n + 1)) :=
  μ.app L (u.app L (S.toSimplex D))

/-- **The marks moving straight to the natural ones** at the times of the vertices. -/
def lineValues {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    C(ExtSimplex L.unop.len × Mark k (n + 1), Mark k (n + 1)) :=
  ⟨fun q ↦ lineMark q.2 (targetMark u μ D q.1) (StraightFrame.moveTime w q.1.1),
    continuous_lineMark continuous_snd ((targetMark u μ D).continuous.comp continuous_fst)
      (continuous_const.sub ((contDiff_acrossScale w).continuous.comp
        (continuous_subtype_val.comp continuous_fst)))⟩

/-- They depend on the simplices alone. -/
theorem lineValues_congr {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    {D D' : S.Data L} (e : S.toSimplex D = S.toSimplex D') :
    lineValues u μ w D = lineValues u μ w D' := by
  ext1 q
  simp only [lineValues, targetMark, e]

/-- They commute with maps of vertices. -/
theorem lineValues_natural {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L')
    (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) (s : ExtSimplex L'.unop.len)
    (v : Mark k (n + 1)) : lineValues u μ (w ∘ φ.unop.toOrderHom) (S.comap φ D) (s, v) =
      lineValues u μ w D (ExtSimplex.map φ.unop.toOrderHom s, v) := by
  have ht : StraightFrame.moveTime (w ∘ φ.unop.toOrderHom) s.1 =
      StraightFrame.moveTime w (ExtSimplex.map φ.unop.toOrderHom s).1 := by
    simp only [StraightFrame.moveTime, acrossScale_pushforward, Function.comp_apply]
    rfl
  show lineMark v (targetMark u μ (S.comap φ D) s) _ = lineMark v (targetMark u μ D _) _
  rw [ht, targetMark, S.toSimplex_comap, NatTrans.naturality_apply u φ,
    NatTrans.naturality_apply μ φ]
  rfl

/-- They fix the marks at the time zero. -/
theorem lineValues_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len)
    (v : Mark k (n + 1)) : lineValues u μ (fun _ ↦ 0) D (s, v) = v :=
  lineMark_of_nonpos _ _ (by simp [StraightFrame.moveTime, acrossScale_zero])

/-- At the time one they are the natural ones. -/
theorem lineValues_one {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len)
    (v : Mark k (n + 1)) : lineValues u μ (fun _ ↦ 1) D (s, v) = targetMark u μ D s :=
  lineMark_of_one_le _ _ (by simp [StraightFrame.moveTime, acrossScale_one])

/-- **No weights and the values read are kept on the way.** -/
theorem lineValues_keep {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (s : ExtSimplex L.unop.len) {v : Mark k (n + 1)}
    (hv : v.2.2 = 0) (hμ : (targetMark u μ D s).2.2 = 0) :
    (lineValues u μ w D (s, v)).2.2 = 0 ∧
      ∀ (a : Fin (n + 2)) (y : Fin (k + (n + 2)) → ℝ) (c : ℝ), v.1 a ⬝ᵥ y = c →
        (targetMark u μ D s).1 a ⬝ᵥ y = c → (lineValues u μ w D (s, v)).1 a ⬝ᵥ y = c := by
  refine ⟨?_, fun a y c h h' ↦ ?_⟩
  · show (1 - clampUnit (StraightFrame.moveTime w s.1)) • v.2.2 +
      clampUnit (StraightFrame.moveTime w s.1) • (targetMark u μ D s).2.2 = 0
    rw [hv, hμ, smul_zero, smul_zero, add_zero]
  · show ((1 - clampUnit (StraightFrame.moveTime w s.1)) • v.1 a +
      clampUnit (StraightFrame.moveTime w s.1) • (targetMark u μ D s).1 a) ⬝ᵥ y = c
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, h, h', smul_eq_mul, smul_eq_mul,
      ← add_mul, sub_add_cancel, one_mul]

end GraphChoice

section Signed

variable {ι : Type*} [Finite ι] {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (hone : ∃ a, g a = 1) (Q : InnerProduct (k + (m + 2)))

/-- The framing of the end over a parameter with a sign. -/
abbrev signedEndFraming {L : SimplexCategoryᵒᵖ}
    (z : (withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0})).obj L)
    (s : ExtSimplex L.unop.len) : Matrix (Fin (k + (m + 1))) (Fin (m + 2)) ℝ :=
  topEndFraming z.2 (startDir (smoothPoint z.1 s).1)
    (meetFraming (p := Fin.last (m + 1)) hone (startDir (smoothPoint z.1 s).1))
    (meetMapFactor (Fin.last (m + 1)) hone (startDir (smoothPoint z.1 s).1))

/-- **The carried signed marks read the rows** on the planes of the framings of the end. -/
theorem carriedMarks_signedMarks_rows {L : SimplexCategoryᵒᵖ}
    (z : (withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0})).obj L)
    (s : ExtSimplex L.unop.len) :
    let v := (show C(ExtSimplex L.unop.len, Mark k (m + 1)) from
      (carriedMarks hone (fst _ _)
        (signedMarks Q (meetInclusion (Fin.last (m + 1)) g))).app L z) s
    v.2.2 = 0 ∧ ∀ x y, horizontal k (m + 1) x = signedEndFraming hone z s *ᵥ y →
      ∀ a, v.1 a ⬝ᵥ x = y a := by
  dsimp only
  refine ⟨?_, fun x y hx a ↦ ?_⟩
  · rw [weights_carriedMarks, signedMarks_meetInclusion_apply]
  · obtain ⟨hdual, hδ, -⟩ := meetMap_spec hone (smoothPoint z.1 s).2
    obtain ⟨i, hi⟩ := id hone
    rw [carriedMarks_apply, signedMarks_meetInclusion_apply]
    show ((markTwistAction k (m + 1)).act (timesEuclid (horizontalLift
      ((meetValue hone z.1 s.1).comp (axisShift (meetValue hone z.1 s.1)))))
        (shearRowMark (Fin.last (m + 1)) (meetValue hone z.1 s.1) _)).1 a ⬝ᵥ x = y a
    rw [meetValue_eq]
    exact carried_topCovectors_dotProduct z.2
      (injective_of_horizontalIncl
        (horizontalIncl_comp_startDir (smoothPoint z.1 s).1 ▸ (smoothPoint z.1 s).1.2.1 0))
      (hi ▸ hdual i) hδ Q hx.symm a

namespace GraphChoice

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (m + 2))}
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  {ax : Fin (k + (m + 1))} (G : GraphChoice S ax)
  (u : (Z : SSet) ⟶ withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}))

/-- **Marks without weights reading the rows do so on the way to the carried signed marks.** -/
theorem lineValues_signedMarks_rows {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) (s : ExtSimplex L.unop.len) (hwt : (G.sourceMark D s).2.2 = 0)
    (hcov : ∀ x y, horizontal k (m + 1) x = signedEndFraming hone (u.app L (S.toSimplex D)) s *ᵥ y →
      ∀ a, (G.sourceMark D s).1 a ⬝ᵥ x = y a) :
    let v := lineValues u (carriedMarks hone (fst _ _)
      (signedMarks Q (meetInclusion (Fin.last (m + 1)) g))) w D (s, G.sourceMark D s)
    v.2.2 = 0 ∧ ∀ x y,
      horizontal k (m + 1) x = signedEndFraming hone (u.app L (S.toSimplex D)) s *ᵥ y →
        ∀ a, v.1 a ⬝ᵥ x = y a := by
  obtain ⟨h₀, h₁⟩ := carriedMarks_signedMarks_rows hone Q (u.app L (S.toSimplex D)) s
  obtain ⟨k₀, k₁⟩ := lineValues_keep u (carriedMarks hone (fst _ _)
    (signedMarks Q (meetInclusion (Fin.last (m + 1)) g))) w D s hwt h₀
  exact ⟨k₀, fun x y hx a ↦ k₁ a x (y a) (hcov x y hx a) (h₁ x y hx a)⟩

end GraphChoice

end Signed

end TangleGeneral.Higher

end
