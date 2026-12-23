import Canon.TangleGeneral.Higher.Proofs.Birth.Chain
import Canon.TangleGeneral.Higher.Proofs.Birth.NaturalMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.DualWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.ZoomWalls

/-!
# The paths of straight moves are natural

The members of a straight move and of a move of framings read the fields at their parameters, so
equal fields give equal members and the paths pull back with the fields.  So fields chosen for data
naturally give paths natural in the simplices.  One natural number is far enough for a path and
above the numbers which a later path asks for through a zoom.

## Main definitions

* `TangleGeneral.Higher.NaturalPath.ofData`: natural paths from data.
* `TangleGeneral.Higher.NaturalFunction.ofData`: natural functions from data.
* `TangleGeneral.Higher.NaturalPath.zoomFar`: what a path asks for through zooms.
* `TangleGeneral.Higher.NaturalPath.farAbove`: a number far enough and above a function.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.saddlePath_comap`, `IsDualEnds.saddlePath_comap`: the
  paths pull back.
* `TangleGeneral.Higher.NaturalPath.farAbove_spec`: **the one number at data.**
-/

open CategoryTheory Opposite Matrix Set HigherBord
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l m : ℕ}

attribute [ext] SaddlePath

namespace IsStraightFrame

variable {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {R' : (Fin (m + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} {F' : StraightFrame k n i m} {ax : Fin (k + n)} {a₀ : ι}
  (h : IsStraightFrame R F) (h' : IsStraightFrame R' F') (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
  (hR' : ∀ (s : ExtSimplex m) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R' s.1 a₀ *ᵥ x) a = F'.lift s.1 x r)
  (hRc : ∀ a b, Continuous fun s : ExtSimplex l ↦ R s.1 a₀ a b)
  (hRc' : ∀ a b, Continuous fun s : ExtSimplex m ↦ R' s.1 a₀ a b)

/-- **Equal fields give equal members.** -/
theorem saddlePath_reparam_congr {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (ψ : C(S × T, ExtSimplex l × I)) (ψ' : C(S × T, ExtSimplex m × I))
    (ht : ∀ q, (ψ' q).2 = (ψ q).2) (hF : ∀ q, F'.fixed (ψ' q).1.1 = F.fixed (ψ q).1.1)
    (hRR : ∀ q, R' (ψ' q).1.1 a₀ = R (ψ q).1.1 a₀) :
    (h'.saddlePath hax hn hR' hRc').reparam ψ' = (h.saddlePath hax hn hR hRc).reparam ψ := by
  have e₁ := fun q ↦ congrArg (fun G : StraightFrame k n i 0 ↦ G.centre 0) (hF q)
  have e₂ := fun q ↦ congrArg (fun G : StraightFrame k n i 0 ↦ G.plane 0) (hF q)
  have e₃ := fun q ↦ congrArg (fun G : StraightFrame k n i 0 ↦ G.read 0) (hF q)
  have e₄ := fun q ↦ congrArg (fun G : StraightFrame k n i 0 ↦ G.lift 0) (hF q)
  have e₅ := fun q ↦ congrArg (fun G : StraightFrame k n i 0 ↦ G.rows 0) (hF q)
  have e₆ := fun q ↦ congrArg (fun G : StraightFrame k n i 0 ↦ G.axis 0) (hF q)
  have e₇ := fun q ↦ congrArg (fun G : StraightFrame k n i 0 ↦ G.form 0) (hF q)
  have e₈ := fun q ↦ congrArg (fun G : StraightFrame k n i 0 ↦ G.scale 0) (hF q)
  have e₉ := fun q ↦ congrArg (fun G : StraightFrame k n i 0 ↦ G.weight 0) (hF q)
  have e₁₀ := fun q (X : ℝ) ↦
    congrArg (fun G : StraightFrame k n i 0 ↦ G.profile (X, 0)) (hF q)
  have e₁₁ := fun q (X : ℝ) ↦ congrArg (fun G : StraightFrame k n i 0 ↦ G.model (X, 0)) (hF q)
  simp only [StraightFrame.fixed] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁
  ext <;> simp only [SaddlePath.reparam, IsStraightFrame.saddlePath, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.prodMap_apply, ContinuousMap.id_apply, Prod.map,
    StraightFrame.unitSpeed, StraightFrame.acrossMap, StraightFrame.restMap,
    StraightFrame.timedRows, StraightFrame.spanLift, StraightFrame.rawForm, StraightFrame.formAt,
    StraightFrame.profileAt, ht, hRR, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁]

/-- **The paths of straight moves pull back with the fields.** -/
theorem saddlePath_comap (φ : C(ExtSimplex m, ExtSimplex l))
    (hF : ∀ s, F'.fixed s.1 = F.fixed (φ s).1) (hRR : ∀ s, R' s.1 a₀ = R (φ s).1 a₀) :
    h'.saddlePath hax hn hR' hRc' = (h.saddlePath hax hn hR hRc).comap φ :=
  h.saddlePath_reparam_congr h' hax hn hR hR' hRc hRc' (parameterMap φ) (ContinuousMap.id _)
    (fun _ ↦ rfl) (fun q ↦ hF q.1) fun q ↦ hRR q.1

end IsStraightFrame

/-- **The paths of moves of framings pull back with the data.** -/
theorem IsDualEnds.saddlePath_comap {ι : Type*} [Fintype ι]
    {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} {D : DualEnds k n i l}
    {D' : DualEnds k n i m} (h : IsDualEnds R₀ a₀ D) (h' : IsDualEnds R₀ a₀ D')
    {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
    (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (φ : C(ExtSimplex m, ExtSimplex l)) (hD : ∀ s, D'.fixed s.1 = D.fixed (φ s).1) :
    h'.saddlePath hax hn hR₀ = (h.saddlePath hax hn hR₀).comap φ := by
  have e : ∀ q : ExtSimplex m × I,
      (D'.stretch.fieldsAt (fun v ↦ v (Fin.last _)) R₀ a₀).frame.fixed (stretchMap m q).1 =
        (D.stretch.fieldsAt (fun v ↦ v (Fin.last _)) R₀ a₀).frame.fixed
          (stretchMap l (φ q.1, q.2)).1 := fun q ↦ by
    refine DualEnds.fieldsAt_congr D'.stretch _ R₀ a₀ ?_ (by simp [stretchMap, stretchPoint])
    have := hD q.1
    simp only [DualEnds.fixed, DualEnds.stretch, Function.comp_apply, stretchMap,
      ContinuousMap.coe_mk, pushforward_stretchPoint] at this ⊢
    exact this
  refine h.isStraightFrame_stretch.saddlePath_reparam_congr h'.isStraightFrame_stretch hax hn
    (fun s a r ha hr ↦ readSlopes_apply _ (hR₀ a r ha hr) s.1)
    (fun s a r ha hr ↦ readSlopes_apply _ (hR₀ a r ha hr) s.1)
    (continuous_readSlopes (h.stretch.isDualFields_fieldsAt _ (contDiff_apply ℝ ℝ _)))
    (continuous_readSlopes (h'.stretch.isDualFields_fieldsAt _ (contDiff_apply ℝ ℝ _)))
    (((stretchMap l).prodMk (ContinuousMap.const _ 0)).comp (parameterMap φ))
    ((stretchMap m).prodMk (ContinuousMap.const _ 0)) (fun _ ↦ rfl) e fun q ↦ ?_
  refine ext_iff_mulVec.2 fun x ↦ ?_
  have el := congrArg (fun G : StraightFrame k n i 0 ↦ G.lift 0 x) (e q)
  show (R₀ a₀ * orthoBasis _) *ᵥ x = (R₀ a₀ * orthoBasis _) *ᵥ x
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact congrArg (R₀ a₀ *ᵥ ·) el

/-- **Natural functions from functions of data** which depend on the simplices alone and commute
with the maps of vertices. -/
def NaturalFunction.ofData {X : SSet.{0}} (S : SimplexData X)
    (value : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, ℝ))
    (congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → value D = value D')
    (natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
      value (S.comap f D) = (value D).comp (simplexParameter f)) : NaturalFunction X where
  value _ x := value (S.choose x)
  value_map _ _ f x s := DFunLike.congr_fun ((congr (by rw [S.toSimplex_comap, S.toSimplex_choose,
    S.toSimplex_choose])).trans (natural f (S.choose x))) s

/-- Its values at data. -/
theorem NaturalFunction.ofData_value {X : SSet.{0}} (S : SimplexData X)
    {value : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, ℝ)}
    (congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → value D = value D')
    (natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
      value (S.comap f D) = (value D).comp (simplexParameter f)) {L : SimplexCategoryᵒᵖ}
    (D : S.Data L) :
    (NaturalFunction.ofData S value congr natural).value (S.toSimplex D) = value D :=
  congr (S.toSimplex_choose _)

namespace NaturalPath

variable {p : Fin (n + 1)} {sgn : ℝ} {T : Type} [TopologicalSpace T]
  {X : SSet.{0}}

/-- **Natural paths from paths and windows of data** which depend on the simplices alone and
commute with the maps of vertices. -/
def ofData (S : SimplexData X)
    (path : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) T)
    (window : ∀ {L}, S.Data L → AxisWindow (ExtSimplex L.unop.len))
    (congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
      path D = path D' ∧ window D = window D')
    (natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
      path (S.comap f D) = (path D).comap (simplexParameter f) ∧
        window (S.comap f D) = (window D).comap (simplexParameter f))
    (hQ : ∀ {L} (D : S.Data L), (path D).IsSaddle p sgn) : NaturalPath p sgn k T X where
  path _ x := path (S.choose x)
  window _ x := window (S.choose x)
  path_map _ _ f x := ((congr (by rw [S.toSimplex_comap, S.toSimplex_choose,
    S.toSimplex_choose])).1).trans (natural f (S.choose x)).1
  window_map _ _ f x := ((congr (by rw [S.toSimplex_comap, S.toSimplex_choose,
    S.toSimplex_choose])).2).trans (natural f (S.choose x)).2
  isSaddle _ x := hQ (S.choose x)

/-- Its paths and windows at data. -/
theorem ofData_apply (S : SimplexData X)
    {path : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) T}
    {window : ∀ {L}, S.Data L → AxisWindow (ExtSimplex L.unop.len)}
    (congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
      path D = path D' ∧ window D = window D')
    (natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
      path (S.comap f D) = (path D).comap (simplexParameter f) ∧
        window (S.comap f D) = (window D).comap (simplexParameter f))
    (hQ : ∀ {L} (D : S.Data L), (path D).IsSaddle p sgn) {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (ofData S path window congr natural hQ).path (S.toSimplex D) = path D ∧
      (ofData S path window congr natural hQ).window (S.toSimplex D) = window D :=
  congr (S.toSimplex_choose _)

variable [CompactSpace T] (P : NaturalPath p sgn k T X) (f : NaturalFunction X)

/-- What the path asks of walls before zooms with bounds `f`. -/
def zoomFar : NaturalFunction X :=
  NaturalFunction.map₂ zoomFarBound continuous_zoomFarBound f P.far

/-- The numbers far enough and above a function. -/
def farAboveMargins : SmoothMargins X ℝ :=
  P.farMargins.andAbove (aboveMargins f) (fun _ _ _ _ _ hle h ↦ IsFar.mono h hle)
    fun _ ↦ isUpperSet_aboveMargins f

/-- The chosen number. -/
def farAbove : NaturalFunction X :=
  .choice (farAboveMargins P f)

/-- **It is far enough**, above the function and smooth. -/
theorem farAbove_spec ⦃L : SimplexCategoryᵒᵖ⦄ (x : X.obj L) :
    ExtSimplex.IsSmooth ((P.farAbove f).value x) ∧ ∀ s,
      IsFar p sgn (P.path x) (P.window x) s ((P.farAbove f).value x s) ∧
      f.value x s < (P.farAbove f).value x s :=
  ⟨(farAboveMargins P f).isSmooth_choice x, (farAboveMargins P f).allows_choice x⟩

end NaturalPath

end TangleGeneral.Higher
