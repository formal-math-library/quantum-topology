/-
Powers of Segal bisimplicial spaces by simplices.
-/
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PowerPoints
import Canon.PrTensor.Presentation.Proofs.Model4.Small.HoSmall

/-!
# Powers by simplices

A standard simplex is contractible, so a Kan complex is weakly equivalent to its power by a
simplex, along the constant families. Hence the power by a simplex of a bisimplicial space with
Segal rows and columns has Segal rows and columns, its pinned space is marked, restrictions
between powers by simplices are levelwise weak equivalences, and powers keep the maps which
exhibit a level as a finite product.

## Main results

* `BraidedDualizability.FFT.isWeakEquivalence_stdSimplex_map`
* `BraidedDualizability.FFT.isSegalSpace_powerSpace_row`, `isSegalSpace_powerSpace_column`
* `BraidedDualizability.FFT.isWeakEquivalence_powerRestrict_app`
* `BraidedDualizability.FFT.isWeakEquivalence_lift_power`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge Limits
open BraidedDualizability.BrTensModel.Small (simplexContraction ι₀_simplexContraction
  ι₁_simplexContraction)

namespace BraidedDualizability.FFT

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {K K' : SSet.{u}}

/-- A standard simplex is weakly contractible. -/
theorem isWeakEquivalence_stdSimplex_from (n : ℕ) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) :=
  isWeakEquivalence_of_contraction (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last n))) _
    (homotopyOfEnds (simplexContraction n) (ι₀_simplexContraction n)
      ((ι₁_simplexContraction n).trans (SSet.comp_const _ _).symm))

/-- Every map of standard simplices is a weak equivalence. -/
theorem isWeakEquivalence_stdSimplex_map {n m : ℕ} (f : (Δ[n] : SSet.{u}) ⟶ Δ[m]) :
    IsWeakEquivalence f :=
  (isWeakEquivalence_stdSimplex_from m).of_comp_right (by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (f ≫ _) (SSet.stdSimplex.isTerminalObj₀.from Δ[n])]
    exact isWeakEquivalence_stdSimplex_from n)

/-- The constant families. -/
abbrev constFamily (K Z : SSet.{u}) : Z ⟶ (ihom K).obj Z :=
  MonoidalClosed.curry (snd K Z)

/-- Constant families are natural in the values. -/
theorem constFamily_naturality (K : SSet.{u}) {Z Z' : SSet.{u}} (f : Z ⟶ Z') :
    f ≫ constFamily K Z' = constFamily K Z ≫ (ihom K).map f := by
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right, whiskerLeft_snd]

/-- Constant families are natural in the parameter. -/
theorem constFamily_pre (κ : K' ⟶ K) (Z : SSet.{u}) :
    constFamily K Z ≫ (MonoidalClosed.pre κ).app Z = constFamily K' Z := by
  rw [MonoidalClosed.curry_pre_app, whiskerRight_snd]

/-- The constant families over a point. -/
theorem isIso_constFamily_zero (Z : SSet.{u}) : IsIso (constFamily (Δ[0] : SSet.{u}) Z) := by
  refine ⟨lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev Δ[0]).app Z, ?_, ?_⟩
  · rw [comp_lift_assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
      (constFamily (Δ[0] : SSet.{u}) Z ≫ SSet.stdSimplex.isTerminalObj₀.from _)
      (SSet.stdSimplex.isTerminalObj₀.from Z), Category.comp_id]
    have h : lift (SSet.stdSimplex.isTerminalObj₀.from Z) (constFamily (Δ[0] : SSet.{u}) Z) =
        lift (SSet.stdSimplex.isTerminalObj₀.from Z) (𝟙 Z) ≫
          Δ[0] ◁ constFamily (Δ[0] : SSet.{u}) Z := by simp
    rw [h, Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, lift_snd]
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
      MonoidalClosed.uncurry_id_eq_ev, ← Category.assoc]
    refine (congrArg (· ≫ (ihom.ev Δ[0]).app Z) ?_).trans (Category.id_comp _)
    exact hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

/-- A Kan complex is weakly equivalent to its power by a simplex. -/
theorem isWeakEquivalence_constFamily (n : ℕ) (Z : SSet.{u}) [SSet.KanComplex Z] :
    IsWeakEquivalence (constFamily (Δ[n] : SSet.{u}) Z) := by
  have := isIso_constFamily_zero Z
  rw [← constFamily_pre (SSet.stdSimplex.isTerminalObj₀.from Δ[n]) Z]
  exact (isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_stdSimplex_from n).pre_app Z)

/-- The map of a bisimplicial space to a power, by constant families. -/
noncomputable def powerConst (K : SSet.{u}) (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    Y ⟶ powerSpace K Y where
  app a :=
    { app b := constFamily K ((Y.obj a).obj b)
      naturality _ _ θ := constFamily_naturality K ((Y.obj a).map θ) }
  naturality _ _ θ := NatTrans.ext (funext fun b => constFamily_naturality K ((Y.map θ).app b))

/-- Powers by simplices of Segal rows are Segal. -/
theorem isSegalSpace_powerSpace_row (hY : ∀ a, IsSegalSpace (Y.obj a)) (n : ℕ)
    (a : SimplexCategoryᵒᵖ) : IsSegalSpace ((powerSpace Δ[n] Y).obj a) := by
  have : ∀ b, SSet.KanComplex ((Y.obj a).obj b) := (hY a).kanComplex_obj
  exact (isSegalSpace_iff_of_isWeakEquivalence ((powerConst Δ[n] Y).app a)
    (fun m => isWeakEquivalence_constFamily n ((Y.obj a) _⦋m⦌)) (fun m => this (op ⦋m⦌))
    fun m => inferInstanceAs (SSet.KanComplex ((ihom Δ[n]).obj ((Y.obj a) _⦋m⦌)))).1 (hY a)

/-- Powers by simplices of Segal columns are Segal. -/
theorem isSegalSpace_powerSpace_column (hY : ∀ a, IsSegalSpace (Y.obj a))
    (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) (n : ℕ) (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (powerSpace Δ[n] Y ⋙ (evaluation _ _).obj b) := by
  have : ∀ a, SSet.KanComplex ((Y.obj a).obj b) := fun a => (hY a).kanComplex_obj b
  exact (isSegalSpace_iff_of_isWeakEquivalence
    (Functor.whiskerRight (powerConst Δ[n] Y) ((evaluation _ _).obj b))
    (fun m => isWeakEquivalence_constFamily n ((Y _⦋m⦌).obj b)) (fun m => this (op ⦋m⦌))
    fun m => inferInstanceAs (SSet.KanComplex ((ihom Δ[n]).obj ((Y _⦋m⦌).obj b)))).1 (hc b)

/-- The pinned power by a simplex is marked. -/
theorem isMarked_pinned_powerSpace (hY : ∀ a, IsSegalSpace (Y.obj a))
    (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) (n : ℕ) :
    IsMarked (pinnedMark (powerSpace Δ[n] Y)) :=
  isMarked_pinned (isSegalSpace_powerSpace_row hY n) (isSegalSpace_powerSpace_column hY hc n)

/-- Restriction of powers along a weak equivalence is a levelwise weak equivalence. -/
theorem isWeakEquivalence_powerRestrict_app {κ : K' ⟶ K} (hκ : IsWeakEquivalence κ)
    (hY : ∀ a, IsSegalSpace (Y.obj a)) (a b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((powerRestrict κ Y).app a).app b) :=
  have := (hY a).kanComplex_obj b
  hκ.pre_app ((Y.obj a).obj b)

/-- Powers by simplices keep weak equivalences of Kan complexes. -/
theorem isWeakEquivalence_ihom_map (n : ℕ) {Z Z' : SSet.{u}} [SSet.KanComplex Z]
    [SSet.KanComplex Z'] {f : Z ⟶ Z'} (hf : IsWeakEquivalence f) :
    IsWeakEquivalence ((ihom (Δ[n] : SSet.{u})).map f) :=
  (isWeakEquivalence_constFamily n Z).of_comp_left
    (constFamily_naturality (Δ[n] : SSet.{u}) f ▸ hf.comp (isWeakEquivalence_constFamily n Z'))

/-- Powers by simplices keep maps exhibiting a Kan complex as a product of Kan complexes. -/
theorem isWeakEquivalence_lift_power (n : ℕ) {ι : Type} [Finite ι] {Z : SSet.{u}}
    [SSet.KanComplex Z] {W : ι → SSet.{u}} [∀ i, SSet.KanComplex (W i)] (f : ∀ i, Z ⟶ W i)
    (hf : IsWeakEquivalence (Pi.lift f)) :
    IsWeakEquivalence (Pi.lift fun i => (ihom (Δ[n] : SSet.{u})).map (f i)) := by
  have : SSet.KanComplex (∏ᶜ W) := kanComplex_pi W
  rw [← map_lift_piComparison]
  exact (isWeakEquivalence_ihom_map n hf).comp (isWeakEquivalence_of_isIso _)

end BraidedDualizability.FFT
