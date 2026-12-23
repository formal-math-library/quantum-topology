/-
Pointings of the space of paths read at both ends.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.MarkedComparison
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathMarks
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Retraction

/-!
# Invariance along paths

A pointing of the paths of the cells of a presented space, out of the constant path at the label
of the vector spaces, is valid at one end exactly when it is at the other, and a 2-morphism
between two such is good at one end exactly when it is at the other.

* `BraidedDualizability.RigidField.endFunctor`, `constObj`: the two ends and the constant paths.
* `BraidedDualizability.RigidField.isValidFrom_endMarkMap_iff`, `isGoodFrom_endMarkMap_iff`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {R : SubBrTens k}

/-- The rows of the cells of the presented space. -/
theorem levelRows (P : BrTensPresentation (⊤ : SubBrTens k) A) (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace (((A.obj (1 : ℕ)).cells 1).obj a) :=
  P.complete.1.1.isSegalSpace_cells_row (by omega) a

/-- The columns of the cells of the presented space. -/
theorem levelColumns (P : BrTensPresentation (⊤ : SubBrTens k) A) (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((A.obj (1 : ℕ)).cells 1 ⋙ (evaluation _ _).obj b) :=
  P.complete.1.1.isSegalSpace_cells_column one_pos (by omega) b

variable (P) in
/-- An end of the paths, as a pseudofunctor. -/
abbrev endFunctor (i : Fin 2) :
    Pseudofunctor (MarkedBicat (pathsMarked (levelRows P) (levelColumns P)))
      (levelHomotopyBicat P.complete.1.1) :=
  (endMarkMap (levelRows P) (levelColumns P) i).pseudofunctor

variable (P) in
/-- The constant paths at an object. -/
abbrev constObj (b₀ : levelHomotopyBicat P.complete.1.1) :
    MarkedBicat (pathsMarked (levelRows P) (levelColumns P)) :=
  (constMarkMap (levelRows P) (levelColumns P)).pseudofunctor.obj b₀

/-- An end of a constant path is its point. -/
theorem endFunctor_obj_constObj (i : Fin 2) (b₀ : levelHomotopyBicat P.complete.1.1) :
    (endFunctor P i).obj (constObj P b₀) = b₀ :=
  congrArg MarkedBicat.mk (congrFun (congrArg MarkMap.marks
    (markMapComp_constMarkMap_endMarkMap (levelRows P) (levelColumns P) i)) b₀.mark)

/-- Read by an identity map of marked spaces, a pointing is valid when it is. -/
theorem isValidFrom_of_markMapId
    {H : MarkMap (isMarked_levelCells P.complete.1.1) (isMarked_levelCells P.complete.1.1)}
    (hH : H = FFT.markMapId _) {b₀ x₀ y₀ : levelHomotopyBicat P.complete.1.1}
    (hb₀ : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) = b₀)
    (hb : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) =
      H.pseudofunctor.obj b₀)
    {p : b₀ ⟶ x₀} {q : b₀ ⟶ y₀} {f : x₀ ⟶ y₀} (π : q ⟶ p ≫ f) :
    IsValidFrom P (markedComparison P.complete) R hb (imagePointing H.pseudofunctor π) ↔
      IsValidFrom P (markedComparison P.complete) R hb₀ π := by
  subst hH
  exact iff_of_eq (congrArg (IsValidFrom P (markedComparison P.complete) R hb₀)
    (FFT.mapPointing_markMapId π))

/-- Read by an identity map of marked spaces, a 2-morphism is good when it is. -/
theorem isGoodFrom_of_markMapId
    {H : MarkMap (isMarked_levelCells P.complete.1.1) (isMarked_levelCells P.complete.1.1)}
    (hH : H = FFT.markMapId _) {b₀ x₀ y₀ : levelHomotopyBicat P.complete.1.1}
    (hb₀ : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) = b₀)
    (hb : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) =
      H.pseudofunctor.obj b₀)
    {p : b₀ ⟶ x₀} {q : b₀ ⟶ y₀} {f g : x₀ ⟶ y₀} (π : q ⟶ p ≫ f) (σ : q ⟶ p ≫ g) (μ : f ⟶ g) :
    IsGoodFrom P (markedComparison P.complete) R hb (imagePointing H.pseudofunctor π)
        (imagePointing H.pseudofunctor σ) (H.pseudofunctor.map p ◁ H.pseudofunctor.map₂ μ) ↔
      IsGoodFrom P (markedComparison P.complete) R hb₀ π σ (p ◁ μ) := by
  subst hH
  have e₁ :
      imagePointing (FFT.markMapId (isMarked_levelCells P.complete.1.1)).pseudofunctor π = π :=
    FFT.mapPointing_markMapId π
  have e₂ :
      imagePointing (FFT.markMapId (isMarked_levelCells P.complete.1.1)).pseudofunctor σ = σ :=
    FFT.mapPointing_markMapId σ
  have e₃ : (FFT.markMapId (isMarked_levelCells P.complete.1.1)).pseudofunctor.map₂ μ = μ :=
    FFT.cell_markMapId μ
  rw [e₁, e₂, e₃]
  exact Iff.rfl

/-- Read by a composite that is the identity, a pointing is valid when it is. -/
theorem isValidFrom_of_markMapComp {W : SimplicialObject (SimplicialObject SSet.{u + 1})}
    {S : Type (u + 1)} {σ₁ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ₁}
    {C : MarkMap (isMarked_levelCells P.complete.1.1) h}
    {E : MarkMap h (isMarked_levelCells P.complete.1.1)}
    (hCE : FFT.markMapComp C E = FFT.markMapId _) {b₀ x₀ y₀ : levelHomotopyBicat P.complete.1.1}
    (hb₀ : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) = b₀)
    (hb : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) =
      E.pseudofunctor.obj (C.pseudofunctor.obj b₀))
    {p : b₀ ⟶ x₀} {q : b₀ ⟶ y₀} {f : x₀ ⟶ y₀} (π : q ⟶ p ≫ f) :
    IsValidFrom P (markedComparison P.complete) R hb
        (imagePointing E.pseudofunctor (imagePointing C.pseudofunctor π)) ↔
      IsValidFrom P (markedComparison P.complete) R hb₀ π :=
  (iff_of_eq (congrArg (IsValidFrom P (markedComparison P.complete) R hb)
    (FFT.mapPointing_markMapComp C E π).symm)).trans (isValidFrom_of_markMapId hCE hb₀ _ π)

/-- Read by a composite that is the identity, a 2-morphism is good when it is. -/
theorem isGoodFrom_of_markMapComp {W : SimplicialObject (SimplicialObject SSet.{u + 1})}
    {S : Type (u + 1)} {σ₁ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ₁}
    {C : MarkMap (isMarked_levelCells P.complete.1.1) h}
    {E : MarkMap h (isMarked_levelCells P.complete.1.1)}
    (hCE : FFT.markMapComp C E = FFT.markMapId _) {b₀ x₀ y₀ : levelHomotopyBicat P.complete.1.1}
    (hb₀ : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) = b₀)
    (hb : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) =
      E.pseudofunctor.obj (C.pseudofunctor.obj b₀))
    {p : b₀ ⟶ x₀} {q : b₀ ⟶ y₀} {f g : x₀ ⟶ y₀} (π : q ⟶ p ≫ f) (σ : q ⟶ p ≫ g) (μ : f ⟶ g) :
    IsGoodFrom P (markedComparison P.complete) R hb
        (imagePointing E.pseudofunctor (imagePointing C.pseudofunctor π))
        (imagePointing E.pseudofunctor (imagePointing C.pseudofunctor σ))
        (E.pseudofunctor.map (C.pseudofunctor.map p) ◁
          E.pseudofunctor.map₂ (C.pseudofunctor.map₂ μ)) ↔
      IsGoodFrom P (markedComparison P.complete) R hb₀ π σ (p ◁ μ) := by
  have e₁ : imagePointing E.pseudofunctor (imagePointing C.pseudofunctor π) =
      imagePointing (FFT.markMapComp C E).pseudofunctor π :=
    (FFT.mapPointing_markMapComp C E π).symm
  have e₂ : imagePointing E.pseudofunctor (imagePointing C.pseudofunctor σ) =
      imagePointing (FFT.markMapComp C E).pseudofunctor σ :=
    (FFT.mapPointing_markMapComp C E σ).symm
  have e₃ : E.pseudofunctor.map₂ (C.pseudofunctor.map₂ μ) =
      (FFT.markMapComp C E).pseudofunctor.map₂ μ :=
    (FFT.cell_markMapComp C E μ).symm
  rw [e₁, e₂, e₃]
  exact isGoodFrom_of_markMapId hCE hb₀ _ π σ μ

variable (i i' : Fin 2) {b₀ : levelHomotopyBicat P.complete.1.1}
  (hb₀ : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) = b₀)
  {x y : MarkedBicat (pathsMarked (levelRows P) (levelColumns P))}
  {p : constObj P b₀ ⟶ x} {q : constObj P b₀ ⟶ y} {f g : x ⟶ y}

/-- **A pointing of paths is valid at one end exactly when it is at the other.** -/
theorem isValidFrom_endMarkMap_iff (π : q ⟶ p ≫ f) :
    IsValidFrom P (markedComparison P.complete) R
        (hb₀.trans (endFunctor_obj_constObj i b₀).symm) (imagePointing (endFunctor P i) π) ↔
      IsValidFrom P (markedComparison P.complete) R
        (hb₀.trans (endFunctor_obj_constObj i' b₀).symm) (imagePointing (endFunctor P i') π) := by
  let C := constMarkMap (levelRows P) (levelColumns P)
  have : ∀ a b, (C.pseudofunctor.mapFunctor a b).EssSurj :=
    essSurj_constMarkMap (levelRows P) (levelColumns P)
  have : ∀ a b, (C.pseudofunctor.mapFunctor a b).Full :=
    full_constMarkMap (levelRows P) (levelColumns P)
  refine isValidFrom_iff_of_image C.pseudofunctor (endFunctor P i) (endFunctor P i') _ _
    (exists_equivalence_constMarkMap (levelRows P) (levelColumns P)) (fun p₀ q₀ f₀ ζ₀ => ?_) π
  exact (isValidFrom_of_markMapComp (k := k) (P := P) (R := R)
      (markMapComp_constMarkMap_endMarkMap (levelRows P) (levelColumns P) i) hb₀
      (hb₀.trans (endFunctor_obj_constObj (P := P) i b₀).symm) ζ₀).trans
    (isValidFrom_of_markMapComp (k := k) (P := P) (R := R)
      (markMapComp_constMarkMap_endMarkMap (levelRows P) (levelColumns P) i') hb₀
      (hb₀.trans (endFunctor_obj_constObj (P := P) i' b₀).symm) ζ₀).symm

/-- **A 2-morphism of paths is good at one end exactly when it is at the other.** -/
theorem isGoodFrom_endMarkMap_iff (π : q ⟶ p ≫ f) (σ : q ⟶ p ≫ g) (μ : f ⟶ g) :
    IsGoodFrom P (markedComparison P.complete) R
        (hb₀.trans (endFunctor_obj_constObj i b₀).symm) (imagePointing (endFunctor P i) π)
        (imagePointing (endFunctor P i) σ)
        ((endFunctor P i).map p ◁ (endFunctor P i).map₂ μ) ↔
      IsGoodFrom P (markedComparison P.complete) R
        (hb₀.trans (endFunctor_obj_constObj i' b₀).symm) (imagePointing (endFunctor P i') π)
        (imagePointing (endFunctor P i') σ)
        ((endFunctor P i').map p ◁ (endFunctor P i').map₂ μ) := by
  let C := constMarkMap (levelRows P) (levelColumns P)
  have : ∀ a b, (C.pseudofunctor.mapFunctor a b).EssSurj :=
    essSurj_constMarkMap (levelRows P) (levelColumns P)
  have : ∀ a b, (C.pseudofunctor.mapFunctor a b).Full :=
    full_constMarkMap (levelRows P) (levelColumns P)
  refine isGoodFrom_iff_of_image C.pseudofunctor (endFunctor P i) (endFunctor P i') _ _
    (exists_equivalence_constMarkMap (levelRows P) (levelColumns P))
    (fun p₀ q₀ f₀ g₀ ζ₀ η₀ μ₀ => ?_) π σ μ
  exact (isGoodFrom_of_markMapComp (k := k) (P := P) (R := R)
      (markMapComp_constMarkMap_endMarkMap (levelRows P) (levelColumns P) i) hb₀
      (hb₀.trans (endFunctor_obj_constObj (P := P) i b₀).symm) ζ₀ η₀ μ₀).trans
    (isGoodFrom_of_markMapComp (k := k) (P := P) (R := R)
      (markMapComp_constMarkMap_endMarkMap (levelRows P) (levelColumns P) i') hb₀
      (hb₀.trans (endFunctor_obj_constObj (P := P) i' b₀).symm) ζ₀ η₀ μ₀).symm

end BraidedDualizability.RigidField

end
