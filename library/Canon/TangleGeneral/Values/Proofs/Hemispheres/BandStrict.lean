import Canon.TangleGeneral.DimensionOne.Proofs.PairsOverPoint
import Canon.TangleGeneral.Slices.Proofs.RegularStrict
import Canon.TangleGeneral.Values.Proofs.Bridge.Summand
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeReading

/-!
# Strict and pointed maps constant on a base

The maps which are constant at an object on a base are, into an injectively fibrant diagram, the
pointed maps up to a weak equivalence which is natural in the source; read in one more direction
they are those into the truncation of the target.

## Main definitions

* `TangleGeneral.Values.strictMap`: restriction along a square.
* `TangleGeneral.Values.strictPointed i Z z`: maps constant on the base, as pointed maps.
* `TangleGeneral.Values.strictTranspose i Z z`: maps out of sources read in one more direction.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_strictPointed`, `strictMap_strictPointed`.
* `TangleGeneral.Values.isIso_strictTranspose`.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

section Pointed

variable {N : ℕ} {A₀ A B₀ B : Local.Diagram N} {i : A₀ ⟶ A} {i' : B₀ ⟶ B}

/-- Restriction of maps constant on a base along a square. -/
def strictMap (f₀ : B₀ ⟶ A₀) (f : B ⟶ A) (w : i' ≫ f = f₀ ≫ i) (Z : Local.Diagram N)
    (z : NUpleSimplicialSpace.Obj Z) : strictBased i Z z ⟶ strictBased i' Z z :=
  pullback.map _ _ _ _ (mapSpace.precomp f Z) (𝟙 _) (mapSpace.precomp f₀ Z)
    (by rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, w])
    (by rw [Category.id_comp, SSet.const_comp, precomp_constVertex])

variable (i) in
/-- Maps constant on the base, with values in the replacement. -/
def strictUnit (Z : Local.Diagram N) (z : NUpleSimplicialSpace.Obj Z) :
    strictBased i Z z ⟶ DimensionOne.constFibre (C := Z) i z :=
  pullback.map _ _ _ _ (mapSpace.postcomp A (Canon.InjectiveReplacement.unit Z)) (𝟙 _)
    (mapSpace.postcomp A₀ (Canon.InjectiveReplacement.unit Z))
    (mapSpace_precomp_postcomp _ _)
    (by
      rw [Category.id_comp, SSet.const_comp, Slices.constPoint_eq_const]
      exact congrArg SSet.const ((mapSpace.postcomp_ofHom _ _).trans
        (congrArg mapSpace.ofHom (constAt_comp (Canon.InjectiveReplacement.unit Z) z))))

variable (i) in
/-- **Maps constant on the base as pointed maps.** -/
def strictPointed (Z : Local.Diagram N) (z : NUpleSimplicialSpace.Obj Z) :
    strictBased i Z z ⟶ pointedMapSpace i Z z :=
  strictUnit i Z z ≫ DimensionOne.toPointedMapSpace z i

/-- **It is natural in the source.** -/
theorem strictMap_strictPointed (f₀ : B₀ ⟶ A₀) (f : B ⟶ A) (w : i' ≫ f = f₀ ≫ i)
    (Z : Local.Diagram N) (z : NUpleSimplicialSpace.Obj Z) :
    strictMap f₀ f w Z z ≫ strictPointed i' Z z =
      strictPointed i Z z ≫ pointedMapSpace.map f₀ f w Z z := by
  unfold strictPointed
  rw [Category.assoc, ← DimensionOne.constFibreMap_toPointedMapSpace z f₀ f w,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  unfold strictMap strictUnit DimensionOne.constFibreMap DimensionOne.constFibreι
  simp only [pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
  rw [← mapSpace_precomp_postcomp]

/-- **It is a weak equivalence** into injectively fibrant diagrams. -/
theorem isWeakEquivalence_strictPointed [Mono i] {Z : Local.Diagram N}
    (hZ : Canon.IsInjectivelyFibrant Z) (z : NUpleSimplicialSpace.Obj Z) :
    HigherCat.IsWeakEquivalence (strictPointed i Z z) := by
  have hK : ∀ d, SSet.KanComplex (Z.obj d) := hZ.kanComplex_obj
  have hR := Canon.InjectiveReplacement.isInjectivelyFibrant hK
  have := mapSpace.fibration_precomp i hZ
  have := mapSpace.fibration_precomp i hR
  have : SSet.KanComplex (mapSpace A₀ Z) := mapSpace.kanComplex hZ
  have : SSet.KanComplex (mapSpace A₀ (Canon.InjectiveReplacement.obj Z)) := mapSpace.kanComplex hR
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have h : ∀ W : Local.Diagram N,
      Canon.IsWeakEquivalence (mapSpace.postcomp W (Canon.InjectiveReplacement.unit Z)) := fun W ↦
    mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Z) hZ hR W
  refine ((Bridge.isWeakEquivalence_iff _).1 ?_).comp
    (DimensionOne.isWeakEquivalence_toPointedMapSpace z hK i)
  unfold strictUnit
  exact Canon.IsWeakEquivalence.pullback_map _ _ (h A) (Canon.IsWeakEquivalence.of_isIso (𝟙 _))
    (h A₀)

end Pointed

section Transpose

variable {N : ℕ} {A₀ A : Local.Diagram N} (i : A₀ ⟶ A) (Z : Local.Diagram (N + 1))
  (z : NUpleSimplicialSpace.Obj Z)

/-- **Maps constant on a base read in one more direction, as those into the truncation.** -/
def strictTranspose : strictBased (extendHom i) Z z ⟶
    strictBased i ((NUpleSimplicialSpace.truncation N 1).obj Z) (truncationBase Z z) :=
  pullback.map _ _ _ _
    (mapSpace.adjointIso ((appendInitAdjunction N).whiskerLeft SSet.{0}) A Z).inv (𝟙 _)
    (mapSpace.adjointIso ((appendInitAdjunction N).whiskerLeft SSet.{0}) A₀ Z).inv
    (Slices.adjointIso_inv_precomp_forget i Z).symm
    ((SSet.const_comp _ _).trans ((congrArg SSet.const
      (Slices.adjointIso_inv_ofHom_constAt A₀ Z z)).trans (Category.id_comp _).symm))

/-- It is an isomorphism. -/
instance isIso_strictTranspose : IsIso (strictTranspose i Z z) := by
  unfold strictTranspose
  exact @pullback.map_isIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Iso.isIso_inv _)
    (inferInstanceAs (IsIso (𝟙 Δ[0]))) (Iso.isIso_inv _)

end Transpose

end TangleGeneral.Values
