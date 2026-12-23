import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.CompletionMap
import Canon.TensorCat.TC.Presentation.Proofs.Strings.Globular

/-!
# The globular part of a diagram and a completion

A completion of the fold Segal spaces underlying the levels of a diagram over finite pointed sets
is a strict label map out of the globular part of the diagram.

## Main definitions and results

* `Canon.GammaSpace.fromGlobular`: the map out of the globular part.
* `Canon.GammaSpace.isStrictLabelMap_fromGlobular`: it is a strict label map.
* `Canon.GammaSpace.π₀_mk_eq_of_globularInclusion`: the globular part has the components of the
  diagram.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge
open BraidedDualizability.BrTensModel

namespace Canon

open MultiSimplicialSpace

namespace GammaSpace

variable {n : ℕ}

section Hom

variable {Y Z : GammaSpace.{w} n} (f : ofGammaSpace Y ⟶ ofGammaSpace Z)

/-- A natural map between the functors on Segal's category that two diagrams give, as a map of
diagrams. -/
def ofNatural : Y ⟶ Z :=
  (toGammaSpaceOfGammaSpace Y).inv ≫ toGammaSpaceMap f ≫ (toGammaSpaceOfGammaSpace Z).hom

/-- Its values are those of the natural map. -/
theorem curry_map_ofNatural_app (m : ℕ) :
    (Functor.curry.map (ofNatural f)).app (SegalGamma.mk m) = f.app m := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  change 𝟙 _ ≫ (f.app m).app K ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

end Hom

variable {X Z : GammaSpace.{w} n} (i : ofGammaSpace X ⋙ underlyingSegal n ⟶ ofGammaSpace Z)

/-- The map out of the globular part of a diagram given by one out of the underlying fold Segal
spaces of its levels. -/
def fromGlobular : globularGamma X ⟶ Z :=
  ofNatural (completionMap i)

/-- The map out of the globular part given by a completion is a strict label map. -/
theorem isStrictLabelMap_fromGlobular (hX : IsInjectivelyFibrant X) (hZ : IsInjectivelyFibrant Z)
    (hi : ∀ m, HigherCat.IsCompletion (i.app m)) :
    IsStrictLabelMap ((Functor.curry.map (globularInclusion X)).app (SegalGamma.mk 1))
      ((Functor.curry.map (fromGlobular i)).app (SegalGamma.mk 1)) :=
  ⟨hZ.gammaLevel (SegalGamma.mk 1), _, 𝟙 _, fun _ ↦ isWeakEquivalence_id _,
    (congrArg (IsLabelMap ((Functor.curry.map (globularInclusion X)).app (SegalGamma.mk 1)))
      ((Category.comp_id _).trans (curry_map_ofNatural_app (completionMap i) 1))).mpr
        (isLabelMap_completionMap hX i hi (1 : ℕ))⟩

/-- Objects of the globular part lie in one component when their images do. -/
theorem π₀_mk_eq_of_globularInclusion {x y : ((globularGamma X).level 1).Object}
    (h : SSet.π₀.mk
        (Object.map ((Functor.curry.map (globularInclusion X)).app (SegalGamma.mk 1)) x) =
      SSet.π₀.mk
        (Object.map ((Functor.curry.map (globularInclusion X)).app (SegalGamma.mk 1)) y)) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  let s : (X.level 1).obj (op (MultiSimplex.zero n)) ⟶
      (globularSubcomplex (X.level 1) (op (MultiSimplex.zero n)) : SSet) :=
    SSet.Subcomplex.lift (𝟙 _) (by
      rintro d _ ⟨σ, rfl⟩
      exact mem_globular_zeroIndex σ)
  exact (SSet.mapπ₀_mk s x.1).symm.trans ((congrArg (SSet.mapπ₀ s) h).trans (SSet.mapπ₀_mk s y.1))

end GammaSpace

end Canon

end
