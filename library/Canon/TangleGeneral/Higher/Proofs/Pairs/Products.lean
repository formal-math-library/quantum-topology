import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.TangleGeneral.Local.Proofs.PointedTensor
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# Products of diagrams with simplicial sets

Taking the product with a space of parameters preserves pushouts and locality.

Both statements are in `CobordismLow.DimensionTwo.Proofs.Generation.PairShape` for diagrams with a
monoidal direction.

## Main results

* `TangleGeneral.Local.isPushout_whiskerRight`, `TangleGeneral.Local.IsLocal.whiskerRight_tensor`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ}

/-- Products with parameters keep pushouts. -/
theorem isPushout_whiskerRight {A B C D : Diagram N} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D}
    {k : C ⟶ D} (sq : IsPushout f g h k) (S : SSet.{0}) :
    IsPushout (Functor.whiskerRight f (tensorRight S)) (Functor.whiskerRight g (tensorRight S))
      (Functor.whiskerRight h (tensorRight S)) (Functor.whiskerRight k (tensorRight S)) :=
  sq.map ((Functor.whiskeringRight _ _ _).obj (tensorRight S))

/-- **A local map times parameters is local**: maps out of the product are families of maps. -/
theorem IsLocal.whiskerRight_tensor {X Y : Diagram N} {α : X ⟶ Y} (h : IsLocal α) (S : SSet.{0}) :
    IsLocal (Functor.whiskerRight α (tensorRight S)) := fun Z hZ ↦ by
  have := hZ.kanComplex_mapSpace X
  have := hZ.kanComplex_mapSpace Y
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isIso (tensorMapIso X Z S).hom)).1 ?_
  rw [precomp_tensorMapIso]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp
    (CobordismLow.Local.isWeakEquivalence_ihom_map S (h Z hZ))

end TangleGeneral.Local
