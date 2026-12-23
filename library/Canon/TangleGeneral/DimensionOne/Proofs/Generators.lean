import Canon.TangleGeneral.Assembly.Proofs.Relative
import Canon.TangleGeneral.DimensionOne.Proofs.Composition
import Canon.TangleGeneral.Local.Proofs.Replacement

/-!
# Evaluation at the origin from the generators

Let diagrams map to the framed tangles: one with only minima, receiving the empty tangles with the
framed point attached, and one with maxima and births of pairs besides, which is seen as all
tangles.  If the second extends maps over chosen components of the first into which every map
restricts, evaluation at the origin is a weak equivalence as soon as restriction to the attached
point is one on these components.  The diagrams may carry more data than tangles, such as labels.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_evOrigin_of_generators`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherTangle
open Canon (mapSpace componentsSubcomplex)
open TangleGeneral.Local (classesOver ExtendsOver)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k n : ℕ} {C : NUpleSimplicialSpace.{0} (k + n)}
  {regular minima births : Local.Diagram (k + n)} {j : regular ⟶ minima} {t : minima ⟶ births}
  {r : births ⟶ Tang 0 k n}
  {p : pushout (representableBoundaryι (cellIndex (k + n) k) ≫
      representable.desc (Tang.pointIntervals k n))
    (representableBoundaryι (cellIndex (k + n) k)) ⟶ regular}

/-- **Evaluation at the origin from the generators.** In the cobar construction of `C`: maps
extend over the components `U` of maps out of the minima, every map restricts into them, the last
diagram is seen as all tangles, and restriction to the attached point is a weak equivalence
on `U`. -/
theorem isWeakEquivalence_evOrigin_of_generators (hC : ∀ d, SSet.KanComplex (C.obj d)) [Mono t]
    (hp : p ≫ j ≫ t ≫ r = pushout.desc (Tang.empty 0 k n)
      (representable.desc (Tang.point 0 k n)) (Tang.cellBoundary_point 0 k n).symm)
    (hall : Canon.IsWeakEquivalence (mapSpace.precomp r (Canon.InjectiveReplacement.obj C)))
    (U : Set (SSet.π₀ (mapSpace minima (Canon.InjectiveReplacement.obj C))))
    (hext : ExtendsOver _ U t)
    (hforced : ∀ y : (mapSpace births (Canon.InjectiveReplacement.obj C)) _⦋0⦌,
      SSet.π₀.mk y ∈ classesOver _ t U)
    (hbase : Canon.IsWeakEquivalence ((componentsSubcomplex _ U).ι ≫
      mapSpace.precomp (p ≫ j) (Canon.InjectiveReplacement.obj C)))
    (x : C.Obj) : IsWeakEquivalence (evOrigin k n C x) := by
  have h := isWeakEquivalence_precomp_of_generators
    (Canon.InjectiveReplacement.isInjectivelyFibrant hC) hall U hext hforced hbase
  rw [hp] at h
  refine isWeakEquivalence_evOrigin_of_attach hC ?_ x
  rw [HigherCat.Bridge.precomp_eq]
  exact (isWeakEquivalence_of_isIso _).comp
    (((HigherCat.Bridge.isWeakEquivalence_iff _).1 h).comp (isWeakEquivalence_of_isIso _))

end TangleGeneral.DimensionOne
