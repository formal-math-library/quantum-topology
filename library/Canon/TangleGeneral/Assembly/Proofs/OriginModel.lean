import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Tangle.Higher.Evaluation
import Canon.TangleGeneral.Assembly.Proofs.Monoidal
import Canon.TangleGeneral.Local.Proofs.Coherent

/-!
# Evaluation at the origin through a model of the tangles

Let a map send the framed tangles to a model, the empty tangles to the base of the model. If
restriction along it and along its map of bases are weak equivalences of coherent transformations
into the target, and pointed maps out of the model restrict by a weak equivalence to the
endomorphisms along the image of the framed point, then evaluation at the origin is a weak
equivalence.

## Main results

* `TangleGeneral.isWeakEquivalence_evOrigin_of_model`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherTangle HigherBord
open CartesianMonoidalCategory (toUnit toUnit_unique)

noncomputable section

namespace TangleGeneral

variable {k n : ℕ} {M₀ M : NUpleSimplicialSpace.{0} (k + n)} {C : NUpleSimplicialSpace.{0} (k + n)}

/-- The map from the boundary of the cell to the base of a model: the intervals of the framed
point followed by the map of bases. -/
abbrev modelBoundary (φ₀ : IntN (k + n) ⟶ M₀) :
    representableBoundary.{0} (cellIndex (k + n) k) ⟶ M₀ :=
  (representableBoundaryι (cellIndex (k + n) k) ≫ representable.desc (Tang.pointIntervals k n)) ≫
    φ₀

/-- The classifying map of the image of the framed point in a model. -/
abbrev modelPoint (φ : Tang 0 k n ⟶ M) : representable.{0} (cellIndex (k + n) k) ⟶ M :=
  representable.desc (Tang.point 0 k n) ≫ φ

/-- The image of the framed point in a model has its boundary in the base. -/
theorem cellBoundary_modelPoint {b : M₀ ⟶ M} (φ₀ : IntN (k + n) ⟶ M₀) (φ : Tang 0 k n ⟶ M)
    (w : Tang.empty 0 k n ≫ φ = φ₀ ≫ b) :
    representableBoundaryι (cellIndex (k + n) k) ≫ modelPoint φ = modelBoundary φ₀ ≫ b := by
  simp only [modelPoint, modelBoundary, Category.assoc]
  rw [← w, ← Category.assoc, Tang.cellBoundary_point]
  simp only [Category.assoc]

/-- Restriction along any map from the intervals to a levelwise contractible base is a weak
equivalence. -/
theorem isWeakEquivalence_precomp_intN {N : ℕ} {B : NUpleSimplicialSpace.{0} N} (φ₀ : IntN N ⟶ B)
    (hB : ∀ d, IsWeakEquivalence (toUnit (B.obj d))) {D : NUpleSimplicialSpace.{0} N}
    (hD : ∀ d, SSet.KanComplex (D.obj d)) : IsWeakEquivalence (coherentNat.precomp φ₀ D) :=
  HigherCat.Bridge.isWeakEquivalence_precomp (fun d => (hB d).of_comp_right
    ((toUnit_unique (φ₀.app d ≫ toUnit _) (toUnit ((IntN N).obj d))).symm ▸
      IntN.isWeakEquivalence_toUnit N d)) hD

/-- **Evaluation at the origin through a model.** If restriction along the map to a model and
along its map of bases are weak equivalences, and pointed maps out of the model are the
endomorphisms by restriction along the image of the framed point, then evaluation at the origin
is a weak equivalence. -/
theorem isWeakEquivalence_evOrigin_of_model {b : M₀ ⟶ M} (φ₀ : IntN (k + n) ⟶ M₀)
    (φ : Tang 0 k n ⟶ M) (w : Tang.empty 0 k n ≫ φ = φ₀ ≫ b)
    (hC : ∀ d, SSet.KanComplex (C.obj d))
    (hφ₀ : IsWeakEquivalence (coherentNat.precomp φ₀ C))
    (hφ : IsWeakEquivalence (coherentNat.precomp φ C)) (x : C.Obj)
    (h : IsWeakEquivalence (pointedMapSpace.map (modelBoundary φ₀) (modelPoint φ)
      (cellBoundary_modelPoint φ₀ φ w) C x)) :
    IsWeakEquivalence (evOrigin k n C x) := by
  rw [← pointedMapSpace.map_comp φ₀ φ w _ _ (Tang.cellBoundary_point 0 k n)] at h
  exact (Local.isWeakEquivalence_pointedMap φ₀ φ w hC hφ₀ hφ x).of_comp_left h

end TangleGeneral
