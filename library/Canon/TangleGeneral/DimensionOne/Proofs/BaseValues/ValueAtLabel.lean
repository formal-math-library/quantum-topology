import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TimedValues
import Canon.TangleGeneral.Slices.Proofs.RegularTheories

/-!
# The value at one label

The member at a vertex of the boundary values of a map constant on the base is restriction to the
copy at that vertex.  At one label the values of the configurations with intervals of time are so
restriction to the point with this label.

## Main results

* `TangleGeneral.DimensionOne.boundaryFamilies_evVertex`: members are restrictions.
* `TangleGeneral.DimensionOne.timedValues_evVertex`: the value at a label.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherBord HigherTangle HigherCat
open Canon (mapSpace)
open TangleGeneral.Labels (labelledPointMap pointFamilyMap)
open TangleGeneral.DimensionZero (apply_eq_basePoint)
open TangleGeneral.Local (Diagram evVertex insertAt)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

section Members

variable {N : ℕ} {A₀ R Q₀ Q : Diagram N} {C : NUpleSimplicialSpace.{0} N} {S : SSet.{0}}
  {g : A₀ ⟶ R} {j : Q₀ ⟶ Q} (h : Q₀ ⋙ tensorRight S ⟶ A₀) (v : Q ⋙ tensorRight S ⟶ R)
  (w : Functor.whiskerRight j (tensorRight S) ≫ v = h ≫ g)

include w in
/-- The copy at a vertex respects the bases. -/
theorem insertAt_comm (s : S _⦋0⦌) :
    j ≫ insertAt Q s ≫ v = (insertAt Q₀ s ≫ h) ≫ g := by
  rw [← Category.assoc, ← Local.whiskerRight_insertAt, Category.assoc, w, Category.assoc]

/-- **The member at a vertex of the boundary values is restriction to the copy there.** -/
theorem boundaryFamilies_evVertex (s : S _⦋0⦌) (x : C.Obj) :
    boundaryFamilies h v w x ≫ evVertex s (constFibre j x) =
      constFibreMap (insertAt Q₀ s ≫ h) (insertAt Q s ≫ v) (insertAt_comm h v w s) x := by
  refine (cancel_mono (constFibreι j x)).1 ?_
  rw [Category.assoc, ← Local.map_evVertex, constFibreMap_ι, ← Category.assoc,
    boundaryFamilies_ι, Category.assoc, Category.assoc,
    Local.tensorMapIso_hom_evVertex, ← Canon.mapSpace.precomp_comp]

end Members

variable {k : ℕ} {P : Type} [TopologicalSpace P]
  (a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))))

/-- The point with one label among those with all labels. -/
theorem insertAt_timedPointFamily (p : P) :
    insertAt _ ((extSing.vertexEquiv P).symm p) ≫ timedPointFamily a =
      (cellForget.{0} (Nat.le_add_right k 0)).inv ≫
        extendHom (labelledPointMap a p (apply_eq_basePoint a p)) ≫ withPointTime a := by
  have e : insertAt _ ((extSing.vertexEquiv P).symm p) ≫
      pointFamilyMap a (.id P) (apply_eq_basePoint a) =
      labelledPointMap a p (apply_eq_basePoint a p) :=
    Slices.representable_hom_ext ((Slices.desc_app_id (X := Labels.Labelled a)
      (Labels.labelledPoint a p (apply_eq_basePoint a p))).symm ▸ rfl)
  rw [← e]
  rfl

/-- **The value at a label is restriction to the point with this label.** -/
theorem timedValues_evVertex (C : NUpleSimplicialSpace.{0} (k + (0 + 1))) (x : C.Obj) (p : P) :
    timedValues a C x ≫ evVertex ((extSing.vertexEquiv P).symm p) _ =
      constFibreMap (insertAt _ ((extSing.vertexEquiv P).symm p) ≫ timedBoundary k _)
        (insertAt _ ((extSing.vertexEquiv P).symm p) ≫ timedPointFamily a)
        (insertAt_comm _ _ (timedBoundary_timedEmpty a) _) x :=
  boundaryFamilies_evVertex _ _ _ _ x

end TangleGeneral.DimensionOne
