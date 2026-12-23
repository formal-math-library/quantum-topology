/-
The free-stabilisation map of Heegaard Floer complexes.
-/
import Canon.FloerAnalysis.Domain
import Canon.Published2.FreeStabilisation.Generators
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# The free-stabilisation map

A free stabilisation of a pointed Heegaard diagram has one more lower circle, one more upper circle
and one more basepoint.  The new circles meet in two points `θ⁺` and `θ⁻`, and the generators of the
complex `CF⁻` of the new diagram are the `x ⊗ θ⁺` and `x ⊗ θ⁻`, for the generators `x` of the old
complex.  The new circles bound two small bigons without basepoints, which lead from `θ⁺` to `θ⁻`.

## Main definitions

* `Published2.FreeStabilisation.NewPair.IsTopPoint`: a common point of the new circles is `θ⁺`.
* `Published2.FreeStabilisation.NewPair.plusMap`: the map of complexes that takes `x` to `x ⊗ θ⁺`.
-/

open Set FloerAnalysis MvPolynomial

namespace Published2.FreeStabilisation.NewPair

variable {D : PointedDiagram} (P : NewPair D)

/-- The common point `θ` of the two new circles is the point `θ⁺` of **higher relative grading**:
for every generator `x` of `D` an empty embedded bigon without basepoints leads from `x ⊗ θ` to
`x ⊗ θ'`, where `θ'` is another common point.

See more: zemke-link-cobordisms-functoriality p.120
Convention: the source tells the two points apart by the relative grading, which falls by one along such a bigon. -/
def IsTopPoint (θ : ↥(range P.lower ∩ range P.upper)) : Prop :=
  ∀ x : D.Generator, ∃ (θ' : ↥(range P.lower ∩ range P.upper)) (f : D.Surface → ℤ), θ' ≠ θ ∧
    IsEmptyPolygon (range ∘ P.diagram.lower) (range ∘ P.diagram.upper) P.diagram.w 1
      (P.tensor x θ).1 (P.tensor x θ').1 f

variable {P}

/-- The **free-stabilisation map** `S⁺` from the complex `CF⁻` of a pointed Heegaard diagram `D` to
that of its free stabilisation by the pair `P` of circles.  The complexes are free modules on the
generators of the diagrams, over the polynomial rings with one variable for each basepoint.  The map
takes a generator `x` to `x ⊗ θ⁺`, and a variable to the variable of the same basepoint.

See more: zemke-link-cobordisms-functoriality p.120
Convention: the complexes for all `Spin^c` structures at once, modulo two; the new basepoint comes first, so the variable of number `i` goes to that of number `i + 1`. -/
noncomputable def plusMap (h : P.IsFree) (θ : {θ // P.IsTopPoint θ}) :
    (D.Generator →₀ MvPolynomial (Fin D.k) (ZMod 2))
      →ₛₗ[(rename (R := ZMod 2) (Fin.succ (n := D.k))).toRingHom]
        (P.diagram.Generator →₀ MvPolynomial (Fin (D.k + 1)) (ZMod 2)) where
  toFun c := (c.mapRange (rename Fin.succ) (map_zero _)).mapDomain fun x => generatorEquiv h (x, θ)
  map_add' c c' := by
    rw [Finsupp.mapRange_add (map_add _), Finsupp.mapDomain_add]
  map_smul' r c := by
    rw [Finsupp.mapRange_smul' r (rename Fin.succ r) c (map_mul _ _), Finsupp.mapDomain_smul]
    rfl

end Published2.FreeStabilisation.NewPair
