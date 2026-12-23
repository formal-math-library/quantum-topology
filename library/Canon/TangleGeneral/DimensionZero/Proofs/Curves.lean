import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.TangleGeneral.DimensionZero.Proofs.Labelled

/-!
# The space of curves

The curves in `ℝ^d` over the standard simplices form a simplicial set which straight lines
contract onto the origin.

## Main definitions

* `TangleGeneral.DimensionZero.curveSpace d`: the simplicial set of curves, with its origin.

## Main results

* `TangleGeneral.DimensionZero.isWeakEquivalence_originLift`: curves do not change a product.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open Canon (TopologicalSimplex)
open Canon.TopologicalSimplex (affinePoint)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionZero

variable {d q m : ℕ}

/-- The simplicial set of curves in `ℝ^d` over the standard simplices. -/
def curveSpace (d : ℕ) : SSet.{0} where
  obj L := Curve d L.unop.len
  map f := TypeCat.ofHom (Curve.pull fun k => stdSimplex.vertex (f.unop.toOrderHom k))
  map_id L := by
    ext c : 3
    exact Curve.pull_vertices c
  map_comp f g := by
    ext c : 3
    refine Eq.trans ?_ (Curve.pull_pull _ _ c).symm
    simp

/-- The origin as a point of the space of curves. -/
def curveOrigin (d : ℕ) : (curveSpace d) _⦋0⦌ := Curve.const 0 0

/-- The affine function on the standard simplex with given values at the vertices. -/
def vertexInterpolation (v : Fin (q + 1) → ℝ) (t : TopologicalSimplex q) : ℝ :=
  ∑ j, t.1 j * v j

/-- An affine function pulls back along a vertex map to the affine function of the pulled back
values. -/
theorem vertexInterpolation_comp (f : Fin (m + 1) → Fin (q + 1)) (v : Fin (q + 1) → ℝ)
    (t : TopologicalSimplex m) :
    vertexInterpolation v (affinePoint (fun k => stdSimplex.vertex (f k)) t) =
      vertexInterpolation (fun k => v (f k)) t := by
  simp only [vertexInterpolation, affinePoint]
  simp [Finset.sum_apply, Finset.sum_mul, Finset.sum_comm (γ := Fin (q + 1)), Pi.single_apply]

/-- A curve shrunk towards the origin by an affine function. -/
def Curve.shrink (v : Fin (q + 1) → ℝ) (c : Curve d q) : Curve d q where
  toFun t := (1 - vertexInterpolation v t) • c.toFun t
  exists_smooth := by
    obtain ⟨G, hG, e⟩ := c.exists_smooth
    exact ⟨fun z => (1 - ∑ j, z j * v j) • G z, (by fun_prop : ContDiff ℝ ∞ fun z :
      Fin (q + 1) → ℝ => 1 - ∑ j, z j * v j).smul hG, fun t => by rw [← e t]; rfl⟩

/-- The straight lines to the origin, as a homotopy. -/
def curveContraction (d : ℕ) : curveSpace d ⊗ (Δ[1] : SSet.{0}) ⟶ curveSpace d where
  app L := TypeCat.ofHom fun p =>
    Curve.shrink (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) p.1
  naturality L L' f := by
    ext p : 3
    refine Curve.ext (funext fun t => ?_)
    exact congrArg (fun w : ℝ => (1 - w) • p.1.toFun _) (vertexInterpolation_comp
      f.unop.toOrderHom
      (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) t).symm

/-- The curves are contracted onto the origin. -/
def curveHomotopy (d : ℕ) :
    SSet.Homotopy (𝟙 (curveSpace d)) (SSet.const (curveOrigin d)) where
  h := curveContraction d
  h₀ := by
    ext L c : 4
    refine Curve.ext (funext fun t => ?_)
    change (1 - vertexInterpolation (fun _ => ((0 : ℕ) : ℝ)) t) • c.toFun t = c.toFun t
    simp [vertexInterpolation]
  h₁ := by
    ext L c : 4
    refine Curve.ext (funext fun t => ?_)
    change (1 - vertexInterpolation (fun _ => ((1 : ℕ) : ℝ)) t) • c.toFun t = 0
    rw [show vertexInterpolation (fun _ => ((1 : ℕ) : ℝ)) t = 1 by
      simp only [vertexInterpolation, Nat.cast_one, mul_one]
      exact stdSimplex.sum_eq_one t]
    simp
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The inclusion of a simplicial set at the origin of the curves. -/
def originLift (d : ℕ) (S : SSet.{0}) : S ⟶ curveSpace d ⊗ S :=
  lift (SSet.const (curveOrigin d)) (𝟙 S)

/-- The inclusion at the origin is a weak equivalence. -/
theorem isWeakEquivalence_originLift (d : ℕ) (S : SSet.{0}) :
    HigherCat.IsWeakEquivalence (originLift d S) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (snd _ _) ?_ ?_
  · rw [originLift, lift_snd]
  · refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (?_ : SSet.Homotopy (𝟙 _) (snd _ _ ≫ originLift d S))).symm
    exact
      { h := lift ((fst (curveSpace d) S ▷ Δ[1]) ≫ curveContraction d)
          (fst _ _ ≫ snd (curveSpace d) S)
        h₀ := by
          refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun z => ?_)
          obtain ⟨c, s⟩ := z
          refine Prod.ext ?_ rfl
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (curveHomotopy d).h₀ L) c
        h₁ := by
          refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun z => ?_)
          obtain ⟨c, s⟩ := z
          refine Prod.ext ?_ rfl
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (curveHomotopy d).h₁ L) c
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩ <;> exact hx.elim }

end TangleGeneral.DimensionZero
