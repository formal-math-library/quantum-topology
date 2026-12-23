import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Port.Knot.CompanionTorus.NestedTubes
import Canon.Port.CompanionTorus.Statements

/-!
# The boundary torus in the closed solid torus without a set

A boundary torus read in a subset of `S¹ × ℂ` and in the subspace of the closed solid torus is
bijective on fundamental groups in both or in neither.
-/

open Function Metric Set Topology
open scoped Manifold ContDiff unitInterval

namespace Port

-- the imports of the proof put another path to the norm of `ℂ` first; the statement's is kept
attribute [local instance 10000] NormedField.toNormedCommRing
attribute [local instance 10001] Real.normedCommRing
attribute [local instance 10002] chartedSpaceSelf

/-- The closed solid torus without a set, as a subspace of the closed solid torus and as a
subspace of `S¹ × ℂ`. -/
private def solidTorusDiff (C : Set (Circle × ℂ)) :
    {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ C} ≃ₜ
      ((univ ×ˢ closedBall 0 1) \ C : Set (Circle × ℂ)) where
  toFun p := ⟨(p.1.1, (p.1.2 : ℂ)), ⟨mem_univ _, p.1.2.2⟩, p.2⟩
  invFun q := ⟨(q.1.1, ⟨q.1.2, q.2.1.2⟩), q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The boundary torus read in the closed solid torus without a set is bijective on fundamental
groups when it is so in `S¹ × ℂ`. -/
theorem exists_boundary_bijective_solidTorus {C : Set (Circle × ℂ)}
    {ι : C(Circle × Circle, ((univ ×ˢ closedBall 0 1) \ C : Set (Circle × ℂ)))}
    (hι : ∀ x, (ι x : Circle × ℂ) = (x.1, (x.2 : ℂ)))
    (hπ : ∀ x, Bijective (FundamentalGroup.map ι x)) :
    ∃ ι₀ : C(Torus, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ C}),
      (∀ x, (ι₀ x : SolidTorus) = SolidTorus.boundaryMap x) ∧
        ∀ x, Bijective (FundamentalGroup.map ι₀ x) := by
  let k : C((((univ ×ˢ closedBall 0 1) \ C : Set (Circle × ℂ))),
      {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ C}) := ((solidTorusDiff C).symm : C(_, _))
  refine ⟨k.comp ι, fun x => Prod.ext (congrArg Prod.fst (hι x) :) (Subtype.ext
    (congrArg Prod.snd (hι x) :)), fun x => ?_⟩
  have h := (FundamentalGroup.map_homeomorph_bijective (solidTorusDiff C).symm (ι x)).comp (hπ x)
  convert h using 1
  funext p
  exact FundamentalGroup.map_comp_apply _ _ _ _

end Port
