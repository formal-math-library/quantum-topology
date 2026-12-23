import Canon.Published2.StructuredTangle.Framed
import Canon.Tangle.Higher.Point

/-!
# Tests for framed tangles as tangles with a structure

The isomorphism keeps the manifold and the intervals of a framed tangle, and the path of a point is
its path of planes in the framing.  For the framed point of `ℝ^r × ℝ^e` this path is constant.
-/

namespace Published2.StructuredTangle

namespace FramedSanity

open CategoryTheory HigherBord HigherTangle Opposite Simplicial

/-- The isomorphism keeps the manifold and the intervals, and the planes of a framed tangle are
those of the paths of its points. -/
theorem lift_framedIso (r e n : ℕ) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : TangSimplex r e n (fun i => (K.unop i).len) L.unop.len) :
    ∃ τ : Simplex (pathStart r e n) (fun i => (K.unop i).len) L.unop.len,
      ((framedIso r e n).hom.app K).app L σ = τ ∧ τ.I = σ.I ∧ τ.M = σ.M ∧
        ∀ s v (hv : v ∈ fibre σ.M s) (hv' : v ∈ fibre τ.M s) t,
          ((τ.struct s).lift ⟨v, hv'⟩).1 t = (σ.framing s).toFun ⟨v, hv⟩ t :=
  ⟨_, rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩

/-- The points of the framed point have the constant path at the base plane. -/
theorem lift_point (r e n : ℕ) :
    ∃ τ : Simplex (pathStart r e n) (fun i => (HigherCat.cellIndex (e + n) e i).len) 0,
      ((framedIso r e n).hom.app _).app (op ⦋0⦌) (Tang.point r e n) = τ ∧
        ∀ s x t, ((τ.struct s).lift x).1 t = basePoint r e n :=
  ⟨_, rfl, fun _ _ _ => rfl⟩

end FramedSanity

end Published2.StructuredTangle
