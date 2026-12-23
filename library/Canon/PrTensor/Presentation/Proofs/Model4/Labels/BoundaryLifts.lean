import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Diagram

/-!
# Lifts relative to the boundary of a square

For labels to exhaust the spaces of morphisms the boundary of a square must be movable exactly.
Isomorphisms of two opposite sides that fix the corners lift to isomorphisms fixing the other two
sides; isomorphisms of the two ends of a string on a square that fix all sides lift likewise; and
strings on two opposite sides with constant ends lift to an invertible string with constant other
sides.

* `BraidedDualizability.BrTensModel.GridDiagram.HasBoundaryLifts`
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.GridDiagram

variable (G : GridDiagram.{w})

/-- Isomorphisms and strings given on the boundary of a square over one point lift, keeping the
rest of the boundary. -/
structure HasBoundaryLifts : Prop where
  /-- Isomorphisms of the sides in the second direction which fix their ends lift to one fixing
  the sides in the first direction. -/
  exists_lift_sides {l : ℕ} (x : G.cat 1 1 1 l) (y : Fin 2 → G.cat 1 1 0 l)
    (e : ∀ i : Fin 2, (G.restrQ 1 1 (SimplexCategory.δ i) l).obj x ≅ y i)
    (he : ∀ i, FixesP (e i).hom) :
    ∃ (x' : G.cat 1 1 1 l) (u : x ≅ x'), FixesP u.hom ∧
      ∀ i : Fin 2, (G.restrQ 1 1 (SimplexCategory.δ i) l).obj x' = y i ∧
        HEq ((G.restrQ 1 1 (SimplexCategory.δ i) l).map u.hom) (e i).hom
  /-- Isomorphisms of the ends of a string on a square which fix the sides lift to one fixing the
  sides. -/
  exists_lift_ends (x : G.cat 1 1 1 1) (y : Fin 2 → G.cat 1 1 1 0)
    (e : ∀ i : Fin 2, (G.restrS 1 1 1 (SimplexCategory.δ i)).obj x ≅ y i)
    (hP : ∀ i, FixesP (e i).hom) (hQ : ∀ i, FixesQ (e i).hom) :
    ∃ (x' : G.cat 1 1 1 1) (u : x ≅ x'), FixesP u.hom ∧ FixesQ u.hom ∧
      ∀ i : Fin 2, (G.restrS 1 1 1 (SimplexCategory.δ i)).obj x' = y i ∧
        HEq ((G.restrS 1 1 1 (SimplexCategory.δ i)).map u.hom) (e i).hom
  /-- Strings starting at two opposite sides of a square, constant on the corners, lift to an
  invertible string starting at the square which is constant on the other two sides. -/
  exists_lift_invertible_sides (x : G.cat 1 1 1 0) (e : Fin 2 → G.cat 1 1 0 1)
    (z : Fin 2 → G.cat 1 0 0 0)
    (hx : ∀ j : Fin 2, (G.restrP 1 (SimplexCategory.δ j) 1 0).obj x =
      (G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (z j))
    (he : ∀ i j : Fin 2, (G.restrP 1 (SimplexCategory.δ j) 0 1).obj (e i) =
      (G.restrS 1 0 0 (SimplexCategory.σ 0)).obj (z j))
    (hs : ∀ i : Fin 2, (G.restrS 1 1 0 (SimplexCategory.δ 1)).obj (e i) =
      (G.restrQ 1 1 (SimplexCategory.δ i) 0).obj x) :
    ∃ f : G.cat 1 1 1 1,
      Universe.IsInvertibleString (G.column (Canon.SegalGamma.mk 1) (op ⦋1⦌) (op ⦋1⦌)) f ∧
        (G.restrS 1 1 1 (SimplexCategory.δ 1)).obj f = x ∧
        (∀ i : Fin 2, (G.restrQ 1 1 (SimplexCategory.δ i) 1).obj f = e i) ∧
        ∀ j : Fin 2, (G.restrP 1 (SimplexCategory.δ j) 1 1).obj f =
          (G.restrS 1 0 1 (SimplexCategory.σ 0)).obj
            ((G.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (z j))

end BraidedDualizability.BrTensModel.GridDiagram
