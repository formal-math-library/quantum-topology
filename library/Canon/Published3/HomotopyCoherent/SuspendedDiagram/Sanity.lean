/-
Tests for the suspension of a homotopy coherent diagram.
-/
import Canon.Lemmas.Burnside.CubeConstant
import Canon.Lemmas.Links3.HomotopyCoherent.ChainProduct
import Canon.Published3.HomotopyCoherent.SuspendedDiagram

/-!
# Tests for the suspension of a homotopy coherent diagram

* The maps of the suspended diagram on points; at fixed parameters they are the images of the maps
  of the diagram under the suspension functor of pointed spaces.
* Examples: the suspension of the diagram of a pointed space with its identity maps is that of the
  suspended space; a suspended diagram on the chain `0 < 1 < 2` that does not commute.
-/

namespace Published3.SuspendedDiagram.Sanity

universe v u w

open CategoryTheory HomotopyCoherentDiagram PointedTopCat

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {pt : ∀ c, X c} (G : HomotopyCoherentDiagram X pt)

/-- The maps of the suspended diagram keep the height in the suspension. -/
theorem suspensionDiagram_map_mk {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a : X x) (s : unitInterval) :
    (suspensionDiagram G).map p (t, Quot.mk _ (a, s)) = Quot.mk _ (G.map p (t, a), s) :=
  rfl

/-- At fixed parameters the map of a sequence of morphisms in the suspended diagram is the image of
its map under the suspension functor. -/
theorem suspensionDiagram_map {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval)
    (f : PointedTopCat.of (X x) (pt x) ⟶ PointedTopCat.of (X y) (pt y))
    (hf : ∀ a, f.right.hom a = G.map p (t, a))
    (z : (suspension.obj (PointedTopCat.of (X x) (pt x))).right) :
    (suspensionDiagram G).map p (t, z) = (suspension.map f).right.hom z := by
  induction z using Quot.ind with
  | mk a => exact (congrArg (fun b => Quot.mk _ (b, a.2)) (hf a.1)).symm

/-- Example. The suspension of the diagram of a pointed space with its identity maps is the diagram
of the suspension with its identity maps. -/
theorem suspensionDiagram_const (n : ℕ) (Y : Type w) [TopologicalSpace Y] (y : Y)
    {v w : Burnside.Cube n} (p : Quiver.Path v w) (t : Fin (p.length - 1) → unitInterval)
    (z : (suspension.obj (PointedTopCat.of Y y)).right) :
    (suspensionDiagram (Burnside.Cube.constDiagram n Y y)).map p (t, z) =
      (Burnside.Cube.constDiagram n (suspension.obj (PointedTopCat.of Y y)).right
        (suspension.obj (PointedTopCat.of Y y)).pt).map p (t, z) := by
  induction z using Quot.ind with
  | mk a => rfl

/-- Example. On the chain `0 < 1 < 2` there is a homotopy coherent diagram of unit intervals, based
at `0`, whose suspension sends `[a, s]` to `[t a, s]` along the sequence `0 < 1 < 2`, where `t` is
the parameter. -/
theorem exists_suspensionDiagram_map_eq :
    ∃ (D : HomotopyCoherentDiagram (fun _ : Fin 3 => unitInterval) fun _ => 0)
      (p : Quiver.Path (0 : Fin 3) 2), p.length = 2 ∧ ∀ t a s : unitInterval,
        (suspensionDiagram D).map p (fun _ => t, Quot.mk _ (a, s)) = Quot.mk _ (t * a, s) := by
  obtain ⟨D, p, hp, hD⟩ := exists_coherentDiagram_map_eq_mul
  exact ⟨D, p, hp, fun t a s => congrArg (fun b => Quot.mk _ (b, s)) (hD (fun _ => t) a)⟩

end Published3.SuspendedDiagram.Sanity
