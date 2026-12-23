/-
The suspension of a homotopy coherent diagram.
-/
import Canon.AlgebraicTopology.LoopSpace.Basic
import Canon.HomotopyCoherent.Diagram
import Mathlib.Topology.CompactOpen

/-!
# The suspension of a homotopy coherent diagram

The reduced suspensions of the spaces and of the maps of a homotopy coherent diagram of pointed
spaces form a homotopy coherent diagram.

## Main definition

* `Published3.suspensionDiagram G`: the suspension of the diagram `G`.
-/

universe v u w w'

open CategoryTheory HomotopyCoherentDiagram PointedTopCat

namespace Published3

/-- The suspension of a family of pointed maps `H t : X → Y` that is continuous in a parameter `t`
from a locally compact space: the point `[x, s]` of the suspension of `X` goes to `[H t x, s]`. -/
def suspensionFamily {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    (X : PointedTopCat.{w}) (Y : PointedTopCat.{w'}) (H : C(T × X.right, Y.right))
    (hH : ∀ t, H (t, X.pt) = Y.pt) : C(T × (suspension.obj X).right, (suspension.obj Y).right) where
  toFun z := Quot.map (fun p => (H (z.1, p.1), p.2)) (fun p q hpq =>
    have h : ∀ p, SuspensionCollapsed X.pt p → SuspensionCollapsed Y.pt (H (z.1, p.1), p.2) :=
      fun _ hp => hp.imp (fun e => (congrArg (fun x => H (z.1, x)) e).trans (hH z.1)) id
    ⟨h p hpq.1, h q hpq.2⟩) z.2
  continuous_toFun := (isQuotientMap_quot_mk (r := fun p q : X.right × unitInterval =>
      SuspensionCollapsed X.pt p ∧ SuspensionCollapsed X.pt q)).continuous_lift_prod_right
    (continuous_quot_mk.comp ((H.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {pt : ∀ c, X c}

/-- **The suspension of a homotopy coherent diagram** `G` of pointed spaces: the diagram of the
reduced suspensions of the spaces of `G`, with the suspensions of the maps of `G`, for every
sequence of composable morphisms and at all parameters.

See more: lawson-lipshitz-sarkar-burnside p.45 -/
def suspensionDiagram (G : HomotopyCoherentDiagram X pt) :
    HomotopyCoherentDiagram
      (fun c => (suspension.obj (PointedTopCat.of (X c) (pt c))).right)
      (fun c => (suspension.obj (PointedTopCat.of (X c) (pt c))).pt) where
  map {x y} p := suspensionFamily (.of (X x) (pt x)) (.of (X y) (pt y)) (G.map p) (G.map_base p)
  map_base p t := congrArg (fun a => Quot.mk _ (a, 0)) (G.map_base p t)
  map_nil x t := Quot.ind fun a => congrArg (fun b => Quot.mk _ (b, a.2)) (G.map_nil x t a.1)
  map_zero p q t := Quot.ind fun a ht =>
    congrArg (fun b => Quot.mk _ (b, a.2)) (G.map_zero p q t a.1 ht)
  map_one p f g q t := Quot.ind fun a ht =>
    congrArg (fun b => Quot.mk _ (b, a.2)) (G.map_one p f g q t a.1 ht)
  map_id_first q t := Quot.ind fun a =>
    congrArg (fun b => Quot.mk _ (b, a.2)) (G.map_id_first q t a.1)
  map_id_middle p q t := Quot.ind fun a hp hq =>
    congrArg (fun b => Quot.mk _ (b, a.2)) (G.map_id_middle p q t a.1 hp hq)
  map_id_last p t := Quot.ind fun a =>
    congrArg (fun b => Quot.mk _ (b, a.2)) (G.map_id_last p t a.1)

end Published3
