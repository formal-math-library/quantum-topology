/-
Colourings of oriented link diagrams as colourings by the symmetric double.
-/
import Canon.Published2.SymmetricQuandle.Colouring
import Canon.Lemmas.Links2.SymmetricQuandle.UnderRule

/-!
# Colourings of oriented link diagrams by the symmetric double

A colouring of an unoriented link diagram by the symmetric double of a quandle `X` consists of an
orientation of the diagram and a colouring of the oriented diagram by `X`: the signs of the colours
tell the orientation.

## Main definitions

* `Published2.SymmetricQuandle.colouringEquivDouble`: the colourings by the quandle `X` of a diagram
  with an orientation, as colourings of the unoriented diagram by the symmetric double.
-/

open Quandles Diagram

namespace Published2.SymmetricQuandle

private theorem ite_eq_one_iff (b : Bool) : (if b then (1 : ℤˣ) else -1) = 1 ↔ b = true := by
  cases b <;> decide

private theorem ite_not (b : Bool) :
    (if (!b) = true then (1 : ℤˣ) else -1) = -if b then 1 else -1 := by
  cases b <;> rfl

private theorem decide_neg (u : ℤˣ) : decide (-u = 1) = !decide (u = 1) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private theorem ite_decide (u : ℤˣ) : (if decide (u = 1) = true then 1 else -1) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private theorem sigma_ext {X : Type*} [Quandle X] {D : PD}
    {p q : (o : D.Orientation) × D.QuandleColouring o X} (h1 : p.1.out = q.1.out)
    (h2 : p.1.loopDir = q.1.loopDir) (h3 : p.2.dart = q.2.dart) (h4 : p.2.loop = q.2.loop) :
    p = q := by
  obtain ⟨⟨out, _, _, dir⟩, Q⟩ := p
  obtain ⟨⟨out', _, _, dir'⟩, Q'⟩ := q
  obtain rfl : out = out' := h1
  obtain rfl : dir = dir' := h2
  exact congrArg (Sigma.mk _) (PD.QuandleColouring.ext h3 h4)

/-- The colourings by the quandle `X` of a diagram `D` with an orientation, *as colourings of the
unoriented diagram by the symmetric double of `X`*.  An arc that has the colour `x` in the oriented
diagram gets the colour `(x, 1)` in the direction of the orientation and the colour `(x, -1)` in the
other direction.  Every colouring of `D` by the double arises in this way from exactly one
orientation and one colouring by `X`.

See more: standard notion (Kamada and Oshiro, Homology groups of symmetric quandles and cocycle invariants of links and surface-links) -/
def colouringEquivDouble (D : PD) (X : Type*) [Quandle X] :
    (o : D.Orientation) × D.QuandleColouring o X ≃ Colouring D (flip X) where
  toFun p := {
    dart := fun d => ⟨p.2.dart d, if p.1.out d then 1 else -1⟩
    loop := fun i => ⟨p.2.loop i, if p.1.loopDir i then 1 else -1⟩
    dart_edge := fun d => Double.ext (p.2.dart_edge d) (p.1.out_edge d ▸ ite_not _)
    dart_over := fun d hd => Double.ext (p.2.dart_opp d hd) (p.1.out_opp d ▸ ite_not _)
    dart_under := fun d hd => Double.ext
      (((under_rule_iff p.1 p.2.dart_opp).1 p.2.dart_act d hd).trans
        (if_congr (ite_eq_one_iff _).symm rfl rfl)) (p.1.out_opp d ▸ ite_not _) }
  invFun C := ⟨{
      out := fun d => decide ((C.dart d).sign = 1)
      out_edge := fun d => C.dart_edge d ▸ decide_neg _
      out_opp := fun d => by
        cases hd : D.isOver d
        · exact C.dart_under d hd ▸ decide_neg _
        · exact C.dart_over d hd ▸ decide_neg _
      loopDir := fun i => decide ((C.loop i).sign = 1) }, {
      dart := fun d => (C.dart d).elt
      loop := fun i => (C.loop i).elt
      dart_edge := fun d => (Double.ext_iff.1 (C.dart_edge d)).1
      dart_opp := fun d hd => (Double.ext_iff.1 (C.dart_over d hd)).1
      dart_act := (under_rule_iff _ (f := fun d => (C.dart d).elt)
        fun d hd => (Double.ext_iff.1 (C.dart_over d hd)).1).2 fun d hd =>
          (Double.ext_iff.1 (C.dart_under d hd)).1.trans
            (if_congr decide_eq_true_iff.symm rfl rfl) }⟩
  left_inv p := sigma_ext
    (funext fun _ => Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (ite_eq_one_iff _)))
    (funext fun _ => Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (ite_eq_one_iff _))) rfl rfl
  right_inv C := Colouring.ext (funext fun _ => Double.ext rfl (ite_decide _))
    (funext fun _ => Double.ext rfl (ite_decide _))

end Published2.SymmetricQuandle
