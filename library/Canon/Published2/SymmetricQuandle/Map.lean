/-
Push-forward of colourings along homomorphisms of symmetric quandles.
-/
import Canon.Published2.SymmetricQuandle.Colouring

/-!
# Push-forward of colourings

A homomorphism of quandles that commutes with the good involutions carries the colourings of an
unoriented link diagram by the first quandle to colourings by the second one.

## Main definitions

* `Published2.SymmetricQuandle.Colouring.map f hf C`: the push-forward of the colouring `C`.
-/

open Quandles Diagram

namespace Published2.SymmetricQuandle

variable {X Y : Type*} [Quandle X] [Quandle Y] {D : PD} {ρ : GoodInvolution X}
  {σ : GoodInvolution Y}

/-- The *push-forward of a colouring* `C` of an unoriented link diagram by a quandle `X` with a good
involution `ρ`, along a homomorphism `f` of symmetric quandles from `X` to a quandle `Y` with a good
involution `σ`, that is, with `f (ρ x) = σ (f x)`: every colour `x` is replaced by `f x`.

See more: standard notion (Kamada and Oshiro, Homology groups of symmetric quandles and cocycle invariants of links and surface-links)
See more: kamada-knot-invariants-derived p.4
Convention: the second source describes a colouring as a homomorphism from the quandle of the diagram; the push-forward is its composition with `f`. -/
def Colouring.map (f : X →◃ Y) (hf : ∀ x, f (ρ x) = σ (f x)) (C : Colouring D ρ) :
    Colouring D σ where
  dart d := f (C.dart d)
  loop i := f (C.loop i)
  dart_edge d := by rw [C.dart_edge, hf]
  dart_over d hd := by rw [C.dart_over d hd, hf]
  dart_under d hd := by rw [C.dart_under d hd, hf, f.map_act]

end Published2.SymmetricQuandle
