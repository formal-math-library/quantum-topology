import Canon.Other.Proofs.Braid.LabelledClosure
import Canon.Other.Proofs.Manifold.Surgery.OrientedSlide
import Canon.Other.Proofs.QuantumInvariant.ColourValue

/-!
# Strong Kirby colours for a simple Lie algebra

A colour is a combination of Weyl modules at a root of unity. It is a strong handle slide colour
when links coloured by it may be slid over one another, and also links coloured by root colours
over it; a strong Kirby colour is one that is, moreover, non-zero on the unknots framed `±1`.

## Main definitions

* `Canon.CartanDatum.IsLinkColourValue`: the value of a framed link with coloured components.
* `Canon.CartanDatum.IsHandleSlideColour`, `Canon.CartanDatum.IsStrongHandleSlideColour`.
* `Canon.CartanDatum.IsKirbyColour`, `Canon.CartanDatum.IsStrongKirbyColour`.
-/

noncomputable section

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I) (ζ : ℂˣ)

/-- `x` is the value at `v ^ (1/N) = ζ`, `N` the connection index, of the quantum invariant of a
framed oriented link whose component `k` has the colour `C k`.


-/
def IsLinkColourValue (F : SpatialFramedLink) (C : Fin F.numComponents → Colour I ℂ) (x : ℂ) :
    Prop :=
  D.IsFiniteType ∧ ∃ (n : ℕ) (β : BraidGroup n) (f : Fin n → Fin F.numComponents),
    β.IsLabelledClosure F f ∧ D.IsColourValue ζ β f C x

/-- A handle slide colour at a root of unity `ζ`, for `D` of finite type: a link with every
component of this colour has one value, which does not change when components are reversed or slid
over one another.


-/
def IsHandleSlideColour (Ω : Colour I ℂ) : Prop :=
  (D.IsFiniteType ∧ IsOfFinOrder ζ) ∧
    (∀ (F : SpatialFramedLink) (r : Fin F.numComponents → Bool) (x y : ℂ),
      D.IsLinkColourValue ζ F (fun _ => Ω) x →
        D.IsLinkColourValue ζ (F.reverseComponents r) (fun _ => Ω) y → x = y) ∧
    ∀ (F F' : SpatialFramedLink) (x y : ℂ), F.IsHandleSlide F' →
      D.IsLinkColourValue ζ F (fun _ => Ω) x → D.IsLinkColourValue ζ F' (fun _ => Ω) y → x = y

/-- A strong handle slide colour: a handle slide colour `Ω` such that, when the component `j` has
colour `Ω` and all the others root colours, sliding another component over it leaves the value as
it is.


-/
def IsStrongHandleSlideColour (Ω : Colour I ℂ) : Prop :=
  D.IsHandleSlideColour ζ Ω ∧
    ∀ (A B : SpatialFramedLink) (e : Fin A.numComponents ≃ Fin B.numComponents)
      (i j : Fin A.numComponents) (C : Fin A.numComponents → Colour I ℂ) (x y : ℂ),
      A.IsOrientedBandSlide B e i j → C j = Ω → (∀ k, k ≠ j → D.IsRootColour (C k)) →
        D.IsLinkColourValue ζ A C x → D.IsLinkColourValue ζ B (C ∘ e.symm) y → x = y

/-- A Kirby colour: a handle slide colour with non-zero value on the unknots with framing `1`
and `-1`.


-/
def IsKirbyColour (Ω : Colour I ℂ) : Prop :=
  D.IsHandleSlideColour ζ Ω ∧
    ∀ ε : ℤˣ, ∃ x : ℂ, x ≠ 0 ∧ D.IsColourValue ζ (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ))
      (fun _ => ()) (fun _ : Unit => Ω) x

/-- A strong Kirby colour: a strong handle slide colour that is a Kirby colour.


-/
def IsStrongKirbyColour (Ω : Colour I ℂ) : Prop :=
  D.IsStrongHandleSlideColour ζ Ω ∧ D.IsKirbyColour ζ Ω

end Canon.CartanDatum

end
