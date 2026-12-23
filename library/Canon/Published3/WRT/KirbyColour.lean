import Canon.Kirby.HandleSlide
import Canon.Knot.Standard
import Canon.QuantumInvariant.WRT
import Canon.RootSystem.Alcove

/-!
# Kirby colours of a simple Lie algebra

Let `𝔤` be the simple Lie algebra of the Cartan datum `C` and `D` the determinant of its Cartan
matrix.  The quantum invariant `J_L` of a framed oriented link `L` is defined when the components
carry irreducible modules `V_μ`, and is extended linearly to components that carry colours:
combinations of such modules with coefficients in `ℂ[v, v⁻¹]`.  At a root of unity `ζ`, the value
given to `v ^ (1 / D)`, some colours `Ω` give an invariant of 3-manifolds.  This file gives the
conditions on `Ω` that are used.

A colour is given by its coefficients, as in `WRT.Lie.IsStrongKirbyColor`, which joins the
conditions of this file.

## Main definitions

* `Published3.WRT.Lie.IsColouredValue C ζ L κ z`: the value at `ζ` of the invariant of the framed
  link `L` with the colours `κ`.
* `Published3.WRT.Lie.IsHandleSlideColour C ζ Ω`: the value of links with all components coloured
  by `Ω` does not depend on the orientations and is not changed by handle slides.
* `Published3.WRT.Lie.IsKirbyColour C ζ Ω`: moreover, it is not zero on the unknots with the
  framings `1` and `-1`.
* `Published3.WRT.Lie.IsStrongHandleSlideColour C ζ Ω`: a component coloured by `Ω` allows handle
  slides over it also when the other components carry other colours, of the root lattice.
-/

open scoped Manifold
open Metric QuantumGroup QuantumInvariant

noncomputable section

namespace Published3

namespace WRT

namespace Lie

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (ζ : ℂ)

/-- A *colour* is a combination `∑ Ω μ • V_μ` of finitely many irreducible modules `V_μ` of dominant
highest weight, with coefficients in `ℂ[v, v⁻¹]`. -/
def IsColour (Ω : (I → ℤ) → RatFunc ℂ) : Prop :=
  (Function.support Ω).Finite ∧ (∀ μ ∈ Function.support Ω, C.IsDominant μ) ∧
    ∀ μ, Ω μ ∈ _root_.WRT.Lie.IsStrongKirbyColor.coeffRing C

/-- The number `z` is the value `ev_ζ (J_L (κ 1, …, κ m))` of the quantum invariant of the framed
link `L` in the 3-sphere, with oriented components coloured by `κ`, at the number `ζ` in the place
of `v ^ (1 / D)`.  The invariant is the linear extension

`J_L (κ 1, …, κ m) = ∑ (∏ a, κ a (μ a)) J_L (V_{μ 1}, …, V_{μ m})`

of the invariants of `L` coloured by irreducible modules (`QuantumInvariant.IsLinkValue`), the sum
being over the families `μ` of weights that occur in the colours.

See more: habiro-le-unified-simple-lie p.91
See more: habiro-le-unified-simple-lie p.92
Convention: a relation, since the invariants of irreducible modules are given by one; `ζ` may be any number but zero, while the source fixes a root of unity. -/
def IsColouredValue {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (κ : Fin m → (I → ℤ) → RatFunc ℂ) (z : ℂ) : Prop :=
  ζ ≠ 0 ∧ (∀ a, IsColour C (κ a)) ∧ ∃ J : (Fin m → I → ℤ) → RatFunc ℂ,
    (∀ μ, (∀ a, κ a (μ a) ≠ 0) → IsLinkValue C _root_.WRT.Lie.ratParam L μ (J μ)) ∧
      z = RatFunc.eval (RingHom.id ℂ) ζ (∑ᶠ μ, (∏ a, κ a (μ a)) * J μ)

/-- The colour `Ω` of the simple Lie algebra of `C` is a *handle-slide colour* at the root of unity
`ζ`, the value of `v ^ (1 / D)`: the value `ev_ζ (J_L (Ω, …, Ω))` is an invariant of framed links
without orientation, and handle slides do not change it.

See more: habiro-le-unified-simple-lie p.92 -/
def IsHandleSlideColour (Ω : (I → ℤ) → RatFunc ℂ) : Prop :=
  C.IsSimple ∧ IsOfFinOrder ζ ∧ IsColour C Ω ∧
    ∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z z' : ℂ),
      L.IsotopicB L' ∨ Kirby.IsHandleSlide L L' → IsColouredValue C ζ L (fun _ => Ω) z →
        IsColouredValue C ζ L' (fun _ => Ω) z' → z = z'

/-- The colour `Ω` of the simple Lie algebra of `C` is a *Kirby colour* at the root of unity `ζ`,
the value of `v ^ (1 / D)`: it is a handle-slide colour, and the values `ev_ζ (J_U (Ω))` at the
unknots `U` with the framings `1` and `-1` are not zero.

See more: habiro-le-unified-simple-lie p.92 -/
def IsKirbyColour (Ω : (I → ℤ) → RatFunc ℂ) : Prop :=
  IsHandleSlideColour C ζ Ω ∧ ∀ ε : ℤˣ,
    ¬ IsColouredValue C ζ ⟨Knot.unknot.toSphere, fun _ : Fin 1 => (ε : ℤ)⟩ (fun _ => Ω) 0

/-- The colour `Ω` of the simple Lie algebra of `C` is a *strong handle-slide colour* at the root of
unity `ζ`, the value of `v ^ (1 / D)`: it is a handle-slide colour, and the value at `ζ` of a link
is not changed by a handle slide of a component over a component `j` that is coloured by `Ω`, when
all the components other than `j` carry root colours: combinations of modules `V_μ` with `μ` in the
root lattice.  The component that slides keeps its colour and its orientation.

See more: habiro-le-unified-simple-lie p.92 -/
def IsStrongHandleSlideColour (Ω : (I → ℤ) → RatFunc ℂ) : Prop :=
  IsHandleSlideColour C ζ Ω ∧
    ∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (e : Fin m ≃ Fin n) (i j : Fin m) (κ : Fin m → (I → ℤ) → RatFunc ℂ) (z z' : ℂ),
      Kirby.IsHandleSlideAt e i j L L' →
        Kirby.Codirected (L'.toLink.component (e i)) (L.toLink.component i) → κ j = Ω →
          (∀ a, a ≠ j → Function.support (κ a) ⊆ Set.range C.toWeight) →
            IsColouredValue C ζ L κ z → IsColouredValue C ζ L' (κ ∘ e.symm) z' → z = z'

end Lie

end WRT

end Published3

end
