/-
Reversal of the components of a framed link, and isotopy of framed links without orientation.
-/
import Canon.Knot.Framed
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Framed links with components reversed

The orientation of a component of a framed link can be reversed without touching the framing: the
component is run through the other way and every point keeps its vector of the normal field.  Two
framed links without orientation are the same if they are isotopic as oriented framed links after
a reversal of some components.

## Main definitions

* `Published3.FramedLink.reorient K ε`: the framed link `K` with the components `i` for which
  `ε i = true` reversed.
* `Published3.FramedLink.UnorientedEquivalent K K'`: isotopy of unoriented framed links.
-/

open scoped Manifold ContDiff

namespace Published3.FramedLink

open Knot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The field of a framed link along a component run through `flip b` is smooth. -/
theorem contDiff_framing_flip (K : Knot.FramedLink F n) (i : Fin n) (b : Bool) :
    ContDiff ℝ ∞ fun t => K.framing i (Link.flip b t) :=
  (K.contDiff_framing' i).comp (contMDiff_iff_contDiff.1 (Link.contMDiff_flip b))

/-- The field of a framed link along a component run through `flip b` has period `2π`. -/
theorem periodic_framing_flip (K : Knot.FramedLink F n) (i : Fin n) :
    ∀ b : Bool, Function.Periodic (fun t => K.framing i (Link.flip b t)) (2 * Real.pi)
  | false => K.periodic_framing' i
  | true => fun t => by
      show K.framing i (-(t + 2 * Real.pi)) = K.framing i (-t)
      rw [neg_add, ← sub_eq_add_neg]
      exact (K.periodic_framing' i).sub_eq (-t)

/-- The field of a framed link is not tangent to a component run through `flip b`. -/
theorem framing_flip_ne_smul (K : Knot.FramedLink F n) (i : Fin n) (t c : ℝ) : ∀ b : Bool,
    K.framing i (Link.flip b t) ≠ c • deriv (fun t => K.toFun i (Link.flip b t)) t
  | false => K.not_tangent' i t c
  | true => fun h => K.not_tangent' i (-t) (-c) (h.trans (by
      show c • deriv (fun t => K.toFun i (-t)) t = _
      rw [deriv_comp_neg, smul_neg, neg_smul]))

/-- The framed link `K` with the orientation of some components reversed: for every `i` with
`ε i = true` the `i`-th component is run through by `t ↦ K i (-t)`, and the other components stay
as they are.  Every point of the link keeps its vector of the field.

See more: blanchet-hecke-algebras-modular p.12
See more: le-murakami-universal-vk p.12
Convention: any set of components may be reversed, the source's case being a single one; `ε i = true` reverses the `i`-th component, by the reversal `t ↦ -t` of its parameter, as for links. -/
noncomputable def reorient (K : Knot.FramedLink F n) (ε : Fin n → Bool) : Knot.FramedLink F n where
  toLink := K.toLink.reorient ε
  framing i t := K.framing i (Link.flip (ε i) t)
  contDiff_framing' i := contDiff_framing_flip K i (ε i)
  periodic_framing' i := periodic_framing_flip K i (ε i)
  not_tangent' i t c := framing_flip_ne_smul K i t c (ε i)

/-- Two framed links are equivalent as unoriented framed links if, after the orientation of some
components of the first has been reversed, they are isotopic as oriented framed links whose
components are not numbered.

See more: przytycki-fundamentals-kbsm p.4
See more: cdm-vassiliev-book p.32
Convention: components are neither numbered nor oriented, so a relabelling and the reversal of any of them are allowed; isotopy is that of framed links, a smooth family of them. -/
def UnorientedEquivalent (K K' : Knot.FramedLink F n) : Prop :=
  ∃ ε : Fin n → Bool, (reorient K ε).Equivalent K'

end Published3.FramedLink
