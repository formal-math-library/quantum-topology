import Canon.Topology.Knot.RibbonTangle.Functor

/-!
# Elementary ribbon tangles

A letter `(a, d)` is the end of a ribbon of colour `a` that is directed upwards (`d = true`) or
downwards (`d = false`) there. This file names the ribbon tangles on which the Reshetikhin–Turaev
functor is given: the crossings of two ribbons, the positive full twist of a ribbon, the cups and
the caps, each for all colours and directions. The bands of these tangles are the standard strips
of `Canon.Topology.Knot.RibbonTangle.Functor`. A ribbon that runs against the direction of its
strip is that strip with both parameters reversed.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.IsCrossing`: the crossings of two ribbons.
* `ComparisonTheorems.RibbonTangleFunctor.IsFullTwist`: the positive full twist of a ribbon.
* `ComparisonTheorems.RibbonTangleFunctor.IsCup`: the cups.
* `ComparisonTheorems.RibbonTangleFunctor.IsCap`: the caps.
-/

open unitInterval

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

universe w

variable {Lab : Type w}

/-- The ribbon tangle `K` goes from the word `s` at the bottom to the word `t` at the top, has no
annulus, and its bands are, in some order, the strips `g 0, …, g (n - 1)`. -/
def IsDrawnBy (K : RibbonTangle Lab) (s t : List (Lab × Bool)) {n : ℕ}
    (g : Fin n → I × I → ℝ × ℝ × ℝ) : Prop :=
  K.source = s ∧ K.target = t ∧ K.annuli = 0 ∧
    ∃ e : Fin K.bands ≃ Fin n, ∀ b p, K.toFun (.inl (b, p)) = g (e b) p

/-- The parameters, on a strip, of the point `p` of a ribbon that runs along the strip (`d = true`)
or against it (`d = false`). In the second case both parameters are reversed: the ribbon has the
opposite direction and the same preferred side. -/
def along (d : Bool) (p : I × I) : I × I :=
  if d then (p.1, p.2) else (σ p.1, σ p.2)

/-- `K` is the crossing of sign `ε` of two ribbons with the letters `x` and `y`: it goes from the
word `x y` to the word `y x`. The two ribbons face the front all the way and exchange their places
by half a turn about each other, which is right-handed for `ε = true` and left-handed for
`ε = false`. If both are directed downwards, or both upwards, this is the positive crossing for
`ε = true` and the negative one for `ε = false`.

See more: bbc-spin-modular-categories p.12
See more: cdm-vassiliev-book p.31
See more: cdm-vassiliev-book p.31
Convention: one standard tangle stands for its class; tangles are read from the bottom to the top; the sign is that of two ribbons of the same direction; for `ε = true` the ribbon from the bottom left is the nearer one to a viewer who sees `x` grow to the right and `z` upwards, whatever the directions are. -/
def IsCrossing (K : RibbonTangle Lab) (ε : Bool) (x y : Lab × Bool) : Prop :=
  IsDrawnBy K [x, y] [y, x] fun i p => RibbonTangle.stdCrossPoint ε i (![x.2, y.2] i) (p.1, p.2)

/-- `K` is the positive full twist of a ribbon with the letter `x`: the core of the ribbon is
vertical, and on the way up the ribbon makes one full right-handed turn about it.

See more: bbc-spin-modular-categories p.12
See more: habiro-bottom-tangles p.16
See more: douglas-quantum-traces-sl p.55
Convention: one standard tangle stands for its class; positive means right-handed, as for a positive kink: on the way up the ribbon turns from the direction of `x` towards that of `y`, whatever its own direction is; tangles are read from the bottom to the top. -/
def IsFullTwist (K : RibbonTangle Lab) (x : Lab × Bool) : Prop :=
  IsDrawnBy K [x] [x] fun (_ : Fin 1) p => RibbonTangle.stdTwistPoint (along x.2 p)

/-- `K` is the cup with the letter `x` on the left: a single untwisted ribbon in the plane `y = 0`
with both ends at the top, from the empty word to `x` followed by the letter of the same colour and
the opposite direction. The ribbon runs from the left to the right if `x` is directed downwards, and
from the right to the left if `x` is directed upwards.

See more: bbc-spin-modular-categories p.12
See more: cdm-vassiliev-book p.31
See more: cdm-vassiliev-book p.31
Convention: one standard tangle stands for its class; tangles are read from the bottom to the top, so a cup has no end at the bottom and both ends at the top. -/
def IsCup (K : RibbonTangle Lab) (x : Lab × Bool) : Prop :=
  IsDrawnBy K [] [x, (x.1, !x.2)] fun (_ : Fin 1) p => RibbonTangle.stdCupPoint (along (!x.2) p)

/-- `K` is the cap with the letter `x` on the right: a single untwisted ribbon in the plane `y = 0`
with both ends at the bottom, to the empty word from `x` preceded by the letter of the same colour
and the opposite direction. The ribbon runs from the left to the right if `x` is directed downwards,
and from the right to the left if `x` is directed upwards.

See more: bbc-spin-modular-categories p.12
See more: cdm-vassiliev-book p.31
See more: cdm-vassiliev-book p.31
Convention: one standard tangle stands for its class; tangles are read from the bottom to the top, so a cap has both ends at the bottom and no end at the top. -/
def IsCap (K : RibbonTangle Lab) (x : Lab × Bool) : Prop :=
  IsDrawnBy K [(x.1, !x.2), x] [] fun (_ : Fin 1) p => RibbonTangle.stdCapPoint (along (!x.2) p)

end ComparisonTheorems.RibbonTangleFunctor

end
