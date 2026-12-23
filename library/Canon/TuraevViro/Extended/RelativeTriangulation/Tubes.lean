/-
Cobordisms with tubes.
-/
import Canon.TuraevViro.Extended.TriangulatedBordism
import Mathlib.Topology.Connected.Clopen

/-!
# Cobordisms with tubes

Let `c` be a map of circles into a space `X` and `B` a part of `X` that contains them.  Every circle
is closed by a disc, and a cylinder is put on top of `B` and the discs.  Its parts over the discs
are tubes.  For a cobordism with corners whose sides are collapsed onto the circles, and its target
`B`, there is one tube for each side.

## Main definitions

* `Supplements.Tubes.WithDiscs c`: the space `X` with a disc glued to every circle.
* `Supplements.Tubes.WithTubes c B`: the same space with the cylinder over `B` and the discs.
* `Supplements.Tubes.TubedCobordism W`: the cobordism `W` with its tubes.
* `Supplements.Tubes.layer e J`: the part over a set `e` at the heights in `J`.
* `Supplements.Tubes.openDisc y`: the open disc over the circle of `y`.
* `Supplements.Tubes.openSimplex h s`: an open simplex of a triangulated space.
-/

namespace Supplements.Tubes

section

variable {X N : Type} [TopologicalSpace X] [TopologicalSpace N]

/-- The space `X` with a disc glued to every component of `N` along the map `c`.  The disc is the
cone over the component: `(y, 0)` is its centre and `(y, 1)` is the point `c y`. -/
abbrev WithDiscs (c : N → X) : Type :=
  Quot fun a b : X ⊕ N × unitInterval =>
    (∃ y, a = .inl (c y) ∧ b = .inr (y, 1)) ∨
      ∃ y, ∃ y' ∈ connectedComponent y, a = .inr (y, 0) ∧ b = .inr (y', 0)

/-- The space `X` with discs, at height `0`, and on top of it the cylinder over its part `B` and the
discs.  The tubes are the parts of the cylinder over the discs. -/
abbrev WithTubes (c : N → X) (B : Set X) : Type :=
  {x : WithDiscs c × unitInterval //
    x.2 = 0 ∨ x.1 ∈ Quot.mk _ '' (Sum.inl '' B ∪ Set.range Sum.inr)}

/-- The points over the set `e` at the heights in `J`. -/
def layer {c : N → X} {B : Set X} (e : Set (X ⊕ N × unitInterval)) (J : Set unitInterval) :
    Set (WithTubes c B) :=
  {x | x.1.1 ∈ Quot.mk _ '' e ∧ x.1.2 ∈ J}

/-- The open disc over the component of `y`. -/
def openDisc (y : N) : Set (X ⊕ N × unitInterval) :=
  Sum.inr '' (connectedComponent y ×ˢ {t | t < 1})

/-- The open simplex with the vertices `s`, in a space triangulated by `h`. -/
def openSimplex {m : ℕ} {L : AbstractSimplicialComplex (Fin m)} (h : L.stdRealization ≃ₜ X)
    (s : Finset (Fin m)) : Set (X ⊕ N × unitInterval) :=
  (fun z => Sum.inl (h z)) '' {z | ∀ i, 0 < (z : Fin m → ℝ) i ↔ i ∈ s}

end

open BordismB

variable {N : ClosedOrientedManifold 1} {S S' : BordismB (ClosedOrientedManifold.empty 1) N}

/-- The point `y` of the circles in the cobordism `W` with its sides collapsed. -/
noncomputable def circlePoint (W : TwoBordism S S') (y : N.carrier) : W.Collapsed :=
  Quot.mk _ (W.outCollar (⟨0, le_rfl⟩, (cylinderDiffeomorph N).symm (0, y)))

/-- The cobordism `W` with a tube along each side: `W` with its sides collapsed onto the circles and
every circle closed by a disc, and on top of it the cylinder over the target and the discs. -/
abbrev TubedCobordism (W : TwoBordism S S') : Type :=
  WithTubes (circlePoint W) (Set.range fun q => Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, q)))

end Supplements.Tubes
