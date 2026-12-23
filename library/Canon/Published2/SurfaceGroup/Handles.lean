/-
Products of handle commutators in the group of a closed oriented surface.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic

/-!
# Handles and separating curves

The closed oriented surface of genus `g` is a sphere with `g` handles.  The boundary of the `i`-th
handle, a torus with a disc removed, is represented by the commutator `⁅a i, b i⁆` of its two
generators, and the boundary of a connected piece with several handles by the product of their
commutators.

## Main definitions

* `Published2.SurfaceGroup.handleWord l`: the product of the commutators `⁅a i, b i⁆` over a list
  of handles.
* `Published2.SurfaceGroup.separatingWord g h`: the curve that separates the first `h` handles from
  the others.
-/

open commutatorElement

namespace Published2.SurfaceGroup

variable {g : ℕ}

/-- The product `⁅a i₁, b i₁⁆ ⁅a i₂, b i₂⁆ ⋯` of the commutators of the standard generators of a
surface of genus `g` over a list `i₁, i₂, …` of its handles, as a word in the free group on the
generators.  Over all handles in their order it is the relator of the group of the closed surface.

See more: standard textbooks
Convention: `⁅a, b⁆` is `a * b * a⁻¹ * b⁻¹`; the generators `a i` and `b i` have the indices `inl i` and `inr i`. -/
def handleWord (l : List (Fin g)) : FreeGroup (Fin g ⊕ Fin g) :=
  (l.map fun i =>
    ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)), FreeGroup.of (Sum.inr i)⁆).prod

/-- The word `⁅a 0, b 0⁆ ⋯ ⁅a (h - 1), b (h - 1)⁆`, the product of the commutators of the first `h`
handles of a surface of genus `g`.  It represents the standard separating simple closed curve of
genus `h`, which cuts off a subsurface of genus `h` with one boundary circle.

See more: standard textbooks
Convention: the curve is a word in the free group on the standard generators; for `h ≥ g` it is the relator of the closed surface. -/
def separatingWord (g h : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  handleWord ((List.finRange g).take h)

end Published2.SurfaceGroup
