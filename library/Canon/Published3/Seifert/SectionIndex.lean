/-
The indices of a section of a Seifert fibration.
-/
import Canon.Manifold3.FibredTube

/-!
# Sections of a Seifert fibration and their indices

A section of a Seifert fibration over a part of its base picks one point of each fibre there.  If it
is given around a fibre, but not on it, it has an index at this fibre.  At a regular fibre the index
is the obstruction to extending the section; at any fibre it is minus the second number of the
Seifert pair that the section determines.

## Main definitions

* `Published3.Seifert.IsSection S A s`: the map `s` is a section over the set `A` of points of the
  base.
* `Published3.Seifert.HasSectionIndex S o s b d`: the section `s` has the index `d` at the point `b`
  of the base.
* `Published3.Seifert.sectionIndex S o s b`: the index as a number.
-/

open Manifold3
open scoped Manifold

namespace Published3.Seifert

universe u

variable {M : Type u} [TopologicalSpace M]

/-- The map `s` from the base of the Seifert fibration `S` to the 3-manifold is a **section** over
the set `A` of points of the base: on `A` it is continuous and takes each fibre to one of its
points.

See more: standard textbooks -/
def IsSection (S : SeifertFibration M) (A : Set (Quotient S.fibres)) (s : Quotient S.fibres → M) :
    Prop :=
  ContinuousOn s A ∧ ∀ b ∈ A, Quotient.mk S.fibres (s b) = b

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]

/-- The section `s`, which need not be defined at the point `b` of the base, has the **index `d`**
at `b`: there is a positive fibred solid torus `V` with the core `b` such that `s` is a section over
the other fibres of `V` and the meridian of `V` is `α Q - d H`, where `α` is the multiplicity of
`b`, `Q` is the curve in which `s` meets the boundary of `V`, and `H` is a fibre, with `Q · H = 1`
on the boundary of `V`.

The pair `(α, -d)` is thus the Seifert pair of `b` for the section `s`, and `d / α` is the part of
`b` in the Euler number.  For a regular fibre `b` the index is the number of times that `s` winds
around the fibres when one goes once around `b`.

See more: standard notion (Hansen, Reshetikhin–Turaev invariants of Seifert 3–manifolds and a rational surgery
formula, arXiv:math/0111057 (after Neumann and Raymond, 1978))
Convention: the Seifert pairs are Orlik's unnormalised ones, as in `FibredTube.HasBoundaryPair`, and the index is minus their second number; the index changes its sign with the orientation `o` of the 3-manifold. -/
def HasSectionIndex (S : SeifertFibration M) (o : Manifold.Orientation (𝓡 3) M)
    (s : Quotient S.fibres → M) (b : Quotient S.fibres) (d : ℤ) : Prop :=
  ∃ V : S.FibredTube, V.IsPositive o ∧ Quotient.mk S.fibres V.centre = b ∧
    IsSection S (Quotient.mk S.fibres '' Set.range V.toFun \ {b}) s ∧
    V.HasBoundaryPair (s '' (Quotient.mk S.fibres '' Set.range V.toFun \ {b})) (-d)

open scoped Classical in
/-- The **index** of the section `s` at the point `b` of the base, as a number: the integer `d` with
`HasSectionIndex S o s b d`, of which there is at most one.

See more: standard notion (Hansen, Reshetikhin–Turaev invariants of Seifert 3–manifolds and a rational surgery
formula, arXiv:math/0111057 (after Neumann and Raymond, 1978))
Convention: the value is `0` where `s` has no index, as when it is not a section near `b`. -/
noncomputable def sectionIndex (S : SeifertFibration M) (o : Manifold.Orientation (𝓡 3) M)
    (s : Quotient S.fibres → M) (b : Quotient S.fibres) : ℤ :=
  if h : ∃ d, HasSectionIndex S o s b d then h.choose else 0

end Published3.Seifert
