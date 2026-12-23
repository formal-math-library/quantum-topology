/-
The covectors of an arrangement of affine functions, and their separation sets.
-/
import Canon.Published2.Arrangement.SignVector

/-!
# Covectors

The sign vectors of the points of a real vector space with respect to affine functions are the
covectors of the arrangement.  Two covectors are separated by the hyperplanes that have them on
different sides.

## Main definitions

* `Published2.Arrangement.covectors f U`: the sign vectors of the points of `U`.
* `Published2.Arrangement.separationSet σ τ`: the hyperplanes that separate two cells.
-/

namespace Published2.Arrangement

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **covectors** of the affine functions `f i` on the set `U`: the sign vectors of the points
of `U`.  They stand for the cells of the arrangement that meet `U`.

Original citation: Björner, Las Vergnas, Sturmfels, White, Ziegler, Oriented Matroids.
See more: Lienkaemper, Combinatorial geometry of neural codes, neural data analysis, and neural
networks, arXiv:2209.07583, Section 2.3.1
Convention: the covectors of the whole arrangement are those on the whole space. -/
def covectors (f : ι → E →ᵃ[ℝ] ℝ) (U : Set E) : Set (ι → SignType) :=
  signVector f '' U

/-- The **separation set** of two sign vectors: the indices at which they have opposite entries,
neither of them zero.  For the sign vectors of two points these are the hyperplanes with the
points on different sides.

Original citation: Björner, Las Vergnas, Sturmfels, White, Ziegler, Oriented Matroids.
See more: Ernst, Cell Complexes for Arrangements with Group Actions, arXiv:0905.4434, Chapter 4, before
Definition 4.1 -/
def separationSet (σ τ : ι → SignType) : Set ι :=
  {i | σ i ≠ 0 ∧ τ i = -σ i}

end Published2.Arrangement
