import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RepresentationTheory.Character

noncomputable section

open CategoryTheory

universe u v

namespace FDRep

variable (k : Type u) (G : Type v) [Field k] [Group G]

/-- The isomorphism types of simple finite-dimensional `k`-linear representations of `G`: the
quotient of the simple objects of `FDRep k G` by isomorphism. Two simple representations define
the same element exactly when they are isomorphic. The zero representation is not simple, so it
gives no element. These index the rows of the character table: Milne's simple modules
`V_1, …, V_r` and Webb's isomorphism types of simple representations.
Original citation: Milne (2013), Lectures on Étale Cohomology, §2.
See more: Etingof et al., Introduction to representation theory, arXiv:0901.0827, §3.8.
See more: webb-finite-group-rep-theory, §3.1, p. 24, prose.
Catalogue: nt-def-character-table. -/
def SimpleIsoClass : Type _ :=
  Quotient (Setoid.comap (Subtype.val : {V : FDRep k G // Simple V} → FDRep k G)
    (isIsomorphicSetoid (FDRep k G)))

/-- The character table of `G` over `k`. Rows are indexed by the isomorphism types
`FDRep.SimpleIsoClass k G` of simple finite-dimensional representations, and columns by the
conjugacy classes `ConjClasses G`. The entry in row `[V]` and column `[g]` is the character
value `χ_V(g) = tr(g | V)`, `FDRep.character V g`. It does not depend on the representatives
chosen (`FDRep.char_iso`, `FDRep.char_conj`). For `k = ℂ` and `G` finite this is the ordinary
character table: the row of the trivial representation is constantly `1`, and the identity
column lists the degrees `dim V`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §2.
See more: Etingof, Golberg, Hensel, Liu, Schwendner, Vaintrob, Yudovina, Introduction to
representation theory, arXiv:0901.0827, §3.8; Sharifi, Abstract Algebra, Definition 13.5.1.
See more: webb-finite-group-rep-theory, §3.1, p. 24, prose.
Catalogue: nt-def-character-table. -/
def characterTable : Matrix (SimpleIsoClass k G) (ConjClasses G) k :=
  fun χ c => Quotient.lift₂ (s₂ := IsConj.setoid G) (fun V g => V.1.character g)
    (fun V₁ g₁ V₂ g₂ hV hg => by
      obtain ⟨i⟩ := hV
      obtain ⟨c, rfl⟩ := isConj_iff.1 (hg : IsConj g₁ g₂)
      rw [char_iso i, char_conj])
    χ c

end FDRep
