import Canon.ClassicalLanglands.TorsorBundle
import Canon.Lemmas.StatementNotions.AdjointBracket

/-!
# The Lie bracket of sections of the adjoint bundle

For a torsor `P` under `G` on `Y` the bracket of `Lie G` is invariant under the adjoint action, so
it gives a bracket on the global sections of `ad P`.

## Main definitions

* `StatementNotions.adjointSectionBracket`: the bracket of two global sections.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct AlgebraicGeometry

namespace StatementNotions

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Y : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

/-- The **bracket of two global sections** of `ad P`: as functions on `P` with values in `Lie G`
it is taken pointwise, `[s, s'](p) = [s(p), s'(p)]`, and it is again equivariant because the
adjoint action preserves brackets.

Original citation: Demazure, Gabriel, Groupes algébriques.
See more: standard notion (Redden, Harmonic forms on principal bundles, arXiv:0810.4578) -/
def adjointSectionBracket (s s' : Γ(P.adjointBundle, ⊤)) : Γ(P.adjointBundle, ⊤) :=
  let z : ClassicalLanglands.totalSections Y.hom P.proj.left ⊤ ⊗[k]
      HopfAlgebra.PointDerivation k H := ⁅P.sectionFunction s, P.sectionFunction s'⁆
  (⟨z, lie_mem_equivariantSections _ _ _ _ ⊤ s.2 s'.2⟩ :
    ClassicalLanglands.equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
      (HopfAlgebra.adjointComodule k H) ⊤)

end StatementNotions
