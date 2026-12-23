import Canon.Other.Proofs.Category.Biequivalence
import Canon.Other.Proofs.TQFT.Extended.StructureCells

/-!
# Bijections of points give equivalent objects

The arcs over a sign-preserving bijection of points are an internal equivalence in the bordism
bicategory, so objects related by such a bijection are equivalent.
-/

open CategoryTheory

noncomputable section

namespace Canon

namespace BordismPoints

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' : BordismPoints ε}

/-- The arcs over a bijection are an internal equivalence. -/
theorem isInternalEquivalence_arcs (e : X.DiffeoRep X') :
    IsInternalEquivalence (B := BordismPoints ε) (a := X) (b := X') (MooreBordism.arcs e) :=
  ⟨arcsHom e.symm, ⟨(arcsEquivalence e).unit⟩, ⟨(arcsEquivalence e).counit⟩⟩

/-- Objects with a sign-preserving bijection are equivalent. -/
theorem areEquivalentObjects_of_diffeo (e : X.DiffeoRep X') : AreEquivalentObjects X X' :=
  ⟨_, isInternalEquivalence_arcs e⟩

end BordismPoints

end Canon
