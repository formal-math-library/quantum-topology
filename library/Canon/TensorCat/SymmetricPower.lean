/-
Symmetric powers of an object of a symmetric monoidal abelian category.
-/
import Canon.Lemmas.BraidRep.SymmetricAction
import Canon.Lemmas.CategoryTheory.FiniteWideCoequalizer
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Symmetric powers

For an object `V` of a braided monoidal category the braid group `B_n` acts on the tensor power
`V^{⊗n}` (`BraidRep.rep V n`).  When the braiding is symmetric this action factors through the
permutation of a braid, so the symmetric group `S_n` acts on `V^{⊗n}`.  The `n`-th symmetric
power of `V` is the largest quotient of `V^{⊗n}` on which `S_n` acts trivially.

## Main definitions

* `TensorCat.symmetricGroupAction V n`: the action of `S_n` on `V^{⊗n}`.
* `TensorCat.symmetricPower V n`: the symmetric power `S^n V`.
* `TensorCat.symmetricPower.π V n`: the quotient map `V^{⊗n} ⟶ S^n V`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The action of the symmetric group `S_n` on the tensor power `V^{⊗n}` of an object `V` of a
symmetric monoidal category: the homomorphism from `S_n` to the automorphisms of `V^{⊗n}`
through which the action `BraidRep.rep V n` of the braid group `B_n` factors, a braid acting as
its permutation does.  It exists because in a symmetric monoidal category a braid with trivial
permutation acts trivially, and every permutation is the permutation of a braid.  The
transposition of `i` and `i + 1` acts by the symmetry `c_{V,V}` on the tensor factors `i` and
`i + 1`. -/
noncomputable def symmetricGroupAction (V : C) (n : ℕ) :
    Equiv.Perm (Fin n) →* Aut (BraidRep.tensorPow V n) :=
  (Braid.BraidGroup.toPerm n).liftOfSurjective (Braid.BraidGroup.toPerm_surjective n)
    ⟨BraidRep.rep V n, BraidRep.ker_toPerm_le_ker_rep V n⟩

variable [Abelian C]

/-- The `n`-th **symmetric power** `S^n V` of an object `V` of an abelian category with a
symmetric monoidal structure: the largest quotient of the tensor power `V^{⊗n}` on which the
symmetric group `S_n` acts trivially.  It is the wide coequalizer of the automorphisms of
`V^{⊗n}` by which the permutations act (`TensorCat.symmetricGroupAction V n`): the universal
quotient of `V^{⊗n}` on which all permutations act in the same way, that is, as the identity
permutation does.  The quotient map `V^{⊗n} ⟶ S^n V` is `TensorCat.symmetricPower.π V n`.

See more: egno-tensor-categories p.309
See more: egno-tensor-categories p.308
See more: egno-tensor-categories p.309
Convention: wider than the source, whose category is a symmetric tensor category: any abelian category with a symmetric monoidal structure; the largest quotient is the coequalizer of the automorphisms by which the permutations act; the tensor power is bracketed to the right and ends in the unit object. -/
noncomputable def symmetricPower (V : C) (n : ℕ) : C :=
  wideCoequalizer fun s : Equiv.Perm (Fin n) => (symmetricGroupAction V n s).hom

/-- The quotient map from the tensor power `V^{⊗n}` onto the symmetric power `S^n V`. -/
noncomputable def symmetricPower.π (V : C) (n : ℕ) :
    BraidRep.tensorPow V n ⟶ symmetricPower V n :=
  wideCoequalizer.π _

end TensorCat
