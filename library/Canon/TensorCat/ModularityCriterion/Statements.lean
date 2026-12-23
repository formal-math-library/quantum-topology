/-
Müger's modularity criterion: a pre-modular category is modular exactly when its Müger centre
is trivial and its dimension does not vanish.
-/
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Modular
import Canon.TensorCat.PivotalTwist

/-!
# Modularity and the Müger centre: statements

Two forms of Müger's criterion. In the first the category is pre-modular, with a ribbon
structure `θ`, and its dimension is assumed to be non-zero. In the second the category is a
braided fusion category with a spherical structure, and the non-vanishing of the dimension is
one of the two conditions of the criterion. There the S-matrix and the dimension are taken for
the twist `TensorCat.pivotalTwist C` that the spherical structure determines, whose trace is
the trace of the spherical structure.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- In a pre-modular category over a field `F` whose dimension is not zero, the Müger centre is
trivial if and only if the S-matrix is invertible, that is, if and only if the category is
modular. Simple objects are split: their endomorphisms are the scalars.

Catalogue: qt-cor-non-degeneracy-criterion-for-modular-categories

Convention: a simple object has endomorphism ring F, which is what simple means in Müger's papers; without this hypothesis the claim, as we formalise it, fails in Lean over a field that is not algebraically closed.
First proved or stated (we believe): Rehren (1990), Braid group statistics and their superselection rules [unitary case]; Beliakova, Blanchet (2001), Modular categories of types B, C and D [general premodular case]. -/
theorem hasTrivialMugerCenter_iff_isModular {F : Type w} [Field F] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear F C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular F θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap F (End X)))
    (hdim : premodularDim F θ ≠ 0) :
    HasTrivialMugerCenter C ↔ IsModular F θ := sorry

/-- Let `C` be a braided fusion category over a field `F` with a spherical structure, in which
the endomorphisms of every simple object are the scalars. Then `C` is modular if and only if
its dimension is not zero and its Müger centre is trivial. The S-matrix and the dimension are
those of the spherical structure: they are taken for the twist that it determines.

Catalogue: qt-cor-modularity-criterion-via-trivial-m-ger-center
First proved or stated (we believe): Rehren (1990), Braid group statistics and their superselection rules [unitary case]; Beliakova, Blanchet (2001), Modular categories of types B, C and D [spherical case with nonzero dimension]. -/
theorem isModular_pivotalTwist_iff {F : Type w} [Field F] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear F C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion F C]
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap F (End X))) :
    IsModular F (pivotalTwist C pivotalIso pivotalIso_naturality) ↔
      premodularDim F (pivotalTwist C pivotalIso pivotalIso_naturality) ≠ 0 ∧
        HasTrivialMugerCenter C := sorry

end TensorCat
