import Canon.AlgebraicGeometry.Perverse.Constructible
import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Canon.AlgebraicGeometry.Perverse.Weil
import Canon.RepresentationTheory.Hecke.Basic
import Canon.RepresentationTheory.Hecke.Quasisplit
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors

universe w v u u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory Limits ZeroObject TopologicalSpace MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace CategoryTheory.ObjectProperty

open Pretriangulated

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The relations `[B] − [A] − [C]` of the Grothendieck group, one for each distinguished triangle
`A → B → C → A[1]` with `A, B, C` in `P`.
See more: Bernstein, *Algebraic theory of D-modules*, Lecture 6, ⸢Fast train⸣, unnumbered.
Catalogue: rt-con-derived-category-complexes-constant-along-bruhat-stratificat. -/
def grothendieckRelations (P : ObjectProperty C) : AddSubgroup (FreeAbelianGroup (Subtype P)) :=
  AddSubgroup.closure {r | ∃ (T : Triangle C) (_ : T ∈ distTriang C) (h₁ : P T.obj₁)
    (h₂ : P T.obj₂) (h₃ : P T.obj₃), r = .of ⟨_, h₂⟩ - .of ⟨_, h₁⟩ - .of ⟨_, h₃⟩}

/-- The Grothendieck group `K(P)` of the full subcategory `P`: the free abelian group on the
objects of `P` modulo `[B] = [A] + [C]` for distinguished triangles in `P`.
See more: Bernstein, *Algebraic theory of D-modules*, Lecture 6, ⸢Fast train⸣, unnumbered.
Catalogue: rt-con-derived-category-complexes-constant-along-bruhat-stratificat. -/
abbrev GrothendieckGroup (P : ObjectProperty C) : Type _ :=
  FreeAbelianGroup (Subtype P) ⧸ grothendieckRelations P

/-- The class `[A] ∈ K(P)` of an object `A` of `P`.
See more: Bernstein, *Algebraic theory of D-modules*, Lecture 6, ⸢Fast train⸣, unnumbered.
Catalogue: rt-con-derived-category-complexes-constant-along-bruhat-stratificat. -/
def grothendieckClass {P : ObjectProperty C} (A : C) (hA : P A) : GrothendieckGroup P :=
  QuotientAddGroup.mk (FreeAbelianGroup.of ⟨A, hA⟩)

end CategoryTheory.ObjectProperty

namespace TopCat.Stratification

variable {X : TopCat.{u}} (S : X.Stratification) (k : Type u) [Field k]
  [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} k))]

/-- `D_Σ(X^an)`: the bounded complexes of sheaves of `k`-modules on `X` whose cohomology sheaves
`Hⁿ(K)` are locally constant of finite type on every stratum of `S` (the objects of
`S.BoundedConstructibleDerivedCategory k`).
See more: Bernstein, *Algebraic theory of D-modules*, Lecture 6, ⸢Fast train⸣, unnumbered.
Catalogue: rt-con-derived-category-complexes-constant-along-bruhat-stratificat. -/
def stratumConstantComplexes : ObjectProperty (DerivedCategory (X.Sheaf (ModuleCat.{u} k))) :=
  fun K => DerivedCategory.TStructure.t.bounded K ∧ S.constructibleComplexes k K

/-- `K_Σ`: the Grothendieck group of `D_Σ(X^an)` (for the Bruhat stratification, free on `T_w`).
See more: Bernstein, *Algebraic theory of D-modules*, Lecture 6, ⸢Fast train⸣, unnumbered.
Catalogue: rt-con-derived-category-complexes-constant-along-bruhat-stratificat. -/
abbrev StratumConstantGrothendieckGroup : Type _ :=
  ObjectProperty.GrothendieckGroup (S.stratumConstantComplexes k)

end TopCat.Stratification

namespace CategoryTheory

namespace ShriekSheafFormalism

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  (Φ : ShriekSheafFormalism.{w} C)

/-- Bernstein's convolution `F ⋆ H = pr_!(Δ^*(F ⊠ H))` on `D(X × X)`, `F ⊠ H = pr₁^*F ⊗ pr₂^*H`,
with `Δ(x, z, y) = (x, z, z, y)` and `pr(x, z, y) = (x, y)`: the sheaf analogue of
`(f ⋆ h)(x, y) = ∫ f(x, z) h(z, y) dz` (not Laumon's `convolution` along an addition).
See more: Bernstein, *Algebraic theory of D-modules*, § (Stop 6 continuation), unnumbered.
Catalogue: rt-con-convolution-product. -/
def kernelConvolution (X : C) : Φ.D (X ⊗ X) × Φ.D (X ⊗ X) ⥤ Φ.D (X ⊗ X) :=
  (Φ.pull (fst (X ⊗ X) (X ⊗ X))).prod (Φ.pull (snd (X ⊗ X) (X ⊗ X))) ⋙
    tensor (Φ.D ((X ⊗ X) ⊗ (X ⊗ X))) ⋙
      Φ.pull (lift (lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ fst X X)) (snd X (X ⊗ X))) ⋙
        Φ.pushShriek (lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ snd X X))

end ShriekSheafFormalism

end CategoryTheory
