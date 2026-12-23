/-
Gaussian elimination of isomorphisms in a complex.
-/
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Gaussian elimination in a complex

Let `K` be a complex in an additive category whose objects are split into three summands,
`K.X i ≅ B i ⊞ D i ⊞ C i`, in such a way that the component `φ : B i ⟶ D j` of every differential
`K.d i j` is an isomorphism.  Then the summands `B` and `D` cancel: `K` is homotopy equivalent to a
complex with the objects `C i`.  Let `λ : C i ⟶ D j`, `μ : B i ⟶ C j` and `ν : C i ⟶ C j` be the
other components between these summands.  Then the differential of the smaller complex is
`ν - μ φ⁻¹ λ`, where composites are written from right to left.

This file defines the splittings with this property and the differential that they leave; the
smaller complex and the homotopy equivalence are in `Canon.Published.Homology.EliminationEquiv`.

## Main definitions

* `Published.Homology.GaussianElimination K`: a splitting of the objects of `K` as above.
* `GaussianElimination.zigzag`: the correction term `μ φ⁻¹ λ`.
* `GaussianElimination.reducedDifferential`: the differential `ν - μ φ⁻¹ λ`.
-/

open CategoryTheory Limits

noncomputable section

namespace Published

namespace Homology

universe v u w

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]
  {ι : Type w} {c : ComplexShape ι}

/-- The data of a **Gaussian elimination** on a complex `K` in an additive category: each object of
`K` is split into three summands `source i`, `target i` and `rest i`, and the component from
`source i` to `target j` of every differential of `K` is an isomorphism.  These isomorphisms are
the ones that are cancelled.

To cancel a single isomorphism, take all summands `source` but one to be zero.

See more: clark-morrison-walker-functoriality p.68
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.10
Convention: isomorphisms are cancelled in any number of degrees at once, and the complex has any shape; where no differential leaves (or reaches) an object, its summand `source` (or `target`) is zero, as there is nothing to cancel it with. -/
structure GaussianElimination (K : HomologicalComplex V c) where
  /-- The summands in which the cancelled isomorphisms start. -/
  source : ι → V
  /-- The summands in which the cancelled isomorphisms end. -/
  target : ι → V
  /-- The summands that remain. -/
  rest : ι → V
  /-- The splitting of the objects of the complex. -/
  split (i : ι) : K.X i ≅ source i ⊞ target i ⊞ rest i
  /-- The component from `source i` to `target j` of the differential is an isomorphism. -/
  isIso (i j : ι) (h : c.Rel i j) :
    IsIso (biprod.inl ≫ (split i).inv ≫ K.d i j ≫ (split j).hom ≫ biprod.snd ≫ biprod.fst)
  /-- If no differential leaves the object `i`, then nothing starts there. -/
  isZero_source (i : ι) (h : ∀ j, ¬c.Rel i j) : IsZero (source i)
  /-- If no differential reaches the object `j`, then nothing ends there. -/
  isZero_target (j : ι) (h : ∀ i, ¬c.Rel i j) : IsZero (target j)

namespace GaussianElimination

variable {K : HomologicalComplex V c} (S : GaussianElimination K)

/-- The component `φ : source i ⟶ target j` of the differential. -/
def phi (i j : ι) : S.source i ⟶ S.target j :=
  biprod.inl ≫ (S.split i).inv ≫ K.d i j ≫ (S.split j).hom ≫ biprod.snd ≫ biprod.fst

/-- The component `λ : rest i ⟶ target j` of the differential. -/
def lam (i j : ι) : S.rest i ⟶ S.target j :=
  biprod.inr ≫ biprod.inr ≫ (S.split i).inv ≫ K.d i j ≫ (S.split j).hom ≫ biprod.snd ≫ biprod.fst

/-- The component `μ : source i ⟶ rest j` of the differential. -/
def mu (i j : ι) : S.source i ⟶ S.rest j :=
  biprod.inl ≫ (S.split i).inv ≫ K.d i j ≫ (S.split j).hom ≫ biprod.snd ≫ biprod.snd

/-- The component `ν : rest i ⟶ rest j` of the differential. -/
def nu (i j : ι) : S.rest i ⟶ S.rest j :=
  biprod.inr ≫ biprod.inr ≫ (S.split i).inv ≫ K.d i j ≫ (S.split j).hom ≫ biprod.snd ≫ biprod.snd

open Classical in
/-- The inverse `φ⁻¹ : target j ⟶ source i` of the component `φ` of the differential from `i` to
`j`; it is zero if there is no differential from `i` to `j`. -/
def phiInv (i j : ι) : S.target j ⟶ S.source i :=
  if _ : IsIso (S.phi i j) then inv (S.phi i j) else 0

/-- The **zigzag term** `μ φ⁻¹ λ` of a Gaussian elimination: it runs along the differential from
`rest i` to `target j`, back to `source i` along the inverse of the cancelled isomorphism, and
along the differential again to `rest j`.

See more: clark-morrison-walker-functoriality p.68 -/
def zigzag (i j : ι) : S.rest i ⟶ S.rest j := S.lam i j ≫ S.phiInv i j ≫ S.mu i j

/-- The **reduced differential** `ν - μ φ⁻¹ λ` of a Gaussian elimination: what remains of the
differential between the summands `rest i` and `rest j` after the cancellation.

See more: clark-morrison-walker-functoriality p.68 -/
def reducedDifferential (i j : ι) : S.rest i ⟶ S.rest j := S.nu i j - S.zigzag i j

end GaussianElimination

end Homology

end Published
