/-
Dual objects and dualizability of finite tensor categories in the symmetric monoidal
3-category of finite tensor categories.
-/
import Canon.TensorCat.TC.Adjunction
import Canon.TensorCat.TC.Product

/-!
# Dualizable finite tensor categories

The symmetric monoidal 3-category of finite tensor categories over a field `k` has the
finite tensor categories as objects, the finite bimodule categories as 1-morphisms, the
right exact bimodule functors as 2-morphisms and the bimodule transformations as
3-morphisms; 1-morphisms are composed by the relative Deligne tensor product, the monoidal
product is the Deligne tensor product and the unit object is the category of
finite-dimensional vector spaces. This file states the dualizability conditions on an
object of this 3-category, in terms of these cells:

* `TensorCat.FinTensorCat.Duality C D`: an evaluation and a coevaluation exhibiting `D` as
  a dual of `C`; the object `C` is 1-dualizable when it has a dual;
* `TensorCat.FinTensorCat.TwoDualizability C`: a dual of `C` whose evaluation and
  coevaluation are part of infinite chains of adjunctions; the object `C` is 2-dualizable
  when it has such a structure;
* `TensorCat.FinTensorCat.FullDualizability C`: moreover the units and the counits of all
  these adjunctions are part of infinite chains of adjunctions; the object `C` is
  3-dualizable, that is fully dualizable, the ambient category being a 3-category, when it
  has such a structure. The condition on one adjunction is
  `TensorCat.FinTensorCat.FullDualizability.HasAdjointChains`.

Composites and products are not constructed: they enter through their presentations
`FinBimodCat.Composite`, `FinTensorCat.Product` and `FinBimodCat.ExternalProduct`.
-/

namespace TensorCat

open CategoryTheory

universe w

variable {k : Type w} [Field k]

namespace FinTensorCat

/-- A duality between finite tensor categories `C` and `D`, exhibiting `D` as a dual of `C`
in the symmetric monoidal 3-category of finite tensor categories. It consists of
* products `C ⊠ D` and `D ⊠ C`;
* an evaluation, a 1-morphism from `C ⊠ D` to the unit object `Vect`, and a coevaluation,
  a 1-morphism from `Vect` to `D ⊠ C`: finite bimodule categories;

such that the two zigzag equations hold up to equivalence of bimodule categories:
* the composite of `id_C ⊠ coev : C ⊠ Vect → C ⊠ (D ⊠ C)` and
  `ev ⊠ id_C : (C ⊠ D) ⊠ C → Vect ⊠ C` is equivalent to the identity bimodule category
  of `C`;
* the composite of `coev ⊠ id_D : Vect ⊠ D → (D ⊠ C) ⊠ D` and
  `id_D ⊠ ev : D ⊠ (C ⊠ D) → D ⊠ Vect` is equivalent to the identity bimodule category
  of `D`.

Here the triple products are presented in both bracketings, identified by the associativity
constraint, and `C ⊠ Vect`, `Vect ⊠ C` are identified with `C` by the unit constraints. No
coherence is asked of the two equivalences.

See more: dsps-dualizable-tensor-categories p.21
See more: dsps-dualizable-tensor-categories p.67 -/
structure Duality (C D : FinTensorCat.{w, w, w + 1} k) where
  /-- The product `C ⊠ D`. -/
  prod : FinTensorCat.{w, w, w + 1} k
  /-- `prod` is presented as the Deligne tensor product of `C` and `D`. -/
  prodPresentation : Product C D prod
  /-- The product `D ⊠ C`. -/
  prod' : FinTensorCat.{w, w, w + 1} k
  /-- `prod'` is presented as the Deligne tensor product of `D` and `C`. -/
  prodPresentation' : Product D C prod'
  /-- The evaluation, a 1-morphism from `C ⊠ D` to the unit object. -/
  ev : FinBimodCat k prod (vect k)
  /-- The coevaluation, a 1-morphism from the unit object to `D ⊠ C`. -/
  coev : FinBimodCat k (vect k) prod'
  /-- The zigzag `(ev ⊠ id_C) ∘ (id_C ⊠ coev) ≃ id_C`. -/
  zigzag : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product C prod' W) (T' : Product prod C W)
      (U : Product C (vect k) C) (U' : Product (vect k) C C)
      (I : FinBimodCat k C W) (J : FinBimodCat k W C) (Z : FinBimodCat k C C),
    Product.IsAssociative prodPresentation prodPresentation' T T' ∧ U.IsRightUnit ∧
      U'.IsLeftUnit ∧
        Nonempty (FinBimodCat.ExternalProduct (FinBimodCat.regular C) coev U T I) ∧
          Nonempty (FinBimodCat.ExternalProduct ev (FinBimodCat.regular C) T' U' J) ∧
            Nonempty (FinBimodCat.Composite I J Z) ∧
              Nonempty (Bicategory.Equivalence Z (FinBimodCat.regular C))
  /-- The zigzag `(id_D ⊠ ev) ∘ (coev ⊠ id_D) ≃ id_D`. -/
  zigzag' : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product D prod W) (T' : Product prod' D W)
      (U : Product D (vect k) D) (U' : Product (vect k) D D)
      (I : FinBimodCat k D W) (J : FinBimodCat k W D) (Z : FinBimodCat k D D),
    Product.IsAssociative prodPresentation' prodPresentation T T' ∧ U.IsRightUnit ∧
      U'.IsLeftUnit ∧
        Nonempty (FinBimodCat.ExternalProduct coev (FinBimodCat.regular D) U' T' I) ∧
          Nonempty (FinBimodCat.ExternalProduct (FinBimodCat.regular D) ev T U J) ∧
            Nonempty (FinBimodCat.Composite I J Z) ∧
              Nonempty (Bicategory.Equivalence Z (FinBimodCat.regular D))

/-- A 2-dualizability structure on a finite tensor category `C`, an object of the symmetric
monoidal 3-category of finite tensor categories: a dual of `C`, with an evaluation and a
coevaluation satisfying the zigzag equations up to equivalence, such that the evaluation
and the coevaluation are each part of an infinite chain of adjunctions
`⋯ ⊣ evᴸ ⊣ ev ⊣ evᴿ ⊣ ⋯` and `⋯ ⊣ coevᴸ ⊣ coev ⊣ coevᴿ ⊣ ⋯` of 1-morphisms. The object
`C` is 2-dualizable when it has such a structure.

See more: dsps-dualizable-tensor-categories p.21 -/
structure TwoDualizability (C : FinTensorCat.{w, w, w + 1} k) where
  /-- The dual object. -/
  dual : FinTensorCat k
  /-- The evaluation and the coevaluation that exhibit `dual` as a dual of `C`. -/
  duality : Duality C dual
  /-- The evaluation is part of an infinite chain of adjunctions. -/
  ev_chain : Nonempty (FinBimodCat.AdjunctionChain duality.ev)
  /-- The coevaluation is part of an infinite chain of adjunctions. -/
  coev_chain : Nonempty (FinBimodCat.AdjunctionChain duality.coev)

/-- The unit and the counit of an adjunction `F ⊣ G` between 1-morphisms of the 3-category
of finite tensor categories are each part of an infinite chain of adjunctions of
2-morphisms, `⋯ ⊣ uᴸ ⊣ u ⊣ uᴿ ⊣ ⋯` for the unit `u` and `⋯ ⊣ vᴸ ⊣ v ⊣ vᴿ ⊣ ⋯` for the
counit `v`. Full dualizability asks this of every adjunction of the chains through the
evaluation and the coevaluation. -/
def FullDualizability.HasAdjointChains {A B : FinTensorCat.{w, w, w + 1} k}
    {F : FinBimodCat k A B} {G : FinBimodCat k B A} (a : FinBimodCat.Adjunction F G) : Prop :=
  FinBimodCat.HasAdjointChain a.unit ∧ FinBimodCat.HasAdjointChain a.counit

/-- A full dualizability structure on a finite tensor category `C`, an object of the
symmetric monoidal 3-category of finite tensor categories: a dual of `C`, with an
evaluation and a coevaluation each of which is part of an infinite chain of adjunctions of
1-morphisms, such that the unit and the counit of every adjunction of the two chains are
themselves part of infinite chains of adjunctions of 2-morphisms. The object `C` is
3-dualizable when it has such a structure; a 3-dualizable object of a 3-category is also
called fully dualizable.

Convention: the definition for symmetric monoidal (∞, 3)-categories is read in TC: 1-morphisms finite bimodule categories, 2-morphisms right exact bimodule functors, 3-morphisms bimodule transformations, composed by relative Deligne products, monoidal product the Deligne one.

See more: dsps-dualizable-tensor-categories p.21
See more: dsps-dualizable-tensor-categories p.22 -/
structure FullDualizability (C : FinTensorCat.{w, w, w + 1} k) where
  /-- The dual object. -/
  dual : FinTensorCat k
  /-- The evaluation and the coevaluation that exhibit `dual` as a dual of `C`. -/
  duality : Duality C dual
  /-- The evaluation is part of an infinite chain of adjunctions, and the unit and the
  counit of every adjunction of the chain are part of infinite chains of adjunctions. -/
  ev_chain : ∃ e : FinBimodCat.AdjunctionChain duality.ev, ∀ n : ℤ,
    FullDualizability.HasAdjointChains (e.adjunction n) ∧
      FullDualizability.HasAdjointChains (e.adjunction' n)
  /-- The coevaluation is part of an infinite chain of adjunctions, and the unit and the
  counit of every adjunction of the chain are part of infinite chains of adjunctions. -/
  coev_chain : ∃ c : FinBimodCat.AdjunctionChain duality.coev, ∀ n : ℤ,
    FullDualizability.HasAdjointChains (c.adjunction n) ∧
      FullDualizability.HasAdjointChains (c.adjunction' n)

end FinTensorCat

end TensorCat
