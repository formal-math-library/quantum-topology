/-
The Tambara–Yamagami classification theorem: statement.
-/
import Canon.TambaraYamagami.Basic
import Canon.TensorCat.Basic
import Canon.TensorCat.Functor
import Canon.TensorCat.Graded
import Canon.TensorCat.Invertible
import Canon.TensorCat.Pivotal
import Canon.TensorCat.SimpleGroup
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Tambara–Yamagami classification theorem: statement
-/

namespace TambaraYamagami

open CategoryTheory MonoidalCategory

universe w v u uA uA'

/-- **The Tambara–Yamagami classification theorem.** Let `k` be an algebraically closed field
of characteristic zero.

* Let `C` be a fusion category over `k` with a grading by the group of order two whose trivial
  component `C₊` is pointed and whose other component `C₋` has exactly one simple object up to
  isomorphism. Then `C` is tensor equivalent to `TY(A, χ, τ)` for a finite abelian group `A`, a
  non-degenerate symmetric bicharacter `χ` of `A` and a scalar `τ` with `τ² |A| = 1`, where `A`
  is the group of isomorphism classes of simple objects of `C₊`.
* For every such triple, `TY(A, χ, τ)` is a fusion category of this kind: it has such a grading,
  with pointed trivial component and exactly one simple object `m` in the other component, and
  `A` is the group of isomorphism classes of simple objects of its trivial component, through
  the objects `a ∈ A`. Its simple objects are the objects `a ∈ A` and `m`, its unit object is
  `1 ∈ A`, `ab ≅ a ⊗ b`, `a ⊗ m ≅ m ≅ m ⊗ a`, the object `m ⊗ m` is the direct sum of the
  objects `a`, and it is rigid with `a⁻¹` dual to `a` and `m` dual to itself. It has spherical
  structures, that is, duals of all its objects and pivotal structures for them whose left and
  right traces agree: for each square root `δ` of `|A|` in `k`, one in which the objects `a`
  have dimension `1` and the object `m` has dimension `δ`.
* The categories `TY(A, χ, τ)` and `TY(A', χ', τ')` are tensor equivalent if and only if
  `τ' = τ` and some group isomorphism `f : A ≃* A'` satisfies `χ' (f a) (f b) = χ a b`.
* Hence a category determines its triple up to such isomorphisms, and the triple determines
  the category up to tensor equivalence: categories `C`, `C'` that are tensor equivalent to
  `TY(A, χ, τ)` and to `TY(A', χ', τ')` are tensor equivalent to each other exactly when the
  triples are related in this way.

Catalogue: rt-thm-tambara-yamagami-classification-theorem
First proved or stated (we believe): Tambara, Yamagami (1998), Tensor categories with fusion rules of self-duality for finite abelian groups. -/
theorem classification (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [TensorCat.IsFusion k C] (γ : TensorCat.Grading (Multiplicative (ZMod 2)) C),
        TensorCat.IsPointed (γ.component 1).FullSubcategory →
        (∃ M : C, γ.component (Multiplicative.ofAdd 1) M ∧ Simple M ∧
          ∀ N : C, γ.component (Multiplicative.ofAdd 1) N → Simple N → Nonempty (N ≅ M)) →
        ∃ (A : Type uA) (_ : CommGroup A) (_ : Fintype A) (_ : DecidableEq A) (d : Datum k A),
          TensorCat.IsTensorEquivalent k C (TY d).1 ∧
            ∃ x : A → (γ.component 1).FullSubcategory, TensorCat.IsGroupOfSimples x) ∧
      ∀ (A : Type uA) [CommGroup A] [Fintype A] [DecidableEq A] (d : Datum k A),
        (TensorCat.IsFusion k (TY d).1 ∧
          ∃ (γ : TensorCat.Grading (Multiplicative (ZMod 2)) (TY d).1) (S : A → (TY d).1)
            (M : (TY d).1),
            TensorCat.IsPointed (γ.component 1).FullSubcategory ∧
            (∃ x : A → (γ.component 1).FullSubcategory,
              TensorCat.IsGroupOfSimples x ∧ ∀ a, (x a).obj = S a) ∧
            (∀ a, Simple (S a)) ∧
            (γ.component (Multiplicative.ofAdd 1) M ∧ Simple M ∧
              ∀ N : (TY d).1, γ.component (Multiplicative.ofAdd 1) N → Simple N →
                Nonempty (N ≅ M)) ∧
            (∀ X : (TY d).1, Simple X → (∃ a, Nonempty (X ≅ S a)) ∨ Nonempty (X ≅ M)) ∧
            Nonempty (S 1 ≅ 𝟙_ (TY d).1) ∧
            (∀ a b, Nonempty (S (a * b) ≅ S a ⊗ S b)) ∧
            (∀ a, Nonempty (S a ⊗ M ≅ M) ∧ Nonempty (M ⊗ S a ≅ M)) ∧
            (∃ b : Limits.Bicone S, b.pt = M ⊗ M ∧ Nonempty b.IsBilimit) ∧
            (∀ a, Nonempty (ExactPairing (S a) (S a⁻¹))) ∧ Nonempty (ExactPairing M M) ∧
            ∀ δ : k, δ ^ 2 = (Fintype.card A : k) →
              ∃ (_ : RightRigidCategory (TY d).1) (_ : PivotalCategoryB (TY d).1),
                IsSpherical (TY d).1 ∧ (∀ a, PivotalCategoryB.dim (S a) = 𝟙 (𝟙_ (TY d).1)) ∧
                  PivotalCategoryB.dim M = δ • 𝟙 (𝟙_ (TY d).1)) ∧
        ∀ (A' : Type uA') [CommGroup A'] [Fintype A'] [DecidableEq A'] (d' : Datum k A'),
          (TensorCat.IsTensorEquivalent k (TY d).1 (TY d').1 ↔
            d'.τ = d.τ ∧ ∃ f : A ≃* A', ∀ a b, d'.χ (f a) (f b) = d.χ a b) ∧
          ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
            (C' : Type u) [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C'],
            TensorCat.IsTensorEquivalent k C (TY d).1 →
            TensorCat.IsTensorEquivalent k C' (TY d').1 →
              (TensorCat.IsTensorEquivalent k C C' ↔
                d'.τ = d.τ ∧ ∃ f : A ≃* A', ∀ a b, d'.χ (f a) (f b) = d.χ a b) :=
  sorry

end TambaraYamagami
