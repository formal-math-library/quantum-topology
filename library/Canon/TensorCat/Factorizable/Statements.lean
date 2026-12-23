/-
Statements: non-degeneracy of the Hopf pairing of the coend, factorizability, weak
factorizability and triviality of the Müger centre.
-/
import Canon.TensorCat.Centralizer
import Canon.TensorCat.CoendHopfPairing
import Canon.TensorCat.Factorizable
import Canon.TensorCat.FiniteTensorCategory
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Conditions for non-degeneracy of a braided finite tensor category

Shimizu's equivalences for a braided finite tensor category over an algebraically closed field:
the Hopf pairing of the coend is non-degenerate exactly when the category is factorizable,
exactly when it is weakly factorizable, exactly when its Müger centre is trivial.
-/

universe v

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- Let `k` be an algebraically closed field and `C` a braided finite tensor category over `k`
with simple unit object.  Then the functor `G : C ⊠ C^rev ⥤ Z(C)` exists, the coend
`F = ∫ X* ⊗ X` exists with exactly one pairing `ω`, and for every coend with its pairing `ω` is
non-degenerate if and only if `G` is an equivalence of categories, for each presentation of `G`;
that is, if and only if `C` is factorizable.

Catalogue: qt-thm-w-shimizu-non-degenerate-hopf-pairing-on-the-coend
Convention: `X*` is Mathlib's right dual `Xᘁ`, with evaluation `X* ⊗ X ⟶ 𝟙`; objects lie in `Type (v + 1)` and scalars and morphisms in `Type v`, which loses no case since a finite abelian category over `k` is equivalent to one of finitely generated modules of this size.
First proved or stated (we believe): Shimizu (2016), Non-degeneracy conditions for braided finite tensor categories. -/
theorem isNondegeneratePairing_iff_isFactorizable {k : Type v} [Field k] [IsAlgClosed k]
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C]
    (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) :
    (∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
        (T : C ⥤ C ⥤ P) (G : P ⥤ DrinfeldCenter C), IsFactorizationFunctor k T G) ∧
      (∃ (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F),
        IsRightDualCoend F i ∧ ∃! ω : F ⊗ F ⟶ 𝟙_ C, IsRightCoendPairing F i ω) ∧
      ∀ (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C),
        IsRightCoendPairing F i ω →
          (∀ (P : Type (v + 1)) [Category.{v} P] [Preadditive P] [Linear k P]
              (T : C ⥤ C ⥤ P) (G : P ⥤ DrinfeldCenter C), IsFactorizationFunctor k T G →
              (IsNondegeneratePairing ω ↔ G.IsEquivalence)) ∧
            (IsNondegeneratePairing ω ↔ IsFactorizable k C) :=
  sorry

/-- Let `k` be an algebraically closed field and `C` a braided finite tensor category over `k`,
so that the endomorphisms of the unit are the scalars.  Then the functor
`G : C ⊠ C^rev ⥤ Z(C)` exists, the coend `F = ∫ X* ⊗ X` exists with exactly one pairing `ω`,
and `C` is factorizable, that is `G` is an equivalence, if and only if `C` is weakly
factorizable, that is `f ↦ ω ∘ (f ⊗ F)` is a bijection from `Hom(𝟙, F)` onto `Hom(F, 𝟙)`.

Catalogue: qt-thm-w-shimizu-factorizability-equals-weak-factorizabil
Convention: `X*` is Mathlib's right dual `Xᘁ`, with evaluation `X* ⊗ X ⟶ 𝟙`; objects lie in `Type (v + 1)` and scalars and morphisms in `Type v`, which loses no case since a finite abelian category over `k` is equivalent to one of finitely generated modules of this size.
First proved or stated (we believe): Shimizu (2016), Non-degeneracy conditions for braided finite tensor categories. -/
theorem isFactorizable_iff_isWeaklyFactorizablePairing {k : Type v} [Field k] [IsAlgClosed k]
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C]
    (hC : IsFiniteAbelian k C) (hT : IsTensor k C) :
    (∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
        (T : C ⥤ C ⥤ P) (G : P ⥤ DrinfeldCenter C), IsFactorizationFunctor k T G) ∧
      (∃ (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F),
        IsRightDualCoend F i ∧ ∃! ω : F ⊗ F ⟶ 𝟙_ C, IsRightCoendPairing F i ω) ∧
      ∀ (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C),
        IsRightCoendPairing F i ω →
          (∀ (P : Type (v + 1)) [Category.{v} P] [Preadditive P] [Linear k P]
              (T : C ⥤ C ⥤ P) (G : P ⥤ DrinfeldCenter C), IsFactorizationFunctor k T G →
              (G.IsEquivalence ↔ IsWeaklyFactorizablePairing ω)) ∧
            (IsFactorizable k C ↔ IsWeaklyFactorizablePairing ω) :=
  sorry

/-- Let `k` be an algebraically closed field and `C` a braided finite tensor category over `k`,
so that the endomorphisms of the unit are the scalars.  Then the coend `F = ∫ X ⊗ X*` exists
with exactly one pairing `ω`, and `C` is weakly factorizable if and only if its Müger centre
is trivial: every transparent object is a finite direct sum of copies of the unit object.

Catalogue: qt-thm-w-weak-factorizability-is-equivalent-to-trivial-mu
Convention: `X*` is Mathlib's `ᘁX`, with evaluation `X ⊗ X* ⟶ 𝟙`; objects lie in `Type (v + 1)` and scalars and morphisms in `Type v`, which loses no case since a finite abelian category over `k` is equivalent to one of finitely generated modules of this size.
First proved or stated (we believe): Shimizu (2016), Non-degeneracy conditions for braided finite tensor categories. -/
theorem isWeaklyFactorizablePairing_iff_hasTrivialMugerCenter {k : Type v} [Field k]
    [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    [LeftRigidCategory C] (hC : IsFiniteAbelian k C) (hT : IsTensor k C) :
    (∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F),
        IsDualCoend (𝟭 C) F i ∧ ∃! ω : F ⊗ F ⟶ 𝟙_ C, IsLeftCoendPairing F i ω) ∧
      ∀ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C),
        IsLeftCoendPairing F i ω →
          (IsWeaklyFactorizablePairing ω ↔ HasTrivialMugerCenter C) :=
  sorry

end TensorCat
