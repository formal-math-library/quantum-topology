import Canon.NumberTheory.TotallyPositive
import Canon.TensorCat.CompletelyAnisotropic
import Canon.TensorCat.DimensionSignature
import Canon.TensorCat.IsingBraided
import Canon.TensorCat.LagrangianAlgebra
import Canon.TensorCat.OverSuperVec
import Canon.TensorCat.SuperWittGroup
import Canon.TensorCat.WittGroup

/-!
# The Witt group of non-degenerate braided fusion categories: statements

Drinfeld centres among the non-degenerate braided fusion categories, the completely anisotropic
representative of a Witt class, the kernel of the map from the Witt group to the super Witt group,
the signatures of the global dimension as characters of the Witt group, and the square roots of the
Ising classes.  The field of algebraic numbers is `algebraicClosure ℚ ℂ`.
-/

universe v u u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Drinfeld centres and Lagrangian algebras.**  A braided fusion category over an algebraically
closed field of characteristic zero is braided equivalent to the Drinfeld centre of a fusion
category exactly when it is non-degenerate and has a Lagrangian algebra.  In particular, for a
non-degenerate one the two properties are equivalent.

Catalogue: qt-thm-w-drinfeld-centres-are-exactly-the-non-degenerate
First proved or stated (we believe): Davydov, Müger, Nikshych, Ostrik (2013), The Witt group of non-degenerate braided fusion categories. -/
theorem exists_isBraidedEquivalent_drinfeldCenter_iff_exists_isLagrangianAlgebra
    (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C] :
    IsFusionCenter k C ↔
    HasTrivialMugerCenter C ∧ ∃ (A : C) (_ : MonObj A), IsLagrangianAlgebra k A :=
  sorry

/-- **The completely anisotropic representative of a Witt class.**  Every non-degenerate braided
fusion category is Witt equivalent to a completely anisotropic one, and two completely
anisotropic non-degenerate braided fusion categories that are Witt equivalent are braided
equivalent.

Catalogue: qt-thm-w-unique-completely-anisotropic-representative-of
First proved or stated (we believe): Davydov, Müger, Nikshych, Ostrik (2013), The Witt group of non-degenerate braided fusion categories. -/
theorem exists_unique_isCompletelyAnisotropic_isWittEquivalent
    (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C], IsFusion k C → HasTrivialMugerCenter C →
        ∃ (D : Type (v + 1)) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
          (_ : MonoidalCategory D) (_ : BraidedCategory D),
          IsFusion k D ∧ HasTrivialMugerCenter D ∧ IsWittEquivalent k C D ∧
            IsCompletelyAnisotropic k D) ∧
    ∀ (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C] (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear k D]
      [MonoidalCategory D] [BraidedCategory D],
      IsFusion k C → IsFusion k D → HasTrivialMugerCenter C → HasTrivialMugerCenter D →
        IsCompletelyAnisotropic k C → IsCompletelyAnisotropic k D →
          IsWittEquivalent k C D → IsBraidedEquivalent k C D :=
  sorry

/-- **The kernel of the map to the super Witt group.**  In the Witt group and in the super Witt
group every element is a class, and two classes are equal exactly for Witt equivalent
categories; a homomorphism `S` between them sends `[C]` to `[C ⊠ sVec]`; its kernel is cyclic
of order `16`; and every Ising braided category is non-degenerate and its class generates this
kernel.

Catalogue: qt-thm-w-kernel-of-the-map-from-the-witt-group-to-the-sup
First proved or stated (we believe): Drinfeld, Gelaki, Nikshych, Ostrik (2010), On braided fusion categories I [products of two Ising braided categories]; Davydov, Müger, Nikshych, Ostrik (2013), The Witt group of non-degenerate braided fusion categories [Witt group, order of Ising classes]; Davydov, Nikshych, Ostrik (2013), On the structure of the Witt group of braided fusion categories [super-Witt group and kernel]. -/
theorem superWittKernel_isCyclic_card_sixteen
    (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] :
    ((∀ x : WittGroup.{v, v} k, ∃ (C : Type (v + 1)) (_ : Category.{v} C) (_ : Preadditive C)
        (_ : Linear k C) (_ : MonoidalCategory C) (_ : BraidedCategory C) (hC : IsFusion k C)
        (hC' : HasTrivialMugerCenter C), wittClass k C hC hC' = x) ∧
      ∀ (C C' : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [BraidedCategory C] [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
        [BraidedCategory C'] (hC : IsFusion k C) (hC' : HasTrivialMugerCenter C)
        (hD : IsFusion k C') (hD' : HasTrivialMugerCenter C'),
        wittClass k C hC hC' = wittClass k C' hD hD' ↔ IsWittEquivalent k C C') ∧
    ((∀ y : SuperWittGroup.{v, v} k, ∃ (D : Type (v + 1)) (_ : Category.{v} D) (_ : Preadditive D)
        (_ : Linear k D) (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : IsFusion k D)
        (e : (SuperVec k).1 ⥤ D) (_ : e.Braided) (h : IsOverSuperVec k e),
        superWittClass k e h.essImage_eq_mugerCenter = y) ∧
      ∀ (D D' : Type (v + 1)) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
        [BraidedCategory D] [IsFusion k D] [Category.{v} D'] [Preadditive D'] [Linear k D']
        [MonoidalCategory D'] [BraidedCategory D'] [IsFusion k D']
        (e : (SuperVec k).1 ⥤ D) [e.Braided] [h : IsOverSuperVec k e]
        (e' : (SuperVec k).1 ⥤ D') [e'.Braided] [h' : IsOverSuperVec k e'],
        superWittClass k e h.essImage_eq_mugerCenter =
          superWittClass k e' h'.essImage_eq_mugerCenter ↔ IsSuperWittEquivalent k e e') ∧
    ∃ S : WittGroup.{v, v} k →* SuperWittGroup.{v, v} k,
      (∀ (C : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [BraidedCategory C] (hC : IsFusion k C) (hC' : HasTrivialMugerCenter C),
        (∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
          (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : IsFusion k P)
          (e : (SuperVec k).1 ⥤ P) (_ : e.Braided), IsOverSuperVec k e ∧ IsSuperization k C e) ∧
        ∀ (P : Type (v + 1)) [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
          [BraidedCategory P] [IsFusion k P] (e : (SuperVec k).1 ⥤ P) [e.Braided]
          [h : IsOverSuperVec k e], IsSuperization k C e →
            S (wittClass k C hC hC') = superWittClass k e h.essImage_eq_mugerCenter) ∧
      IsCyclic S.ker ∧ Nat.card S.ker = 16 ∧
      ∀ (I : Type u) [Category.{v} I] [Preadditive I] [Linear k I] [MonoidalCategory I]
        [BraidedCategory I] [IsFusion k I], IsIsingBraided k I →
          HasTrivialMugerCenter I ∧
            ∃ (I₀ : Type (v + 1)) (_ : Category.{v} I₀) (_ : Preadditive I₀) (_ : Linear k I₀)
              (_ : MonoidalCategory I₀) (_ : BraidedCategory I₀) (h : IsFusion k I₀)
              (h' : HasTrivialMugerCenter I₀),
              IsBraidedEquivalent k I I₀ ∧ Subgroup.zpowers (wittClass k I₀ h h') = S.ker :=
  sorry

/-- **Signatures are characters of the Witt group.**  Let `σ` be an automorphism of the field
of algebraic numbers.  The global dimension of a fusion category `A` is algebraic with all
conjugates positive and `ε_σ(A) = σ(√dim A) / √(σ dim A)`.  For a modular category
`τ⁺ τ⁻ = dim C` and `ε_σ(C) = σ(√dim C) / |σ τ⁺|`.  Witt equivalent non-degenerate braided
fusion categories have the same `ε_σ`, and `[C] ↦ ε_σ(C)` is a homomorphism from the Witt group
to `ℤˣ = {1, -1}`; so `ε_σ` is multiplicative on Deligne products and `1` on Drinfeld centres,
which are fusion categories again.

Catalogue: qt-thm-w-galois-signatures-of-braided-fusion-categories-a
First proved or stated (we believe): Ng, Rowell, Wang, Zhang (2020), Higher central charges and Witt groups. -/
theorem dimensionSignature_wittInvariant_and_monoidHom
    (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) :
    (∀ (A : Type u₁) [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
      [RightRigidCategory A], IsFusion ℂ A →
        IsTotallyPositiveB (globalDim ℂ A) ∧
        ∃ (hdim : globalDim ℂ A ∈ algebraicClosure ℚ ℂ)
          (hroot : ((Real.sqrt (globalDim ℂ A).re : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ),
          ((dimensionSignature σ A : ℤ) : ℂ) =
            ((σ ⟨_, hroot⟩ : algebraicClosure ℚ ℂ) : ℂ) /
              (Real.sqrt ((σ ⟨_, hdim⟩ : algebraicClosure ℚ ℂ) : ℂ).re : ℝ)) ∧
    (∀ (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C), IsModular ℂ θ →
        gaussSum ℂ θ 1 * gaussSum ℂ θ (-1) = globalDim ℂ C ∧
        ∃ (hτ : gaussSum ℂ θ 1 ∈ algebraicClosure ℚ ℂ)
          (hroot : ((Real.sqrt (globalDim ℂ C).re : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ),
          ((dimensionSignature σ C : ℤ) : ℂ) =
            ((σ ⟨_, hroot⟩ : algebraicClosure ℚ ℂ) : ℂ) /
              (‖((σ ⟨_, hτ⟩ : algebraicClosure ℚ ℂ) : ℂ)‖ : ℝ)) ∧
    (∀ (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C]
      (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
      [BraidedCategory D] [RightRigidCategory D],
      IsFusion ℂ C → IsFusion ℂ D → HasTrivialMugerCenter C → HasTrivialMugerCenter D →
        IsWittEquivalent ℂ C D → dimensionSignature σ C = dimensionSignature σ D) ∧
    (∃ ε : WittGroup.{0, v} ℂ →* ℤˣ, ∀ (C : Type (v + 1)) [Category.{v} C] [Preadditive C]
      [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
      (hC : IsFusion ℂ C) (hC' : HasTrivialMugerCenter C),
        ε (wittClass ℂ C hC hC') = dimensionSignature σ C) ∧
    (∀ (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C]
      (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
      [BraidedCategory D] [RightRigidCategory D]
      (P : Type u₃) [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
      [MonoidalPreadditive P] [MonoidalLinear ℂ P] [BraidedCategory P] (T : C × D ⥤ P) [T.Monoidal],
      IsFusion ℂ C → IsFusion ℂ D → HasTrivialMugerCenter C → HasTrivialMugerCenter D →
        IsDeligneProduct ℂ T → IsProdBraided T → IsFusion ℂ P ∧ ∀ [RightRigidCategory P],
          dimensionSignature σ P = dimensionSignature σ C * dimensionSignature σ D) ∧
    ∀ (A : Type u₁) [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
      [MonoidalPreadditive A] [MonoidalLinear ℂ A] [Preadditive (DrinfeldCenter A)]
      [Linear ℂ (DrinfeldCenter A)],
      IsFusion ℂ A → DrinfeldCenter.IsInherited ℂ A →
        IsFusion ℂ (DrinfeldCenter A) ∧ ∀ [RightRigidCategory (DrinfeldCenter A)],
          dimensionSignature σ (DrinfeldCenter A) = 1 :=
  sorry

/-- **Ising classes have infinitely many square roots.**  An Ising braided fusion category over
`ℂ` is non-degenerate, and infinitely many elements of the Witt group have square equal to its
class.

The square roots are counted in the Witt group itself, without dividing out the classes of pointed
categories.  Infinitely many stay different modulo these classes too, by
`TensorCat.exists_infinite_sqrt_wittClass_ising`.

Catalogue: qt-thm-w-ising-witt-classes-have-infinitely-many-square-r
First proved or stated (we believe): Ng, Rowell, Wang, Zhang (2020), Higher central charges and Witt groups. -/
theorem infinite_sqrt_wittClass_ising (I : Type 1) [Category.{0} I] [Preadditive I] [Linear ℂ I]
    [MonoidalCategory I] [BraidedCategory I] [hI : IsFusion ℂ I] (hIsing : IsIsingBraided ℂ I) :
    ∃ hI' : HasTrivialMugerCenter I,
      {x : WittGroup.{0, 0} ℂ | x ^ 2 = wittClass ℂ I hI hI'}.Infinite :=
  sorry

end TensorCat
