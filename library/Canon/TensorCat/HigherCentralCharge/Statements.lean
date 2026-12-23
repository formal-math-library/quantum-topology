import Canon.CategoryTheory.Monoidal.Braided.ReverseCategory
import Canon.NumberTheory.TotallyPositive
import Canon.TensorCat.CompletelyAnisotropic
import Canon.TensorCat.DimensionSignature
import Canon.TensorCat.HigherGaussSum
import Canon.TensorCat.ModularRep
import Canon.TensorCat.Pseudounitary
import Canon.TensorCat.SSimple
import Canon.TensorCat.SlightlyDegenerate
import Canon.TensorCat.SuperWittGroup
import Canon.TensorCat.WittRelation
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Witt classes and higher central charges: statements

The abelian group of the Witt classes of non-degenerate braided fusion categories, the formula for
higher central charges by the first one and the signature of the global dimension, and the rank of
the torsion of the super Witt group that comes from completely anisotropic s-simple categories.
The field of algebraic numbers is `algebraicClosure ℚ ℂ`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Witt classes form an abelian group.**  Let `C ~ D` mean that `C ⊠ D^rev` is the Drinfeld
centre of a fusion category.  On non-degenerate braided fusion categories this is an equivalence
relation, relating braided equivalent ones; every such category is braided equivalent to one
with objects in `Type (v + 1)`, so that the classes form a set; Deligne products and reverses of
non-degenerate categories are non-degenerate; `~` respects the Deligne product; and the set `W`
of classes is an abelian group with `[C] · [D] = [C ⊠ D]`, neutral element the class of the
finite-dimensional vector spaces, and `[C]⁻¹ = [C^rev]`, where `C^rev` is `C` with the reversed
braiding (`reverseBraidedCategory`).

Catalogue: qt-thm-w-witt-classes-of-non-degenerate-braided-fusion-ca
First proved or stated (we believe): Davydov, Müger, Nikshych, Ostrik (2013), The Witt group of non-degenerate braided fusion categories. -/
theorem wittClasses_commGroup (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C], IsFusion k C → HasTrivialMugerCenter C →
        ∃ (C₀ : Type (v + 1)) (_ : Category.{v} C₀) (_ : Preadditive C₀) (_ : Linear k C₀)
          (_ : MonoidalCategory C₀) (_ : BraidedCategory C₀),
          IsFusion k C₀ ∧ HasTrivialMugerCenter C₀ ∧ IsBraidedEquivalent k C C₀) ∧
    (∀ (C : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C], IsFusion k C → HasTrivialMugerCenter C →
        IsWittRelated k C C ∧ @HasTrivialMugerCenter C _ _ (reverseBraidedCategory C) _) ∧
    (∀ (C D E : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C] [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
      [BraidedCategory D] [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
      [BraidedCategory E],
      IsFusion k C → IsFusion k D → IsFusion k E → HasTrivialMugerCenter C →
        HasTrivialMugerCenter D → HasTrivialMugerCenter E →
        (IsWittRelated k C D → IsWittRelated k D C) ∧
        (IsWittRelated k C D → IsWittRelated k D E → IsWittRelated k C E) ∧
        (IsBraidedEquivalent k C D → IsWittRelated k C D) ∧
        (∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
          (_ : MonoidalCategory P) (_ : MonoidalPreadditive P) (_ : MonoidalLinear k P)
          (_ : BraidedCategory P) (T : C × D ⥤ P) (_ : T.Monoidal),
          IsDeligneProduct k T ∧ IsProdBraided T) ∧
        ∀ (P : Type u) [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
          [MonoidalPreadditive P] [MonoidalLinear k P] [BraidedCategory P] (T : C × D ⥤ P)
          [T.Monoidal],
          IsDeligneProduct k T → IsProdBraided T → IsFusion k P ∧ HasTrivialMugerCenter P) ∧
    (∀ (C C' D D' P Q : Type (v + 1))
      [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
      [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C'] [BraidedCategory C']
      [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
      [Category.{v} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D'] [BraidedCategory D']
      [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P] [MonoidalPreadditive P]
      [MonoidalLinear k P] [BraidedCategory P]
      [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q] [MonoidalPreadditive Q]
      [MonoidalLinear k Q] [BraidedCategory Q]
      (T : C × D ⥤ P) [T.Monoidal] (T' : C' × D' ⥤ Q) [T'.Monoidal],
      IsWittRelated k C C' → IsWittRelated k D D' → IsDeligneProduct k T → IsProdBraided T →
        IsDeligneProduct k T' → IsProdBraided T' → IsWittRelated k P Q) ∧
    ∃ (W : Type (v + 2)) (_ : CommGroup W)
      (cls : ∀ (C : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C]
        [MonoidalCategory C] [BraidedCategory C], IsFusion k C → HasTrivialMugerCenter C → W),
      (∀ w : W, ∃ (C : Type (v + 1)) (_ : Category.{v} C) (_ : Preadditive C) (_ : Linear k C)
        (_ : MonoidalCategory C) (_ : BraidedCategory C) (hC : IsFusion k C)
        (hC' : HasTrivialMugerCenter C), cls C hC hC' = w) ∧
      (∀ (C D : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [BraidedCategory C] [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
        [BraidedCategory D] (hC : IsFusion k C) (hC' : HasTrivialMugerCenter C)
        (hD : IsFusion k D) (hD' : HasTrivialMugerCenter D),
        (cls C hC hC' = cls D hD hD' ↔ IsWittRelated k C D) ∧
        ∀ (P : Type (v + 1)) [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
          [MonoidalPreadditive P] [MonoidalLinear k P] [BraidedCategory P] (T : C × D ⥤ P)
          [T.Monoidal] (hP : IsFusion k P) (hP' : HasTrivialMugerCenter P),
          IsDeligneProduct k T → IsProdBraided T → cls C hC hC' * cls D hD hD' = cls P hP hP') ∧
      (∃ (h : IsFusion k (FGModuleCat.{v} k)) (h' : HasTrivialMugerCenter (FGModuleCat.{v} k)),
        cls (FGModuleCat.{v} k) h h' = 1) ∧
      ∀ (C : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [BraidedCategory C] (hC : IsFusion k C) (hC' : HasTrivialMugerCenter C)
        (hR : @HasTrivialMugerCenter C _ _ (reverseBraidedCategory C) _),
        (cls C hC hC')⁻¹ = @cls C _ _ _ _ (reverseBraidedCategory C) hC hR :=
  sorry

/-- **Higher central charges of a pseudounitary modular category.**  Let `C` be pseudounitary
modular with `d_i = FPdim(X_i)`, let `N` be the order of the T-matrix and `ζ = exp(2πi/N)`.
Dimensions, S-matrix, twists, `D² = ∑ d_i²` and `τ_1` lie in `ℚ(ζ)`, and `D²` is totally
positive.  For every `σ` the number `σ(τ_1) / √σ(D²)` equals `ε_σ σ(ξ_1)` and is a root of
unity, and exactly one index `k` has `σ(d_i) = s_{ik} / d_k` for all `i`.  If `n` is prime to
`N`, `m n ≡ 1` modulo `N` and `σ ζ = ζ^m`, then `τ_n = (D²/σ(D²)) θ_k^n σ(τ_1) ≠ 0`, and for
every cube root `γ` of `ξ_1` one has `θ_k = γ/σ²(γ)` and
`ξ_n = ε_σ σ(ξ_1) γ^n/σ²(γ)^n = (σ(τ_1)/√σ(D²)) γ^n/σ²(γ)^n`; thus `ξ_n` depends only on
`σ`, `ξ_1` and `ε_σ`.

Convention: the S-matrix is that of the source, `s_{ab} = Tr(c_{b,a*} ∘ c_{a*,b})`, and the T-matrix the diagonal matrix of the twists.

Catalogue: qt-thm-w-higher-central-charges-of-pseudounitary-modular
First proved or stated (we believe): Ng, Schopieray, Wang (2019), Higher Gauss sums of modular categories; Ng, Rowell, Wang, Zhang (2020), Higher central charges and Witt groups. -/
theorem higherCentralCharge_eq_signature_mul {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular ℂ θ) (hpu : IsPseudounitary C)
    (hd : ∀ a : SimpleClass C, ribbonScalarDim ℂ θ a.out = (FPdim a.out : ℂ))
    (N : ℕ) (hN : N = orderOf (twistMatrix ℂ θ))
    (ζ : ℂ) (hζ : ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    0 < N ∧
    (∀ a b : SimpleClass C, ribbonScalarDim ℂ θ a.out ∈ IntermediateField.adjoin ℚ {ζ} ∧
      dualSMatrix ℂ θ a b ∈ IntermediateField.adjoin ℚ {ζ} ∧
      twistScalar ℂ θ a.out ∈ IntermediateField.adjoin ℚ {ζ}) ∧
    premodularDim ℂ θ ∈ IntermediateField.adjoin ℚ {ζ} ∧
    higherGaussSum ℂ θ 1 ∈ IntermediateField.adjoin ℚ {ζ} ∧
    IsTotallyPositiveB (premodularDim ℂ θ) ∧
    globalDim ℂ C = premodularDim ℂ θ ∧
    ∃ (hd' : ∀ a : SimpleClass C, ribbonScalarDim ℂ θ a.out ∈ algebraicClosure ℚ ℂ)
      (hD : premodularDim ℂ θ ∈ algebraicClosure ℚ ℂ)
      (hτ : higherGaussSum ℂ θ 1 ∈ algebraicClosure ℚ ℂ)
      (hξ : higherCentralCharge θ 1 ∈ algebraicClosure ℚ ℂ)
      (hζ' : ζ ∈ algebraicClosure ℚ ℂ),
      ∀ σ : Gal(algebraicClosure ℚ ℂ/ℚ),
        ((σ ⟨_, hτ⟩ : algebraicClosure ℚ ℂ) : ℂ) /
            (Real.sqrt ((σ ⟨_, hD⟩ : algebraicClosure ℚ ℂ) : ℂ).re : ℝ) =
          ((dimensionSignature σ C : ℤ) : ℂ) *
            ((σ ⟨_, hξ⟩ : algebraicClosure ℚ ℂ) : ℂ) ∧
        IsOfFinOrder (((σ ⟨_, hτ⟩ : algebraicClosure ℚ ℂ) : ℂ) /
            (Real.sqrt ((σ ⟨_, hD⟩ : algebraicClosure ℚ ℂ) : ℂ).re : ℝ)) ∧
        (∃! k : SimpleClass C, ∀ i, ((σ ⟨_, hd' i⟩ : algebraicClosure ℚ ℂ) : ℂ) =
            dualSMatrix ℂ θ i k / ribbonScalarDim ℂ θ k.out) ∧
        ∀ (n m : ℤ) (k : SimpleClass C), IsCoprime n (N : ℤ) → m * n ≡ 1 [ZMOD (N : ℤ)] →
          ((σ ⟨ζ, hζ'⟩ : algebraicClosure ℚ ℂ) : ℂ) = ζ ^ m →
          (∀ i, ((σ ⟨_, hd' i⟩ : algebraicClosure ℚ ℂ) : ℂ) =
            dualSMatrix ℂ θ i k / ribbonScalarDim ℂ θ k.out) →
          higherGaussSum ℂ θ n ≠ 0 ∧
          higherGaussSum ℂ θ n =
            premodularDim ℂ θ / ((σ ⟨_, hD⟩ : algebraicClosure ℚ ℂ) : ℂ) *
              twistScalar ℂ θ k.out ^ n * ((σ ⟨_, hτ⟩ : algebraicClosure ℚ ℂ) : ℂ) ∧
          ∀ γ : ℂ, γ ^ 3 = higherCentralCharge θ 1 →
            ∃ hγ : γ ∈ algebraicClosure ℚ ℂ,
              twistScalar ℂ θ k.out = γ / ((σ (σ ⟨γ, hγ⟩) : algebraicClosure ℚ ℂ) : ℂ) ∧
              higherCentralCharge θ n =
                ((dimensionSignature σ C : ℤ) : ℂ) *
                  ((σ ⟨_, hξ⟩ : algebraicClosure ℚ ℂ) : ℂ) *
                  (γ ^ n / ((σ (σ ⟨γ, hγ⟩) : algebraicClosure ℚ ℂ) : ℂ) ^ n) ∧
              higherCentralCharge θ n =
                ((σ ⟨_, hτ⟩ : algebraicClosure ℚ ℂ) : ℂ) /
                  (Real.sqrt ((σ ⟨_, hD⟩ : algebraicClosure ℚ ℂ) : ℂ).re : ℝ) *
                  (γ ^ n / ((σ (σ ⟨γ, hγ⟩) : algebraicClosure ℚ ℂ) : ℂ) ^ n) :=
  sorry

/-- **Infinite rank of the torsion of the super Witt group from completely anisotropic s-simple
categories.**  The subgroup of the super Witt group of `ℂ` generated by the classes of finite
order of completely anisotropic s-simple slightly degenerate categories contains a sequence of
nontrivial elements that is independent: a product of powers of the first `n` of them is
trivial only if each factor is.

Convention: the group, which is abelian, is written multiplicatively; a slightly degenerate category comes with the embedding of `sVec` onto its Müger centre.

Catalogue: qt-thm-w-torsion-from-anisotropic-s-simple-classes-in-the
First proved or stated (we believe): Ng, Rowell, Wang, Zhang (2020), Higher central charges and Witt groups. -/
theorem infiniteRank_closure_torsion_anisotropic_sSimple :
    ∃ x : ℕ → SuperWittGroup.{0, 0} ℂ,
      (∀ i, x i ∈ Subgroup.closure
        {y | ∃ (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D) (_ : Linear ℂ D)
          (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : IsFusion ℂ D)
          (e : (SuperVec ℂ).1 ⥤ D) (_ : e.Braided) (_ : e.Additive) (_ : e.Linear ℂ)
          (_ : e.Full) (_ : e.Faithful) (h : e.essImage = mugerCenter D),
          IsSlightlyDegenerate ℂ D ∧ IsCompletelyAnisotropic ℂ D ∧ IsSSimple ℂ e ∧
            IsOfFinOrder y ∧ superWittClass ℂ e h = y}) ∧
      (∀ i, x i ≠ 1) ∧
      ∀ (n : ℕ) (m : Fin n → ℤ), (List.ofFn fun i : Fin n => x i ^ m i).prod = 1 →
        ∀ i : Fin n, x i ^ m i = 1 :=
  sorry

end TensorCat
