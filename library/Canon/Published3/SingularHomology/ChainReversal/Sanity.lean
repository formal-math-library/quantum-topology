import Canon.Published3.SingularHomology.ChainReversal
import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.SingularHomology.ChainModule
import Mathlib.Tactic

/-!
# Tests for the reversal of singular chains

The values of the chain map on points and on paths, its square, its naturality, and the property
for which it is used: composed with the reversal, the cup product of two cochains becomes, up to
the sign `(-1) ^ (p * q)`, the cup product in the other order.
-/

namespace Published3.SingularHomology.ChainReversalSanity

universe u v

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X]

/-! ### Reversed simplices -/

/-- The reversed simplex has the vertices of the simplex in the opposite order. -/
theorem reverseSimplex_vertex {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (i : Fin (n + 1)) :
    TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) (reverseSimplex σ)
        (stdSimplex.vertex (S := ℝ) i) =
      TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ (stdSimplex.vertex (S := ℝ) i.rev) := by
  rw [reverseSimplex, Equiv.apply_symm_apply]
  exact congrArg (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ)
    (stdSimplex.map_vertex (S := ℝ) (Fin.rev (n := n + 1)) i)

/-- Reversing a simplex twice gives it back. -/
theorem reverseSimplex_reverseSimplex {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    reverseSimplex (reverseSimplex σ) = σ := by
  apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).injective
  ext x
  rw [reverseSimplex, reverseSimplex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ
    (stdSimplex.map Fin.rev (stdSimplex.map Fin.rev x)) = _
  rw [stdSimplex.map_comp_apply, show (Fin.rev ∘ Fin.rev : Fin (n + 1) → Fin (n + 1)) = id from
    funext Fin.rev_rev, stdSimplex.map_id_apply]

/-- The front face of the reversed simplex is the reversed back face. -/
theorem frontFace_reverseSimplex {p n : ℕ} (h : p ≤ n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).map (frontFace p n).op (reverseSimplex σ) =
      reverseSimplex ((TopCat.toSSet.obj (TopCat.of X)).map (backFace p n).op σ) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋p⦌)).injective
  ext x
  change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ
      (stdSimplex.map Fin.rev (stdSimplex.map (frontFace p n) x)) =
    TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ
      (stdSimplex.map (backFace p n) (stdSimplex.map Fin.rev x))
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  congr 2
  funext j
  refine Fin.ext ?_
  have hj : (j : ℕ) ≤ p := Nat.lt_succ_iff.1 j.isLt
  change n + 1 - (min (j : ℕ) n + 1) = n - (p - (p + 1 - ((j : ℕ) + 1)))
  omega

/-- The back face of the reversed simplex is the reversed front face. -/
theorem backFace_reverseSimplex {p n : ℕ} (h : p ≤ n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).map (backFace p n).op (reverseSimplex σ) =
      reverseSimplex ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace p n).op σ) := by
  rw [← reverseSimplex_reverseSimplex ((TopCat.toSSet.obj (TopCat.of X)).map _ _),
    ← frontFace_reverseSimplex h, reverseSimplex_reverseSimplex]

/-! ### The chain map -/

/-- The value of the reversal on the chain of a singular simplex. -/
theorem reversal_singularSimplexChain {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ((chainReversal R X).f n).hom (singularSimplexChain R σ) =
      (-1 : ℤ) ^ (n * (n + 1) / 2) • singularSimplexChain R (reverseSimplex σ) := by
  have h := congrArg (fun f => f.hom (ULift.up 1 : ULift.{u} R)) (ι_reversalHom R σ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
    LinearMap.smul_apply] at h
  exact h

/-- On `0`-chains the reversal is the identity. -/
theorem reversal_zero : (chainReversal R X).f 0 = 𝟙 _ := by
  refine ModuleCat.hom_ext (singularChain_linearMap_ext R fun σ => ?_)
  have h : reverseSimplex σ = σ := by
    apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌)).injective
    ext x
    rw [reverseSimplex, Equiv.apply_symm_apply]
    exact congrArg (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌) σ)
      (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)
  rw [reversal_singularSimplexChain, h]
  exact one_smul ℤ _

/-- On the one-point space the reversal fixes the chain of the point. -/
theorem reversal_point (σ : (TopCat.toSSet.obj (TopCat.of PUnit.{1})) _⦋0⦌) :
    ((chainReversal ℤ PUnit.{1}).f 0).hom (singularSimplexChain ℤ σ) =
      singularSimplexChain ℤ σ := by
  rw [reversal_zero]
  rfl

/-- On `1`-chains the reversal sends a path to minus the reversed path. -/
theorem reversal_one (γ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    ((chainReversal R X).f 1).hom (singularSimplexChain R γ) =
      -singularSimplexChain R (reverseSimplex γ) := by
  rw [reversal_singularSimplexChain]
  exact neg_one_zsmul _

/-- On `2`-chains the reversal sends a triangle to minus the reversed triangle, and on `3`-chains
a tetrahedron to the reversed tetrahedron. -/
theorem reversal_two_three (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋3⦌) :
    ((chainReversal R X).f 2).hom (singularSimplexChain R σ) =
        -singularSimplexChain R (reverseSimplex σ) ∧
      ((chainReversal R X).f 3).hom (singularSimplexChain R τ) =
        singularSimplexChain R (reverseSimplex τ) := by
  rw [reversal_singularSimplexChain, reversal_singularSimplexChain]
  exact ⟨by norm_num, by norm_num⟩

/-- The reversal is an involution. -/
theorem reversal_comp_self : chainReversal R X ≫ chainReversal R X = 𝟙 _ := by
  ext n : 1
  refine ModuleCat.hom_ext (singularChain_linearMap_ext R fun σ => ?_)
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    reversal_singularSimplexChain, map_zsmul, reversal_singularSimplexChain, smul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, reverseSimplex_reverseSimplex]
  rfl

/-- The reversal is natural: it commutes with the chain maps of continuous maps. -/
theorem reversal_naturality {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) :
    chainReversal R X ≫ singularChainMap R f = singularChainMap R f ≫ chainReversal R Y := by
  ext n : 1
  refine ModuleCat.hom_ext (singularChain_linearMap_ext R fun σ => ?_)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    reversal_singularSimplexChain, map_zsmul, map_singularSimplexChain, map_singularSimplexChain,
    reversal_singularSimplexChain]
  rfl

/-! ### The cup product -/

/-- The value of a cochain on a chain. -/
noncomputable def evalChain {n : ℕ} (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → R)
    (c : (singularChainComplexB R X).X n) : R :=
  Finsupp.linearCombination R φ (singularChainLinearEquivFinsupp R X n c)

/-- The cochain `φ` after the reversal of chains. -/
noncomputable def pullBack {n : ℕ} (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → R)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : R :=
  evalChain R φ (((chainReversal R X).f n).hom (singularSimplexChain R σ))

/-- The value of a cochain after the reversal. -/
theorem pullBack_apply {n : ℕ} (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → R)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    pullBack R φ σ = (-1) ^ (n * (n + 1) / 2) * φ (reverseSimplex σ) := by
  rw [pullBack, evalChain, reversal_singularSimplexChain, map_zsmul,
    singularChainLinearEquivFinsupp_singularSimplexChain, map_zsmul,
    Finsupp.linearCombination_single, one_smul, zsmul_eq_mul]
  norm_num

/-- Reversal exchanges the factors of a cup product: `ρ^* φ ⌣ ρ^* ψ` is `(-1) ^ (p * q)` times
`ρ^* (ψ ⌣ φ)`. The two sides are cochains of degrees `p + q` and `q + p`. -/
theorem cup_pullBack {p q : ℕ} (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ → R)
    (ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ → R)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p + q⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q + p⦌) (h : HEq σ τ) :
    cochainCup (LinearMap.mul R R) p q (pullBack R φ) (pullBack R ψ) σ =
      (-1) ^ (p * q) * pullBack R (cochainCup (LinearMap.mul R R) q p ψ φ) τ := by
  have key (m : ℕ) (hm : m = q + p) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
      (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q + p⦌) (h : HEq σ τ) :
      pullBack R (cochainCup (LinearMap.mul R R) q p ψ φ) τ = (-1) ^ (m * (m + 1) / 2) *
        (ψ ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace q m).op (reverseSimplex σ)) *
          φ ((TopCat.toSSet.obj (TopCat.of X)).map (backFace p m).op (reverseSimplex σ))) := by
    subst hm
    obtain rfl := eq_of_heq h
    exact pullBack_apply R _ _
  have hs : (-1 : R) ^ ((p + q) * (p + q + 1) / 2) =
      (-1) ^ (p * q) * ((-1) ^ (p * (p + 1) / 2) * (-1) ^ (q * (q + 1) / 2)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    obtain ⟨a, ha⟩ := Nat.even_mul_succ_self p
    obtain ⟨b, hb⟩ := Nat.even_mul_succ_self q
    rw [show (p + q) * (p + q + 1) = (a + b + p * q) * 2 by nlinarith, ha, hb]
    omega
  rw [key _ (Nat.add_comm p q) σ τ h, frontFace_reverseSimplex (Nat.le_add_left q p),
    backFace_reverseSimplex (Nat.le_add_right p q), hs]
  change pullBack R φ _ * pullBack R ψ _ = _
  rw [pullBack_apply, pullBack_apply]
  have h1 : ((-1 : R) ^ (p * q)) * (-1) ^ (p * q) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (-(-1) ^ (p * (p + 1) / 2) * (-1) ^ (q * (q + 1) / 2) *
    φ (reverseSimplex ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace p (p + q)).op σ)) *
    ψ (reverseSimplex ((TopCat.toSSet.obj (TopCat.of X)).map (backFace q (p + q)).op σ))) * h1

/-! ### The reversal is not the identity -/

/-- The identity path of the interval, as a singular simplex. -/
noncomputable def idPath : (TopCat.toSSet.obj (TopCat.of (stdSimplex ℝ (Fin 2)))) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of (stdSimplex ℝ (Fin 2))) (op ⦋1⦌)).symm (ContinuousMap.id _)

/-- The reversal of the identity path is another path. -/
theorem reverseSimplex_idPath_ne : reverseSimplex idPath ≠ idPath := by
  intro h
  have h1 := reverseSimplex_vertex idPath 0
  rw [h, idPath, Equiv.apply_symm_apply] at h1
  have h2 := congrArg (fun x : stdSimplex ℝ (Fin 2) => x 0) h1
  simp at h2

/-- The reversal of the chain of the identity path is neither this chain nor its negative. -/
theorem reversal_idPath_ne :
    ((chainReversal ℤ (stdSimplex ℝ (Fin 2))).f 1).hom (singularSimplexChain ℤ idPath) ≠
        singularSimplexChain ℤ idPath ∧
      ((chainReversal ℤ (stdSimplex ℝ (Fin 2))).f 1).hom (singularSimplexChain ℤ idPath) ≠
        -singularSimplexChain ℤ idPath := by
  classical
  rw [reversal_one]
  constructor
  · intro h
    have h1 := congrArg (fun c => singularChainLinearEquivFinsupp ℤ _ 1 c idPath) h
    simp only [map_neg, singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.neg_apply,
      Finsupp.single_apply, if_neg reverseSimplex_idPath_ne] at h1
    simp at h1
  · intro h
    have h1 := congrArg (fun c => singularChainLinearEquivFinsupp ℤ _ 1 c idPath) h
    simp only [map_neg, singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.neg_apply,
      Finsupp.single_apply, if_neg reverseSimplex_idPath_ne] at h1
    simp at h1

end Published3.SingularHomology.ChainReversalSanity
