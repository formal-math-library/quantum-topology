import Canon.Algebra.Lie.UniversalEnveloping.Filtration
import Canon.Published5.PBWMonomial
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for Poincaré–Birkhoff–Witt monomials
-/

namespace Published5.PBWMonomialTests

open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LinearOrder ι] (x : ι → L)

/-- The monomial with exponents zero is `1`. -/
theorem pbwMonomial_zero : pbwMonomial R x 0 = 1 := by
  simp [pbwMonomial]

/-- The monomial with one exponent is a power. -/
theorem pbwMonomial_single (i : ι) (n : ℕ) :
    pbwMonomial R x (Finsupp.single i n) = UniversalEnvelopingAlgebra.ι R (x i) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Finsupp.single_zero, pbwMonomial_zero, pow_zero]
  · simp [pbwMonomial, Finsupp.support_single i hn.ne']

/-- For a family with indices `1, …, n` the monomial is the product of all powers in this order. -/
theorem pbwMonomial_eq_prod_ofFn {n : ℕ} (x : Fin n → L) (k : Fin n →₀ ℕ) :
    pbwMonomial R x k = (List.ofFn fun i => UniversalEnvelopingAlgebra.ι R (x i) ^ k i).prod := by
  have h : k.support.sort = (List.finRange n).filter fun i => k i ≠ 0 :=
    List.Perm.eq_of_pairwise' (Finset.pairwise_sort k.support (· ≤ ·))
      ((List.pairwise_le_finRange n).filter _)
      ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((List.nodup_finRange n).filter _)).2
        fun i => by simp)
  have h1 (l : List (Fin n)) :
      ((l.filter fun i => k i ≠ 0).map fun i => UniversalEnvelopingAlgebra.ι R (x i) ^ k i).prod =
        (l.map fun i => UniversalEnvelopingAlgebra.ι R (x i) ^ k i).prod := by
    induction l with
    | nil => rfl
    | cons i l ih => by_cases hi : k i = 0 <;> simp_all
  rw [pbwMonomial, h, h1, List.ofFn_eq_map]

/-- The monomials are the products `x j₁ ⋯ x jₘ` with `j₁ ≤ ⋯ ≤ jₘ`: the exponent of an index is the
number of times it occurs. -/
theorem pbwMonomial_eq_prod_sort (k : ι →₀ ℕ) : pbwMonomial R x k =
    ((Finsupp.toMultiset k).sort.map fun i => UniversalEnvelopingAlgebra.ι R (x i)).prod := by
  have h : (Finsupp.toMultiset k).sort =
      (k.support.sort.map fun i => List.replicate (k i) i).flatten := by
    refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) ?_ (Multiset.coe_eq_coe.1 ?_)
    · rw [← List.flatMap_def, List.pairwise_flatMap]
      refine ⟨fun i _ => List.pairwise_replicate.2 (Or.inr le_rfl),
        (Finset.pairwise_sort k.support (· ≤ ·)).imp fun hab y hy z hz => ?_⟩
      rwa [List.eq_of_mem_replicate hy, List.eq_of_mem_replicate hz]
    · rw [Multiset.sort_eq, ← List.flatMap_def, ← Multiset.coe_bind, Finset.sort_eq,
        Finsupp.toMultiset_apply, Finsupp.sum]
      simp only [Multiset.nsmul_singleton, Multiset.coe_replicate]
      rfl
  rw [h, pbwMonomial, List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  simp

section Span

/-- The image of `L` lies in the first step of the filtration. -/
theorem ι_mem_standardFiltration (y : L) :
    UniversalEnvelopingAlgebra.ι R y ∈ standardFiltration R L 1 := by
  rw [standardFiltration, pow_one]
  exact Submodule.mem_sup_right ⟨y, rfl⟩

/-- The steps of the filtration multiply. -/
theorem mul_mem_standardFiltration {p q : ℕ} {u v : UniversalEnvelopingAlgebra R L}
    (hu : u ∈ standardFiltration R L p) (hv : v ∈ standardFiltration R L q) :
    u * v ∈ standardFiltration R L (p + q) := by
  rw [standardFiltration, pow_add]
  exact Submodule.mul_mem_mul hu hv

omit [LinearOrder ι] in
/-- A product of `p` elements of `L` lies in step `p`. -/
theorem prod_mem_standardFiltration (l : List ι) :
    (l.map fun i => UniversalEnvelopingAlgebra.ι R (x i)).prod ∈
      standardFiltration R L l.length := by
  induction l with
  | nil =>
    rw [standardFiltration, List.length_nil, pow_zero]
    exact Submodule.one_le.1 le_rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact mul_mem_standardFiltration (ι_mem_standardFiltration _) ih

/-- A further factor can be moved to its place in an ordered product, up to a term of lower
degree. -/
theorem mul_prod_sub_mem (i : ι) (l : List ι) :
    UniversalEnvelopingAlgebra.ι R (x i) *
        (l.map fun i => UniversalEnvelopingAlgebra.ι R (x i)).prod -
      ((l.orderedInsert (· ≤ ·) i).map fun i => UniversalEnvelopingAlgebra.ι R (x i)).prod ∈
        standardFiltration R L l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.orderedInsert]
    split_ifs with h
    · simp
    · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons, add_comm]
      have h1 := mul_mem_standardFiltration (ι_mem_standardFiltration (R := R) ⁅x i, x j⁆)
        (prod_mem_standardFiltration (R := R) x l)
      have h2 := mul_mem_standardFiltration (ι_mem_standardFiltration (R := R) (x j)) ih
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket] at h1
      convert add_mem h1 h2 using 1
      simp only [sub_mul, mul_sub, mul_assoc]
      abel

/-- The monomials of degree at most `p` span step `p` of the filtration by the number of factors, if
the family spans the Lie algebra. -/
theorem standardFiltration_eq_span (hx : Submodule.span R (Set.range x) = ⊤) (p : ℕ) :
    standardFiltration R L p = Submodule.span R (pbwMonomial R x '' {k | k.degree ≤ p}) := by
  have hmono : Monotone (standardFiltration R L) := fun _ _ h => pow_le_pow_right' le_sup_left h
  have hcard (k : ι →₀ ℕ) : (Finsupp.toMultiset k).sort.length = k.degree := by
    rw [Multiset.length_sort, Finsupp.card_toMultiset]
    rfl
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction p with
    | zero =>
      rw [standardFiltration, pow_zero, Submodule.one_eq_span, Submodule.span_le,
        Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨0, by simp, pbwMonomial_zero x⟩
    | succ p ih =>
      have hle := Submodule.span_mono (R := R) (Set.image_mono (f := pbwMonomial R x)
        fun (k : ι →₀ ℕ) (hk : k.degree ≤ p) => hk.trans p.le_succ)
      have hrange : LinearMap.range (UniversalEnvelopingAlgebra.ι R (L := L)).toLinearMap =
          Submodule.span R (Set.range fun i => UniversalEnvelopingAlgebra.ι R (x i)) := by
        rw [← Submodule.map_top, ← hx, Submodule.map_span, ← Set.range_comp]
        rfl
      rw [standardFiltration, pow_succ', Submodule.sup_mul, one_mul]
      refine sup_le (ih.trans hle) ((mul_le_mul' hrange.le ih).trans ?_)
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
      have h1 := mul_prod_sub_mem (R := R) x i (Finsupp.toMultiset k).sort
      have h2 : (Finsupp.toMultiset k).sort.orderedInsert (· ≤ ·) i =
          (Finsupp.toMultiset (k + Finsupp.single i 1)).sort := by
        refine List.Perm.eq_of_pairwise' ((Multiset.pairwise_sort _ _).orderedInsert i _)
          (Multiset.pairwise_sort _ _) ((List.perm_orderedInsert _ i _).trans
            (Multiset.coe_eq_coe.1 ?_))
        rw [← Multiset.cons_coe, Multiset.sort_eq, Multiset.sort_eq, map_add,
          Finsupp.toMultiset_single, one_smul, add_comm, Multiset.singleton_add]
      rw [hcard, h2, ← pbwMonomial_eq_prod_sort, ← pbwMonomial_eq_prod_sort] at h1
      have h3 : pbwMonomial R x (k + Finsupp.single i 1) ∈
          Submodule.span R (pbwMonomial R x '' {k | k.degree ≤ p + 1}) :=
        Submodule.subset_span ⟨_, by
          rw [Set.mem_ofPred_eq, map_add, Finsupp.degree_single]
          exact Nat.succ_le_succ hk, rfl⟩
      have h4 := add_mem (hle (ih (hmono hk h1))) h3
      rwa [sub_add_cancel] at h4
  · rintro _ ⟨k, hk, rfl⟩
    rw [pbwMonomial_eq_prod_sort]
    exact hmono ((hcard k).trans_le hk) (prod_mem_standardFiltration x _)

/-- In an ordered basis `x₁, …, xₙ` of a Lie algebra over a field the monomials are the products
`x₁^{k₁} ⋯ xₙ^{kₙ}`, and those of degree at most `p` span step `p` of the filtration. -/
theorem pbwMonomial_basis {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {n : ℕ}
    (b : Module.Basis (Fin n) K L) (p : ℕ) :
    (∀ k, pbwMonomial K b k =
        (List.ofFn fun i => UniversalEnvelopingAlgebra.ι K (b i) ^ k i).prod) ∧
      standardFiltration K L p = Submodule.span K (pbwMonomial K b '' {k | k.degree ≤ p}) :=
  ⟨pbwMonomial_eq_prod_ofFn b, standardFiltration_eq_span b b.span_eq p⟩

end Span

/-- A homomorphism to an associative algebra sends the monomial to the same product of powers. -/
theorem lift_pbwMonomial {A : Type*} [Ring A] [Algebra R A] (f : L →ₗ⁅R⁆ A) (k : ι →₀ ℕ) :
    lift R f (pbwMonomial R x k) = (k.support.sort.map fun i => f (x i) ^ k i).prod := by
  rw [pbwMonomial, map_list_prod, List.map_map]
  exact congrArg _ (List.map_congr_left fun i _ => by simp)

/-- Example: for the matrix units `E₁₂, E₂₁` the monomial with both exponents `1` acts on the plane
as `E₁₂ E₂₁ = E₁₁`, and in the opposite order as `E₂₁ E₁₂ = E₂₂`. -/
theorem lift_pbwMonomial_matrix :
    lift ℤ (LieHom.id : Matrix (Fin 2) (Fin 2) ℤ →ₗ⁅ℤ⁆ _) (pbwMonomial ℤ
        ![!![0, 1; 0, 0], !![0, 0; 1, 0]] (Finsupp.equivFunOnFinite.symm 1)) = !![1, 0; 0, 0] ∧
      lift ℤ (LieHom.id : Matrix (Fin 2) (Fin 2) ℤ →ₗ⁅ℤ⁆ _) (pbwMonomial ℤ
        ![!![0, 0; 1, 0], !![0, 1; 0, 0]] (Finsupp.equivFunOnFinite.symm 1)) = !![0, 0; 0, 1] := by
  constructor <;> simp [pbwMonomial_eq_prod_ofFn] <;> decide

/-- The monomials in a basis of a commutative Lie algebra are linearly independent. -/
theorem linearIndependent_pbwMonomial [IsLieAbelian L] (b : Module.Basis ι R L) :
    LinearIndependent R (pbwMonomial R b) := by
  let f : L →ₗ⁅R⁆ MvPolynomial ι R :=
    { b.constr R MvPolynomial.X with
      map_lie' := fun {y z} => by
        rw [trivial_lie_zero, LieRing.of_associative_ring_bracket, mul_comm, sub_self]
        exact map_zero (b.constr R MvPolynomial.X) }
  have hf : (lift R f).toLinearMap ∘ pbwMonomial R b = fun k => MvPolynomial.monomial k 1 := by
    funext k
    change lift R f (pbwMonomial R b k) = _
    rw [lift_pbwMonomial, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod,
      ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
    exact Finset.prod_congr rfl fun i _ => congrArg (· ^ k i) (b.constr_basis R _ i)
  exact LinearIndependent.of_comp (lift R f).toLinearMap (hf ▸
    (MvPolynomial.basisMonomials ι R).linearIndependent)

end Published5.PBWMonomialTests
