import Canon.Lemmas.KhovanovRozansky.MOYDigon
import Canon.Topology.Knot.KhovanovRozansky.MOY.Sanity
import Canon.Topology.Knot.KhovanovRozansky.VertexDuplex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests for the factorization at a vertex of a MOY graph

The first section is about Koszul factorizations of two pairs and the rank of a Koszul
factorization. The second is about variables of which some are marked as outgoing: the elementary
symmetric polynomials of the two kinds of variables, their differences, the signed sum of powers,
the number of factors, and the fact that the signed sum of powers is a combination of the
differences when the two kinds have equally many variables. The third is about the vertices of an
arbitrary MOY graph: the potential, the differences and the number of factors at each type of
vertex, the two maps of the factorization, the existence of a choice of the elements `g_i` at every
vertex of a graph whose labels are at most `n/2`, and the agreement of the ingredients with those
of the library's graded model of `C_v`. The last is the digon graph for `sl₄`, with the elements
`g₁`, `g₂` at its vertex and the two maps of `C_t` written out.
-/

namespace MOYGraph

open MvPolynomial TensorProduct

/-! ### Koszul factorizations of two pairs, and their rank -/

section Koszul

variable {R : Type} [CommRing R]

/-- For two pairs the map `M⁰ → M¹` of `{a₁, b₁} ⊗ {a₂, b₂}` has the matrix
`[[a₂, b₁], [a₁, -b₂]]` on the generators `1 ⊗ 1` of the two summands, and the map `M¹ → M⁰` has
the matrix `[[b₂, b₁], [a₁, -a₂]]`. -/
theorem koszulFactorization_two_apply (a b : Fin 2 → R) :
    ((Duplex.koszulFactorization 2 a b).d₀ ((1 : R) ⊗ₜ[R] (1 : R), 0) =
          (a 1 • ((1 : R) ⊗ₜ[R] (1 : R)), a 0 • ((1 : R) ⊗ₜ[R] (1 : R))) ∧
        (Duplex.koszulFactorization 2 a b).d₀ (0, (1 : R) ⊗ₜ[R] (1 : R)) =
          (b 0 • ((1 : R) ⊗ₜ[R] (1 : R)), -(b 1 • ((1 : R) ⊗ₜ[R] (1 : R))))) ∧
      (Duplex.koszulFactorization 2 a b).d₁ ((1 : R) ⊗ₜ[R] (1 : R), 0) =
          (b 1 • ((1 : R) ⊗ₜ[R] (1 : R)), a 0 • ((1 : R) ⊗ₜ[R] (1 : R))) ∧
        (Duplex.koszulFactorization 2 a b).d₁ (0, (1 : R) ⊗ₜ[R] (1 : R)) =
          (b 0 • ((1 : R) ⊗ₜ[R] (1 : R)), -(a 1 • ((1 : R) ⊗ₜ[R] (1 : R)))) := by
  refine ⟨⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · show (1 : R) ⊗ₜ[R] (a 1 • (1 : R)) + (TensorProduct.map (b 0 • LinearMap.id) LinearMap.id) 0
      = _
    rw [map_zero, add_zero, tmul_smul]
  · show (a 0 • (1 : R)) ⊗ₜ[R] (1 : R) + (-TensorProduct.map LinearMap.id (b 1 • LinearMap.id)) 0
      = a 0 • ((1 : R) ⊗ₜ[R] (1 : R))
    rw [map_zero, add_zero, smul_tmul']
  · show (TensorProduct.map LinearMap.id (a 1 • LinearMap.id)) 0 + (b 0 • (1 : R)) ⊗ₜ[R] (1 : R)
      = _
    rw [map_zero, zero_add, smul_tmul']
  · show (TensorProduct.map (a 0 • LinearMap.id) LinearMap.id) 0 + -((1 : R) ⊗ₜ[R] (b 1 • (1 : R)))
      = _
    rw [map_zero, zero_add, tmul_smul]
  · show (1 : R) ⊗ₜ[R] (b 1 • (1 : R)) + (TensorProduct.map (b 0 • LinearMap.id) LinearMap.id) 0
      = _
    rw [map_zero, add_zero, tmul_smul]
  · show (a 0 • (1 : R)) ⊗ₜ[R] (1 : R) + (-TensorProduct.map LinearMap.id (a 1 • LinearMap.id)) 0
      = a 0 • ((1 : R) ⊗ₜ[R] (1 : R))
    rw [map_zero, add_zero, smul_tmul']
  · show (TensorProduct.map LinearMap.id (b 1 • LinearMap.id)) 0 + (b 0 • (1 : R)) ⊗ₜ[R] (1 : R)
      = _
    rw [map_zero, zero_add, smul_tmul']
  · show (TensorProduct.map (a 0 • LinearMap.id) LinearMap.id) 0 + -((1 : R) ⊗ₜ[R] (a 1 • (1 : R)))
      = _
    rw [map_zero, zero_add, tmul_smul]

/-- The two modules of the Koszul factorization of `m ≥ 1` pairs are free of rank `2 ^ (m - 1)`. -/
theorem koszulFactorization_free_finrank [Nontrivial R] :
    ∀ {m : ℕ} (a b : Fin m → R), 0 < m →
      (Module.Free R (Duplex.koszulFactorization m a b).X₀ ∧
          Module.finrank R (Duplex.koszulFactorization m a b).X₀ = 2 ^ (m - 1)) ∧
        Module.Free R (Duplex.koszulFactorization m a b).X₁ ∧
          Module.finrank R (Duplex.koszulFactorization m a b).X₁ = 2 ^ (m - 1)
  | 0, _, _, h => absurd h (lt_irrefl 0)
  | 1, _, _, _ => ⟨⟨Module.Free.self R, Module.finrank_self R⟩, Module.Free.self R,
      Module.finrank_self R⟩
  | m + 2, a, b, _ => by
    obtain ⟨⟨f₀, r₀⟩, f₁, r₁⟩ := koszulFactorization_free_finrank (fun i => a i.castSucc)
      (fun i => b i.castSucc) (Nat.succ_pos m)
    set K := Duplex.koszulFactorization (m + 1) (fun i => a i.castSucc) fun i => b i.castSucc
    have g₀ : Module.Finite R K.X₀ := Module.finite_of_finrank_pos (by rw [r₀]; positivity)
    have g₁ : Module.Finite R K.X₁ := Module.finite_of_finrank_pos (by rw [r₁]; positivity)
    have e : Module.finrank R R = 1 := Module.finrank_self R
    have s : 2 ^ (m + 1 - 1) * 1 + 2 ^ (m + 1 - 1) * 1 = 2 ^ (m + 2 - 1) := by
      rw [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 from rfl]
      ring
    refine ⟨⟨(inferInstance : Module.Free R ((K.X₀ ⊗[R] R) × (K.X₁ ⊗[R] R))), ?_⟩,
      (inferInstance : Module.Free R ((K.X₀ ⊗[R] R) × (K.X₁ ⊗[R] R))), ?_⟩
    · show Module.finrank R ((K.X₀ ⊗[R] R) × (K.X₁ ⊗[R] R)) = 2 ^ (m + 2 - 1)
      rw [Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct, r₀, r₁,
        e, s]
    · show Module.finrank R ((K.X₀ ⊗[R] R) × (K.X₁ ⊗[R] R)) = 2 ^ (m + 2 - 1)
      rw [Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct, r₀, r₁,
        e, s]

end Koszul

/-! ### Variables with a marking -/

section Variables

variable {k : Type} [CommRing k] {ι : Type} [Fintype ι] (out : ι → Bool)

/-- Value. The elementary symmetric polynomial of index `0` is `1`, for either kind of
variables. -/
theorem vertexDuplex.esymmOf_zero (b : Bool) : vertexDuplex.esymmOf k out b 0 = 1 := by
  simp [vertexDuplex.esymmOf]

/-- Value. The elementary symmetric polynomial of index `1` is the sum of the variables of the
given kind. -/
theorem vertexDuplex.esymmOf_one (b : Bool) :
    vertexDuplex.esymmOf k out b 1 = ∑ x ∈ Finset.univ.filter (fun x => out x = b), X x := by
  simp [vertexDuplex.esymmOf, Finset.powersetCard_one]

/-- Value. The elementary symmetric polynomial whose index is the number of variables of the
given kind is their product, and those of larger index vanish. -/
theorem vertexDuplex.esymmOf_card (b : Bool) :
    vertexDuplex.esymmOf k out b (Finset.univ.filter fun x => out x = b).card =
        ∏ x ∈ Finset.univ.filter (fun x => out x = b), X x ∧
      ∀ i, (Finset.univ.filter fun x => out x = b).card < i →
        vertexDuplex.esymmOf k out b i = 0 := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [vertexDuplex.esymmOf, Finset.powersetCard_self, Finset.sum_singleton]
  · rw [vertexDuplex.esymmOf, Finset.powersetCard_eq_empty.2 hi, Finset.sum_empty]

/-- Property. Substituting elements `f x` of a commutative ring for the variables turns the
elementary symmetric polynomial of the variables of a kind into the elementary symmetric function
of the elements `f x` for `x` of that kind. -/
theorem vertexDuplex.aeval_esymmOf {A : Type} [CommRing A] [Algebra k A] (f : ι → A) (b : Bool)
    (i : ℕ) :
    aeval f (vertexDuplex.esymmOf k out b i) =
      ((Finset.univ.filter fun x => out x = b).val.map f).esymm i := by
  rw [Finset.esymm_map_val]
  simp [vertexDuplex.esymmOf]

/-- Property. When every variable is marked as outgoing, the outgoing elementary symmetric
polynomials are the elementary symmetric polynomials in all the variables, and the incoming ones
of positive index vanish. -/
theorem vertexDuplex.esymmOf_of_forall_true (h : ∀ x, out x = true) (i : ℕ) :
    vertexDuplex.esymmOf k out true i = esymm ι k i ∧
      vertexDuplex.esymmOf k out false (i + 1) = 0 := by
  have h1 : (Finset.univ.filter fun x => out x = true) = Finset.univ :=
    Finset.filter_true_of_mem fun x _ => h x
  have h2 : (Finset.univ.filter fun x => out x = false) = ∅ :=
    Finset.filter_false_of_mem fun x _ => by simp [h x]
  refine ⟨?_, ?_⟩
  · rw [vertexDuplex.esymmOf, h1]
    rfl
  · rw [vertexDuplex.esymmOf, h2, Finset.powersetCard_eq_empty.2 (by simp), Finset.sum_empty]

/-- Value. The difference of index `0` vanishes: both elementary symmetric polynomials are `1`. -/
theorem vertexDuplex.sigmaOf_zero : vertexDuplex.sigmaOf k out 0 = 0 := by
  simp [vertexDuplex.sigmaOf, vertexDuplex.esymmOf]

/-- Property. When every variable is marked as outgoing, the differences of positive index are
the elementary symmetric polynomials in all the variables: the case of a vertex that all three
edges leave. -/
theorem vertexDuplex.sigmaOf_of_forall_true (h : ∀ x, out x = true) (i : ℕ) :
    vertexDuplex.sigmaOf k out (i + 1) = esymm ι k (i + 1) := by
  rw [vertexDuplex.sigmaOf, (vertexDuplex.esymmOf_of_forall_true out h (i + 1)).1,
    (vertexDuplex.esymmOf_of_forall_true out h i).2, sub_zero]

/-- Property. When no variable is marked as outgoing, the differences of positive index are the
negatives of the elementary symmetric polynomials in all the variables: the case of a vertex that
all three edges enter. -/
theorem vertexDuplex.sigmaOf_of_forall_false (h : ∀ x, out x = false) (i : ℕ) :
    vertexDuplex.sigmaOf k out (i + 1) = -esymm ι k (i + 1) := by
  have h1 : (Finset.univ.filter fun x => out x = false) = Finset.univ :=
    Finset.filter_true_of_mem fun x _ => h x
  have h2 : (Finset.univ.filter fun x => out x = true) = ∅ :=
    Finset.filter_false_of_mem fun x _ => by simp [h x]
  rw [vertexDuplex.sigmaOf, vertexDuplex.esymmOf, vertexDuplex.esymmOf, h1, h2,
    Finset.powersetCard_eq_empty.2 (by simp), Finset.sum_empty, zero_sub]
  rfl

/-- Property. When every variable is marked as outgoing, the signed sum of powers is the power
sum of all the variables; when none is, it is the negative of the power sum. -/
theorem vertexDuplex.potentialOf_of_forall (N : ℕ) :
    ((∀ x, out x = true) → vertexDuplex.potentialOf k out N = psum ι k N) ∧
      ((∀ x, out x = false) → vertexDuplex.potentialOf k out N = -psum ι k N) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [vertexDuplex.potentialOf, Finset.filter_true_of_mem fun x _ => h x,
      Finset.filter_false_of_mem fun x _ => by simp [h x], Finset.sum_empty, sub_zero]
    rfl
  · rw [vertexDuplex.potentialOf, Finset.filter_true_of_mem fun x _ => h x,
      Finset.filter_false_of_mem fun x _ => by simp [h x], Finset.sum_empty, zero_sub]
    rfl

/-- Property. The signed sum of `N`-th powers is homogeneous of degree `N`. -/
theorem vertexDuplex.potentialOf_isHomogeneous (N : ℕ) :
    (vertexDuplex.potentialOf k out N).IsHomogeneous N := by
  have key : ∀ x : ι, (X x ^ N : MvPolynomial ι k).IsHomogeneous N := fun x => by
    simpa using (isHomogeneous_X k x).pow N
  exact (IsHomogeneous.sum _ _ _ fun x _ => key x).sub (IsHomogeneous.sum _ _ _ fun x _ => key x)

/-- Property. The difference of index `i` is homogeneous of degree `i`. -/
theorem vertexDuplex.sigmaOf_isHomogeneous (i : ℕ) :
    (vertexDuplex.sigmaOf k out i).IsHomogeneous i := by
  have key : ∀ b, (vertexDuplex.esymmOf k out b i).IsHomogeneous i := fun b =>
    IsHomogeneous.sum _ _ _ fun t ht => by
      have := IsHomogeneous.prod t (fun x => (X x : MvPolynomial ι k)) (fun _ => 1)
        fun x _ => isHomogeneous_X k x
      rwa [Finset.sum_const, (Finset.mem_powersetCard.1 ht).2, smul_eq_mul, mul_one] at this
  exact (key true).sub (key false)

/-- Value. When all the variables are of one kind, the number of factors is the number of
variables. -/
theorem vertexDuplex.lengthOf_of_forall (b : Bool) (h : ∀ x, out x = b) :
    vertexDuplex.lengthOf out = Fintype.card ι := by
  cases b
  · rw [vertexDuplex.lengthOf, Finset.filter_true_of_mem fun x _ => h x,
      Finset.filter_false_of_mem fun x _ => by simp [h x], Finset.card_empty, Finset.card_univ,
      Nat.max_eq_right (Nat.zero_le _)]
  · rw [vertexDuplex.lengthOf, Finset.filter_true_of_mem fun x _ => h x,
      Finset.filter_false_of_mem fun x _ => by simp [h x], Finset.card_empty, Finset.card_univ,
      Nat.max_eq_left (Nat.zero_le _)]

/-- Property. The elementary symmetric polynomials in the variables of one kind are the images of
Mathlib's elementary symmetric polynomials in these variables alone, under the inclusion of the
variables. -/
theorem vertexDuplex.esymmOf_eq_rename (b : Bool) (p : ι → Prop) [DecidablePred p]
    (h : ∀ x, out x = b ↔ p x) (i : ℕ) :
    vertexDuplex.esymmOf k out b i = rename Subtype.val (esymm {x // p x} k i) := by
  have hf : (Finset.univ.filter fun x => out x = b) =
      (Finset.univ : Finset {x // p x}).map (Function.Embedding.subtype p) := by
    rw [Finset.univ_map_subtype]
    exact Finset.filter_congr fun x _ => h x
  rw [vertexDuplex.esymmOf, hf, Finset.powersetCard_map, Finset.sum_map, esymm, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_prod]
  simp only [rename_X]
  exact Finset.prod_map t (Function.Embedding.subtype p) fun x => (X x : MvPolynomial ι k)

/-- For a polynomial `P` and two families `a`, `b` of elements of a commutative algebra, the
difference `P(a) - P(b)` is a combination of the differences `a i - b i`. -/
theorem exists_sum_mul_sub_eq_aeval_sub {A : Type} [CommRing A] [Algebra k A] {m : ℕ}
    (P : MvPolynomial (Fin m) k) (a b : Fin m → A) :
    ∃ g : Fin m → A, ∑ i, g i * (a i - b i) = aeval a P - aeval b P := by
  have h : aeval a P - aeval b P ∈ Ideal.span (Set.range fun i => a i - b i) := by
    rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk k, comp_aeval_apply, comp_aeval_apply]
    exact congrArg (fun f => aeval f P) (funext fun i =>
      Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩))
  exact Ideal.mem_span_range_iff_exists_fun.1 h

/-- Property. When there are as many outgoing as incoming variables, `m` of each, the signed sum
of `N`-th powers is a combination of the differences `σ_1(out) - σ_1(in)`, …,
`σ_m(out) - σ_m(in)`, with coefficients in any subalgebra that contains the elementary symmetric
polynomials of the two kinds of variables: the power sum of `m` variables is a polynomial in
their elementary symmetric polynomials, the same one for both kinds. -/
theorem vertexDuplex.exists_sum_sigmaOf_eq_potentialOf (S : Subalgebra k (MvPolynomial ι k))
    (hS : ∀ b i, vertexDuplex.esymmOf k out b i ∈ S) (m : ℕ)
    (htrue : (Finset.univ.filter fun x => out x = true).card = m)
    (hfalse : (Finset.univ.filter fun x => out x = false).card = m) (N : ℕ) :
    ∃ g : Fin m → S, ∑ i, (g i : MvPolynomial ι k) * vertexDuplex.sigmaOf k out (i + 1) =
      vertexDuplex.potentialOf k out N := by
  have hO : Fintype.card {x // out x = true} = m := by rw [Fintype.card_subtype]; exact htrue
  have hI : Fintype.card {x // out x = false} = m := by rw [Fintype.card_subtype]; exact hfalse
  obtain ⟨P, hP⟩ := esymmAlgHom_surjective k (σ := {x // out x = true}) (n := m) hO.le
    ⟨psum {x // out x = true} k N, psum_isSymmetric _ k N⟩
  have hPO : aeval (fun i : Fin m => esymm {x // out x = true} k (i + 1)) P =
      psum {x // out x = true} k N := by
    rw [← esymmAlgHom_apply, hP]
  have hPI : aeval (fun i : Fin m => esymm {x // out x = false} k (i + 1)) P =
      psum {x // out x = false} k N := by
    have h := congrArg (rename (Fintype.equivOfCardEq (hO.trans hI.symm))) hPO
    rw [comp_aeval_apply, rename_psum] at h
    simpa only [rename_esymm] using h
  have key : ∀ b : Bool,
      aeval (fun i : Fin m => esymm {x // out x = b} k (i + 1)) P = psum {x // out x = b} k N →
      aeval (fun i : Fin m => vertexDuplex.esymmOf k out b (i + 1)) P =
        ∑ x ∈ Finset.univ.filter (fun x => out x = b), X x ^ N := by
    intro b hb
    have h := comp_aeval_apply (f := fun i : Fin m => esymm {x // out x = b} k (i + 1))
      (rename (Subtype.val : {x // out x = b} → ι)) P
    rw [hb, psum, map_sum] at h
    rw [funext fun i : Fin m => vertexDuplex.esymmOf_eq_rename out b (fun x => out x = b)
      (fun _ => Iff.rfl) (i + 1), ← h, ← Finset.univ_map_subtype, Finset.sum_map]
    simp only [map_pow, rename_X]
    rfl
  obtain ⟨g, hg⟩ := exists_sum_mul_sub_eq_aeval_sub P
    (fun i => (⟨vertexDuplex.esymmOf k out true (i + 1), hS _ _⟩ : S))
    fun i => (⟨vertexDuplex.esymmOf k out false (i + 1), hS _ _⟩ : S)
  refine ⟨g, ?_⟩
  have h := congrArg S.val hg
  rw [map_sub, comp_aeval_apply, comp_aeval_apply, map_sum] at h
  simp only [map_mul, map_sub, Subalgebra.coe_val] at h
  rw [vertexDuplex.potentialOf, ← key true hPO, ← key false hPI, ← h]
  rfl

/-- Newton's identity for `n` variables in degree `n + 1`, where the elementary symmetric
polynomial `σ_{n+1}` vanishes: `p_{n+1} = ∑_{i < n} (-1)^i p_{n-i} σ_{i+1}`. -/
theorem psum_succ_eq_sum_of_card (σ : Type) [Fintype σ] (n : ℕ) (hcard : Fintype.card σ = n) :
    ∑ i ∈ Finset.range n, (-1) ^ i * psum σ k (n - i) * esymm σ k (i + 1) = psum σ k (n + 1) := by
  have h0 : esymm σ k (n + 1) = 0 := by
    rw [esymm, Finset.powersetCard_eq_empty.2 (by
      rw [Finset.card_univ, hcard]; exact Nat.lt_succ_self n), Finset.sum_empty]
  have h := mul_esymm_eq_sum σ k (n + 1)
  rw [h0, mul_zero, Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, if_neg (lt_irrefl _), add_zero, Finset.sum_range_succ'] at h
  have h' := ((IsUnit.neg isUnit_one).pow (n + 1 + 1)).mul_right_eq_zero.1 h.symm
  rw [if_pos (Nat.succ_pos n), pow_zero, one_mul, esymm_zero, one_mul, Nat.sub_zero,
    Finset.sum_congr rfl fun i hi => if_pos (Nat.succ_lt_succ (Finset.mem_range.1 hi))] at h'
  have hA : ∑ i ∈ Finset.range n, (-1) ^ i * psum σ k (n - i) * esymm σ k (i + 1) =
      -∑ i ∈ Finset.range n, (-1) ^ (i + 1) * esymm σ k (i + 1) * psum σ k (n + 1 - (i + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right, pow_succ]
    ring
  rw [hA]
  exact neg_eq_of_add_eq_zero_right h'

end Variables

/-! ### Vertices of a MOY graph -/

section Vertex

variable {n : ℕ} (Γ : MOYGraph n) {k : Type} [CommRing k] (v : Γ.V)

/-- Property. A variable that counts as outgoing at `v` lies on an edge that starts at `v`, and a
variable that counts as incoming lies on an edge that ends at `v`. -/
theorem vertexDuplex.isOut_src_tgt (x : Σ d : Γ.DartsAt v, Fin (Γ.label d.1.1)) :
    (vertexDuplex.isOut Γ v x = true → Γ.src x.1.1.1 = v) ∧
      (vertexDuplex.isOut Γ v x = false → Γ.tgt x.1.1.1 = v) := by
  obtain ⟨⟨⟨e, b⟩, hd⟩, j⟩ := x
  cases b
  · exact ⟨fun _ => hd, fun h => absurd h (by simp [vertexDuplex.isOut])⟩
  · exact ⟨fun h => absurd h (by simp [vertexDuplex.isOut]), fun _ => hd⟩

/-- Property. The number of variables on the edges directed out of `v` is the sum of the labels
of these edges, and likewise for the edges directed into `v`: an edge labelled `i` carries `i`
variables. -/
theorem vertexDuplex.card_isOut (b : Bool) :
    (Finset.univ.filter fun x => vertexDuplex.isOut Γ v x = b).card =
      ∑ d : Γ.DartsAt v, if d.1.2 = !b then Γ.label d.1.1 else 0 := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : d.1.2 = !b
  · rw [if_pos h, Finset.sum_congr rfl fun j _ => if_pos (by simp [vertexDuplex.isOut, h]),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  · rw [if_neg h, Finset.sum_congr rfl fun j _ => if_neg fun hx => h (by
      rw [← hx]; simp [vertexDuplex.isOut]), Finset.sum_const_zero]

/-- Value. The number of factors of `C_v` is the larger of the sum of the labels of the edges
directed out of `v` and the sum of the labels of the edges directed into `v`. -/
theorem vertexDuplex.length_eq_max :
    vertexDuplex.length Γ v =
      max (∑ d : Γ.DartsAt v, if d.1.2 = false then Γ.label d.1.1 else 0)
        (∑ d : Γ.DartsAt v, if d.1.2 = true then Γ.label d.1.1 else 0) := by
  rw [vertexDuplex.length, vertexDuplex.lengthOf, vertexDuplex.card_isOut,
    vertexDuplex.card_isOut]
  rfl

/-- Value. At a vertex that all three edges leave, or that all three edges enter, of a graph
whose labels are at most `n/2`, the factorization `C_v` has `n` factors: the three labels total
`n`. -/
theorem vertexDuplex.length_of_inDegree (hΓ : ∀ e, 2 * Γ.label e ≤ n)
    (hv : Γ.inDegree v = 0 ∨ Γ.inDegree v = 3) : vertexDuplex.length Γ v = n := by
  have hsum := MOYGraphSanity.sum_label_eq_of_inDegree Γ hΓ v hv
  rw [vertexDuplex.length_eq_max]
  rcases hv with hv | hv
  · rw [MOYGraphSanity.inDegree_eq_zero_iff] at hv
    rw [Finset.sum_congr rfl fun d _ => if_pos (hv d),
      Finset.sum_congr rfl fun d _ => if_neg (by simp [hv d]), Finset.sum_const_zero, hsum,
      Nat.max_eq_left (Nat.zero_le _)]
  · rw [MOYGraphSanity.inDegree_eq_three_iff] at hv
    rw [Finset.sum_congr rfl fun d _ => if_pos (hv d),
      Finset.sum_congr rfl fun d _ => if_neg (by simp [hv d]), Finset.sum_const_zero, hsum,
      Nat.max_eq_right (Nat.zero_le _)]

/-- Value. At a vertex that all three edges leave, the potential is the sum of the powers
`x_jⁿ⁺¹` of all the variables and the second entries of the factors are the elementary symmetric
polynomials `σ_1, σ_2, …` in all the variables: the factors are the `K(g_i, σ_i)`. -/
theorem vertexDuplex.potential_sigma_of_source (hv : Γ.inDegree v = 0) (i : ℕ) :
    (vertexDuplex.potential Γ k v).1 = psum _ k (n + 1) ∧
      (vertexDuplex.sigma Γ k v (i + 1)).1 = esymm _ k (i + 1) := by
  rw [MOYGraphSanity.inDegree_eq_zero_iff] at hv
  have h : ∀ x, vertexDuplex.isOut Γ v x = true := fun x => by
    simp [vertexDuplex.isOut, hv x.1]
  exact ⟨(vertexDuplex.potentialOf_of_forall _ (n + 1)).1 h,
    vertexDuplex.sigmaOf_of_forall_true _ h i⟩

/-- Value. At a vertex that all three edges enter, the potential is minus the sum of the powers
`x_jⁿ⁺¹` and the second entries of the factors are the `-σ_i`: the factors are the
`K(g_i, -σ_i)`. -/
theorem vertexDuplex.potential_sigma_of_sink (hv : Γ.inDegree v = 3) (i : ℕ) :
    (vertexDuplex.potential Γ k v).1 = -psum _ k (n + 1) ∧
      (vertexDuplex.sigma Γ k v (i + 1)).1 = -esymm _ k (i + 1) := by
  rw [MOYGraphSanity.inDegree_eq_three_iff] at hv
  have h : ∀ x, vertexDuplex.isOut Γ v x = false := fun x => by
    simp [vertexDuplex.isOut, hv x.1]
  exact ⟨(vertexDuplex.potentialOf_of_forall _ (n + 1)).2 h,
    vertexDuplex.sigmaOf_of_forall_false _ h i⟩

/-- Property. The potential `w_v` is homogeneous of degree `n + 1` in the variables, and the
difference `σ_i(out) - σ_i(in)` is homogeneous of degree `i`. -/
theorem vertexDuplex.potential_sigma_isHomogeneous (i : ℕ) :
    (vertexDuplex.potential Γ k v).1.IsHomogeneous (n + 1) ∧
      (vertexDuplex.sigma Γ k v i).1.IsHomogeneous i :=
  ⟨vertexDuplex.potentialOf_isHomogeneous _ _, vertexDuplex.sigmaOf_isHomogeneous _ _⟩

/-- Value. With one factor, `K(g, σ₁(out) - σ₁(in))` is `R_v --g--> R_v --σ₁(out) - σ₁(in)--> R_v`:
the first map is multiplication by `g`. -/
theorem vertexDuplex.koszul_one_apply (g : Fin 1 → Γ.vertexRing k v) (x : Γ.vertexRing k v) :
    (vertexDuplex.koszul Γ k v 1 g).d₀ x = g 0 * x ∧
      (vertexDuplex.koszul Γ k v 1 g).d₁ x = vertexDuplex.sigma Γ k v 1 * x :=
  ⟨rfl, rfl⟩

/-- Value. With two factors, the map `M⁰ → M¹` of `K(g₁, s₁) ⊗ K(g₂, s₂)`, where
`s_i = σ_i(out) - σ_i(in)`, has the matrix `[[g₂, s₁], [g₁, -s₂]]` on the generators `1 ⊗ 1` of
the two summands, and the map `M¹ → M⁰` has the matrix `[[s₂, s₁], [g₁, -g₂]]`. -/
theorem vertexDuplex.koszul_two_apply (g : Fin 2 → Γ.vertexRing k v) :
    ((vertexDuplex.koszul Γ k v 2 g).d₀
          ((1 : Γ.vertexRing k v) ⊗ₜ[Γ.vertexRing k v] (1 : Γ.vertexRing k v), 0) =
        (g 1 • ((1 : Γ.vertexRing k v) ⊗ₜ[Γ.vertexRing k v] (1 : Γ.vertexRing k v)),
          g 0 • ((1 : Γ.vertexRing k v) ⊗ₜ[Γ.vertexRing k v] (1 : Γ.vertexRing k v))) ∧
      (vertexDuplex.koszul Γ k v 2 g).d₀
          (0, (1 : Γ.vertexRing k v) ⊗ₜ[Γ.vertexRing k v] (1 : Γ.vertexRing k v)) =
        (vertexDuplex.sigma Γ k v 1 •
            ((1 : Γ.vertexRing k v) ⊗ₜ[Γ.vertexRing k v] (1 : Γ.vertexRing k v)),
          -(vertexDuplex.sigma Γ k v 2 •
            ((1 : Γ.vertexRing k v) ⊗ₜ[Γ.vertexRing k v] (1 : Γ.vertexRing k v))))) ∧
      (vertexDuplex.koszul Γ k v 2 g).d₁
          ((1 : Γ.vertexRing k v) ⊗ₜ[Γ.vertexRing k v] (1 : Γ.vertexRing k v), 0) =
        (vertexDuplex.sigma Γ k v 2 •
            ((1 : Γ.vertexRing k v) ⊗ₜ[Γ.vertexRing k v] (1 : Γ.vertexRing k v)),
          g 0 • ((1 : Γ.vertexRing k v) ⊗ₜ[Γ.vertexRing k v] (1 : Γ.vertexRing k v))) ∧
      (vertexDuplex.koszul Γ k v 2 g).d₁
          (0, (1 : Γ.vertexRing k v) ⊗ₜ[Γ.vertexRing k v] (1 : Γ.vertexRing k v)) =
        (vertexDuplex.sigma Γ k v 1 •
            ((1 : Γ.vertexRing k v) ⊗ₜ[Γ.vertexRing k v] (1 : Γ.vertexRing k v)),
          -(g 1 • ((1 : Γ.vertexRing k v) ⊗ₜ[Γ.vertexRing k v] (1 : Γ.vertexRing k v)))) :=
  koszulFactorization_two_apply g fun i => vertexDuplex.sigma Γ k v (i + 1)

/-- Property. `C_v` is a factorization of finite rank: when it has at least one factor, its two
modules are free of rank `2 ^ (m - 1)` over `R_v`, `m` being the number of factors. -/
theorem vertexDuplex_free_finrank [Nontrivial k]
    (g : Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v)
    (hg : ∑ i, g i * vertexDuplex.sigma Γ k v (i + 1) = vertexDuplex.potential Γ k v)
    (hm : 0 < vertexDuplex.length Γ v) :
    (Module.Free (Γ.vertexRing k v) (Γ.vertexDuplex k v g hg).X₀ ∧
        Module.finrank (Γ.vertexRing k v) (Γ.vertexDuplex k v g hg).X₀ =
          2 ^ (vertexDuplex.length Γ v - 1)) ∧
      Module.Free (Γ.vertexRing k v) (Γ.vertexDuplex k v g hg).X₁ ∧
        Module.finrank (Γ.vertexRing k v) (Γ.vertexDuplex k v g hg).X₁ =
          2 ^ (vertexDuplex.length Γ v - 1) :=
  koszulFactorization_free_finrank g (fun i => vertexDuplex.sigma Γ k v (i + 1)) hm

/-- Property. The two composites of the maps of `C_v` are multiplication by the potential
`w_v`. -/
theorem vertexDuplex_d_comp_d (g : Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v)
    (hg : ∑ i, g i * vertexDuplex.sigma Γ k v (i + 1) = vertexDuplex.potential Γ k v) :
    (Γ.vertexDuplex k v g hg).d₁ ∘ₗ (Γ.vertexDuplex k v g hg).d₀ =
        vertexDuplex.potential Γ k v • LinearMap.id ∧
      (Γ.vertexDuplex k v g hg).d₀ ∘ₗ (Γ.vertexDuplex k v g hg).d₁ =
        vertexDuplex.potential Γ k v • LinearMap.id :=
  ⟨(Γ.vertexDuplex k v g hg).d₁_comp_d₀, (Γ.vertexDuplex k v g hg).d₀_comp_d₁⟩

/-- Example. At a vertex with `n` variables that all three edges leave, or that all three edges
enter, the elements `g_i = (-1)^(i-1) p_(n+1-i)`, signed power sums of all the variables, are a
choice for `C_v`: by Newton's identities `p_(n+1) = ∑ g_i σ_i`, so that `w_v = ∑ g_i σ_i` at a
vertex of the first kind and `w_v = ∑ g_i (-σ_i)` at a vertex of the second kind. -/
theorem vertexDuplex.exists_sum_eq_of_inDegree (hv : Γ.inDegree v = 0 ∨ Γ.inDegree v = 3)
    (hn : vertexDuplex.length Γ v = n) :
    ∃ g : Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v,
      (∀ i, (g i).1 = (-1) ^ (i : ℕ) * psum _ k (n - i)) ∧
        ∑ i, g i * vertexDuplex.sigma Γ k v (i + 1) = vertexDuplex.potential Γ k v := by
  have hcard : Fintype.card (Σ d : Γ.DartsAt v, Fin (Γ.label d.1.1)) = n := by
    rcases hv with hv | hv
    · exact (vertexDuplex.lengthOf_of_forall _ true fun x => by
        simp [vertexDuplex.isOut, (MOYGraphSanity.inDegree_eq_zero_iff Γ v).1 hv x.1]).symm.trans
          hn
    · exact (vertexDuplex.lengthOf_of_forall _ false fun x => by
        simp [vertexDuplex.isOut, (MOYGraphSanity.inDegree_eq_three_iff Γ v).1 hv x.1]).symm.trans
          hn
  refine ⟨fun i => ⟨(-1) ^ (i : ℕ) * psum _ k (n - i), mem_blockSymmetric_of_rename_eq fun φ => by
    rw [map_mul, map_pow, map_neg, map_one, psum_isSymmetric]⟩, fun i => rfl, Subtype.ext ?_⟩
  rw [AddSubmonoidClass.coe_finsetSum]
  rcases hv with hv | hv
  · rw [(vertexDuplex.potential_sigma_of_source Γ v hv 0).1]
    simp only [MulMemClass.coe_mul, (vertexDuplex.potential_sigma_of_source Γ v hv _).2]
    rw [Fin.sum_univ_eq_sum_range (fun i => (-1) ^ i * psum _ k (n - i) * esymm _ k (i + 1)), hn]
    exact psum_succ_eq_sum_of_card _ n hcard
  · rw [(vertexDuplex.potential_sigma_of_sink Γ v hv 0).1]
    simp only [MulMemClass.coe_mul, (vertexDuplex.potential_sigma_of_sink Γ v hv _).2, mul_neg,
      Finset.sum_neg_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun i => (-1) ^ i * psum _ k (n - i) * esymm _ k (i + 1)), hn,
      psum_succ_eq_sum_of_card _ n hcard]

/-- Example. At a vertex whose outgoing labels and incoming labels have the same sum, as at a
vertex with two edges out and one in, or two in and one out, of a graph with labels at most
`n/2`, the potential `w_v` lies in the ideal of `R_v` generated by the differences
`σ_i(out) - σ_i(in)`: a choice of the elements `g_i` exists, and with it `C_v`. -/
theorem vertexDuplex.exists_sum_eq_of_sum_label_eq
    (h : ∑ d : Γ.DartsAt v, (if d.1.2 = false then Γ.label d.1.1 else 0) =
      ∑ d : Γ.DartsAt v, if d.1.2 = true then Γ.label d.1.1 else 0) :
    ∃ g : Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v,
      ∑ i, g i * vertexDuplex.sigma Γ k v (i + 1) = vertexDuplex.potential Γ k v := by
  have h1 := vertexDuplex.card_isOut Γ v true
  have h2 := vertexDuplex.card_isOut Γ v false
  have hl := vertexDuplex.length_eq_max Γ v
  rw [← h, max_self] at hl
  obtain ⟨g, hg⟩ := vertexDuplex.exists_sum_sigmaOf_eq_potentialOf (k := k) (vertexDuplex.isOut Γ v)
    (Γ.vertexRing k v) (fun b i => mem_blockSymmetric_of_rename_eq fun _ =>
      vertexDuplex.rename_esymmOf k _ (fun _ => rfl) b i) (vertexDuplex.length Γ v)
    (by rw [h1, hl]; rfl) (by rw [h2, hl, h]; rfl) (n + 1)
  refine ⟨g, Subtype.ext ?_⟩
  rw [AddSubmonoidClass.coe_finsetSum]
  exact hg

/-- Property. At a vertex with two edges out and one in, or two in and one out, of a graph whose
labels are at most `n/2`, the labels of the outgoing edges and the labels of the incoming edges
have the same sum: the label of the third edge is the sum of the other two. -/
theorem vertexDuplex.sum_label_out_eq_in (hΓ : ∀ e, 2 * Γ.label e ≤ n)
    (hv : Γ.inDegree v = 1 ∨ Γ.inDegree v = 2) :
    ∑ d : Γ.DartsAt v, (if d.1.2 = false then Γ.label d.1.1 else 0) =
      ∑ d : Γ.DartsAt v, if d.1.2 = true then Γ.label d.1.1 else 0 := by
  have hflow : (n : ℤ) ∣
      ((∑ d : Γ.DartsAt v, if d.1.2 = true then Γ.label d.1.1 else 0 : ℕ) : ℤ) -
        ((∑ d : Γ.DartsAt v, if d.1.2 = false then Γ.label d.1.1 else 0 : ℕ) : ℤ) := by
    have h : (n : ℤ) ∣ ∑ d : Γ.DartsAt v, cond d.1.2 (Γ.label d.1.1 : ℤ) (-Γ.label d.1.1) :=
      Γ.flow v
    have e : ∀ d : Γ.DartsAt v, cond d.1.2 (Γ.label d.1.1 : ℤ) (-Γ.label d.1.1) =
        ((if d.1.2 = true then Γ.label d.1.1 else 0 : ℕ) : ℤ) -
          ((if d.1.2 = false then Γ.label d.1.1 else 0 : ℕ) : ℤ) := fun d => by
      rcases hd : d.1.2 with _ | _ <;> simp
    rwa [Finset.sum_congr rfl fun d _ => e d, Finset.sum_sub_distrib, ← Nat.cast_sum,
      ← Nat.cast_sum] at h
  have hin : (Finset.univ.filter fun d : Γ.DartsAt v => d.1.2 = true).card = Γ.inDegree v := by
    rw [inDegree, Fintype.card_subtype]
  have hout : (Finset.univ.filter fun d : Γ.DartsAt v => d.1.2 = false).card =
      3 - Γ.inDegree v := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Γ.DartsAt v)))
      fun d : Γ.DartsAt v => d.1.2 = true
    rw [Finset.card_univ, MOYGraphSanity.card_dartsAt, hin] at h
    rw [← h, Nat.add_sub_cancel_left]
    exact congrArg Finset.card (Finset.filter_congr fun d _ => by simp)
  have lo : ∀ b : Bool, (Finset.univ.filter fun d : Γ.DartsAt v => d.1.2 = b).card ≤
      ∑ d : Γ.DartsAt v, if d.1.2 = b then Γ.label d.1.1 else 0 := fun b => by
    rw [← Finset.sum_filter]
    simpa using Finset.card_nsmul_le_sum (Finset.univ.filter fun d : Γ.DartsAt v => d.1.2 = b)
      (fun d => Γ.label d.1.1) 1 fun d _ => (Γ.label_mem d.1.1).1
  have hi : ∀ b : Bool, 2 * (∑ d : Γ.DartsAt v, if d.1.2 = b then Γ.label d.1.1 else 0) ≤
      (Finset.univ.filter fun d : Γ.DartsAt v => d.1.2 = b).card * n := fun b => by
    rw [← Finset.sum_filter, Finset.mul_sum]
    simpa using Finset.sum_le_card_nsmul (Finset.univ.filter fun d : Γ.DartsAt v => d.1.2 = b)
      (fun d => 2 * Γ.label d.1.1) n fun d _ => hΓ d.1.1
  have l1 := lo true
  have l0 := lo false
  have h1 := hi true
  have h0 := hi false
  rw [hin] at l1 h1
  rw [hout] at l0 h0
  obtain ⟨c, hc⟩ := hflow
  have hneg : c ≤ -1 → (n : ℤ) * c ≤ (n : ℤ) * (-1) := fun h =>
    mul_le_mul_of_nonneg_left h (Int.natCast_nonneg n)
  have hpos : 1 ≤ c → (n : ℤ) * 1 ≤ (n : ℤ) * c := fun h =>
    mul_le_mul_of_nonneg_left h (Int.natCast_nonneg n)
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · have := hneg (by omega)
      rcases hv with hv | hv <;> rw [hv] at l1 h1 l0 h0 <;> omega
    · exact h
    · have := hpos (by omega)
      rcases hv with hv | hv <;> rw [hv] at l1 h1 l0 h0 <;> omega
  rw [hc0, mul_zero] at hc
  omega

/-- Example. In a MOY graph whose labels are at most `n/2`, as in the source, a choice of the
elements `g_i` exists at every vertex, whatever its type, so that `C_v` is defined at every
vertex: from Newton's identities at a vertex that all edges leave or all edges enter, and from
the expression of power sums in elementary symmetric polynomials at the other vertices. -/
theorem vertexDuplex.exists_sum_eq (hΓ : ∀ e, 2 * Γ.label e ≤ n) :
    ∃ g : Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v,
      ∑ i, g i * vertexDuplex.sigma Γ k v (i + 1) = vertexDuplex.potential Γ k v := by
  have h3 := MOYGraphSanity.inDegree_le_three Γ v
  by_cases hv : Γ.inDegree v = 0 ∨ Γ.inDegree v = 3
  · obtain ⟨g, -, hg⟩ := vertexDuplex.exists_sum_eq_of_inDegree Γ (k := k) v hv
      (vertexDuplex.length_of_inDegree Γ v hΓ hv)
    exact ⟨g, hg⟩
  · exact vertexDuplex.exists_sum_eq_of_sum_label_eq Γ v
      (vertexDuplex.sum_label_out_eq_in Γ v hΓ (by omega))

end Vertex

/-! ### The digon graph for `sl₄` -/

section Digon

variable {k : Type} [CommRing k]

/-- Value. At the vertex `t` of the digon graph the two variables of the wide edge are outgoing
and the variables of the two thin edges are incoming. -/
theorem vertexDuplex.isOut_digonVar :
    vertexDuplex.isOut (digon 4 (Nat.le_succ 3)) (0 : Fin 2) ∘ digonVar =
      ![true, true, false, false] := by
  decide

/-- The outgoing variables at the vertex `t` of the digon graph are the first two, the incoming
ones the last two. -/
theorem vertexDuplex.filter_isOut_digon (b : Bool) :
    (Finset.univ.filter fun x =>
        vertexDuplex.isOut (digon 4 (Nat.le_succ 3)) (0 : Fin 2) x = b) =
      cond b {digonVar 0, digonVar 1} {digonVar 2, digonVar 3} := by
  revert b
  decide

/-- The pairs of outgoing variables, and of incoming variables, at the vertex `t` of the digon
graph. -/
theorem vertexDuplex.powersetCard_isOut_digon (b : Bool) :
    Finset.powersetCard 2 (Finset.univ.filter fun x =>
        vertexDuplex.isOut (digon 4 (Nat.le_succ 3)) (0 : Fin 2) x = b) =
      cond b {{digonVar 0, digonVar 1}} {{digonVar 2, digonVar 3}} := by
  revert b
  decide

/-- Value. At the vertex `t` of the digon graph for `sl₄`, with the variables `a`, `b` of the wide
edge, which leaves `t`, and `c`, `d` of the thin edges, which enter `t`, the potential is
`a⁵ + b⁵ - (c⁵ + d⁵)`. -/
theorem vertexDuplex.potential_digon :
    (vertexDuplex.potential (digon 4 (Nat.le_succ 3)) k (0 : Fin 2)).1 =
      X (digonVar 0) ^ 5 + X (digonVar 1) ^ 5 - (X (digonVar 2) ^ 5 + X (digonVar 3) ^ 5) := by
  show vertexDuplex.potentialOf k _ 5 = _
  rw [vertexDuplex.potentialOf, vertexDuplex.filter_isOut_digon true,
    vertexDuplex.filter_isOut_digon false]
  show ∑ x ∈ {digonVar 0, digonVar 1}, X x ^ 5 - ∑ x ∈ {digonVar 2, digonVar 3}, X x ^ 5 = _
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]

/-- Value. At the vertex `t` of the digon graph, the elementary symmetric polynomials of index
`1` and `2` in the outgoing variables `a`, `b` are `a + b` and `a b`, and those in the incoming
variables `c`, `d` are `c + d` and `c d`. -/
theorem vertexDuplex.esymmOf_digon (b : Bool) :
    vertexDuplex.esymmOf k (vertexDuplex.isOut (digon 4 (Nat.le_succ 3)) (0 : Fin 2)) b 1 =
        cond b (X (digonVar 0) + X (digonVar 1)) (X (digonVar 2) + X (digonVar 3)) ∧
      vertexDuplex.esymmOf k (vertexDuplex.isOut (digon 4 (Nat.le_succ 3)) (0 : Fin 2)) b 2 =
        cond b (X (digonVar 0) * X (digonVar 1)) (X (digonVar 2) * X (digonVar 3)) := by
  refine ⟨?_, ?_⟩
  · rw [vertexDuplex.esymmOf_one, vertexDuplex.filter_isOut_digon]
    cases b
    · exact Finset.sum_pair (by decide)
    · exact Finset.sum_pair (by decide)
  · rw [vertexDuplex.esymmOf, vertexDuplex.powersetCard_isOut_digon]
    cases b
    · exact (Finset.sum_singleton _ _).trans (Finset.prod_pair (by decide))
    · exact (Finset.sum_singleton _ _).trans (Finset.prod_pair (by decide))

/-- Value. At the vertex `t` of the digon graph the second entries of the two factors of `C_t` are
`(a + b) - (c + d)` and `a b - c d`. -/
theorem vertexDuplex.sigma_digon :
    (vertexDuplex.sigma (digon 4 (Nat.le_succ 3)) k (0 : Fin 2) 1).1 =
        X (digonVar 0) + X (digonVar 1) - (X (digonVar 2) + X (digonVar 3)) ∧
      (vertexDuplex.sigma (digon 4 (Nat.le_succ 3)) k (0 : Fin 2) 2).1 =
        X (digonVar 0) * X (digonVar 1) - X (digonVar 2) * X (digonVar 3) :=
  ⟨congrArg₂ (· - ·) (vertexDuplex.esymmOf_digon true).1 (vertexDuplex.esymmOf_digon false).1,
    congrArg₂ (· - ·) (vertexDuplex.esymmOf_digon true).2 (vertexDuplex.esymmOf_digon false).2⟩

/-- Value. The factorization at the vertex `t` of the digon graph has two factors: the label of
the wide edge. -/
theorem vertexDuplex.length_digon :
    vertexDuplex.length (digon 4 (Nat.le_succ 3)) (0 : Fin 2) = 2 := by
  decide

/-- The elementary symmetric polynomial of index `i` in the outgoing variables (`b = true`) or in
the incoming variables (`b = false`) at the vertex `t` of the digon graph, an element of the ring
of the vertex. -/
noncomputable def vertexDuplex.digonEsymm (k : Type) [CommRing k] (b : Bool) (i : ℕ) :
    (digon 4 (Nat.le_succ 3)).vertexRing k (0 : Fin 2) :=
  ⟨vertexDuplex.esymmOf k (vertexDuplex.isOut (digon 4 (Nat.le_succ 3)) (0 : Fin 2)) b i,
    mem_blockSymmetric_of_rename_eq fun _ => vertexDuplex.rename_esymmOf k _ (fun _ => rfl) b i⟩

/-- A choice of the elements `g₁`, `g₂` at the vertex `t` of the digon graph for `sl₄`. With
`s₁ = a + b`, `s₂ = a b` for the wide edge and `t₁ = c + d`, `t₂ = c d` for the thin edges,
`g₁ = s₁⁴ + s₁³ t₁ + s₁² t₁² + s₁ t₁³ + t₁⁴ - 5 s₂ (s₁² + s₁ t₁ + t₁²) + 5 s₂²` and
`g₂ = -5 t₁³ + 5 t₁ (s₂ + t₂)`. -/
noncomputable def vertexDuplex.digonG (k : Type) [CommRing k] :
    Fin (vertexDuplex.length (digon 4 (Nat.le_succ 3)) (0 : Fin 2)) →
      (digon 4 (Nat.le_succ 3)).vertexRing k (0 : Fin 2) :=
  fun i => ![vertexDuplex.digonEsymm k true 1 ^ 4 +
        vertexDuplex.digonEsymm k true 1 ^ 3 * vertexDuplex.digonEsymm k false 1 +
        vertexDuplex.digonEsymm k true 1 ^ 2 * vertexDuplex.digonEsymm k false 1 ^ 2 +
        vertexDuplex.digonEsymm k true 1 * vertexDuplex.digonEsymm k false 1 ^ 3 +
        vertexDuplex.digonEsymm k false 1 ^ 4 -
        5 * vertexDuplex.digonEsymm k true 2 * (vertexDuplex.digonEsymm k true 1 ^ 2 +
          vertexDuplex.digonEsymm k true 1 * vertexDuplex.digonEsymm k false 1 +
          vertexDuplex.digonEsymm k false 1 ^ 2) +
        5 * vertexDuplex.digonEsymm k true 2 ^ 2,
      -5 * vertexDuplex.digonEsymm k false 1 ^ 3 + 5 * vertexDuplex.digonEsymm k false 1 *
        (vertexDuplex.digonEsymm k true 2 + vertexDuplex.digonEsymm k false 2)]
    (Fin.cast vertexDuplex.length_digon i)

/-- Example. The digon graph for `sl₄`: with the elements `g₁`, `g₂` of `vertexDuplex.digonG`,
`p₅(out) - p₅(in) = g₁ (σ₁(out) - σ₁(in)) + g₂ (σ₂(out) - σ₂(in))`, that is
`a⁵ + b⁵ - c⁵ - d⁵ = g₁ ((a + b) - (c + d)) + g₂ (a b - c d)`. -/
theorem vertexDuplex.sum_digonG :
    ∑ i, vertexDuplex.digonG k i * vertexDuplex.sigma (digon 4 (Nat.le_succ 3)) k (0 : Fin 2)
      (i + 1) = vertexDuplex.potential (digon 4 (Nat.le_succ 3)) k (0 : Fin 2) := by
  rw [← (finCongr vertexDuplex.length_digon).symm.sum_comp, Fin.sum_univ_two]
  apply Subtype.ext
  rw [vertexDuplex.potential_digon]
  simp only [vertexDuplex.digonG, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_cast, Fin.val_zero, Fin.val_one, zero_add,
    Nat.reduceAdd]
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow,
    Subalgebra.coe_neg, vertexDuplex.sigma_digon.1, vertexDuplex.sigma_digon.2]
  have h5 : ((digon 4 (Nat.le_succ 3)).vertexRing k (0 : Fin 2)).val 5 = 5 := map_ofNat _ 5
  rw [Subalgebra.coe_val] at h5
  have e1 : ∀ b, (vertexDuplex.digonEsymm k b 1).1 = _ := fun b =>
    (vertexDuplex.esymmOf_digon b).1
  have e2 : ∀ b, (vertexDuplex.digonEsymm k b 2).1 = _ := fun b =>
    (vertexDuplex.esymmOf_digon b).2
  rw [h5, e1 true, e1 false, e2 true, e2 false]
  simp only [cond_true, cond_false]
  ring

/-- Example. The factorization `C_t` of the vertex `t` of the digon graph for `sl₄` over the
rationals, for the choice `vertexDuplex.digonG`: a factorization of
`a⁵ + b⁵ - c⁵ - d⁵` whose two modules are free of rank two. -/
theorem vertexDuplex_digon_free_finrank :
    (Module.Free ((digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
          ((digon 4 (Nat.le_succ 3)).vertexDuplex ℚ (0 : Fin 2) (vertexDuplex.digonG ℚ)
            vertexDuplex.sum_digonG).X₀ ∧
        Module.finrank ((digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
          ((digon 4 (Nat.le_succ 3)).vertexDuplex ℚ (0 : Fin 2) (vertexDuplex.digonG ℚ)
            vertexDuplex.sum_digonG).X₀ = 2) ∧
      Module.Free ((digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
          ((digon 4 (Nat.le_succ 3)).vertexDuplex ℚ (0 : Fin 2) (vertexDuplex.digonG ℚ)
            vertexDuplex.sum_digonG).X₁ ∧
        Module.finrank ((digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
          ((digon 4 (Nat.le_succ 3)).vertexDuplex ℚ (0 : Fin 2) (vertexDuplex.digonG ℚ)
            vertexDuplex.sum_digonG).X₁ = 2 := by
  have h := vertexDuplex_free_finrank (digon 4 (Nat.le_succ 3)) (k := ℚ) (0 : Fin 2)
    (vertexDuplex.digonG ℚ) vertexDuplex.sum_digonG (by rw [vertexDuplex.length_digon]; decide)
  rw [vertexDuplex.length_digon] at h
  exact h

/-- The rational point at which the first `j` of the four variables at the vertex `t` of the
digon graph are `1` and the others are `0`. -/
def vertexDuplex.digonPoint (j : ℕ) :
    (Σ d : (digon 4 (Nat.le_succ 3)).DartsAt (0 : Fin 2),
      Fin ((digon 4 (Nat.le_succ 3)).label d.1.1)) → ℚ :=
  fun x => if (digonVar.symm x : ℕ) < j then 1 else 0

/-- The point `vertexDuplex.digonPoint j` on the four variables. -/
theorem vertexDuplex.digonPoint_digonVar (j : ℕ) (i : Fin 4) :
    vertexDuplex.digonPoint j (digonVar i) = if (i : ℕ) < j then 1 else 0 := by
  rw [vertexDuplex.digonPoint, Equiv.symm_apply_apply]

/-- Non-example. At the vertex `t` of the digon graph the potential `a⁵ + b⁵ - c⁵ - d⁵` is not
zero, so the elements `g₁ = g₂ = 0` are not a choice for `C_t`. -/
theorem vertexDuplex.potential_digon_ne_zero :
    ¬ ∑ i : Fin (vertexDuplex.length (digon 4 (Nat.le_succ 3)) (0 : Fin 2)),
        (0 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)) *
          vertexDuplex.sigma (digon 4 (Nat.le_succ 3)) ℚ (0 : Fin 2) (i + 1) =
      vertexDuplex.potential (digon 4 (Nat.le_succ 3)) ℚ (0 : Fin 2) := by
  intro h
  rw [Finset.sum_congr rfl fun i _ => zero_mul _, Finset.sum_const_zero] at h
  have h1 := congrArg (fun p => eval (vertexDuplex.digonPoint 1) p.1) h
  simp only [vertexDuplex.potential_digon] at h1
  simp [vertexDuplex.digonPoint_digonVar] at h1

/-- Property. The elements `g₁`, `g₂` are not unique: at the vertex `t` of the digon graph,
`g₁ + (a b - c d)` and `g₂ - ((a + b) - (c + d))` are a second choice. -/
theorem vertexDuplex.exists_ne_digonG :
    ∃ g : Fin (vertexDuplex.length (digon 4 (Nat.le_succ 3)) (0 : Fin 2)) →
        (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2),
      g ≠ vertexDuplex.digonG ℚ ∧
        ∑ i, g i * vertexDuplex.sigma (digon 4 (Nat.le_succ 3)) ℚ (0 : Fin 2) (i + 1) =
          vertexDuplex.potential (digon 4 (Nat.le_succ 3)) ℚ (0 : Fin 2) := by
  refine ⟨fun i => vertexDuplex.digonG ℚ i +
    ![vertexDuplex.sigma (digon 4 (Nat.le_succ 3)) ℚ (0 : Fin 2) 2,
      -vertexDuplex.sigma (digon 4 (Nat.le_succ 3)) ℚ (0 : Fin 2) 1]
      (Fin.cast vertexDuplex.length_digon i), fun h => ?_, ?_⟩
  · have h0 := congrFun h (Fin.cast vertexDuplex.length_digon.symm 0)
    have h1 : vertexDuplex.sigma (digon 4 (Nat.le_succ 3)) ℚ (0 : Fin 2) 2 = 0 := by
      simpa using h0
    have h2 := congrArg (fun p => eval (vertexDuplex.digonPoint 2) p.1) h1
    simp only [vertexDuplex.sigma_digon.2] at h2
    simp [vertexDuplex.digonPoint_digonVar] at h2
  · simp only [add_mul, Finset.sum_add_distrib, vertexDuplex.sum_digonG]
    rw [← (finCongr vertexDuplex.length_digon).symm.sum_comp, Fin.sum_univ_two]
    simp only [finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_cast, Fin.val_zero, Fin.val_one,
      zero_add, Nat.reduceAdd]
    ring

/-- Value. The factorization `C_t` at the vertex `t` of the digon graph for `sl₄` over the
rationals, for the choice `g₁`, `g₂` of `vertexDuplex.digonG`, is `K(g₁, s₁) ⊗ K(g₂, s₂)` with
`s₁ = (a + b) - (c + d)` and `s₂ = a b - c d`: on the generators `1 ⊗ 1` of the two summands its
map `M⁰ → M¹` has the matrix `[[g₂, s₁], [g₁, -s₂]]` and its map `M¹ → M⁰` has the matrix
`[[s₂, s₁], [g₁, -g₂]]`. -/
theorem vertexDuplex_digon_apply :
    (((digon 4 (Nat.le_succ 3)).vertexDuplex ℚ (0 : Fin 2) (vertexDuplex.digonG ℚ)
            vertexDuplex.sum_digonG).d₀
          (((1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
              ⊗ₜ[(digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)]
              (1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))), 0) =
        (vertexDuplex.digonG ℚ (Fin.cast vertexDuplex.length_digon.symm 1) •
            ((1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
                ⊗ₜ[(digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)]
                (1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))),
          vertexDuplex.digonG ℚ (Fin.cast vertexDuplex.length_digon.symm 0) •
            ((1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
                ⊗ₜ[(digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)]
                (1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)))) ∧
      ((digon 4 (Nat.le_succ 3)).vertexDuplex ℚ (0 : Fin 2) (vertexDuplex.digonG ℚ)
            vertexDuplex.sum_digonG).d₀
          (0, ((1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
              ⊗ₜ[(digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)]
              (1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)))) =
        (vertexDuplex.sigma (digon 4 (Nat.le_succ 3)) ℚ (0 : Fin 2) 1 •
            ((1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
                ⊗ₜ[(digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)]
                (1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))),
          -(vertexDuplex.sigma (digon 4 (Nat.le_succ 3)) ℚ (0 : Fin 2) 2 •
            ((1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
                ⊗ₜ[(digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)]
                (1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)))))) ∧
      ((digon 4 (Nat.le_succ 3)).vertexDuplex ℚ (0 : Fin 2) (vertexDuplex.digonG ℚ)
            vertexDuplex.sum_digonG).d₁
          (((1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
              ⊗ₜ[(digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)]
              (1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))), 0) =
        (vertexDuplex.sigma (digon 4 (Nat.le_succ 3)) ℚ (0 : Fin 2) 2 •
            ((1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
                ⊗ₜ[(digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)]
                (1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))),
          vertexDuplex.digonG ℚ (Fin.cast vertexDuplex.length_digon.symm 0) •
            ((1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
                ⊗ₜ[(digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)]
                (1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)))) ∧
      ((digon 4 (Nat.le_succ 3)).vertexDuplex ℚ (0 : Fin 2) (vertexDuplex.digonG ℚ)
            vertexDuplex.sum_digonG).d₁
          (0, ((1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
              ⊗ₜ[(digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)]
              (1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)))) =
        (vertexDuplex.sigma (digon 4 (Nat.le_succ 3)) ℚ (0 : Fin 2) 1 •
            ((1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
                ⊗ₜ[(digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)]
                (1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))),
          -(vertexDuplex.digonG ℚ (Fin.cast vertexDuplex.length_digon.symm 1) •
            ((1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))
                ⊗ₜ[(digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2)]
                (1 : (digon 4 (Nat.le_succ 3)).vertexRing ℚ (0 : Fin 2))))) :=
  koszulFactorization_two_apply
    (fun i => vertexDuplex.digonG ℚ (Fin.cast vertexDuplex.length_digon.symm i))
    fun i => vertexDuplex.sigma (digon 4 (Nat.le_succ 3)) ℚ (0 : Fin 2) (i + 1)

end Digon

end MOYGraph
