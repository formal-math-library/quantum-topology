/-
Tests for the PI-degree of a ring.
-/
import Canon.RingTheory.PIDegree
import Canon.RingTheory.AlmostAzumaya
import Canon.Lemmas.RingTheory.RankOverCenter
import Canon.Lemmas.RingTheory.FiniteOverCenter
import Canon.Lemmas.Unicity.Generic
import Canon.Lemmas.Skein.QuantumTorusRank
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for `Ring.piDegreeB`

The PI-degree is `n` for `n × n` matrices over a commutative domain and for every order in
them, `1` for a commutative domain, `2` for the real quaternions, and `N` for the rank two
quantum torus at a parameter whose square has order `N`.  It is the only natural number whose
square is the rank over the centre, when there is one; for a prime ring that is a finitely
generated module over its centre, and so for an affine almost Azumaya algebra, there is one and
it is positive.  For an affine almost Azumaya algebra the square of the PI-degree is the
dimension, over any field of fractions of the centre, of the base change of the algebra to that
field: the formula by which the source defines it.

Outside the prime rings that are finitely generated modules over their centre the value is a
default.  On the free algebra on two generators, whose rank over the centre is infinite, it is
zero.  On a product of two rings, which is not prime, it is the smaller of the values on the two
factors: it is `2` on the product of the rings of `2 × 2` and of `3 × 3` rational matrices.

Over an algebraically closed field no irreducible representation of an affine almost Azumaya
algebra has dimension more than the PI-degree, every character of the centre is the central
character of an irreducible representation, some irreducible representation has dimension
exactly the PI-degree, and so has every irreducible representation on which one suitable
nonzero central element does not act by zero.  Every irreducible representation of the quantum
torus at a root of unity has dimension the PI-degree.
-/

namespace PIDegreeSanity

open Cardinal

section General

variable (R : Type*) [Ring R]

/-- The PI-degree is the natural number whose square is the rank over the centre: if that rank
is the square of `N`, the PI-degree is `N`. -/
theorem piDegree_eq_of_rankOverCenter_eq {N : ℕ}
    (h : Ring.rankOverCenterB R = ((N ^ 2 : ℕ) : Cardinal)) : Ring.piDegreeB R = N := by
  rw [Ring.piDegreeB, h, Cardinal.toNat_natCast, Nat.sqrt_eq']

/-- The square of the PI-degree is the rank over the centre exactly when that rank is the square
of a natural number. -/
theorem piDegree_sq_eq_iff :
    ((Ring.piDegreeB R ^ 2 : ℕ) : Cardinal) = Ring.rankOverCenterB R ↔
      ∃ N : ℕ, Ring.rankOverCenterB R = ((N ^ 2 : ℕ) : Cardinal) := by
  constructor
  · intro h
    exact ⟨Ring.piDegreeB R, h.symm⟩
  · rintro ⟨N, hN⟩
    rw [piDegree_eq_of_rankOverCenter_eq R hN, hN]

/-- The value when the rank over the centre is infinite is zero. -/
theorem piDegree_eq_zero_of_aleph0_le (h : ℵ₀ ≤ Ring.rankOverCenterB R) : Ring.piDegreeB R = 0 := by
  rw [Ring.piDegreeB, Cardinal.toNat_apply_of_aleph0_le h, Nat.sqrt_zero]

/-- The value when the rank over the centre is a natural number is the integer part of its
square root. -/
theorem piDegree_eq_sqrt_of_rankOverCenter_eq {n : ℕ}
    (h : Ring.rankOverCenterB R = (n : Cardinal)) : Ring.piDegreeB R = Nat.sqrt n := by
  rw [Ring.piDegreeB, h, Cardinal.toNat_natCast]

end General

section Values

/-- The PI-degree of the ring of `n × n` matrices over a commutative domain, `n > 0`, is `n`. -/
theorem piDegree_matrix (S : Type*) [CommRing S] [IsDomain S] (n : ℕ) :
    Ring.piDegreeB (Matrix (Fin (n + 1)) (Fin (n + 1)) S) = n + 1 := by
  apply piDegree_eq_of_rankOverCenter_eq
  rw [Ring.rankOverCenter_matrix, Fintype.card_fin]

/-- The PI-degree of the ring of two by two matrices over the rational numbers is two. -/
theorem piDegree_matrix_two_rat : Ring.piDegreeB (Matrix (Fin 2) (Fin 2) ℚ) = 2 :=
  piDegree_matrix ℚ 1

/-- The PI-degree of an order in a matrix algebra: a subalgebra of the algebra of square matrices
of size `n + 1` over a commutative domain `S` that contains all the multiples by one nonzero
element of `S` has PI-degree `n + 1`. -/
theorem piDegree_of_smul_mem (S : Type*) [CommRing S] [IsDomain S] (n : ℕ)
    (L : Subalgebra S (Matrix (Fin (n + 1)) (Fin (n + 1)) S)) (d : S) (hd : d ≠ 0)
    (h : ∀ m : Matrix (Fin (n + 1)) (Fin (n + 1)) S, d • m ∈ L) : Ring.piDegreeB L = n + 1 := by
  apply piDegree_eq_of_rankOverCenter_eq
  rw [Subalgebra.rankOverCenter_eq_of_smul_mem L hd h, Fintype.card_fin]

/-- The PI-degree of a commutative ring is one. -/
theorem piDegree_of_commRing (S : Type*) [CommRing S] : Ring.piDegreeB S = 1 := by
  apply piDegree_eq_of_rankOverCenter_eq
  rw [Ring.rankOverCenter_of_commRing]
  simp

/-- The PI-degree of the ring of integers is one. -/
theorem piDegree_int : Ring.piDegreeB ℤ = 1 :=
  piDegree_of_commRing ℤ

/-- The PI-degree of the real quaternions is two. -/
theorem piDegree_quaternion : Ring.piDegreeB (Quaternion ℝ) = 2 := by
  apply piDegree_eq_of_rankOverCenter_eq
  rw [Ring.rankOverCenter_quaternion]
  norm_num

/-- The PI-degree of the rank two quantum torus over a domain, at a parameter `q` whose square
has finite order `N`, is `N`. -/
theorem piDegree_quantumTorus {S : Type*} [CommRing S] [IsDomain S] (q : Sˣ)
    (hN : 0 < orderOf (q ^ 2)) :
    Ring.piDegreeB (Skein.QuantumTorus S q Skein.detForm) = orderOf (q ^ 2) :=
  piDegree_eq_of_rankOverCenter_eq _ (Skein.QuantumTorus.rankOverCenter_detForm q hN)

/-- The PI-degree of the rank two quantum torus over the complex numbers at `q = i` is two. -/
theorem piDegree_quantumTorus_complex_I :
    Ring.piDegreeB (Skein.QuantumTorus ℂ (Units.mk0 Complex.I Complex.I_ne_zero) Skein.detForm) =
      2 :=
  piDegree_eq_of_rankOverCenter_eq _ (by
    rw [Skein.QuantumTorus.rankOverCenter_detForm_complex_I]
    norm_num)

/-- The free algebra on two generators over a field has infinite rank over its centre, and the
value of the PI-degree on it is zero. -/
theorem piDegree_freeAlgebra (k : Type*) [Field k] :
    Ring.piDegreeB (FreeAlgebra k (Fin 2)) = 0 := by
  have : Algebra.IsCentral k (FreeAlgebra k (Fin 2)) :=
    ⟨(FreeAlgebra.center_eq_bot k (Fin 2)).le⟩
  apply piDegree_eq_zero_of_aleph0_le
  rw [Ring.rankOverCenter_eq_rank_of_isCentral k _ (algebraMap k _).injective,
    FreeAlgebra.rank_eq]
  simp

/-- The default value on a ring that is not prime.  On a product of two nontrivial rings whose
ranks over their centres are natural numbers, the value is the smaller of the values on the two
factors. -/
theorem piDegree_prod (A B : Type*) [Ring A] [Ring B] [Nontrivial A] [Nontrivial B] {a b : ℕ}
    (hA : Ring.rankOverCenterB A = a) (hB : Ring.rankOverCenterB B = b) :
    Ring.piDegreeB (A × B) = min (Ring.piDegreeB A) (Ring.piDegreeB B) := by
  rw [Ring.piDegreeB, Ring.piDegreeB, Ring.piDegreeB, Ring.rankOverCenter_prod_eq_min A B hA hB, hA,
    hB, Cardinal.toNat_natCast, Cardinal.toNat_natCast, Cardinal.toNat_natCast]
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.sqrt_le_sqrt h)]
  · rw [min_eq_right h, min_eq_right (Nat.sqrt_le_sqrt h)]

/-- The default value on a ring that is not prime: for the product of the rings of `2 × 2` and
of `3 × 3` rational matrices the rank over the centre is `4` and the value is `2`, while the
second projection is an irreducible representation of dimension `3`. -/
theorem piDegree_prod_matrix_two_three :
    Ring.piDegreeB (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 3) (Fin 3) ℚ) = 2 := by
  rw [piDegree_prod _ _ (Ring.rankOverCenter_matrix ℚ (Fin 2))
    (Ring.rankOverCenter_matrix ℚ (Fin 3)), piDegree_matrix ℚ 1, piDegree_matrix ℚ 2]
  rfl

end Values

section Prime

/-- The rank over its centre of a prime ring that is a finitely generated module over its centre
is the square of a positive natural number, so the PI-degree is positive and its square is the
rank over the centre. -/
theorem piDegree_pos_and_sq_eq_of_prime {A : Type*} [Ring A] [Nontrivial A]
    (hprime : ∀ a b : A, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    [Module.Finite (Subring.center A) A] :
    0 < Ring.piDegreeB A ∧ ((Ring.piDegreeB A ^ 2 : ℕ) : Cardinal) = Ring.rankOverCenterB A := by
  obtain ⟨N, hN, hrank⟩ := Unicity.exists_rankOverCenter_eq_sq hprime
  rw [piDegree_eq_of_rankOverCenter_eq A hrank]
  exact ⟨hN, hrank.symm⟩

end Prime

section AlmostAzumaya

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- For an affine almost Azumaya algebra the rank over the centre is the square of a positive
natural number, so the PI-degree is positive and its square is the rank over the centre. -/
theorem piDegree_pos_and_sq_eq (h : IsAffineAlmostAzumaya k A) :
    0 < Ring.piDegreeB A ∧ ((Ring.piDegreeB A ^ 2 : ℕ) : Cardinal) = Ring.rankOverCenterB A := by
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := h
  have := Module.Finite.subringCenter_of_subalgebraCenter k A
  exact piDegree_pos_and_sq_eq_of_prime hp

/-- The formula of the source: for an affine almost Azumaya algebra `A` with centre `Z` and for
every field of fractions `K` of `Z`, whichever it is, the square of the PI-degree is the
dimension of the `K`-vector space `K ⊗[Z] A`. -/
theorem piDegree_sq_eq_finrank_of_isFractionRing (h : IsAffineAlmostAzumaya k A) (K : Type*)
    [Field K] [Algebra (Subring.center A) K] [IsFractionRing (Subring.center A) K] :
    Ring.piDegreeB A ^ 2 = Module.finrank K (TensorProduct (Subring.center A) K A) := by
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := h
  have := Module.Finite.subringCenter_of_subalgebraCenter k A
  obtain ⟨N, hN, hrank⟩ := Unicity.exists_rankOverCenter_eq_sq hp
  have h2 := Ring.rankOverCenter_eq_rank_of_isFractionRing A K
  rw [hrank, Cardinal.lift_natCast] at h2
  rw [piDegree_eq_of_rankOverCenter_eq A hrank, Module.finrank, ← h2, Cardinal.toNat_natCast]

variable [IsAlgClosed k]

/-- Over an algebraically closed field, a surjective homomorphism from an affine almost Azumaya
algebra onto an algebra of `n × n` matrices, that is, an irreducible representation of dimension
`n`, has `n` at most the PI-degree. -/
theorem le_piDegree_of_surjective (h : IsAffineAlmostAzumaya k A) {n : ℕ}
    (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (hρ : Function.Surjective ρ) :
    n ≤ Ring.piDegreeB A := by
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := h
  obtain ⟨N, c, hNpos, hc, hrank, hsurj, hle, huniq, -⟩ :=
    Unicity.exists_irrep_unicity.{_, _, 0} k A hp
  rw [piDegree_eq_of_rankOverCenter_eq A hrank]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn]
    exact Nat.zero_le N
  · exact hle (MatrixRep.Irrep.mk ρ (MatrixRep.isIrreducible_of_surjective ρ hn hρ))

/-- Over an algebraically closed field, an affine almost Azumaya algebra has a surjective
homomorphism onto the algebra of `D × D` matrices, `D` the PI-degree: an irreducible
representation whose dimension is the PI-degree. -/
theorem exists_surjective_algHom_matrix_piDegree (h : IsAffineAlmostAzumaya k A) :
    ∃ ρ : A →ₐ[k] Matrix (Fin (Ring.piDegreeB A)) (Fin (Ring.piDegreeB A)) k,
      Function.Surjective ρ := by
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := h
  have : IsDomain (Subalgebra.center k A) := Unicity.center_isDomain_of_prime hp
  have : Algebra.FiniteType k (Subalgebra.center k A) := by
    obtain ⟨s, hs⟩ := hfin
    exact Unicity.finiteType_center_of_span_eq_top k A s hs
  obtain ⟨N, c, hNpos, hc, hrank, hsurj, hle, huniq, -⟩ :=
    Unicity.exists_irrep_unicity.{_, _, 0} k A hp
  rw [piDegree_eq_of_rankOverCenter_eq A hrank]
  obtain ⟨τ, hτ⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) hc
  obtain ⟨y, rfl⟩ := hsurj τ
  have hdim := (huniq y y rfl hτ).2
  obtain ⟨n, ρ, hρ, rfl⟩ := MatrixRep.Irrep.exists_mk_eq y
  have hn : n = N := hdim
  subst hn
  exact ⟨ρ, ((MatrixRep.isIrreducible_iff_surjective ρ).1 hρ).2⟩

/-- Over an algebraically closed field, every character `τ` of the centre of an affine almost
Azumaya algebra is the central character of an irreducible representation, whose dimension is at
most the PI-degree: there is a surjective homomorphism onto an algebra of `n × n` matrices,
`0 < n`, `n` at most the PI-degree, that sends every central element `z` to the scalar matrix
`τ z`. -/
theorem exists_surjective_algHom_matrix_of_center_algHom (h : IsAffineAlmostAzumaya k A)
    (τ : Subalgebra.center k A →ₐ[k] k) :
    ∃ (n : ℕ) (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k), 0 < n ∧ n ≤ Ring.piDegreeB A ∧
      Function.Surjective ρ ∧
      ∀ z : Subalgebra.center k A, ρ (z : A) = τ z • (1 : Matrix (Fin n) (Fin n) k) := by
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := h
  obtain ⟨N, c, hNpos, hc, hrank, hsurj, hle, huniq, -⟩ :=
    Unicity.exists_irrep_unicity.{_, _, 0} k A hp
  rw [piDegree_eq_of_rankOverCenter_eq A hrank]
  obtain ⟨y, rfl⟩ := hsurj τ
  obtain ⟨n, ρ, hρ, rfl⟩ := MatrixRep.Irrep.exists_mk_eq y
  obtain ⟨hn, hs⟩ := (MatrixRep.isIrreducible_iff_surjective ρ).1 hρ
  refine ⟨n, ρ, hn, ?_, hs, MatrixRep.Irrep.hasCentralCharacter_centralCharacter_mk ρ hρ⟩
  have := hle (MatrixRep.Irrep.mk ρ hρ)
  rwa [MatrixRep.Irrep.dim_mk] at this

/-- Over an algebraically closed field, an affine almost Azumaya algebra has a nonzero central
element `c` such that every surjective homomorphism onto an algebra of `n × n` matrices that
does not send `c` to zero, that is every irreducible representation of dimension `n` on which
`c` does not act by zero, has `n` equal to the PI-degree. -/
theorem exists_center_ne_zero_forall_surjective (h : IsAffineAlmostAzumaya k A) :
    ∃ c : Subalgebra.center k A, c ≠ 0 ∧
      ∀ (n : ℕ) (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k), Function.Surjective ρ →
        ρ (c : A) ≠ 0 → n = Ring.piDegreeB A := by
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := h
  obtain ⟨N, c, hNpos, hc, hrank, hsurj, hle, huniq, -⟩ :=
    Unicity.exists_irrep_unicity.{_, _, 0} k A hp
  rw [piDegree_eq_of_rankOverCenter_eq A hrank]
  refine ⟨c, hc, fun n ρ hρ hρc => ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact absurd (Subsingleton.elim _ _) hρc
  · have hirr := MatrixRep.isIrreducible_of_surjective ρ hn hρ
    have hchar := MatrixRep.Irrep.hasCentralCharacter_centralCharacter_mk ρ hirr c
    have hne : (MatrixRep.Irrep.mk ρ hirr).centralCharacter c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hchar
      exact hρc hchar
    have := (huniq _ _ rfl hne).2
    rwa [MatrixRep.Irrep.dim_mk] at this

/-- Over an algebraically closed field, every irreducible representation of the rank two quantum
torus at a parameter `q` whose square has finite order has dimension the PI-degree: a surjective
homomorphism onto an algebra of `n × n` matrices, `n > 0`, has `n` equal to the PI-degree, the
order of the square of `q`. -/
theorem eq_piDegree_of_surjective_quantumTorus (q : kˣ) (hN : 0 < orderOf (q ^ 2)) {n : ℕ}
    (hn : 0 < n) (ρ : Skein.QuantumTorus k q Skein.detForm →ₐ[k] Matrix (Fin n) (Fin n) k)
    (hρ : Function.Surjective ρ) :
    n = Ring.piDegreeB (Skein.QuantumTorus k q Skein.detForm) ∧ n = orderOf (q ^ 2) := by
  have hA : IsAffineAlmostAzumaya k (Skein.QuantumTorus k q Skein.detForm) :=
    ⟨Skein.QuantumTorus.finiteType_detForm q,
      ⟨inferInstance, fun a b hab => by
        have h1 := hab 1
        rw [mul_one] at h1
        exact mul_eq_zero.mp h1⟩,
      Skein.QuantumTorus.finite_subalgebraCenter_detForm q hN⟩
  have h1 := le_piDegree_of_surjective hA ρ hρ
  have h2 := Skein.QuantumTorus.orderOf_le_of_algHom_matrix q hn ρ
  rw [piDegree_quantumTorus q hN] at h1 ⊢
  exact ⟨le_antisymm h1 h2, le_antisymm h1 h2⟩

end AlmostAzumaya

end PIDegreeSanity
