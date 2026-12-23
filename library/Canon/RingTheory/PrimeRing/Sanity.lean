/-
Tests for prime rings.
-/
import Canon.RingTheory.PrimeRing
import Canon.RepresentationTheory.MatrixRep
import Canon.Lemmas.Unicity.PrimeSimple
import Canon.Lemmas.MatrixRep.Kernel
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Tests for `IsPrimeRingB`

Domains and matrix rings over domains are prime; products, the zero ring, `ZMod 4` and matrices
over `ZMod 4` are not.  A commutative ring is prime exactly when it is a domain, the centre of a
prime ring is a domain, and primeness is the statement that the product of two nonzero left ideals
is nonzero.  A prime algebra of finite dimension over an algebraically closed field is a matrix
algebra; the kernels of the irreducible matrix representations of an algebra over such a field are
the two-sided ideals whose quotient is a prime ring of finite dimension.
-/

namespace PrimeRingSanity

open Matrix

/-- A nontrivial ring without zero divisors is prime. -/
theorem isPrimeRing_of_noZeroDivisors (R : Type*) [Ring R] [Nontrivial R] [NoZeroDivisors R] :
    IsPrimeRingB R := by
  refine ⟨inferInstance, fun a b h => ?_⟩
  have h1 := h 1
  rw [mul_one] at h1
  exact mul_eq_zero.mp h1

/-- The ring of integers is prime. -/
theorem isPrimeRing_int : IsPrimeRingB ℤ :=
  isPrimeRing_of_noZeroDivisors ℤ

/-- A commutative ring is prime if and only if it is an integral domain. -/
theorem isPrimeRing_iff_isDomain (R : Type*) [CommRing R] : IsPrimeRingB R ↔ IsDomain R := by
  constructor
  · rintro ⟨hnt, h⟩
    have := hnt
    have : NoZeroDivisors R := ⟨fun {a b} hab => h a b (fun r => by rw [mul_right_comm, hab, zero_mul])⟩
    exact NoZeroDivisors.to_isDomain R
  · intro h
    exact isPrimeRing_of_noZeroDivisors R

/-- Matrix rings of positive size over a domain are prime. -/
theorem isPrimeRing_matrix (D : Type*) [Ring D] [IsDomain D] (n : ℕ) :
    IsPrimeRingB (Matrix (Fin (n + 1)) (Fin (n + 1)) D) := by
  refine ⟨inferInstance, fun A B h => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨hA, hB⟩ := hne
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hA (Matrix.ext hcon)
  obtain ⟨p, q, hpq⟩ : ∃ p q, B p q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hB (Matrix.ext hcon)
  have key := congrFun (congrFun (h (Matrix.single j p 1)) i) q
  rw [Matrix.mul_assoc, Matrix.mul_apply] at key
  simp only [Matrix.zero_apply] at key
  rw [Finset.sum_eq_single j] at key
  · simp only [Matrix.single_mul_apply_same, one_mul] at key
    exact (mul_ne_zero hij hpq) key
  · intro b _ hb
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hb, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The ring of `2 × 2` integer matrices is prime, although it has zero divisors. -/
theorem isPrimeRing_matrix_two_int : IsPrimeRingB (Matrix (Fin 2) (Fin 2) ℤ) :=
  isPrimeRing_matrix ℤ 1

/-- The zero ring is not prime. -/
theorem not_isPrimeRing_punit : ¬ IsPrimeRingB PUnit := by
  rintro ⟨hnt, -⟩
  exact not_subsingleton PUnit inferInstance

/-- A product of two nonzero rings is not prime. -/
theorem not_isPrimeRing_prod : ¬ IsPrimeRingB (ℤ × ℤ) := by
  rintro ⟨-, h⟩
  rcases h (1, 0) (0, 1) (fun r => by ext <;> simp) with h | h
  · exact one_ne_zero (congrArg Prod.fst h)
  · exact one_ne_zero (congrArg Prod.snd h)

/-- The ring `ZMod 4`, which has a nonzero nilpotent, is not prime. -/
theorem not_isPrimeRing_zmod_four : ¬ IsPrimeRingB (ZMod 4) := by
  rintro ⟨-, h⟩
  rcases h 2 2 (by decide) with h | h <;> exact absurd h (by decide)

/-- Matrices over `ZMod 4` are not prime: the scalar matrix `2` squares to zero. -/
theorem not_isPrimeRing_matrix_zmod_four : ¬ IsPrimeRingB (Matrix (Fin 2) (Fin 2) (ZMod 4)) := by
  rintro ⟨-, h⟩
  have h2 : ((2 : ZMod 4) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 4))) ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 0
    revert this
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply]
    decide
  have h4 : (2 : ZMod 4) * 2 = 0 := by decide
  rcases h ((2 : ZMod 4) • 1) ((2 : ZMod 4) • 1) (fun r => by
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, h4, zero_smul])
    with h | h <;> exact h2 h

/-- The centre of a prime ring is an integral domain. -/
theorem isDomain_center_of_isPrimeRing (R : Type*) [Ring R] (h : IsPrimeRingB R) :
    IsDomain (Subring.center R) := by
  obtain ⟨hnt, h⟩ := h
  have := hnt
  have : NoZeroDivisors (Subring.center R) := ⟨fun {a b} hab => by
    have hab' : (a : R) * (b : R) = 0 := by
      have := congrArg (Subtype.val) hab
      simpa using this
    rcases h (a : R) (b : R) (fun r => by
      have hc : (a : R) * r = r * (a : R) := (Subring.mem_center_iff.mp a.2 r).symm
      rw [hc, mul_assoc, hab', mul_zero]) with h0 | h0
    · left; exact Subtype.ext h0
    · right; exact Subtype.ext h0⟩
  exact NoZeroDivisors.to_isDomain _

/-- For a commutative ring, the quotient by an ideal is a prime ring exactly when the ideal is
prime. -/
theorem isPrimeRing_quotient_iff (R : Type*) [CommRing R] (I : Ideal R) :
    IsPrimeRingB (R ⧸ I) ↔ I.IsPrime := by
  rw [isPrimeRing_iff_isDomain, Ideal.Quotient.isDomain_iff_prime]

/-- A ring is prime if and only if it is nontrivial and the product of two nonzero left ideals
is nonzero. -/
theorem isPrimeRing_iff_ideal_mul (R : Type*) [Ring R] :
    IsPrimeRingB R ↔ Nontrivial R ∧ ∀ I J : Ideal R, I * J = ⊥ → I = ⊥ ∨ J = ⊥ := by
  constructor
  · rintro ⟨hnt, h⟩
    refine ⟨hnt, fun I J hIJ => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.1
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.2
    rcases h a b (fun r => by
      have hmem : a * (r * b) ∈ I * J := Ideal.mul_mem_mul ha (J.mul_mem_left r hb)
      rw [hIJ] at hmem
      rw [mul_assoc]
      exact (Submodule.mem_bot R).mp hmem) with h0 | h0
    · exact ha0 h0
    · exact hb0 h0
  · rintro ⟨hnt, h⟩
    refine ⟨hnt, fun a b hab => ?_⟩
    have hIJ : Ideal.span {a} * Ideal.span {b} = (⊥ : Ideal R) := by
      rw [eq_bot_iff, Ideal.mul_le]
      intro x hx y hy
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      rw [Submodule.mem_bot]
      calc u * a * (v * b) = u * (a * v * b) := by simp only [mul_assoc]
        _ = 0 := by rw [hab v, mul_zero]
    rcases h _ _ hIJ with h0 | h0
    · left
      exact Ideal.span_singleton_eq_bot.mp h0
    · right
      exact Ideal.span_singleton_eq_bot.mp h0

/-- A prime algebra of finite dimension over an algebraically closed field is isomorphic to an
algebra of square matrices of positive size over the field (Wedderburn). -/
theorem exists_algEquiv_matrix_of_isPrimeRing (k R : Type*) [Field k] [IsAlgClosed k] [Ring R]
    [Algebra k R] [FiniteDimensional k R] (h : IsPrimeRingB R) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (R ≃ₐ[k] Matrix (Fin n) (Fin n) k) := by
  have := h.1
  have : IsSimpleRing R := Unicity.isSimpleRing_of_prime_of_finiteDimensional k h.2
  obtain ⟨n, hn, e⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed k R
  exact ⟨n, Nat.pos_of_ne_zero hn.out, e⟩

/-- A simple ring is prime. -/
theorem isPrimeRing_of_isSimpleRing (R : Type*) [Ring R] [IsSimpleRing R] : IsPrimeRingB R := by
  have hnt : Nontrivial R := inferInstance
  refine ⟨hnt, fun a b h => ?_⟩
  by_contra hab
  rw [not_or] at hab
  have htop : TwoSidedIdeal.span {b} = ⊤ :=
    (eq_bot_or_eq_top (TwoSidedIdeal.span {b})).resolve_left (fun hbot => hab.2 (by
      have hb : b ∈ TwoSidedIdeal.span {b} := TwoSidedIdeal.subset_span (Set.mem_singleton b)
      rw [hbot] at hb
      exact (TwoSidedIdeal.mem_bot R).mp hb))
  have hann : ∀ x ∈ TwoSidedIdeal.span {b}, ∀ r : R, a * r * x = 0 := by
    intro x hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact h
    | zero => intro r; rw [mul_zero]
    | add x y _ _ ihx ihy => intro r; rw [mul_add, ihx r, ihy r, add_zero]
    | neg x _ ihx => intro r; rw [mul_neg, ihx r, neg_zero]
    | left_absorb c x _ ihx => intro r; rw [← mul_assoc, mul_assoc a, ihx (r * c)]
    | right_absorb c x _ ihx => intro r; rw [← mul_assoc, ihx r, zero_mul]
  have h1 := hann 1 (by rw [htop]; trivial) 1
  rw [mul_one, mul_one] at h1
  exact hab.1 h1

/-- The kernel of an irreducible representation over an algebraically closed field is a prime
ideal: the quotient of the algebra by it is a prime ring. -/
theorem isPrimeRing_quotient_ker_of_isIrreducible (k R : Type*) [Field k] [IsAlgClosed k]
    [Ring R] [Algebra k R] {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (h : MatrixRep.IsIrreducible ρ) :
    IsPrimeRingB (R ⧸ RingHom.ker (ρ : R →+* Matrix (Fin n) (Fin n) k)) := by
  have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
  refine ⟨⟨⟨1, 0, fun h10 => ?_⟩⟩, fun a b hab => ?_⟩
  · have h1 : (1 : R) ∈ RingHom.ker (ρ : R →+* Matrix (Fin n) (Fin n) k) :=
      Ideal.Quotient.eq_zero_iff_mem.mp h10
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hab' : ∀ r : R, ρ (a * r * b) = 0 := fun r => by
      have := hab (Ideal.Quotient.mk _ r)
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this
      exact this
    rcases h.apply_eq_zero_or_apply_eq_zero a b hab' with h0 | h0
    · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr h0)
    · exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.mpr h0)

/-- Conversely, over an algebraically closed field every two-sided ideal whose quotient is a
prime ring of finite dimension is the kernel of an irreducible representation. -/
theorem exists_isIrreducible_ker_eq_of_isPrimeRing_quotient (k R : Type*) [Field k]
    [IsAlgClosed k] [Ring R] [Algebra k R] (I : Ideal R) [I.IsTwoSided]
    [FiniteDimensional k (R ⧸ I)] (h : IsPrimeRingB (R ⧸ I)) :
    ∃ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k), MatrixRep.IsIrreducible ρ ∧
      RingHom.ker (ρ : R →+* Matrix (Fin n) (Fin n) k) = I := by
  have := h.1
  have : IsSimpleRing (R ⧸ I) := Unicity.isSimpleRing_of_prime_of_finiteDimensional k h.2
  obtain ⟨n, hn, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed k (R ⧸ I)
  refine ⟨n, (e : (R ⧸ I) →ₐ[k] Matrix (Fin n) (Fin n) k).comp (Ideal.Quotient.mkₐ k I),
    MatrixRep.isIrreducible_of_surjective _ (Nat.pos_of_ne_zero hn.out)
      (e.surjective.comp (Ideal.Quotient.mkₐ_surjective k I)), ?_⟩
  ext a
  rw [RingHom.mem_ker]
  change e (Ideal.Quotient.mk I a) = 0 ↔ a ∈ I
  rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

end PrimeRingSanity
