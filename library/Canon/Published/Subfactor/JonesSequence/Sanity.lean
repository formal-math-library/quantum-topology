import Canon.Hecke.MarkovTrace
import Canon.Lemmas.Subfactor.JonesRestriction
import Canon.Lemmas.TensorTower.Lattice
import Canon.Published.Subfactor.JonesSequence
import Canon.Published2.TemperleyLieb.Relations
import Canon.Subfactor.JonesTower.Sanity
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Tests for sequences of Jones projections

* The projections onto the maximally entangled vectors of neighbouring sites of the infinite
  tensor power of the `n × n` matrices, which are the Jones projections of the tower
  `ℂ ⊆ M_n ⊆ M_n ⊗ M_n ⊆ ⋯`, form a Markov sequence with parameter `n⁻²`.
* In a star-algebra, the relations together with self-adjointness are those of Jones projections.
  The projections of the tower of a subfactor satisfy them, with the inverse of the index.
* The multiples `δ • e i` satisfy the Temperley–Lieb relations with the loop value `δ` if and only
  if the elements `e i` satisfy the relations with the parameter `δ⁻²`.
* The idempotents of the Ising spin chain satisfy the relations with the parameter `1 / 2`.
* A constant sequence `1` has parameter `1` only; sequences that break one of the relations.
* Values of the trace: `tr (e n) = τ`, `tr (e i * e j) = τ ^ 2` for `i < j`.
* Jones's restriction of the index: for self-adjoint projections and a positive trace, either
  `τ ≤ 1 / 4` or `τ⁻¹ = 4 cos² (π / n)` with `n ≥ 3`.
* The elements `(1 + q) e i - 1` satisfy the quadratic relation `g ^ 2 = (q - 1) g + q`, and the
  braid relations when `(1 + q) ^ 2 * τ = q`.
-/

namespace Published.Subfactor.JonesSequenceSanity

/-! ### The relations -/

section Relations

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {τ : R} {e : ℕ → A}

/-- In a star-algebra, a sequence of self-adjoint elements satisfies the relations exactly when
its terms are self-adjoint projections with `e i * e j * e i = τ • e i` for neighbouring `i` and
`j`, and `e i * e j = e j * e i` for `i` and `j` at distance at least `2`. -/
theorem isJonesSequence_and_isSelfAdjoint_iff [StarRing A] :
    (IsJonesSequence τ e ∧ ∀ i, IsSelfAdjoint (e i)) ↔
      (∀ i, IsStarProjection (e i)) ∧
        (∀ i j, i + 1 = j ∨ j + 1 = i → e i * e j * e i = τ • e i) ∧
          ∀ i j, i + 2 ≤ j ∨ j + 2 ≤ i → e i * e j = e j * e i := by
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨fun i => ⟨h.isIdempotentElem i, hs i⟩, ?_, ?_⟩
    · rintro i j (rfl | rfl)
      · exact h.mul_succ_mul i
      · exact h.succ_mul_mul j
    · rintro i j (hij | hij)
      · exact h.commute i j hij
      · exact (h.commute j i hij).symm
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun i => (h1 i).isIdempotentElem, fun i => h2 i (i + 1) (Or.inl rfl),
      fun i => h2 (i + 1) i (Or.inr rfl), fun i j hij => h3 i j (Or.inl hij)⟩,
      fun i => (h1 i).isSelfAdjoint⟩

/-- Example: the Jones projections of the tower of a subfactor are self-adjoint and satisfy the
relations, with the inverse of the index as the parameter. -/
theorem isJonesSequence_of_isJonesTower {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ A} {e : ℕ → A} {tr : A →ₗ[ℂ] ℂ}
    (h : _root_.Subfactor.IsJonesTower N M T e tr) :
    IsJonesSequence (((VonNeumannAlgebra.jonesIndex N M).toReal⁻¹ : ℝ) : ℂ) (fun i => e (i + 1)) ∧
      ∀ i, IsSelfAdjoint (e (i + 1)) := by
  rw [← _root_.Subfactor.JonesTowerSanity.tr_e_eq_inv_jonesIndex h 0]
  exact ⟨⟨fun i => (h.isAlgebraic.e_isStarProjection i).isIdempotentElem,
    fun i => h.isAlgebraic.e_mul_e_succ_mul_e i, fun i => h.isAlgebraic.e_succ_mul_e_mul_e_succ i,
    fun i j hij => h.isAlgebraic.e_mul_comm (by omega) (by omega)⟩,
    fun i => (h.isAlgebraic.e_isStarProjection i).isSelfAdjoint⟩

/-- The multiples by `δ` satisfy the Temperley–Lieb relations with the loop value `δ`, for every
number of strands, if and only if the elements satisfy the relations with the parameter `δ⁻²`. -/
theorem isJonesSequence_iff_relations {K A : Type*} [Field K] [Ring A] [Algebra K A] {δ : K}
    (hδ : δ ≠ 0) (e : ℕ → A) : IsJonesSequence ((δ ^ 2)⁻¹) e ↔
      ∀ N, Published2.TemperleyLieb.Relations δ fun i : Fin N => δ • e i := by
  have key {x y : A} : δ • x * δ • y * δ • x = δ • x ↔ x * y * x = (δ ^ 2)⁻¹ • x := by
    have h : δ • x = (δ * δ * δ) • (δ ^ 2)⁻¹ • x := by
      rw [smul_smul]
      congr 1
      field_simp
    rw [smul_mul_smul_comm, smul_mul_smul_comm, h]
    exact smul_right_inj (mul_ne_zero (mul_ne_zero hδ hδ) hδ)
  refine ⟨fun h N => ⟨fun i => ?_, ?_, fun i j hij => ?_⟩, fun h => ⟨fun i => ?_, fun i => ?_,
    fun i => ?_, fun i j hij => ?_⟩⟩
  · rw [smul_mul_smul_comm, h.isIdempotentElem i, mul_smul]
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ (rfl | rfl)
    exacts [key.2 (h.mul_succ_mul i), key.2 (h.succ_mul_mul j)]
  · exact ((h.commute i j hij).smul_left δ).smul_right δ
  · have h₁ := (h (i + 1)).mul_self ⟨i, i.lt_succ_self⟩
    rw [smul_mul_smul_comm, smul_smul] at h₁
    exact smul_right_injective A (mul_ne_zero hδ hδ) h₁
  · exact key.1 ((h (i + 2)).mul_mul_self ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (.inl rfl))
  · exact key.1 ((h (i + 2)).mul_mul_self ⟨i + 1, by omega⟩ ⟨i, by omega⟩ (.inr rfl))
  · have h₁ := (h (j + 1)).commute ⟨i, by omega⟩ ⟨j, by omega⟩ hij
    have h₂ := (h₁.smul_left δ⁻¹).smul_right δ⁻¹
    rwa [inv_smul_smul₀ hδ, inv_smul_smul₀ hδ] at h₂

/-- The constant sequence `1` satisfies the relations with parameter `1` only. -/
theorem isJonesSequence_one_iff (τ : ℚ) : IsJonesSequence τ (fun _ => (1 : ℚ)) ↔ τ = 1 := by
  constructor
  · intro h
    have := h.mul_succ_mul 0
    simpa using this.symm
  · rintro rfl
    exact ⟨fun _ => IsIdempotentElem.one, fun _ => by simp, fun _ => by simp,
      fun _ _ _ => Commute.one_left 1⟩

/-- The constant sequence `2` satisfies all the relations with parameter `4` but the first. -/
theorem not_isJonesSequence_two : ¬ IsJonesSequence (4 : ℚ) (fun _ => (2 : ℚ)) := by
  intro h
  have := (h.isIdempotentElem 0).eq
  norm_num at this

/-- The sequence `1, 0, 0, …` does not satisfy `e 0 * e 1 * e 0 = e 0`. -/
theorem not_isJonesSequence_one_zero :
    ¬ IsJonesSequence (1 : ℚ) (fun i => if i = 0 then (1 : ℚ) else 0) := by
  intro h
  have := h.mul_succ_mul 0
  norm_num at this

/-- The sequence `0, 1, 1, …` does not satisfy `e 1 * e 0 * e 1 = e 1`. -/
theorem not_isJonesSequence_zero_one :
    ¬ IsJonesSequence (1 : ℚ) (fun i => if i = 0 then (0 : ℚ) else 1) := by
  intro h
  have := h.succ_mul_mul 0
  norm_num at this

/-- Two idempotent matrices that do not commute, at the places `0` and `2` of a sequence that is
zero elsewhere, break the last relation. -/
theorem not_isJonesSequence_matrix :
    ¬ IsJonesSequence (0 : ℚ) (fun i => if i = 0 then (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)
      else if i = 2 then !![1, 1; 0, 0] else 0) := by
  intro h
  have h1 := congrFun (congrFun (h.commute 0 2 le_rfl).eq 0) 1
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h1

end Relations

/-! ### The Ising chain -/

section Ising

/-- The operator of the Ising chain that turns the spin at the place `n`. -/
def turn (n : ℕ) : Module.End ℚ ((ℕ → Bool) → ℚ) where
  toFun φ f := φ (Function.update f n !f n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The operator of the Ising chain that compares the spins at the places `n` and `n + 1`. -/
def compare (n : ℕ) : Module.End ℚ ((ℕ → Bool) → ℚ) where
  toFun φ f := (if f n = f (n + 1) then 1 else -1) * φ f
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- The reflections of the Ising chain. -/
def reflection (n : ℕ) : Module.End ℚ ((ℕ → Bool) → ℚ) :=
  if n % 2 = 0 then turn (n / 2) else compare (n / 2)

/-- Elements with the square `1` of which neighbours anticommute and the others commute give
idempotents that satisfy the relations. -/
theorem of_reflections {A : Type*} [Ring A] [Algebra ℚ A] {x : ℕ → A} (h₁ : ∀ i, x i * x i = 1)
    (h₂ : ∀ i, x i * x (i + 1) = -(x (i + 1) * x i)) (h₃ : ∀ i j, i + 1 < j → Commute (x i) (x j)) :
    IsJonesSequence (1 / 2 : ℚ) fun i => (1 / 2 : ℚ) • (1 + x i) := by
  have key {i j : ℕ} (h : x i * x j = -(x j * x i)) : (1 / 2 : ℚ) • (1 + x i) *
      ((1 / 2 : ℚ) • (1 + x j)) * ((1 / 2 : ℚ) • (1 + x i)) =
        (1 / 2 : ℚ) • (1 / 2 : ℚ) • (1 + x i) := by
    have h' : x i * x j * x i = -x j := by rw [h, neg_mul, mul_assoc, h₁, mul_one]
    simp only [smul_mul_smul_comm, smul_smul, add_mul, mul_add, one_mul, mul_one, h₁, h']
    rw [h]
    module
  refine ⟨fun i => ?_, fun i => key (h₂ i), fun i => key (by rw [h₂ i, neg_neg]), fun i j h => ?_⟩
  · simp only [IsIdempotentElem, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, h₁]
    module
  · exact
      (((Commute.one_left (1 + x j)).add_left
        ((Commute.one_right _).add_right (h₃ i j h))).smul_left _).smul_right _

/-- The reflections with even numbers turn a spin. -/
theorem reflection_even (n : ℕ) : reflection (2 * n) = turn n := by
  rw [reflection, if_pos (by omega), Nat.mul_div_cancel_left n two_pos]

/-- The reflections with odd numbers compare two spins. -/
theorem reflection_odd (n : ℕ) : reflection (2 * n + 1) = compare n := by
  rw [reflection, if_neg (by omega), show (2 * n + 1) / 2 = n by omega]

/-- Turning a spin changes the result of a comparison exactly when it takes part in it. -/
theorem turn_mul_compare (n m : ℕ) :
    turn n * compare m =
      if n = m ∨ n = m + 1 then -(compare m * turn n) else compare m * turn n := by
  split_ifs with h
  · refine LinearMap.ext fun φ => funext fun f => ?_
    change (if Function.update f n (!f n) m = Function.update f n (!f n) (m + 1) then 1 else -1) *
      φ (Function.update f n !f n) =
        -((if f m = f (m + 1) then 1 else -1) * φ (Function.update f n !f n))
    obtain rfl | rfl := h
    · cases h₁ : f n <;> cases h₂ : f (n + 1) <;> simp [h₂]
    · cases h₁ : f m <;> cases h₂ : f (m + 1) <;> simp [h₁]
  · rw [not_or] at h
    refine LinearMap.ext fun φ => funext fun f => ?_
    change (if Function.update f n (!f n) m = Function.update f n (!f n) (m + 1) then 1 else -1) *
      φ (Function.update f n !f n) =
        (if f m = f (m + 1) then 1 else -1) * φ (Function.update f n !f n)
    rw [Function.update_of_ne (Ne.symm h.1), Function.update_of_ne (Ne.symm h.2)]

/-- The reflections of the Ising chain have the square `1`. -/
theorem reflection_mul_self (i : ℕ) : reflection i * reflection i = 1 := by
  obtain ⟨n, rfl | rfl⟩ := i.even_or_odd'
  · rw [reflection_even]
    refine LinearMap.ext fun φ => funext fun f => congrArg φ ?_
    simp
  · rw [reflection_odd]
    refine LinearMap.ext fun φ => funext fun f => ?_
    change (if f n = f (n + 1) then 1 else -1) * ((if f n = f (n + 1) then 1 else -1) * φ f) = φ f
    split_ifs <;> ring

/-- Neighbouring reflections of the Ising chain anticommute. -/
theorem reflection_mul_succ (i : ℕ) :
    reflection i * reflection (i + 1) = -(reflection (i + 1) * reflection i) := by
  obtain ⟨n, rfl | rfl⟩ := i.even_or_odd'
  · rw [reflection_even, reflection_odd, turn_mul_compare, if_pos (Or.inl rfl)]
  · rw [reflection_odd, show 2 * n + 1 + 1 = 2 * (n + 1) by ring, reflection_even, turn_mul_compare,
      if_pos (Or.inr rfl), neg_neg]

/-- Reflections of the Ising chain that are not neighbours commute. -/
theorem commute_reflection (i j : ℕ) (h : i + 1 < j) : Commute (reflection i) (reflection j) := by
  obtain ⟨n, rfl | rfl⟩ := i.even_or_odd' <;> obtain ⟨m, rfl | rfl⟩ := j.even_or_odd'
  · rw [reflection_even, reflection_even]
    have h' : n ≠ m := by omega
    refine LinearMap.ext fun φ => funext fun f => congrArg φ ?_
    simp [Function.update_comm h', Function.update_of_ne h', Function.update_of_ne h'.symm]
  · rw [reflection_even, reflection_odd, Commute, SemiconjBy, turn_mul_compare, if_neg (by omega)]
  · rw [reflection_even, reflection_odd, Commute, SemiconjBy, turn_mul_compare, if_neg (by omega)]
  · rw [reflection_odd, reflection_odd]
    exact LinearMap.ext fun φ => funext fun f => mul_left_comm _ _ _

/-- Example: the idempotents of the Ising chain satisfy the relations with the parameter `1 / 2`. -/
theorem isJonesSequence_ising :
    IsJonesSequence (1 / 2 : ℚ) fun i => (1 / 2 : ℚ) • (1 + reflection i) :=
  of_reflections reflection_mul_self reflection_mul_succ commute_reflection

end Ising

/-! ### The Markov property -/

section Markov

open TensorTower in
/-- The Jones projections of the infinite tensor power of `M_n(ℂ)` form a Markov sequence with
parameter `n⁻²`, for the trace of the tensor power. -/
theorem isMarkovSequence_tensorTower (n : ℕ) [NeZero n] :
    IsMarkovSequence ((n : ℂ)⁻¹ ^ 2) (fun i => jones n (i + 1)) (TensorTower.tr (n := n)) := by
  refine ⟨⟨fun i => (isStarProjection_jones (i + 1) (Nat.le_add_left 1 i)).isIdempotentElem,
    fun i => jones_mul_jones_succ_mul_jones (i + 1) (Nat.le_add_left 1 i),
    fun i => jones_succ_mul_jones_mul_jones_succ (i + 1) (Nat.le_add_left 1 i),
    fun i j hij => jones_mul_comm (i + 1) (j + 1) (Nat.le_add_left 1 i) (by omega)⟩,
    tr_one, fun x y => tr_mul_comm x y, fun k w hw => ?_⟩
  have h : Algebra.adjoin ℂ ((fun i => jones n (i + 1)) '' Set.Iio k) ≤
      (interval n 0 (k + 1)).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    exact interval_mono _ _ _ _ (Nat.zero_le _) (by have := Set.mem_Iio.1 hi; omega)
      (jones_mem (i + 1) (Nat.le_add_left 1 i))
  rw [tr_mul_comm]
  exact tr_jones_mul 0 (k + 1) (Nat.le_add_left 1 k) (h hw)

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {τ : R} {e : ℕ → A} {tr : A →ₗ[R] R}

/-- The trace of each projection is `τ`. -/
theorem tr_eq (h : IsMarkovSequence τ e tr) (n : ℕ) : tr (e n) = τ := by
  simpa [h.map_one] using h.markov n 1 (one_mem _)

/-- The trace of the product of two different projections is `τ ^ 2`. -/
theorem tr_mul_eq (h : IsMarkovSequence τ e tr) {i j : ℕ} (hij : i < j) :
    tr (e i * e j) = τ ^ 2 := by
  rw [h.markov j (e i) (Algebra.subset_adjoin ⟨i, hij, rfl⟩), tr_eq h, sq]

/-- The Markov property does not extend to words in which the last projection occurs: for the
infinite tensor power of the `2 × 2` matrices, `tr (e n * e n) = 1 / 4`, not `1 / 16`. -/
theorem tr_mul_self_ne (n : ℕ) :
    TensorTower.tr (n := 2) (TensorTower.jones 2 (n + 1) * TensorTower.jones 2 (n + 1)) ≠
      ((2 : ℕ) : ℂ)⁻¹ ^ 2 * TensorTower.tr (n := 2) (TensorTower.jones 2 (n + 1)) := by
  have h := isMarkovSequence_tensorTower 2
  rw [(h.isIdempotentElem n).eq, tr_eq h n]
  norm_num

/-- The zero functional is not normalised. -/
theorem not_isMarkovSequence_zero :
    ¬ IsMarkovSequence (1 : ℚ) (fun _ => (1 : ℚ)) 0 := by
  intro h
  simpa using h.map_one

/-- The entry in the upper left corner is no trace on the `2 × 2` matrices. -/
theorem not_isMarkovSequence_entry :
    ¬ IsMarkovSequence (1 : ℚ) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℚ))
      (Matrix.entryLinearMap ℚ ℚ 0 0) := by
  intro h
  have := h.map_mul_comm !![0, 1; 0, 0] !![0, 0; 1, 0]
  norm_num [Matrix.entryLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two] at this

/-- A constant sequence of projections of trace `1 / 2` satisfies the relations with parameter
`1`, but the trace has no Markov property. -/
theorem not_isMarkovSequence_const :
    IsJonesSequence (1 : ℚ) (fun _ => ((1, 0) : ℚ × ℚ)) ∧
      ¬ IsMarkovSequence (1 : ℚ) (fun _ => ((1, 0) : ℚ × ℚ))
        ((2 : ℚ)⁻¹ • (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)) := by
  refine ⟨⟨fun _ => by simp [IsIdempotentElem], fun _ => by simp, fun _ => by simp,
    fun _ _ _ => Commute.refl _⟩, fun h => ?_⟩
  have := tr_eq h 0
  norm_num at this

/-- **Jones's restriction.** For self-adjoint projections in a complex star-algebra and a trace
that is non-negative on self-adjoint idempotents, `τ ≤ 1 / 4` or `τ⁻¹ = 4 cos² (π / n)` for some
`n ≥ 3`. -/
theorem le_or_exists_eq_cos {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {τ : ℝ} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} (h : IsMarkovSequence (τ : ℂ) e tr)
    (hs : ∀ i, IsSelfAdjoint (e i))
    (hpos : ∀ p : B, IsSelfAdjoint p → IsIdempotentElem p → 0 ≤ (tr p).re) :
    τ ≤ 1 / 4 ∨ ∃ n : ℕ, 3 ≤ n ∧ τ⁻¹ = 4 * Real.cos (Real.pi / n) ^ 2 := by
  by_contra hcon
  rw [not_or, not_le, not_exists] at hcon
  obtain ⟨hτ, hne⟩ := hcon
  obtain ⟨m, hm2, hmpos, hmneg⟩ :=
    JonesRestriction.exists_jonesP_neg τ hτ (fun n hn h => hne n ⟨hn, h⟩)
  have := JonesRestriction.jones_restriction_of_lt τ e tr m h.map_mul_comm h.map_one hpos
    (fun i _ => h.isIdempotentElem i) (fun i _ => hs i) (fun i _ => h.succ_mul_mul i)
    (fun i j hij _ => h.commute i j hij) (fun n _ w hw => h.markov n w hw) m hm2
    (Nat.le_succ m) hmpos
  linarith

end Markov

/-! ### The braid generators -/

section Braid

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {τ q : R} {e : ℕ → A}

/-- The element `(1 + q) p - 1` is `q p - (1 - p)`. -/
theorem braidGenerator_eq (q : R) (p : A) : braidGenerator q p = q • p - (1 - p) := by
  rw [braidGenerator, add_smul, one_smul]
  abel

/-- On the range of the idempotent `p` the braid generator is multiplication by `q`. -/
theorem braidGenerator_mul {p : A} (hp : IsIdempotentElem p) :
    braidGenerator q p * p = q • p := by
  rw [braidGenerator_eq, sub_mul, sub_mul, smul_mul_assoc, hp.eq, one_mul, sub_self, sub_zero]

/-- The other usual choice of the braid generator, `q - (1 + q) p`, is `-q` times the inverse of
`(1 + q) p - 1`. -/
theorem braidGenerator_mul_sub {p : A} (hp : IsIdempotentElem p) :
    braidGenerator q p * (q • 1 - (1 + q) • p) = -q • 1 := by
  have h : p * p = p := hp.eq
  simp only [braidGenerator, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h, one_mul, mul_one]
  module

/-- The quadratic relation of the Hecke algebra: `g ^ 2 = (q - 1) g + q`. -/
theorem braidGenerator_sq {p : A} (hp : IsIdempotentElem p) :
    braidGenerator q p ^ 2 = (q - 1) • braidGenerator q p + q • 1 := by
  have h : p * p = p := hp.eq
  simp only [braidGenerator, sq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h, one_mul,
    mul_one]
  module

/-- The braid relation `g i * g (i + 1) * g i = g (i + 1) * g i * g (i + 1)` holds when
`(1 + q) ^ 2 * τ = q`. -/
theorem braidGenerator_braid (h : IsJonesSequence τ e) (hq : (1 + q) ^ 2 * τ = q) (i : ℕ) :
    braidGenerator q (e i) * braidGenerator q (e (i + 1)) * braidGenerator q (e i) =
      braidGenerator q (e (i + 1)) * braidGenerator q (e i) * braidGenerator q (e (i + 1)) := by
  have key : ∀ p r : A, p * p = p → p * r * p = τ • p →
      braidGenerator q p * braidGenerator q r * braidGenerator q p =
        (1 + q) • (p + r) - (1 + q) ^ 2 • (p * r + r * p) - 1 := by
    intro p r hp hr
    have hc : (1 + q) ^ 3 * τ = (1 + q) ^ 2 - (1 + q) := by linear_combination (1 + q) * hq
    have h3 : (1 + q) ^ 3 • (p * r * p) = ((1 + q) ^ 2 - (1 + q)) • p := by
      rw [hr, smul_smul, hc]
    have h4 : braidGenerator q p * braidGenerator q r * braidGenerator q p =
        (1 + q) ^ 3 • (p * r * p) - (1 + q) ^ 2 • (p * r + r * p + p * p) +
          (1 + q) • (p + r + p) - 1 := by
      simp only [braidGenerator, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [h4, h3, hp]
    module
  rw [key _ _ (h.isIdempotentElem i).eq (h.mul_succ_mul i),
    key _ _ (h.isIdempotentElem (i + 1)).eq (h.succ_mul_mul i), add_comm (e i) (e (i + 1)),
    add_comm (e i * e (i + 1)) (e (i + 1) * e i)]

/-- Braid generators at distance at least `2` commute. -/
theorem braidGenerator_commute (h : IsJonesSequence τ e) {i j : ℕ} (hij : i + 2 ≤ j) :
    Commute (braidGenerator q (e i)) (braidGenerator q (e j)) := by
  unfold braidGenerator
  exact ((((h.commute i j hij).smul_left _).smul_right _).sub_left (Commute.one_left _)).sub_right
    (Commute.one_right _)

/-- For `q ≠ -1` the generators of the Hecke algebra with parameter `q` are the elements
attached to the complements of its idempotent generators `(q - g) / (1 + q)`. -/
theorem braidGenerator_one_sub_idem {k : Type*} [Field k] {q : k} (hq : 1 + q ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) :
    braidGenerator q (1 - HeckeAlgebraB.idem q i) = HeckeAlgebraB.T (q - 1) q i := by
  rw [braidGenerator, HeckeAlgebraB.idem, smul_sub, smul_smul, mul_inv_cancel₀ hq, one_smul]
  module

end Braid

end Published.Subfactor.JonesSequenceSanity
