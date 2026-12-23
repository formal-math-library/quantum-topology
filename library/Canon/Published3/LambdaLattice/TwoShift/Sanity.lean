import Canon.Lemmas.LambdaLattice.IndexTwo
import Canon.Lemmas.Links2.LambdaLattice.IterateTwoShift
import Canon.Published3.LambdaLattice.TwoShift

/-!
# Tests for `Published3.TracialLattice.twoShift`

* On `A i j` the 2-shift is given by the formula of the source, and it is onto `A (i + 2) (j + 2)`.
* It extends the 2-shifts `Published2.LambdaLattice.twoShift` of all the algebras `A i j`, and it is
  the only homomorphism of star-algebras that does.
* It carries each Jones projection two steps further and preserves the trace.
* It is injective, and it is surjective only if the lattice has the modulus `1`.
-/

namespace Published3.TracialLattice.TwoShiftSanity

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The 2-shift of `x` in `A i j` is `d ^ (2 * (j - i) + 2)` times the conditional expectation onto
`A (i + 1) (j + 2)` of `e (i + 1) ⋯ e j * x * e (j + 1) ⋯ e (i + 1)`. Here `j` is `i + m`. -/
theorem twoShift_eq_cond {i m : ℕ} {x : 𝔄} (hx : x ∈ L.alg i (i + m)) :
    twoShift L x = (L.modulus : ℂ) ^ (2 * m + 2) • L.cond (i + 1) (i + m + 2)
      (((List.range m).map fun k => L.e (i + 1 + k)).prod * x *
        ((List.range (m + 1)).map fun k => L.e (i + m + 1 - k)).prod) := by
  have hu : ∀ m, ((List.range m).map fun k => L.e (i + 1 + k)).prod = L.asc i m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, LambdaLattice.asc_succ]
      simp [Nat.add_right_comm]
  have hu' : ∀ m, ((List.range (m + 1)).map fun k => L.e (i + m + 1 - k)).prod =
      star (L.asc i (m + 1)) := by
    intro m
    induction m with
    | zero => simp [LambdaLattice.asc_succ,
        (L.e_isStarProjection (i + 1) (by omega)).isSelfAdjoint.star_eq]
    | succ m ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map,
        LambdaLattice.asc_succ, star_mul,
        (L.e_isStarProjection (i + (m + 1) + 1) (by omega)).isSelfAdjoint.star_eq, ← ih]
      congr 3
      funext k
      exact congrArg L.e (by simp only [Nat.succ_eq_add_one]; omega)
  obtain ⟨y, hy⟩ := LambdaLattice.exists_isShift hx
  have hxy : twoShift L x = y := LambdaLattice.shift_eq hx hy
  have he := L.e_isStarProjection (i + m + 1) (by omega)
  have hw : L.asc i m * x * star (L.asc i (m + 1)) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ m • (y * L.e (i + 1)) := by
    rw [hy.smul_mul_e, LambdaLattice.asc_succ, star_mul, he.isSelfAdjoint.star_eq,
      mul_assoc (L.asc i m) (L.e _), L.e_mul_comm_of_mem le_rfl hx]
    simp only [← mul_assoc]
    rw [mul_assoc _ (L.e _) (L.e _), he.isIdempotentElem.eq]
  rw [hu, hu', hw, map_smul, L.cond_mul_of_mem_left (L.alg_mono _ _ _ _ (by omega) le_rfl hy.1),
    L.cond_e' (i + 1) (i + m + 2) (by omega) (by omega), mul_smul_comm, mul_one, smul_smul,
    smul_smul, hxy]
  have hd : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
  rw [mul_assoc, ← pow_succ, ← pow_mul, inv_pow, show 2 * (m + 1) = 2 * m + 2 by omega,
    mul_inv_cancel₀ (pow_ne_zero _ hd), one_smul]

/-- The 2-shift is the only homomorphism of star-algebras that extends the maps
`A i j → A (i + 2) (j + 2)` which the library calls 2-shifts for a λ-lattice without a trace. -/
theorem eq_twoShift_iff (φ : 𝔄 →⋆ₐ[ℂ] 𝔄) :
    φ = twoShift L ↔ ∀ (i j : ℕ) (hij : i ≤ j) (x : L.toCommutingSquareLattice.alg i j),
      φ x = Published2.LambdaLattice.twoShift L.toCommutingSquareLattice hij x := by
  refine ⟨?_, fun h => StarAlgHom.ext fun x => ?_⟩
  · rintro rfl i j hij x
    exact (Published2.LambdaLattice.coe_twoShift hij x).symm
  · obtain ⟨n, hn⟩ := L.exists_mem_alg x
    exact (h 0 n (Nat.zero_le n) ⟨x, hn⟩).trans
      (Published2.LambdaLattice.coe_twoShift (Nat.zero_le n) ⟨x, hn⟩)

/-- The 2-shift carries `A i j` onto `A (i + 2) (j + 2)`. -/
theorem map_alg (i j : ℕ) : (L.alg i j).map (twoShift L) = L.alg (i + 2) (j + 2) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact L.shift_mem hx
  · intro hy
    obtain ⟨x, hx, hxy⟩ := L.exists_shift_eq hy
    exact ⟨x, hx, hxy⟩

/-- The 2-shift carries a Jones projection to the one two steps further. -/
theorem twoShift_e {k : ℕ} (hk : 1 ≤ k) : twoShift L (L.e k) = L.e (k + 2) :=
  L.shift_e hk

/-- The 2-shift preserves the trace. -/
theorem tr_twoShift (x : 𝔄) : L.tr (twoShift L x) = L.tr x :=
  L.tr_shift x

/-- The 2-shift is injective. -/
theorem twoShift_injective : Function.Injective (twoShift L) :=
  L.shift_injective

/-- Unless the modulus is `1`, the first Jones projection is not the 2-shift of an element. -/
theorem e_one_notMem_range (h : L.modulus ≠ 1) : L.e 1 ∉ Set.range (twoShift L) := by
  rintro ⟨x, hx⟩
  obtain ⟨n, hn⟩ := L.exists_mem_alg x
  have hm : L.e 1 ∈ L.alg 2 (n + 2) := hx ▸ L.shift_mem hn
  have he := L.tr_mul_e_one (by omega) (L.alg_mono _ _ 1 _ (by omega) le_rfl hm)
  have h1 : L.tr (L.e 1) = (L.modulus : ℂ)⁻¹ ^ 2 := by
    simpa [L.tr_one] using L.tr_mul_e_one (n := 2) le_rfl (one_mem _)
  rw [(L.e_isStarProjection 1 le_rfl).isIdempotentElem.eq, h1] at he
  have h2 : L.modulus ^ 2 = 1 := by
    have h3 := mul_right_cancel₀ L.inv_modulus_sq_ne_zero ((one_mul _).trans he)
    rw [inv_pow, eq_comm, inv_eq_one] at h3
    exact_mod_cast h3
  exact h ((pow_eq_one_iff_of_nonneg L.modulus_pos.le two_ne_zero).1 h2)

end Published3.TracialLattice.TwoShiftSanity
