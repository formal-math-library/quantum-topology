import Canon.Lemmas.VonNeumann.SingularState
import Canon.Published.Subfactor.FiniteIndexHom
import Canon.Published.VonNeumann.Amplification.Sanity
import Canon.Subfactor.PimsnerPopa.Sanity
import Canon.Subfactor.Witnesses.InfiniteIndex

/-!
# Tests for homomorphisms of finite index

* The conditional expectation of the corner is unique, fixes the image and is a map of bimodules
  over the image.
* Examples: a homomorphism onto its corner, the homomorphism `0`, the inclusion of a subfactor of
  finite Jones index, and two homomorphisms of `N` into the `n × n` matrices over `N`, namely the
  diagonal embedding and the embedding as the first entry of the diagonal, which is not unital.
* For the inclusion of a subalgebra the notion is the inequality of Pimsner and Popa for the
  conditional expectation that preserves the trace.
* For homomorphisms into a factor the trace does not matter.
* Two homomorphisms that do not have finite index: the inclusion of the scalars in the diagonal
  operators on `ℓ²(ℕ)`, and, for factors of type II₁, the inclusion of the von Neumann algebra of
  the stabiliser of a point in the von Neumann algebra of the group of permutations of the natural
  numbers.
-/

namespace Published.Subfactor.FiniteIndexHomSanity

open _root_.Subfactor

section Corner

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N : VonNeumannAlgebra H} {R : VonNeumannAlgebra K} {τ τ' : (K →L[ℂ] K) → ℂ}
  {θ : N.toStarSubalgebra →⋆ₙₐ[ℂ] R.toStarSubalgebra} {E E' : (K →L[ℂ] K) → (K →L[ℂ] K)}

/-- The image lies in the corner. -/
theorem map_one_mul_map_mul_map_one (a : N.toStarSubalgebra) :
    (θ 1 : K →L[ℂ] K) * θ a * θ 1 = θ a := by
  have h : θ 1 * θ a * θ 1 = θ a := by rw [← map_mul, ← map_mul, one_mul, mul_one]
  exact congrArg Subtype.val h

/-- An element of the image is determined by its products with the image under a trace. -/
theorem map_eq_map_of_forall_trace (hτ : R.IsTrace τ) {a b : N.toStarSubalgebra}
    (h : ∀ c, τ ((θ a : K →L[ℂ] K) * θ c) = τ ((θ b : K →L[ℂ] K) * θ c)) : θ a = θ b := by
  have h1 : ∀ x y : R.toStarSubalgebra, τ ((x : K →L[ℂ] K) - y) = τ x - τ y := fun x y =>
    hτ.map_sub x.2 y.2
  have h2 : τ (star (star (θ (a - b) : K →L[ℂ] K)) * star (θ (a - b) : K →L[ℂ] K)) = 0 := by
    have h3 : (star (θ (a - b) : K →L[ℂ] K)) = θ (star (a - b)) := by rw [map_star]; rfl
    have h4 : (θ (a - b) : K →L[ℂ] K) = θ a - θ b := by rw [map_sub]; rfl
    rw [star_star, h3, h4, sub_mul]
    exact (h1 (θ a * θ (star (a - b))) (θ b * θ (star (a - b)))).trans (sub_eq_zero.2 (h _))
  have h5 := hτ.eq_zero_of_star_mul_self (star_mem (θ (a - b)).2) h2
  have h6 : θ (a - b) = 0 := Subtype.ext (star_eq_zero.1 h5)
  rwa [map_sub, sub_eq_zero] at h6

/-- The conditional expectation of the corner is unique. -/
theorem isCornerExpectation_unique (hτ : R.IsTrace τ) (hE : IsCornerExpectation τ θ E)
    (hE' : IsCornerExpectation τ θ E') {x : K →L[ℂ] K} (hx : x ∈ R)
    (hx1 : (θ 1 : K →L[ℂ] K) * x * θ 1 = x) : E x = E' x := by
  obtain ⟨⟨a, ha⟩, h⟩ := hE x hx hx1
  obtain ⟨⟨b, hb⟩, h'⟩ := hE' x hx hx1
  have hab : θ a = θ b := map_eq_map_of_forall_trace hτ fun c => by rw [← ha, ← hb, h c, h' c]
  rw [ha, hb, hab]

/-- The conditional expectation of the corner fixes the image. -/
theorem isCornerExpectation_apply (hτ : R.IsTrace τ) (hE : IsCornerExpectation τ θ E)
    (a : N.toStarSubalgebra) : E (θ a) = θ a := by
  have h1 : (θ 1 : K →L[ℂ] K) * θ a * θ 1 = θ a := map_one_mul_map_mul_map_one a
  obtain ⟨⟨b, hb⟩, h⟩ := hE (θ a) (θ a).2 h1
  have hab : θ b = θ a := map_eq_map_of_forall_trace hτ fun c => by rw [← hb, h c]
  rw [hb, hab]

/-- The conditional expectation of the corner is a map of bimodules over the image. -/
theorem isCornerExpectation_mul_mul (hτ : R.IsTrace τ) (hE : IsCornerExpectation τ θ E)
    {x : K →L[ℂ] K} (hx : x ∈ R) (hx1 : (θ 1 : K →L[ℂ] K) * x * θ 1 = x)
    (a b : N.toStarSubalgebra) : E (θ a * x * θ b) = θ a * E x * θ b := by
  have hm : ∀ c d : N.toStarSubalgebra, (θ (c * d) : K →L[ℂ] K) = θ c * θ d := fun c d => by
    rw [map_mul]; rfl
  have hy : (θ a : K →L[ℂ] K) * x * θ b ∈ R := mul_mem (mul_mem (θ a).2 hx) (θ b).2
  have hy1 : (θ 1 : K →L[ℂ] K) * (θ a * x * θ b) * θ 1 = θ a * x * θ b := by
    rw [← mul_assoc, ← mul_assoc, ← hm, one_mul, mul_assoc, ← hm, mul_one]
  obtain ⟨⟨d, hd⟩, h⟩ := hE x hx hx1
  obtain ⟨⟨e, he⟩, h'⟩ := hE _ hy hy1
  have hde : θ e = θ (a * d * b) := map_eq_map_of_forall_trace hτ fun c => by
    rw [← he, h' c, hm, hm, ← hd]
    have h1 : ∀ y ∈ R, τ (θ a * y * θ b * θ c) = τ (y * θ (b * c * a)) := fun y hy => by
      rw [mul_assoc, mul_assoc, hτ.mul_comm (θ a).2 (mul_mem hy (mul_mem (θ b).2 (θ c).2)), hm, hm,
        mul_assoc]
    rw [h1 x hx, h1 (E x) (hd ▸ (θ d).2), h]
  rw [he, hde, hm, hm, hd]

/-- A homomorphism onto the corner has finite index. -/
theorem isFiniteIndexHom_of_forall_exists (hτ : R.IsTrace τ)
    (h : ∀ x ∈ R, (θ 1 : K →L[ℂ] K) * x * θ 1 = x → ∃ a, x = θ a) : IsFiniteIndexHom τ θ :=
  ⟨hτ, id, 1, fun x hx hx1 => ⟨h x hx hx1, fun _ => rfl⟩, one_pos, fun x _ _ _ => by simp⟩

/-- The homomorphism `0` has finite index. -/
theorem isFiniteIndexHom_zero (hτ : R.IsTrace τ) :
    IsFiniteIndexHom τ (0 : N.toStarSubalgebra →⋆ₙₐ[ℂ] R.toStarSubalgebra) :=
  isFiniteIndexHom_of_forall_exists hτ fun x _ hx => ⟨0, by
    have h : (0 : K →L[ℂ] K) * x * 0 = x := hx
    rw [← h, mul_zero]
    rfl⟩

/-- For homomorphisms into a factor, finite index does not depend on the choice of the trace. -/
theorem isFiniteIndexHom_iff_of_isFactorB (hR : R.IsFactorB) (hτ : R.IsTrace τ)
    (hτ' : R.IsTrace τ') : IsFiniteIndexHom τ θ ↔ IsFiniteIndexHom τ' θ := by
  have h : ∀ σ σ' : (K →L[ℂ] K) → ℂ, R.IsTrace σ → R.IsTrace σ' → IsFiniteIndexHom σ θ →
      IsFiniteIndexHom σ' θ := by
    rintro σ σ' hσ hσ' ⟨-, E, c, hE, hc, hle⟩
    refine ⟨hσ', E, c, fun x hx hx1 => ⟨(hE x hx hx1).1, fun a => ?_⟩, hc, hle⟩
    obtain ⟨⟨b, hb⟩, h1⟩ := hE x hx hx1
    rw [hσ.eq_of_isFactor hR hσ' (mul_mem hx (θ a).2),
      hσ.eq_of_isFactor hR hσ' (mul_mem (hb ▸ (θ b).2) (θ a).2), h1]
  exact ⟨h τ τ' hτ hτ', h τ' τ hτ' hτ⟩

/-- The functional has to be a trace: nothing has finite index for the functional `0`. -/
theorem not_isFiniteIndexHom_zero : ¬ IsFiniteIndexHom (fun _ : K →L[ℂ] K => 0) θ := fun h =>
  zero_ne_one h.isTrace.map_one

end Corner

section Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- For an inclusion `N ⊆ M`, finite index is the inequality of Pimsner and Popa for the conditional
expectation of `M` onto `N` that preserves the trace. -/
theorem isFiniteIndexHom_inclusion_iff (h : N ≤ M) :
    IsFiniteIndexHom τ (StarSubalgebra.inclusion h).toNonUnitalStarAlgHom ↔ M.IsTrace τ ∧
      ∃ (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (c : ℝ), IsConditionalExpectation N M τ E ∧ 0 < c ∧
        ∀ x ∈ M, 0 ≤ x → (c : ℂ) • x ≤ E x := by
  have h1 : ∀ x : H →L[ℂ] H, ((StarSubalgebra.inclusion h).toNonUnitalStarAlgHom
      (1 : N.toStarSubalgebra) : H →L[ℂ] H) * x *
        (StarSubalgebra.inclusion h).toNonUnitalStarAlgHom (1 : N.toStarSubalgebra) = x :=
    fun x => (mul_one (1 * x)).trans (one_mul x)
  constructor
  · rintro ⟨hτ, E, c, hE, hc, hle⟩
    refine ⟨hτ, N.traceExpectation τ, c,
      ConditionalExpectationSanity.isConditionalExpectation_traceExpectation hτ h, hc,
      fun x hx hx0 => (hle x hx (h1 x) hx0).trans_eq ?_⟩
    obtain ⟨⟨a, ha⟩, hEx⟩ := hE x hx (h1 x)
    have hmem : E x ∈ N := by rw [ha]; exact a.2
    exact (hτ.traceExpectation_eq h hx hmem fun b hb => hEx ⟨b, hb⟩).symm
  · rintro ⟨hτ, E, c, hE, hc, hle⟩
    refine ⟨hτ, E, c, fun x hx _ => ⟨⟨⟨E x, hE.isExpectation.map_mem hx⟩, rfl⟩, fun a => ?_⟩, hc,
      fun x hx _ hx0 => hle x hx hx0⟩
    change τ (E x * (a : H →L[ℂ] H)) = τ (x * (a : H →L[ℂ] H))
    rw [← hE.isExpectation.map_mul_right hx a.2, hE.map_eq (mul_mem hx (h a.2))]

/-- A subfactor of type II₁ of finite Jones index is included with finite index. -/
theorem isFiniteIndexHom_inclusion_of_isPimsnerPopaBasis {n : ℕ} {b : Fin n → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M τ E b) :
    IsFiniteIndexHom τ (StarSubalgebra.inclusion hb.isExpectation.le).toNonUnitalStarAlgHom := by
  have : Nontrivial H := nontrivial_of_isTrace hb.isTrace
  obtain ⟨r, hr⟩ := hb.isQuasiBasis.exists_sum_eq_smul_one hb.isIIOneFactor_right.1 hb.isExpectation
  have hr1 : 1 ≤ r := hb.isQuasiBasis.one_le hb.isExpectation hr
  refine (isFiniteIndexHom_inclusion_iff hb.isExpectation.le).2 ⟨hb.isTrace, E, (r : ℝ)⁻¹,
    hb.isConditionalExpectation, by positivity, fun x hx hx0 => ?_⟩
  have h := PimsnerPopaSanity.inv_smul_le_of_isPimsnerPopaBasis hb hr (by positivity)
    (M.sqrt_mem hx)
  have h2 : star (CFC.sqrt x) * CFC.sqrt x = x := by
    rw [(CFC.sqrt_nonneg x).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self x hx0]
  rwa [h2] at h

end Inclusion

section Diagonal

open DiagonalOperators

/-- The inclusion of the scalars in the diagonal operators on `ℓ²(ℕ)` does not have finite index for
the trace that adds up the diagonal entries with geometric weights. -/
theorem not_isFiniteIndexHom_scalarOperators
    (h : VonNeumannAlgebra.scalarOperators (lp (fun _ : ℕ => ℂ) 2) ≤ diagonal ℕ) :
    ¬ IsFiniteIndexHom geomState (StarSubalgebra.inclusion h).toNonUnitalStarAlgHom := by
  intro hfi
  obtain ⟨hτ, E, c, hE, hc, hle⟩ := (isFiniteIndexHom_inclusion_iff h).1 hfi
  have key : ∀ k : ℕ, c ≤ (9 / 25) ^ k := fun k => by
    have hk := coordProj_mem_diagonal k
    have h0 : 0 ≤ coordProj ℕ k := by
      have h1 := star_mul_self_nonneg (coordProj ℕ k)
      rwa [star_coordProj, coordProj_mul_coordProj, if_pos rfl] at h1
    have h1 : geomState (coordProj ℕ k) = 16 / 25 * (9 / 25) ^ k := by
      rw [geomState, tsum_eq_single k fun n hn => by
        rw [inner_geomVec, inner_single_coordProj, if_neg hn, mul_zero], inner_geomVec,
        inner_single_coordProj, if_pos rfl, mul_one]
    obtain ⟨l, hl⟩ := VonNeumannAlgebra.mem_scalarOperators.1 (hE.isExpectation.map_mem hk)
    have h2 := hE.map_eq hk
    rw [hl, hτ.map_smul l (one_mem _), hτ.map_one, mul_one, h1] at h2
    have h3 := hle _ hk h0
    rw [hl, h2] at h3
    have h4 := ((ContinuousLinearMap.le_def _ _).1 h3).re_inner_nonneg_right (lp.single 2 k 1)
    have h5 : ∀ (a : ℂ) (v : lp (fun _ : ℕ => ℂ) 2), (a • (1 : lp (fun _ : ℕ => ℂ) 2 →L[ℂ]
        lp (fun _ : ℕ => ℂ) 2) - (c : ℂ) • coordProj ℕ k) v = a • v - (c : ℂ) • coordProj ℕ k v :=
      fun _ _ => rfl
    have h6 : (16 / 25 * (9 / 25) ^ k : ℂ) - c = ((16 / 25 * (9 / 25) ^ k - c : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h5, coordProj_apply, lp.single_apply_self, one_smul, ← sub_smul, h6, inner_smul_right,
      inner_self_eq_norm_sq_to_K, norm_single_one, RCLike.ofReal_one, one_pow, mul_one] at h4
    have h7 : 0 ≤ 16 / 25 * (9 / 25) ^ k - c := h4
    have h8 : (0 : ℝ) ≤ (9 / 25) ^ k := by positivity
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hc (show (9 / 25 : ℝ) < 1 by norm_num)
  exact absurd (key k) (not_le.2 hk)

end Diagonal

section Matrix

open Published.VonNeumann Published.VonNeumann.AmplificationSanity
open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

/-- A countable sum of vector functionals, applied to the diagonal entries of a matrix and averaged
over them, is a countable sum of vector functionals. -/
theorem exists_sum_entry_eq_tsum [NeZero n] {ξ : ℕ → H} (hξ : Summable fun k => ‖ξ k‖ ^ 2) :
    ∃ ζ : ℕ → lp (fun _ : Fin n => H) 2, Summable (fun k => ‖ζ k‖ ^ 2) ∧
      ∀ T : lp (fun _ : Fin n => H) 2 →L[ℂ] lp (fun _ : Fin n => H) 2,
        (n : ℂ)⁻¹ * ∑ i, ∑' k, inner ℂ (ξ k) (entry T i i (ξ k)) =
          ∑' k, inner ℂ (ζ k) (T (ζ k)) := by
  obtain ⟨e⟩ : Nonempty (ℕ ≃ Fin n × ℕ) := nonempty_equiv_of_countable
  obtain ⟨c, hc⟩ : ∃ c : ℂ, star c * c = (n : ℂ)⁻¹ := ⟨((√n)⁻¹ : ℝ), by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_inv, Complex.ofReal_natCast]⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Fin n × ℕ → lp (fun _ : Fin n => H) 2, ∀ p,
    ζ p = c • lp.single (E := fun _ : Fin n => H) 2 p.1 (ξ p.2) := ⟨_, fun _ => rfl⟩
  have h1 : Summable fun p : Fin n × ℕ => ‖c‖ ^ 2 * ‖ξ p.2‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ => by positivity).2 ⟨fun _ => hξ.mul_left _, Summable.of_finite⟩
  have h2 : Summable fun p => ‖ζ p‖ ^ 2 := h1.congr fun p => by
    rw [hζ, norm_smul, lp.norm_single (by simp), mul_pow]
  have h3 : ∀ T p, inner ℂ (ζ p) (T (ζ p)) =
      (n : ℂ)⁻¹ * inner ℂ (ξ p.2) (entry T p.1 p.1 (ξ p.2)) := fun T p => by
    rw [← hc, hζ, map_smul, inner_smul_left, inner_smul_right, lp.inner_single_left, entry_apply,
      ← mul_assoc]
    rfl
  have h4 : ∀ T : lp (fun _ : Fin n => H) 2 →L[ℂ] lp (fun _ : Fin n => H) 2,
      Summable fun p => inner ℂ (ζ p) (T (ζ p)) := fun T => by
    refine Summable.of_norm_bounded (g := fun p => ‖T‖ * ‖ζ p‖ ^ 2) (h2.mul_left ‖T‖) fun p => ?_
    refine (norm_inner_le_norm (𝕜 := ℂ) (ζ p) (T (ζ p))).trans ?_
    rw [pow_two, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
  refine ⟨fun k => ζ (e k), (e.summable_iff (f := fun p => ‖ζ p‖ ^ 2)).2 h2, fun T => ?_⟩
  rw [e.tsum_eq fun p => inner ℂ (ζ p) (T (ζ p)), (h4 T).tsum_prod, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [tsum_congr fun k => h3 T (i, k), tsum_mul_left]

/-- Components are additive. -/
theorem sum_component (f : Fin n → lp (fun _ : Fin n => H) 2) (a : Fin n) :
    (∑ i, f i) a = ∑ i, f i a :=
  map_sum (lp.evalCLM ℂ (fun _ : Fin n => H) 2 a) f Finset.univ

/-- The diagonal matrix that repeats the sum of the diagonal entries of `T` is a sum of conjugates
of `T`. -/
theorem diagonal_sum_entry (T : lp (fun _ : Fin n => H) 2 →L[ℂ] lp (fun _ : Fin n => H) 2) :
    diagonal (Fin n) (∑ i, entry T i i) = ∑ i, ∑ k, matrixUnit k i * T * matrixUnit i k := by
  ext v a
  rw [diagonal_apply, sum_apply, sum_apply, sum_component]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_apply, sum_component, Finset.sum_eq_single a]
  · simp [entry_apply]
  · intro k _ hk
    simp [hk.symm]
  · simp

/-- The projections onto the components add up to the identity. -/
theorem sum_matrixUnit : ∑ i, (matrixUnit i i : lp (fun _ : Fin n => H) 2 →L[ℂ] _) = 1 := by
  ext v a
  rw [sum_apply, sum_component, Finset.sum_eq_single a]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · simp

variable [CompleteSpace H]

/-- A positive operator is at most `n` times the sum of its `n` diagonal blocks. -/
theorem le_card_smul_sum {ι : Type*} [Fintype ι] {e : ι → H →L[ℂ] H} (he : ∑ i, e i = 1)
    {x : H →L[ℂ] H} (hx : 0 ≤ x) : x ≤ (Fintype.card ι : ℂ) • ∑ i, star (e i) * x * e i := by
  have h1 : 0 ≤ ∑ i, ∑ j, star (e i - e j) * x * (e i - e j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => star_left_conjugate_nonneg hx _
  have h2 : ∑ i, ∑ j, star (e i - e j) * x * (e i - e j) =
      (2 : ℂ) • ((Fintype.card ι : ℂ) • ∑ i, star (e i) * x * e i - x) := by
    simp only [star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
      ← Finset.mul_sum, ← Finset.sum_mul, he, ← star_sum, star_one, mul_one, one_mul,
      Finset.card_univ, ← Finset.smul_sum, Nat.cast_smul_eq_nsmul, ofNat_smul_eq_nsmul]
    rw [two_nsmul]
    abel
  rw [h2, ContinuousLinearMap.nonneg_iff_isPositive] at h1
  have h3 := h1.smul_of_nonneg (show (0 : ℂ) ≤ 2⁻¹ by simp)
  rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h3

/-- The order of operators is compatible with multiplication by nonnegative scalars. -/
theorem smul_le_smul_of_le {c : ℂ} (hc : 0 ≤ c) {x y : H →L[ℂ] H} (h : x ≤ y) : c • x ≤ c • y := by
  rw [← sub_nonneg, ← smul_sub, ContinuousLinearMap.nonneg_iff_isPositive]
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).1 (sub_nonneg.2 h)).smul_of_nonneg hc

/-- The adjoint of a matrix unit is the transposed matrix unit. -/
theorem star_matrixUnit (i j : Fin n) :
    star (matrixUnit i j : lp (fun _ : Fin n => H) 2 →L[ℂ] _) = matrixUnit j i :=
  ext_entry fun k l => by
    rw [entry_star, entry_matrixUnit, entry_matrixUnit]
    by_cases h : l = i ∧ k = j
    · rw [if_pos h, if_pos h.symm, star_one]
    · rw [if_neg h, if_neg fun h' => h h'.symm, star_zero]

/-- The inequality of Pimsner and Popa for matrices. -/
theorem le_smul_diagonal {T : lp (fun _ : Fin n => H) 2 →L[ℂ] lp (fun _ : Fin n => H) 2}
    (hT : 0 ≤ T) : T ≤ (n : ℂ) • diagonal (Fin n) (∑ i, entry T i i) := by
  have h1 := le_card_smul_sum (sum_matrixUnit (H := H) (n := n)) hT
  rw [Fintype.card_fin] at h1
  refine h1.trans (smul_le_smul_of_le (Nat.cast_nonneg n) ?_)
  rw [diagonal_sum_entry]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : ∀ k, 0 ≤ matrixUnit k i * T * matrixUnit i k := fun k => by
    rw [← star_matrixUnit]
    exact star_left_conjugate_nonneg hT _
  rw [star_matrixUnit]
  exact Finset.single_le_sum (fun k _ => h2 k) (Finset.mem_univ i)

variable {N : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- The mean of the traces of the diagonal entries is a trace of the `n × n` matrices over `N`. -/
theorem isTrace_matrixAlgebra [NeZero n] (hτ : N.IsTrace τ) :
    (matrixAlgebra (Fin n) N).IsTrace fun T => (n : ℂ)⁻¹ * ∑ i, τ (entry T i i) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hs : ∀ S ∈ matrixAlgebra (Fin n) N, ∀ T ∈ matrixAlgebra (Fin n) N, ∀ i,
      τ (entry (S * T) i i) = ∑ j, τ (entry S i j * entry T j i) := fun S hS T hT i => by
    rw [entry_mul, hτ.map_sum _ _ fun j _ => mul_mem (hS i j) (hT j i)]
  refine ⟨?_, ?_, fun S hS T hT => ?_, fun T hT h => ?_⟩
  · obtain ⟨⟨ξ, hξ, hval⟩, -⟩ := hτ
    obtain ⟨ζ, hζ, h⟩ := exists_sum_entry_eq_tsum (n := n) hξ
    exact ⟨ζ, hζ, fun T hT => (congrArg _ (Finset.sum_congr rfl fun i _ => hval _ (hT i i))).trans
      (h T)⟩
  · change (n : ℂ)⁻¹ * ∑ i : Fin n, τ (entry (diagonal (Fin n) 1) i i) = 1
    simp [entry_diagonal, hτ.map_one, hn]
  · beta_reduce
    simp only [hs S hS T hT, hs T hT S hS]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      hτ.mul_comm (hS i j) (hT j i))
  · have h0 : ∀ i j, 0 ≤ τ (entry (star T) i j * entry T j i) := fun i j => by
      rw [entry_star]
      exact hτ.star_mul_self_nonneg (hT j i)
    have h1 := (mul_eq_zero.1 h).resolve_left (inv_ne_zero hn)
    rw [Finset.sum_congr rfl fun i _ => hs (star T) (star_mem hT) T hT i] at h1
    refine ext_entry fun i j => ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => h0 i j).1 h1 j (Finset.mem_univ j)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 j i).1 h2 i (Finset.mem_univ i)
    rw [entry_star] at h3
    rw [hτ.eq_zero_of_star_mul_self (hT i j) h3]
    ext v
    simp [entry_apply]

/-- **The diagonal embedding.** The homomorphism `x ↦ x ⊕ ⋯ ⊕ x` of `N` into the `n × n` matrices
over `N` has finite index. -/
theorem exists_isFiniteIndexHom_diagonal [NeZero n] (hτ : N.IsTrace τ) :
    ∃ θ : N.toStarSubalgebra →⋆ₙₐ[ℂ] (matrixAlgebra (Fin n) N).toStarSubalgebra,
      (∀ a, (θ a : lp (fun _ : Fin n => H) 2 →L[ℂ] lp (fun _ : Fin n => H) 2) =
        diagonal (Fin n) (a : H →L[ℂ] H)) ∧
      IsFiniteIndexHom (fun T => (n : ℂ)⁻¹ * ∑ i, τ (entry T i i)) θ := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hmem : ∀ a : N.toStarSubalgebra,
      diagonalHom (H := H) (Fin n) a ∈ (matrixAlgebra (Fin n) N).toStarSubalgebra := fun a =>
    amplification_le_matrixAlgebra N ⟨a, a.2, rfl⟩
  refine ⟨(((diagonalHom (Fin n)).comp N.toStarSubalgebra.subtype).codRestrict _
    hmem).toNonUnitalStarAlgHom, fun _ => rfl, isTrace_matrixAlgebra hτ,
    fun T => diagonal (Fin n) ((n : ℂ)⁻¹ • ∑ i, entry T i i), ((n : ℝ) * n)⁻¹,
    fun T hT _ => ⟨?_, ?_⟩, ?_, fun T _ _ hT => ?_⟩
  · exact ⟨⟨_, N.smul_mem _ (sum_mem fun i _ => hT i i)⟩, rfl⟩
  · intro a
    change (n : ℂ)⁻¹ * ∑ i, τ (entry (diagonal (Fin n) ((n : ℂ)⁻¹ • ∑ i, entry T i i) *
      diagonal (Fin n) (a : H →L[ℂ] H)) i i) =
        (n : ℂ)⁻¹ * ∑ i, τ (entry (T * diagonal (Fin n) (a : H →L[ℂ] H)) i i)
    simp only [entry_mul_diagonal, entry_diagonal, if_true]
    have h1 : ∀ i ∈ Finset.univ, entry T i i * (a : H →L[ℂ] H) ∈ N := fun i _ =>
      mul_mem (hT i i) a.2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_mul_assoc, Finset.sum_mul,
      hτ.map_smul _ (sum_mem h1), hτ.map_sum _ _ h1, nsmul_eq_mul, mul_inv_cancel_left₀ hn]
  · have := NeZero.pos n
    positivity
  · have h := smul_le_smul_of_le (show (0 : ℂ) ≤ (((n : ℝ) * n)⁻¹ : ℝ) by
      rw [Complex.zero_le_real]; positivity) (le_smul_diagonal hT)
    have h1 : ((((n : ℝ) * n)⁻¹ : ℝ) : ℂ) * n = (n : ℂ)⁻¹ := by
      push_cast
      field_simp
    rw [smul_smul, h1] at h
    exact h

/-- **A homomorphism that is not unital.** The homomorphism of `N` into the `n × n` matrices over
`N` that puts `x` at the first place of the diagonal has finite index. -/
theorem exists_isFiniteIndexHom_single [NeZero n] (hτ : N.IsTrace τ) :
    ∃ θ : N.toStarSubalgebra →⋆ₙₐ[ℂ] (matrixAlgebra (Fin n) N).toStarSubalgebra,
      (∀ a, (θ a : lp (fun _ : Fin n => H) 2 →L[ℂ] lp (fun _ : Fin n => H) 2) =
        diagonal (Fin n) (a : H →L[ℂ] H) * matrixUnit 0 0) ∧
      IsFiniteIndexHom (fun T => (n : ℂ)⁻¹ * ∑ i, τ (entry T i i)) θ := by
  obtain ⟨e, he⟩ : ∃ e : lp (fun _ : Fin n => H) 2 →L[ℂ] lp (fun _ : Fin n => H) 2,
    e = matrixUnit 0 0 := ⟨_, rfl⟩
  have hee : e * e = e := by
    ext v i
    simp [he]
  have hstar : star e = e := he ▸ star_matrixUnit 0 0
  have hcomm : ∀ x : H →L[ℂ] H, diagonal (Fin n) x * e = e * diagonal (Fin n) x := fun x => by
    ext v i
    simp [he, diagonal_single]
  have hmem : ∀ a : N.toStarSubalgebra, diagonal (Fin n) (a : H →L[ℂ] H) * e ∈
      matrixAlgebra (Fin n) N := fun a => he ▸
    mul_mem (amplification_le_matrixAlgebra N ⟨a, a.2, rfl⟩) (matrixUnit_mem_matrixAlgebra N 0 0)
  have hmul : ∀ x y : H →L[ℂ] H, diagonal (Fin n) (x * y) * e =
      diagonal (Fin n) x * e * (diagonal (Fin n) y * e) := fun x y => by
    rw [hcomm y, mul_assoc, ← mul_assoc e, hee, ← hcomm, ← mul_assoc]
    rfl
  let θ : N.toStarSubalgebra →⋆ₙₐ[ℂ] (matrixAlgebra (Fin n) N).toStarSubalgebra :=
    { toFun := fun a => ⟨_, hmem a⟩
      map_smul' := fun c a => Subtype.ext (smul_mul_assoc c (diagonal (Fin n) (a : H →L[ℂ] H)) e)
      map_zero' := Subtype.ext (zero_mul e)
      map_add' := fun a b => Subtype.ext
        (add_mul (diagonal (Fin n) (a : H →L[ℂ] H)) (diagonal (Fin n) (b : H →L[ℂ] H)) e)
      map_mul' := fun a b => Subtype.ext (hmul a b)
      map_star' := fun a => Subtype.ext (by
        change diagonal (Fin n) (star (a : H →L[ℂ] H)) * e =
          star (diagonal (Fin n) (a : H →L[ℂ] H) * e)
        rw [star_mul, hstar, star_diagonal, hcomm]) }
  refine ⟨θ, fun _ => he ▸ rfl, isFiniteIndexHom_of_forall_exists (isTrace_matrixAlgebra hτ)
    fun T hT hT1 => ⟨⟨entry T 0 0, hT 0 0⟩, ?_⟩⟩
  have h1 : e * T * e = T := hT1
  refine h1.symm.trans ?_
  change e * T * e = diagonal (Fin n) (entry T 0 0) * e
  ext v i
  simp [he, entry_apply, diagonal_single]

end Matrix

section Group

open GroupVonNeumann
open scoped InnerProductSpace

variable {G : Type*} [Group G]

/-- If a finite group `F` maps into `G` so that only `1` goes into `Λ`, then a constant in the
inequality of Pimsner and Popa for `L(Λ) ⊆ L(G)` is at most `1 / |F|`. -/
theorem mul_card_le_one (Λ : Subgroup G) {F : Type*} [Group F] [Fintype F] (ρ : F →* G)
    (hρ : ∀ f, ρ f ∈ Λ → f = 1) {c : ℝ} (hc : ∀ x ∈ groupVN (⊤ : Subgroup G), 0 ≤ x →
      (c : ℂ) • x ≤ VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace x) :
    c * Fintype.card F ≤ 1 := by
  classical
  have hE := (isTrace_groupVN (⊤ : Subgroup G)).isExpectation_traceExpectation
    (groupVN_mono (le_top : Λ ≤ ⊤))
  set n := Fintype.card F
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  set y : GroupL2 G →L[ℂ] GroupL2 G := ∑ f, leftRegular G (ρ f) with hy
  have hL : ∀ g : G, leftRegular G g ∈ groupVN (⊤ : Subgroup G) := fun g =>
    leftRegular_mem_groupVN (Subgroup.mem_top g)
  have hyM : y ∈ groupVN (⊤ : Subgroup G) := sum_mem fun f _ => hL _
  have hmul : ∀ f, leftRegular G (ρ f) * y = y := fun f => by
    rw [hy, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft f) _ _ fun e => by
      rw [Equiv.coe_mulLeft, map_mul, leftRegular_mul]
  have hstar : star y = y := by
    rw [hy, star_sum]
    exact Fintype.sum_equiv (Equiv.inv F) _ _ fun e => by
      rw [Equiv.inv_apply, map_inv, star_leftRegular]
  have hyy : star y * y = (n : ℂ) • y := by
    rw [hstar]
    nth_rewrite 1 [hy]
    rw [Finset.sum_mul, Finset.sum_congr rfl fun f _ => hmul f, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ]
  have hEy : VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace y = 1 := by
    rw [hy, hE.map_sum _ fun f _ => hL _, Finset.sum_eq_single 1]
    · rw [map_one, leftRegular_one, hE.map_one]
    · exact fun f _ hf => traceExpectation_leftRegular_of_notMem Λ fun h => hf (hρ f h)
    · exact fun h => absurd (Finset.mem_univ _) h
  have h := hc (star y * y) (mul_mem (star_mem hyM) hyM) (star_mul_self_nonneg y)
  rw [hyy, hE.map_smul _ hyM, hEy] at h
  -- a vector fixed by the image of `F`
  set v : GroupL2 G := y (delta 1) with hv
  have hyv : y v = (n : ℂ) • v := by
    have h1 := congrArg (fun T : GroupL2 G →L[ℂ] GroupL2 G => T (delta 1)) hyy
    rw [hstar] at h1
    exact h1
  have hv0 : v ≠ 0 := fun h0 => by
    have h1 := (isTrace_groupVN (⊤ : Subgroup G)).traceExpectation_trace
      (groupVN_mono (le_top : Λ ≤ ⊤)) hyM
    rw [hEy, groupTrace_one, groupTrace_eq, ← hv, h0] at h1
    exact one_ne_zero h1
  have h2 := ((ContinuousLinearMap.le_def _ _).1 h).re_inner_nonneg_right v
  have h3 : (((n : ℂ) • (1 : GroupL2 G →L[ℂ] GroupL2 G) - (c : ℂ) • (n : ℂ) • y) v) =
      ((n * (1 - c * n) : ℝ) : ℂ) • v := by
    change (n : ℂ) • v - (c : ℂ) • (n : ℂ) • y v = _
    rw [hyv, smul_smul, smul_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  rw [h3, inner_smul_right, inner_self_eq_norm_sq_to_K] at h2
  have h4 : 0 ≤ (n * (1 - c * n)) * ‖v‖ ^ 2 := by
    have h5 : (((n * (1 - c * n) : ℝ) : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2) =
        ((n * (1 - c * n) * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have h6 := h2
    erw [h5] at h6
    exact h6
  have h7 : 0 < ‖v‖ ^ 2 := by positivity
  have h8 : 0 ≤ n * (1 - c * n) := nonneg_of_mul_nonneg_left h4 h7
  have h9 : 0 ≤ 1 - c * n := nonneg_of_mul_nonneg_right h8 hn0
  linarith

/-- **A subfactor of infinite index.** The von Neumann algebra of the stabiliser of a point in the
group of permutations of the natural numbers is a factor of type II₁, and its inclusion in the von
Neumann algebra of the whole group, which is also a factor of type II₁, does not have finite
index. -/
theorem not_isFiniteIndexHom_stabilizer :
    ¬ IsFiniteIndexHom groupTrace (StarSubalgebra.inclusion (groupVN_mono (le_top :
      MulAction.stabilizer (Equiv.Perm ℕ) 0 ≤ ⊤))).toNonUnitalStarAlgHom := by
  intro h
  obtain ⟨hτ, E, c, hE, hc, hle⟩ := (isFiniteIndexHom_inclusion_iff _).1 h
  obtain ⟨n, hn⟩ := exists_nat_gt c⁻¹
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Multiplicative (ZMod (n + 1)) →* Equiv.Perm ℕ,
      ∀ f, ρ f ∈ MulAction.stabilizer (Equiv.Perm ℕ) 0 → f = 1 := by
    let e : Multiplicative (ZMod (n + 1)) ≃ {i // i < n + 1} := Fin.equivSubtype
    refine ⟨(Equiv.Perm.extendDomainHom e).comp (MulAction.toPermHom _ _), fun f hf => ?_⟩
    have h : (MulAction.toPerm f).extendDomain e (e 1 : ℕ) = (e 1 : ℕ) := hf
    rw [Equiv.Perm.extendDomain_apply_image] at h
    have h1 := e.injective (Subtype.ext h)
    rwa [MulAction.toPerm_apply, smul_eq_mul, mul_one] at h1
  have h1 := mul_card_le_one (MulAction.stabilizer (Equiv.Perm ℕ) 0) ρ hρ (c := c)
    fun x hx hx0 => (hle x hx hx0).trans_eq (hτ.eq_traceExpectation hE.isExpectation
      (fun y hy => hE.map_eq hy) hx)
  rw [Fintype.card_multiplicative, ZMod.card] at h1
  push_cast at h1
  have h2 : 1 < c * n := by rwa [inv_lt_iff_one_lt_mul₀' hc] at hn
  linarith

end Group

end Published.Subfactor.FiniteIndexHomSanity
