import Canon.Lemmas.Links2.GNS.CStarAlgebra
import Canon.Published2.LimitTrace
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tests for tracial states on an inductive limit

* The tracial states form a convex set.
* On the C*-algebra that is the limit, the compatible families are exactly the restrictions of the
  tracial states.
* The limit of the algebras of `2 ^ n × 2 ^ n` matrices has exactly one tracial state, and it is
  extreme.
* On the limit of the diagonal `2 × 2` matrices and of all `2 × 2` matrices the normalised trace is
  an extreme tracial state, although its restriction to the diagonal matrices is not extreme.
* On the constant sequence `ℂ × ℂ` the tracial states are the weights `(r, 1 - r)` with
  `0 ≤ r ≤ 1`, and the extreme ones are the two coordinates.
-/

namespace Published2.LimitTrace.Sanity

open scoped ComplexOrder DirectSum

section General

variable {A : ℕ → Type*} [∀ n, Ring (A n)] [∀ n, StarRing (A n)] [∀ n, Algebra ℂ (A n)]

/-- The tracial states form a convex set. -/
theorem convex_setOf_isTracialState (ι : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) :
    Convex ℝ {τ : ∀ n, A n →ₗ[ℂ] ℂ | IsTracialState ι τ} := fun τ hτ σ hσ s t hs ht h => by
  refine ⟨fun n a => ?_, fun n => ?_, fun n a b => ?_, fun n a => ?_⟩
  · exact add_nonneg (smul_nonneg hs (hτ.nonneg n a)) (smul_nonneg ht (hσ.nonneg n a))
  · simp [hτ.map_one, hσ.map_one, ← Complex.ofReal_add, h]
  · simp [hτ.map_mul_comm n a b, hσ.map_mul_comm n a b]
  · simp [hτ.map_next, hσ.map_next]

end General

/-! ### The C*-algebra that is the limit -/

section Limit

variable {A : ℕ → Type*} [∀ n, CStarAlgebra (A n)] {B : Type*} [CStarAlgebra B]
  {ι : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)} {τ : ∀ n, A n →ₗ[ℂ] ℂ} {j : ∀ n, A n →⋆ₐ[ℂ] B}

/-- A tracial state on a C*-algebra is bounded by the norm. -/
theorem norm_tracialState_le (σ : TracialState B) (b : B) : ‖σ b‖ ≤ ‖b‖ := by
  have h : σ b = inner ℂ (σ.toL2 1) (σ.leftMul b (σ.toL2 1)) := by simp
  have h1 : ‖σ.toL2 1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.ofReal_inj, σ.norm_toL2_sq]
    simp [σ.map_one]
  calc ‖σ b‖ ≤ ‖σ.toL2 1‖ * ‖σ.leftMul b (σ.toL2 1)‖ := h ▸ norm_inner_le_norm _ _
    _ ≤ ‖σ.toL2 1‖ * (‖σ.leftMul b‖ * ‖σ.toL2 1‖) := by gcongr; exact (σ.leftMul b).le_opNorm _
    _ = ‖σ.leftMul b‖ := by rw [h1, one_mul, mul_one]
    _ ≤ ‖b‖ := NonUnitalStarAlgHom.norm_apply_le σ.leftMul b

theorem continuous_tracialState (σ : TracialState B) : Continuous σ :=
  AddMonoidHomClass.continuous_of_bound σ.toLinearMap 1 fun b => by
    rw [one_mul]
    exact norm_tracialState_le σ b

/-- A tracial state on the limit restricts to a compatible family. -/
theorem isTracialState_restrict (hι : ∀ n a, j (n + 1) (ι n a) = j n a) (σ : TracialState B) :
    IsTracialState ι fun n => σ.toLinearMap ∘ₗ (j n).toLinearMap where
  nonneg n a := by simpa [map_star] using σ.nonneg (j n a)
  map_one n := by simpa using σ.map_one
  map_mul_comm n a b := by simpa using σ.map_mul_comm (j n a) (j n b)
  map_next n a := by simp [hι]

/-- Every functional of the family is a tracial state. -/
theorem exists_tracialState (hτ : IsTracialState ι τ) (n : ℕ) :
    ∃ σ : TracialState (A n), σ.toLinearMap = τ n :=
  ⟨⟨.ofCStarAlgebra (τ n) (hτ.nonneg n), hτ.map_one n, hτ.map_mul_comm n⟩, rfl⟩

/-- An element of a stage has an image in every later stage. -/
theorem exists_later (hτ : IsTracialState ι τ) (hι : ∀ n a, j (n + 1) (ι n a) = j n a) {m n : ℕ}
    (h : m ≤ n) (a : A m) : ∃ b, j m a = j n b ∧ τ m a = τ n b := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨a, rfl, rfl⟩
  | succ n _ ih =>
    obtain ⟨b, h1, h2⟩ := ih
    exact ⟨ι n b, h1.trans (hι n b).symm, h2.trans (hτ.map_next n b).symm⟩

/-- A compatible family extends in exactly one way to the C*-algebra `B` that is the limit: the
algebras of the sequence embed isometrically in `B`, and the union of their images is dense. -/
theorem existsUnique_tracialState (hτ : IsTracialState ι τ)
    (hι : ∀ n a, j (n + 1) (ι n a) = j n a) (hj : ∀ n a, ‖j n a‖ = ‖a‖)
    (hd : Dense {b | ∃ n a, j n a = b}) : ∃! σ : TracialState B, ∀ n a, σ (j n a) = τ n a := by
  let e : (⨁ n, A n) →ₗ[ℂ] B := DirectSum.toModule ℂ ℕ B fun n => (j n).toLinearMap
  let f : (⨁ n, A n) →ₗ[ℂ] ℂ := DirectSum.toModule ℂ ℕ ℂ τ
  have he : ∀ n a, e (DirectSum.lof ℂ ℕ A n a) = j n a := fun n a => DirectSum.toModule_lof ..
  have hf : ∀ n a, f (DirectSum.lof ℂ ℕ A n a) = τ n a := fun n a => DirectSum.toModule_lof ..
  have hx : ∀ x, ∃ n, ∀ m ≥ n, ∃ a, e x = j m a ∧ f x = τ m a := fun x => by
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, fun m _ => ⟨0, by simp, by simp⟩⟩
    | of n a =>
      refine ⟨n, fun m hm => ?_⟩
      obtain ⟨b, h1, h2⟩ := exists_later hτ hι hm a
      exact ⟨b, (he n a).trans h1, (hf n a).trans h2⟩
    | add x y hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨n', hn'⟩ := hy
      refine ⟨max n n', fun m hm => ?_⟩
      obtain ⟨a, h1, h2⟩ := hn m (le_of_max_le_left hm)
      obtain ⟨b, h3, h4⟩ := hn' m (le_of_max_le_right hm)
      exact ⟨a + b, by rw [map_add, map_add, h1, h3], by rw [map_add, map_add, h2, h4]⟩
  have hbound : ∀ x, ‖f x‖ ≤ 1 * ‖e x‖ := fun x => by
    obtain ⟨n, hn⟩ := hx x
    obtain ⟨a, h1, h2⟩ := hn n le_rfl
    obtain ⟨σ, hσ⟩ := exists_tracialState hτ n
    rw [one_mul, h1, h2, hj, ← hσ]
    exact norm_tracialState_le σ a
  have hdense : DenseRange e := hd.mono <| by
    rintro b ⟨n, a, rfl⟩
    exact ⟨_, he n a⟩
  let φ : B →L[ℂ] ℂ := f.extendOfNorm e
  have hφ : ∀ n a, φ (j n a) = τ n a := fun n a => by
    rw [← he, ← hf]
    exact LinearMap.extendOfNorm_eq hdense ⟨1, hbound⟩ _
  refine ⟨⟨.ofCStarAlgebra φ.toLinearMap fun b => ?_, ?_, fun a b => ?_⟩, hφ, fun σ hσ => ?_⟩
  · refine hdense.induction_on b (isClosed_le continuous_const (by fun_prop)) fun x => ?_
    obtain ⟨n, hn⟩ := hx x
    obtain ⟨a, h, -⟩ := hn n le_rfl
    simpa [h, ← map_star, ← map_mul, hφ] using hτ.nonneg n a
  · rw [← map_one (j 0)]
    exact (hφ 0 1).trans (hτ.map_one 0)
  · refine hdense.induction_on₂ (p := fun a b => φ (a * b) = φ (b * a))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y => ?_) a b
    obtain ⟨n, hn⟩ := hx x
    obtain ⟨n', hn'⟩ := hx y
    obtain ⟨a, h, -⟩ := hn _ (le_max_left n n')
    obtain ⟨b, h', -⟩ := hn' _ (le_max_right n n')
    rw [h, h', ← map_mul, ← map_mul, hφ, hφ, hτ.map_mul_comm]
  · have : σ.toLinearMap = φ.toLinearMap := LinearMap.ext fun b => by
      refine hdense.induction_on b
        (isClosed_eq (continuous_tracialState σ) φ.continuous) fun x => ?_
      obtain ⟨n, hn⟩ := hx x
      obtain ⟨a, h, -⟩ := hn n le_rfl
      rw [h]
      exact (hσ n a).trans (hφ n a).symm
    obtain ⟨⟨_, _, _⟩, _, _⟩ := σ
    congr

end Limit

/-! ### Matrices -/

section Matrix

open Matrix
open scoped Kronecker

/-- The only normalised trace on the `m × m` matrices. -/
theorem eq_trace_div {m : Type*} [Fintype m] [DecidableEq m] {f : Matrix m m ℂ →ₗ[ℂ] ℂ}
    (h1 : f 1 = 1) (hf : ∀ a b, f (a * b) = f (b * a)) (a : Matrix m m ℂ) :
    f a = (Fintype.card m : ℂ)⁻¹ * a.trace := by
  obtain _ | ⟨⟨k⟩⟩ := isEmpty_or_nonempty m
  · simp [Subsingleton.elim (1 : Matrix m m ℂ) 0] at h1
  obtain ⟨c, h⟩ : ∃ c, ∀ i j, f (single i j 1) = if i = j then c else 0 := by
    refine ⟨f (single k k 1), fun i j => ?_⟩
    have := hf (single i k 1) (single k j 1)
    by_cases hij : i = j
    · subst hij
      simpa using this
    · simpa [hij, Ne.symm hij] using this
  have ha (a : Matrix m m ℂ) : f a = a.trace * c := by
    have h' (i j : m) (x : ℂ) : f (single i j x) = if i = j then x * c else 0 := by
      rw [← mul_ite_zero, ← h, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [matrix_eq_sum_single a]
    simp [h', Matrix.trace, Finset.sum_mul]
  have hc := ha 1
  rw [h1, trace_one] at hc
  rw [ha, eq_inv_of_mul_eq_one_right hc.symm, mul_comm]

/-- The `2 ^ n × 2 ^ n` matrices, with the words of length `n` as indices. -/
abbrev M (n : ℕ) := Matrix (Fin n → Bool) (Fin n → Bool) ℂ

/-- The embedding `a ↦ 1 ⊗ a` of the `2 ^ n × 2 ^ n` matrices in the `2 ^ (n + 1) × 2 ^ (n + 1)`
matrices. -/
noncomputable def next (n : ℕ) : M n →⋆ₐ[ℂ] M (n + 1) where
  toFun a := reindex (Fin.consEquiv fun _ => Bool) (Fin.consEquiv fun _ => Bool)
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ a)
  map_one' := by simp
  map_mul' a b := by simp [← mul_kronecker_mul]
  map_zero' := by simp
  map_add' a b := by simp [kronecker_add, submatrix_add]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one, kronecker_smul, submatrix_smul]
  map_star' a := by simp [star_eq_conjTranspose, conjTranspose_kronecker]

theorem trace_next (n : ℕ) (a : M n) : (next n a).trace = 2 * a.trace := by
  have := trace_kronecker (1 : Matrix Bool Bool ℂ) a
  rw [trace_one, Fintype.card_bool] at this
  rw [← Nat.cast_two, ← this]
  exact (Fin.consEquiv fun _ => Bool).symm.sum_comp fun i => ((1 : Matrix Bool Bool ℂ) ⊗ₖ a) i i

/-- The sequence of the algebras of `2 ^ n × 2 ^ n` matrices has exactly one tracial state on its
limit, the normalised trace. -/
theorem isTracialState_next_iff {τ : ∀ n, M n →ₗ[ℂ] ℂ} :
    IsTracialState next τ ↔ ∀ n a, τ n a = (2 ^ n)⁻¹ * a.trace := by
  refine ⟨fun h n a => by simpa using eq_trace_div (h.map_one n) (h.map_mul_comm n) a, fun h => ?_⟩
  refine ⟨fun n a => ?_, fun n => ?_, fun n a b => ?_, fun n a => ?_⟩
  · rw [h]
    exact mul_nonneg (by positivity) (posSemidef_conjTranspose_mul_self a).trace_nonneg
  · simp [h]
  · rw [h, h, trace_mul_comm]
  · rw [h, h, trace_next, pow_succ]
    field_simp

/-- This tracial state is extreme. -/
theorem isExtremeTracialState_next {τ : ∀ n, M n →ₗ[ℂ] ℂ} (h : IsTracialState next τ) :
    IsExtremeTracialState next τ := by
  refine mem_extremePoints_iff_left.2 ⟨h, fun σ hσ _ _ _ => ?_⟩
  ext n : 1
  exact LinearMap.ext fun a => by
    rw [isTracialState_next_iff.1 h, isTracialState_next_iff.1 hσ]

/-- The diagonal `2 × 2` matrices. -/
def diag : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {a | a 0 1 = 0 ∧ a 1 0 = 0}
  mul_mem' := by simp +contextual [Matrix.mul_apply]
  add_mem' := by simp +contextual
  algebraMap_mem' r := by simp [algebraMap_matrix_apply]
  star_mem' := by simp +contextual [star_eq_conjTranspose]

/-- The diagonal `2 × 2` matrices, and then at every further stage all `2 × 2` matrices. -/
def stage : ℕ → StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)
  | 0 => diag
  | _ + 1 => ⊤

/-- An extreme tracial state on the limit need not be extreme on the stages: on the limit of the
diagonal `2 × 2` matrices and of all `2 × 2` matrices the only tracial state is the normalised
trace, and on the diagonal matrices it is the average of the two entries. -/
theorem exists_isExtremeTracialState_stage : ∃ τ : ∀ n, stage n →ₗ[ℂ] ℂ,
    IsExtremeTracialState (fun n => StarSubalgebra.inclusion (le_top : stage n ≤ stage (n + 1))) τ ∧
      ∀ a : stage 0, τ 0 a = (a.1 0 0 + a.1 1 1) / 2 := by
  have h (σ : ∀ n, stage n →ₗ[ℂ] ℂ) : IsTracialState (fun n =>
      StarSubalgebra.inclusion (le_top : stage n ≤ stage (n + 1))) σ ↔
      ∀ n a, σ n a = 2⁻¹ * a.1.trace := by
    refine ⟨fun h => ?_, fun h => ⟨fun n a => ?_, fun n => ?_, fun n a b => ?_, fun n a => ?_⟩⟩
    · have h1 (n) (a : Matrix (Fin 2) (Fin 2) ℂ) : σ (n + 1) ⟨a, trivial⟩ = 2⁻¹ * a.trace := by
        let f : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
          { toFun a := σ (n + 1) ⟨a, trivial⟩
            map_add' a b := (σ (n + 1)).map_add ⟨a, trivial⟩ ⟨b, trivial⟩
            map_smul' r a := (σ (n + 1)).map_smul r ⟨a, trivial⟩ }
        exact (eq_trace_div (f := f) (h.map_one (n + 1))
          (fun a b => h.map_mul_comm (n + 1) ⟨a, trivial⟩ ⟨b, trivial⟩) a).trans (by simp)
      rintro (_ | n) a
      · exact (h.map_next 0 a).symm.trans (h1 0 a.1)
      · exact h1 n a.1
    · rw [h]
      exact mul_nonneg (by positivity) (posSemidef_conjTranspose_mul_self a.1).trace_nonneg
    · simp [h]
    · rw [h, h]
      exact congrArg _ (trace_mul_comm a.1 b.1)
    · rw [h, h]
      rfl
  let τ (n) : stage n →ₗ[ℂ] ℂ :=
    ((2⁻¹ : ℂ) • traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ (stage n).subtype.toLinearMap
  refine ⟨τ, mem_extremePoints_iff_left.2 ⟨(h τ).2 fun _ _ => rfl, fun σ hσ _ _ _ => ?_⟩,
    fun a => ?_⟩
  · ext n a
    exact (h σ).1 hσ n a
  · simp [τ, trace_fin_two]
    ring

end Matrix

/-! ### Two points -/

/-- On the constant sequence `ℂ × ℂ` the tracial states are the weights `(r, 1 - r)`. -/
theorem isTracialState_id_iff {τ : ℕ → ℂ × ℂ →ₗ[ℂ] ℂ} :
    IsTracialState (fun _ => StarAlgHom.id ℂ (ℂ × ℂ)) τ ↔
      ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ∀ n a, τ n a = r * a.1 + (1 - r) * a.2 := by
  constructor
  · intro h
    have h1 := h.nonneg 0 (1, 0)
    have h2 := h.nonneg 0 (0, 1)
    have h3 : τ 0 (1, 0) + τ 0 (0, 1) = 1 := by
      rw [← map_add]
      exact (congrArg (τ 0) (by simp [Prod.ext_iff])).trans (h.map_one 0)
    have h4 (n a) : τ n a = τ 0 a := by
      induction n with
      | zero => rfl
      | succ n ih => exact (h.map_next n a).trans ih
    simp only [Prod.star_def, Prod.mk_mul_mk, star_one, star_zero, mul_one, mul_zero] at h1 h2
    obtain ⟨r, hr⟩ : ∃ r : ℝ, τ 0 (1, 0) = r := ⟨_, Complex.eq_re_of_ofReal_le h1⟩
    rw [hr] at h1 h3
    rw [eq_sub_of_add_eq' h3] at h2
    refine ⟨r, by exact_mod_cast h1, ?_, fun n a => ?_⟩
    · exact_mod_cast sub_nonneg.1 h2
    · have : a = a.1 • (1, 0) + a.2 • (0, 1) := by simp
      rw [h4, this, map_add, map_smul, map_smul, hr, eq_sub_of_add_eq' h3]
      simp [mul_comm]
  · rintro ⟨r, h0, h1, h⟩
    refine ⟨fun n a => ?_, fun n => by simp [h], fun n a b => by simp [h, mul_comm],
      fun n a => by simp [h]⟩
    rw [h]
    refine add_nonneg (mul_nonneg ?_ (star_mul_self_nonneg a.1))
      (mul_nonneg ?_ (star_mul_self_nonneg a.2))
    · exact_mod_cast h0
    · exact_mod_cast sub_nonneg.2 h1

/-- The extreme tracial states on the constant sequence `ℂ × ℂ` are the two coordinates. -/
theorem isExtremeTracialState_id_iff {τ : ℕ → ℂ × ℂ →ₗ[ℂ] ℂ} :
    IsExtremeTracialState (fun _ => StarAlgHom.id ℂ (ℂ × ℂ)) τ ↔
      (∀ n a, τ n a = a.1) ∨ ∀ n a, τ n a = a.2 := by
  rw [IsExtremeTracialState, mem_extremePoints_iff_left]
  constructor
  · rintro ⟨h, hτ⟩
    obtain ⟨r, h0, h1, h⟩ := isTracialState_id_iff.1 h
    obtain rfl | h0 := h0.eq_or_lt
    · exact .inr fun n a => by simp [h]
    obtain rfl | h1 := h1.eq_or_lt
    · exact .inl fun n a => by simp [h]
    have := hτ (fun _ => .fst ℂ ℂ ℂ) (isTracialState_id_iff.2 ⟨1, by simp⟩) (fun _ => .snd ℂ ℂ ℂ)
      (isTracialState_id_iff.2 ⟨0, by simp⟩) ⟨r, 1 - r, h0, sub_pos.2 h1, by simp, ?_⟩
    · exact .inl fun n a => by rw [← this]; rfl
    · ext n : 1
      refine LinearMap.ext fun a => ?_
      simp [h]
  · intro h
    refine ⟨isTracialState_id_iff.2 ?_, fun σ₁ h₁ σ₂ h₂ ⟨s, t, hs, ht, _, hst⟩ => ?_⟩
    · obtain h | h := h
      exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
    · obtain ⟨r₁, h01, h11, h₁⟩ := isTracialState_id_iff.1 h₁
      obtain ⟨r₂, h02, h12, h₂⟩ := isTracialState_id_iff.1 h₂
      have hst' (a) :
          s * (r₁ * a.1 + (1 - r₁) * a.2) + t * (r₂ * a.1 + (1 - r₂) * a.2) = τ 0 a := by
        simp [← hst, h₁, h₂, mul_add]
      ext n : 1
      refine LinearMap.ext fun a => ?_
      obtain h | h := h
      · have := hst' (0, 1)
        simp only [h, mul_zero, zero_add, mul_one] at this
        norm_cast at this
        obtain rfl : r₁ = 1 := by nlinarith
        simp [h, h₁]
      · have := hst' (1, 0)
        simp only [h, mul_zero, add_zero, mul_one] at this
        norm_cast at this
        obtain rfl : r₁ = 0 := by nlinarith
        simp [h, h₁]

end Published2.LimitTrace.Sanity
