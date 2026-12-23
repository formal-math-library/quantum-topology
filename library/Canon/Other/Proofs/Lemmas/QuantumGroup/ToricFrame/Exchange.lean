import Canon.Other.Proofs.Lemmas.QuantumGroup.ToricFrame
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Exchanging a variable of a toric frame

Let `i` be an index and `pos`, `neg` two exponents with `i`-th component `-1` that pair equally with
every exponent without `i`-th component. Replacing the `i`-th variable by the sum `X` of their two
monomials gives again a toric frame: since `X` has degree `-1` in the `i`-th exponent the new
monomials are independent, and since `X * M (e i)` has degree `0` they have all fractions.
-/

namespace Canon.ToricFrame

open Matrix

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {k : Type*} [CommRing k] {v : kˣ}
  {F : Type*} [DivisionRing F] [Algebra k F]

/-- The data for exchanging a variable of a toric frame by a sum of two monomials. -/
structure Exchange (T : ToricFrame v F ι) where
  /-- The exchanged index. -/
  index : ι
  /-- The exponent of the first monomial. -/
  pos : ι → ℤ
  /-- The exponent of the second monomial. -/
  neg : ι → ℤ
  pos_index : pos index = -1
  neg_index : neg index = -1
  pos_ne_neg : pos ≠ neg
  pairing_pos : ∀ α : ι → ℤ, α index = 0 → T.pairing α pos = T.pairing α neg

namespace Exchange

variable {T : ToricFrame v F ι} (E : T.Exchange)

/-- The sum of the two monomials of the exchange relation at `i`. -/
def sum : F :=
  T.M E.pos + T.M E.neg

/-- The linear map of exponents that fixes the vectors without `i`-th component and sends the `i`-th
unit vector to the exponent of the second monomial of the exchange relation. -/
def map (γ : ι → ℤ) : ι → ℤ :=
  γ + γ E.index • (E.neg - Pi.single E.index 1)

lemma map_apply_self (γ : ι → ℤ) : E.map γ E.index = -γ E.index := by
  simp [map, E.neg_index]
  ring

lemma map_of_eq_zero {γ : ι → ℤ} (h : γ E.index = 0) : E.map γ = γ := by
  simp [map, h]

lemma map_single : E.map (Pi.single E.index 1) = E.neg := by
  simp [map]

/-- The quasi-commutation matrix of the exchanged frame. -/
def matrix : Matrix ι ι ℤ :=
  (1 + vecMulVec (E.neg - Pi.single E.index 1) (Pi.single E.index 1))ᵀ * T.Λ *
    (1 + vecMulVec (E.neg - Pi.single E.index 1) (Pi.single E.index 1))

lemma matrixMap_mulVec (γ : ι → ℤ) :
    (1 + vecMulVec (E.neg - Pi.single E.index 1) (Pi.single E.index 1)) *ᵥ γ =
      E.map γ := by
  ext j
  simp [map, add_mulVec, vecMulVec_mulVec, mul_comm]

lemma dotProduct_matrix_mulVec (γ δ : ι → ℤ) :
    γ ⬝ᵥ (E.matrix *ᵥ δ) = T.pairing (E.map γ) (E.map δ) := by
  rw [matrix, ← mulVec_mulVec, matrixMap_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose, matrixMap_mulVec]
  rfl

lemma matrix_apply (j l : ι) :
    E.matrix j l =
      T.pairing (E.map (Pi.single j 1)) (E.map (Pi.single l 1)) := by
  rw [← dotProduct_matrix_mulVec]
  simp

lemma matrix_skew (j l : ι) : E.matrix j l = -E.matrix l j := by
  rw [matrix_apply, matrix_apply, pairing_comm]

omit [DecidableEq ι] in
lemma sum_ne_zero : E.sum ≠ 0 := by
  intro h
  have := (linearIndependent_iff'.1 T.linearIndependent_M) {E.pos, E.neg}
    (fun _ => 1) (by rw [Finset.sum_pair E.pos_ne_neg]; simpa [sum])
    E.pos (by simp)
  have hk : Nontrivial k := RingHom.domain_nontrivial (algebraMap k F)
  exact one_ne_zero this

omit [DecidableEq ι] in
lemma M_mul_sum {α : ι → ℤ} (h : α E.index = 0) :
    T.M α * E.sum =
      ((v ^ (2 * T.pairing α E.neg) : kˣ) : k) • (E.sum * T.M α) := by
  rw [sum, mul_add, add_mul, smul_add, M_mul_comm T α, M_mul_comm T α E.neg,
    E.pairing_pos α h]

omit [DecidableEq ι] in
lemma zpow_sum_mul_M {α : ι → ℤ} (h : α E.index = 0) (n : ℤ) :
    E.sum ^ n * T.M α =
      ((v ^ (-(2 * n * T.pairing α E.neg)) : kˣ) : k) •
        (T.M α * E.sum ^ n) := by
  have hX := E.sum_ne_zero
  have h1 : E.sum * T.M α = ((v ^ (-(2 * T.pairing α E.neg)) : kˣ) : k) •
      (T.M α * E.sum) := by
    rw [M_mul_sum _ h, units_zpow_smul_smul, neg_add_cancel, units_zpow_zero_smul]
  induction n using Int.induction_on with
  | zero => simp
  | succ m hm =>
    rw [zpow_add_one₀ hX, mul_assoc, h1, mul_smul_comm,
      ← mul_assoc (E.sum ^ (m : ℤ)) (T.M α), hm]
    simp only [smul_mul_assoc, mul_assoc, units_zpow_smul_smul]
    congr 3
    ring
  | pred m hm =>
    have h2 : E.sum⁻¹ * T.M α = ((v ^ (2 * T.pairing α E.neg) : kˣ) : k) •
        (T.M α * E.sum⁻¹) := by
      refine mul_right_cancel₀ hX ?_
      rw [smul_mul_assoc, mul_assoc, M_mul_sum _ h, mul_smul_comm, ← mul_assoc,
        mul_assoc (T.M α), inv_mul_cancel₀ hX, one_mul, mul_one]
    rw [zpow_sub_one₀ hX, mul_assoc, h2, mul_smul_comm,
      ← mul_assoc (E.sum ^ (-(m : ℤ))) (T.M α), hm]
    simp only [smul_mul_assoc, mul_assoc, units_zpow_smul_smul]
    congr 3
    ring

/-- The exchanged frame. -/
def frame (γ : ι → ℤ) : F :=
  ((v ^ (-(γ E.index * T.pairing (γ - γ E.index • Pi.single E.index 1) E.neg)) : kˣ) : k) •
    (T.M (γ - γ E.index • Pi.single E.index 1) * E.sum ^ γ E.index)

lemma frame_of_eq_zero {α : ι → ℤ} (h : α E.index = 0) : E.frame α = T.M α := by
  simp [frame, h]

lemma frame_single : E.frame (Pi.single E.index 1) = E.sum := by
  simp [frame, M_zero]

lemma map_eq (γ : ι → ℤ) :
    E.map γ = (γ - γ E.index • Pi.single E.index 1) + γ E.index • E.neg := by
  rw [map, smul_sub]
  abel

lemma frame_mul (γ δ : ι → ℤ) :
    E.frame γ * E.frame δ =
      ((v ^ (γ ⬝ᵥ (E.matrix *ᵥ δ)) : kˣ) : k) • E.frame (γ + δ) := by
  have hδ : (δ - δ E.index • Pi.single E.index 1 : ι → ℤ) E.index = 0 := by simp
  have hsum : (γ + δ) - (γ + δ) E.index • Pi.single E.index 1 =
      (γ - γ E.index • Pi.single E.index 1) + (δ - δ E.index • Pi.single E.index 1) := by
    rw [Pi.add_apply, add_smul]; abel
  rw [dotProduct_matrix_mulVec, map_eq, map_eq]
  rw [Pi.add_apply] at hsum
  simp only [frame, Pi.add_apply, hsum]
  rw [smul_mul_assoc, mul_smul_comm, mul_assoc, ← mul_assoc (E.sum ^ γ E.index),
    zpow_sum_mul_M _ hδ, smul_mul_assoc, mul_smul_comm,
    mul_assoc (T.M (δ - δ E.index • Pi.single E.index 1)) (E.sum ^ γ E.index),
    ← zpow_add₀ E.sum_ne_zero, ← mul_assoc, M_mul_M, smul_mul_assoc]
  simp only [units_zpow_smul_smul, pairing_add_left, pairing_add_right, pairing_smul_left,
    pairing_smul_right, pairing_self, mul_zero, add_zero]
  rw [T.pairing_comm E.neg]
  congr 3
  ring

lemma M_mem_span_frame_of_apply_eq_zero {α : ι → ℤ} (h : α E.index = 0) :
    T.M α ∈ Submodule.span k (Set.range E.frame) :=
  Submodule.subset_span ⟨α, E.frame_of_eq_zero h⟩

lemma mul_mem_span_frame {x y : F}
    (hx : x ∈ Submodule.span k (Set.range E.frame))
    (hy : y ∈ Submodule.span k (Set.range E.frame)) :
    x * y ∈ Submodule.span k (Set.range E.frame) := by
  refine (Submodule.span_mul_span k _ _).trans_le (Submodule.span_le.2 ?_)
    (Submodule.mul_mem_mul hx hy)
  rintro _ ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, rfl⟩
  dsimp only
  rw [frame_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

lemma inv_sum_eq : E.sum⁻¹ = E.frame (-Pi.single E.index 1) := by
  simp [frame, M_zero]

lemma M_single_mem_span_frame :
    T.M (Pi.single E.index 1) ∈ Submodule.span k (Set.range E.frame) := by
  rw [show T.M (Pi.single E.index 1) =
    E.sum⁻¹ * (E.sum * T.M (Pi.single E.index 1)) by
    rw [← mul_assoc, inv_mul_cancel₀ E.sum_ne_zero, one_mul]]
  refine E.mul_mem_span_frame ?_ ?_
  · rw [inv_sum_eq]; exact Submodule.subset_span (Set.mem_range_self _)
  · rw [sum, add_mul, M_mul_M, M_mul_M]
    exact add_mem
      (Submodule.smul_mem _ _ (E.M_mem_span_frame_of_apply_eq_zero (by simp [E.pos_index])))
      (Submodule.smul_mem _ _ (E.M_mem_span_frame_of_apply_eq_zero (by simp [E.neg_index])))

lemma M_mem_span_frame (n : ℕ) : ∀ δ : ι → ℤ, δ E.index = n →
    T.M δ ∈ Submodule.span k (Set.range E.frame) := by
  induction n with
  | zero => exact fun δ hδ => E.M_mem_span_frame_of_apply_eq_zero (by simpa using hδ)
  | succ m ih =>
    intro δ hδ
    rw [← sub_add_cancel δ (Pi.single E.index 1), M_add]
    exact Submodule.smul_mem _ _ (E.mul_mem_span_frame
      (ih _ (by simp [hδ])) E.M_single_mem_span_frame)

lemma exists_M_mul_mem_span_frame {x : F} (hx : x ∈ Submodule.span k (Set.range T.M)) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, T.M ((m : ℤ) • Pi.single E.index 1) * x ∈
      Submodule.span k (Set.range E.frame) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, rfl⟩ := hx
    refine ⟨(-γ E.index).toNat, fun m hm => ?_⟩
    rw [M_mul_M]
    refine Submodule.smul_mem _ _ (E.M_mem_span_frame (γ E.index + m).toNat _ ?_)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    omega
  | zero => exact ⟨0, fun m _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m₁, h₁⟩ := hx
    obtain ⟨m₂, h₂⟩ := hy
    refine ⟨max m₁ m₂, fun m hm => ?_⟩
    rw [mul_add]
    exact add_mem (h₁ m (le_of_max_le_left hm)) (h₂ m (le_of_max_le_right hm))
  | smul c x _ hx =>
    obtain ⟨m₀, h₀⟩ := hx
    exact ⟨m₀, fun m hm => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c (h₀ m hm)⟩

lemma exists_fraction_frame (x : F) :
    ∃ a ∈ Submodule.span k (Set.range E.frame),
      ∃ b ∈ Submodule.span k (Set.range E.frame), b ≠ 0 ∧ x = b⁻¹ * a := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := T.exists_fraction x
  obtain ⟨m₁, h₁⟩ := E.exists_M_mul_mem_span_frame ha
  obtain ⟨m₂, h₂⟩ := E.exists_M_mul_mem_span_frame hb
  refine ⟨_, h₁ _ (le_max_left m₁ m₂), _, h₂ _ (le_max_right m₁ m₂), ?_, ?_⟩
  · exact mul_ne_zero (T.M_ne_zero _) hb0
  · rw [_root_.mul_inv_rev, mul_assoc, ← mul_assoc (T.M _)⁻¹, inv_mul_cancel₀ (T.M_ne_zero _),
      one_mul]

omit [DecidableEq ι] in
lemma M_mul_pow_sum_mem {α : ι → ℤ} (h : α E.index = 0) (N : ℕ) :
    T.M α * E.sum ^ N ∈ Submodule.span k (T.M '' {β | β E.index = -(N : ℤ)}) := by
  induction N with
  | zero => exact Submodule.subset_span ⟨α, by simpa using h, by simp⟩
  | succ m hm =>
    rw [pow_succ, ← mul_assoc]
    generalize T.M α * E.sum ^ m = y at hm ⊢
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨β, hβ, rfl⟩ := hy
      rw [sum, mul_add, M_mul_M, M_mul_M]
      refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)) <;>
      · simp only [Set.mem_ofPred_eq] at hβ ⊢
        simp [hβ, E.pos_index, E.neg_index]; try ring
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

lemma linearIndependent_frame : LinearIndependent k E.frame := by
  classical
  rw [linearIndependent_iff']
  intro s g hg γ₀ hγ₀
  set m := s.sup fun γ : ι → ℤ => (-γ E.index).toNat with hm
  have hle : ∀ γ ∈ s, 0 ≤ γ E.index + m := fun γ hγ => by
    have : (-γ E.index).toNat ≤ m := Finset.le_sup (f := fun γ : ι → ℤ => (-γ E.index).toNat) hγ
    omega
  set c : (ι → ℤ) → k := fun γ => g γ *
    ((v ^ (-(γ E.index * T.pairing (γ - γ E.index • Pi.single E.index 1) E.neg)) : kˣ) : k)
    with hc
  set f : (ι → ℤ) → F := fun γ => c γ •
    (T.M (γ - γ E.index • Pi.single E.index 1) * E.sum ^ (γ E.index + m).toNat) with hf
  have hX := E.sum_ne_zero
  have hsum : ∑ γ ∈ s, f γ = 0 := by
    have := congrArg (· * E.sum ^ m) hg
    rw [zero_mul, Finset.sum_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    have hp : E.sum ^ (γ E.index + m).toNat = E.sum ^ γ E.index * E.sum ^ m := by
      rw [← zpow_natCast _ m, ← zpow_add₀ hX, ← zpow_natCast, Int.toNat_of_nonneg (hle γ hγ)]
    simp only [hf, hc, hp, frame, smul_mul_assoc, smul_smul, mul_assoc]
  have hdeg : ∀ γ ∈ s, f γ ∈ Submodule.span k (T.M '' {β | β E.index = -(γ E.index + m)}) :=
      fun γ hγ => by
    refine Submodule.smul_mem _ _ ?_
    have := E.M_mul_pow_sum_mem (α := γ - γ E.index • Pi.single E.index 1) (by simp)
      (γ E.index + m).toNat
    rwa [Int.toNat_of_nonneg (hle γ hγ)] at this
  have hT : ∑ γ ∈ s.filter (fun γ => γ E.index = γ₀ E.index), f γ = 0 := by
    have hd : Disjoint (Submodule.span k (T.M '' {β | β E.index = -(γ₀ E.index + m)}))
        (Submodule.span k (T.M '' {β | β E.index ≠ -(γ₀ E.index + m)})) :=
      LinearIndependent.disjoint_span_image T.linearIndependent_M
        (Set.disjoint_left.2 fun β h h' => h' h)
    refine (Submodule.disjoint_def.1 hd) _ (Submodule.sum_mem _ fun γ hγ => ?_) ?_
    · obtain ⟨hγs, hγi⟩ := Finset.mem_filter.1 hγ
      rw [← hγi]; exact hdeg γ hγs
    · rw [← Finset.sum_filter_add_sum_filter_not s (fun γ => γ E.index = γ₀ E.index)] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum]
      refine neg_mem (Submodule.sum_mem _ fun γ hγ => ?_)
      obtain ⟨hγs, hγi⟩ := Finset.mem_filter.1 hγ
      have hsub : {β : ι → ℤ | β E.index = -(γ E.index + m)} ⊆
          {β : ι → ℤ | β E.index ≠ -(γ₀ E.index + m)} :=
        fun β (hβ : β E.index = -(γ E.index + m)) (h : β E.index = -(γ₀ E.index + m)) =>
          hγi (by omega)
      exact Submodule.span_mono (Set.image_mono hsub) (hdeg γ hγs)
  have hT' : ∑ γ ∈ s.filter (fun γ => γ E.index = γ₀ E.index),
      c γ • T.M (γ - γ₀ E.index • Pi.single E.index 1) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right (pow_ne_zero (γ₀ E.index + m).toNat hX)
    rw [Finset.sum_mul, ← hT]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    simp only [hf, (Finset.mem_filter.1 hγ).2, smul_mul_assoc]
  have := (linearIndependent_iff'.1
    (LinearIndependent.comp T.linearIndependent_M
      (fun γ : ι → ℤ => γ - γ₀ E.index • Pi.single E.index 1)
      fun a b h => sub_left_inj.1 h)) _ _ hT' γ₀ (by simp [hγ₀])
  exact (Units.mul_left_eq_zero _).1 this

end Exchange

end Canon.ToricFrame
