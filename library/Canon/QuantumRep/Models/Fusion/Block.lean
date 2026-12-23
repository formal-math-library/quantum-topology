/-
An invariant two-dimensional block of the fusion-basis model, and the infinite order of the model.
-/
import Canon.QuantumRep.Models.Fusion
import Canon.Lemmas.QuantumRep.Colour
import Canon.QuantumRep.Models.Fusion.Coefficient
import Canon.Lemmas.QuantumRep.InfiniteOrder
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Complex.Basic

/-!
# An invariant block of the fusion basis, and the infinite image of the model

The chord `x_0` of the ladder and the two cycle edges on either side of it form a sphere with four
holes inside the surface.  Fix the colour `p` of the cycle edge `c_0`, the colour `q` of the other
cycle edges and the colour `0` of the other chords: the colourings obtained by varying the colour
of `x_0` span a subspace that the twist about the meridian of `x_0` and the twist about the dual
curve leave invariant.

* `QuantumRep.FusionModel.blockColouring`: these colourings.
* `QuantumRep.FusionModel.blockMatrix`: the matrix, on two of them, of a power of the first twist
  times the second twist.
* `QuantumRep.FusionModel.twistImage_infinite_of_blockMatrix`: if these two span the block, the
  block matrix is invertible and none of its positive powers is a scalar, then the group of the
  model is infinite.
* `QuantumRep.FusionModel.twistImage_infinite_top`, `QuantumRep.FusionModel.twistImage_infinite_ten`:
  the two cases in which the criterion is applied, four legs of the colour `r - 3` at a level
  `r ∉ {6, 10}`, and legs of the colours `1, 2, 2, 1` at the level `10`.
* `QuantumRep.FusionModel.infinite_image`: for `g ≥ 2`, `r ≥ 5` and `r ≠ 6` the groups
  `so3Image g r hg A` (odd `r`, `A` a primitive `2r`-th root of unity) and `su2Image g r hg A`
  (`A` a primitive `4r`-th root of unity) of the model are infinite.  This is the computation
  behind the theorem of Funar and Masbaum on the infinite image of the quantum representations,
  in the form of Masbaum's element of infinite order supported in a sphere with four holes.
-/

namespace QuantumRep.FusionModel

open TuraevViro QuantumGroup

/-- The value of the rotation of `Fin n`: it adds one, and sends the last element to zero. -/
theorem val_finRotate (n : ℕ) (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · simp [h]
    · have h' : i.val ≠ n := fun h' => h (Fin.ext h')
      simp [h, h']

/-- The leg `c_i`. -/
theorem legA_val {g : ℕ} (i : Fin (g - 1)) : (legA g i).val = i.val :=
  rfl

/-- The leg `c_{i+1}`. -/
theorem legB_val {g : ℕ} (i : Fin (g - 1)) : (legB g i).val = i.val + 1 := by
  have := i.isLt
  rw [legB, val_finRotate, legA_val, if_neg (by omega)]

/-- The leg `c_{2g-3-i}`. -/
theorem legC_val {g : ℕ} (i : Fin (g - 1)) : (legC g i).val = 2 * g - 3 - i.val := by
  have := i.isLt
  rw [legC, Fin.val_rev, legA_val]
  omega

/-- The leg `c_{2g-2-i}`, which is `c_0` for `i = 0`. -/
theorem legD_val {g : ℕ} (i : Fin (g - 1)) :
    (legD g i).val = if i.val = 0 then 0 else 2 * g - 2 - i.val := by
  have := i.isLt
  rw [legD, val_finRotate, Fin.val_rev, legA_val]
  split_ifs <;> omega

/-- The colouring of the ladder that gives the colour `p` to the cycle edge `c_0`, the colour `q`
to the other cycle edges, the colour `j` to the chord `x_0` and the colour `0` to the other
chords. -/
def blockColouring (g p q j : ℕ) : Fin (2 * g - 2) ⊕ Fin (g - 1) → ℕ :=
  Sum.elim (fun c => if c.val = 0 then p else q) fun i => if i.val = 0 then j else 0

variable {g p q j : ℕ}

/-- The colour of a cycle edge in `blockColouring`. -/
theorem blockColouring_inl (c : Fin (2 * g - 2)) :
    blockColouring g p q j (Sum.inl c) = if c.val = 0 then p else q :=
  rfl

/-- The colour of a chord in `blockColouring`. -/
theorem blockColouring_inr (i : Fin (g - 1)) :
    blockColouring g p q j (Sum.inr i) = if i.val = 0 then j else 0 :=
  rfl

/-- The colour that `blockColouring` gives to the leg `c_i` of the chord `x_i`. -/
theorem blockColouring_legA (i : Fin (g - 1)) :
    blockColouring g p q j (Sum.inl (legA g i)) = if i.val = 0 then p else q := by
  rw [blockColouring_inl, legA_val]

/-- The colour that `blockColouring` gives to the leg `c_{i+1}` of the chord `x_i`. -/
theorem blockColouring_legB (i : Fin (g - 1)) :
    blockColouring g p q j (Sum.inl (legB g i)) = q := by
  rw [blockColouring_inl, legB_val, if_neg (by omega)]

/-- The colour that `blockColouring` gives to the leg `c_{2g-3-i}` of the chord `x_i`. -/
theorem blockColouring_legC (i : Fin (g - 1)) :
    blockColouring g p q j (Sum.inl (legC g i)) = q := by
  have := i.isLt
  rw [blockColouring_inl, legC_val, if_neg (by omega)]

/-- The colour that `blockColouring` gives to the leg `c_{2g-2-i}` of the chord `x_i`. -/
theorem blockColouring_legD (i : Fin (g - 1)) :
    blockColouring g p q j (Sum.inl (legD g i)) = if i.val = 0 then p else q := by
  have := i.isLt
  rw [blockColouring_inl, legD_val]
  by_cases h : i.val = 0
  · rw [if_pos h, if_pos rfl, if_pos h]
  · rw [if_neg h, if_neg h, if_neg (by omega)]

/-- The colouring `blockColouring g p q j` is admissible as soon as `(p, q, j)` and `(q, q, 0)`
are admissible triples. -/
theorem blockColouring_mem {C : Finset ℕ} {r : ℕ} (hp : p ∈ C) (hq : q ∈ C) (hj : j ∈ C)
    (h0 : 0 ∈ C) (h1 : Admissible r p q j) (h2 : Admissible r q p j) (h3 : Admissible r q q 0) :
    blockColouring g p q j ∈ ladderColourings C r g := by
  rw [ladderColourings, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨?_, fun i => ?_⟩
  · rintro (c | i)
    · rw [blockColouring_inl]
      split_ifs <;> assumption
    · rw [blockColouring_inr]
      split_ifs <;> assumption
  · rw [blockColouring_legA, blockColouring_legB, blockColouring_legC, blockColouring_legD,
      blockColouring_inr]
    split_ifs
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h3⟩

/-- An admissible colouring `blockColouring g p q j` has `(p, q, j)` admissible. -/
theorem admissible_of_blockColouring_mem {C : Finset ℕ} {r : ℕ} (hg : 2 ≤ g)
    (h : blockColouring g p q j ∈ ladderColourings C r g) : Admissible r p q j := by
  have h' := ((Finset.mem_filter.1 h).2 ⟨0, by omega⟩).1
  rw [blockColouring_legA, blockColouring_legB, blockColouring_inr] at h'
  exact h'

variable {K : Type*} [Field K]

/-- The entry of the twist dual to the chord `x_0` between two colourings of the block. -/
theorem dualTwist_blockColouring (C : Finset ℕ) (r : ℕ) (hg : 2 ≤ g) (A : Kˣ) {j' : ℕ}
    (σ τ : ladderColourings C r g) (hσ : σ.1 = blockColouring g p q j)
    (hτ : τ.1 = blockColouring g p q j') :
    dualTwist C r g A ⟨0, by omega⟩ τ σ =
      ∑ x ∈ C.filter fun x => Admissible r p p x ∧ Admissible r q q x,
        recoupling A p q x q p j * twistValue (A : K) x * recoupling A p p j' q q x := by
  have hc : ∀ e, e ≠ Sum.inr (⟨0, by omega⟩ : Fin (g - 1)) → τ.1 e = σ.1 e := by
    intro e he
    rw [hσ, hτ]
    rcases e with c | i
    · rfl
    · have hi : i.val ≠ 0 := fun h => he (congrArg Sum.inr (Fin.ext h))
      rw [blockColouring_inr, blockColouring_inr, if_neg hi, if_neg hi]
  rw [dualTwist, Matrix.of_apply, if_pos hc, hσ, hτ]
  simp only [blockColouring_legA, blockColouring_legB, blockColouring_legC, blockColouring_legD,
    blockColouring_inr, if_true]

/-- The twist dual to the chord `x_0` sends a colouring of the block into the span of the
colourings of the block. -/
theorem dualTwist_apply_eq_zero_of_ne_blockColouring (C : Finset ℕ) (r : ℕ) (hg : 2 ≤ g) (A : Kˣ)
    (σ τ : ladderColourings C r g) (hσ : σ.1 = blockColouring g p q j)
    (hτ : ∀ j', τ.1 ≠ blockColouring g p q j') :
    dualTwist C r g A ⟨0, by omega⟩ τ σ = 0 := by
  rw [dualTwist, Matrix.of_apply, if_neg]
  intro hc
  refine hτ (τ.1 (Sum.inr ⟨0, by omega⟩)) (funext fun e => ?_)
  rcases e with c | i
  · rw [hc _ (by simp), hσ]
    rfl
  · by_cases hi : i.val = 0
    · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [blockColouring_inr, if_pos hi, hi']
    · have hne : (Sum.inr i : Fin (2 * g - 2) ⊕ Fin (g - 1)) ≠ Sum.inr ⟨0, by omega⟩ :=
        fun h => hi (congrArg Fin.val (Sum.inr_injective h))
      rw [hc _ hne, hσ, blockColouring_inr, blockColouring_inr, if_neg hi, if_neg hi]

/-- The matrix, on the two colourings `blockColouring g p q (J 0)` and `blockColouring g p q (J 1)`,
of the `M`-th power of the twist about the meridian of the chord `x_0` followed by the twist dual
to that chord. -/
noncomputable def blockMatrix (C : Finset ℕ) (r : ℕ) (A : Kˣ) (p q M : ℕ) (J : Fin 2 → ℕ) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun b' b => twistValue (A : K) (J b') ^ M *
    ∑ x ∈ C.filter fun x => Admissible r p p x ∧ Admissible r q q x,
      recoupling A p q x q p (J b) * twistValue (A : K) x * recoupling A p p (J b') q q x

/-- The span of the colourings of the block is invariant under the word `T_{x_0}^M T'_{x_0}`, if
the colours `J 0` and `J 1` are the only ones that complete `(p, q)` to an admissible triple. -/
theorem blockWord_apply_eq_zero (C : Finset ℕ) (r : ℕ) (hg : 2 ≤ g) (A : Kˣ) (M : ℕ)
    (J : Fin 2 → ℕ) (hmem : ∀ b, blockColouring g p q (J b) ∈ ladderColourings C r g)
    (hadm : ∀ j, Admissible r p q j → j = J 0 ∨ j = J 1) (τ : ladderColourings C r g)
    (hτ : τ ∉ Set.range fun b => (⟨_, hmem b⟩ : ladderColourings C r g)) (b : Fin 2) :
    (edgeTwist C r g A (Sum.inr ⟨0, by omega⟩) ^ M * dualTwist C r g A ⟨0, by omega⟩) τ
      ⟨_, hmem b⟩ = 0 := by
  rw [edgeTwist, Matrix.diagonal_pow, Matrix.diagonal_mul,
    dualTwist_apply_eq_zero_of_ne_blockColouring C r hg A _ τ rfl, mul_zero]
  intro j' hj'
  have hmem' : blockColouring g p q j' ∈ ladderColourings C r g := hj' ▸ τ.2
  rcases hadm j' (admissible_of_blockColouring_mem hg hmem') with h | h
  · exact hτ ⟨0, Subtype.ext (by rw [hj', h])⟩
  · exact hτ ⟨1, Subtype.ext (by rw [hj', h])⟩

/-- The block of the word `T_{x_0}^M T'_{x_0}` on the colourings of the block. -/
theorem submatrix_blockWord (C : Finset ℕ) (r : ℕ) (hg : 2 ≤ g) (A : Kˣ) (M : ℕ)
    (J : Fin 2 → ℕ) (hmem : ∀ b, blockColouring g p q (J b) ∈ ladderColourings C r g) :
    (edgeTwist C r g A (Sum.inr ⟨0, by omega⟩) ^ M * dualTwist C r g A ⟨0, by omega⟩).submatrix
        (fun b => (⟨_, hmem b⟩ : ladderColourings C r g)) (fun b => ⟨_, hmem b⟩) =
      blockMatrix C r A p q M J := by
  ext b' b
  rw [Matrix.submatrix_apply, edgeTwist, Matrix.diagonal_pow, Matrix.diagonal_mul,
    dualTwist_blockColouring C r hg A _ _ rfl rfl, blockMatrix, Matrix.of_apply]
  simp only [Pi.pow_apply, blockColouring_inr, if_true]

/-- A submonoid of complex matrices has an infinite image among the matrices up to non-zero
scalars as soon as it contains a matrix `W` leaving a coordinate plane invariant, on which `W` is
invertible and no positive power of `W` is a scalar. -/
theorem infinite_image_of_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submonoid (Matrix ι ι ℂ)) (W : Matrix ι ι ℂ) (hW : W ∈ S) (f : Fin 2 → ι)
    (hf : Function.Injective f) (hinv : ∀ i, i ∉ Set.range f → ∀ c, W i (f c) = 0)
    (hdet : (W.submatrix f f).det ≠ 0)
    (hpow : ∀ m : ℕ, 0 < m → ∀ s : ℂ, W.submatrix f f ^ m ≠ s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ((Quotient.mk'' : Matrix ι ι ℂ → MulAction.orbitRel.Quotient ℂˣ (Matrix ι ι ℂ)) ''
      (S : Set (Matrix ι ι ℂ))).Infinite := by
  have key : ∀ n m : ℕ, n < m →
      (Quotient.mk'' (W ^ n) : MulAction.orbitRel.Quotient ℂˣ (Matrix ι ι ℂ)) ≠
        Quotient.mk'' (W ^ m) := by
    intro n m hnm h
    rw [Quotient.eq''] at h
    obtain ⟨u, hu⟩ := MulAction.orbitRel_apply.1 h
    have hB : (u : ℂ) • W.submatrix f f ^ m = W.submatrix f f ^ n := by
      rw [← Matrix.submatrix_pow_of_invariant W hf hinv,
        ← Matrix.submatrix_pow_of_invariant W hf hinv, ← hu]
      rfl
    have hunit : IsUnit (W.submatrix f f ^ n) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_pow]
      exact (isUnit_iff_ne_zero.2 hdet).pow n
    have h1 : W.submatrix f f ^ n * ((u : ℂ) • W.submatrix f f ^ (m - n)) =
        W.submatrix f f ^ n * 1 := by
      rw [Matrix.mul_smul, ← pow_add, Nat.add_sub_cancel' hnm.le, hB, mul_one]
    have h2 := hunit.mul_left_cancel h1
    refine hpow (m - n) (by omega) (u : ℂ)⁻¹ ?_
    rw [← h2, smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul]
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => Quotient.mk'' (W ^ n)) ?_ ?_
  · intro n m h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact key n m h' h
    · exact key m n h' h.symm
  · intro n
    exact ⟨W ^ n, pow_mem hW n, rfl⟩

/-- The image of the mapping class group is infinite as soon as the block matrix is invertible and
none of its positive powers is a scalar. -/
theorem twistImage_infinite_of_blockMatrix (C : Finset ℕ) (r : ℕ) (hg : 2 ≤ g) (A : ℂˣ) (k M : ℕ)
    (J : Fin 2 → ℕ) (hJ : J 0 ≠ J 1)
    (hmem : ∀ b, blockColouring g p q (J b) ∈ ladderColourings C r g)
    (hadm : ∀ j, Admissible r p q j → j = J 0 ∨ j = J 1)
    (hdet : (blockMatrix C r A p q M J).det ≠ 0)
    (hpow : ∀ m : ℕ, 0 < m → ∀ s : ℂ,
      blockMatrix C r A p q M J ^ m ≠ s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    (twistImage C r g A k).Infinite := by
  have hf : Function.Injective fun b => (⟨_, hmem b⟩ : ladderColourings C r g) := by
    intro b b' h
    have h' : J b = J b' := by
      have := congrFun (congrArg Subtype.val h) (Sum.inr ⟨0, by omega⟩)
      simpa [blockColouring_inr] using this
    by_contra hne
    have : b = 0 ∧ b' = 1 ∨ b = 1 ∧ b' = 0 := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hJ h'
    · exact hJ h'.symm
  have hX : edgeTwist C r g A (Sum.inr ⟨0, by omega⟩) ∈
      Submonoid.closure (Set.range (twistMatrix C r g A k) ∪
        Set.range (twistMatrix C r g A⁻¹ k)) :=
    Submonoid.subset_closure (Or.inl ⟨Sum.inl (Sum.inr ⟨0, by omega⟩), rfl⟩)
  have hY : dualTwist C r g A ⟨0, by omega⟩ ∈
      Submonoid.closure (Set.range (twistMatrix C r g A k) ∪
        Set.range (twistMatrix C r g A⁻¹ k)) :=
    Submonoid.subset_closure (Or.inl ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩)
  refine infinite_image_of_block _ _ (Submonoid.mul_mem _ (Submonoid.pow_mem _ hX M) hY) _ hf
    (fun τ hτ b => blockWord_apply_eq_zero C r hg A M J hmem hadm τ hτ b) ?_ ?_
  · rw [submatrix_blockWord C r hg A M J hmem]
    exact hdet
  · rw [submatrix_blockWord C r hg A M J hmem]
    exact hpow

/-! ### The two blocks with a matrix of infinite order -/

/-- The colours `x` with `(a, a, x)` admissible at the level `a + 3` are `0` and `2`. -/
theorem admissible_top_iff (b x : ℕ) :
    Admissible (b + 5) (b + 2) (b + 2) x ↔ x = 0 ∨ x = 2 := by
  simp only [Admissible, Nat.even_iff]
  omega

/-- The colours `j` with `(1, 2, j)` admissible at a level `r ≥ 5` are `1` and `3`. -/
theorem admissible_one_two_iff {r : ℕ} (hr : 5 ≤ r) (j : ℕ) :
    Admissible r 1 2 j ↔ j = 1 ∨ j = 3 := by
  simp only [Admissible, Nat.even_iff]
  omega

/-- `[2] = A^2 + A^(-2)`. -/
theorem qInt_sq_two (A : Kˣ) : qInt (A ^ 2) 2 = (A : K) ^ 2 + ((A : K) ^ 2)⁻¹ := by
  rw [qInt_two]
  simp

/-- The twist of the colour `2` is `A^8`. -/
theorem twistValue_two (A : K) : twistValue A 2 = A ^ 8 := by
  norm_num [twistValue]

/-- The twist of the colour `3` is `-A^15`. -/
theorem twistValue_three (A : K) : twistValue A 3 = -A ^ 15 := by
  norm_num [twistValue]

/-- If `A^N = 1` then the `(2 N - 1)`-st power of a twist is its inverse. -/
theorem twistValue_pow_mul_self {A : K} {N : ℕ} (hN : 0 < N) (hA : A ^ N = 1) (c : ℕ) :
    twistValue A c ^ (2 * N - 1) * twistValue A c = 1 := by
  rw [← pow_succ, show 2 * N - 1 + 1 = 2 * N by omega]
  exact twistValue_pow_eq_one hA c

/-- If `A^4` is a root of unity of order `r > 2`, then `[r] = 0` at `A^2`. -/
theorem qInt_level_eq_zero {A : Kˣ} {r : ℕ} (hr : 1 < r) (hζ : IsPrimitiveRoot ((A : K) ^ 4) r) :
    qInt (A ^ 2) (r : ℤ) = 0 := by
  have hA0 : (A : K) ≠ 0 := A.ne_zero
  have hv : ((A ^ 2 : Kˣ) : K) - ((A ^ 2 : Kˣ) : K)⁻¹ ≠ 0 := by
    intro h
    refine hζ.ne_one hr ?_
    rw [Units.val_pow_eq_pow_val] at h
    field_simp at h
    linear_combination h
  rw [qInt_eq_zero_iff _ hv]
  have h : A ^ (4 * r) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, pow_mul]
    exact hζ.pow_eq_one)
  rw [show (2 * (r : ℤ)) = ((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← pow_mul,
    show 2 * (2 * r) = 4 * r by ring]
  exact h

/-- The block of the top colour: determinant and trace. -/
theorem blockMatrix_top (C : Finset ℕ) (b : ℕ) (A : Kˣ) (M : ℕ)
    (hC : (C.filter fun x => Admissible (b + 5) (b + 2) (b + 2) x ∧
      Admissible (b + 5) (b + 2) (b + 2) x) = {0, 2})
    (hA : QIntNeZero (A ^ 2) (b + 5)) (h5 : qInt (A ^ 2) ((b : ℤ) + 5) = 0)
    (hM : twistValue (A : K) 2 ^ M * twistValue (A : K) 2 = 1) :
    (blockMatrix C (b + 5) A (b + 2) (b + 2) M ![0, 2]).det = 1 ∧
      (blockMatrix C (b + 5) A (b + 2) (b + 2) M ![0, 2]).trace =
        (2 + (twistValue (A : K) 2 + twistValue (A : K) 2 ^ M) * (qInt (A ^ 2) 2 ^ 2 - 1)) /
          qInt (A ^ 2) 2 ^ 2 := by
  obtain ⟨η, hη, h00, h02, h20, h22⟩ := recoupling_top A b hA h5
  have ht := qInt_two_ne_zero hA (by omega)
  have hs := qInt_two_sq_sub_one_ne_zero hA (by omega)
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [blockMatrix, Matrix.of_apply, hC, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 2),
    Matrix.cons_val_zero, Matrix.cons_val_one, twistValue_zero, one_pow, h00, h02, h20, h22]
  generalize twistValue (A : K) 2 ^ M = Qi at hM ⊢
  generalize twistValue (A : K) 2 = Q at hM ⊢
  generalize qInt (A ^ 2) 2 = t at ht hs ⊢
  rcases hη with rfl | rfl
  · constructor
    · field_simp
      linear_combination t ^ 4 * hM
    · field_simp
      linear_combination hM
  · constructor
    · field_simp
      linear_combination t ^ 4 * hM
    · field_simp
      linear_combination hM

/-- The block of the colours `1, 2, 2, 1`: determinant and trace. -/
theorem blockMatrix_mixed (C : Finset ℕ) (r : ℕ) (A : Kˣ) (M : ℕ)
    (hC : (C.filter fun x => Admissible r 1 1 x ∧ Admissible r 2 2 x) = {0, 2})
    (h2 : qInt (A ^ 2) 2 ≠ 0) (h3 : qInt (A ^ 2) 2 ^ 2 - 1 ≠ 0)
    (h4 : qInt (A ^ 2) 2 ^ 2 - 2 ≠ 0) :
    (blockMatrix C r A 1 2 M ![1, 3]).det =
        twistValue (A : K) 1 ^ M * twistValue (A : K) 3 ^ M * twistValue (A : K) 2 ∧
      (blockMatrix C r A 1 2 M ![1, 3]).trace =
        (twistValue (A : K) 1 ^ M * (1 + twistValue (A : K) 2 * (qInt (A ^ 2) 2 ^ 2 - 2)) +
          twistValue (A : K) 3 ^ M * (qInt (A ^ 2) 2 ^ 2 - 2 + twistValue (A : K) 2)) /
            (qInt (A ^ 2) 2 ^ 2 - 1) := by
  obtain ⟨a01, a03, a21, a23⟩ := recoupling_mixed A h2 h3 h4
  obtain ⟨b10, b12, b30, b32⟩ := recoupling_mixed' A h2 h3 h4
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [blockMatrix, Matrix.of_apply, hC, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 2),
    Matrix.cons_val_zero, Matrix.cons_val_one, twistValue_zero, a01, a03, a21, a23, b10, b12,
    b30, b32]
  generalize twistValue (A : K) 1 ^ M = Q1
  generalize twistValue (A : K) 3 ^ M = Q3
  generalize twistValue (A : K) 2 = Q
  generalize qInt (A ^ 2) 2 = t at h2 h3 h4 ⊢
  constructor
  · field_simp
    ring
  · field_simp

/-- The image is infinite at a level `r = b + 5` other than `6` and `10`, if the colours `0`, `2`
and `r - 3` are present: the block of four legs of colour `r - 3` carries a matrix of infinite
order up to scalars. -/
theorem twistImage_infinite_top (C : Finset ℕ) (b : ℕ) {g : ℕ} (hg : 2 ≤ g) (A : ℂˣ) (k : ℕ)
    (h0 : 0 ∈ C) (h2 : 2 ∈ C) (ha : b + 2 ∈ C) (hA : QIntNeZero (A ^ 2) (b + 5))
    (hζ : IsPrimitiveRoot ((A : ℂ) ^ 4) (b + 5)) (h6 : b + 5 ≠ 6) (h10 : b + 5 ≠ 10) :
    (twistImage C (b + 5) g A k).Infinite := by
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  have hAN : (A : ℂ) ^ (4 * (b + 5)) = 1 := by
    rw [pow_mul]
    exact hζ.pow_eq_one
  have h5 : qInt (A ^ 2) ((b : ℤ) + 5) = 0 := by
    have h := qInt_level_eq_zero (by omega) hζ
    push_cast at h
    exact h
  have hC : (C.filter fun x => Admissible (b + 5) (b + 2) (b + 2) x ∧
      Admissible (b + 5) (b + 2) (b + 2) x) = {0, 2} := by
    ext x
    simp only [Finset.mem_filter, and_self, admissible_top_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨h0, Or.inl rfl⟩
      · exact ⟨h2, Or.inr rfl⟩
  have hM := twistValue_pow_mul_self (by omega : 0 < 4 * (b + 5)) hAN 2
  obtain ⟨hdet, htr⟩ := blockMatrix_top C b A (2 * (4 * (b + 5)) - 1) hC hA h5 hM
  have ht := qInt_two_ne_zero hA (by omega)
  have hadm0 : Admissible (b + 5) (b + 2) (b + 2) 0 := (admissible_top_iff b 0).2 (Or.inl rfl)
  have hadm2 : Admissible (b + 5) (b + 2) (b + 2) 2 := (admissible_top_iff b 2).2 (Or.inr rfl)
  refine twistImage_infinite_of_blockMatrix C (b + 5) hg A k (2 * (4 * (b + 5)) - 1) ![0, 2]
    (by norm_num) ?_ (fun j hj => (admissible_top_iff b j).1 hj) (by rw [hdet]; exact one_ne_zero)
    (fun m hm s => pow_ne_smul_one_of_trace_eq (by omega) h6 h10 hζ _ hdet ?_ hm s)
  · intro c
    fin_cases c
    · exact blockColouring_mem ha ha h0 h0 hadm0 hadm0 hadm0
    · exact blockColouring_mem ha ha h2 h0 hadm2 hadm2 hadm0
  · have hQi : twistValue (A : ℂ) 2 ^ (2 * (4 * (b + 5)) - 1) = (twistValue (A : ℂ) 2)⁻¹ :=
      eq_inv_of_mul_eq_one_left hM
    have hc : (A : ℂ) ^ 4 + ((A : ℂ) ^ 4)⁻¹ = qInt (A ^ 2) 2 ^ 2 - 2 := by
      rw [qInt_sq_two]
      field_simp
      ring
    have hQ : twistValue (A : ℂ) 2 + twistValue (A : ℂ) 2 ^ (2 * (4 * (b + 5)) - 1) =
        (qInt (A ^ 2) 2 ^ 2 - 2) ^ 2 - 2 := by
      rw [hQi, twistValue_two, qInt_sq_two]
      field_simp
      ring
    rw [htr, hc, div_eq_iff (pow_ne_zero 2 ht)]
    linear_combination (qInt (A ^ 2) 2 ^ 2 - 1) * hQ

/-- The image is infinite at the level `10` if the colours `0, 1, 2, 3` are present: the block of
the legs of colours `1, 2, 2, 1` carries a matrix of infinite order up to scalars. -/
theorem twistImage_infinite_ten (C : Finset ℕ) {g : ℕ} (hg : 2 ≤ g) (A : ℂˣ) (k : ℕ)
    (h0 : 0 ∈ C) (h1 : 1 ∈ C) (h2 : 2 ∈ C) (h3 : 3 ∈ C) (hA : QIntNeZero (A ^ 2) 10)
    (hζ : IsPrimitiveRoot ((A : ℂ) ^ 4) 10) : (twistImage C 10 g A k).Infinite := by
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  have hAN : (A : ℂ) ^ 40 = 1 := by
    rw [show 40 = 4 * 10 from rfl, pow_mul]
    exact hζ.pow_eq_one
  have hC : (C.filter fun x => Admissible 10 1 1 x ∧ Admissible 10 2 2 x) = {0, 2} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Admissible,
      Nat.even_iff]
    constructor
    · intro h
      omega
    · rintro (rfl | rfl)
      · exact ⟨h0, by omega⟩
      · exact ⟨h2, by omega⟩
  have ht := qInt_two_ne_zero hA (by omega)
  have hs := qInt_two_sq_sub_one_ne_zero hA (by omega)
  have hu := qInt_two_sq_sub_two_ne_zero hA (by omega)
  have hM : ∀ c, twistValue (A : ℂ) c ^ 79 * twistValue (A : ℂ) c = 1 :=
    fun c => twistValue_pow_mul_self (by omega : 0 < 40) hAN c
  have hMne : ∀ c, twistValue (A : ℂ) c ^ 79 ≠ 0 := fun c => left_ne_zero_of_mul_eq_one (hM c)
  obtain ⟨hdet, htr⟩ := blockMatrix_mixed C 10 A 79 hC ht hs hu
  have hadm : ∀ j, Admissible 10 1 2 j ↔ j = 1 ∨ j = 3 := admissible_one_two_iff (by omega)
  have hadm1 : Admissible 10 1 2 1 := (hadm 1).2 (Or.inl rfl)
  have hadm3 : Admissible 10 1 2 3 := (hadm 3).2 (Or.inr rfl)
  have hadm1' : Admissible 10 2 1 1 := by decide
  have hadm3' : Admissible 10 2 1 3 := by decide
  have hadm0 : Admissible 10 2 2 0 := by decide
  have hdet0 : (blockMatrix C 10 A 1 2 79 ![1, 3]).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (hMne 1) (hMne 3)) (twistValue_ne_zero hA0 2)
  refine twistImage_infinite_of_blockMatrix C 10 hg A k 79 ![1, 3] (by norm_num) ?_
    (fun j hj => (hadm j).1 hj) hdet0
    (fun m hm s => pow_ne_smul_one_of_trace_sq_eq_ten hζ _ hdet0 ?_ hm s)
  · intro c
    fin_cases c
    · exact blockColouring_mem h1 h2 h1 h0 hadm1 hadm1' hadm0
    · exact blockColouring_mem h1 h2 h3 h0 hadm3 hadm3' hadm0
  · have hQ1 : twistValue (A : ℂ) 1 ^ 79 = (-(A : ℂ) ^ 3)⁻¹ := by
      rw [← twistValue_one]
      exact eq_inv_of_mul_eq_one_left (hM 1)
    have hQ3 : twistValue (A : ℂ) 3 ^ 79 = (-(A : ℂ) ^ 15)⁻¹ := by
      rw [← twistValue_three]
      exact eq_inv_of_mul_eq_one_left (hM 3)
    have hc : (A : ℂ) ^ 4 + ((A : ℂ) ^ 4)⁻¹ = qInt (A ^ 2) 2 ^ 2 - 2 := by
      rw [qInt_sq_two]
      field_simp
      ring
    have key : (twistValue (A : ℂ) 1 ^ 79 * (1 + twistValue (A : ℂ) 2 * (qInt (A ^ 2) 2 ^ 2 - 2)) +
        twistValue (A : ℂ) 3 ^ 79 * (qInt (A ^ 2) 2 ^ 2 - 2 + twistValue (A : ℂ) 2)) ^ 2 =
        twistValue (A : ℂ) 1 ^ 79 * twistValue (A : ℂ) 3 ^ 79 * twistValue (A : ℂ) 2 *
          (qInt (A ^ 2) 2 ^ 2 * (qInt (A ^ 2) 2 ^ 2 - 3) ^ 4) * (qInt (A ^ 2) 2 ^ 2 - 1) ^ 2 := by
      rw [hQ1, hQ3, twistValue_two, qInt_sq_two]
      field_simp
      ring
    rw [htr, hdet, hc, div_pow, key]
    field_simp
    ring

/-- The infinite image of the fusion-basis model: for `g ≥ 2`, `r ≥ 5` and `r ≠ 6`, the group
`so3Image g r hg A` is infinite when `r` is odd and `A` is a primitive `2r`-th root of unity, and
the group `su2Image g r hg A` is infinite when `A` is a primitive `4r`-th root of unity.

The proof is Masbaum's argument.  The block `blockColouring` gives the colour `r - 3` to the cycle
edges of the ladder and `0` or `2` to the chord `x_0`; it is invariant under the twist about the
meridian of `x_0` and the twist about the dual curve (`blockWord_apply_eq_zero`).  By
`recoupling_top` and `blockMatrix_top` a power of the first twist times the second twist has
determinant one and trace `c ^ 2 - c`, `c = A ^ 4 + A ^ (-4)`, on the block, and a Galois conjugate
of this trace has absolute value more than `2` (`pow_ne_smul_one_of_trace_eq`).  At `r = 10`,
where that matrix has finite order, the legs are coloured `1, 2, 2, 1` and the chord `1` or `3`
(`recoupling_mixed`, `blockMatrix_mixed`, `pow_ne_smul_one_of_trace_sq_eq_ten`). -/
theorem infinite_image (g r : ℕ) (hg : 2 ≤ g) (hr : 5 ≤ r) (hr6 : r ≠ 6) :
    (Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) → (so3Image g r hg A).Infinite) ∧
      ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) → (su2Image g r hg A).Infinite := by
  obtain ⟨b, rfl⟩ : ∃ b, r = b + 5 := ⟨r - 5, by omega⟩
  refine ⟨fun hodd A hA => ?_, fun A hA => ?_⟩
  · have hζ : IsPrimitiveRoot ((A : ℂ) ^ 4) (b + 5) := by
      have h1 : IsPrimitiveRoot ((A : ℂ) ^ 2) (b + 5) :=
        (IsPrimitiveRoot.coe_units_iff.2 hA).pow (by omega) rfl
      have h2 := h1.pow_of_coprime 2 (Nat.coprime_two_left.mpr hodd)
      rwa [← pow_mul] at h2
    have hb : Even b := by
      rcases hodd with ⟨m, hm⟩
      exact ⟨m - 2, by omega⟩
    refine twistImage_infinite_top (evenColours (b + 5)) b hg A 2 ?_ ?_ ?_
      (qIntNeZero_of_isPrimitiveRoot_two_mul hodd hA) hζ hr6 ?_
    · exact mem_evenColours.2 ⟨⟨0, rfl⟩, by omega⟩
    · exact mem_evenColours.2 ⟨⟨1, rfl⟩, by omega⟩
    · exact mem_evenColours.2 ⟨hb.add ⟨1, rfl⟩, by omega⟩
    · rintro h10
      rw [h10] at hodd
      exact absurd hodd (by decide)
  · have hζ : IsPrimitiveRoot ((A : ℂ) ^ 4) (b + 5) :=
      (IsPrimitiveRoot.coe_units_iff.2 hA).pow (by omega) rfl
    have hQ := qIntNeZero_of_isPrimitiveRoot_four_mul hA
    by_cases h10 : b + 5 = 10
    · obtain rfl : b = 5 := by omega
      exact twistImage_infinite_ten (colours 10) hg A 1 (by decide) (by decide) (by decide)
        (by decide) hQ hζ
    · exact twistImage_infinite_top (colours (b + 5)) b hg A 1 (mem_colours.2 (by omega))
        (mem_colours.2 (by omega)) (mem_colours.2 (by omega)) hQ hζ hr6 h10

end QuantumRep.FusionModel
