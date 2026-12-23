/-
The state sum of Kashaev's R-matrix along a braid word.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.Inverse
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.InnerSum

/-!
# The state sum of Kashaev's R-matrix

At a crossing with the labels `(c, d)` on the side that acts last the non-zero entries of `R` and
of `R⁻¹` lead to the labels `(c + B, d - D)` modulo `N` with `C + B + D < N`, where `C` is the
residue of `c - d`, and depend on `C`, `B`, `D` alone.  The value of the coloured Jones
polynomial of a knot at `T = exp (-2π i / (4N))` is the conjugate of the sum over these jumps at
the letters of a word, the closed strands shifted by one and the open strand labelled `0`.

## Main definitions

* `VolumeConjecture.Expansion.kashaevWeight`: the weight of a crossing.
* `VolumeConjecture.Expansion.jumpSum`, `VolumeConjecture.Expansion.openSum`: the sum.

## Main results

* `VolumeConjecture.Expansion.cond_rMatrix_apply_eq_weight`: the entries in the jumps.
* `VolumeConjecture.Expansion.kashaevValue_eq_conj_openSum`: the value of a knot.
-/

noncomputable section

open scoped Manifold Real ComplexConjugate
open Finset
open Canon (qPochhammer)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion

/-- The exponent of `q` at a crossing, before the triangular terms. -/
def crossingExponent (pos : Bool) (C B D : ℤ) : ℤ :=
  bif pos then 1 + C + D + (C + B) * (C + D) else -1 - B

/-- The weight of a crossing with the residue `C` and the jumps `B`, `D`. -/
def kashaevWeight (N : ℕ) (pos : Bool) (C B D : ℕ) : ℂ :=
  if C + B + D < N then
    N * ((-1) ^ (B + D) * root N ^
        (crossingExponent pos C B D + ((B + 1).choose 2 : ℕ) + ((D + 1).choose 2 : ℕ))) /
      (qPochhammer (root N) (N - 1 - C - B - D) * qPochhammer (root N) C *
        qPochhammer (root N) B * qPochhammer (root N) D)
  else 0

theorem kashaevWeight_eq_zero {N : ℕ} {pos : Bool} {C B D : ℕ} (h : ¬C + B + D < N) :
    kashaevWeight N pos C B D = 0 := if_neg h

/-- The weight of a positive crossing, with symbols in `q` and in `q⁻¹`. -/
def rawWeight (N C B D : ℕ) : ℂ :=
  if C + B + D < N then
    N * root N ^ crossingExponent true C B D /
      (qPochhammer (root N) (N - 1 - C - B - D) * qPochhammer (root N)⁻¹ B *
        qPochhammer (root N) C * qPochhammer (root N)⁻¹ D)
  else 0

variable {N : ℕ}

/-- The roots of unity of the two parts of the library. -/
theorem squareRoot_eq_root (N : ℕ) : Canon.Kashaev.squareRoot N = root N := by
  rw [Canon.Kashaev.squareRoot, Canon.Kashaev.root, root, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Conjugation inverts the root. -/
theorem conj_root (N : ℕ) : conj (root N) = (root N)⁻¹ := by
  rw [root, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_ofNat, neg_div]

/-- Conjugation inverts the variable of a symbol. -/
theorem conj_qPochhammer_root (N n : ℕ) :
    conj (qPochhammer (root N) n) = qPochhammer (root N)⁻¹ n := by
  simp only [qPochhammer, map_prod, map_sub, map_one, map_pow, conj_root]

/-- Conjugation inverts the variable of a symbol in `q⁻¹`. -/
theorem conj_qPochhammer_inv_root (N n : ℕ) :
    conj (qPochhammer (root N)⁻¹ n) = qPochhammer (root N) n := by
  rw [← conj_qPochhammer_root, Complex.conj_conj]

variable [NeZero N]

omit [NeZero N] in
/-- A sum of labels modulo `N`. -/
theorem dvd_val_add (a b : Fin N) : (N : ℤ) ∣ ((a + b : Fin N) : ℤ) - a - b := by
  refine ⟨-((((a : ℕ) + b) / N : ℕ) : ℤ), ?_⟩
  have h := congrArg (Nat.cast (R := ℤ)) (Nat.mod_add_div ((a : ℕ) + b) N)
  rw [Fin.val_add]
  push_cast at h ⊢
  linear_combination h

/-- A difference of labels modulo `N`. -/
theorem dvd_val_sub (a b : Fin N) : (N : ℤ) ∣ ((a - b : Fin N) : ℤ) - a + b := by
  have h := dvd_val_add (a - b) b
  rw [sub_add_cancel] at h
  exact (dvd_neg.2 h).trans (dvd_of_eq (by ring))

/-- A negated label modulo `N`. -/
theorem dvd_val_neg (a : Fin N) : (N : ℤ) ∣ ((-a : Fin N) : ℤ) + a := by
  simpa using dvd_val_sub (0 : Fin N) a

/-- The entries of Kashaev's R-matrix in the jumps. -/
theorem rMatrix_apply_eq_raw (c d B D : Fin N) :
    Canon.Kashaev.rMatrix N (c, d) (c + B, d - D) = rawWeight N (c - d : Fin N) B D := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  set C : Fin N := c - d
  obtain ⟨e, he⟩ := dvd_val_add c B
  obtain ⟨f, hf⟩ := dvd_val_sub d D
  obtain ⟨g, hg⟩ := dvd_val_sub c d
  have hB := B.isLt
  have hD := D.isLt
  have hC := C.isLt
  have r2 : Canon.Kashaev.residue N (((c + B : Fin N) : ℤ) - (c : ℕ)) = B :=
    Canon.Kashaev.residue_eq hB ⟨e, by linear_combination he⟩
  have r3 : Canon.Kashaev.residue N ((c : ℤ) - (d : ℕ)) = C :=
    Canon.Kashaev.residue_eq hC ⟨-g, by linear_combination -hg⟩
  have r4 : Canon.Kashaev.residue N ((d : ℤ) - ((d - D : Fin N) : ℕ)) = D :=
    Canon.Kashaev.residue_eq hD ⟨-f, by linear_combination -hf⟩
  rw [Canon.Kashaev.rMatrix, Matrix.of_apply, rawWeight]
  simp only [r2, r3, r4]
  by_cases h : (C : ℕ) + B + D < N
  · have r1 : Canon.Kashaev.residue N (((d - D : Fin N) : ℤ) - ((c + B : Fin N) : ℕ) - 1) =
        N - 1 - C - B - D := by
      refine Canon.Kashaev.residue_eq (by omega) ⟨f - e + g - 1, ?_⟩
      rw [show ((N - 1 - C - B - D : ℕ) : ℤ) = (N : ℤ) - 1 - C - B - D by omega]
      linear_combination hf - he + hg
    rw [r1, if_pos ⟨by omega, by omega⟩, if_pos h,
      show Canon.Kashaev.root N ^ 2 = root N from squareRoot_eq_root N]
    refine congrArg₂ (· / ·) (congrArg _ (Canon.Kashaev.zpow_eq_zpow hq ?_)) rfl
    simp only [crossingExponent, cond_true]
    refine ⟨(-g - f) * (1 + ((((c + B : Fin N) : ℕ) : ℤ) - (d : ℕ))) +
      (e - g) * (((C : ℕ) : ℤ) + (D : ℕ)), ?_⟩
    linear_combination (-(1 + (((c + B : Fin N) : ℕ) : ℤ) - (d : ℕ))) * (hg + hf) +
      (((C : ℕ) : ℤ) + (D : ℕ)) * (he - hg)
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    have r1 : Canon.Kashaev.residue N (((d - D : Fin N) : ℤ) - ((c + B : Fin N) : ℕ) - 1) =
        2 * N - 1 - C - B - D := by
      refine Canon.Kashaev.residue_eq (by omega) ⟨f - e + g - 2, ?_⟩
      rw [show ((2 * N - 1 - C - B - D : ℕ) : ℤ) = 2 * (N : ℤ) - 1 - C - B - D by omega]
      linear_combination hf - he + hg
    omega

omit [NeZero N] in
/-- The weight of a positive crossing in `q` alone. -/
theorem rawWeight_eq (C B D : ℕ) : rawWeight N C B D = kashaevWeight N true C B D := by
  have hq0 : root N ≠ 0 := Complex.exp_ne_zero _
  rw [rawWeight, kashaevWeight]
  refine if_congr Iff.rfl ?_ rfl
  rw [Canon.Kashaev.qPochhammer_inv hq0, Canon.Kashaev.qPochhammer_inv hq0, zpow_add₀ hq0,
    zpow_add₀ hq0, zpow_natCast, zpow_natCast, pow_add (-1 : ℂ)]
  rcases neg_one_pow_eq_or ℂ B with h | h <;> rcases neg_one_pow_eq_or ℂ D with h' | h' <;>
    rw [h, h'] <;> simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_one] <;> ring

/-- The weight of a negative crossing in `q` alone. -/
theorem conj_rawWeight_eq (C B D : ℕ) :
    conj (rawWeight N C D B) = kashaevWeight N false C B D := by
  have hq0 : root N ≠ 0 := Complex.exp_ne_zero _
  rw [rawWeight, kashaevWeight, show C + D + B = C + B + D by ring,
    show N - 1 - C - D - B = N - 1 - C - B - D by omega, apply_ite conj, map_zero]
  by_cases h : C + B + D < N
  swap
  · rw [if_neg h, if_neg h]
  rw [if_pos h, if_pos h]
  simp only [map_div₀, map_mul, map_natCast, map_zpow₀, conj_root, conj_qPochhammer_root,
    conj_qPochhammer_inv_root]
  set A := N - 1 - C - B - D with hA
  rw [Canon.Kashaev.qPochhammer_inv hq0, Canon.Kashaev.qPochhammer_inv hq0, inv_zpow']
  have hT : ∀ n : ℕ, (((n + 1).choose 2 : ℕ) : ℤ) * 2 = (n : ℤ) * ((n : ℤ) + 1) := fun n => by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact_mod_cast (Nat.div_mul_cancel (mul_comm n (n + 1) ▸ n.even_mul_succ_self).two_dvd).trans
      (mul_comm _ _)
  have key : (-1 : ℂ) ^ A * root N ^ ((A + 1).choose 2) * ((-1) ^ C * root N ^ ((C + 1).choose 2)) *
      root N ^ (-crossingExponent true C D B) =
      (-1) ^ (B + D) * root N ^ (crossingExponent false C B D + ((B + 1).choose 2 : ℕ) +
        ((D + 1).choose 2 : ℕ)) := by
    rw [← zpow_natCast (root N), ← zpow_natCast (root N), root_zpow_eq_phaseFactor,
      root_zpow_eq_phaseFactor, root_zpow_eq_phaseFactor, root_zpow_eq_phaseFactor]
    simp only [phaseFactor, zpow_zero, one_mul]
    have hh : halfRoot N ≠ 0 := Complex.exp_ne_zero _
    have hhN : halfRoot N ^ (N : ℤ) = -1 := by
      rw [halfRoot, zpow_natCast, ← Complex.exp_nat_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N)), Complex.exp_pi_mul_I]
    rw [← hhN, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hh, ← zpow_add₀ hh, ← zpow_add₀ hh, ← zpow_add₀ hh, ← zpow_add₀ hh]
    have h2N : halfRoot N ^ (2 * (N : ℤ)) = 1 := by rw [mul_comm, zpow_mul, hhN]; norm_num
    obtain ⟨t, ht⟩ : ∃ t : ℤ, ((N : ℤ) * A + 2 * ((A + 1).choose 2 : ℕ) +
        ((N : ℤ) * C + 2 * ((C + 1).choose 2 : ℕ)) + 2 * -crossingExponent true C D B) =
      ((N : ℤ) * ((B : ℕ) + D : ℕ) + 2 * (crossingExponent false C B D + ((B + 1).choose 2 : ℕ) +
        ((D + 1).choose 2 : ℕ))) + 2 * N * t := by
      refine ⟨(N : ℤ) - 1 - (B : ℤ) - D - ((C : ℤ) + B + D), ?_⟩
      have hA' : (A : ℤ) = (N : ℤ) - 1 - C - B - D := by omega
      simp only [crossingExponent, cond_true, cond_false]
      push_cast
      rw [hA']
      linear_combination hT A + hT C - hT B - hT D +
        ((A : ℤ) + ((N : ℤ) - 1 - C - B - D) + 1) * hA'
    rw [ht, zpow_add₀ hh, zpow_mul _ (2 * (N : ℤ)), h2N, one_zpow, mul_one]
  rw [← key]
  rcases neg_one_pow_eq_or ℂ A with h | h <;> rcases neg_one_pow_eq_or ℂ C with h' | h' <;>
    rw [h, h'] <;> simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_one] <;> ring

/-- The entries of Kashaev's R-matrix and of its inverse are the weights of crossings. -/
theorem cond_rMatrix_apply_eq_weight (pos : Bool) (c d B D : Fin N) :
    (bif pos then Kashaev.rMatrix N else (Kashaev.rMatrix N)⁻¹) (c, d) (c + B, d - D) =
      kashaevWeight N pos (c - d : Fin N) B D := by
  cases pos
  · simp only [cond_false]
    rw [rMatrix_inv_apply, Kashaev.rMatrix_eq_rMatrix,
      show -(d - D) = -d + D by abel, show -(c + B) = -c - B by abel, rMatrix_apply_eq_raw,
      show -d - -c = c - d by abel, conj_rawWeight_eq]
  · rw [cond_true, Kashaev.rMatrix_eq_rMatrix, rMatrix_apply_eq_raw, rawWeight_eq]

variable {m : ℕ}

/-- The labels after the jumps `j` at a letter. -/
def nextLabels (x : Fin (m - 1) × Bool) (j : Fin N × Fin N) (b : Fin m → Fin N) : Fin m → Fin N :=
  fun i => if i.val = x.1.val then b i + j.1 else if i.val = x.1.val + 1 then b i - j.2 else b i

/-- The weight of a letter at the labels `b` and the jumps `j`. -/
def letterWeight (x : Fin (m - 1) × Bool) (j : Fin N × Fin N) (b : Fin m → Fin N) : ℂ :=
  kashaevWeight N x.2 (b ⟨x.1.val, by omega⟩ - b ⟨x.1.val + 1, by omega⟩ : Fin N) j.1 j.2

open Classical in
/-- The sum over the jumps at the letters of a word from the labels `b` to the labels `a`. -/
def jumpSum : (w : List (Fin (m - 1) × Bool)) → (Fin m → Fin N) → (Fin m → Fin N) → ℂ
  | [], b, a => if b = a then 1 else 0
  | x :: w, b, a => ∑ j : Fin N × Fin N, letterWeight x j b * jumpSum w (nextLabels x j b) a

/-- The matrix of a word is the sum over the jumps. -/
theorem wordMatrix_eq_jumpSum (w : List (Fin (m - 1) × Bool)) (b a : Fin m → Fin N) :
    YangBaxter.wordMatrix (Kashaev.rMatrix N) (Kashaev.rMatrix N)⁻¹ m w b a = jumpSum w b a := by
  induction w generalizing b with
  | nil =>
    simp only [YangBaxter.wordMatrix, List.map_nil, List.prod_nil, jumpSum, Matrix.one_apply]
  | cons x w ih =>
    have hcons : YangBaxter.wordMatrix (Kashaev.rMatrix N) (Kashaev.rMatrix N)⁻¹ m (x :: w) =
        YangBaxter.letterMatrix (Kashaev.rMatrix N) (Kashaev.rMatrix N)⁻¹ m x *
          YangBaxter.wordMatrix (Kashaev.rMatrix N) (Kashaev.rMatrix N)⁻¹ m w := by
      simp [YangBaxter.wordMatrix]
    set l : Fin m := ⟨x.1.val, by omega⟩ with hl
    set r : Fin m := ⟨x.1.val + 1, by omega⟩ with hr
    have hlr : ¬(r.val = x.1.val) := by simp [hr]
    rw [hcons, Matrix.mul_apply, jumpSum]
    refine (Finset.sum_of_injOn (fun j => nextLabels x j b) ?_ (fun j _ => mem_univ _)
      (fun h _ hh => ?_) fun j _ => ?_).symm
    · intro j _ j' _ e
      have h1 := congrFun e l
      have h2 := congrFun e r
      simp only [nextLabels, hl, hr, if_true, Nat.succ_ne_self, if_false, add_right_inj,
        sub_right_inj] at h1 h2
      exact Prod.ext h1 h2
    · have : YangBaxter.letterMatrix (Kashaev.rMatrix N) (Kashaev.rMatrix N)⁻¹ m x b h = 0 := by
        refine if_neg fun hoff => hh ⟨(h l - b l, b r - h r), mem_univ _, funext fun i => ?_⟩
        simp only [nextLabels]
        split_ifs with h1 h2
        · obtain rfl : i = l := Fin.ext h1
          abel
        · obtain rfl : i = r := Fin.ext h2
          abel
        · exact hoff i h1 h2
      rw [this, zero_mul]
    · rw [ih, YangBaxter.letterMatrix, if_pos fun i h1 h2 => by simp [nextLabels, h1, h2],
        letterWeight, ← cond_rMatrix_apply_eq_weight]
      simp [nextLabels]

variable {n : ℕ}

/-- The sum of a word closed up except for its first strand, at the label `0`, without the
scalars of the closed strands. -/
def openSum (N : ℕ) [NeZero N] (w : List (Fin (n + 1 - 1) × Bool)) : ℂ :=
  ∑ b : Fin n → Fin N, jumpSum w (Fin.cons 0 b) (Fin.cons 0 fun p => b p + 1)

/-- The entry of the closed up word. -/
theorem openTrace_zero_eq_openSum (w : Canon.BraidWord (n + 1)) :
    Canon.Kashaev.openTrace N w 0 0 = (-halfRoot N) ^ n * openSum N w := by
  rw [Canon.Kashaev.openTrace, Matrix.of_apply, openSum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have hmu : ∀ k : Fin n → Fin N, ∀ p, Canon.Kashaev.muMatrix N (k p) (b p) =
      if k p = b p + 1 then -halfRoot N else 0 := fun k p => by
    rw [Canon.Kashaev.muMatrix, Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rw [sum_eq_single fun p => b p + 1]
  · rw [← Kashaev.wordMatrix_eq_braidMatrix, wordMatrix_eq_jumpSum, mul_comm]
    rw [prod_congr rfl fun p _ => hmu (fun p => b p + 1) p]
    simp
  · intro k _ hk
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hk
    rw [prod_eq_zero (mem_univ p) (by rw [hmu, if_neg hp]), mul_zero]
  · simp

/-- **The value of a knot is the conjugate of the sum of any word of it.** -/
theorem kashaevValue_eq_conj_openSum
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {w : List (Fin (n + 1 - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB K) :
    kashaevValue K N =
      conj ((-halfRoot N) ^ ((n : ℤ) - YangBaxter.wordExponent w) * openSum N w) := by
  have hN : N ≠ 0 := NeZero.ne N
  have hv : -halfRoot N ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  rw [kashaevValue, ← map_conj_variable, ColoredJones.eval₂_conj,
    ← Kashaev.ofLink_eq_eval₂_ofLink K hN, Kashaev.ofLink_eq_invariant h hL,
    Kashaev.invariant_eq_kashaevInvariant (Kashaev.isKnotDiagram_closureDiagram_of_isClosure h),
    Canon.BraidWord.kashaevInvariant, dif_pos (Nat.pos_of_ne_zero hN),
    ← Kashaev.wordExponent_eq_exponentSum,
    show (⟨0, Nat.pos_of_ne_zero hN⟩ : Fin N) = 0 from Fin.ext rfl, openTrace_zero_eq_openSum,
    show Canon.Kashaev.root N = halfRoot N from rfl, sub_eq_add_neg, zpow_add₀ hv, zpow_natCast]
  ring_nf

end VolumeConjecture.Expansion

end
