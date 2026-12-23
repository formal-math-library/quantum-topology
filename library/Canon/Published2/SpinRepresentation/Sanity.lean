/-
Tests for the spin representation and the pairing of two spinors.
-/
import Canon.LieSuper.Classical
import Canon.Published2.SpinRepresentation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for `Published2.SpinRepresentation`

* The action of `so(n)` on spinors: it is compatible with the action on vectors, and the rotation of
  a plane acts on spinors at half the speed.
* The pairing of two spinors: it is dual to the action, and equivariant.
* The eight-dimensional spin representation of `so(7)` on the octonions: it is irreducible, and it
  is the one of the library's Lie superalgebra `F(4)`, and so is the pairing. -/

namespace Published2.SpinRepresentation.Test

open LieAlgebra.Orthogonal LieSuperalgebraB Matrix

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe u v w

variable {K : Type u} [Field K] {S : Type v} [AddCommGroup S] [Module K S]
  {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- The infinitesimal rotation of the plane of the `i`-th and the `j`-th coordinate. -/
def rotation (K : Type u) [Field K] (i j : ι) : so ι K :=
  ⟨Matrix.single i j 1 - Matrix.single j i 1, (mem_so ι K _).mpr (by simp)⟩

section Representation

variable [NeZero (2 : K)] {γ : ι → Module.End K S}
  (hγ : ∀ i j, γ i * γ j + γ j * γ i = if i = j then -2 else 0)

omit [Fintype ι] [DecidableEq ι] in
theorem four_ne_zero_of_two (K : Type u) [Field K] [NeZero (2 : K)] : (4 : K) ≠ 0 := by
  have h : (4 : K) = 2 * 2 := by norm_num
  exact h ▸ mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)

/-- Clifford multiplication is compatible with the action of `so(n)` on vectors and on spinors: the
commutator of the action of `X` with `γ k` is the combination of the gamma matrices given by the
`k`-th column of `X`. -/
theorem representation_mul_sub (X : so ι K) (k : ι) :
    representation γ hγ X * γ k - γ k * representation γ hγ X =
      ∑ i, (X : Matrix ι ι K) i k • γ i := by
  change (-4⁻¹ : K) • (∑ i, ∑ j, X.1 i j • (γ i * γ j)) * γ k -
    γ k * (-4⁻¹ : K) • ∑ i, ∑ j, X.1 i j • (γ i * γ j) = _
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub,
    GammaMatrices.sum_mul_sub_mul_sum hγ ((mem_so ι K _).mp X.2), smul_smul, neg_mul_neg,
    inv_mul_cancel₀ (four_ne_zero_of_two K), one_smul]

/-- The rotation of the plane of two coordinates acts on spinors by `-½ γ i γ j`. -/
theorem representation_rotation {i j : ι} (hij : i ≠ j) :
    representation γ hγ (rotation K i j) = (-2⁻¹ : K) • (γ i * γ j) := by
  have h1 : γ j * γ i = -(γ i * γ j) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, hγ, if_neg hij]
  have h2 : ∑ a, ∑ b, (rotation K i j).1 a b • (γ a * γ b) = γ i * γ j - γ j * γ i := by
    simp [rotation, sub_smul, Matrix.single_apply, Finset.sum_sub_distrib, ite_and]
  change (-4⁻¹ : K) • (∑ a, ∑ b, (rotation K i j).1 a b • (γ a * γ b)) = _
  rw [h2, h1, sub_neg_eq_add, ← two_smul K, smul_smul]
  congr 1
  have := NeZero.ne (2 : K)
  have := four_ne_zero_of_two K
  field_simp
  norm_num

/-- Spinors turn at half the speed of vectors: the square of the rotation of a plane acts on them by
`-¼`, so that a full turn acts by `-1`. -/
theorem representation_rotation_mul_self {i j : ι} (hij : i ≠ j) :
    representation γ hγ (rotation K i j) * representation γ hγ (rotation K i j) =
      (-4⁻¹ : K) • 1 := by
  have h1 : γ j * γ i = -(γ i * γ j) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, hγ, if_neg hij]
  have h2 (k : ι) : γ k * γ k = -1 := by
    have h := hγ k k
    rw [if_pos rfl, ← two_smul K] at h
    have h3 : (2 : K) • (γ k * γ k) = (2 : K) • (-1) :=
      h.trans (by rw [smul_neg, two_smul]; norm_num)
    exact smul_right_injective _ (NeZero.ne (2 : K)) h3
  have h3 : γ i * γ j * (γ i * γ j) = -1 := by
    calc γ i * γ j * (γ i * γ j) = γ i * (γ j * γ i) * γ j := by noncomm_ring
      _ = -(γ i * γ i * (γ j * γ j)) := by rw [h1]; noncomm_ring
      _ = -1 := by rw [h2, h2]; norm_num
  rw [representation_rotation hγ hij, smul_mul_smul_comm, h3, smul_neg, ← neg_smul]
  congr 1
  rw [neg_mul_neg, ← mul_inv]
  norm_num

end Representation

section Pairing

variable (γ : ι → Module.End K S) (B : LinearMap.BilinForm K S)

/-- The entries of the pairing of two spinors. -/
theorem pairing_apply (s t : S) (i j : ι) :
    (pairing γ B s t).1 i j = B (γ j (γ i s)) t - B (γ i (γ j s)) t := by
  change B ((γ j * γ i - γ i * γ j) s) t = _
  simp

variable [NeZero (2 : K)] {γ} (hγ : ∀ i j, γ i * γ j + γ j * γ i = if i = j then -2 else 0)

/-- The pairing is dual to the action of `so(n)` on spinors, for the trace form of matrices. -/
theorem trace_mul_pairing (X : so ι K) (s t : S) :
    (X.1 * (pairing γ B s t).1).trace = -8 * B (representation γ hγ X s) t := by
  have h1 (i j : ι) : X.1 j i = -X.1 i j := congrFun (congrFun ((mem_so ι K _).mp X.2) i) j
  have h2 : B (representation γ hγ X s) t = -4⁻¹ * ∑ i, ∑ j, X.1 i j * B (γ i (γ j s)) t := by
    change B (((-4⁻¹ : K) • ∑ i, ∑ j, X.1 i j • (γ i * γ j)) s) t = _
    simp [LinearMap.sum_apply]
  have h3 : ∑ i, ∑ j, X.1 i j * B (γ j (γ i s)) t = -∑ i, ∑ j, X.1 i j * B (γ i (γ j s)) t := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [h1, neg_mul]
  have h4 := four_ne_zero_of_two K
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pairing_apply, mul_sub,
    Finset.sum_sub_distrib, h3, h2]
  field_simp
  ring

/-- If the gamma matrices are skew for the bilinear form, then so is the action of `so(n)`. -/
theorem representation_skew (hB : ∀ i s t, B (γ i s) t = -B s (γ i t)) (X : so ι K) (s t : S) :
    B (representation γ hγ X s) t = -B s (representation γ hγ X t) := by
  have h1 (i j : ι) : X.1 j i = -X.1 i j := congrFun (congrFun ((mem_so ι K _).mp X.2) i) j
  change B (((-4⁻¹ : K) • ∑ i, ∑ j, X.1 i j • (γ i * γ j)) s) t =
    -B s (((-4⁻¹ : K) • ∑ i, ∑ j, X.1 i j • (γ i * γ j)) t)
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, Module.End.mul_apply,
    hB, neg_neg, smul_eq_mul]
  rw [Finset.sum_comm, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [h1, neg_mul]

/-- If the gamma matrices are skew for the bilinear form, then the pairing is equivariant. -/
theorem lie_pairing (hB : ∀ i s t, B (γ i s) t = -B s (γ i t)) (X : so ι K) (s t : S) :
    ⁅X, pairing γ B s t⁆ =
      pairing γ B (representation γ hγ X s) t + pairing γ B s (representation γ hγ X t) := by
  have h1 (i j : ι) : X.1 i j = -X.1 j i := congrFun (congrFun ((mem_so ι K _).mp X.2) j) i
  have h2 (k : ι) (u : S) : representation γ hγ X (γ k u) =
      γ k (representation γ hγ X u) + ∑ l, X.1 l k • γ l u := by
    have h := LinearMap.congr_fun (representation_mul_sub hγ X k) u
    rw [LinearMap.sub_apply, sub_eq_iff_eq_add'] at h
    simpa [LinearMap.sum_apply] using h
  have h3 (i j : ι) : B (γ i (γ j (representation γ hγ X s))) t +
      B (γ i (γ j s)) (representation γ hγ X t) =
      -(∑ l, X.1 l j * B (γ i (γ l s)) t + ∑ l, X.1 l i * B (γ l (γ j s)) t) := by
    have h := representation_skew B hγ hB X (γ i (γ j s)) t
    rw [h2, h2] at h
    simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul] at h
    linear_combination h
  ext i j
  change (X.1 * (pairing γ B s t).1 - (pairing γ B s t).1 * X.1) i j =
    (pairing γ B (representation γ hγ X s) t).1 i j +
      (pairing γ B s (representation γ hγ X t)).1 i j
  have h4 := h3 j i
  have h5 := h3 i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, pairing_apply, mul_sub,
    Finset.sum_sub_distrib, h1 i, neg_mul, Finset.sum_neg_distrib, mul_comm _ (X.1 _ j)]
  linear_combination h5 - h4

end Pairing

section Octonion

variable (K)

/-- The seven gamma matrices on the octonions `K⁸`: the left multiplications by the imaginary
units. -/
noncomputable def octonion (i : Fin 7) : Module.End K (Fin 8 → K) := Matrix.toLin' (octGamma K i)

/-- The product of the `i`-th imaginary unit with a basis octonion. -/
theorem octonion_single (i : Fin 7) (b : Fin 8) :
    octonion K i (Pi.single b 1) = (octSign i.succ b : K) • Pi.single (i.succ ^^^ b) 1 := by
  ext a
  simp [octonion, octGamma, Pi.single_apply]

/-- The left multiplications by the imaginary units satisfy the Clifford relations. -/
theorem octonion_relation (i j : Fin 7) :
    octonion K i * octonion K j + octonion K j * octonion K i = if i = j then -2 else 0 := by
  have h1 : ∀ (i j : Fin 7) (b : Fin 8), octSign i.succ (j.succ ^^^ b) * octSign j.succ b +
      octSign j.succ (i.succ ^^^ b) * octSign i.succ b = if i = j then -2 else 0 := by
    decide +kernel
  have h2 : ∀ (i j b : Fin 8), i ^^^ (j ^^^ b) = j ^^^ (i ^^^ b) := by
    decide +kernel
  have h3 : ∀ (i b : Fin 8), i ^^^ (i ^^^ b) = b := by
    decide +kernel
  refine (Pi.basisFun K (Fin 8)).ext fun b => ?_
  rw [Pi.basisFun_apply, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
    octonion_single, octonion_single, map_smul, map_smul, octonion_single, octonion_single,
    smul_smul, smul_smul, h2 j.succ, ← add_smul, mul_comm (octSign j.succ b : K),
    mul_comm (octSign i.succ b : K), ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, h1]
  split_ifs with h
  · rw [h, h3]
    ext a
    by_cases h4 : a = b <;> simp [h4]
  · simp

/-- The pairing of two octonions for the scalar product is the one in the library's description of
the exceptional Lie superalgebra `F(4)`. -/
theorem pairing_octonion (s t : Fin 8 → K) :
    (pairing (octonion K) (dotProductBilin K K) s t).1 = spinorPairing s t := by
  ext i j
  rw [pairing_apply, spinorPairing, Matrix.of_apply, Matrix.sub_mulVec, dotProduct_sub,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm t, dotProduct_comm t]
  rfl

/-- A value of the pairing: the entry of the pairing of `1` and `e₁` in the plane of `e₂` and `e₃`
is `⟨e₃ e₂ - e₂ e₃, e₁⟩ = -2`. -/
theorem pairing_octonion_one :
    (pairing (octonion K) (dotProductBilin K K) (Pi.single 0 1) (Pi.single 1 1)).1 1 2 = -2 := by
  have h (i : Fin 7) (b c : Fin 8) (e : ℤ) (h1 : octSign i.succ b = e) (h2 : i.succ ^^^ b = c) :
      octonion K i (Pi.single b 1) = (e : K) • Pi.single c 1 := by
    rw [octonion_single, h1, h2]
  rw [pairing_apply, h 1 0 2 1 (by decide) (by decide), h 2 0 3 1 (by decide) (by decide),
    Int.cast_one, one_smul, one_smul, h 2 2 1 (-1) (by decide) (by decide),
    h 1 3 1 1 (by decide) (by decide)]
  simp
  norm_num

variable [NeZero (2 : K)]

/-- An example: the eight-dimensional spin representation of `so(7)` on the octonions is
irreducible. -/
theorem octonion_irreducible (W : Submodule K (Fin 8 → K))
    (hW : ∀ X, ∀ w ∈ W,
      representation (octonion K) (octonion_relation K) X w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  have h1 (i j : Fin 7) (hij : i ≠ j) (w : Fin 8 → K) (hw : w ∈ W) :
      octonion K i (octonion K j w) ∈ W := by
    have h := W.smul_mem (-2) (hW (rotation K i j) w hw)
    rwa [representation_rotation _ hij, LinearMap.smul_apply, smul_smul, neg_mul_neg,
      mul_inv_cancel₀ (NeZero.ne (2 : K)), one_smul] at h
  have h2 (i j : Fin 7) (b : Fin 8) : octonion K i (octonion K j (Pi.single b 1)) =
      ((octSign i.succ (j.succ ^^^ b) * octSign j.succ b : ℤ) : K) •
        Pi.single (i.succ ^^^ (j.succ ^^^ b)) 1 := by
    rw [octonion_single, map_smul, octonion_single, smul_smul, mul_comm, Int.cast_mul]
  let q : Fin 7 → Fin 4 → Fin 7 := ![![3, 4, 5, 6], ![1, 2, 5, 6], ![1, 2, 3, 4], ![0, 2, 4, 6],
    ![0, 2, 3, 5], ![0, 1, 4, 5], ![0, 1, 3, 6]]
  let d (l : Fin 7) (b : Fin 8) : ℤ :=
    octSign (q l 0).succ ((q l 1).succ ^^^ ((q l 2).succ ^^^ ((q l 3).succ ^^^ b))) *
      octSign (q l 1).succ ((q l 2).succ ^^^ ((q l 3).succ ^^^ b)) *
      (octSign (q l 2).succ ((q l 3).succ ^^^ b) * octSign (q l 3).succ b)
  have h3 : ∀ a b, 1 + ∑ l, d l a * d l b = if a = b then 8 else 0 := by
    decide +kernel
  have h4 : ∀ l, ∀ b : Fin 8,
      (q l 0).succ ^^^ ((q l 1).succ ^^^ ((q l 2).succ ^^^ ((q l 3).succ ^^^ b))) = b := by
    decide +kernel
  have h5 : ∀ l, q l 0 ≠ q l 1 ∧ q l 2 ≠ q l 3 := by
    decide +kernel
  have h6 (l : Fin 7) (w : Fin 8 → K) (b : Fin 8) :
      octonion K (q l 0) (octonion K (q l 1) (octonion K (q l 2) (octonion K (q l 3) w))) b =
        d l b * w b := by
    have h : octonion K (q l 0) * octonion K (q l 1) * (octonion K (q l 2) * octonion K (q l 3)) =
        LinearMap.pi fun b => (d l b : K) • LinearMap.proj b := by
      refine (Pi.basisFun K (Fin 8)).ext fun b => ?_
      rw [Pi.basisFun_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
        h2, map_smul, map_smul, h2, h4, smul_smul, ← Int.cast_mul]
      ext a
      by_cases h : a = b
      · rw [h, LinearMap.pi_apply, LinearMap.smul_apply, Pi.smul_apply, mul_comm]
        rfl
      · simp [h]
    exact congrFun (LinearMap.congr_fun h w) b
  have h7 (w : Fin 8 → K) (hw : w ∈ W) (a : Fin 8) : (8 * w a) • Pi.single a (1 : K) ∈ W := by
    have h : (8 * w a) • Pi.single a (1 : K) = w + ∑ l, (d l a : K) •
        octonion K (q l 0) (octonion K (q l 1) (octonion K (q l 2) (octonion K (q l 3) w))) := by
      ext b
      have h := congrArg (Int.cast : ℤ → K) (h3 a b)
      rw [Pi.add_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, h6, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
      rw [← one_add_mul]
      push_cast at h
      rw [h]
      by_cases hab : a = b
      · simp [hab]
      · simp [hab, Ne.symm hab]
    rw [h]
    refine W.add_mem hw (W.sum_mem fun l _ => W.smul_mem _ ?_)
    exact h1 _ _ (h5 l).1 _ (h1 _ _ (h5 l).2 _ hw)
  refine or_iff_not_imp_left.mpr fun hbot => ?_
  obtain ⟨w, hw, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hw0
  have h8 : (8 : K) * w a ≠ 0 := by
    have h : (8 : K) = 2 * 2 * 2 := by norm_num
    have := NeZero.ne (2 : K)
    rw [h]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero this this) this) ha
  have h9 : Pi.single a (1 : K) ∈ W := (W.smul_mem_iff h8).mp (h7 w hw a)
  have h10 : ∀ c a : Fin 8, c = a ∨ ∃ i j : Fin 7, i ≠ j ∧ i.succ ^^^ (j.succ ^^^ a) = c := by
    decide +kernel
  have h11 : ∀ (i : Fin 7) (b : Fin 8), octSign i.succ b = 1 ∨ octSign i.succ b = -1 := by
    decide +kernel
  have h12 (c : Fin 8) : Pi.single c (1 : K) ∈ W := by
    obtain rfl | ⟨i, j, hij, rfl⟩ := h10 c a
    · exact h9
    · have h := h1 i j hij _ h9
      rw [h2] at h
      refine (W.smul_mem_iff ?_).mp h
      rcases h11 i (j.succ ^^^ a) with h | h <;> rcases h11 j a with h' | h' <;> simp [h, h']
  refine Submodule.eq_top_iff'.mpr fun v => ?_
  rw [pi_eq_sum_univ v]
  refine W.sum_mem fun c _ => W.smul_mem _ ?_
  convert h12 c using 1
  ext a
  simp [Pi.single_apply, eq_comm]

/-- The action of `so(7)` on the octonions is the one in the library's description of the
exceptional Lie superalgebra `F(4)`. -/
theorem representation_octonion (X : so (Fin 7) K) (s : Fin 8 → K) :
    representation (octonion K) (octonion_relation K) X s = spinorMatrix X.1 *ᵥ s := by
  have h : representation (octonion K) (octonion_relation K) X =
      Matrix.toLinAlgEquiv' (spinorMatrix X.1) := by
    rw [spinorMatrix, map_smul, map_sum]
    simp only [map_sum, map_smul, map_mul]
    rfl
  exact LinearMap.congr_fun h s

end Octonion

end Published2.SpinRepresentation.Test
