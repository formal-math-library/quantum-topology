/-
Tests for the canonical bilinear form of a diagonal braiding.
-/
import Canon.Lemmas.Links3.Nichols.CanonicalForm
import Canon.Lemmas.Links3.Nichols.Weight
import Canon.Published3.Nichols.Pairing
import Canon.Published3.Nichols.SkewDerivation.Sanity

/-!
# Tests for the canonical bilinear form of a diagonal braiding

* The canonical form exists and is unique, and it is symmetric.
* Its values at the words with two letters, and `(x i ^ n | x i ^ n)`, which is `B i ^ n` times the
  quantum factorial of `n`.
* Elements of different degrees and elements of different multidegrees are orthogonal.
* The radical is the ideal of the Nichols algebra.
* A braiding whose matrix is not symmetric has no canonical form.
-/

namespace Published3.Nichols.PairingSanity

open TensorAlgebra TensorProduct

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] [DecidableEq I]
  {c : V ⊗[k] V →ₗ[k] V ⊗[k] V} {x : Module.Basis I k V} {B : I → kˣ} {q : I → I → kˣ}
  {F : LinearMap.BilinForm k (TensorAlgebra k V)}

/-- **The canonical form exists and is unique** for all values `B i`. -/
theorem existsUnique (B : I → kˣ) (hq : ∀ i j, q i j = q j i)
    (hc : ∀ i j, c (x i ⊗ₜ x j) = (q i j : k) • x j ⊗ₜ x i) : ∃! F, IsCanonicalForm c x B F := by
  obtain ⟨F, hF, h⟩ := exists_bilinForm B hc hq
  exact ⟨F, ⟨⟨q, hq, hc⟩, h⟩, fun G hG => hG.eq ⟨⟨q, hq, hc⟩, h⟩⟩

/-- The form is symmetric. -/
theorem apply_comm (hF : IsCanonicalForm c x B F) (a b : TensorAlgebra k V) : F a b = F b a := by
  obtain ⟨q, hq, hc⟩ := hF.1
  rw [hF.apply hc, hF.apply hc, bilinForm_comm]
  simp only [hq]

/-- The braiding enters when the letters stand in another order: the value of `x i x j` at `x j x i`
is `q i j` times that at `x i x j`. -/
theorem apply_swap (hF : IsCanonicalForm c x B F)
    (hc : ∀ i j, c (x i ⊗ₜ x j) = (q i j : k) • x j ⊗ₜ x i) {i j : I} (h : i ≠ j) :
    F (ι k (x i) * ι k (x j)) (ι k (x i) * ι k (x j)) = B i * B j ∧
      F (ι k (x i) * ι k (x j)) (ι k (x j) * ι k (x i)) = q i j * (B i * B j) := by
  rw [hF.apply hc, hF.apply hc]
  constructor <;> simp [bilinForm_apply, rightDerivation_mul, h, h.symm] <;> ring

/-- The powers of a basis vector: the quantum factorial. -/
theorem apply_pow (hF : IsCanonicalForm c x B F)
    (hc : ∀ i j, c (x i ⊗ₜ x j) = (q i j : k) • x j ⊗ₜ x i) (i : I) (n : ℕ) :
    F (ι k (x i) ^ n) (ι k (x i) ^ n) =
      B i ^ n * ∏ m ∈ Finset.range n, ∑ l ∈ Finset.range (m + 1), (q i i : k) ^ l := by
  rw [hF.apply hc, map_pow, equivFreeAlgebra_ι_apply]
  induction n with
  | zero => simp [bilinForm_apply]
  | succ n ih =>
    have h (a b : FreeAlgebra k I) : bilinForm q B a (b * FreeAlgebra.ι k i) =
        B i * bilinForm q B (rightDerivation q i a) b := by simp [bilinForm_apply]
    rw [pow_succ (FreeAlgebra.ι k i) n, h, ← pow_succ, SkewDerivationTests.rightDerivation_pow,
      map_smul, LinearMap.smul_apply, ih, Finset.prod_range_succ, smul_eq_mul]
    ring

/-- Elements of different multidegrees are orthogonal. -/
theorem apply_eq_zero (hF : IsCanonicalForm c x B F) {ν μ : I →₀ ℤ} {a b : TensorAlgebra k V}
    (ha : equivFreeAlgebra x a ∈ FreeAlgebra.weightSpace k I ν)
    (hb : equivFreeAlgebra x b ∈ FreeAlgebra.weightSpace k I μ) (h : μ ≠ ν) : F a b = 0 := by
  obtain ⟨q, hq, hc⟩ := hF.1
  rw [hF.apply hc]
  generalize equivFreeAlgebra x b = b at hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨w, rfl, rfl⟩ := hb
    rw [bilinForm_word, algebraMapInv_wordDerivation_of_ne q ha h, mul_zero]
  | zero => exact map_zero _
  | add b c _ _ hb hc => rw [map_add, hb, hc, add_zero]
  | smul r b _ hb => rw [map_smul, hb, smul_zero]

/-- Elements of different degrees are orthogonal. -/
theorem apply_eq_zero_of_ne (hF : IsCanonicalForm c x B F) {m n : ℕ} (h : m ≠ n)
    {a b : TensorAlgebra k V} (ha : a ∈ LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) ^ m)
    (hb : b ∈ LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) ^ n) : F a b = 0 := by
  obtain ⟨q, hq, hc⟩ := hF.1
  have h' {m : ℕ} {a : TensorAlgebra k V}
      (ha : a ∈ LinearMap.range (ι k : V →ₗ[k] TensorAlgebra k V) ^ m) :
      equivFreeAlgebra x a ∈ Submodule.span k (Set.range (FreeAlgebra.ι k)) ^ m := by
    rw [← map_range_ι x]
    exact (Submodule.map_pow _ (equivFreeAlgebra x).toAlgHom m).le (Submodule.mem_map_of_mem ha)
  replace hb := h' hb
  rw [hF.apply hc]
  generalize equivFreeAlgebra x b = b at hb
  rw [Submodule.span_pow] at hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨f, rfl⟩ := Set.mem_pow.1 hb
    choose w hw using fun i => (f i).2
    have hfw : List.ofFn (fun i => (f i : FreeAlgebra k I)) =
        (List.ofFn w).map (FreeAlgebra.ι k) := by
      rw [List.map_ofFn]
      exact congrArg _ (funext fun i => (hw i).symm)
    rw [hfw, bilinForm_word, wordDerivation_eq_zero q (by simpa using h) (h' ha), mul_zero]
  | zero => exact map_zero _
  | add b c _ _ hb hc => rw [map_add, hb, hc, add_zero]
  | smul r b _ hb => rw [map_smul, hb, smul_zero]

/-- **The radical** is the ideal of the Nichols algebra. -/
theorem mem_nicholsIdeal_iff (hF : IsCanonicalForm c x B F) (a : TensorAlgebra k V) :
    a ∈ TensorAlgebra.nicholsIdeal c ↔ ∀ b, F a b = 0 := by
  obtain ⟨q, hq, hc⟩ := hF.1
  rw [← equivFreeAlgebra_mem_nicholsIdeal_iff hc]
  simp only [hF.apply hc]
  refine ⟨fun ha b => ?_, fun h w => (mul_eq_zero_iff_left (Units.ne_zero _)).1
    ((bilinForm_word q B _ w).symm.trans ?_)⟩
  · generalize equivFreeAlgebra x a = a at ha
    generalize equivFreeAlgebra x b = b
    induction b using word_induction generalizing a with
    | one => simpa [bilinForm_apply] using ha []
    | smul r b hb => rw [map_smul, hb a ha, smul_zero]
    | add b c hb hc => rw [map_add, hb a ha, hc a ha, add_zero]
    | mul i b hb =>
      rw [bilinForm_ι_mul_right, hb _ (leftDerivation_mem_nicholsIdeal i ha), mul_zero]
  · simpa using h ((equivFreeAlgebra x).symm (w.map (FreeAlgebra.ι k)).prod)

/-- A braiding whose matrix is not symmetric has no canonical form. -/
theorem not_isCanonicalForm (hc : ∀ i j, c (x i ⊗ₜ x j) = (q i j : k) • x j ⊗ₜ x i) {i j : I}
    (h : q i j ≠ q j i) : ¬IsCanonicalForm c x B F :=
  fun hF => h (hF.matrix_comm hc i j)

end Published3.Nichols.PairingSanity
