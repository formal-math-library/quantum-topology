/-
Tests for the q-antisymmetric tensors.
-/
import Canon.Lemmas.Links3.QuantumGroup.AntisymmetricTensors
import Canon.Published3.QuantumGroup.AntisymmetricTensors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Hom.PowersetCard

/-!
# Tests for the `q`-antisymmetric tensors

* `finrank_eq`: if `q + q⁻¹` is no zero divisor, the dimension in degree `k` is that of the `k`-th
  exterior power, `N` choose `k`; in particular there are none in degrees above `N`.
* `degree_two`, `degree_three`: the tensors `e_a ⊗ e_b - q⁻¹ e_b ⊗ e_a` for `a < b`, and one in
  degree three that is antisymmetric in the first two factors only.
* `square`: `e_a ⊗ e_a` is no `q`-antisymmetric tensor unless `q + q⁻¹ = 0`.
* `top_degree`: in degree `N` the tensor with the coefficients `(-q⁻¹)^ℓ(σ)`, those of the quantum
  determinant.
* `one`: for `q = 1` the coordinates change their sign when two neighbours are exchanged.
* `low_degree`: in the degrees `0` and `1` there is no condition.
-/

namespace Published3.QAntisymmetricTensorsSanity

open QAntisymmetric WordCoordinates
open scoped TensorProduct

variable {R : Type*} [CommRing R]

/-- The dimension is that of the exterior power. -/
theorem finrank_eq [Nontrivial R] (q : Rˣ) (hq : IsLeftRegular ((q : R) + ((q⁻¹ : Rˣ) : R)))
    (N k : ℕ) : Module.finrank R (qAntisymmetricTensors q N k) = N.choose k := by
  rw [(equivIncreasing hq N k).finrank_eq, Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card, Nat.card_congr Set.powersetCard.ofFinEmbEquiv,
    Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The tensor of a word. -/
noncomputable def word {N k : ℕ} (w : Fin k → Fin N) : ⨂[R]^k (Fin N → R) :=
  PiTensorProduct.tprod R fun j => Pi.single (w j) 1

/-- The tensors of the words are the basis used for the coordinates. -/
theorem wordBasis_eq {N k : ℕ} (w : Fin k → Fin N) : wordBasis R N k w = word w := by
  simp [wordBasis, word]

/-- In degree two. -/
theorem degree_two (q : Rˣ) {N : ℕ} {a b : Fin N} (h : a < b) :
    word ![a, b] + (-((q⁻¹ : Rˣ) : R)) • word ![b, a] ∈ qAntisymmetricTensors q N 2 := by
  have hmono : StrictMono ![a, b] := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exact h
  have hmem := wedge_mem q (OrderEmbedding.ofStrictMono _ hmono)
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hone : QuantumGroup.inversions ⇑(Equiv.swap (0 : Fin 2) 1) = 1 := by decide
  have hswap : ![a, b] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![b, a] := by
    funext j
    fin_cases j <;> simp
  rw [wedge, huniv, Finset.sum_pair (by decide)] at hmem
  simpa [hone, QuantumGroup.inversions_id, hswap, wordBasis_eq] using hmem

/-- The braiding of the last two factors counts as well. -/
theorem degree_three : word ![0, 1, 0] - (2 : ℚ)⁻¹ • word ![1, 0, 0] ∉
    qAntisymmetricTensors (Units.mk0 (2 : ℚ) two_ne_zero) 2 3 := by
  rw [← wordBasis_eq, ← wordBasis_eq, mem_iff]
  intro h
  have := (h 1 ![0, 0, 1]).2 (by decide)
  have hs : ![(0 : Fin 2), 0, 1] ∘ Equiv.swap (left (k := 3) 1) (right 1) = ![0, 1, 0] := by decide
  rw [hs] at this
  simp at this

/-- The square of a basis vector. -/
theorem square (q : Rˣ) {N : ℕ} (a : Fin N) :
    word ![a, a] ∈ qAntisymmetricTensors q N 2 ↔ (q : R) + ((q⁻¹ : Rˣ) : R) = 0 := by
  rw [← wordBasis_eq, mem_iff]
  constructor
  · intro h
    simpa using (h 0 ![a, a]).1 rfl
  · intro h i w
    rw [h]
    refine ⟨fun _ => zero_mul _, fun hw => ?_⟩
    have h1 : ![a, a] ≠ w := by
      rintro rfl
      fin_cases i
      exact lt_irrefl _ hw
    have h2 : ![a, a] ≠ w ∘ Equiv.swap (left i) (right i) := fun h => h1 (by
      rw [← comp_swap_swap w (left i) (right i), ← h]
      funext j
      fin_cases i
      fin_cases j <;> simp [left, right])
    simp [h1, h2]

/-- In the degree `N` the tensor with the coefficients of the quantum determinant. -/
theorem top_degree (q : Rˣ) (N : ℕ) :
    ∑ σ : Equiv.Perm (Fin N), (-((q⁻¹ : Rˣ) : R)) ^ QuantumGroup.inversions σ • word σ ∈
      qAntisymmetricTensors q N N := by
  simpa [wedge, wordBasis_eq] using wedge_mem q (OrderIso.refl (Fin N)).toOrderEmbedding

/-- For `q = 1` these are the antisymmetric tensors. -/
theorem one {N k : ℕ} (t : ⨂[R]^k (Fin N → R)) :
    t ∈ qAntisymmetricTensors 1 N k ↔ ∀ i : Fin (k - 1),
      PiTensorProduct.reindex R (fun _ => Fin N → R) (Equiv.swap (left i) (right i)) t = -t := by
  have key : ∀ i : Fin (k - 1),
      TensorPower.adjacentOperator R (Fin N → R) k i (QuantumGroup.jimboRMatrix 1 N) =
        (PiTensorProduct.reindex R (fun _ => Fin N → R)
          (Equiv.swap (left i) (right i))).toLinearMap := by
    intro i
    refine (wordBasis R N k).ext fun f => ?_
    have hf : (PiTensorProduct.reindex R (fun _ => Fin N → R) (Equiv.swap (left i) (right i)))
        (wordBasis R N k f) = wordBasis R N k (f ∘ Equiv.swap (left i) (right i)) := by
      rw [wordBasis_eq, wordBasis_eq, word, PiTensorProduct.reindex_tprod]
      rfl
    rw [adjacentOperator_wordBasis, LinearEquiv.coe_coe, hf]
    split_ifs with h
    · rw [Units.val_one, one_smul]
      congr 1
      funext j
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, h]
      · rw [h2, h]
      · rfl
    · simp
    · simp
  simp only [qAntisymmetricTensors, Submodule.mem_iInf, LinearMap.mem_ker, key]
  refine forall_congr' fun i => ?_
  simp [add_eq_zero_iff_eq_neg]

/-- In the degrees zero and one every tensor is `q`-antisymmetric. -/
theorem low_degree (q : Rˣ) (N : ℕ) :
    qAntisymmetricTensors q N 0 = ⊤ ∧ qAntisymmetricTensors q N 1 = ⊤ := by
  constructor <;> exact eq_top_iff.2 fun t _ => (mem_iff q t).2 fun i => i.elim0

end Published3.QAntisymmetricTensorsSanity
