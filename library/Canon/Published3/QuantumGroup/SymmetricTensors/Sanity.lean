/-
Tests for the q-symmetric tensors.
-/
import Canon.Lemmas.Links3.QuantumGroup.SymmetricTensors
import Canon.Published3.QuantumGroup.SymmetricTensors
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the `q`-symmetric tensors

* `finrank_eq`: the dimension in degree `k` is that of the `k`-th symmetric power.
* `degree_two`, `square`, `degree_three`: the tensors `e_a ⊗ e_b + q e_b ⊗ e_a` for `a < b` and
  `e_a ⊗ e_a`, and a tensor of degree three that is symmetric in the first two factors only.
* `one`: for `q = 1` these are the tensors that do not change when the factors are permuted.
* `low_degree`: in the degrees `0` and `1` there is no condition.
* `exists_basis`: the `q`-symmetrised tensors of words are a basis of the `q`-symmetric tensors,
  indexed by the multisets of letters.
* `symmetrised_pair`, `symmetrised_const`, `symmetrised_three`: some `q`-symmetrised tensors.
-/

namespace Published3.QSymmetricTensorsSanity

open QSymmetric WordCoordinates
open scoped TensorProduct

variable {R : Type*} [CommRing R]

/-- The dimension is that of the symmetric power. -/
theorem finrank_eq [Nontrivial R] (q : Rˣ) (N k : ℕ) :
    Module.finrank R (qSymmetricTensors q N k) = N.multichoose k := by
  rw [← (equivSym q N k).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Sym.card_sym_eq_multichoose, Fintype.card_fin]

/-- The `q`-symmetrised tensors are a basis of the `q`-symmetric tensors. -/
theorem exists_basis (q : Rˣ) (N k : ℕ) :
    ∃ b : Module.Basis (Sym (Fin N) k) R (qSymmetricTensors q N k),
      ∀ w : Fin k → Fin N, (b (letters w) : ⨂[R]^k (Fin N → R)) = qSymmetrisedTensor q w := by
  refine ⟨(Pi.basisFun R (Sym (Fin N) k)).map (equivSym q N k), fun w => ?_⟩
  classical
  rw [qSymmetrisedTensor_eq, Module.Basis.map_apply, Pi.basisFun_apply]
  rfl

/-- The tensor of a word. -/
noncomputable def word {N k : ℕ} (w : Fin k → Fin N) : ⨂[R]^k (Fin N → R) :=
  PiTensorProduct.tprod R fun j => Pi.single (w j) 1

/-- The tensors of the words are the basis used for the coordinates. -/
theorem wordBasis_eq {N k : ℕ} (w : Fin k → Fin N) : wordBasis R N k w = word w := by
  simp [wordBasis, word]

/-- The `q`-symmetrised tensor of a word of two different letters. -/
theorem symmetrised_pair (q : Rˣ) {N : ℕ} {a b : Fin N} (h : a < b) :
    qSymmetrisedTensor q ![a, b] = word ![a, b] + (q : R) • word ![b, a] := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hswap : ![a, b] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![b, a] := by
    funext j
    fin_cases j <;> simp
  have hne : ![a, b] ≠ ![b, a] := fun h' => h.ne (congrFun h' 0)
  have h0 : (Finset.univ.filter fun p : Fin 2 × Fin 2 =>
      p.1 < p.2 ∧ ![a, b] p.2 < ![a, b] p.1) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun p _ hp => ?_
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> simp_all [h.not_gt]
  have h1 : (Finset.univ.filter fun p : Fin 2 × Fin 2 =>
      p.1 < p.2 ∧ ![b, a] p.2 < ![b, a] p.1) = {(0, 1)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [h]
  rw [qSymmetrisedTensor, huniv, Finset.image_insert, Finset.image_singleton, hswap,
    Equiv.Perm.coe_one, Function.comp_id, Finset.sum_pair hne, h0, h1]
  simp [word]

/-- The `q`-symmetrised tensor of a word of equal letters. -/
theorem symmetrised_const (q : Rˣ) {N : ℕ} (k : ℕ) (a : Fin N) :
    qSymmetrisedTensor q (fun _ : Fin k => a) = word fun _ => a := by
  have h : (Finset.univ.image fun σ : Equiv.Perm (Fin k) => (fun _ => a) ∘ ⇑σ) =
      {fun _ : Fin k => a} := by
    ext v
    simp [Function.comp_def, eq_comm]
  rw [qSymmetrisedTensor, h, Finset.sum_singleton]
  simp [word]

/-- The `q`-symmetrised tensor of a word with a letter that occurs twice. -/
theorem symmetrised_three (q : Rˣ) :
    qSymmetrisedTensor q ![(0 : Fin 2), 1, 1] =
      word ![0, 1, 1] + (q : R) • word ![1, 0, 1] + ((q : R) ^ 2) • word ![1, 1, 0] := by
  have h : (Finset.univ.image fun σ : Equiv.Perm (Fin 3) => ![(0 : Fin 2), 1, 1] ∘ ⇑σ) =
      {![0, 1, 1], ![1, 0, 1], ![1, 1, 0]} := by decide
  rw [qSymmetrisedTensor, h, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2 ∧
      ![(0 : Fin 2), 1, 1] p.2 < ![(0 : Fin 2), 1, 1] p.1).card = 0 by decide,
    show (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2 ∧
      ![(1 : Fin 2), 0, 1] p.2 < ![(1 : Fin 2), 0, 1] p.1).card = 1 by decide,
    show (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2 ∧
      ![(1 : Fin 2), 1, 0] p.2 < ![(1 : Fin 2), 1, 0] p.1).card = 2 by decide,
    pow_zero, one_smul, pow_one, add_assoc]
  rfl

/-- In degree two, for different letters. -/
theorem degree_two (q : Rˣ) {N : ℕ} {a b : Fin N} (h : a < b) :
    word ![a, b] + (q : R) • word ![b, a] ∈ qSymmetricTensors q N 2 := by
  obtain ⟨e, he⟩ := exists_basis q N 2
  rw [← symmetrised_pair q h, ← he]
  exact (e _).2

/-- The square of a basis vector. -/
theorem square (q : Rˣ) {N : ℕ} (a : Fin N) :
    (word fun _ : Fin 2 => a) ∈ qSymmetricTensors q N 2 := by
  obtain ⟨e, he⟩ := exists_basis q N 2
  rw [← symmetrised_const q 2 a, ← he]
  exact (e _).2

/-- The braiding of the last two factors counts as well. -/
theorem degree_three : word ![0, 1, 0] + (2 : ℚ) • word ![1, 0, 0] ∉
    qSymmetricTensors (Units.mk0 (2 : ℚ) two_ne_zero) 2 3 := by
  rw [← wordBasis_eq, ← wordBasis_eq, mem_iff]
  intro h
  have := h 1 ![0, 0, 1] (by decide)
  have hs : ![(0 : Fin 2), 0, 1] ∘ Equiv.swap (left (k := 3) 1) (right 1) = ![0, 1, 0] := by decide
  rw [hs] at this
  simp at this

/-- For `q = 1` these are the symmetric tensors. -/
theorem one {N k : ℕ} (t : ⨂[R]^k (Fin N → R)) :
    t ∈ qSymmetricTensors 1 N k ↔ ∀ σ : Equiv.Perm (Fin k),
      PiTensorProduct.reindex R (fun _ => Fin N → R) σ t = t := by
  have key : ∀ (σ : Equiv.Perm (Fin k)) (w : Fin k → Fin N),
      (wordBasis R N k).repr (PiTensorProduct.reindex R (fun _ => Fin N → R) σ t) w =
        (wordBasis R N k).repr t (w ∘ σ) := by
    intro σ w
    have : ((wordBasis R N k).coord w).comp
        (PiTensorProduct.reindex R (fun _ => Fin N → R) σ).toLinearMap =
          (wordBasis R N k).coord (w ∘ σ) := by
      refine (wordBasis R N k).ext fun f => ?_
      have hf : PiTensorProduct.reindex R (fun _ => Fin N → R) σ (wordBasis R N k f) =
          wordBasis R N k (f ∘ σ.symm) := by
        rw [wordBasis_eq, wordBasis_eq, word, PiTensorProduct.reindex_tprod]
        rfl
      have hw : f ∘ σ.symm = w ↔ f = w ∘ σ := by
        rw [Equiv.comp_symm_eq]
      simp [hf, Finsupp.single_apply, hw]
    exact LinearMap.congr_fun this t
  rw [mem_iff_perm]
  simp only [inv_one, one_pow, Units.val_one, one_mul]
  refine forall_congr' fun σ => ?_
  rw [← (wordBasis R N k).repr.injective.eq_iff, Finsupp.ext_iff]
  simp only [key]

/-- In the degrees zero and one every tensor is `q`-symmetric. -/
theorem low_degree (q : Rˣ) (N : ℕ) :
    qSymmetricTensors q N 0 = ⊤ ∧ qSymmetricTensors q N 1 = ⊤ := by
  constructor <;> exact eq_top_iff.2 fun t _ => (mem_iff q t).2 fun i => i.elim0

end Published3.QSymmetricTensorsSanity
