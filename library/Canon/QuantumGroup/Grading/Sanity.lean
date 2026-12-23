/-
Tests for the grading of a quantum group by the lattice of its torus part.
-/
import Canon.QuantumGroup.Grading
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.HopfRelations
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Tests for the grading of `U_q(𝔤)`

* The generators are homogeneous: `E i` of degree `α_i`, `F i` of degree `-α_i`, `K ν` and `1`
  of degree `0`; products of homogeneous elements are homogeneous of the sum of the degrees,
  and every element is a sum of homogeneous elements.
* The parts are independent, so parts of different degrees meet in `0`, and they make
  `U_q(𝔤)` a graded algebra.
* A homogeneous element `x` of degree `μ` satisfies `K_i x = q^(α_i, μ) x K_i`; hence parts of
  degrees that some `K_i` tells apart meet in `0`.
* On the root lattice a homogeneous element `x` of degree `μ` satisfies the source's formula
  `K_γ x = q^(γ, μ) x K_γ` for every `γ`, with `(γ, μ) = ∑ i, μ_i (α_i, γ)`.
* In rank one, for `q_i⁴ ≠ 1`, the generator `E` is not of degree `0` and not of the degree
  of `F`.
-/

namespace QuantumGroup

namespace GradingSanity

open Uq

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- A product of generators is homogeneous of the sum of their degrees. -/
theorem prod_generator_mem (l : List (I ⊕ I ⊕ Λ)) :
    (l.map (generator k q R)).prod ∈ gradedPart k q R (l.map (symbolDegree R)).sum :=
  Submodule.subset_span ⟨l, rfl, rfl⟩

/-- `E i` is homogeneous of degree `α_i`. -/
theorem E_mem (i : I) : E k q R i ∈ gradedPart k q R (R.root i) := by
  have h := prod_generator_mem (k := k) (q := q) (R := R) [Sum.inl i]
  simpa [generator, symbolDegree] using h

/-- `F i` is homogeneous of degree `-α_i`. -/
theorem F_mem (i : I) : F k q R i ∈ gradedPart k q R (-R.root i) := by
  have h := prod_generator_mem (k := k) (q := q) (R := R) [Sum.inr (Sum.inl i)]
  simpa [generator, symbolDegree] using h

/-- `K ν` is homogeneous of degree `0`. -/
theorem K_mem (ν : Λ) : K k q R ν ∈ gradedPart k q R 0 := by
  have h := prod_generator_mem (k := k) (q := q) (R := R) [Sum.inr (Sum.inr ν)]
  simpa [generator, symbolDegree] using h

/-- The unit is homogeneous of degree `0`. -/
theorem one_mem : (1 : Uq k q R) ∈ gradedPart k q R 0 := by
  have h := prod_generator_mem (k := k) (q := q) (R := R) []
  simpa using h

/-- The product of homogeneous elements of degrees `μ` and `ν` is homogeneous of degree
`μ + ν`. -/
theorem mul_mem {μ ν : Λ} {x y : Uq k q R} (hx : x ∈ gradedPart k q R μ)
    (hy : y ∈ gradedPart k q R ν) : x * y ∈ gradedPart k q R (μ + ν) := by
  have h : Submodule.map₂ (LinearMap.mul k (Uq k q R)) (gradedPart k q R μ)
      (gradedPart k q R ν) ≤ gradedPart k q R (μ + ν) := by
    unfold gradedPart
    rw [Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨_, ⟨l₁, rfl, rfl⟩, _, ⟨l₂, rfl, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨l₁ ++ l₂, ?_, ?_⟩
    · rw [List.map_append, List.sum_append]
    · rw [List.map_append, List.prod_append]
      rfl
  exact h (Submodule.apply_mem_map₂ _ hx hy)

/-- Every element of `U_q(𝔤)` is a sum of homogeneous elements. -/
theorem iSup_gradedPart : ⨆ μ, gradedPart k q R μ = ⊤ := by
  suffices h : ∀ x : Uq k q R, x ∈ ⨆ μ, gradedPart k q R μ from eq_top_iff.mpr fun x _ => h x
  intro x
  induction x using Uq.induction_on with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 0 one_mem)
  | E i => exact Submodule.mem_iSup_of_mem _ (E_mem i)
  | F i => exact Submodule.mem_iSup_of_mem _ (F_mem i)
  | K ν => exact Submodule.mem_iSup_of_mem _ (K_mem ν)
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | mul x y hx hy =>
    refine Submodule.iSup_induction (gradedPart k q R) (motive := fun x => x * y ∈ _) hx
      (fun μ a ha => ?_) (by simp) (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
    refine Submodule.iSup_induction (gradedPart k q R) (motive := fun y => a * y ∈ _) hy
      (fun ν b hb => ?_) (by simp) (fun b c hb hc => by rw [mul_add]; exact add_mem hb hc)
    exact Submodule.mem_iSup_of_mem _ (mul_mem ha hb)

/-- The homogeneous parts are independent: each meets the span of the others in `0`. -/
theorem iSupIndep_gradedPart : iSupIndep (gradedPart k q R) :=
  Uq.iSupIndep_gradedPart k q R

/-- An element that is homogeneous of two different degrees is zero. -/
theorem eq_zero_of_mem_of_mem_of_ne {μ ν : Λ} (h : μ ≠ ν) {x : Uq k q R}
    (hμ : x ∈ gradedPart k q R μ) (hν : x ∈ gradedPart k q R ν) : x = 0 :=
  ((Uq.iSupIndep_gradedPart k q R).pairwiseDisjoint h).le_bot ⟨hμ, hν⟩

/-- The homogeneous parts make `U_q(𝔤)` an algebra graded by the group `Λ`. -/
theorem nonempty_gradedAlgebra [DecidableEq Λ] : Nonempty (GradedAlgebra (gradedPart k q R)) :=
  Uq.nonempty_gradedAlgebra_gradedPart k q R

/-- The commutator `E i * F i - F i * E i` is homogeneous of degree `0`. -/
theorem E_mul_F_sub_mem (i : I) :
    E k q R i * F k q R i - F k q R i * E k q R i ∈ gradedPart k q R 0 := by
  have h1 := mul_mem (E_mem (k := k) (q := q) (R := R) i) (F_mem i)
  have h2 := mul_mem (F_mem (k := k) (q := q) (R := R) i) (E_mem i)
  rw [add_neg_cancel] at h1
  rw [neg_add_cancel] at h2
  exact sub_mem h1 h2

/-- Conjugation by `K_i` on a generator: `K_i x = q^(α_i, deg x) x K_i`. -/
theorem K_root_mul_generator (i : I) (s : I ⊕ I ⊕ Λ) :
    K k q R (R.root i) * generator k q R s =
      ((q ^ R.pairing i (symbolDegree R s) : kˣ) : k) •
        (generator k q R s * K k q R (R.root i)) := by
  rcases s with j | j | ν
  · simp only [generator, symbolDegree, Sum.elim_inl]
    rw [K_mul_E, pairing_root_comm]
  · simp only [generator, symbolDegree, Sum.elim_inl, Sum.elim_inr]
    rw [K_mul_F, map_neg, pairing_root_comm]
  · simp only [generator, symbolDegree, Sum.elim_inr]
    rw [map_zero, zpow_zero, Units.val_one, one_smul, K_mul_K, K_mul_K, add_comm]

/-- A homogeneous element `x` of degree `μ` satisfies `K_i x = q^(α_i, μ) x K_i`, where
`(α_i, μ)` is the pairing of `μ` with the `i`-th simple root. -/
theorem K_root_mul_of_mem (i : I) {μ : Λ} {x : Uq k q R} (hx : x ∈ gradedPart k q R μ) :
    K k q R (R.root i) * x = ((q ^ R.pairing i μ : kˣ) : k) • (x * K k q R (R.root i)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    induction l with
    | nil => simp
    | cons s l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, ← mul_assoc,
        K_root_mul_generator, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul,
        map_add, zpow_add, Units.val_mul, mul_assoc]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, hx, hy, add_mul, smul_add]
  | smul a x _ hx => rw [mul_smul_comm, hx, smul_mul_assoc, smul_comm]

/-- Two parts whose degrees some `K_i` tells apart meet in `0`. -/
theorem eq_zero_of_mem_of_mem (i : I) {μ ν : Λ}
    (h : q ^ R.pairing i μ ≠ q ^ R.pairing i ν) {x : Uq k q R}
    (hμ : x ∈ gradedPart k q R μ) (hν : x ∈ gradedPart k q R ν) : x = 0 := by
  have h1 := K_root_mul_of_mem i hμ
  rw [K_root_mul_of_mem i hν] at h1
  have h2 : (((q ^ R.pairing i ν : kˣ) : k) - ((q ^ R.pairing i μ : kˣ) : k)) •
      (x * K k q R (R.root i)) = 0 := by
    rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact absurd (Units.ext (sub_eq_zero.mp h3)).symm h
  · have h4 := congrArg (· * K k q R (-R.root i)) h3
    simpa [mul_assoc, K_mul_K_neg] using h4

end General

section RootLattice

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- Conjugation by `K_γ` on a generator of the quantum group of the root lattice:
`K_γ x = q^(γ, deg x) x K_γ`, where `(γ, μ) = ∑ i, μ_i (α_i, γ)`. -/
theorem K_mul_generator_rootLattice (γ : I →₀ ℤ) (s : I ⊕ I ⊕ (I →₀ ℤ)) :
    K k q (RootDatum.rootLattice C) γ * generator k q (RootDatum.rootLattice C) s =
      ((q ^ ((symbolDegree (RootDatum.rootLattice C) s).sum
          fun i n => n * (RootDatum.rootLattice C).pairing i γ) : kˣ) : k) •
        (generator k q (RootDatum.rootLattice C) s * K k q (RootDatum.rootLattice C) γ) := by
  have hroot : ∀ j, (RootDatum.rootLattice C).root j = Finsupp.single j 1 := fun _ => rfl
  rcases s with j | j | ν
  · simp only [generator, symbolDegree, Sum.elim_inl]
    rw [K_mul_E, hroot, Finsupp.sum_single_index (zero_mul _), one_mul]
  · simp only [generator, symbolDegree, Sum.elim_inl, Sum.elim_inr]
    rw [K_mul_F, hroot, ← Finsupp.single_neg, Finsupp.sum_single_index (zero_mul _), neg_one_mul]
  · simp only [generator, symbolDegree, Sum.elim_inr]
    rw [Finsupp.sum_zero_index, zpow_zero, Units.val_one, one_smul, K_mul_K, K_mul_K, add_comm]

/-- The source's formula for the grading by the root lattice: a homogeneous element `x` of
degree `μ` satisfies `K_γ x = q^(γ, μ) x K_γ` for every `γ` in the root lattice, where
`(γ, μ) = ∑ i, μ_i (α_i, γ)` is the pairing of `γ` and `μ`. -/
theorem K_mul_of_mem_rootLattice (γ : I →₀ ℤ) {μ : I →₀ ℤ}
    {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ gradedPart k q (RootDatum.rootLattice C) μ) :
    K k q (RootDatum.rootLattice C) γ * x =
      ((q ^ (μ.sum fun i n => n * (RootDatum.rootLattice C).pairing i γ) : kˣ) : k) •
        (x * K k q (RootDatum.rootLattice C) γ) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    induction l with
    | nil => simp
    | cons s l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, ← mul_assoc,
        K_mul_generator_rootLattice, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul,
        Finsupp.sum_add_index' (fun i => zero_mul _) (fun i m n => add_mul m n _), zpow_add,
        Units.val_mul, mul_assoc]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, hx, hy, add_mul, smul_add]
  | smul a x _ hx => rw [mul_smul_comm, hx, smul_mul_assoc, smul_comm]

end RootLattice

section RankOne

variable {I : Type*} [Unique I] {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I}

/-- In rank one, on the root lattice and for `q_i⁴ ≠ 1`, the generator `E` is not homogeneous
of degree `0`. -/
theorem E_notMem_gradedPart_zero (hq : (q ^ C.d default) ^ 4 ≠ 1) (i : I) :
    E k q (RootDatum.rootLattice C) i ∉ gradedPart k q (RootDatum.rootLattice C) 0 := by
  intro h0
  refine E_ne_zero_rootLattice q (val_sub_val_inv_ne_zero_of_pow_four_ne_one hq) i
    (eq_zero_of_mem_of_mem i ?_ (E_mem i) h0)
  rw [pairing_root_self, map_zero, zpow_zero, Unique.eq_default i]
  intro h1
  exact hq (by rw [pow_four_eq_zpow, h1, one_zpow])

/-- In rank one, on the root lattice and for `q_i⁴ ≠ 1`, the generator `E` is not homogeneous
of the degree `-α` of `F`. -/
theorem E_notMem_gradedPart_neg_root (hq : (q ^ C.d default) ^ 4 ≠ 1) (i : I) :
    E k q (RootDatum.rootLattice C) i ∉
      gradedPart k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) := by
  intro h0
  refine E_ne_zero_rootLattice q (val_sub_val_inv_ne_zero_of_pow_four_ne_one hq) i
    (eq_zero_of_mem_of_mem i ?_ (E_mem i) h0)
  rw [map_neg, pairing_root_self, Unique.eq_default i]
  intro h1
  refine hq ?_
  rw [pow_four_eq_zpow, zpow_two]
  nth_rewrite 2 [h1]
  rw [zpow_neg, mul_inv_cancel]

end RankOne

end GradingSanity

end QuantumGroup
