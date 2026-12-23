import Canon.Lemmas.Links.QuantumGroup.PositiveComponent
import Canon.Lemmas.QuantumGroup.GeneratorNonzero
import Canon.Published.QuantumGroup.PositiveComponent
import Mathlib.Data.Fintype.List

/-!
# Tests for the root components of the positive part of a quantum group

The components multiply and together fill the positive part. When `q` is no root of unity and the
simple roots are linearly independent on the torus part, they are independent, of finite dimension,
and spanned by the products of the `E_i` of a given content. This is so for the weight lattice of
every Cartan datum, and in rank one the components are the lines of the powers of `E`.
-/

namespace Published.QuantumGroup.PositiveComponentTest

open _root_.QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  {R : LatticeDatum C Λ}

/-- Property: the generator `E_i` has the weight `α_i`. -/
theorem E_mem_positiveComponent (i : I) :
    Uq.E k q R i ∈ positiveComponent k q R (Finsupp.single i 1) :=
  QuantumGroup.E_mem_positiveComponent i

/-- Property: products of elements of weights `μ` and `ν` have the weight `μ + ν`. -/
theorem mul_mem_positiveComponent {μ ν : I →₀ ℕ} {x y : Uq k q R}
    (hx : x ∈ positiveComponent k q R μ) (hy : y ∈ positiveComponent k q R ν) :
    x * y ∈ positiveComponent k q R (μ + ν) :=
  QuantumGroup.mul_mem_positiveComponent hx hy

/-- Property: together the components fill the positive part. -/
theorem iSup_positiveComponent :
    ⨆ μ, positiveComponent k q R μ = Subalgebra.toSubmodule (Uq.posPart k q R) := by
  classical
  refine le_antisymm (iSup_le fun μ x hx => hx.1) ?_
  rw [posPart_eq_span, Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  exact Submodule.mem_iSup_of_mem _ (prod_mem_positiveComponent l)

/-- Example: for every Cartan datum the simple roots are linearly independent on the weight
lattice. -/
theorem linearIndependent_weightLattice (C : CartanDatum I) :
    LinearIndependent ℤ (LatticeDatum.weightLattice C).pairing :=
  linearIndependent_weightLattice_pairing C

section Graded

variable (hq : ¬ IsOfFinOrder q) (hR : LinearIndependent ℤ R.pairing)

include hq hR

/-- Property: the components of different weights are independent. -/
theorem iSupIndep_positiveComponent : iSupIndep (positiveComponent k q R) :=
  QuantumGroup.iSupIndep_positiveComponent hq hR

/-- Property: the components have finite dimension. -/
theorem finite_positiveComponent (μ : I →₀ ℕ) : Module.Finite k (positiveComponent k q R μ) := by
  classical
  rw [positiveComponent_eq_span hq hR]
  have hfin : {l : List I | ∀ i, l.count i = μ i}.Finite := by
    refine (Finsupp.toMultiset μ).lists.finite_toSet.subset fun l hl =>
      (Multiset.mem_lists_iff _ _).2 (Multiset.ext.2 fun i => ?_)
    simp [hl i]
  refine Module.Finite.span_of_finite k ((hfin.image fun l => (l.map (Uq.E k q R)).prod).subset ?_)
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, hl, rfl⟩

/-- Value: the component of weight `0` is the line of the unit. -/
theorem positiveComponent_zero : positiveComponent k q R 0 = k ∙ (1 : Uq k q R) := by
  classical
  rw [positiveComponent_eq_span hq hR]
  congr 1
  refine Set.ext fun x => ⟨?_, fun hx => ⟨[], by simp, by simpa using hx⟩⟩
  rintro ⟨l, hl, rfl⟩
  rw [List.eq_nil_iff_forall_not_mem.2 fun i hi => absurd (hl i) (List.count_pos_iff.2 hi).ne']
  simp

/-- Value: the component of a simple root `α_i` is the line of the generator `E_i`, and more
generally that of `n α_i` is the line of `E_i ^ n`. -/
theorem positiveComponent_single (i : I) (n : ℕ) :
    positiveComponent k q R (Finsupp.single i n) = k ∙ Uq.E k q R i ^ n := by
  classical
  rw [positiveComponent_eq_span hq hR]
  congr 1
  refine Set.ext fun x => ⟨?_, fun hx => ⟨List.replicate n i, fun j => ?_, by simpa using hx⟩⟩
  · rintro ⟨l, hl, rfl⟩
    have h : l = List.replicate n i := by
      refine List.perm_replicate.1 (List.perm_iff_count.2 fun j => ?_)
      rw [hl, List.count_replicate, Finsupp.single_apply]
      simp [beq_iff_eq]
    simp [h]
  · rw [List.count_replicate, Finsupp.single_apply]
    simp [beq_iff_eq]

/-- Non-example: the generators do not have weight `0`. -/
theorem E_notMem_positiveComponent_zero (i : I) : Uq.E k q R i ∉ positiveComponent k q R 0 := by
  have hd : C.d i ≠ 0 := (C.d_pos i).ne'
  have h0 : Uq.E k q R i ≠ 0 := by
    refine Uq.E_ne_zero_of_root_ne_neg k q R i (fun h => hq ?_) fun h => hd ?_
    · have h1 : q ^ C.d i = (q ^ C.d i)⁻¹ := Units.ext (sub_eq_zero.1 h)
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨C.d i + C.d i, by positivity, ?_⟩
      rw [pow_add]
      exact mul_eq_one_iff_eq_inv.2 h1
    · have h1 := congrArg (R.pairing i) h
      rw [map_neg, R.pairing_root, C.cartan_diag] at h1
      have := C.d_pos i
      omega
  intro h
  refine h0 (Submodule.disjoint_def.1 ((iSupIndep_positiveComponent hq hR).pairwiseDisjoint
    (i := 0) (j := Finsupp.single i 1) fun h1 => ?_) _ h (E_mem_positiveComponent i))
  simpa using DFunLike.congr_fun h1 i

/-- Non-example: the element `K_h` of the torus part commutes with the torus, but it does not lie in
`U⁺_0` for `h ≠ 0`. -/
theorem K_notMem_positiveComponent_zero {h : Λ} (hh : h ≠ 0) :
    Uq.K k q R h ∉ positiveComponent k q R 0 := by
  have h1 := (Uq.linearIndependent_K k q R).notMem_span_image (s := {0}) (x := h) (by simpa using hh)
  rwa [Set.image_singleton, Uq.K_zero, ← positiveComponent_zero hq hR] at h1

end Graded

end Published.QuantumGroup.PositiveComponentTest
