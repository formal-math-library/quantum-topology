import Canon.Lemmas.GradedAlgebra.PiAlgebraExamples
import Canon.Lemmas.GradedAlgebra.TensorPieces
import Canon.RingTheory.GradedAlgebra.GroupGraded
import Canon.RingTheory.GradedAlgebra.PiAlgebra
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for `π`-algebras

* The pieces of a `π`-algebra form an internal direct sum; two pieces of different degrees meet
  in zero, and the unit lies in no piece but `L_1`.
* The underlying module is projective, and finitely generated if `π` is finite.
* A non-zero product of elements of degrees `α` and `β` has no degree but `α * β`; powers of an
  element of degree `α` have the degrees `α ^ n`; the piece `L_1` is a subalgebra; the inverse
  of an invertible element of degree `α` has degree `α⁻¹`.
* Examples: the group algebra `K[π]` with the pieces `K α`, each free of rank one, and a
  finitely generated projective algebra placed in degree `1`.
* What fails: two different pieces cannot both be everything; `ℚ[X]` underlies no `π`-algebra
  over `ℚ` for a finite group `π`, and `ℤ / 2` underlies no `π`-algebra over `ℤ`, as the
  underlying group of such an algebra has no element of order two.
* The pieces of a `π`-algebra satisfy the predicate `IsGroupGradedAlgebra`, and conversely.
-/

namespace PiAlgebraSanity

section Laws

variable {π : Type*} [Group π] {K : Type*} [CommRing K]

/-- Property. The pieces of a `π`-algebra form an internal direct sum. -/
theorem isInternal_piece [DecidableEq π] (A : PiAlgebra π K) : DirectSum.IsInternal A.piece :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top A.independent A.iSup_piece

/-- Property. Two pieces of different degrees meet in zero. -/
theorem disjoint_piece (A : PiAlgebra π K) {α β : π} (h : α ≠ β) :
    Disjoint (A.piece α) (A.piece β) :=
  A.independent.pairwiseDisjoint h

/-- Property. In a non-zero `π`-algebra the unit lies in no piece but `L_1`. -/
theorem one_notMem_piece (A : PiAlgebra π K) [Nontrivial A.Carrier] {α : π} (h : α ≠ 1) :
    (1 : A.Carrier) ∉ A.piece α := fun h1 =>
  one_ne_zero (Submodule.disjoint_def.1 (disjoint_piece A h) 1 h1 A.one_mem)

/-- Property. If `π` is finite, the underlying module of a `π`-algebra is finitely
generated. -/
theorem finite_carrier [Finite π] (A : PiAlgebra π K) : Module.Finite K A.Carrier := by
  rw [Module.finite_def, ← A.iSup_piece]
  exact Submodule.fg_iSup _ fun α => Module.Finite.iff_fg.1 (A.finite α)

/-- Property. The underlying module of a `π`-algebra is projective. -/
theorem projective_carrier (A : PiAlgebra π K) : Module.Projective K A.Carrier := by
  classical
  have : Module.Projective K (Π₀ α, A.piece α) := inferInstance
  exact Module.Projective.of_equiv
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap A.piece) (isInternal_piece A))

/-- Property. A non-zero product of elements of the degrees `α` and `β` lies in no piece but
the one of degree `α * β`. -/
theorem eq_mul_of_mul_mem (A : PiAlgebra π K) {α β γ : π} {a b : A.Carrier}
    (ha : a ∈ A.piece α) (hb : b ∈ A.piece β) (hab : a * b ∈ A.piece γ) (h0 : a * b ≠ 0) :
    γ = α * β := by
  by_contra h
  exact h0 (Submodule.disjoint_def.1 (disjoint_piece A h) _ hab (A.mul_mem ha hb))

/-- Property. The powers of an element of degree `α` have the degrees `α ^ n`. -/
theorem pow_mem_piece (A : PiAlgebra π K) {α : π} {a : A.Carrier} (ha : a ∈ A.piece α) (n : ℕ) :
    a ^ n ∈ A.piece (α ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact A.one_mem
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact A.mul_mem ih ha

/-- Property. The piece `L_1` is a subalgebra. -/
theorem exists_subalgebra_piece_one (A : PiAlgebra π K) :
    ∃ S : Subalgebra K A.Carrier, Subalgebra.toSubmodule S = A.piece 1 :=
  ⟨(A.piece 1).toSubalgebra A.one_mem fun _ _ ha hb => by
    simpa using A.mul_mem ha hb, rfl⟩

/-- Property. The inverse of an invertible element of degree `α` has degree `α⁻¹`: here the
inverses of the group `π` are used. -/
theorem inv_mem_piece (A : PiAlgebra π K) {α : π} (u : A.Carrierˣ)
    (hu : (u : A.Carrier) ∈ A.piece α) : ((u⁻¹ : A.Carrierˣ) : A.Carrier) ∈ A.piece α⁻¹ := by
  obtain ⟨r₁, hr₁, hr₁0⟩ := Submodule.exists_retraction_of_iSupIndep A.independent A.iSup_piece 1
  obtain ⟨r, hr, hr0⟩ :=
    Submodule.exists_retraction_of_iSupIndep A.independent A.iSup_piece α⁻¹
  have key : ∀ x : A.Carrier, (r₁ ((u : A.Carrier) * x) : A.Carrier) = u * (r x : A.Carrier) := by
    intro x
    have hx : x ∈ ⨆ β, A.piece β := A.iSup_piece ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ h₁ h₂ => simp [mul_add, h₁, h₂]
    | mem β x hx =>
      by_cases hβ : β = α⁻¹
      · subst hβ
        have h1 : (u : A.Carrier) * x ∈ A.piece 1 := by simpa using A.mul_mem hu hx
        have e1 : r₁ ((u : A.Carrier) * x) = ⟨(u : A.Carrier) * x, h1⟩ :=
          LinearMap.congr_fun hr₁ ⟨_, h1⟩
        have e2 : r x = ⟨x, hx⟩ := LinearMap.congr_fun hr ⟨x, hx⟩
        rw [e1, e2]
      · have h1 : α * β ≠ 1 := fun h => hβ (eq_inv_of_mul_eq_one_right h)
        have e1 : r₁ ((u : A.Carrier) * x) = 0 :=
          LinearMap.congr_fun (hr₁0 (α * β) h1) ⟨_, A.mul_mem hu hx⟩
        have e2 : r x = 0 := LinearMap.congr_fun (hr0 β hβ) ⟨x, hx⟩
        rw [e1, e2]
        simp
  have h1 := key ((u⁻¹ : A.Carrierˣ) : A.Carrier)
  rw [Units.mul_inv] at h1
  have e1 : r₁ (1 : A.Carrier) = ⟨1, A.one_mem⟩ := LinearMap.congr_fun hr₁ ⟨1, A.one_mem⟩
  rw [e1] at h1
  have h2 : ((u⁻¹ : A.Carrierˣ) : A.Carrier) =
      (r ((u⁻¹ : A.Carrierˣ) : A.Carrier) : A.Carrier) := by
    have := congrArg (fun y => ((u⁻¹ : A.Carrierˣ) : A.Carrier) * y) h1
    simpa [← mul_assoc] using this
  rw [h2]
  exact (r _).2

end Laws

section Examples

variable (π : Type*) [Group π] (K : Type*) [CommRing K]

/-- Example. In the group algebra `K[π]`, with the pieces `K α`, the element `a • α` has the
degree `α`. -/
theorem single_mem_piece_groupAlgebra (α : π) (a : K) :
    (MonoidAlgebra.single α a : MonoidAlgebra K π) ∈ (PiAlgebra.groupAlgebra π K).piece α :=
  ⟨a, rfl⟩

/-- Value. Every element of degree `α` of the group algebra is a multiple of `α`. -/
theorem exists_eq_single_of_mem_piece_groupAlgebra {α : π} {x : MonoidAlgebra K π}
    (hx : x ∈ (PiAlgebra.groupAlgebra π K).piece α) : ∃ a : K, x = MonoidAlgebra.single α a := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a, rfl⟩

/-- Value. Over a non-zero ring every piece of the group algebra is free of rank one. -/
theorem finrank_piece_groupAlgebra [Nontrivial K] (α : π) :
    Module.finrank K ((PiAlgebra.groupAlgebra π K).piece α) = 1 :=
  ((MonoidAlgebra.rangeLsingleEquiv K π α).finrank_eq).symm.trans (Module.finrank_self K)

/-- Value. In the group algebra the product of the elements `α` and `β` of `π` is the element
`α * β`, of degree `α * β`, and it is not zero over a non-zero ring. -/
theorem single_mul_single_mem_piece_groupAlgebra [Nontrivial K] (α β : π) :
    (MonoidAlgebra.single α 1 * MonoidAlgebra.single β 1 : MonoidAlgebra K π) ∈
        (PiAlgebra.groupAlgebra π K).piece (α * β) ∧
      (MonoidAlgebra.single α 1 * MonoidAlgebra.single β 1 : MonoidAlgebra K π) ≠ 0 := by
  rw [MonoidAlgebra.single_mul_single, one_mul]
  exact ⟨⟨1, rfl⟩, fun h => one_ne_zero (MonoidAlgebra.single_eq_zero.1 h)⟩

/-- Example. A finitely generated projective algebra placed in degree `1`: its piece of degree
`1` is everything. -/
theorem piece_one_concentrated (A : Type*) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Projective K A] : (PiAlgebra.concentrated π K A).piece 1 = ⊤ :=
  iSup_pos rfl

/-- Value. The other pieces of an algebra placed in degree `1` are zero. -/
theorem piece_concentrated_of_ne (A : Type*) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Projective K A] {α : π} (h : α ≠ 1) : (PiAlgebra.concentrated π K A).piece α = ⊥ :=
  iSup_neg h

end Examples

section Failures

variable {π : Type*} [Group π] {K : Type*} [CommRing K]

/-- Counterexample. In a non-zero `π`-algebra two pieces of different degrees are not both
everything: the trivial decomposition with every piece equal to `L` is not a grading. -/
theorem not_piece_eq_top_and_piece_eq_top (A : PiAlgebra π K) [Nontrivial A.Carrier] {α β : π}
    (h : α ≠ β) : ¬ (A.piece α = ⊤ ∧ A.piece β = ⊤) := by
  rintro ⟨hα, hβ⟩
  have h0 := Submodule.disjoint_def.1 (disjoint_piece A h) (1 : A.Carrier)
    (hα ▸ Submodule.mem_top) (hβ ▸ Submodule.mem_top)
  exact one_ne_zero h0

/-- Counterexample. The polynomial algebra `ℚ[X]`, which is not finitely generated as a module,
underlies no `π`-algebra over `ℚ` for a finite group `π`. -/
theorem not_nonempty_linearEquiv_polynomial [Finite π] (A : PiAlgebra π ℚ) :
    ¬ Nonempty (A.Carrier ≃ₗ[ℚ] Polynomial ℚ) := by
  rintro ⟨e⟩
  have := finite_carrier A
  exact Polynomial.not_finite (R := ℚ) (Module.Finite.equiv e)

/-- Property. Over a domain of characteristic zero the underlying group of a `π`-algebra has
no element of order two, as a projective module has none. -/
theorem eq_zero_of_add_self_eq_zero [IsDomain K] [CharZero K] (A : PiAlgebra π K)
    {x : A.Carrier} (h : x + x = 0) : x = 0 := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (projective_carrier A)
  have h2 : s x + s x = 0 := by rw [← map_add, h, map_zero]
  have h1 : s x = 0 := by
    ext a
    have h4 := DFunLike.congr_fun h2 a
    rw [Finsupp.add_apply, Finsupp.zero_apply, ← two_mul] at h4
    exact (mul_eq_zero.1 h4).resolve_left two_ne_zero
  have h3 := LinearMap.congr_fun hs x
  rw [LinearMap.comp_apply, h1, map_zero] at h3
  exact h3.symm

/-- Counterexample. The ring `ℤ / 2`, which is not a projective `ℤ`-module, underlies no
`π`-algebra over `ℤ`, not even as a group. -/
theorem not_nonempty_addEquiv_zmod_two (A : PiAlgebra π ℤ) :
    ¬ Nonempty (A.Carrier ≃+ ZMod 2) := by
  rintro ⟨e⟩
  have h : e.symm 1 = 0 := eq_zero_of_add_self_eq_zero A (by
    rw [← map_add, show (1 : ZMod 2) + 1 = 0 from by decide, map_zero])
  have h1 : (1 : ZMod 2) = 0 := by rw [← e.apply_symm_apply 1, h, map_zero]
  exact absurd h1 (by decide)

end Failures

section Link

universe u v w

variable {π : Type u} [Group π] {K : Type v} [CommRing K]

/-- Link. The pieces of a `π`-algebra satisfy the predicate `IsGroupGradedAlgebra` on families
of submodules of an algebra. -/
theorem isGroupGradedAlgebra_piece (A : PiAlgebra π K) : IsGroupGradedAlgebra A.piece where
  independent := A.independent
  iSup_eq_top := A.iSup_piece
  one_mem := A.one_mem
  mul_mem _ _ _ _ ha hb := A.mul_mem ha hb
  projective := A.projective
  finite := A.finite

/-- Link. Conversely a family of submodules of an algebra `L` that satisfies
`IsGroupGradedAlgebra` is the family of the pieces of a `π`-algebra with the underlying algebra
`L`. -/
theorem exists_piAlgebra_of_isGroupGradedAlgebra {L : Type w} [Ring L] [Algebra K L]
    {𝒜 : π → Submodule K L} (h : IsGroupGradedAlgebra 𝒜) :
    ∃ (A : PiAlgebra.{u, v, w} π K) (e : A.Carrier ≃ₐ[K] L),
      ∀ α, (A.piece α).map e.toLinearMap = 𝒜 α :=
  ⟨{ Carrier := L
     piece := 𝒜
     independent := h.independent
     iSup_piece := h.iSup_eq_top
     finite := h.finite
     projective := h.projective
     mul_mem := fun ha hb => h.mul_mem ha hb
     one_mem := h.one_mem }, AlgEquiv.refl, fun α => Submodule.map_id (𝒜 α)⟩

end Link

end PiAlgebraSanity
