import Canon.RingTheory.Idempotent.Lifting
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Idempotents
import Mathlib.SetTheory.Cardinal.Finite

open scoped TensorProduct

namespace Ideal.Sanity

/-- The identity map and the zero map of a module are both projections: each is the identity
on its image. -/
theorem isProj_range_one_and_zero (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :
    LinearMap.IsProj (LinearMap.range (1 : Module.End k V)) (1 : Module.End k V) ∧
      LinearMap.IsProj (LinearMap.range (0 : Module.End k V)) (0 : Module.End k V) :=
  ⟨(LinearMap.isProj_range_iff_isIdempotentElem _).mpr IsIdempotentElem.one,
    (LinearMap.isProj_range_iff_isIdempotentElem _).mpr IsIdempotentElem.zero⟩

/-- The inflation of the trivial representation of `G ⧸ N` along the quotient map `G → G ⧸ N`
is the trivial representation of `G`. -/
theorem trivial_comp_mk' (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    (Representation.trivial k (G ⧸ N) V).comp (QuotientGroup.mk' N) =
      Representation.trivial k G V := by
  ext g v
  simp

/-- If `f` lifts `e`, then `e` is an idempotent of `A ⧸ I`. -/
theorem isIdempotentElem_of_isIdempotentLift {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]
    {f : A} {e : A ⧸ I} (h : I.IsIdempotentLift f e) : IsIdempotentElem e := by
  obtain ⟨hf, rfl⟩ := h
  change Ideal.Quotient.mk I f * Ideal.Quotient.mk I f = Ideal.Quotient.mk I f
  rw [← map_mul, hf.eq]

/-- For every two-sided ideal `I`, `0` lifts `0` and `1` lifts `1`. For `I = ⊤` both classes are
the single element of the zero ring. -/
theorem isIdempotentLift_zero_one {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided] :
    I.IsIdempotentLift 0 0 ∧ I.IsIdempotentLift 1 1 :=
  ⟨⟨IsIdempotentElem.zero, map_zero _⟩, ⟨IsIdempotentElem.one, map_one _⟩⟩

/-- For `I = ⊥`, an element `f` lifts its own class in `A ⧸ ⊥` if and only if `f` is
idempotent. -/
theorem isIdempotentLift_bot_iff {A : Type*} [Ring A] (f : A) :
    (⊥ : Ideal A).IsIdempotentLift f (Ideal.Quotient.mk ⊥ f) ↔ IsIdempotentElem f :=
  ⟨And.left, fun h => ⟨h, rfl⟩⟩

/-- `3 ∈ ℤ` maps to `3 ∈ ℤ ⧸ 6ℤ` but does not lift it, because `3` is not idempotent in `ℤ`. -/
theorem not_isIdempotentLift_three :
    ¬ (Ideal.span {(6 : ℤ)}).IsIdempotentLift 3 (Ideal.Quotient.mk _ 3) := by
  rintro ⟨h, -⟩
  have h' : (3 : ℤ) * 3 = 3 := h
  omega

/-- Idempotents lift along a nil ideal (every element nilpotent). -/
theorem idempotentsLift_of_isNilpotent {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]
    (h : ∀ x ∈ I, IsNilpotent x) : I.IdempotentsLift := by
  intro e he
  obtain ⟨f, hf, hfe⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent (Ideal.Quotient.mk I)
    (fun x hx => h x (by rwa [Ideal.mk_ker] at hx)) e
    (RingHom.mem_range.mpr (Ideal.Quotient.mk_surjective e)) he
  exact ⟨f, hf, hfe⟩

/-- For `I = ⊤` the quotient is the zero ring, and its idempotent `0` lifts to `0`. -/
theorem idempotentsLift_top (A : Type*) [Ring A] : (⊤ : Ideal A).IdempotentsLift := by
  intro e _
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective e
  exact ⟨0, IsIdempotentElem.zero, Ideal.Quotient.eq.mpr Submodule.mem_top⟩

/-- Idempotents do not lift from `ℤ ⧸ 6ℤ` to `ℤ`: `3` is idempotent modulo `6`, and the only
idempotents of `ℤ` are `0` and `1`. -/
theorem not_idempotentsLift_span_six : ¬ (Ideal.span {(6 : ℤ)}).IdempotentsLift := by
  intro h
  have he : IsIdempotentElem (Ideal.Quotient.mk (Ideal.span {(6 : ℤ)}) 3) := by
    change Ideal.Quotient.mk _ 3 * Ideal.Quotient.mk _ 3 = Ideal.Quotient.mk _ 3
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨1, by norm_num⟩
  obtain ⟨f, hf, hfe⟩ := h _ he
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hfe
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hf with rfl | rfl <;> omega

end Ideal.Sanity

namespace Module.Sanity

/-- The free module `R` of rank one over `A = R` is a lift of `R ⧸ I`. -/
theorem isLift_self {R : Type*} [CommRing R] (I : Ideal R) : Module.IsLift I R R (R ⧸ I) :=
  ⟨Algebra.linearMap R (R ⧸ I), IsBaseChange.linearMap R (R ⧸ I)⟩

/-- Over `R ⧸ ⊤ = 0` the only module is zero, and every `R`-module is a lift of it. -/
theorem isLift_top {R : Type*} [CommRing R] (U : Type*) [AddCommGroup U] [Module R U] :
    Module.IsLift (⊤ : Ideal R) R U (R ⧸ (⊤ : Ideal R)) := by
  have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
  have : Subsingleton ((R ⧸ (⊤ : Ideal R)) ⊗[R] U) := Module.subsingleton (R ⧸ (⊤ : Ideal R)) _
  exact ⟨0, IsBaseChange.of_equiv (LinearEquiv.ofSubsingleton _ _)
    (fun _ => Subsingleton.elim _ _)⟩

/-- `ℤ ⧸ 2ℤ` has two elements. -/
theorem natCard_quotient_span_two : Nat.card (ℤ ⧸ Ideal.span {(2 : ℤ)}) = 2 := by
  rw [Nat.card_congr (Int.quotientSpanEquivZMod 2).toEquiv, Nat.card_zmod]
  rfl

/-- The rank-2 lattice `ℤ²` is not a lift of the one-dimensional `ℤ ⧸ 2ℤ`-module `ℤ ⧸ 2ℤ`: its
reduction `(ℤ ⧸ 2ℤ)²` has four elements. This holds although `ℤ²` surjects onto `ℤ ⧸ 2ℤ`. -/
theorem not_isLift_int_prod_int :
    ¬ Module.IsLift (Ideal.span {(2 : ℤ)}) ℤ (ℤ × ℤ) (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  rintro ⟨f, hf⟩
  set R' := ℤ ⧸ Ideal.span {(2 : ℤ)}
  have e : R' × R' ≃ R' :=
    ((TensorProduct.prodRight ℤ ℤ R' ℤ ℤ).trans
      ((TensorProduct.rid ℤ R').prodCongr (TensorProduct.rid ℤ R'))).toEquiv.symm.trans
      (hf.equiv.toEquiv)
  have := Nat.card_congr e
  rw [Nat.card_prod, natCard_quotient_span_two] at this
  omega

/-- The map `ℤ² → ℤ ⧸ 2ℤ`, `(a, b) ↦ a mod 2`, is surjective. -/
theorem exists_surjective_int_prod_int :
    ∃ f : (ℤ × ℤ) →ₗ[ℤ] ℤ ⧸ Ideal.span {(2 : ℤ)}, Function.Surjective f :=
  ⟨(Algebra.linearMap ℤ _).comp (LinearMap.fst ℤ ℤ ℤ), fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨(a, 0), rfl⟩⟩

end Module.Sanity
