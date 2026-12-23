/-
Tests for the sectors of a star-algebra.
-/
import Canon.Published2.Sector.Class
import Mathlib.Algebra.Star.Prod
import Mathlib.Algebra.Star.Unitary
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for sectors

* `exists_of_endomorphism`, `isStarProjection_one`, `not_forall_toHom_eq`: endomorphisms of `A` are
  amplimorphisms; the value at one is a projection, so not every amplified endomorphism is one.
* `equivalence`, `exists_surjective`: unitary equivalence is an equivalence relation, and a sector
  is a class of it.
* `equivalent_iff_of_unique`: for endomorphisms these are the sectors of the theory of factors: the
  classes of endomorphisms up to inner automorphisms. The exchange of the factors of `ℂ × ℂ` has not
  the sector of the identity.
* `equivalent_of_embedding`: the order of the indices and additional zeros do not matter.
* `trace_eq_of_equivalent`: the multiplicity matters.
-/

namespace Published2.SectorSanity

universe u

open scoped Matrix

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Every endomorphism of a star-algebra is an amplimorphism with one index. -/
theorem exists_of_endomorphism (φ : A →⋆ₐ[ℂ] A) :
    ∃ (ρ : StarAmplifiedEnd A) (_ : Unique ρ.index), ∀ a, ρ.toHom a default default = φ a :=
  ⟨{ index := Unit
     toHom :=
      { toFun := fun a => Matrix.of fun _ _ => φ a
        map_smul' := fun c a => Matrix.ext fun _ _ => map_smul φ c a
        map_zero' := Matrix.ext fun _ _ => map_zero φ
        map_add' := fun a b => Matrix.ext fun _ _ => map_add φ a b
        map_mul' := fun a b => Matrix.ext fun _ _ => by
          rw [Matrix.mul_apply, Fintype.sum_unique]
          exact map_mul φ a b }
     map_star := fun a => Matrix.ext fun _ _ => map_star φ a },
    (inferInstance : Unique Unit), fun _ => rfl⟩

/-- The value of an amplimorphism at one is a self-adjoint idempotent matrix. -/
theorem isStarProjection_one (ρ : StarAmplifiedEnd A) : IsStarProjection (ρ.toHom 1) where
  isIdempotentElem := (map_mul ρ.toHom 1 1).symm.trans (congrArg ρ.toHom (one_mul 1))
  isSelfAdjoint := (ρ.map_star 1).symm.trans (congrArg ρ.toHom (star_one A))

/-- The homomorphism `a ↦ a e`, for the idempotent matrix `e` with the rows `(1, 1)` and `(0, 0)`,
is an amplified endomorphism of the complex numbers, but no amplimorphism of a star-algebra. -/
theorem not_forall_toHom_eq {ρ : StarAmplifiedEnd ℂ} (i : ρ.index ≃ Fin 2) :
    ¬ ∀ a, (ρ.toHom a).reindex i i = a • !![1, 1; 0, 0] := by
  intro h
  have h₁ := congrArg (Matrix.reindex i i) (isStarProjection_one ρ).isSelfAdjoint
  have h₂ : ((ρ.toHom 1).reindex i i)ᴴ = (ρ.toHom 1).reindex i i := h₁
  rw [h] at h₂
  simpa using congrFun (congrFun h₂ 0) 1

/-- Unitary equivalence is an equivalence relation. -/
theorem equivalence : Equivalence (StarAmplifiedEnd.Equivalent (A := A)) where
  refl ρ := by
    have h (a b : A) : ρ.toHom a * ρ.toHom b = ρ.toHom (a * b) := (map_mul ρ.toHom a b).symm
    refine ⟨ρ.toHom 1, ⟨fun a => ?_, ?_⟩, ?_, ?_⟩
    · exact (h 1 a).trans ((congrArg ρ.toHom ((one_mul a).trans (mul_one a).symm)).trans
        (h a 1).symm)
    · exact (h 1 1).trans (congrArg ρ.toHom (one_mul 1))
    · rw [← ρ.map_star, star_one, h, one_mul]
    · rw [← ρ.map_star, star_one, h, one_mul]
  symm {ρ σ} := by
    rintro ⟨w, ⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨wᴴ, ⟨fun a => ?_, ?_⟩, by rwa [Matrix.conjTranspose_conjTranspose],
      by rwa [Matrix.conjTranspose_conjTranspose]⟩
    · have h := congrArg Matrix.conjTranspose (h₁ (star a))
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h
      change (ρ.toHom (star a))ᴴ * wᴴ = wᴴ * (σ.toHom (star a))ᴴ at h
      rw [← ρ.map_star, ← σ.map_star, star_star] at h
      exact h.symm
    · have h := congrArg Matrix.conjTranspose ((h₁ 1).trans h₂)
      rw [Matrix.conjTranspose_mul] at h
      change (ρ.toHom 1)ᴴ * wᴴ = wᴴ at h
      rwa [← ρ.map_star, star_one] at h
  trans {ρ σ τ} := by
    rintro ⟨w, ⟨h₁, h₂⟩, h₃, h₄⟩ ⟨v, ⟨h₅, h₆⟩, h₇, h₈⟩
    refine ⟨v * w, ⟨fun a => ?_, ?_⟩, ?_, ?_⟩
    · rw [Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h₅, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, h₆]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, h₇]
      exact (congrArg (wᴴ * ·) h₂).trans h₃
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc w, h₄,
        ← Matrix.mul_assoc]
      exact (congrArg (· * vᴴ) ((h₅ 1).trans h₆)).trans h₈

/-- The sectors are the classes of amplimorphisms: every amplimorphism has a sector, every sector is
that of some amplimorphism, and two amplimorphisms have the same sector exactly if they are
unitarily equivalent. -/
theorem exists_surjective : ∃ f : StarAmplifiedEnd A → Sector A,
    Function.Surjective f ∧ ∀ ρ σ, f ρ = f σ ↔ ρ.Equivalent σ :=
  ⟨Quot.mk _, Quot.exists_rep, equivalence.quot_mk_eq_iff⟩

/-- For endomorphisms of `A`, as amplimorphisms with one index, the equivalence is that up to a
unitary element of `A`. -/
theorem equivalent_iff_of_unique {ρ σ : StarAmplifiedEnd A} [Unique ρ.index] [Unique σ.index]
    {φ ψ : A →⋆ₐ[ℂ] A} (hρ : ∀ a, ρ.toHom a default default = φ a)
    (hσ : ∀ a, σ.toHom a default default = ψ a) :
    ρ.Equivalent σ ↔ ∃ u ∈ unitary A, ∀ a, ψ a = u * φ a * star u := by
  constructor
  · rintro ⟨w, ⟨h₁, -⟩, h₃, h₄⟩
    have h₅ := congrFun (congrFun h₃ default) default
    have h₆ := congrFun (congrFun h₄ default) default
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply, hρ, map_one] at h₅
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply, hσ, map_one] at h₆
    refine ⟨w default default, Unitary.mem_iff.2 ⟨h₅, h₆⟩, fun a => ?_⟩
    have h₇ := congrFun (congrFun (h₁ a) default) default
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply, Fintype.sum_unique] at h₇
    change _ * ρ.toHom a default default = σ.toHom a default default * _ at h₇
    rw [hρ, hσ] at h₇
    rw [h₇, mul_assoc, h₆, mul_one]
  · rintro ⟨u, hu, h⟩
    obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.1 hu
    have hr (a : A) (i j : ρ.index) : ρ.toHom a i j = φ a := by
      rw [Unique.eq_default i, Unique.eq_default j, hρ]
    have hs (a : A) (i j : σ.index) : σ.toHom a i j = ψ a := by
      rw [Unique.eq_default i, Unique.eq_default j, hσ]
    refine ⟨Matrix.of fun _ _ => u, ⟨fun a => Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩,
      Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
    · rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply, Fintype.sum_unique]
      change u * ρ.toHom a _ _ = σ.toHom a _ _ * u
      rw [hr, hs, h, mul_assoc, h₁, mul_one]
    · rw [Matrix.mul_apply, Fintype.sum_unique]
      change σ.toHom 1 _ _ * u = u
      rw [hs, map_one, one_mul]
    · rw [Matrix.mul_apply, Fintype.sum_unique, hr, map_one]
      exact h₁
    · rw [Matrix.mul_apply, Fintype.sum_unique, hs, map_one]
      exact h₂

/-- The exchange of the factors of `ℂ × ℂ` has not the sector of the identity. -/
theorem not_equivalent_of_swap {ρ σ : StarAmplifiedEnd (ℂ × ℂ)} [Unique ρ.index] [Unique σ.index]
    (hρ : ∀ a, ρ.toHom a default default = a) (hσ : ∀ a, σ.toHom a default default = a.swap) :
    ¬ ρ.Equivalent σ := by
  intro h
  obtain ⟨u, hu, h₁⟩ := (equivalent_iff_of_unique (φ := StarAlgHom.id ℂ (ℂ × ℂ))
    (ψ := (StarAlgHom.snd ℂ ℂ ℂ).prod (StarAlgHom.fst ℂ ℂ ℂ)) hρ hσ).1 h
  have h₂ := h₁ (1, 0)
  rw [mul_right_comm, (Unitary.mem_iff.1 hu).2, one_mul] at h₂
  exact zero_ne_one (congrArg Prod.fst h₂)

/-- The order of the indices and additional rows and columns of zeros do not matter. -/
theorem equivalent_of_embedding {ρ σ : StarAmplifiedEnd A} (e : ρ.index ↪ σ.index)
    (h : ∀ a i j, σ.toHom a (e i) (e j) = ρ.toHom a i j)
    (h₀ : ∀ a i j, j ∉ Set.range e → σ.toHom a i j = 0) : ρ.Equivalent σ := by
  have hm (a b : A) : σ.toHom a * σ.toHom b = σ.toHom (a * b) := (map_mul σ.toHom a b).symm
  have h₁ : (σ.toHom 1)ᴴ = σ.toHom 1 := by rw [← σ.map_star, star_one]
  have h₂ : σ.toHom 1 * σ.toHom 1 = σ.toHom 1 := (hm 1 1).trans (congrArg σ.toHom (one_mul 1))
  have h₃ : (σ.toHom 1)ᴴ * σ.toHom 1 = σ.toHom 1 := by rw [h₁, h₂]
  have h₄ : σ.toHom 1 * (σ.toHom 1)ᴴ = σ.toHom 1 := by rw [h₁, h₂]
  have h₅ (a : A) : σ.toHom 1 * σ.toHom a = σ.toHom a * σ.toHom 1 := by
    rw [hm, hm, one_mul, mul_one]
  refine ⟨Matrix.of fun i j => σ.toHom 1 i (e j), ⟨fun a => Matrix.ext fun i j => ?_,
    Matrix.ext fun i j => ?_⟩, Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
  · exact (Fintype.sum_of_injective e e.injective _ _
      (fun k hk => mul_eq_zero_of_left (h₀ 1 i k hk) _)
      fun k => congrArg (σ.toHom 1 i (e k) * ·) (h a k j).symm).trans
      (congrFun (congrFun (h₅ a) i) (e j))
  · exact congrFun (congrFun h₂ i) (e j)
  · exact (congrFun (congrFun h₃ (e i)) (e j)).trans (h 1 i j)
  · exact (Fintype.sum_of_injective e e.injective _ _
      (fun k hk => mul_eq_zero_of_left (h₀ 1 i k hk) _) fun k => rfl).trans
      (congrFun (congrFun h₄ i) j)

/-- Over a commutative algebra equivalent amplimorphisms have the same multiplicity. -/
theorem trace_eq_of_equivalent {A : Type u} [CommRing A] [StarRing A] [Algebra ℂ A]
    {ρ σ : StarAmplifiedEnd A} (h : ρ.Equivalent σ) :
    (ρ.toHom 1).trace = (σ.toHom 1).trace := by
  obtain ⟨w, -, h₁, h₂⟩ := h
  rw [← h₁, ← h₂, Matrix.trace_mul_comm]

end Published2.SectorSanity
