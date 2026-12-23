import Canon.RepresentationTheory.Soergel.GradedBimodule
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Maps

open CategoryTheory TensorProduct MvPolynomial

namespace GradedBimodule.Widening

variable (σ : Type)

/-- The polynomial ring `ℚ[xᵢ : i ∈ σ]`. -/
abbrev P : Type := MvPolynomial σ ℚ

/-- The grading of `ℚ[xᵢ : i ∈ σ]` by total degree, each variable in degree `1`. -/
abbrev 𝒜 : ℤ → Submodule ℚ (P σ) := weightedHomogeneousSubmodule ℚ fun _ : σ => (1 : ℤ)

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- `a ⊗ op b ↦ a b`: the action of `P ⊗[ℚ] Pᵐᵒᵖ` on the commutative ring `P`. -/
noncomputable def actHom : P σ ⊗[ℚ] (P σ)ᵐᵒᵖ →ₐ[ℚ] P σ :=
  Algebra.TensorProduct.lift (AlgHom.id ℚ (P σ))
    (AlgEquiv.toOpposite ℚ (P σ)).symm.toAlgHom fun _ _ => Commute.all _ _

/-- `actHom` sends `a ⊗ op b` to `a b`. -/
theorem actHom_tmul (a : P σ) (b : (P σ)ᵐᵒᵖ) : actHom σ (a ⊗ₜ b) = a * b.unop := by
  rw [actHom, Algebra.TensorProduct.lift_tmul]; rfl

/-- The regular bimodule `P`, with left and right multiplication. -/
noncomputable def regularBimod : ModuleCat.{0} (P σ ⊗[ℚ] (P σ)ᵐᵒᵖ) :=
  letI := Module.compHom (P σ) (actHom σ).toRingHom
  ModuleCat.of _ (P σ)

/-- An element of `P ⊗[ℚ] Pᵐᵒᵖ` acts on the regular bimodule by multiplication by its image
under `actHom`. -/
theorem regularBimod_smul (x : P σ ⊗[ℚ] (P σ)ᵐᵒᵖ) (m : regularBimod σ) :
    @id (P σ) (x • m) = actHom σ x * @id (P σ) m := rfl

/-- The underlying left `P`-module of the regular bimodule. -/
noncomputable abbrev leftRes : ModuleCat.{0} (P σ) :=
  (ModuleCat.restrictScalars (Algebra.TensorProduct.includeLeftRingHom (R := ℚ))).obj
    (regularBimod σ)

/-- The identity `P → leftRes`. -/
noncomputable def toLeftRes (a : P σ) : leftRes σ := a

/-- On the underlying left module, `r` acts by left multiplication. -/
theorem smul_toLeftRes (r a : P σ) : r • toLeftRes σ a = toLeftRes σ (r * a) := by
  change actHom σ (r ⊗ₜ 1) * a = r * a
  rw [actHom_tmul]; simp

/-- The regular bimodule is finitely generated (by `1`) as a left module. -/
theorem isLeftFinite_regularBimod : Bimodule.IsLeftFinite ℚ (regularBimod σ) := by
  let f : P σ →ₗ[P σ] leftRes σ :=
    { toFun := toLeftRes σ
      map_add' := fun _ _ => rfl
      map_smul' := fun r a => by
        change toLeftRes σ (r * a) = r • toLeftRes σ a
        rw [smul_toLeftRes] }
  exact Module.Finite.of_surjective f fun m => ⟨@id (P σ) m, rfl⟩

/-- The grading of the regular bimodule by total degree. -/
noncomputable def degGrading : ℤ → AddSubgroup (regularBimod σ) :=
  fun i => (𝒜 σ i).toAddSubgroup

/-- An element lies in degree `i` of the regular bimodule iff it is homogeneous of degree `i`. -/
theorem mem_degGrading {i : ℤ} {m : regularBimod σ} :
    m ∈ degGrading σ i ↔ @id (P σ) m ∈ 𝒜 σ i := Iff.rfl

/-- The degree grading of the regular bimodule is a bimodule grading. -/
theorem isGrading_regular : Bimodule.IsGrading (𝒜 σ) (regularBimod σ) (degGrading σ) where
  isInternal := DirectSum.Decomposition.isInternal (𝒜 σ)
  left_mem {i j r m} hr hm := by
    rw [mem_degGrading, regularBimod_smul, actHom_tmul]
    rw [mem_degGrading] at hm
    simpa using SetLike.mul_mem_graded hr hm
  right_mem {i j r m} hr hm := by
    rw [mem_degGrading, regularBimod_smul, actHom_tmul]
    rw [mem_degGrading] at hm
    simpa [mul_comm] using SetLike.mul_mem_graded hm hr

/-- The regular graded bimodule `P`, graded by total degree. -/
noncomputable def regular :=
  GradedBimodule.mk (𝒜 := 𝒜 σ) (regularBimod σ) (degGrading σ) (isGrading_regular σ)

/-- The regular graded bimodule is an object of `P-molf^ℤ-P`, for any set of variables. -/
theorem exists_gradedLeftFinite_regular :
    ∃ M : GradedBimodule.LeftFinite (𝒜 σ), M.obj = regular σ :=
  ⟨⟨regular σ, isLeftFinite_regularBimod σ⟩, rfl⟩

/-- The regular bimodule is an object of `P-molf-P`, for any set of variables. -/
theorem exists_leftFinite_regularBimod :
    ∃ M : Bimodule.LeftFinite ℚ (P σ), M.obj = regularBimod σ :=
  ⟨⟨regularBimod σ, isLeftFinite_regularBimod σ⟩, rfl⟩

/-- In the ring `P` with the grading `𝒜`, each variable `xᵢ` is a
nonzero element of degree `1`. -/
theorem X_mem_regular_grading_one (i : σ) :
    (X i : P σ) ≠ 0 ∧ @id (P σ) (X i) ∈ 𝒜 σ 1 :=
  ⟨X_ne_zero i, isWeightedHomogeneous_X ℚ _ i⟩

/-- The polynomial ring in countably many variables over `ℚ` is not noetherian: the ideals
`(x₀, …, xₙ)` form a strictly increasing chain, since `x_{n+1}` is sent to `1` by the evaluation
that kills `x₀, …, xₙ`. -/
theorem not_isNoetherianRing_nat : ¬ IsNoetherianRing (P ℕ) := by
  intro h
  have hN : IsNoetherian (P ℕ) (P ℕ) := isNoetherianRing_iff.mp h
  let f : ℕ →o Submodule (P ℕ) (P ℕ) :=
    ⟨fun n => Ideal.span (X '' {i | i ≤ n}), fun m n hmn =>
      Ideal.span_mono (Set.image_mono fun _ hi => le_trans hi hmn)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN f
  have hX : (X (n + 1) : P ℕ) ∈ f n := by
    rw [hn (n + 1) (Nat.le_succ n)]
    exact Ideal.subset_span ⟨n + 1, le_refl (n + 1), rfl⟩
  have hle : f n ≤ RingHom.ker (eval fun i : ℕ => if i ≤ n then (0 : ℚ) else 1) := by
    change Ideal.span _ ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i ≤ n := hi
    simp [RingHom.mem_ker, eval_X, hi']
  have h1 := hle hX
  rw [RingHom.mem_ker, eval_X] at h1
  simp at h1

/-- The witness of the widening: over `ℚ[x₀, x₁, …]`, graded by total degree, the regular
graded bimodule is an object of `R-molf^ℤ-R`, while the ring is not noetherian, which the
source assumes of `R`. -/
theorem widening_witness :
    (∃ M : GradedBimodule.LeftFinite (𝒜 ℕ), M.obj = regular ℕ) ∧ ¬ IsNoetherianRing (P ℕ) :=
  ⟨exists_gradedLeftFinite_regular ℕ, not_isNoetherianRing_nat⟩

/-- The source's case given back: over `ℚ[x₁, …, x_{n+1}]` the same regular graded bimodule is
an object of `R-molf^ℤ-R`, and there the ring is noetherian. -/
theorem printed_case (n : ℕ) :
    (∃ M : GradedBimodule.LeftFinite (𝒜 (Fin (n + 1))), M.obj = regular (Fin (n + 1))) ∧
      IsNoetherianRing (P (Fin (n + 1))) :=
  ⟨exists_gradedLeftFinite_regular _, inferInstance⟩

end GradedBimodule.Widening
