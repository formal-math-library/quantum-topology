import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.TensorCat.BraidingEigenvalues
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tests for the eigenvalues of a self-braiding

* They are the spectrum of the braiding in the algebra `End (Y ⊗ Y)` when it is finite
  dimensional, and isomorphic objects have the same ones.
* A line of degree `g` has the one eigenvalue `c g g`: `-1` for the odd line of super vector
  spaces.
* A plane with the flip has two eigenvalues, `1` and `-1`.
* What fails: a zero object has none.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology
open scoped TensorProduct

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- Property. For finite-dimensional endomorphisms they are the spectrum of the braiding. -/
theorem braidingEigenvalues_eq_spectrum (Y : C) [Module.Finite k (Y ⊗ Y ⟶ Y ⊗ Y)] :
    braidingEigenvalues k Y = spectrum k (show End (Y ⊗ Y) from (β_ Y Y).hom) := by
  have : Module.Finite k (End (Y ⊗ Y)) := ‹Module.Finite k (Y ⊗ Y ⟶ Y ⊗ Y)›
  ext μ
  set b : End (Y ⊗ Y) := (β_ Y Y).hom
  rw [spectrum.mem_iff]
  constructor
  · rintro ⟨W, f, hf, h⟩ ⟨u, hu⟩
    have h0 : f ≫ (algebraMap k (End (Y ⊗ Y)) μ - b : Y ⊗ Y ⟶ Y ⊗ Y) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      show f ≫ (μ • 𝟙 (Y ⊗ Y) - (β_ Y Y).hom) = 0
      rw [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, h, sub_self]
    apply hf
    calc f = f ≫ ((↑u⁻¹ * ↑u : End (Y ⊗ Y)) : Y ⊗ Y ⟶ Y ⊗ Y) := by
          rw [Units.inv_mul]; exact (Category.comp_id f).symm
      _ = 0 := by rw [End.mul_def, ← Category.assoc, hu, h0, Limits.zero_comp]
  · intro hu
    obtain ⟨g, hg, hg0⟩ : ∃ g : End (Y ⊗ Y),
        (algebraMap k (End (Y ⊗ Y)) μ - b) * g = 0 ∧ g ≠ 0 := by
      by_contra hne
      push Not at hne
      refine hu ((IsUnit.isUnit_iff_mulLeft_bijective).2 ?_)
      have hi : Function.Injective
          (LinearMap.mulLeft k (algebraMap k (End (Y ⊗ Y)) μ - b)) :=
        (injective_iff_map_eq_zero _).2 hne
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
    refine ⟨_, (g : Y ⊗ Y ⟶ Y ⊗ Y), hg0, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_assoc, one_mul, sub_eq_zero,
      End.mul_def] at hg
    exact hg.symm

/-- Property. Isomorphic objects have the same eigenvalues. -/
theorem braidingEigenvalues_congr {Y Z : C} (e : Y ≅ Z) :
    braidingEigenvalues k Y = braidingEigenvalues k Z := by
  have key : ∀ {Y Z : C}, (Y ≅ Z) → braidingEigenvalues k Y ⊆ braidingEigenvalues k Z := by
    rintro Y Z e μ ⟨W, f, hf, h⟩
    refine ⟨W, f ≫ (e.hom ⊗ₘ e.hom), fun h0 => hf ?_, ?_⟩
    · rw [← cancel_mono (e.hom ⊗ₘ e.hom), h0, Limits.zero_comp]
    · rw [Category.assoc, BraidedCategory.braiding_naturality, ← Category.assoc, h,
        Linear.smul_comp]
  exact (key e).antisymm (key e.symm)

/-- Value. The line of degree `g` has the one eigenvalue `c g g`. -/
theorem braidingEigenvalues_single {G : Type} [CommGroup G] (ζ : mulAbelianCocycles₃ G ℂˣ)
    (g : G) :
    braidingEigenvalues ℂ (VecG.single ℂ (mulAbelianCocycles₃.toCocycle ζ) g) =
      {(ζ.1.2 g g : ℂ)} := by
  ext μ
  constructor
  · rintro ⟨W, f, hf, h⟩
    rw [VecG.braiding_hom_single_self, Linear.comp_smul, Category.comp_id] at h
    exact (smul_left_injective ℂ hf h).symm
  · rintro rfl
    exact ⟨_, 𝟙 _, VecG.id_single_tensor_single_ne_zero g g, by
      rw [VecG.braiding_hom_single_self, Category.id_comp]⟩

/-- Value. The odd line of super vector spaces has the eigenvalue `-1`. -/
theorem braidingEigenvalues_oddLine :
    braidingEigenvalues ℂ (VecG.single ℂ
      (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)) (Multiplicative.ofAdd (1 : ZMod 2))) =
      {(-1 : ℂ)} := by
  rw [braidingEigenvalues_single, VecG.sVecCocycle_braid, toAdd_ofAdd, mul_one, VecG.zsign_one]
  simp

/-- Value. A plane with the flip has the two eigenvalues `1` and `-1`: the symmetric and the
alternating tensors. -/
theorem braidingEigenvalues_plane :
    braidingEigenvalues ℂ (ModuleCat.of ℂ (Fin 2 → ℂ)) = {1, -1} := by
  have key : ∀ (t : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) (μ : ℂ) (i j : Fin 2),
      TensorProduct.comm ℂ _ _ t = μ • t →
      (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.proj i) (LinearMap.proj j)) t = 1 →
      μ ∈ braidingEigenvalues ℂ (ModuleCat.of ℂ (Fin 2 → ℂ)) := fun t μ i j h ht =>
    ⟨ModuleCat.of ℂ ℂ, ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ t), fun h0 => by
      have h1 : t = 0 := by simpa using congrArg (fun f => f.hom (1 : ℂ)) h0
      rw [h1, map_zero] at ht
      exact zero_ne_one ht, by
      ext
      simpa using show (β_ (ModuleCat.of ℂ (Fin 2 → ℂ)) (ModuleCat.of ℂ (Fin 2 → ℂ))).hom t = μ • t
        from h⟩
  ext μ
  constructor
  · rintro ⟨W, f, hf, h⟩
    have h2 : (μ * μ) • f = (1 : ℂ) • f := by
      rw [mul_smul, ← h, ← Linear.smul_comp, ← h, Category.assoc, SymmetricCategory.symmetry,
        Category.comp_id, one_smul]
    exact mul_self_eq_one_iff.1 (smul_left_injective ℂ hf h2)
  · rintro (rfl | rfl)
    · exact key (Pi.single 0 1 ⊗ₜ Pi.single 0 1) 1 0 0 (by simp) (by simp)
    · exact key (Pi.single 0 1 ⊗ₜ Pi.single 1 1 - Pi.single 1 1 ⊗ₜ Pi.single 0 1) (-1) 0 1
        (by simp only [map_sub, TensorProduct.comm_tmul]; module) (by simp)

/-- What fails. A zero object has no eigenvalue. -/
theorem braidingEigenvalues_eq_empty {Y : C} (h : 𝟙 (Y ⊗ Y) = 0) :
    braidingEigenvalues k Y = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, f, hf, _⟩ => hf (by
    rw [← Category.comp_id f, h, Limits.comp_zero])

end TensorCat
