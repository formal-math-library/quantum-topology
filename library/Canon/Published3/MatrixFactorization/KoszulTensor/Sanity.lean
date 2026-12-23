/-
Tests for the tensor products of matrix factorizations with a Koszul factorization of rank one.
-/
import Canon.Algebra.Homology.MatrixFactorization.ExteriorKoszul.Sanity
import Canon.Lemmas.Links3.MatrixFactorization.KoszulTensor
import Canon.Published3.MatrixFactorization.Cone
import Canon.Published3.MatrixFactorization.KoszulTensor
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Tests for tensor products with a Koszul factorization of rank one

* `{a, b} ⊗ M` is isomorphic to the tensor product of the two factorizations `{a, b}` and `M`; for
  `M = {a', b'}` it is the Koszul factorization of two sequences.
* `{a, b} ⊗ R` is the Koszul factorization made of the exterior algebra of `R`.
* Multiplication by `a` and multiplication by `b` are null-homotopic on `{a, b} ⊗ M`.
* `{a, b}` itself is contractible exactly when `a` and `b` generate the unit ideal.
* `{0, b} ⊗ M` is the cone of the multiplication by `b` on `M`.
-/

namespace Published3.KoszulTensorSanity

open CategoryTheory Factorization TensorProduct

universe u v

variable {R : Type u} [CommRing R] {w w' : R}

/-- Multiplication by `a` is null-homotopic on `{a, b} ⊗ M`. -/
theorem homotopy_left (a b : R) (hw : a * b + w = w') (M : Duplex.{v} R w) :
    Nonempty (Duplex.Homotopy (a • 𝟙 (koszulTensor a b hw M)) 0) := by
  refine ⟨⟨(LinearMap.snd R M.X₀ M.X₁).prod 0, (LinearMap.snd R M.X₁ M.X₀).prod 0,
    LinearMap.ext fun (x : M.X₀ × M.X₁) => ?_, LinearMap.ext fun (x : M.X₁ × M.X₀) => ?_⟩⟩
  · refine Prod.ext ?_ ?_
    · change a • x.1 - 0 = a • x.1 + -M.d₁ x.2 + (M.d₁ x.2 + b • 0)
      module
    · change a • x.2 - 0 = 0 + (a • x.2 + -M.d₀ 0)
      simp
  · refine Prod.ext ?_ ?_
    · change a • x.1 - 0 = a • x.1 + -M.d₀ x.2 + (M.d₀ x.2 + b • 0)
      module
    · change a • x.2 - 0 = 0 + (a • x.2 + -M.d₁ 0)
      simp

/-- Multiplication by `b` is null-homotopic on `{a, b} ⊗ M`. -/
theorem homotopy_right (a b : R) (hw : a * b + w = w') (M : Duplex.{v} R w) :
    Nonempty (Duplex.Homotopy (b • 𝟙 (koszulTensor a b hw M)) 0) := by
  refine ⟨⟨(0 : M.X₀ × M.X₁ →ₗ[R] M.X₁).prod (LinearMap.fst R M.X₀ M.X₁),
    (0 : M.X₁ × M.X₀ →ₗ[R] M.X₀).prod (LinearMap.fst R M.X₁ M.X₀),
    LinearMap.ext fun (x : M.X₀ × M.X₁) => ?_, LinearMap.ext fun (x : M.X₁ × M.X₀) => ?_⟩⟩
  · refine Prod.ext ?_ ?_
    · change b • x.1 - 0 = 0 + (M.d₁ 0 + b • x.1)
      simp
    · change b • x.2 - 0 = M.d₀ x.1 + b • x.2 + (a • 0 + -M.d₀ x.1)
      module
  · refine Prod.ext ?_ ?_
    · change b • x.1 - 0 = 0 + (M.d₀ 0 + b • x.1)
      simp
    · change b • x.2 - 0 = M.d₁ x.1 + b • x.2 + (a • 0 + -M.d₁ x.1)
      module

/-- `{a, b} ⊗ M` is isomorphic to the tensor product of the factorizations `{a, b}` and `M`. -/
theorem nonempty_iso (a b : R) (hw : a * b + w = w') (M : Duplex.{u} R w) :
    Nonempty (koszulTensor a b hw M ≅ Duplex.tensorProduct (Duplex.rankOne a b rfl) M hw) :=
  ⟨koszulTensorIso a b hw M⟩

/-- `{a, b} ⊗ {a', b'}` is the Koszul factorization of the sequences `(a, a')` and `(b, b')`. -/
theorem nonempty_koszulFactorization_iso (a b a' b' : R) : Nonempty (
    koszulTensor a b (Fin.sum_univ_two fun i => ![a, a'] i * ![b, b'] i).symm
      (Duplex.rankOne a' b' rfl) ≅ Duplex.koszulFactorization 2 ![a, a'] ![b, b']) :=
  nonempty_iso a b _ _

/-- `{a, b} ⊗ R` is the Koszul factorization of `N = R` with `α = a` and `β = b`, made of the
exterior algebra of `N`. -/
theorem nonempty_exteriorKoszulFactorization_iso (a b : R) : Nonempty (
    koszulTensor a b (w := 0) (by simp [mul_comm])
      ⟨.of R R, .of R PUnit, 0, 0, by simp, by simp⟩ ≅
        Duplex.exteriorKoszulFactorization (.toSpanSingleton R R a) (b • .id)) := by
  obtain ⟨e⟩ := Duplex.nonempty_exteriorKoszulFactorization_iso_rankOne a b
  refine ⟨isoOfEquiv (N := Duplex.rankOne a b (by simp [mul_comm]))
    (LinearEquiv.prodUnique : (R × PUnit) ≃ₗ[R] R)
    (LinearEquiv.uniqueProd : (PUnit × R) ≃ₗ[R] R) (fun x => ?_) (fun x => ?_) ≪≫ e.symm⟩
  · change a • x.1 + -0 = a • x.1
    simp
  · change 0 + b • x.2 = b • x.2
    simp

/-- If `a` and `b` generate the unit ideal, then `{a, b} ⊗ M` is contractible. -/
theorem contractible {a b : R} (h : IsCoprime a b) (hw : a * b + w = w') (M : Duplex.{v} R w) :
    Nonempty (Duplex.Homotopy (𝟙 (koszulTensor a b hw M)) 0) := by
  obtain ⟨s, t, h⟩ := h
  obtain ⟨k⟩ := homotopy_left a b hw M
  obtain ⟨l⟩ := homotopy_right a b hw M
  have e {P Q : Type v} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
      {d₀ : P →ₗ[R] Q} {d₁ : Q →ₗ[R] P} {k₀ l₀ : P →ₗ[R] Q} {k₁ l₁ : Q →ₗ[R] P}
      (hk : a • LinearMap.id - 0 = k₁ ∘ₗ d₀ + d₁ ∘ₗ k₀)
      (hl : b • LinearMap.id - 0 = l₁ ∘ₗ d₀ + d₁ ∘ₗ l₀) :
      LinearMap.id - 0 = (s • k₁ + t • l₁) ∘ₗ d₀ + d₁ ∘ₗ (s • k₀ + t • l₀) := by
    simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul]
    linear_combination (norm := module) s • hk + t • hl - h • (LinearMap.id : P →ₗ[R] P)
  exact ⟨⟨s • k.h₀ + t • l.h₀, s • k.h₁ + t • l.h₁, e k.eq₀ l.eq₀, e k.eq₁ l.eq₁⟩⟩

/-- The factorization `{a, b}` is contractible exactly when `a` and `b` generate the unit ideal. -/
theorem contractible_iff (a b : R) : Nonempty (Duplex.Homotopy
    (𝟙 (koszulTensor a b (add_zero (a * b)) ⟨.of R R, .of R PUnit, 0, 0, by simp, by simp⟩)) 0) ↔
      IsCoprime a b := by
  refine ⟨fun ⟨h⟩ => ?_, fun h => contractible h _ _⟩
  let k₀ : R × PUnit →ₗ[R] PUnit × R := h.h₀
  let k₁ : PUnit × R →ₗ[R] R × PUnit := h.h₁
  have e : (1 : R) - 0 = (k₁ (0, a • 1 + -0)).1 + (0 + b • (k₀ (1, 0)).2) :=
    congrArg Prod.fst (LinearMap.congr_fun h.eq₀ ((1, 0) : R × PUnit))
  have e' : k₁ (0, a • 1 + -0) = a • k₁ (0, 1) := by rw [← map_smul]; simp
  rw [e', Prod.smul_fst] at e
  exact ⟨(k₁ (0, 1)).1, (k₀ (1, 0)).2, by linear_combination -e⟩

/-- The tensor product with `{0, b}` is the cone of the multiplication by `b`. -/
theorem nonempty_cone_iso (b : R) (M : Duplex.{v} R w) :
    Nonempty (cone (b • 𝟙 M) ≅ koszulTensor 0 b (by simp) M) := by
  refine ⟨isoOfEquiv (LinearEquiv.prodComm R M.X₁ M.X₀) (LinearEquiv.prodComm R M.X₀ M.X₁)
    (fun (x : M.X₁ × M.X₀) => Prod.ext ?_ ?_) fun (x : M.X₀ × M.X₁) => Prod.ext ?_ ?_⟩
  · change b • x.1 + M.d₀ x.2 = M.d₀ x.2 + b • x.1
    exact add_comm _ _
  · change -M.d₁ x.1 = (0 : R) • x.2 + -M.d₁ x.1
    simp
  · change b • x.1 + M.d₁ x.2 = M.d₁ x.2 + b • x.1
    exact add_comm _ _
  · change -M.d₀ x.1 = (0 : R) • x.2 + -M.d₀ x.1
    simp

end Published3.KoszulTensorSanity
