/-
Tests for the change of coefficients of skein modules.
-/
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.Kink.Triple
import Canon.Published2.SkeinCoefficients
import Canon.Skein.CurveClass

/-!
# Tests for the change of coefficients of skein modules

* The isomorphism is the one linear map that keeps the framed links; along the identity of the
  coefficients it is the multiplication by scalars, and two changes in a row are one change.
* In space, where a framed link is its Kauffman bracket times the empty link, it is the homomorphism
  of coefficients.  The condition on the two units is needed, and a skein that is not zero can
  become zero.
* For a surface it keeps the classes of curves, and it is the isomorphism of the skein modules of
  the thickened surface.
-/

namespace Published2.SkeinCoefficients.Sanity

open Skein
open scoped Manifold ContDiff TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {R : Type*} [CommRing R] {R' : Type*} [CommRing R'] [Algebra R R']
  {A : Rˣ} {A' : R'ˣ}

section Module

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (o : Manifold.Orientation I M)

/-- The change of coefficients keeps framed links. -/
theorem moduleEquiv_tmul_mk (hA : algebraMap R R' (A : R) = (A' : R')) (r : R')
    (L : FramedLink I M) :
    moduleEquiv o hA (r ⊗ₜ SkeinModule.mk o R A L) = r • SkeinModule.mk o R' A' L := by
  rw [moduleEquiv_tmul, SkeinModule.coeffChange_mk]

/-- Its inverse keeps framed links. -/
theorem moduleEquiv_symm_mk (hA : algebraMap R R' (A : R) = (A' : R')) (L : FramedLink I M) :
    (moduleEquiv o hA).symm (SkeinModule.mk o R' A' L) = 1 ⊗ₜ SkeinModule.mk o R A L := by
  rw [LinearEquiv.symm_apply_eq, moduleEquiv_tmul_mk, one_smul]

/-- A linear map that keeps framed links is the change of coefficients. -/
theorem eq_moduleEquiv (hA : algebraMap R R' (A : R) = (A' : R'))
    (g : R' ⊗[R] SkeinModule o R A →ₗ[R'] SkeinModule o R' A')
    (hg : ∀ L, g (1 ⊗ₜ SkeinModule.mk o R A L) = SkeinModule.mk o R' A' L) :
    g = (moduleEquiv o hA).toLinearMap := by
  have h : g ∘ₗ (moduleEquiv o hA).symm.toLinearMap = LinearMap.id :=
    SkeinModule.hom_ext o R' A' fun L => (congrArg g (moduleEquiv_symm_mk o hA L)).trans (hg L)
  exact LinearMap.ext fun x => (congrArg g ((moduleEquiv o hA).symm_apply_apply x).symm).trans
    (LinearMap.congr_fun h _)

/-- Along the identity of the coefficients the isomorphism is the multiplication by scalars. -/
theorem moduleEquiv_self : moduleEquiv o (R' := R) (A := A) rfl = TensorProduct.lid R _ :=
  LinearEquiv.toLinearMap_injective (eq_moduleEquiv o (R' := R) rfl _ fun _ =>
    (TensorProduct.lid_tmul _ _).trans (one_smul _ _)).symm

/-- Two changes of coefficients in a row are the change of coefficients along the composite. -/
theorem moduleEquiv_moduleEquiv {R'' : Type*} [CommRing R''] [Algebra R R''] [Algebra R' R'']
    [IsScalarTower R R' R''] {A'' : R''ˣ} (hA : algebraMap R R' (A : R) = (A' : R'))
    (hA' : algebraMap R' R'' (A' : R') = (A'' : R''))
    (hA'' : algebraMap R R'' (A : R) = (A'' : R'')) (r : R'') (s : R') (x : SkeinModule o R A) :
    moduleEquiv o hA' (r ⊗ₜ moduleEquiv o hA (s ⊗ₜ x)) = moduleEquiv o hA'' ((s • r) ⊗ₜ x) := by
  have hx : x ∈ Submodule.span R (Set.range (SkeinModule.mk o R A)) := by
    rw [SkeinModule.span_range_mk]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction generalizing s with
  | mem x hx =>
    obtain ⟨L, rfl⟩ := hx
    rw [moduleEquiv_tmul_mk, moduleEquiv_tmul_mk, ← TensorProduct.smul_tmul, moduleEquiv_tmul_mk]
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add x y _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | smul t x _ hx => rw [← TensorProduct.smul_tmul, hx, ← TensorProduct.smul_tmul, smul_assoc]

end Module

/-! ### The skein module of space -/

/-- In space the change of coefficients is the homomorphism of coefficients, when a skein is read as
its Kauffman bracket. -/
theorem bracketEquiv_moduleEquiv (hA : algebraMap R R' (A : R) = (A' : R')) (r : R')
    (x : SkeinModule (Manifold.Orientation.euclidean 3) R A) :
    SkeinModule.bracketEquiv A' (moduleEquiv (Manifold.Orientation.euclidean 3) hA (r ⊗ₜ x)) =
      r * algebraMap R R' (SkeinModule.bracketEquiv A x) := by
  obtain ⟨t, rfl⟩ := (SkeinModule.bracketEquiv A).symm.surjective x
  have h : (SkeinModule.bracketEquiv A).symm t =
      t • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
    rw [LinearEquiv.symm_apply_eq, map_smul, SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty,
      smul_eq_mul, mul_one]
  rw [LinearEquiv.apply_symm_apply, h, ← TensorProduct.smul_tmul, moduleEquiv_tmul_mk, map_smul,
    SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty, smul_eq_mul, mul_one, Algebra.smul_def,
    mul_comm]

/-- The condition on the units is needed: no linear map from the skein module of space at `1` to
the one at `2` keeps the framed links. -/
theorem not_exists_linearMap :
    ¬ ∃ f : SkeinModule (Manifold.Orientation.euclidean 3) ℚ 1 →ₗ[ℚ]
        SkeinModule (Manifold.Orientation.euclidean 3) ℚ (Units.mk0 2 two_ne_zero),
      ∀ L, f (SkeinModule.mk _ ℚ _ L) = SkeinModule.mk _ ℚ _ L := by
  rintro ⟨f, hf⟩
  have h := congrArg f (Kink.mk_kink ℚ 1)
  rw [map_smul, hf, hf, Kink.mk_kink] at h
  have h' := congrArg (SkeinModule.bracketEquiv _) h
  rw [map_smul, map_smul, SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty] at h'
  norm_num at h'

/-- Twice the empty link of space is not zero over the integers, but it is zero after the reduction
of the coefficients modulo `2`. -/
theorem moduleEquiv_zmod :
    (2 : ℤ) • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℤ 1 ∅ ≠ 0 ∧
      moduleEquiv (R' := ZMod 2) (A' := 1) (Manifold.Orientation.euclidean 3) (by simp)
        (1 ⊗ₜ ((2 : ℤ) • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℤ 1 ∅)) = 0 := by
  refine ⟨fun h => ?_, (SkeinModule.bracketEquiv 1).injective ?_⟩
  · have h' := congrArg (SkeinModule.bracketEquiv 1) h
    rw [map_smul, SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty, map_zero] at h'
    exact absurd h' (by decide)
  · rw [bracketEquiv_moduleEquiv, map_smul, SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty,
      map_zero]
    rfl

/-! ### Skein algebras of surfaces -/

section Surface

variable [FiniteDimensional ℝ E] {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F)

/-- The isomorphism of skein algebras is the one of the skein modules of the thickened surface. -/
theorem algEquiv_apply (hA : algebraMap R R' (A : R) = (A' : R')) (x : R' ⊗[R] SkeinAlgebra o R A) :
    algEquiv o hA x = moduleEquiv (thickenedOrientation o) hA x :=
  rfl

/-- The isomorphism of skein algebras keeps the class of a system of curves on the surface. -/
theorem algEquiv_tmul_curveClass (hA : algebraMap R R' (A : R) = (A' : R')) (r : R') (C : Set F) :
    algEquiv o hA (r ⊗ₜ curveClass o R A C) = r • curveClass o R' A' C :=
  moduleEquiv_tmul_mk (thickenedOrientation o) hA r _

/-- It sends the product of two classes, the stack of two links, to the product of the classes of
the same links. -/
theorem algEquiv_tmul_mul (hA : algebraMap R R' (A : R) = (A' : R')) (C D : Set F) :
    algEquiv o hA (1 ⊗ₜ (curveClass o R A C * curveClass o R A D)) =
      curveClass o R' A' C * curveClass o R' A' D := by
  rw [← one_smul R' (curveClass o R' A' C), ← one_smul R' (curveClass o R' A' D),
    ← algEquiv_tmul_curveClass o hA, ← algEquiv_tmul_curveClass o hA, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]

end Surface

end Published2.SkeinCoefficients.Sanity
