/-
The trace of a finite-dimensional vector space is a Serre trace.
-/
import Canon.Published.SerreDuality.SerreTrace
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Serre traces of vector spaces

A finite-dimensional vector space is its own value under the Serre functor of the category of all
vector spaces.

## Main results

* `Published.SerreDuality.isSerreTrace_trace`: the trace of endomorphisms is a Serre trace.
-/

namespace Published.SerreDuality

open CategoryTheory

universe u

variable {k : Type u} [Field k]

/-- The trace of the endomorphisms of a finite-dimensional vector space is a Serre trace,
in the category of all vector spaces. -/
theorem isSerreTrace_trace (P : ModuleCat.{u} k) [Module.Finite k P] :
    IsSerreTrace (LinearMap.trace k P ∘ₗ (ModuleCat.homLinearEquiv (S := k)).toLinearMap :
      Module.Dual k (P ⟶ P)) := by
  intro Y
  let b := Module.finBasis k P
  constructor
  · intro g g' hgg'
    ext y
    refine b.ext_elem fun i => ?_
    have h : LinearMap.trace k P (g.hom ∘ₗ (b.coord i).smulRight y) =
        LinearMap.trace k P (g'.hom ∘ₗ (b.coord i).smulRight y) :=
      LinearMap.congr_fun hgg' (ModuleCat.ofHom ((b.coord i).smulRight y))
    have hcomp : ∀ g : Y ⟶ P, g.hom ∘ₗ (b.coord i).smulRight y = (b.coord i).smulRight (g.hom y) :=
      fun g => by ext; simp
    simpa [hcomp, LinearMap.trace_smulRight] using h
  · intro φ
    let g : Y →ₗ[k] P := ∑ i, (φ ∘ₗ (ModuleCat.homLinearEquiv (S := k)).symm.toLinearMap ∘ₗ
      LinearMap.smulRightₗ (b.coord i)).smulRight (b i)
    refine ⟨ModuleCat.ofHom g, LinearMap.ext fun h => ?_⟩
    have hg : ∀ y i, b.repr (g y) i = φ (ModuleCat.ofHom ((b.coord i).smulRight y)) := by
      intro y i
      simp [g, Finsupp.single_apply]
      rfl
    have hh : h = ∑ i, ModuleCat.ofHom ((b.coord i).smulRight (h.hom (b i))) :=
      ModuleCat.hom_ext (b.ext fun j => by simp [ModuleCat.hom_sum, Finsupp.single_apply])
    change LinearMap.trace k P (g ∘ₗ h.hom) = φ h
    rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, hg]
    rw [← map_sum, ← hh]

end Published.SerreDuality
