import Canon.Lemmas.Skein.Functoriality
import Canon.Published2.SkeinCoefficients

/-!
# Skein modules and maps that reverse orientation

An embedding of oriented 3-manifolds that reverses orientation exchanges the two smoothings of
every crossing.  It therefore induces a map of Kauffman bracket skein modules that is semilinear
along a homomorphism of the coefficients exchanging `A` and `A⁻¹`.

## Main definitions and results

* `Published2.SkeinReversal.map o o' σ hA j`: the map `[L] ↦ [j(L)]` of an embedding `j` that
  reverses orientation.
* `Published2.SkeinReversal.map_mk`: its value on the class of a framed link.
-/

open scoped Manifold ContDiff TensorProduct
open Skein

noncomputable section

namespace Published2.SkeinReversal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M']
  {R : Type*} [CommRing R] {R' : Type*} [CommRing R'] {A : Rˣ} {A' : R'ˣ}

/-- The map of Kauffman bracket skein modules induced by an embedding `j : M → M'` of oriented
3-manifolds that **reverses orientation**: it sends the class of every framed link `L` to the class
of its image `j(L)`.  The image of a skein triple `(L₊, L₀, L∞)` is a skein triple with the two
smoothings exchanged, so the map does not commute with the multiplication by `A`; it is semilinear
along a homomorphism `σ` of the coefficients that sends `A⁻¹` to the unit `A'` of `M'`, so that it
sends `A w` to `A'⁻¹` times the image of `w`.

See more: przytycki-fundamentals-kbsm p.6
Convention: in the source `σ` exchanges `A` and `A⁻¹` in the ring of Laurent polynomials; an embedding is a smooth injective map with invertible differentials, and for a map `j` that is not one, or does not reverse orientation, the value is zero. -/
def map (o : Manifold.Orientation I M) (o' : Manifold.Orientation I' M') (σ : R →+* R')
    (hA : σ ((A⁻¹ : Rˣ) : R) = (A' : R')) (j : M → M') :
    SkeinModule o R A →ₛₗ[σ] SkeinModule o' R' A' :=
  letI := σ.toAlgebra
  { toFun := fun w => SkeinCoefficients.moduleEquiv o' hA
      (1 ⊗ₜ SkeinModule.negEquiv o' R A (SkeinModule.map o (-o') R A j w))
    map_add' := fun v w => by simp only [map_add, TensorProduct.tmul_add]
    map_smul' := fun r w => by
      simp only [SkeinCoefficients.moduleEquiv_tmul, one_smul, map_smul, map_smulₛₗ]
      rfl }

variable {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- An embedding that reverses orientation sends the class of a framed link to the class of its
image. -/
theorem map_mk {σ : R →+* R'} (hA : σ ((A⁻¹ : Rˣ) : R) = (A' : R')) {j : M → M'}
    (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (ho : o.Reverses o' j)
    (L : FramedLink I M) :
    map o o' σ hA j (SkeinModule.mk o R A L) = SkeinModule.mk o' R' A' (L.map j) := by
  let _ := σ.toAlgebra
  refine (SkeinCoefficients.moduleEquiv_tmul o' hA 1 _).trans ((one_smul _ _).trans ?_)
  rw [SkeinModule.map_mk hj hinj ho]
  exact SkeinModule.coeffChange_mk o' σ hA (L.map j)

end Published2.SkeinReversal
