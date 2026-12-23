/-
The pull-back of differential forms as a morphism of dg algebras.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Published3.Manifold.DeRhamAlgebra
import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# The pull-back homomorphism

A smooth map `f : M → N` pulls the differential forms on `N` back to forms on `M`. This respects the
wedge product and the exterior derivative.

## Main definitions

* `Published3.deRhamPullback f`: the pull-back `f^* : Ω^*(N) → Ω^*(M)`, a morphism of commutative
  dg algebras.
-/

open scoped Manifold ContDiff DirectSum
open CategoryTheory Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3

universe u v

variable {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type v} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  (f : C^∞⟮I, M; J, N⟯)

namespace DeRhamForms

/-- The pull-back of the smooth forms of degree `q`. -/
def pullbackForm (q : ℕ) : smoothForms J N q →ₗ[ℝ] smoothForms I M q where
  toFun η := ⟨Manifold.pullback I J f η.1, η.2.pullback f.contMDiff⟩
  map_add' η θ := Subtype.ext (pullback_add f η.1 θ.1)
  map_smul' c η := Subtype.ext (pullback_smul f c η.1)

/-- The pull-back of forms as a homomorphism of algebras. -/
def pullback : DeRhamForms J N →ₐ[ℝ] DeRhamForms I M :=
  DirectSum.toAlgebra ℝ (fun q => smoothForms J N q) (fun q => of I M q ∘ₗ pullbackForm f q)
    rfl fun α β => by
      have h : pullbackForm f _ (wedge J N _ _ α β) =
          wedge I M _ _ (pullbackForm f _ α) (pullbackForm f _ β) :=
        Subtype.ext (WedgeAlgebra.pullback_wedgeForms f α.1 β.1)
      exact (congrArg (of I M _) h).trans (of_mul_of _ _).symm

variable {f}

theorem pullback_of {q : ℕ} (η : smoothForms J N q) :
    pullback f (of J N q η) = of I M q (pullbackForm f q η) :=
  DirectSum.toAddMonoid_of (β := fun q => smoothForms J N q)
    (fun q => (of I M q ∘ₗ pullbackForm f q).toAddMonoidHom) q η

theorem pullback_mem {n : ℤ} {η : DeRhamForms J N} (hη : η ∈ deg J N n) :
    pullback f η ∈ deg I M n := by
  obtain rfl | ⟨q, θ, rfl, rfl⟩ := eq_zero_or_of hη
  · rw [map_zero]
    exact zero_mem _
  · rw [pullback_of]
    exact of_mem _

theorem pullback_d (η : DeRhamForms J N) : pullback f (d J N η) = d I M (pullback f η) := by
  induction η using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add η θ hη hθ => simp only [map_add, hη, hθ]
  | of q η =>
    have h : pullbackForm f (q + 1) (diff J N q η) = diff I M q (pullbackForm f q η) :=
      Subtype.ext (Manifold.extDeriv_pullback η.2 f.contMDiff).symm
    exact (congrArg (pullback f) (d_of η)).trans ((pullback_of _).trans ((congrArg _ h).trans
      ((d_of _).symm.trans (congrArg (d I M) (pullback_of η).symm))))

end DeRhamForms

/-- The **pull-back homomorphism** `f^* : Ω^*(N) → Ω^*(M)` of a smooth map `f : M → N`, a morphism
of commutative dg algebras: the form `f^* η` takes at `x` the value of `η` at `f x` on the images of
the tangent vectors under the differential of `f`.

Original citation: Bott, Tu, Differential Forms in Algebraic Topology.
See more: standard notion (Michor, Topics in Differential Geometry, 9.5 and 11.1; Robbin, Salamon, Introduction
to Differential Topology; Gathmann, Algebraic Topology of Smooth Manifolds, Definition 13.6) -/
def deRhamPullback : deRhamAlgebra J N ⟶ deRhamAlgebra I M :=
  ObjectProperty.homMk
    { toAlgHom := DeRhamForms.pullback f
      map_mem := DeRhamForms.pullback_mem
      map_d := DeRhamForms.pullback_d }

end Published3
