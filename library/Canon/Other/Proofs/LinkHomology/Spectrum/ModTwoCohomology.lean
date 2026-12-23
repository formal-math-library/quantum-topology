import Canon.Other.Proofs.LinkHomology.Spectrum.Desuspension
import Canon.Other.Proofs.Manifold.SingularChain
import Mathlib.Algebra.Field.ZMod

/-!
# Reduced cohomology with coefficients in the field of two elements

Singular cochains modulo two are functions of singular simplices. Those of a based space that
vanish on the simplices at the base point give its reduced cohomology, and with the shift of
degrees that of a formal desuspension.
-/

noncomputable section

namespace Canon

namespace LinkHomology

variable (X : Type) [TopologicalSpace X]

/-- The coboundary of singular cochains modulo two: the sum of the values on the faces. -/
def modTwoCoboundary (n : ℕ) :
    (SingularSimplex X n → ZMod 2) →ₗ[ZMod 2] (SingularSimplex X (n + 1) → ZMod 2) :=
  LinearMap.pi fun σ => ∑ i : Fin (n + 2), LinearMap.proj (σ.face i)

theorem modTwoCoboundary_apply {n : ℕ} (f : SingularSimplex X n → ZMod 2)
    (σ : SingularSimplex X (n + 1)) :
    modTwoCoboundary X n f σ = ∑ i : Fin (n + 2), f (σ.face i) := by
  simp [modTwoCoboundary]

variable (x₀ : X)

/-- The cochains that vanish on the simplices at the base point. -/
def basedCochains (n : ℕ) : Submodule (ZMod 2) (SingularSimplex X n → ZMod 2) :=
  LinearMap.ker (LinearMap.proj (ContinuousMap.const _ x₀ : SingularSimplex X n))

theorem mem_basedCochains {n : ℕ} {f : SingularSimplex X n → ZMod 2} :
    f ∈ basedCochains X x₀ n ↔ f (ContinuousMap.const _ x₀) = 0 :=
  Iff.rfl

theorem modTwoCoboundary_mem_basedCochains {n : ℕ} {f : SingularSimplex X n → ZMod 2}
    (hf : f ∈ basedCochains X x₀ n) : modTwoCoboundary X n f ∈ basedCochains X x₀ (n + 1) := by
  rw [mem_basedCochains, modTwoCoboundary_apply]
  exact Finset.sum_eq_zero fun i _ => hf

/-- The reduced cocycles modulo two. -/
def modTwoCocycles (n : ℕ) : Submodule (ZMod 2) (SingularSimplex X n → ZMod 2) :=
  basedCochains X x₀ n ⊓ LinearMap.ker (modTwoCoboundary X n)

/-- The reduced coboundaries modulo two. -/
def modTwoCoboundaries : (n : ℕ) → Submodule (ZMod 2) (SingularSimplex X n → ZMod 2)
  | 0 => ⊥
  | n + 1 => (basedCochains X x₀ n).map (modTwoCoboundary X n)

/-- The reduced singular cohomology `H̃^m(X; ℤ/2)` of a space with base point `x₀`: the cocycles
modulo two that vanish on the simplices at the base point, modulo the coboundaries of such
cochains. It is `0` for negative `m`.

-/
def reducedCohomologyModTwo : ℤ → ModuleCat.{0} (ZMod 2)
  | .ofNat m => ModuleCat.of (ZMod 2)
      (modTwoCocycles X x₀ m ⧸ (modTwoCoboundaries X x₀ m).comap (modTwoCocycles X x₀ m).subtype)
  | .negSucc _ => ModuleCat.of (ZMod 2) PUnit

namespace DesuspendedSpace

/-- The degree `i` reduced cohomology modulo two of a formal desuspension by `d`: the degree
`i + d` reduced cohomology modulo two of the based space.

-/
def cohomologyModTwo (P : DesuspendedSpace) (i : ℤ) : ModuleCat.{0} (ZMod 2) :=
  reducedCohomologyModTwo P.space P.base (i + P.shift)

end DesuspendedSpace

end LinkHomology

end Canon

end
