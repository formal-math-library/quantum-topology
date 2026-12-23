import Canon.Surface.MeyerCocycle
import Canon.Surface.ToHomeoMod
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# The cocycle of the core of the Casson invariant

From a crossed homomorphism `k` on the mapping class group with values in the first homology one
forms the difference of the intersection number `k(φ⁻¹) · k(ψ)` and three times the signature
cocycle.  The core of the Casson invariant is the rational function whose coboundary this
difference is.

## Main definitions

* `Surface.coreCocycle o hQ hb k`: the function `(φ, ψ) ↦ k(φ⁻¹) · k(ψ) - 3 τ(φ, ψ)`, with `τ`
  minus Meyer's signature of the matrices on homology.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {g : ℕ}
  {b : Module.Basis (Fin g ⊕ Fin g) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
  {Q : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}

/-- The integral function `c - 3 τ` of two mapping classes.  For a crossed homomorphism
`k : Mod o → H₁(S; ℤ)`, the intersection form `Q` and a symplectic basis `b` it is
`c(φ, ψ) = Q(k(φ⁻¹), k(ψ))` minus three times the signature cocycle `τ(φ, ψ) = -τ'(ρ φ, ρ ψ)`,
where `ρ` gives the matrix on `H₁` in the basis `b` and `τ'` is `Matrix.meyerSignature`.  It is
defined for every `k`; only for `k` equal to `C ∘ τ₁` on the Torelli group, genus at least two and
one boundary circle does Morita call the function with this coboundary **the core of the Casson
invariant**.

See more: mss-torelli-group-johnson p.2
See more: Morita, Casson's invariant for homology 3-spheres and characteristic classes of surface bundles I (1989)
Convention: τ is minus Meyer's matrix formula τ' in a symplectic basis, `a_i · b_i = 1`: the orientation convention in which `c - 3τ = c + 3τ'` is rationally a coboundary; `k` is any crossed homomorphism, the restriction to `C ∘ τ₁` on the Torelli group being a hypothesis of the theorem. -/
def coreCocycle (_hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (_hb : IsSymplecticBasis o b)
    (k : groupCohomology.cocycles₁
      (Rep.of ((HomeoMod.homologyAction o).comp (Mod.toHomeoMod o (∅ : Set S)))))
    (p : Mod o (∅ : Set S) × Mod o (∅ : Set S)) : ℤ :=
  Q (k p.1⁻¹) (k p.2) -
    3 * -HomeoMod.homologySignature o b (Mod.toHomeoMod o ∅ p.1, Mod.toHomeoMod o ∅ p.2)

end Surface
