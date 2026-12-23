/-
The operators by which skeins of a surface act on the quantum spaces of that surface.
-/
import Canon.WRT.LevelSpace
import Canon.Lemmas.QuantumRep.LaurentOperator
import Canon.Lemmas.WRT.SkeinOperator

/-!
# Curve operators

For a closed oriented surface `F` cut out by a Heegaard splitting `s` of the 3-sphere, the SU(2)
theory of Blanchet, Habegger, Masbaum and Vogel with `p = 2 k` has as space `V_k(F)` the skein
module of one handlebody at `ζ_k = -exp(iπ/(2k))` modulo the kernel of the Hopf pairing with the
other.  Skeins of the thickened surface act on it through a collar.  The curve operator of a
skein with Laurent polynomial coefficients is this action after setting the variable to `ζ_k`.

## Main definition

* `QuantumRep.curveOperator s k`: the map `f ↦ Op_k(f)` into the endomorphisms of `V_k(F)`.
-/

open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace QuantumRep

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F] [T2Space F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The curve operator `Op_k(f)`, as a function of the skein `f` of `F × ℝ` over `ℂ[A, A⁻¹]`:
the endomorphism of `V_k(F)`, the skein module at `ζ_k` of the first handlebody of `s` modulo
the kernel of the Hopf pairing, by which the class of `f` at `A = ζ_k` acts through the collar.
It is additive and sends `p • f` to `p(ζ_k) • Op_k(f)`; it carries the product of skeins to the
composite of operators.  For `k ≥ 2` another splitting along the same surface gives the same
operators, up to one isomorphism of the two spaces for all skeins
(`FurtherNotions.QuantumAction.exists_linearEquiv_curveOperator`).

See more: charles-marche-multicurves p.7
See more: charles-marche-multicurves p.7
Convention: for `k < 2`, outside the source's range, the same formula with `WRT.levelRoot k`; `Σ`, connected as in the source, is the surface `F` of a Heegaard splitting `s` of the 3-sphere; `V_k(Σ)` is the BHMV space of `s` in skein form, its collar action `ρ_k`; `Σ × [0,1]` is `Σ × ℝ`. -/
def curveOperator (s : WRT.HeegaardSplitting oF g) (k : ℕ) :
    Skein.SkeinModule (Skein.thickenedOrientation oF) ℂ[T;T⁻¹] Skein.laurentVariable
      →ₛₗ[LaurentPolynomial.eval₂ (RingHom.id ℂ) (WRT.levelRoot k)]
        Module.End ℂ (WRT.BHMVSpace s ℂ (WRT.levelRoot k)) where
  toFun f := WRT.skeinOperator s ℂ (WRT.levelRoot k)
    (Skein.SkeinModule.specialize (Skein.thickenedOrientation oF) (WRT.levelRoot k) f)
  map_add' f f' := by
    obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ (WRT.levelRoot k)
    simp only [← hρ, map_add]
  map_smul' p f := by
    obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ (WRT.levelRoot k)
    simp only [← hρ, map_smulₛₗ, RingHom.id_apply]

end QuantumRep
