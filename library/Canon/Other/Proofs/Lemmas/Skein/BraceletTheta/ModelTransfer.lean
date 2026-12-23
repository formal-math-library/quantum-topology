import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.Relabelled
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SeedModel

/-!
# From the seed of a triangulation to a seed that models it

What is proved in the seed of a triangulation, pointed expansions and key inequalities, holds in
every seed that models it, with the indices relabelled.

## Main results

* `Canon.IdealTriangulation.IsSeedModel.isPointedExpansion`
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

open MarkedSurface

variable {S : MarkedSurface} {k : Type} [CommRing k] {v : kˣ} {D : Type*} [DivisionRing D]
  [Algebra k D] {ι : MullerAlgebra S k v →ₐ[k] D}

/-- A pointed expansion in the seed of a triangulation is one in a seed that models it. -/
theorem IdealTriangulation.IsSeedModel.isPointedExpansion {T : IdealTriangulation S}
    {κ : Type*} [DecidableEq κ] [Fintype κ] {ex : Finset κ} {σ : Fin T.numEdges ≃ κ}
    {Q : QuantumSeed v D ex} (hm : T.IsSeedModel ι σ Q)
    {Q₁ : QuantumSeed v D T.gluing.interiorEdges} (h₁ : T.IsTriangulationSeed ι Q₁)
    {m : Fin T.numEdges → ℤ} {P : (T.gluing.interiorEdges →₀ ℕ) → ℤ[T;T⁻¹]} {f : D}
    (hP : Q₁.IsPointedExpansion m P f) :
    Q.IsPointedExpansion (m ∘ σ.symm) (P ∘ (hm.haveRelabelledMatrices h₁).degreeEquiv.symm) f :=
  (hm.haveRelabelledMatrices h₁).isPointedExpansion (hm.single_eq h₁) hP

end Canon

end
