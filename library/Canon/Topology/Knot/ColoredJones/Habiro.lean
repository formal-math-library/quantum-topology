import Canon.Topology.Knot.BottomTangle.UniversalInvariant
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.PiTensorProduct.Basis


noncomputable section

open PowerSeries QuantumSl2

universe u

namespace QuantumSl2

def evenRepSubalgebra : Subalgebra laurentRing (Polynomial laurentRing) :=
  Algebra.adjoin laurentRing {repClass laurentRing 1 ^ 2}

def repSigma (n : ℕ) : Polynomial laurentRing :=
  let q : laurentRing := ⟨qUnit, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let q' : laurentRing := ⟨(qUnit⁻¹ : ℚ⟦X⟧ˣ), Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩
  ∏ i ∈ Finset.range n,
    (repClass laurentRing 1 ^ 2 - Polynomial.C (q ^ (i + 1) + 2 + q' ^ (i + 1)))

end QuantumSl2

end
