import Canon.Skein.Chebyshev.Threading
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots


noncomputable section

open Set
open scoped Manifold ContDiff

namespace IsPrimitiveRoot

def halfIntAdjoin (ζ : ℂ) : Subalgebra ℤ ℂ :=
  Algebra.adjoin ℤ {(2 : ℂ)⁻¹, ζ}

variable {N : ℕ} {ζ : ℂ}

def halfIntAdjoinUnit (hζ : IsPrimitiveRoot ζ (2 * N)) (hN : Odd N) : (halfIntAdjoin ζ)ˣ where
  val := ⟨ζ, show ζ ∈ Algebra.adjoin ℤ {(2 : ℂ)⁻¹, ζ} from
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton ζ))⟩
  inv := ⟨ζ ^ (2 * N - 1), show ζ ^ (2 * N - 1) ∈ Algebra.adjoin ℤ {(2 : ℂ)⁻¹, ζ} from
    pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton ζ))) _⟩
  val_inv := Subtype.ext <| by
    change ζ * ζ ^ (2 * N - 1) = 1
    rw [← pow_succ', Nat.sub_add_cancel (by have := hN.pos; omega), hζ.pow_eq_one]
  inv_val := Subtype.ext <| by
    change ζ ^ (2 * N - 1) * ζ = 1
    rw [← pow_succ, Nat.sub_add_cancel (by have := hN.pos; omega), hζ.pow_eq_one]

end IsPrimitiveRoot

namespace Kauffman

variable {N : ℕ} {ζ : ℂ} (hN : Odd N) (hζ : IsPrimitiveRoot ζ (2 * N))

abbrev rootOfUnitySkeinModule {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
    [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M) :
    Type _ :=
  skeinModule M o (IsPrimitiveRoot.halfIntAdjoin ζ) (hζ.halfIntAdjoinUnit hN)

abbrev rootOfUnitySkeinAlgebra {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
    (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × Ioo (-1 : ℝ) 1)) : Type _ :=
  SkeinAlgebra F o (IsPrimitiveRoot.halfIntAdjoin ζ) (hζ.halfIntAdjoinUnit hN)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)
  (R : Type*) [CommRing R] (A : Rˣ)

end Kauffman

namespace AddSubmonoid

variable {M : Type*} [AddMonoid M]

def IsIndivisible (P : AddSubmonoid M) (p : M) : Prop :=
  p ∈ P ∧ p ≠ 0 ∧ ∀ s ∈ P, ∀ t ∈ P, s + t = p → s = 0 ∨ t = 0

end AddSubmonoid
