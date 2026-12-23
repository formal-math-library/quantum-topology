import Canon.RepresentationTheory.QuantumGroup.SawinCondition
import Canon.LinearAlgebra.RootSystem.WeightLattice
import Canon.RepresentationTheory.Lie.IntegralWeight
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.LinearAlgebra.RootSystem.Irreducible

namespace RootPairing

variable {ι R M N : Type*} [Fintype ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- The root `θ` is a long dominant root: it lies in `Λ^+` (`⟨θ, α_iˇ⟩ ∈ ℕ` for every simple
root `α_i`) and no root is longer for the invariant form `P.RootForm`. For `g` simple this is
the root Sawin calls `θ`.

See more: sawin-roots-of-unity, §1, p. 6.
Catalogue: qt-def-sawin-weyl-alcove-weights. -/
def Base.IsLongDominantRoot (b : P.Base) (θ : ι) : Prop :=
  P.root θ ∈ b.dominantWeightMonoid ∧
    ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root θ) (P.root θ)

/-- The root `φ` is a short dominant root: it lies in `Λ^+` and no root is shorter for the
invariant form `P.RootForm`. For `g` simple this is the root Sawin calls `φ`, a short root
in `Φ ∩ Λ^+`; when `g` is simply laced it is `θ`.

See more: sawin-roots-of-unity, §1, p. 6.
Catalogue: qt-def-sawin-weyl-alcove-weights. -/
def Base.IsShortDominantRoot (b : P.Base) (φ : ι) : Prop :=
  P.root φ ∈ b.dominantWeightMonoid ∧
    ∀ j, P.RootForm (P.root φ) (P.root φ) ≤ P.RootForm (P.root j) (P.root j)

variable (P) in
/-- Sawin's inner product `⟨x, y⟩`, normalised by `⟨α, α⟩ = 2` for every short root: the form
`P.RootForm` divided by half the square length of the short root `φ`. It is Sawin's form when
`φ` is a short root of an irreducible `P`; for another index `φ` it is another multiple of
`P.RootForm` (no junk value: the body is the rescaled form at any `φ`).

See more: sawin-roots-of-unity, §1, prose, pdf p. 5.
Catalogue: qt-def-sawin-weyl-alcove-weights. -/
noncomputable def sawinForm (φ : ι) (x y : M) : R :=
  2 * P.RootForm x y / P.RootForm (P.root φ) (P.root φ)

variable (P) in
open Classical in
/-- Sawin's `θ₀`: `θ` if `D` divides `l′` and `φ` otherwise, where `l′ = QuantumGroup.sawinHalf l`
and `D = ⟨θ, θ⟩ / ⟨φ, φ⟩` is the ratio of the square length of the long roots to that of
the short roots; `D ∣ l′` is read as `l′ ⟨φ, φ⟩ = n ⟨θ, θ⟩` for a natural number `n`.

See more: sawin-roots-of-unity, §4, p. 18.
Catalogue: qt-def-sawin-weyl-alcove-weights. -/
noncomputable def sawinAlcoveRoot (θ φ : ι) (l : ℕ) : ι :=
  if ∃ n : ℕ, (QuantumGroup.sawinHalf l : R) * P.RootForm (P.root φ) (P.root φ) =
      n * P.RootForm (P.root θ) (P.root θ) then θ else φ

/-- Sawin's principal Weyl alcove `C_l`: the region `⟨x + ρ, α_i⟩ ≥ 0` for every simple root
`α_i`, `⟨x + ρ, θ⟩ ≤ l′` if `D ∣ l′`, and `⟨x + ρ, α_i⟩ ≥ 0`, `⟨x + ρ, φ⟩ ≤ l′` otherwise,
with `⟨ , ⟩ = P.sawinForm φ`, `ρ = b.rho`, `l′ = QuantumGroup.sawinHalf l` and `θ`, `φ` the long
and the short dominant root (`hθ`, `hφ`; the body does not read them). For `l = 0` (outside the
source, which takes `l` positive) the region is the single point `-ρ` (not proved here).
See more: sawin-roots-of-unity, §2, Lemma 1, pdf p. 10.
Catalogue: qt-def-sawin-principal-weyl-alcove. -/
noncomputable def Base.principalWeylAlcove [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (b : P.Base) (θ φ : ι) (_hθ : b.IsLongDominantRoot θ) (_hφ : b.IsShortDominantRoot φ)
    (l : ℕ) : Set M :=
  {x | (∀ i ∈ b.support, 0 ≤ P.sawinForm φ (x + b.rho) (P.root i)) ∧
    P.sawinForm φ (x + b.rho) (P.root (P.sawinAlcoveRoot θ φ l)) ≤ QuantumGroup.sawinHalf l}

/-- Sawin's `Λ^l = {λ ∈ Λ^+ | ⟨λ + ρ, θ₀⟩ < l′}`; Sawin asserts (not proved here) these are the
weights in the interior of the principal Weyl alcove `C_l`: `Λ^+` is `b.dominantWeightMonoid`,
`ρ = b.rho`, `⟨ , ⟩ = P.sawinForm φ`,
`θ₀ = P.sawinAlcoveRoot θ φ l` and `l′ = QuantumGroup.sawinHalf l`, for `θ`, `φ` the long and
the short dominant root (`hθ`, `hφ`; the body does not read them). For `l = 0` (outside the
source, which takes `l` positive) the set is empty (not proved here).
See more: sawin-roots-of-unity, §4, prose, pdf p. 18.
Catalogue: qt-def-sawin-weyl-alcove-weights. -/
noncomputable def Base.sawinAlcoveWeights [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (b : P.Base) (θ φ : ι) (_hθ : b.IsLongDominantRoot θ) (_hφ : b.IsShortDominantRoot φ)
    (l : ℕ) : Set M :=
  {x | x ∈ b.dominantWeightMonoid ∧
    P.sawinForm φ (x + b.rho) (P.root (P.sawinAlcoveRoot θ φ l)) < QuantumGroup.sawinHalf l}

end RootPairing
