/-
The symplectic form of the moduli space of flat SU(n)-connections.
-/
import Canon.QuantumRep.SUn.Prequantum
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The moduli space of flat `SU(n)`-connections as a symplectic manifold

In genus at least two the irreducible locus of the moduli space is a manifold, with the smooth
structure `QuantumRep.SUn.moduliAtlas`.  Its tangent space at the class of a connection `A` is the
cohomology `H¹(Σ, d_A)`, on which the integral of the products of forms is a symplectic form.

## Main definitions

* `Supplements.ModuliTangent.ofCocycle`: the identification of `H¹(Σ, d_A)` with the tangent space
  of the moduli space.
* `QuantumRep.SUn.atiyahBottForm n d`: the symplectic form of Atiyah and Bott.
-/

open FurtherTheory.Faithful FlatConnection
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep.SUn

variable {g n : ℕ} {d : ZMod n} [hg : Fact (2 ≤ g)]

/-- The smooth structure of the irreducible locus. -/
instance chartedSpaceIrreducibleModuli :
    ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d) :=
  (moduliAtlas hg.out n d).1

instance isManifoldIrreducibleModuli :
    IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d) :=
  (moduliAtlas hg.out n d).2.1

end QuantumRep.SUn

namespace Supplements.ModuliTangent

open QuantumRep.SUn

variable {g n : ℕ} {d : ZMod n} [hg : Fact (2 ≤ g)] (ρ : IrreducibleRep g n d)

/-- The identification `H¹(Σ, d_A) ≅ T_[A] M` at the connection `A` with the holonomy `ρ`, as a map
on cocycles: the velocity of a curve of representations goes to the tangent vector of the curve of
their classes. -/
def ofCocycle :
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) // IsTangentMap ρ L} :=
  Classical.indefiniteDescription _
    (IsModuliAtlas.exists_isTangentMap (moduliAtlas hg.out n d).2.2 (two_pos.trans_le hg.out) ρ)

/-- Cocycles for the tangent vectors of `M`, one in each class, depending linearly on the vector. -/
def toCocycle : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ρ.tangentCocycles :=
  ((ofCocycle ρ).1.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (ofCocycle ρ).2.surjective)).choose

end Supplements.ModuliTangent

namespace QuantumRep.SUn

open Supplements

variable {g n : ℕ} {d : ZMod n} [hg : Fact (2 ≤ g)]

variable (n d) in
/-- **The symplectic form of Atiyah and Bott** on the moduli space `M` of flat `SU(n)`-connections
on a surface `Σ` of genus at least two, where `M` is a manifold, on the irreducible locus.  The
tangent space at the class of a connection `A` is `H¹(Σ, d_A)`, and on the classes of two closed
forms `φ₁` and `φ₂` with values in `ad P` it is `ω(φ₁, φ₂) = ∫ {φ₁ ∧ φ₂}`, whatever the choice of
`A` and of the forms.

See more: andersen-asymptotic-faithfulness p.5
Convention: `{X, Y} = tr(XY)/8π²`: the normalisation of p.5 leaves the sign open, and with this sign `M` with `I = -*`, also of p.5, is a Kähler manifold (proved).  `A` is given by its holonomy, the forms by their periods, the integral by `atiyahBottPairing` (all proved equal). -/
def atiyahBottForm (m : irreducibleModuli g n d) :
    TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] ℝ :=
  let ρ := (isOpenQuotientMap_toModuli.surjective m).choose
  ((pairingForm ρ).compl₁₂ (ModuliTangent.toCocycle ρ) (ModuliTangent.toCocycle ρ) :
    LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin (moduliDim g n)))).toContinuousBilinearMap

end QuantumRep.SUn

end
