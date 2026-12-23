/-
Hermitian line bundles over the moduli space of flat SU(n)-connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.SymplecticForm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Topology.Algebra.MulAction

/-!
# Line bundles over the moduli space

The moduli space `M` of flat `SU(n)`-connections with holonomy `exp(2πid/n)` around a puncture
carries the symplectic form `ω` of Atiyah and Bott.  Here are the Hermitian line bundles with a
connection over `M`, among them those whose curvature is a multiple of `ω`.  A line bundle is
recorded by its circle bundle over `M`; the connection, by a one-form on the part over the
irreducible locus, where `M` is a manifold.

## Main definitions

* `Supplements.ModuliLineBundle g n d`: the line bundles with a connection.
* `Supplements.ModuliLineBundle.HasChernForm`: the curvature is a multiple of `ω`.
* `QuantumRep.SUn.moduliAtlas`, `QuantumRep.SUn.moduliForm`: the smooth structure and the
  symplectic form of `M`.
-/

open FlatConnection
open scoped Manifold ContDiff Real

noncomputable section

namespace QuantumRep.SUn

/-- The smooth structure of the moduli space `M`, on the irreducible locus: a real function is
smooth when it is smooth along every smooth curve of representations. -/
def moduliAtlas {g : ℕ} (hg : 2 ≤ g) (n : ℕ) (d : ZMod n) :
    {_A : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d) //
      IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d) ∧
        ∀ f : irreducibleModuli g n d → ℝ, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f ↔
          ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ →
            ContDiff ℝ ∞ fun t => f (γ t).toModuli} :=
  Classical.indefiniteDescription _
    (FurtherTheory.Faithful.exists_isModuliAtlas (two_pos.trans_le hg) n d)

/-- The symplectic form `ω(φ₁, φ₂) = ∫ {φ₁ ∧ φ₂}` of the moduli space: on the velocities of two
curves of representations it is the pairing of their classes in `H¹(Σ, d_A)`. -/
def moduliForm {g : ℕ} (hg : 2 ≤ g) (n : ℕ) (d : ZMod n) :
    letI := (moduliAtlas hg n d).1
    haveI := (moduliAtlas hg n d).2.1
    {Ω : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ]
        TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] ℝ //
      (∃ σ : SymplecticForm (𝓡 (moduliDim g n)) (irreducibleModuli g n d),
        ∀ m v w, σ.toFun m ![v, w] = Ω m v w) ∧
      ∀ (γ γ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ)
        (hγ' : IsSmoothRepCurve γ') (h : γ 0 = γ' 0), Ω (γ 0).toModuli
          (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ))
          (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ) :
            EuclideanSpace ℝ (Fin (moduliDim g n))) =
          atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h.symm)} :=
  letI := (moduliAtlas hg n d).1
  haveI := (moduliAtlas hg n d).2.1
  Classical.indefiniteDescription _
    (FurtherTheory.Faithful.IsModuliAtlas.exists_atiyahBottForm (moduliAtlas hg n d).2.2
      (two_pos.trans_le hg))

/-- The number `n / gcd(n, d)`: the least positive level at which the moduli space has a
prequantum line bundle. -/
def ampleMultiple (n : ℕ) (d : ZMod n) : ℕ :=
  n / Nat.gcd n d.val

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  [IsManifold I ∞ P]

/-- The one-form `θ` has the curvature form `F`: the equation `dθ = -2πF`, evaluated on smooth
vector fields. -/
def HasCurvatureForm (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ)
    (F : Π p : P, TangentSpace I p → TangentSpace I p → ℝ) : Prop :=
  ∀ X Y : Π p : P, TangentSpace I p,
    ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P)) →
    ContMDiff I I.tangent ∞ (fun p => (⟨p, Y p⟩ : TangentBundle I P)) →
    ∀ p : P,
      (id (mfderiv I 𝓘(ℝ) (fun q => θ q (Y q)) p (X p)) : ℝ) -
        (id (mfderiv I 𝓘(ℝ) (fun q => θ q (X q)) p (Y p)) : ℝ) -
        θ p (VectorField.mlieBracket I X Y p) =
      -(2 * π) * F p (X p) (Y p)

/-- The curve `q` is differentiable and horizontal for the one-form `θ` at time `t`. -/
def IsHorizontalAt (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) (q : ℝ → P) (t : ℝ) : Prop :=
  MDifferentiableAt 𝓘(ℝ) I q t ∧ θ (q t) (mfderiv 𝓘(ℝ) I q t (1 : ℝ)) = 0

end Connection

end QuantumRep.SUn

namespace Supplements

open QuantumRep.SUn

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **A Hermitian line bundle with a unitary connection** over the moduli space `M` of flat
`SU(n)`-connections on a closed surface of genus `g ≥ 2` minus a point, with holonomy `exp(2πid/n)`
around it, `n ≥ 1`.  It is the circle bundle of its unit vectors over all of `M`, with a connection
form `θ` over the irreducible locus, where `M` is a manifold; the transport along smooth families of
connections is continuous at reducible ones.  For `g ≥ 2` and `n ≥ 2` there is one with the Chern
form `(2n / gcd(n, d)) ω`, and the integral multiples of this form are the only multiples of `ω`
other than zero that occur (`Supplements.LineBundle.Sanity.exists_hasChernForm_iff`).  Over the
irreducible locus the circle bundle consists of the unit vectors of a smooth Hermitian line bundle
with a unitary connection, with the same sections and covariant derivatives
(`Supplements.ModuliLineBundle.exists_lineBundle`); for `n` and `d` coprime, when `M` is a
manifold, every such line bundle over `M` occurs
(`Supplements.ModuliLineBundle.exists_of_lineBundle`).

See more: standard notion (the circle bundle of a Hermitian line bundle, with the connection form of a unitary
connection: Andersen, Asymptotic faithfulness of the quantum SU(n) representations of the mapping
class groups, arXiv:math/0204084, §2; Jeffrey, Ramras and Weitsman, The prequantum line bundle on
the moduli space of flat SU(N) connections on a Riemann surface and the homotopy of the large N
limit, arXiv:1411.4360, abstract and §1)
Convention: where `M` has reducible points, the connection is that of the irreducible locus, a manifold, with a transport that is continuous at the reducible points; `θ` is the connection form divided by `√-1`; any curvature is allowed: that it is a multiple of `ω` is a law of `PrequantumModuli`. 

The curvature may be any two-form.  The bundles whose curvature is a multiple of the symplectic form
`ω` of `M` are singled out by `ModuliLineBundle.HasChernForm`, and the prequantum line bundle, for
which this multiple is fixed, is `QuantumRep.SUn.PrequantumModuli`. -/
structure ModuliLineBundle (g n : ℕ) (d : ZMod n) extends NeZero n where
  /-- The standing hypothesis on the surface. -/
  two_le_genus : 2 ≤ g
  /-- The circle bundle. -/
  Total : Type
  [topology : TopologicalSpace Total]
  [t2 : T2Space Total]
  [compact : CompactSpace Total]
  [action : MulAction Circle Total]
  [continuousSMul : ContinuousSMul Circle Total]
  /-- The projection to the moduli space. -/
  proj : Total → SpecialUnitaryModuli g n d
  isQuotientMap_proj : Topology.IsQuotientMap proj
  proj_eq_iff : ∀ p q, proj p = proj q ↔ ∃ c : Circle, c • p = q
  free : ∀ (c : Circle) (p : Total), c • p = p → c = 1
  /-- Charts on the circle bundle over the irreducible locus. -/
  [chartedBundle : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    {p : Total // proj p ∈ irreducibleModuli g n d}]
  [isManifoldBundle : IsManifold (𝓡 (moduliDim g n + 1)) ∞
    {p : Total // proj p ∈ irreducibleModuli g n d}]
  contMDiff_proj : letI := (moduliAtlas two_le_genus n d).1
    ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞
      fun p : {p : Total // proj p ∈ irreducibleModuli g n d} =>
        (⟨proj p.1, p.2⟩ : irreducibleModuli g n d)
  surjective_mfderiv_proj : letI := (moduliAtlas two_le_genus n d).1
    ∀ p : {p : Total // proj p ∈ irreducibleModuli g n d},
    Function.Surjective (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n))
      (fun p : {p : Total // proj p ∈ irreducibleModuli g n d} =>
        (⟨proj p.1, p.2⟩ : irreducibleModuli g n d)) p)
  contMDiff_rotation : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) (𝓡 (moduliDim g n + 1)) ∞
    fun q : ℝ × {p : Total // proj p ∈ irreducibleModuli g n d} =>
      (⟨Circle.exp q.1 • q.2.1, ((proj_eq_iff _ _).2 ⟨_, rfl⟩) ▸ q.2.2⟩ :
        {p : Total // proj p ∈ irreducibleModuli g n d})
  /-- The connection form, divided by `√-1`. -/
  θ : Π p : {p : Total // proj p ∈ irreducibleModuli g n d},
    TangentSpace (𝓡 (moduliDim g n + 1)) p →L[ℝ] ℝ
  contMDiff_θ : ∀ X : Π p : {p : Total // proj p ∈ irreducibleModuli g n d},
    TangentSpace (𝓡 (moduliDim g n + 1)) p,
    ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 (moduliDim g n + 1))
          {p : Total // proj p ∈ irreducibleModuli g n d})) →
      ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) ∞ fun p => θ p (X p)
  θ_vertical : ∀ p : {p : Total // proj p ∈ irreducibleModuli g n d},
    θ p (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1))
      (fun t : ℝ => (⟨Circle.exp t • p.1, ((proj_eq_iff _ _).2 ⟨_, rfl⟩) ▸ p.2⟩ :
        {p : Total // proj p ∈ irreducibleModuli g n d})) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin (moduliDim g n + 1))) = 1
  θ_invariant : ∀ (t : ℝ) (p : {p : Total // proj p ∈ irreducibleModuli g n d})
    (v : TangentSpace (𝓡 (moduliDim g n + 1)) p),
    θ _ (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1))
      (fun q : {p : Total // proj p ∈ irreducibleModuli g n d} =>
        (⟨Circle.exp t • q.1, ((proj_eq_iff _ _).2 ⟨_, rfl⟩) ▸ q.2⟩ :
          {p : Total // proj p ∈ irreducibleModuli g n d})) p v) = θ p v
  /-- Along a smooth family of representations, reducible ones included, some continuous lift to
  the bundle is horizontal over the irreducible locus. -/
  exists_horizontal_lift : ∀ γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d),
    (∀ (x : Fin g × Fin 2) (i j : Fin n), ContDiff ℝ ∞ fun t => ((γ t).1 (some x)).1 i j) →
    ∃ c : ℝ → Total, Continuous c ∧ (∀ t, proj (c t) = Quotient.mk'' (γ t)) ∧
      ∀ (t : ℝ) (q : ℝ → {p : Total // proj p ∈ irreducibleModuli g n d}),
        (∀ᶠ s in nhds t, (q s).1 = c s) → IsHorizontalAt (𝓡 (moduliDim g n + 1)) θ q t

variable {g n : ℕ} {d : ZMod n} (L : ModuliLineBundle g n d)

instance : TopologicalSpace L.Total := L.topology

instance : T2Space L.Total := L.t2

instance : CompactSpace L.Total := L.compact

instance : MulAction Circle L.Total := L.action

instance : ContinuousSMul Circle L.Total := L.continuousSMul

instance : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    {p : L.Total // L.proj p ∈ irreducibleModuli g n d} :=
  L.chartedBundle

instance : IsManifold (𝓡 (moduliDim g n + 1)) ∞
    {p : L.Total // L.proj p ∈ irreducibleModuli g n d} :=
  L.isManifoldBundle

/-- The curvature of the connection is `-2π√-1` times the multiple `r` of the symplectic form `ω`
of the moduli space: so the Chern form is `rω`. -/
def ModuliLineBundle.HasChernForm (r : ℝ) : Prop :=
  letI := (moduliAtlas L.two_le_genus n d).1
  HasCurvatureForm (𝓡 (moduliDim g n + 1)) L.θ fun p v w =>
    r * (moduliForm L.two_le_genus n d).1 ⟨L.proj p.1, p.2⟩
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n))
        (fun q : {p : L.Total // L.proj p ∈ irreducibleModuli g n d} =>
          (⟨L.proj q.1, q.2⟩ : irreducibleModuli g n d)) p v)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n))
        (fun q : {p : L.Total // L.proj p ∈ irreducibleModuli g n d} =>
          (⟨L.proj q.1, q.2⟩ : irreducibleModuli g n d)) p w)

end Supplements

end
