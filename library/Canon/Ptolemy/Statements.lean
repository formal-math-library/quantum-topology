import Canon.Gauge.CheegerChernSimons.Invariant
import Canon.Ptolemy.BlochElement
import Canon.Ptolemy.CollapseSigns
import Canon.Ptolemy.Determines
import Canon.Ptolemy.LiftedVertex
import Canon.Ptolemy.Regulator
import Canon.Ptolemy.Signs
import Canon.Ptolemy.SymPower

/-!
# Ptolemy varieties and complex volume

The theorems of Garoufalidis, Thurston and Zickert: points of the Ptolemy variety are generically
decorated boundary-unipotent representations, the regulator of their elements of the extended
Bloch group gives the complex volume, and complex volume scales by `(n + 1).choose 3` under the
irreducible representation of `SL(2, ℂ)`.
-/

open scoped Manifold ContDiff Real

universe u v

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The Ptolemy variety parametrises generically decorated representations.** Let `M` be a
compact connected oriented 3-manifold with non-empty boundary and `g` an ordered triangulation
of `M` with its boundary components collapsed, whose vertices are exactly the collapsed points.
Let `n ≥ 2`. By equivariance a representation takes the stabiliser of a vertex with the coset `a N`
into `a N a⁻¹`; so a decorated representation is boundary-unipotent. The Ptolemy coordinates of a
generic decoration of a boundary-unipotent representation are well defined, form a point of the
Ptolemy variety and are unchanged by equivalence; every point arises, from equivalent decorated
representations only; so every point determines a boundary-unipotent representation up to
conjugation.

Catalogue: qt-thm-w-ptolemy-varieties-parametrise-generically-decora
First proved or stated (we believe): Garoufalidis, Thurston, Zickert (2011), The complex volume of SL(n,C)-representations of 3-manifolds. -/
theorem decoratedRepresentation_variety_bijection (o : Manifold.Orientation (𝓡∂ 3) M)
    (hb : ((𝓡∂ 3).boundary M).Nonempty) {τ : Type v} [Finite τ] (g : TetrahedralGluing τ)
    (hord : ∀ f b c, b ≠ f.2 → c ≠ f.2 → b < c → g.vertexMap f b < g.vertexMap f c)
    (h : g.space ≃ₜ BoundaryCollapse M)
    (hv : h '' g.idealVertices = BoundaryCollapse.conePoints M) (x₀ : M) {n : ℕ} (hn : 2 ≤ n) :
    let ι := g.toManifold h hv
    let bd := (𝓡∂ 3).boundary M
    (∀ d : DecoratedRepresentation g ι x₀ n, FundamentalGroup.IsUnipotentOn bd d.rep ∧
      ∀ (v : LiftedVertex g ι x₀) (a : Matrix.SpecialLinearGroup (Fin n) ℂ), d.vertexCoset v = a →
        ∀ p ∈ MulAction.stabilizer (FundamentalGroup M x₀) v,
          a⁻¹ * d.rep p * a ∈ unipotentSubgroup n) ∧
    (∀ d : DecoratedRepresentation g ι x₀ n, d.IsGeneric →
      FundamentalGroup.IsUnipotentOn bd d.rep →
      (∃! c, d.HasCoordinates c) ∧
      ∀ c, d.HasCoordinates c → c ∈ variety g n ∧
        ∀ d' : DecoratedRepresentation g ι x₀ n, d.Equivalent d' → d'.HasCoordinates c) ∧
    (∀ c ∈ variety g n, ∃ d : DecoratedRepresentation g ι x₀ n,
      (d.IsGeneric ∧ FundamentalGroup.IsUnipotentOn bd d.rep ∧ d.HasCoordinates c) ∧
      ∀ d' : DecoratedRepresentation g ι x₀ n,
        d'.IsGeneric → FundamentalGroup.IsUnipotentOn bd d'.rep → d'.HasCoordinates c →
          d.Equivalent d') ∧
    ∀ c ∈ variety g n, ∃ ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ,
      FundamentalGroup.IsUnipotentOn bd ρ ∧
      (∃ d : DecoratedRepresentation g ι x₀ n,
        d.IsGeneric ∧ d.HasCoordinates c ∧ d.rep = ρ) ∧
      ∀ d : DecoratedRepresentation g ι x₀ n, d.IsGeneric →
        FundamentalGroup.IsUnipotentOn bd d.rep → d.HasCoordinates c →
          ∃ a, ∀ p, d.rep p = a * ρ p * a⁻¹ := sorry

/-- **Complex volume of a Ptolemy point.** Let `M` be a compact connected oriented 3-manifold,
possibly without boundary, `g` an ordered gluing of tetrahedra whose space is homeomorphic to `M`
with each boundary component collapsed, and `n ≥ 2`. Every point `c` of the Ptolemy variety
determines a boundary-unipotent representation `ρ` of `π₁(M)`, unique up to conjugation; the
tetrahedra have one tuple `ε` of orientation signs; for it the element `λ(c)` lies in the extended
Bloch group, does not depend on the logarithms and depends only on the conjugacy class of `ρ`; and
the regulator, a homomorphism on the extended Bloch group, carries it to the
Cheeger–Chern–Simons invariant `i Vol_ℂ(ρ)`.

Catalogue: qt-thm-w-complex-volume-of-a-ptolemy-point-via-the-extend

Convention: the regulator is gtz p.14's: for `z = exp u`, `u = Log z + pπi`, `v = Log (1-z) + qπi`, `Li₂ z + u (Log (1-z) - qπi)/2 - π²/6`; the alternative `Li₂ (exp u) + u v/2 - π²/6`, principal `Li₂`, differs by `qπi u`: equal at `q = 0`, it does not vanish on lifted five-term relations and is not the regulator.
First proved or stated (we believe): Zickert (2009), The volume and Chern–Simons invariant of a representation [n = 2]; Garoufalidis, Thurston, Zickert (2011), The complex volume of SL(n,C)-representations of 3-manifolds [general n]. -/
theorem regulator_blochElement_eq_cheegerChernSimons (o : Manifold.Orientation (𝓡∂ 3) M)
    {τ : Type v} [Fintype τ] (g : TetrahedralGluing τ)
    (hord : ∀ f b c, b ≠ f.2 → c ≠ f.2 → b < c → g.vertexMap f b < g.vertexMap f c)
    (h : g.space ≃ₜ BoundaryCollapse M) (x₀ : M) {n : ℕ} (hn : 2 ≤ n) :
    (∀ c ∈ variety g n, ∃ ρ,
      FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ ∧ Determines g h x₀ c ρ ∧
      ∀ ρ', Determines g h x₀ c ρ' → ∃ a, ∀ p, ρ' p = a * ρ p * a⁻¹) ∧
    (∀ c ∈ variety g n, ∃ ℓ, IsLogarithm g c ℓ) ∧
    (∃! ε, HasCollapseSigns o g h ε) ∧
    ∀ ε (hε : HasCollapseSigns o g h ε),
      (∀ c (hc : c ∈ variety g n) ℓ (hℓ : IsLogarithm g c ℓ),
        blochElement g hε hc hℓ ∈ ExtendedBloch.blochGroup) ∧
      (∀ c (hc : c ∈ variety g n) ℓ (hℓ : IsLogarithm g c ℓ) ℓ' (hℓ' : IsLogarithm g c ℓ'),
        blochElement g hε hc hℓ = blochElement g hε hc hℓ') ∧
      (∀ c (hc : c ∈ variety g n) ℓ (hℓ : IsLogarithm g c ℓ)
          c' (hc' : c' ∈ variety g n) ℓ' (hℓ' : IsLogarithm g c' ℓ') ρ ρ',
        Determines g h x₀ c ρ → Determines g h x₀ c' ρ' →
          (∃ a, ∀ p, ρ' p = a * ρ p * a⁻¹) →
          blochElement g hε hc hℓ = blochElement g hε hc' hℓ') ∧
      ∃ R : ExtendedBloch.blochGroup →+ ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2),
        (∀ (x : ExtendedBloch.Cover →₀ ℤ)
            (hx : ExtendedBloch.PreBlochGroup.mk x ∈ ExtendedBloch.blochGroup),
          R ⟨ExtendedBloch.PreBlochGroup.mk x, hx⟩ =
            x.sum fun w k => k • ExtendedBloch.regulator w) ∧
        ∀ c (hc : c ∈ variety g n) ℓ (hℓ : IsLogarithm g c ℓ)
            (hB : blochElement g hε hc hℓ ∈ ExtendedBloch.blochGroup) ρ,
          Determines g h x₀ c ρ →
          {v | Gauge.IsCheegerChernSimonsInvariant o ρ v} =
            {R ⟨blochElement g hε hc hℓ, hB⟩} :=
  sorry

/-- **Scaling of the complex volume.** For a boundary-unipotent representation `ρ` of a compact
connected oriented 3-manifold in `SL(2, ℂ)` and `n ≥ 2` the representation `σₙ ∘ ρ` is
boundary-unipotent, both have a Cheeger–Chern–Simons invariant, and the complex volumes, `-i`
times the invariants, satisfy `Vol_ℂ(σₙ ∘ ρ) = C(n + 1, 3) Vol_ℂ(ρ)` modulo `4 π² i`, the
indeterminacy of the invariants in `SL(n, ℂ)`, and so modulo `i π²`.

Catalogue: qt-thm-w-complex-volume-scales-by-binomial-n-1-3-under-th
First proved or stated (we believe): Garoufalidis, Thurston, Zickert (2011), The complex volume of SL(n,C)-representations of 3-manifolds. -/
theorem cheegerChernSimons_symPowerRep (o : Manifold.Orientation (𝓡∂ 3) M) (x₀ : M) {n : ℕ}
    (hn : 2 ≤ n) (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hρ : FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ) :
    FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M)
      ((symPowerRep n).comp ρ) ∧
    (∃! v, Gauge.IsCheegerChernSimonsInvariant o ρ v) ∧
    (∃! v, Gauge.IsCheegerChernSimonsInvariant o ((symPowerRep n).comp ρ) v) ∧
    ∀ c c' : ℂ,
      Gauge.IsCheegerChernSimonsInvariant o ρ
        (c : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) →
      Gauge.IsCheegerChernSimonsInvariant o ((symPowerRep n).comp ρ)
        (c' : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) →
      (QuotientAddGroup.mk (-Complex.I * c') :
          ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2 * Complex.I)) =
        (n + 1).choose 3 • QuotientAddGroup.mk (-Complex.I * c) ∧
      (QuotientAddGroup.mk (-Complex.I * c') :
          ℂ ⧸ AddSubgroup.zmultiples (Complex.I * (π : ℂ) ^ 2)) =
        (n + 1).choose 3 • QuotientAddGroup.mk (-Complex.I * c) := sorry

end Ptolemy
