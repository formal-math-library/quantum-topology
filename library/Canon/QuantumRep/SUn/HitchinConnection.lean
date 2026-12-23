/-
Hitchin's tensor, the operator built from it, and Hitchin's connection in the Verlinde bundles.
-/
import Canon.QuantumRep.SUn.Representation
import Canon.Geometry.Manifold.FlatConnection.SUnModuli

/-!
# Hitchin's connection

A tangent vector of Teichmüller space, given by a path `c` and a time `t`, deforms the complex
structure `J` of the prequantised moduli space.  The part of the deformation from the conjugate
tangent bundle to the holomorphic one is a symmetric bivector `G` contracted with the symplectic
form: Hitchin's tensor.  Out of `G`, the Ricci potential and its derivative one builds a second
order operator on the sections of the `k`-th power of the line bundle; the trivial connection
minus this operator is Hitchin's connection on the Verlinde bundle.

A section of the `k`-th power is a function on the circle bundle, and its covariant derivative is
taken along vectors upstairs, on which it depends only through their projections.

The pointwise linear algebra, the shape of the two formulas and the Ricci potential of one
complex structure are stated first, for any vector space, operator or manifold.

## Main definitions

* `QuantumRep.SUn.QuantumModuli.IsHitchinTensor`: Hitchin's tensor.
* `QuantumRep.SUn.QuantumModuli.IsHitchinFormula`: the second order operator built from it.
* `QuantumRep.SUn.QuantumModuli.hitchinConnection`: Hitchin's connection.
* `QuantumRep.SUn.QuantumModuli.endHitchinConnection`: the connection it induces on endomorphisms.
-/

open FlatConnection MeasureTheory
open scoped Manifold ContDiff MatrixGroups Real Topology

noncomputable section

namespace QuantumRep.SUn

section LinearAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `G` is the symmetric bivector in the `(1, 0)`-vectors of the complex structure `J` whose
contraction with the form `ω` is the `(1, 0)`-part of the endomorphism `J'`: it is symmetric,
vanishes on covectors that are conjugate linear for `J`, and at `(α, ω(·, Y))` it is the value of
`α` at `(J'Y - √-1 JJ'Y)/2`.

See more: andersen-asymptotic-faithfulness p.6
Convention: the pointwise algebra of Hitchin's tensor, for any real vector space and any maps in place of the complex structure, its variation and the form. -/
structure IsContractedBivector (J J' : E → E) (covector : E → E →L[ℝ] ℂ)
    (G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)) : Prop where
  symm : ∀ α β, G α β = G β α
  vanish : ∀ α β, (∀ X, α (J X) = -Complex.I * α X) → G α β = 0
  contract : ∀ α Y, G α (covector Y) = (1 / 2 : ℂ) * (α (J' Y) - Complex.I * α (J (J' Y)))

end LinearAlgebra

/-- `X_j` and the coefficients `a_ij` decompose the bivector `G`: its value at `(α, covector Z)` is
`∑ a_ij α(X_i) η(X_j, Z)`, so that its contraction with `η` is the contraction of
`∑ a_ij X_i ⊗ X_j`. -/
def IsBivectorDecomposition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)) (covector : E → E →L[ℝ] ℂ) (η : E → E → ℝ)
    {N : ℕ} (a : Fin N → Fin N → ℂ) (X : Fin N → E) : Prop :=
  ∀ α Z, G α (covector Z) = ∑ i, ∑ j, a i j * α (X i) * (η (X j) Z : ℂ)

/-- The covector `B(·, Y)` with complex values of a real bilinear form `B`. -/
def complexCovector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (Y : E) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (B.flip Y)

/-- If `J'` is the variation of the complex structure `J` along a tangent vector, `J''` is that
along the tangent vector turned by `√-1`: it is `J J'`. -/
def IsRotatedVariation {E : Type*} (J J' J'' : E → E) : Prop :=
  ∀ X, J'' X = J (J' X)

/-- The number `λ` for which the anticanonical bundle of the moduli space of rank `n` and degree
`d` is the `2λ`-th power of the line bundle: `gcd(n, d)`. -/
def ricciConstant (n : ℕ) (d : ZMod n) : ℕ :=
  Nat.gcd n d.val

section RicciPotential

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]

/-- `F` is a Ricci potential of the complex structure `J` on `M` for the curvature form `2πΩ` and
the constant `l`: it is one of a Kähler structure with this complex structure and this form, and
it is integrable, so that its average is zero. -/
def HasRicciPotential (Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (J : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (l : ℕ) (F : M → ℝ) : Prop :=
  ∃ (K : Manifold.KahlerStructure I fun x => (2 * π) • Ω x)
    (vol : Manifold.LiouvilleMeasure I fun x => (2 * π) • Ω x)
    (ric : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
    K.J = J ∧ Integrable F vol.μ ∧ Manifold.IsRicciPotential K vol l ric F

end RicciPotential

/-- The combination `-(Δ + 2D + 8πk f s) / (8π(k + l))` of the second order term `Δ`, the first
order term `D`, the function `f` and the value `s` of a section, at level `k` with shift `l`. -/
def hitchinCombination (k l : ℕ) (Δ D f s : ℂ) : ℂ :=
  -(1 / (8 * π * ((k : ℂ) + l))) * (Δ + 2 * D + 8 * π * k * f * s)

/-- The value at `p` of the formula on `s`, for a covariant derivative `D`, vectors `W_i` near `p`
with coefficients `a_ij`, the values `dF_j` of the differential of the potential on the `W_j` and
the value `f`: the second order term is `∑ D_{W_i} (a_ij D_{W_j} s)` and the first order term
`∑ a_ij dF_j D_{W_i} s`. -/
def hitchinFormulaValue {X V : Type*} (D : (X → ℂ) → X → V → ℂ) (k l : ℕ) {N : ℕ}
    (a : Fin N → Fin N → X → ℂ) (W : Fin N → X → V) (dF : Fin N → ℂ) (f : ℂ) (s : X → ℂ)
    (p : X) : ℂ :=
  hitchinCombination k l (∑ i, ∑ j, D (fun q => a i j q * D s q (W j q)) p (W i p))
    (∑ i, ∑ j, a i j p * dF j * D s p (W i p)) f (s p)

/-- `z` is the derivative of a real function along the `(1, 0)`-part `(v - √-1 Iv) / 2` of a
tangent vector `v`: `F` is the function along a path with velocity `v` at `t`, `F'` along one with
velocity `Iv`. -/
def IsHolomorphicDerivative (F F' : ℝ → ℝ) (z : ℂ) (t : ℝ) : Prop :=
  ∃ a b : ℝ, HasDerivAt F a t ∧ HasDerivAt F' b t ∧ z = ((a : ℂ) - Complex.I * b) / 2

/-- The derivative along a path minus an operator: `d/dτ S(c τ)` at `t`, point by point, less
`u` at the velocity of the path applied to `S (c t)`. -/
def derivSubOperator {A V X : Type*} (velocity : (ℝ → A) → ℝ → V)
    (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (S : A → X → ℂ) (c : ℝ → A) (t : ℝ) : X → ℂ :=
  fun p => deriv (fun τ => S (c τ) p) t - u (c t) (velocity c t) (S (c t)) p

/-- The commutator of `derivSubOperator` with a family of maps `Φ`, applied to `S`. -/
def derivSubOperatorHom {A V X : Type*} (velocity : (ℝ → A) → ℝ → V)
    (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (Φ : A → (X → ℂ) → X → ℂ) (S : A → X → ℂ)
    (c : ℝ → A) (t : ℝ) : X → ℂ :=
  derivSubOperator velocity u (fun a => Φ a (S a)) c t -
    Φ (c t) (derivSubOperator velocity u S c t)

/-- `Φ` is a smooth section of the endomorphism bundle of a vector bundle over a space `T`.  The
elements `a` of `A` with `valid a` are the points of `T`, two that are the `same` being one point,
and the fibres are spaces of functions on `P`.  At every point `Φ` maps the fibre into itself,
linearly; it is one map for all the elements of `A` that are this point; and over every smooth
two-parameter `family` of points it takes smooth families of functions in the fibres to smooth
ones. -/
def IsSmoothEndomorphismFamily {A E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] {valid : A → Prop} (fibre : ∀ a, valid a → Submodule ℂ (P → ℂ))
    (same : A → A → Prop) (family : (ℝ → ℝ → A) → Prop) (Φ : A → (P → ℂ) → P → ℂ) : Prop :=
  (∀ a ha, ∀ s ∈ fibre a ha, Φ a s ∈ fibre a ha ∧
    ∀ s' ∈ fibre a ha, ∀ z : ℂ, Φ a (z • s + s') = z • Φ a s + Φ a s') ∧
  (∀ a a', same a a' → ∀ ha, ∀ s ∈ fibre a ha, Φ a' s = Φ a s) ∧
  ∀ Γ, family Γ → ∀ s : ℝ × ℝ → P → ℂ, (∀ z, ∃ hz, s z ∈ fibre (Γ z.1 z.2) hz) →
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℂ) ∞ (fun q : (ℝ × ℝ) × P => s q.1 q.2) →
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℂ) ∞
        fun q : (ℝ × ℝ) × P => Φ (Γ q.1.1 q.1.2) (s q.1) q.2

end QuantumRep.SUn

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The covector `ω(·, Y)` at a point of the moduli space, with complex values, for the symplectic
form `ω`. -/
def formCovector (m : irreducibleModuli g n d) (Y : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ :=
  letI := Q.charted
  complexCovector (Q.symplecticForm m : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ) Y

/-- Hitchin's tensor `G(v)` of the tangent vector `v` of Teichmüller space that the path `c` has
at time `t`: at every point a symmetric complex bilinear form on complex covectors which vanishes
on the covectors of type `(0, 1)`, that is, a symmetric tensor in the holomorphic tangent bundle,
and whose contraction with the symplectic form `ω`, that of Atiyah and Bott, is the part of the
derivative `J'` of the complex structure that goes from the conjugate tangent bundle to the
holomorphic one: for every covector `α` and vector `Y` the value at `(α, ω(·, Y))` is `α` of the
`(1, 0)`-part of `J'Y`.

See more: andersen-asymptotic-faithfulness p.6
See more: andersen-asymptotic-faithfulness p.7
See more: andersen-asymptotic-faithfulness p.6
Convention: `ω` is `PrequantumModuli`'s, `(2n/gcd(n,d))` times the pairing of Atiyah and Bott for `tr(XY)/8π²`, the Chern form of `L`; the part of type `(1, 0)` of a vector `Z` is `(Z - √-1 JZ)/2`; a covector has type `(0, 1)` when it is conjugate linear for `J`. -/
def IsHitchinTensor (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : IsSmoothMarkingCurve c) (t : ℝ)
    (G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)) : Prop :=
  ∀ m, IsContractedBivector (Q.complexStructure (c t) (hc.1 t) m)
    (Q.complexStructureVariation c hc t m) (Q.formCovector m) (G m)

/-- Functions `F h` on the moduli space are the Ricci potentials of its complex structures: for
the Kähler manifold `(M, J h, ω)` with `ω = 2πΩ` the curvature form of `L` they are smooth on the
irreducible locus, real, integrable with average zero, and `Ric = 2λω + 2√-1∂∂̄F`, where `λ` is
the number with `K⁻¹ = L^2λ`, that is `λ = gcd(n, d)`.

See more: andersen-asymptotic-faithfulness p.7
See more: andersen-asymptotic-faithfulness p.7
Convention: `λ` is the source's `n` when `d = 0`; in general the anticanonical class is `2 gcd(n, d)` times the ample generator; on a singular moduli space the potential lives on the smooth locus and is integrable there. -/
def AreRicciPotentials
    (F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ) : Prop :=
  letI := Q.charted
  letI := Q.isManifold
  letI : MeasurableSpace (irreducibleModuli g n d) := borel _
  haveI : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  ∀ h hh,
    HasRicciPotential (𝓡 (moduliDim g n)) Q.symplecticForm (Q.J h hh) (ricciConstant n d) (F h)

/-- The operators `u(v) = u_{G(v)}` of level `k`.  Along every path they are, on smooth sections,

`u_G s = -(Δ_G s + 2∇_{G∂F} s + 8πk f s) / (8π(k + λ))`, with `λ = gcd(n, d)`,

where `G` is Hitchin's tensor, taken like `∂F` in the Chern form `Ω` of `L`, `F` the Ricci
potential and `f` the derivative of `F` along the
`(1, 0)`-part `(v - √-1 Iv) / 2` of the tangent vector `v`, where `Iv` is the tangent vector along
which `J` has the derivative `J J'`.  Near a point, with `G = ∑ g_ab X_a ⊗ X_b` for Hamiltonian
vector fields `X_a`, lifted upstairs to `W_a`, the trace that defines `Δ_G s` is
`∑ ∇_{X_a}(g_ab ∇_{X_b} s)`, because a Hamiltonian vector field has no divergence, and `G∂F` is
`∑ g_ab dF(X_b) X_a`.

See more: andersen-asymptotic-faithfulness p.7
See more: andersen-asymptotic-faithfulness p.8
See more: andersen-asymptotic-faithfulness p.6
See more: andersen-asymptotic-faithfulness p.7
See more: andersen-asymptotic-faithfulness p.7
Convention: differs from the printed (3), which, as we read it, does not preserve `V_k`: `λ = gcd(n,d)` for `n` as `L` generates Pic; with `½` in the `(0,1)`-part, `u = -(Δ + 2∇_{G∂F} + 4kf)/4(k+λ)` in units `ω = 2πΩ` (curvature `-√-1ω`; on the plane the printed sign, as we read it, does not hold and looks like a misprint); `G` in the first slot, `f` along `v^{1,0}`. -/
def IsHitchinFormula (k : ℕ+) (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)) : Prop :=
  ∃ F, Q.AreRicciPotentials F ∧
    ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∃ (G : irreducibleModuli g n d →
        LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ))
      (f : irreducibleModuli g n d → ℂ) (c' : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
      (hc' : IsSmoothMarkingCurve c'),
      Q.IsHitchinTensor c hc t G ∧ c' t = c t ∧
      (∀ m, IsRotatedVariation (Q.complexStructure (c t) (hc.1 t) m)
        (Q.complexStructureVariation c hc t m) (Q.complexStructureVariation c' hc' t m)) ∧
      (∀ m, IsHolomorphicDerivative (fun τ => F (c τ) m) (fun τ => F (c' τ) m) (f m) t) ∧
      ∀ s ∈ Q.smoothSections k, ∀ (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) (N : ℕ)
        (a : Fin N → Fin N → irreducibleModuli g n d → ℂ)
        (H : Fin N → irreducibleModuli g n d → ℝ)
        (W : Fin N → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → EuclideanSpace ℝ
            (Fin (moduliDim g n + 1))),
        (∀ i j, Q.IsSmoothFunction (fun m => (a i j m).re) ∧
          Q.IsSmoothFunction fun m => (a i j m).im) →
        (∀ i, Q.IsSmoothFunction (H i)) →
        (∀ᶠ q in 𝓝 p, ∀ i Y, Q.form (Q.projIrr q) (Q.dproj q (W i q)) Y =
          Q.dFunction (H i) (Q.projIrr q) Y) →
        (∀ᶠ q in 𝓝 p, IsBivectorDecomposition (G (Q.projIrr q)) (Q.formCovector (Q.projIrr q))
          (Q.form (Q.projIrr q)) (fun i j => a i j (Q.projIrr q))
          fun i => Q.dproj q (W i q)) →
        u (c t) (markingVelocity c t) s p = hitchinFormulaValue (Q.cov k) k (ricciConstant n d)
          (fun i j q => a i j (Q.projIrr q)) W
          (fun j => (Q.dFunction (F (c t)) (Q.projIrr p) (Q.dproj p (W j p)) : ℂ))
          (f (Q.projIrr p)) s p

variable {Q} {k : ℕ+} {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
  (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}

/-- Hitchin's connection `∇̂_v = ∇̂ᵗ_v - u_{G(v)}` of level `k`: the covariant derivative of a
family of sections `S`, read as a section of the trivial bundle over Teichmüller space, along the
tangent vector of the path `c` at time `t` is the derivative of `τ ↦ S (c τ)` at `t`, taken point
by point, minus `u_{G(v)}` applied to `S (c t)`.  Where `u` satisfies the equation
`(√-1/2) J'∇¹·⁰ s + ∇⁰·¹(u(v)s) = 0`, as `IsHitchinOperator` asks, it preserves the Verlinde bundle,
on which it is meant.

See more: andersen-asymptotic-faithfulness p.6
See more: andersen-asymptotic-faithfulness p.7
See more: andersen-asymptotic-faithfulness p.6
Convention: in the source's setting, where `M` is the moduli space with its prequantum bundle; a tangent vector of Teichmüller space is given by a path of marked Fuchsian representations and a time; the derivative of a family that is not differentiable is zero, and the connection is meant for smooth families. -/
def hitchinConnection (_hu : Q.IsHitchinFormula k u)
    (S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
        → ℂ) :
    (ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) → ℝ →
        {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ :=
  derivSubOperator markingVelocity u S

/-- `Φ` gives a smooth section of the endomorphism bundle of the Verlinde bundle: at every point of
Teichmüller space a linear map of the fibre into itself, the same for all the markings `h` of the
point, and varying smoothly with it.  Off the fibres `Φ` may be anything, so every smooth section of
the endomorphism bundle is given by one.

Smoothness is asked over the smooth two-parameter families of marked Fuchsian representations, where
`Φ` takes smooth families of holomorphic sections to smooth families. -/
def IsEndomorphismSection (Q : QuantumModuli g n d) (k : ℕ+)
    (Φ : (SurfaceGroupExtension g →* SL(2, ℝ)) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →
        {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) : Prop :=
  IsSmoothEndomorphismFamily (𝓡 (moduliDim g n + 1)) (fun h hh => Q.verlindeFibre k h hh)
    SameMarkedStructure
    (fun Γ => (∀ σ, IsSmoothMarkingCurve (Γ σ)) ∧ ∀ (x : Fin g × Fin 2) (i j : Fin 2),
      ContDiff ℝ ∞ fun z : ℝ × ℝ => (markedGenerator (Γ z.1 z.2) x).1 i j) Φ

/-- The connection on the endomorphisms of the Verlinde bundle induced by Hitchin's connection
`∇̂`: for a section `Φ` of the endomorphisms and a section `S` of the Verlinde bundle,
`(∇̂ᵉΦ)(S) = ∇̂(Φ S) - Φ(∇̂ S)`.  It depends on `Φ` only through its restrictions to the fibres
when `∇̂ S` lies in the fibre, and on a constant family it is `∇̂ᵉᵗΦ + [Φ, u]`.

See more: andersen-asymptotic-faithfulness p.8
See more: andersen-asymptotic-faithfulness p.8
Convention: in the source's setting, where `M` is the moduli space with its prequantum bundle; `Φ` is a family of maps of the sections of which only the values on the fibres matter. -/
def endHitchinConnection (_hu : Q.IsHitchinFormula k u)
    (Φ : (SurfaceGroupExtension g →* SL(2, ℝ)) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →
        {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)
    (_hΦ : Q.IsEndomorphismSection k Φ)
    (S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
        → ℂ)
    (_hS : ∀ h hh, S h ∈ Q.verlindeFibre k h hh) :
    (ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) → ℝ →
        {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ :=
  derivSubOperatorHom markingVelocity u Φ S

end QuantumRep.SUn.QuantumModuli

end
