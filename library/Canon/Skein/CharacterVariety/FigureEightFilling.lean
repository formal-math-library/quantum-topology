import Canon.Skein.CharacterVariety.TorusKnot
import Canon.Skein.CharacterVariety.APolynomial
import Canon.Skein.Algebra.LocalBasis

noncomputable section

open scoped Manifold ContDiff

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "𝕀" => Set.Ioo (-1 : ℝ) 1

namespace Skein

/-- The slope subvariety `H(p/q) = {(µ, λ) ∈ ℂ* × ℂ* : µ^p λ^q = 1}`, in coordinates `(l, m)`.
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 21, equation (3).
Catalogue: qt-def-the-slope-subvariety-h-p-q-of-c-x-c. -/
def slopeTorus (p q : ℤ) : Set (ℂˣ × ℂˣ) :=
  {x | x.2 ^ p * x.1 ^ q = 1}

/-- The slope subvariety `X(p/q) ⊆ X(T²)`: the image `π(H(p/q))` in the trace model.
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 22, prose.
Catalogue: qt-def-the-slope-subvariety-x-p-q-of-the-torus-character-variety-x. -/
def slopeCharacterLocus (p q : ℤ) : Set torusCharacterVariety :=
  torusCover '' slopeTorus p q

/-- The ideal `(µ^p λ^q - 1) = (l^q m^p - 1)` of `ℂ[l^{±1}, m^{±1}]`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §5.2, unnumbered.
Catalogue: qt-def-the-scheme-h-p-q. -/
def slopeIdeal (p q : ℤ) : Ideal TorusCoverRing :=
  Ideal.span {TorusCoverRing.monomial q p - 1}

/-- The scheme `H(p/q) = Spec ℂ[µ^{±1}, λ^{±1}]/(µ^p λ^q - 1)`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §5.2, unnumbered.
Catalogue: qt-def-the-scheme-h-p-q. -/
def slopeScheme (p q : ℤ) : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (TorusCoverRing ⧸ slopeIdeal p q))

/-- The parametrisation `x ↦ (µ, λ) = (x^{-q}, x^p)` of `H(p/q)`, i.e. `(l, m) = (x^p, x^{-q})`.
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 21, prose.
Catalogue: qt-con-parametrization-of-h-p-q-by-a-single-coordinate-x. -/
def slopeParam (p q : ℤ) (x : ℂˣ) : ℂˣ × ℂˣ :=
  (x ^ p, x ^ (-q))

/-- The substitution `A ↦ A(x^{-q}, x^p)`, `ℂ[l^{±1}, m^{±1}] → ℂ[x^{±1}]`
(`= LaurentPolynomial ℂ`), `l^a m^b ↦ x^{pa - qb}`; the roots of `A(x^{-q}, x^p)` parametrise
`V(A) ∩ H(p/q)`.
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 21, prose.
Catalogue: qt-con-parametrization-of-h-p-q-by-a-single-coordinate-x. -/
def slopeSubstitution (p q : ℤ) : TorusCoverRing →ₐ[ℂ] AddMonoidAlgebra ℂ ℤ :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (p • AddMonoidHom.fst ℤ ℤ - q • AddMonoidHom.snd ℤ ℤ)

variable {π : Type*} [Group π]

/-- The restriction `r : X(π) → X(T²)` at a point, in trace coordinates: `(t_ℓ, t_m, t_{ℓm})`.
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 28, prose.
Catalogue: qt-def-the-set-of-multiple-values-mv-k-of-the-restriction-map. -/
def peripheralTraceCoords (m ℓ : π) (x : sl2CharacterVariety π) : Fin 3 → ℂ :=
  ![sl2CharacterVariety.trace ℓ x, sl2CharacterVariety.trace m x,
    sl2CharacterVariety.trace (ℓ * m) x]

/-- The image `r(S) ⊆ X(T²)` of a set `S` of characters under the restriction.
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 28, prose.
Catalogue: qt-def-the-set-of-multiple-values-mv-k-of-the-restriction-map. -/
def peripheralImage (m ℓ : π) (S : Set (sl2CharacterVariety π)) : Set torusCharacterVariety :=
  {v | ∃ x ∈ S, peripheralTraceCoords m ℓ x = v}

/-- The multiple values `MV = {χ ∈ r(X(π)) : |r⁻¹(χ)| > 1}` of the restriction along `(m, ℓ)`.
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 28, prose.
Catalogue: qt-def-the-set-of-multiple-values-mv-k-of-the-restriction-map. -/
def multipleValues (m ℓ : π) : Set torusCharacterVariety :=
  {v | ∃ x y, x ≠ y ∧ peripheralTraceCoords m ℓ x = v ∧ peripheralTraceCoords m ℓ y = v}

end Skein

namespace FigureEightKnotGroup

/-- The meridian `a` of `E_{4₁}`. -/
local notation "𝔪₄" => (PresentedGroup.of 0 : FigureEightKnotGroup)
/-- The longitude `W W̃` of `E_{4₁}`. -/
local notation "𝔩₄" => (PresentedGroup.mk _ longitude : FigureEightKnotGroup)

/-- `MṼ(4₁) = π⁻¹(MV(4₁)) ⊆ ℂ* × ℂ*`, for the meridian `a` and the longitude `W W̃`.
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 30, prose.
Catalogue: qt-def-the-preimages-mv-4-1-and-i-p-q-in-c-x-c. -/
def multipleValuesPreimage : Set (ℂˣ × ℂˣ) :=
  Skein.torusCover ⁻¹' Skein.multipleValues 𝔪₄ 𝔩₄

/-- `I(p/q) = π⁻¹(MV(4₁) ∩ r(X(E_{4₁}(p/q)))) ⊆ ℂ* × ℂ*`.
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 30, prose.
Catalogue: qt-def-the-preimages-mv-4-1-and-i-p-q-in-c-x-c. -/
def fillingPreimage (p q : ℤ) : Set (ℂˣ × ℂˣ) :=
  Skein.torusCover ⁻¹' (Skein.multipleValues 𝔪₄ 𝔩₄ ∩
    Skein.peripheralImage 𝔪₄ 𝔩₄ (Skein.dehnFillingLocus 𝔪₄ 𝔩₄ p q))

/-- `d_{4₁}(p/q) = (|4q + p| + |4q - p|)/2 - δ_{2∤p}`.
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 27, prose.
See more: detcherry-kalfagianni-sikora-small-manifolds, §1.2, unnumbered.
Catalogue: qt-def-the-quantity-d-4-1-p-q, qt-def-d-4-1-p-q-invariant. -/
def dInvariant (p q : ℤ) : ℤ :=
  (|4 * q + p| + |4 * q - p|) / 2 - p % 2

end FigureEightKnotGroup

namespace TorusKnot

/-- `d_{T(2,2n+1)}(p/q) = τ_{n,p,q} · n`, `τ_{n,p,q} = |p/2 - (2n+1)q| - δ_{2∤p}/2`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §1.2, unnumbered.
Catalogue: qt-def-d-t-2-2n-1-p-q-invariant. -/
def dInvariant (n p q : ℤ) : ℤ :=
  (fillingTau n p q : ℤ) * n

end TorusKnot

namespace Kauffman

/-- Residues `r, s ∈ ℤ_N^E` (of the lead terms of skeins `α`, `β`) are complementary:
`r + s = 0`.
See more: frohman-kb-structure, §3, unnumbered (prose immediately before Lemma 3.7).
Catalogue: qt-def-complementary-residues. -/
def AreComplementaryResidues {E : Type*} {N : ℕ} (r s : E → ZMod N) : Prop :=
  r + s = 0

variable {Δ : CombinatorialTriangulation} {n : ℕ}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold 𝓝 ∞ F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (R : Type*) [CommRing R] (A : Rˣ)

/-- Nonzero skeins `α, β ∈ K_N(F)` have complementary residues: the residues of their lead terms
are complementary, `res(α) + res(β) = 0` in `ℤ_N^E` (`N = ord A⁴`, lead terms read in the basis
`b` of simple diagrams).
See more: frohman-kb-structure, §3, unnumbered (prose immediately before Lemma 3.7).
Catalogue: qt-def-complementary-residues. -/
def SkeinAlgebra.HaveComplementaryResidues (T : Δ.IdealRealization F) (idx : Δ.Edge ≃ Fin n)
    (b : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hb : ∀ c, b c = SkeinAlgebra.of F o R A c.1.out) (α β : SkeinAlgebra F o R A) (hα : α ≠ 0)
    (hβ : β ≠ 0) : Prop :=
  AreComplementaryResidues (SkeinAlgebra.residue o R A T idx b hb α hα)
    (SkeinAlgebra.residue o R A T idx b hb β hβ)

end Kauffman
