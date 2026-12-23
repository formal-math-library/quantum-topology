import Canon.Skein.Planar.Hadamard
import Canon.Skein.Planar.Presentation
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Rotate

open PlanarAlgebra

noncomputable section

namespace PlanarAlgebra

namespace PlanarTangle

/-- The identity of `P_k`: no internal discs, no closed strings, mark `a` joined to `2k - 1 - a`.
See more: jones-planar-algebras-i, Definition 2.11.1.
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
def IsVerticalStrands (k : ℕ) (T : PlanarTangle) : Prop :=
  T.diagram.n = 0 ∧ T.diagram.colour 0 = k ∧ T.diagram.curves.l = 0 ∧
    ∀ a < k, T.Joins 0 a 0 (2 * k - 1 - a)

/-- The cup-cap `E ∈ P₂`: no internal discs, no closed strings, marks `0–1` and `2–3` joined.
See more: jones-planar-algebras-i, Definition 2.11.1.
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
def IsCupCap (T : PlanarTangle) : Prop :=
  T.diagram.n = 0 ∧ T.diagram.colour 0 = 2 ∧ T.diagram.curves.l = 0 ∧ T.Joins 0 0 0 1 ∧
    T.Joins 0 2 0 3

/-- Two `2`-boxes side by side, `D₁` left and `D₂` right, their marks turned by `o₁`, `o₂` clicks
(`0` upright, `2` half turned): the right side of `D₁` joined to the left side of `D₂`, the left
side of `D₁` and the right side of `D₂` to the outer marks; no closed strings.
See more: jones-planar-algebras-i, Definition 2.11.1.
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
def IsHorizontalProduct (o₁ o₂ : ℕ) (T : PlanarTangle) : Prop :=
  T.diagram.n = 2 ∧ (∀ i, T.diagram.colour i = 2) ∧ T.diagram.curves.l = 0 ∧
    ∀ i j : Fin (T.diagram.n + 1), (i : ℕ) = 1 → (j : ℕ) = 2 →
      T.Joins 0 0 i (o₁ % 4) ∧ T.Joins 0 3 i ((3 + o₁) % 4) ∧ T.Joins i ((1 + o₁) % 4) j (o₂ % 4) ∧
      T.Joins i ((2 + o₁) % 4) j ((3 + o₂) % 4) ∧ T.Joins 0 1 j ((1 + o₂) % 4) ∧
      T.Joins 0 2 j ((2 + o₂) % 4)

end PlanarTangle

variable {K : Type*} [Field K] {V : Colour → Type*} [∀ c, AddCommGroup (V c)]
  [∀ c, Module K (V c)]

/-- `x, x' ∈ P_{k+1}` are mutually inverse: both products (multiplication tangles) are the identity.
See more: jones-planar-algebras-i, Definition 2.11.1.
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
def IsInverse (P : PlanarAlgebra K V) (k : ℕ) (x x' : V (.pos k)) : Prop :=
  ∀ (T E : PlanarTangle) (y : ∀ i : Fin T.diagram.n, V (T.discColour i.succ))
    (z : ∀ i : Fin E.diagram.n, V (E.discColour i.succ)) (b : Bool),
    T.IsMultiplication (k + 1) → E.IsVerticalStrands (k + 1) →
    (∀ i : Fin T.diagram.n, ((i : ℕ) = 0 → y i ≍ (bif b then x' else x)) ∧
      ((i : ℕ) = 1 → y i ≍ (bif b then x else x'))) → P.Z T y ≍ P.Z E z

/-- `u'` is a bi-inverse of `u ∈ P₂` with scalar `Δ ≠ 0`: `u'` is the inverse of `u`, and each
horizontal composition of the two (either on the left, either half turned) is `Δ • E`.
See more: jones-planar-algebras-i, Definition 2.11.1.
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
def IsBiInverse (P : PlanarAlgebra K V) (u u' : V (.pos 1)) (Δ : K) : Prop :=
  Δ ≠ 0 ∧ P.IsInverse 1 u u' ∧ ∀ (T E : PlanarTangle)
    (y : ∀ i : Fin T.diagram.n, V (T.discColour i.succ))
    (z : ∀ i : Fin E.diagram.n, V (E.discColour i.succ)) (b o : Bool),
    T.IsHorizontalProduct (bif o then 2 else 0) (bif o then 0 else 2) → E.IsCupCap →
    (∀ i : Fin T.diagram.n, ((i : ℕ) = 0 → y i ≍ (bif b then u' else u)) ∧
      ((i : ℕ) = 1 → y i ≍ (bif b then u else u'))) → P.Z T y ≍ Δ • P.Z E z

/-- A bi-invertible element of `P₂`: one with a bi-inverse for some scalar `Δ ≠ 0`.
See more: jones-planar-algebras-i, Definition 2.11.1.
Catalogue: qt-def-bi-invertible-element-of-a-planar-algebra. -/
def IsBiInvertible (P : PlanarAlgebra K V) (u : V (.pos 1)) : Prop :=
  ∃ (u' : V (.pos 1)) (Δ : K), P.IsBiInverse u u' Δ

/-- The shift `σ_u : P_k → P_{k+1}` of a bi-invertible `u ∈ P₂`: a chosen `y = σ_u(x)`, the value
`Z(T)` of a `σ`-tangle `T` with `x` in `D₁` and with `u` and the bi-inverse `u⁻¹` that `hu`
supplies met alternately along the new strand (`IsSigmaShift u u⁻¹`). That `u` comes first is our
convention, as in the picture of Theorem 2.11.3; the arrows of the picture of Definition 2.11.5,
as read, make the first and the last crossing both `u⁻¹`, against the alternation of `u` and
`u⁻¹` along a distinguished curve. The scalar `Δ` of `hu` is not used.
Not claimed: that the bi-inverse or the value `y` is unique; that a `σ`-tangle exists for `k ≥ 1`
(where there is none, the value is arbitrary).
See more: jones-planar-algebras-i, Definition 2.11.5.
Catalogue: qt-def-the-shift-endomorphism-sigma-u. -/
def sigmaShiftOfBiInvertible (P : PlanarAlgebra K V) (u : V (.pos 1)) (hu : P.IsBiInvertible u)
    (k : ℕ) (x : V (Colour.ofNat k)) : V (Colour.ofNat (k + 1)) :=
  P.sigmaShift u (Classical.choose hu) k x

/-- `v` is the gauge transform of `u ∈ P₂` by invertible `g 0, …, g 3 ∈ P₁`: `g a` on the string
at mark `a` of `u` (an `IsCorner` tangle of colour `2`, `g a` in `D_{a+2}`).
See more: jones-planar-algebras-i, Definition 2.11.10.
Catalogue: qt-def-gauge-transformation-planar-algebra-bi-invertibles. -/
def IsGaugeTransform (P : PlanarAlgebra K V) (u : V (.pos 1)) (g : Fin 4 → V (.pos 0))
    (v : V (.pos 1)) : Prop :=
  (∀ a, ∃ g' : V (.pos 0), P.IsInverse 0 (g a) g') ∧ ∀ (G : PlanarTangle)
    (x : ∀ i : Fin G.diagram.n, V (G.discColour i.succ)), G.IsCorner → G.diagram.colour 0 = 2 →
    (∀ i : Fin G.diagram.n, ((i : ℕ) = 0 → x i ≍ u) ∧ ∀ a : Fin 4, (i : ℕ) = a + 1 → x i ≍ g a) →
    P.Z G x ≍ v

/-- The bi-invertible `u` and `v` differ by a gauge transformation.
See more: jones-planar-algebras-i, Definition 2.11.10.
Catalogue: qt-def-gauge-transformation-planar-algebra-bi-invertibles. -/
def GaugeEquivalent (P : PlanarAlgebra K V) (u v : V (.pos 1)) : Prop :=
  P.IsBiInvertible u ∧ ∃ g : Fin 4 → V (.pos 0), P.IsGaugeTransform u g v

end PlanarAlgebra

namespace StarPlanarAlgebra

/-- A biunitary element of a planar `*`-algebra: `u*` is a bi-inverse of `u` (`u* = u⁻¹`).
See more: jones-planar-algebras-i, Definition 2.11.1.
Catalogue: qt-def-biunitary-connection. -/
def IsBiunitary {K : Type*} [RCLike K] {V : Colour → Type*} [∀ c, AddCommGroup (V c)]
    [∀ c, Module K (V c)] (P : StarPlanarAlgebra K V) (u : V (.pos 1)) : Prop :=
  ∃ Δ : K, P.toPlanarAlgebra.IsBiInverse u (P.star _ u) Δ

end StarPlanarAlgebra

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- The realignment of `u ∈ P₂^⊗`: `realign u (a, c) (b, d) = u (a, b) (c, d)`, the matrix whose
product is the horizontal composition of `2`-boxes (left side `(a, c)`, right side `(b, d)`).
See more: jones-planar-algebras-i, p. 67, unnumbered.
Catalogue: qt-def-vertex-model. -/
def realign {R : Type*} (u : Matrix (ι × ι) (ι × ι) R) : Matrix (ι × ι) (ι × ι) R :=
  of fun p q => u (p.1, q.1) (p.2, q.2)

/-- The half turn of `u ∈ P₂^⊗` (marks `a ↦ a + 2 mod 4`):
`halfTurn u (a, b) (c, d) = u (d, c) (b, a)`.
See more: jones-planar-algebras-i, p. 67, unnumbered.
Catalogue: qt-def-vertex-model. -/
def halfTurn {R : Type*} (u : Matrix (ι × ι) (ι × ι) R) : Matrix (ι × ι) (ι × ι) R :=
  of fun p q => u (q.2, q.1) (p.2, p.1)

/-- `IsBiInverse` in `P^⊗`: `Δ ≠ 0`, and for `(v, w) = (u, u')` and `(u', u)`: `v w = 1` and the
horizontal compositions of `v` with the half turn of `w` on either side are `Δ • E`.
See more: jones-planar-algebras-i, p. 67, unnumbered; Definition 2.11.1.
Catalogue: qt-def-vertex-model. -/
def IsVertexBiInverse (u u' : Matrix (ι × ι) (ι × ι) K) (Δ : K) : Prop :=
  Δ ≠ 0 ∧ ∀ v w, (v = u ∧ w = u' ∨ v = u' ∧ w = u) → v * w = 1 ∧
    realign v * realign (halfTurn w) = Δ • 1 ∧ realign (halfTurn w) * realign v = Δ • 1

/-- A vertex model: a bi-invertible element `u` of `P₂^⊗ = End(K^ι ⊗ K^ι)`.
See more: jones-planar-algebras-i, p. 67, unnumbered.
Catalogue: qt-def-vertex-model. -/
def IsVertexModel (u : Matrix (ι × ι) (ι × ι) K) : Prop :=
  ∃ (u' : Matrix (ι × ι) (ι × ι) K) (Δ : K), IsVertexBiInverse u u' Δ

/-- A bipermutation matrix: a biunitary vertex model (`u* = u⁻¹`) that is the permutation matrix
of a permutation of the product basis `{e_a ⊗ e_b}` of `ℂ^ι ⊗ ℂ^ι`.
See more: jones-planar-algebras-i, p. 67, unnumbered.
Catalogue: qt-def-bipermutation-matrix-krishnan-sunder. -/
def IsBipermutation (u : Matrix (ι × ι) (ι × ι) ℂ) : Prop :=
  (∃ σ : Equiv.Perm (ι × ι), u = σ.permMatrix ℂ) ∧ ∃ Δ : ℂ, IsVertexBiInverse u (star u) Δ

/-- The `Q^k × Q^k` transfer matrix with periodic horizontal boundary of the `Q`-spin vertex model
with Boltzmann weights `W`: `k` vertices round a cylinder, neighbouring vertices sharing a spin;
vertex `s` reads the lower spins `(iₛ, iₛ₊₁)` as the row `(a, b)` of `W` and the upper spins
`(jₛ, jₛ₊₁)` as the column `(c, d)` (`s + 1` mod `k`): `T(i, j) = ∏ₛ W (iₛ, iₛ₊₁) (jₛ, jₛ₊₁)`.
This leg assignment is derived from Theorem 2.11.8 (see `profileTransferMatrix`); `k = 0` is the
empty product `1`, outside the source's statement.
See more: jones-planar-algebras-i, p. 66, unnumbered; Theorem 2.11.8.
Catalogue: qt-con-transfer-matrix-vertex-spin-model-periodic-boundary-conditio. -/
def vertexTransferMatrix {R : Type*} [CommSemiring R] (W : Matrix (ι × ι) (ι × ι) R) (k : ℕ) :
    Matrix (Fin k → ι) (Fin k → ι) R :=
  of fun i j => ∏ s, W (i s, i (finRotate k s)) (j s, j (finRotate k s))

/-- The transfer matrix of Jones p. 66, whose `δ²` eigenspace is `P_kᵘ`: `vertexTransferMatrix`
with weights `Q • Prof(u)`, `Q = |ι|`, i.e. `T(i, j) = ∏ₛ Q Prof(u)^{(jₛ, jₛ₊₁)}_{(iₛ, iₛ₊₁)}`.
Derivation (the picture on p. 66 is lost): by the proof of Theorem 2.11.8, `x ∈ P_kᵘ` iff
`δσᵤ*(δF(σᵤ x)) = δ² x`, and that picture is `x` inside two concentric distinguished loops, from
`σᵤ` (inner) and `σᵤ*` (outer). In the spin model each white boundary region of `x` gives one
shaded region between the loops with a summed spin `m`; it meets the spins `iₛ, iₛ₊₁` of `x`
through crossings `u, ū` and the outer spins `jₛ, jₛ₊₁` through `ū, u` (the star-triangle rule
of Theorem 2.11.15's proof); summing `m` gives the vertex `Prof(u)^{(jₛ, jₛ₊₁)}_{(iₛ, iₛ₊₁)}`,
neighbouring vertices sharing `iₛ₊₁, jₛ₊₁`. The factor `Q` per vertex makes the eigenvalue
`δ² = Q` for unitary `u` (at `k = 1`, `T` is the all-ones matrix for generalized Hadamard `u`,
with `Q`-eigenspace the constants: `P₁ᵘ`, Prop. 2.11.12).
Not determined here (it needs the lost picture): the global orientation, i.e. `T` against its transpose, which
is its entrywise conjugate and has the conjugate eigenspaces.
See more: jones-planar-algebras-i, p. 66, unnumbered; Theorem 2.11.8.
Catalogue: qt-con-transfer-matrix-vertex-spin-model-periodic-boundary-conditio. -/
def profileTransferMatrix (u : Matrix ι ι ℂ) (k : ℕ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  vertexTransferMatrix ((Fintype.card ι : ℂ) • u.profile) k

end Matrix
