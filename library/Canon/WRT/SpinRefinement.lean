/-
The spin parts of the quantum SU(2) invariant.
-/
import Canon.Kirby.SurgeryMeridian
import Canon.Knot.LinkingNumber
import Canon.WRT.Pair
import Canon.WRT.WittenRoot

/-!
# The spin parts of the quantum `SU(2)` invariant

At a level `r` divisible by four the Kirby colour splits into the colours `e_i` with `i` odd and
those with `i` even.  Colouring the characteristic sublink of a spin structure by the odd part and
the other components by the even part gives the spin parts of the invariant.

## Main definitions

* `WRT.IsParityColouredValue r A L d F`: the bracket of a framed link coloured by the two parts.
* `WRT.IsKirbyMelvinSpinValue r σ z`: the spin part of `τ_r` in the normalisation of Kirby and
  Melvin.
* `WRT.IsSpinPartValue r A σ z`: the spin part at any unit `A`, in the normalisation of Blanchet.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace WRT

/-- The Kauffman bracket, at the unit `A`, of the framed diagram `(D, f)` in which the component
`c` is coloured by the part `∑_{i ≤ r - 2, (-1)^i = p c} ⟨e_i⟩ e_i` of the Kirby colour, twisted
as in `WRT.colouredSum` to the framing `f c`. -/
def parityColouredSum (r : ℕ) (A : ℂˣ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (p : D.Component → ℤˣ) : ℂ :=
  LinkPoly.multiBracketAt A D fun c =>
    twistedColor A ((Finset.range (r - 1)).filter fun i : ℕ => (-1 : ℤˣ) ^ i = p c)
      (f c - D.linking o c c)

/-- The number `F` is a value of the Kauffman bracket, at the unit `A`, of the framed link `L` in
the 3-sphere with the `i`-th component coloured by `ω_1 = ∑_{j odd} ⟨e_j⟩ e_j` where `d i = -1`
and by `ω_0 = ∑_{j even} ⟨e_j⟩ e_j` where `d i = 1`, both sums over `j ≤ r - 2`.

This means: some oriented diagram with framings, its components named by `e`, is a diagram of `L`,
and `F` is the bracket of this diagram so coloured. Every framed link has such a value
(`WRT.exists_isParityColouredValue`).

See more: bbc-spin-modular-categories p.19
Convention: a relation, as independence of the diagram is a theorem; `e_j` is the Chebyshev colour, which corresponds to the `(j + 1)`-dimensional module of quantum `sl₂` with the sign `(-1)^j`, so odd `j` are the even dimensions; `r` is the level, `A` the bracket variable. -/
def IsParityColouredValue (r : ℕ) (A : ℂˣ) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (d : Fin m → ℤˣ) (F : ℂ) : Prop :=
  ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) (e : D.Component → Fin m),
    IsFramedDiagramVia D o f e L ∧ F = parityColouredSum r A D o f fun c => d (e c)

/-- The quantum integer `[n] = sin(πn/r) / sin(π/r)`. -/
def levelInteger (r n : ℕ) : ℝ :=
  Real.sin (Real.pi * n / r) / Real.sin (Real.pi / r)

/-- The positive number `D` with `D² = ∑_{n=1}^{r-1} [n]²`. -/
def levelNorm (r : ℕ) : ℝ :=
  √(∑ n ∈ Finset.Icc 1 (r - 1), levelInteger r n ^ 2)

/-- The phase `ζ = D⁻¹ ∑_{n=1}^{r-1} [n]² q^((n²-1)/4)` of the level `r`, with
`q^(a/4) = exp(aπi/(2r))`: the invariant of the unknot with framing `1` coloured by
`∑ [n] V_n`, divided by the positive number `D` with `D² = ∑_{n=1}^{r-1} [n]²`.

See more: ohtsuki-problems-invariants p.99
Convention: `[n] = sin(πn/r) / sin(π/r)` and `q = exp(2πi/r)`; meant for `r ≥ 3`, where it is a number of modulus one; it is `0` for `r ≤ 1`. -/
def levelPhase (r : ℕ) : ℂ :=
  ((levelNorm r : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (r - 1), ((levelInteger r n ^ 2 : ℝ) : ℂ) *
    Complex.exp (((n : ℂ) ^ 2 - 1) * Real.pi * Complex.I / (2 * r))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- The signs `d` are `-1` exactly on the components of the characteristic sublink `C_σ` of the spin
structure `σ` of `M`, where `g` maps the exterior of a link in the 3-sphere with the tube `T` to `M`:
these are the components on whose meridian `σ` differs from the spin structure of the sphere. -/
def IsCharacteristicSublink [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.SpinStructureB o p₀)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (d : Fin m → ℤˣ) : Prop :=
  ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i (d i)

/-- The number `z` is a value of the spin part `τ_r(M, σ)` of the quantum `SU(2)` invariant of the
connected oriented 3-manifold `(M, o)` with the spin structure `σ`, in the normalisation of Kirby
and Melvin.

This means: a map `g` exhibits `(M, o)` as the result of surgery on a framed link `L` in the
3-sphere along a tube `T`; `d` is `-1` exactly on the components of the characteristic sublink
`C_σ`; `F` is a value of the bracket of `L` at `A = -q^(1/4)` with the components in `C_σ` coloured
by the modules `V_n` of even dimension and the others by those of odd dimension, each weighted by
`[n]`; and `z = D ^ (-m) * ζ ^ (-sgn L) * F`, where `m` is the number of components,
`D² = ∑_{n=1}^{r-1} [n]²`, `ζ = D⁻¹ ∑_{n=1}^{r-1} [n]² q^((n²-1)/4)` and `q = exp(2πi/r)`.
If `r` is a positive multiple of `4`, a spin structure of a closed manifold has only one such value
(`WRT.IsKirbyMelvinSpinValue.unique`).

See more: blanchet-hecke-algebras-modular p.18
See more: blanchet-hecke-algebras-modular p.20
See more: Kirby and Melvin, The 3-manifold invariants of Witten and Reshetikhin-Turaev for sl(2,C)
See more: ohtsuki-problems-invariants p.99
See more: bbc-spin-modular-categories p.19
See more: ohtsuki-problems-invariants p.144
Convention: as in Kirby and Melvin's decomposition theorem; sources differ: Kirby and Melvin's `D^(-m) ζ^(-sgn)`, Blanchet's `δ^(-σ)⟨L(ω̃_c)⟩` at `N=2` (`ω̃=ω/D`, `δ=ζ`), is `D^(-ν)` times bbc p.19's unknot quotient, `ν` the nullity, so the same on rational homology spheres. Meant for `4∣r`. A relation; the term of the colours `n` is the bracket at `A=-exp(πi/2r)` coloured by `⟨e_(n-1)⟩e_(n-1)`. -/
def IsKirbyMelvinSpinValue [ConnectedSpace M] (r : ℕ) {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.SpinStructureB o p₀) (z : ℂ) : Prop :=
  ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (d : Fin m → ℤˣ) (F : ℂ),
    Kirby.IsSurgeryExterior L T M o g ∧ IsCharacteristicSublink σ g T d ∧
      IsParityColouredValue r (wittenRoot r) L d F ∧
      z = ((levelNorm r : ℝ) : ℂ) ^ (-(m : ℤ)) *
        levelPhase r ^ (-((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature) *
        F

/-- The number `z` is a value of `τ_r(M, σ)`, at the unit `A`: the refinement, at the spin structure
`σ`, of the quantum `SU(2)` invariant of the connected oriented 3-manifold `(M, o)`, in Blanchet's
normalisation, in which the 3-sphere has the value `1`.  Here `A` is meant to be a root of unity of
order `4r` with `4 ∣ r`.

This means: a map `g` exhibits `(M, o)` as the result of surgery on a framed link `L` in the
3-sphere along a tube `T`; `d` is `-1` exactly on the components of the characteristic sublink of
`σ`; `F` is a value of the bracket of `L` with those components coloured by `ω_1` and the others
by `ω_0`; and `z = κ ^ (-sgn L) * (η ^ m * F)`, where `m` is the number of components.  So
`η ^ m * F` is the bracket of `L` in the colours `η ω_1` and `η ω_0`, and `κ` that of the unknot
with framing `1` in the colour `η (ω_0 + ω_1)`. For such `A`, every spin structure of a closed
manifold has exactly one value (`WRT.existsUnique_isSpinPartValue`).

See more: detcherry-kalfagianni-yang-tv-volume p.7
See more: blanchet-hecke-algebras-modular p.15
See more: blanchet-hecke-algebras-modular p.20
See more: bbc-spin-modular-categories p.19
See more: ohtsuki-problems-invariants p.144
See more: standard textbooks
Convention: Blanchet's `δ^(-σ)⟨L(ω̃_c)⟩` at `N=2`, with `ω̃ = ηω` and `δ = κ`. Sources differ: scaled as `⟨M⟩_r` in DKY p.7 (`S³ ↦ η`) the value is `η` times this one, and bbc's quotient is `η^(-ν)` times it, `ν` the nullity. Meant for `A` of order `4r`, `4 ∣ r`, else the same formula. A relation. -/
def IsSpinPartValue [ConnectedSpace M] (r : ℕ) (A : ℂˣ) {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.SpinStructureB o p₀) (z : ℂ) : Prop :=
  ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (d : Fin m → ℤˣ) (F : ℂ),
    Kirby.IsSurgeryExterior L T M o g ∧ IsCharacteristicSublink σ g T d ∧
      IsParityColouredValue r A L d F ∧
      z = kappa (2 * r) A ^
          (-((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature) *
        (eta (2 * r) A ^ m * F)

end WRT

end
