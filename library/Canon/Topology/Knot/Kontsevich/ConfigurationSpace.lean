import Canon.Topology.Knot.Kontsevich.Basic
import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson
import Canon.Topology.Knot.Isotopy
import Canon.Topology.ThreeManifold.HomologySphere.Filtration
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set Real MeasureTheory
open scoped Classical

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1
local notation "𝕆" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1

namespace EuclideanSpace

/-- The direction `v/‖v‖ ∈ S²` of `v ∈ ℝ³`, the sphere component of Mathlib's polar coordinates
`homeomorphUnitSphereProd`; `e₀` when `v = 0` (junk).
See more: ohtsuki-problems-invariants, §3.6, p. 429, prose.
Catalogue: qt-con-gauss-map-linking-integral-map. -/
def unitDirection (v : ℝ³) : S² :=
  if h : v = 0 then ⟨single 0 1, by simp⟩ else (homeomorphUnitSphereProd ℝ³ ⟨v, h⟩).1

/-- The homogeneous area form `ω` of `S²` of total mass one: `ω_x(u, v) = det(x, u, v)/(4π)`.
See more: ohtsuki-problems-invariants, §3.6, p. 429, prose.
Catalogue: qt-con-gauss-map-linking-integral-map. -/
def sphereAreaForm (x : ℝ³) : ℝ³ [⋀^Fin 2]→ₗ[ℝ] ℝ := (4 * π)⁻¹ • sphereOrientationForm 2 x

/-- `Ψ^*ω(∂ₛ, ∂ₜ)` at `(s, t)`, for a map `Ψ` into `S²` given in coordinates `(s, t)`.
See more: ohtsuki-problems-invariants, §3.6, p. 429, prose.
Catalogue: qt-con-gauss-map-linking-integral-map. -/
def sphereAreaPullback (Ψ : ℝ → ℝ → ℝ³) (s t : ℝ) : ℝ :=
  sphereAreaForm (Ψ s t) ![deriv (fun s => Ψ s t) s, deriv (Ψ s) t]

end EuclideanSpace

namespace ParametrizedLink

/-- The Gauss map `Ψ : S¹₁ × S¹₂ → S²` of a two-component link: the direction of `L(z₂) - L(z₁)`.
See more: ohtsuki-problems-invariants, §3.6, p. 429, prose.
Catalogue: qt-con-gauss-map-linking-integral-map. -/
def gaussMap (L : ParametrizedLink 2) (z : Circle × Circle) : S² :=
  EuclideanSpace.unitDirection (L.toFun (1, z.2) - L.toFun (0, z.1))

/-- `deg Ψ = ∫_{S¹ × S¹} Ψ^*ω`, the torus oriented by `(∂ₛ, ∂ₜ)` at `(e^{is}, e^{it})`.
See more: ohtsuki-problems-invariants, §3.6, p. 429, prose.
Catalogue: qt-con-gauss-map-linking-integral-map. -/
def gaussDegree (L : ParametrizedLink 2) : ℝ :=
  ∫ s in (0)..2 * π, ∫ t in (0)..2 * π, EuclideanSpace.sphereAreaPullback
    (fun s t => (L.gaussMap (Circle.exp s, Circle.exp t) : ℝ³)) s t

end ParametrizedLink

namespace ParametrizedKnot

/-- `Ψ : S¹ × (0, 2π) → S²`, `(z, η) ↦` the direction of `K(z e^{iη}) - K(z)` (junk at `η ∈ 2πℤ`).
See more: ohtsuki-problems-invariants, §3.6, p. 430, prose.
Catalogue: qt-con-gauss-integral-i-k. -/
def gaussMap (K : ParametrizedKnot) (p : Circle × ℝ) : S² :=
  EuclideanSpace.unitDirection (K (p.1 * Circle.exp p.2) - K p.1)

/-- The Gauss integral `I(K) = ∫_{S¹ × (0, 2π)} Ψ^*ω`, oriented by `(∂ₛ, ∂_η)` at `(e^{is}, η)`.
See more: ohtsuki-problems-invariants, §3.6, p. 430, prose.
Catalogue: qt-con-gauss-integral-i-k. -/
def gaussIntegral (K : ParametrizedKnot) : ℝ :=
  ∫ s in (0)..2 * π, ∫ η in (0)..2 * π, EuclideanSpace.sphereAreaPullback
    (fun s η => (K.gaussMap (Circle.exp s, η) : ℝ³)) s η

end ParametrizedKnot

namespace Equiv.Perm

variable {H : Type*} [Fintype H]

/-- The edges of a diagram whose half-edges `H` are paired by `p`: the orbits of `p`.
See more: ohtsuki-problems-invariants, §3.6, p. 430, prose.
Catalogue: qt-con-configuration-space-integral-i-k. -/
abbrev Edge (p : Perm H) : Type _ := Quotient (SameCycle.setoid p)

/-- The density of `Λ_e Ψ_e^*ω` in the coordinates `y : H → ℝ`, for vertex positions `pos y` and
`Ψ_e` the direction from the tail `out e` to the head `p (out e)`: `(4π)^{-E} det M`, the rows
`e`, tail, head of `M` carrying the components `0, 1, 2` of `ℝ³` at the edge `e`, its columns
`Ψ_e` and the coordinate derivatives.
See more: ohtsuki-problems-invariants, §3.6, p. 430, prose.
Catalogue: qt-con-configuration-space-integral-i-k. -/
def gaussFormDensity (p : Perm H) (pos : (H → ℝ) → H → ℝ³) (y : H → ℝ) : ℝ :=
  let Ψ : p.Edge → (H → ℝ) → ℝ³ := fun e y =>
    EuclideanSpace.unitDirection (pos y (p e.out) - pos y e.out)
  let row : p.Edge ⊕ H → p.Edge × Fin 3 := Sum.elim (fun e => (e, 0)) fun h =>
    (Quotient.mk _ h, if h = (Quotient.mk (SameCycle.setoid p) h).out then 1 else 2)
  (4 * π)⁻¹ ^ Fintype.card p.Edge * Matrix.det (Matrix.of fun r c : p.Edge ⊕ H =>
    Sum.elim (fun e => if (row r).1 = e then Ψ e y (row r).2 else 0)
      (fun h => fderiv ℝ (Ψ (row r).1) y (Pi.single h 1) (row r).2) c)

end Equiv.Perm

namespace JacobiDiagram

variable {X : TangleSkeleton} (Γ : JacobiDiagram X Empty)

/-- `pair` on the half-edges of `Γ`.
See more: ohtsuki-problems-invariants, §3.6, p. 430, prose.
Catalogue: qt-con-configuration-space-integral-i-k. -/
def pairPerm : Equiv.Perm Γ.ends :=
  have h (e) (he : e ∈ Γ.ends) : Γ.pair e ∈ Γ.ends := by_contra fun h =>
    (Γ.pair_eq_self e).1 ((Γ.pair_pair e).symm.trans ((Γ.pair_eq_self _).2 h)).symm he
  { toFun e := ⟨Γ.pair e, h e e.2⟩, invFun e := ⟨Γ.pair e, h e e.2⟩
    left_inv e := Subtype.ext (Γ.pair_pair e), right_inv e := Subtype.ext (Γ.pair_pair e) }

/-- Vertex positions: the trivalent vertex `v` at `(y(v,0), y(v,1), y(v,2))`, a foot `e` at
`feet e`.
See more: ohtsuki-problems-invariants, §3.6, p. 430, prose.
Catalogue: qt-con-configuration-space-integral-i-k. -/
def position (y : Γ.ends → ℝ) (feet : Γ.ends → ℝ³) : Γ.ends → ℝ³
  | ⟨.inner v k, h⟩ => !₂[y ⟨.inner v 0, Γ.inner_mem v k 0 h⟩, y ⟨.inner v 1, Γ.inner_mem v k 1 h⟩,
      y ⟨.inner v 2, Γ.inner_mem v k 2 h⟩]
  | e => feet e

/-- `e` and `e'` sit at the same vertex.
See more: ohtsuki-problems-invariants, §3.6, p. 430, prose.
Catalogue: qt-con-configuration-space-integral-i-k. -/
def SameVertex (e e' : HalfEdge X Empty) : Prop :=
  e = e' ∨ ∃ v k k', e = .inner v k ∧ e' = .inner v k'

/-- `Γ` has no small loop (edge from a trivalent vertex to itself).
See more: ohtsuki-problems-invariants, §3.6, p. 431, prose.
Catalogue: qt-con-perturbative-chern-simons-series-z-cs-k. -/
def HasNoSmallLoop : Prop := ∀ v k k', .inner v k ∈ Γ.ends → Γ.pair (.inner v k) ≠ .inner v k'

/-- `Γ` is standardly named: vertices `0, …, T-1`, feet `0, …, U-1` on each component.
See more: ohtsuki-problems-invariants, §3.6, p. 431, prose.
Catalogue: qt-con-perturbative-chern-simons-series-z-cs-k. -/
def IsStandard : Prop := (∀ v k w, .inner v k ∈ Γ.ends → w < v → .inner w 0 ∈ Γ.ends) ∧
  ∀ j t s, .foot j t ∈ Γ.ends → s < t → .foot j s ∈ Γ.ends

/-- The number `T! 6^T c` of standard namings (slots permuted, orientation forgotten), with
`c = ∏_j max(U_j, 1)` over the circles `j` of `X`, `U_j` the feet on `j` (their rotations); arcs
contribute `1`.
See more: ohtsuki-problems-invariants, §3.6, p. 431, prose.
Catalogue: qt-con-perturbative-chern-simons-series-z-cs-k. -/
def labelCount : ℕ :=
  let T := (Γ.ends.filter (·.isInner)).card / 3
  T.factorial * 6 ^ T * ∏ j : Fin X.circles, max (Γ.ends.filter fun e => (show Bool from
    match e with | .foot j' _ => decide (j' = .inl j) | _ => false) = true).card 1

/-- `Σ_Γ I(Γ)/#Aut(Γ) [Γ] ∈ Â(X;ℝ)` over diagrams without small loops, as `I(Γ)/(T! 6^T c) [Γ]`
summed over standard names, `c = ∏_j max(U_j, 1)` the rotations of the feet on each circle `j`.
See more: ohtsuki-problems-invariants, §3.6, p. 431, prose.
Catalogue: qt-con-perturbative-chern-simons-series-z-cs-k. -/
def configurationSeries (X : TangleSkeleton) (I : JacobiDiagram X Empty → ℝ) :
    JacobiSpace.Completion ℝ X Empty := fun d =>
  ∑ᶠ Γ : {Γ : JacobiDiagram X Empty // Γ.IsStandard ∧ Γ.HasNoSmallLoop ∧ Γ.degree = d},
    (I Γ / Γ.1.labelCount) •
      ⟨Submodule.Quotient.mk (.single Γ.1 1), Submodule.subset_span ⟨Γ.1, Γ.2.2.2, rfl⟩⟩

end JacobiDiagram

namespace ParametrizedKnot

variable (K : ParametrizedKnot) (Γ : JacobiDiagram 𝕆 Empty)

/-- Vertex positions of `y ∈ C(K;Γ)`: a foot `e` at `K(e^{i y_e})`.
See more: ohtsuki-problems-invariants, §3.6, p. 430, prose.
Catalogue: qt-con-configuration-space-integral-i-k. -/
def configurationPosition (y : Γ.ends → ℝ) : Γ.ends → ℝ³ :=
  Γ.position y fun e => K (Circle.exp (y e))

/-- `C(K;Γ)`: angles of the feet in `[0, 2π)`, in the cyclic order of their names, and all
vertices at distinct points of `ℝ³`.
See more: ohtsuki-problems-invariants, §3.6, p. 430, prose.
Catalogue: qt-con-configuration-space-integral-i-k. -/
def configurationSpace : Set (Γ.ends → ℝ) :=
  {y | (∀ e : Γ.ends, e.1.isInner = false → y e ∈ Ico 0 (2 * π)) ∧
    (∀ e e', K.configurationPosition Γ y e = K.configurationPosition Γ y e' →
      JacobiDiagram.SameVertex e.1 e'.1) ∧
    ∀ (a b c : Γ.ends) (j : Fin 1 ⊕ Fin 0) (s t u : ℕ), a.1 = .foot j s → b.1 = .foot j t →
      c.1 = .foot j u → s < t → t < u →
        y a < y b ∧ y b < y c ∨ y b < y c ∧ y c < y a ∨ y c < y a ∧ y a < y b}

/-- `I(K;Γ) = ∫_{C(K;Γ)} Ψ^*(Λ^E ω)`.
See more: ohtsuki-problems-invariants, §3.6, p. 430, prose.
Catalogue: qt-con-configuration-space-integral-i-k. -/
def configurationIntegral : ℝ :=
  ∫ y in K.configurationSpace Γ, Γ.pairPerm.gaussFormDensity (K.configurationPosition Γ) y

/-- `Z_CS(K) = Σ_Γ I(K;Γ)/#Aut(Γ) [Γ] ∈ Â(S¹;ℝ)`.
See more: ohtsuki-problems-invariants, §3.6, p. 431, prose.
Catalogue: qt-con-perturbative-chern-simons-series-z-cs-k. -/
def chernSimonsSeries : JacobiSpace.Completion ℝ 𝕆 Empty :=
  JacobiDiagram.configurationSeries 𝕆 K.configurationIntegral

end ParametrizedKnot

namespace JacobiDiagram

variable (Γ : JacobiDiagram (TangleSkeleton.twist 1) Empty)

/-- The name `t` of a foot `foot j t` (`0` otherwise).
See more: ohtsuki-problems-invariants, §3.6, p. 431, prose.
Catalogue: qt-con-bott-taubes-anomaly. -/
def footName : HalfEdge (TangleSkeleton.twist 1) Empty → ℕ
  | .foot _ t => t
  | _ => 0

/-- `e` is the first (`b = true`: last) foot along the line.
See more: ohtsuki-problems-invariants, §3.6, p. 431, prose.
Catalogue: qt-con-bott-taubes-anomaly. -/
def IsEndFoot (b : Bool) (e : Γ.ends) : Prop := e.1.isInner = false ∧
  ∀ e' : Γ.ends, e'.1.isInner = false → if b then footName e'.1 ≤ footName e.1 else
    footName e.1 ≤ footName e'.1

/-- The line coordinate of a foot: `0` first, `1` last, `y e` otherwise.
See more: ohtsuki-problems-invariants, §3.6, p. 431, prose.
Catalogue: qt-con-bott-taubes-anomaly. -/
def lineCoordinate (y : Γ.ends → ℝ) (e : Γ.ends) : ℝ :=
  if Γ.IsEndFoot false e then 0 else if Γ.IsEndFoot true e then 1 else y e

/-- The direction `D ∈ S²` in spherical coordinates: polar angle `φ = y(first)`, azimuth
`θ = y(last)`.
See more: ohtsuki-problems-invariants, §3.6, p. 431, prose.
Catalogue: qt-con-bott-taubes-anomaly. -/
def lineDirection (y : Γ.ends → ℝ) : ℝ³ :=
  let φ := ∑ e with Γ.IsEndFoot false e, y e
  let θ := ∑ e with Γ.IsEndFoot true e, y e
  !₂[sin φ * cos θ, sin φ * sin θ, cos φ]

/-- Vertex positions on `Ĉ(Γ)`: a foot `e` at `lineCoordinate y e • D`.
See more: ohtsuki-problems-invariants, §3.6, p. 431, prose.
Catalogue: qt-con-bott-taubes-anomaly. -/
def linePosition (y : Γ.ends → ℝ) : Γ.ends → ℝ³ :=
  Γ.position y fun e => Γ.lineCoordinate y e • Γ.lineDirection y

/-- `Ĉ(Γ)` in coordinates: `≥ 2` feet (else `Ψ` factors through a lower-dimensional space), the
first at `0`, the last at `1`, feet in the order of their names, `(φ, θ) ∈ (0, π) × (0, 2π)`,
vertices at distinct points.
See more: ohtsuki-problems-invariants, §3.6, p. 431, prose.
Catalogue: qt-con-bott-taubes-anomaly. -/
def anomalySpace : Set (Γ.ends → ℝ) :=
  {y | 2 ≤ (Γ.ends.filter (!·.isInner)).card ∧
    (∑ e with Γ.IsEndFoot false e, y e) ∈ Ioo 0 π ∧
    (∑ e with Γ.IsEndFoot true e, y e) ∈ Ioo 0 (2 * π) ∧
    (∀ a b : Γ.ends, a.1.isInner = false → b.1.isInner = false → footName a.1 < footName b.1 →
      Γ.lineCoordinate y a < Γ.lineCoordinate y b) ∧
    ∀ e e', Γ.linePosition y e = Γ.linePosition y e' → SameVertex e.1 e'.1}

/-- `I(Γ) = ∫_{Ĉ(Γ)} Ψ^*(Λ^E ω)`.
See more: ohtsuki-problems-invariants, §3.6, p. 431, prose.
Catalogue: qt-con-bott-taubes-anomaly. -/
def anomalyIntegral : ℝ := ∫ y in Γ.anomalySpace, Γ.pairPerm.gaussFormDensity Γ.linePosition y

end JacobiDiagram

/-- The Bott–Taubes anomaly `α = Σ_Γ I(Γ)/#Aut(Γ) [Γ] ∈ Â([0,1];ℝ)`.
See more: ohtsuki-problems-invariants, §3.6, p. 431, prose.
Catalogue: qt-con-bott-taubes-anomaly. -/
def bottTaubesAnomaly : JacobiSpace.Completion ℝ (TangleSkeleton.twist 1) Empty :=
  JacobiDiagram.configurationSeries _ JacobiDiagram.anomalyIntegral
