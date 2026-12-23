import Canon.Skein.Stated.Diagram
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Spectrum.Maximal.Defs
import Mathlib.RingTheory.Spectrum.Prime.RingHom

noncomputable section

open Set unitInterval
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace ModelWithCorners

def componentBoundaryCount (𝓝 : ModelWithCorners ℝ E H) (c : ConnectedComponents F) : ℕ :=
  Nat.card {C : Set F // ∃ x ∈ 𝓝.boundary F, ConnectedComponents.mk x = c ∧
    C = connectedComponentIn (𝓝.boundary F) x}

def componentGenus (𝓝 : ModelWithCorners ℝ E H) (c : ConnectedComponents F) : ℕ :=
  sInf {g | ∃ V : Finset (ClosedSurface g), V.card = 𝓝.componentBoundaryCount c ∧
    Nonempty (↥({x | ConnectedComponents.mk x = c} ∩ 𝓝.interior F) ≃ₜ FiniteTypeSurface g V)}

end ModelWithCorners

namespace ArcMarkedSurface

variable {S : ArcMarkedSurface 𝓝 F}

/-- `L'` is a framed power `α^{(N)}` of an arc `α` of `L`: it has no closed component, and its arcs
are `N` copies of `α`, pushed along the framing of `α`, with the states of `α`. The band of each
copy is a strip of the band of `α`, the strip of the `i`-th copy being given by `w i`; so each copy
has the framing of `α`.

If both ends of `α` lie on one edge, then all copies of the higher end lie above all copies of the
lower end (`StatedTangle.IsFramedPower.end_lt`).
See more: korinman-unicity-reduced-stated, p. 6, prose. -/
def StatedTangle.IsFramedPower (L : S.StatedTangle) (N : ℕ) (L' : S.StatedTangle) : Prop :=
  IsEmpty L'.link.ι ∧ ∃ (k₀ : L.κ) (e : Fin N ≃ L'.κ) (w : Fin N → I → I), ∀ i,
    (∀ t s, L'.ribbonMap (.inr (e i, t, s)) = L.ribbonMap (.inr (k₀, t, w i s))) ∧
    L'.state (e i) = L.state k₀

variable (S)

def componentEdgeCount (c : ConnectedComponents F) : ℕ :=
  Nat.card {a : S.Edge // ConnectedComponents.mk (S.edge a 0) = c}

def IsSmallComponent (c : ConnectedComponents F) : Prop :=
  (S.componentEdgeCount c ≤ 1 ∧
      Nonempty (↥{x : F | ConnectedComponents.mk x = c} ≃ₜ diskWithHoles 0)) ∨
    (S.componentEdgeCount c = 0 ∧
      Nonempty (↥{x : F | ConnectedComponents.mk x = c} ≃ₜ ClosedSurface 0))

def IsSmall : Prop := ConnectedSpace F ∧ ∀ c, S.IsSmallComponent c

open scoped Classical in
def piDegreeFormula (N : ℕ) : ℕ :=
  ∏ᶠ c : ConnectedComponents F, if S.IsSmallComponent c then 1 else
    N ^ (3 * 𝓝.componentGenus c + 𝓝.componentBoundaryCount c + S.componentEdgeCount c - 3)

variable {S}

def IsCentralAtInnerPuncture {v : F}
    (ρ : FundamentalGroup F v →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : S.innerPunctures) :
    Prop :=
  ∀ (w : F) (δ : Path v w) (c : Path w w),
    (∃ e : Circle ≃ₜ p.1, ∀ t : I, c t = e (Circle.exp (2 * Real.pi * t))) →
      ρ (FundamentalGroup.fromPath ⟦(δ.trans c).trans δ.symm⟧) ∈
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℂ)

end ArcMarkedSurface

namespace Subring

variable {Z : Type*} [CommRing Z] (Z₀ : Subring Z)

def lyingOverMaximal : Set (PrimeSpectrum Z) := {P | (P.asIdeal.comap Z₀.subtype).IsMaximal}

def contractMaximal (hZ : Z₀.subtype.IsIntegral) (x : MaximalSpectrum Z) : MaximalSpectrum Z₀ :=
  ⟨x.asIdeal.comap Z₀.subtype, Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ hZ _⟩

end Subring

namespace Ring

variable (R : Type*) [Ring R]

abbrev CentralQuotient (J : Ideal (Subring.center R)) : Type _ :=
  RingQuot fun a b : R => (∃ z ∈ J, a = (z : R)) ∧ b = 0

abbrev FiberAlgebra (Z₀ : Subring (Subring.center R)) (x : MaximalSpectrum Z₀) : Type _ :=
  CentralQuotient R (x.asIdeal.map Z₀.subtype)

abbrev CenterFiber (Z₀ : Subring (Subring.center R)) (x : MaximalSpectrum Z₀) : Type _ :=
  Subring.center R ⧸ x.asIdeal.map Z₀.subtype

end Ring
