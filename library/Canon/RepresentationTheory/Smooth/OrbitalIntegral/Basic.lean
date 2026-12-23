import Canon.RepresentationTheory.Smooth.Admissible
import Canon.RepresentationTheory.Endoscopy.OrbitalIntegral
import Mathlib.Algebra.Lie.Rank
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.OpenPartialHomeomorph.Defs

noncomputable section

open MeasureTheory Pointwise

namespace Subgroup

variable {G : Type*} [Group G]

/-- `T` is an elliptic maximal torus of the Levi subgroup `M` with split component `A = A_M`:
`A ≤ T ≤ M`, and `T(F)/A_M(F)` is compact (i.e. `T/A_M` is anisotropic). The caller supplies `T`
as a maximal torus.
See more: clay-harmonic-analysis-trace-formula, §7.9, prose.
Catalogue: nt-def-elliptic-maximal-torus. -/
def IsEllipticIn [TopologicalSpace G] (T M A : Subgroup G) : Prop :=
  T ≤ M ∧ A ≤ T ∧ CompactSpace (T ⧸ A.subgroupOf T)

/-- `S` is a set `T_M` of representatives for the `M`-conjugacy classes of maximal tori in `𝒯`
that are elliptic in `M`. Every element of `S` is such a torus, and every such torus is
`M`-conjugate to exactly one element of `S`.
See more: clay-harmonic-analysis-trace-formula, §7.9, prose.
Catalogue: nt-def-elliptic-maximal-torus. -/
def IsEllipticTorusReps [TopologicalSpace G] (𝒯 : Set (Subgroup G)) (M A : Subgroup G)
    (S : Set (Subgroup G)) : Prop :=
  (∀ T ∈ S, T ∈ 𝒯 ∧ T.IsEllipticIn M A) ∧ ∀ T ∈ 𝒯, T.IsEllipticIn M A →
    ∃! T' : S, ∃ m ∈ M, (T' : Subgroup G) = T.map (MulAut.conj m).toMonoidHom

/-- `n^M_T = |N_{M(F)}(T)/T(F)|`, the index of `T` in `N_M(T) = M ∩ N_G(T)`. It is finite for a
maximal torus `T ≤ M`, and the value is `0` when the index is infinite.
See more: clay-harmonic-analysis-trace-formula, §7.10.
Catalogue: nt-def-the-integer-n-m-t. -/
def weylGroupCard (T M : Subgroup G) : ℕ :=
  T.relIndex (M ⊓ normalizer (T : Set G))

end Subgroup

namespace LieAlgebra

variable (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Module.Finite R L]
  [Module.Free R L]

/-- The Weyl discriminant `D(X)`: the coefficient of `t^ℓ` in `det(t − ad X)`, where
`ℓ = LieAlgebra.rank R L` is the absolute rank (the lowest coefficient that is not identically
zero). On a Cartan subalgebra it is `∏_α α(X)`, and `X` is regular iff `D(X) ≠ 0`.
See more: clay-harmonic-analysis-trace-formula, §7.5, prose.
Catalogue: nt-def-weyl-discriminant-2. -/
def weylDiscriminant (x : L) : R :=
  (ad R L x).charpoly.coeff (rank R L)

/-- The elliptic set `𝔤_e`: the regular semisimple `X` whose centraliser `G_X` in `G` is an
elliptic maximal torus of `G`, i.e. `G_X(F)/A_G(F)` is compact, `A = A_G` the split component.
See more: clay-harmonic-analysis-trace-formula, §10.4, unnumbered.
Catalogue: nt-def-elliptic-element-2. -/
def ellipticLocus (G : Type*) [Group G] [TopologicalSpace G] [MulAction G L] (A : Subgroup G) :
    Set L :=
  {X | IsRegular R X ∧ (MulAction.stabilizer G X).IsEllipticIn ⊤ A}

end LieAlgebra

/-- Measures `dg` on `G` and `dX` on `𝔤` are compatible relative to the chart `c`: `c(0) = 1`,
and `c` carries `dX` to `dg` on some open `U ∋ 0`. The relation depends on `c`, which is only a
homeomorphism (rescaling `c` by `X ↦ λX` makes `|λ|^dim · dX` compatible instead). It is the
source's compatibility (`|ω(1)| = |ω'(0)|`) only for an `F`-analytic `c` with `dc(0) = id`.
`dg` and `dX` are not required to be Haar measures.
See more: clay-harmonic-analysis-trace-formula, §13.11, unnumbered.
Catalogue: nt-def-compatible-haar-measures-on-an-algebraic-group-and-its-lie-a. -/
def MeasureTheory.Measure.IsCompatibleHaar {V G : Type*} [Zero V] [TopologicalSpace V]
    [MeasurableSpace V] [BorelSpace V] [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] (c : OpenPartialHomeomorph V G) (dg : Measure G) (dX : Measure V) : Prop :=
  c 0 = 1 ∧ ∃ U : Set V, IsOpen U ∧ 0 ∈ U ∧ U ⊆ c.source ∧
    dg.restrict (c '' U) = (dX.restrict U).map c

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {V : Type*} [MulAction G V]

namespace MeasureTheory.QuotientHaarData

variable {I : Subgroup G}

/-- The orbital integral `O_X(f) = ∫_{I\G} f(g⁻¹Xg) dg/dt` of `f : 𝔤 → ℂ` at `X`, where `dg/dt` is
the quotient measure on the right cosets `I\G` (`I = T` for `X ∈ 𝔱_reg`). The integrand is
constant on cosets when `I ≤ G_X`.
See more: clay-harmonic-analysis-trace-formula, §17.1, eq. (17.1.1).
Catalogue: nt-def-orbital-integral-8. -/
def orbitalIntegral (μ : QuotientHaarData G I) (X : V) (f : V → ℂ) : ℂ :=
  ∫ q, f (q.out⁻¹ • X) ∂μ.quot

/-- `µ_{S+Y}(f) = ∫_{G_{S+Y}\G} f(g⁻¹(S + Y)g) dġ`, integration over the `G`-orbit of `S + Y`
(the source has `S` semisimple and `Y` nilpotent in `𝔥 = Lie(G_S)`).
See more: clay-harmonic-analysis-trace-formula, §27.2, unnumbered (prose).
Catalogue: nt-not-s-y-orbital-integral-over-the-g-orbit-of-s-y. -/
def jordanOrbitalIntegral [Add V] (S Y : V)
    (μ : QuotientHaarData G (MulAction.stabilizer G (S + Y))) (f : V → ℂ) : ℂ :=
  μ.orbitalIntegral (S + Y) f

/-- The normalized orbital integral `I_X(f) = |D(X)|^{1/2} ∫_{I\G} f(g⁻¹Xg) dġ`. Here `I = G_X`
gives `|D(X)|^{1/2} O_X` (13.12.2), and `I = A_M` gives (24.10). `|D(X)|` is `K`'s norm, which
must be the normalised absolute value of `F = K`, the source's `|·|`; another norm (e.g. one
extending `ℚ_p`'s to a finite extension `F`) changes `I_X` by a power of `|D(X)|`.
See more: clay-harmonic-analysis-trace-formula, §13.12, formula (13.12.2).
See more: clay-harmonic-analysis-trace-formula, §24.10, following eq. (24.10.7).
Catalogue: nt-def-normalized-orbital-integral, nt-def-orbital-integral-3. -/
def normalizedOrbitalIntegral (K : Type*) [NormedField K] [LieRing V] [LieAlgebra K V]
    [Module.Finite K V] (μ : QuotientHaarData G I) (X : V) (f : V → ℂ) : ℂ :=
  (√‖LieAlgebra.weylDiscriminant K X‖ : ℂ) * μ.orbitalIntegral X f

end MeasureTheory.QuotientHaarData

open Classical in
/-- The orbital integral `O_Y` on `𝔤_rs`. Here `𝒯` is a set of maximal tori, each carrying
Haar data `μ T` on `T\G`. Then `O_Y = O_X` for some `X = g • Y` whose centraliser is some
`T ∈ 𝒯`, and the value is `0` when there is none.
See more: clay-harmonic-analysis-trace-formula, §17.1, eq. (17.1.1) and following extension.
Catalogue: nt-def-orbital-integral-8. -/
def MulAction.regularSemisimpleOrbitalIntegral (𝒯 : Set (Subgroup G))
    (μ : ∀ T : 𝒯, QuotientHaarData G (T : Subgroup G)) (Y : V) (f : V → ℂ) : ℂ :=
  if h : ∃ (T : 𝒯) (g : G), stabilizer G (g • Y) = T then
    (μ h.choose).orbitalIntegral (h.choose_spec.choose • Y) f
  else 0

/-- A cutoff `α ∈ C_c^∞(G)` that descends to the indicator `1_C` of `C ⊆ H\G`. That is,
`∫_H α(hg) dh = 1_C(Hg)` for every `g`.
See more: clay-harmonic-analysis-trace-formula, §16.1, unnumbered (eq. 16.1.1-16.1.2).
Catalogue: nt-con-construction-of-associated-to-f-and-a-compact-set. -/
structure MeasureTheory.DescentCutoff (H : Subgroup G) (dh : Measure H)
    (C : Set (Quotient (QuotientGroup.rightRel H))) where
  /-- The function `α : G → ℂ`. -/
  toFun : G → ℂ
  mem_smoothCompactSupport : toFun ∈ smoothCompactSupport G
  integral_eq_indicator : ∀ g : G, ∫ h, toFun (↑h * g) ∂dh = C.indicator 1 (Quotient.mk _ g)

/-- `φ(Y) = ∫_G f(g⁻¹Yg) α(g) dg` for `Y ∈ 𝔥`, the function on `𝔥` built from `f ∈ C_c^∞(𝔤)` and
a cutoff `α` descending to `1_C`.
See more: clay-harmonic-analysis-trace-formula, §16.1, unnumbered (eq. 16.1.1-16.1.2).
Catalogue: nt-con-construction-of-associated-to-f-and-a-compact-set. -/
def MeasureTheory.DescentCutoff.descent {H : Subgroup G} {dh : Measure H}
    {C : Set (Quotient (QuotientGroup.rightRel H))} (α : DescentCutoff H dh C) (dg : Measure G)
    (𝔥 : Set V) (f : V → ℂ) (Y : 𝔥) : ℂ :=
  ∫ g, f (g⁻¹ • (Y : V)) * α.toFun g ∂dg
