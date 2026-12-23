import Canon.Skein.Algebra.Filtration

noncomputable section

open Set Real

namespace DehnThurston

/-- The triangular model curve `d_{k+1}` in the model pants: the arc of `Ω ∩ P = T(2, 2, 2)` that
is disjoint from the boundary circle `∂_k P` (the component `c_{k+1}`). So `d₁` runs `∂₁P – ∂₂P`
under `Y`, `d₂` runs `∂₂P – ∂₀P` and `d₃` runs `∂₀P – ∂₁P`, as the pieces of `pantsDiagram 2`.
See more: fkl-unicity, §3.5, unnumbered (p. 20, prose).
Catalogue: qt-def-triangular-model-curves. -/
def triangularModelArc (k : Fin 3) : Set ℂ :=
  let R := √((15 / 4) ^ 2 - (1 / 2) ^ 2)
  let r := √((5 / 4) ^ 2 - (1 / 2) ^ 2)
  ![pantsArc (fun _ ↦ 2) 1 1 [⟨-2 + r, -(1 / 2)⟩, ⟨2 - r, -(1 / 2)⟩] 2 0,
    pantsArc (fun _ ↦ 2) 2 1 [⟨2 + r, 1 / 2⟩, ⟨R, 1 / 2⟩] 0 1,
    pantsArc (fun _ ↦ 2) 0 0 [⟨-R, 1 / 2⟩, ⟨-2 - r, 1 / 2⟩] 1 0] k

/-- The nontriangular model curve `u_{k+1}` in the model pants: the canonical diagram
`T(2·δ_k)`, a single essential arc with both ends on `∂_k P` (at the ends of `Ω`) that crosses
`Y` once, on the edge `e_{k+1}` ending at `∂_{k+1} P` (FKL: `u_i` meets the edge ending at
`c_{i+1}`); it runs around `∂_{k+1} P`. FKL's `u_i` is the arc of index `k = i - 1` (`k = 0` the
outer circle, `k = 1` the circle about `-2`, `k = 2` the circle about `2`); `u₁, u₂, u₃` cross `Y`
at `-3/8` on `e₁`, at `11/16` on `e₂` and at `i/2` on `e₀`.
See more: fkl-unicity, §3.5, unnumbered (p. 20, prose).
Catalogue: qt-def-nontriangular-model-curves. -/
def nontriangularModelArc (k : Fin 3) : Set ℂ := pantsDiagram (Pi.single k 2)

end DehnThurston

namespace ParametrizedPantsDecomposition

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {B : Finset F} (P : ParametrizedPantsDecomposition 𝓝 F B)

/-- The boundary component `c_{k+1}` of the shrunken pair of pants `S_c = P.pantsPiece c`: the
side `γ_{leg c k}` of the annulus `A_{leg c k}` onto which the chart sends `∂_k P`. The annulus
`A_i` is `P.annularNbhd i` and `S_c` is `P.pantsPiece c`; `c₁` is the outer circle of the model.
So `c_{k+1} = P.chart c '' ∂_k P`: `k = 0` is the outer circle `|z| = 4`, `k = 1` the circle about
`-2`, `k = 2` the circle about `2`, and the edges `e₀, e₁, e₂` of `Y` ending on them leave the
vertex `0` counterclockwise in `ℂ`. Not claimed: that they are counterclockwise for an orientation
of `F`, which carries none here; a user with an oriented `F` must take every chart `P.chart c`
orientation-preserving, otherwise `c₂` and `c₃` swap.
See more: fkl-unicity, §3.5, unnumbered (p. 20, prose).
Catalogue: qt-def-annuli-and-shrunken-pairs-of-pants-for-p-d. -/
def shrunkenPantsBoundary (c : P.Pants) (k : Fin 3) : Set F :=
  range (P.boundaryCurve (P.leg c k).1 (P.leg c k).2)

/-- The embedded dual graph `D` of the pants decomposition: a trivalent vertex (the centre of
`Y`) in every pair of pants, and through every annulus `A_i` the base interval, one edge crossing
the core `P_i` once; the spines' feet are the ends of the base intervals.

Regime. The source's section works on a closed surface (p. 19), and the dual graph is built
there for a pants decomposition of such a surface (p. 20). The declaration is wider: it is defined
for every parametrized pants decomposition, also of a surface with boundary (`0 < P.d`). There the
base interval of a boundary annulus (`i < P.d`) belongs to the set as well: it crosses the core of
that annulus once and ends on the boundary circle `∂F`, an edge with a free end that the source's
graph does not have. Where `P.d = 0` (no boundary curve; then `∂F = ∅` by the fields
`inter_boundary` and `boundary_subset`) there is no such annulus.
See more: fkl-unicity, §3.5, unnumbered (p. 20, prose).
Catalogue: qt-def-dual-graph-of-a-pants-decomposition. -/
def dualGraph : Set F := (⋃ p, P.spine p) ∪ ⋃ i, P.baseInterval i

/-- The pants curves `P_i, P_j, P_k` bound a shrunken pair of pants: they are, as a multiset,
the cores of the annuli at the three boundary components of some `S_c` (two may coincide, when
both sides of one annulus bound `S_c`).
See more: fkl-unicity, §3.5, unnumbered (p. 22, prose).
Catalogue: qt-def-pants-curves-bounding-a-shrunken-pair-of-pants. -/
def BoundShrunkenPants (i j k : Fin (P.d + P.s)) : Prop :=
  ∃ (c : P.Pants) (σ : Equiv.Perm (Fin 3)), ![i, j, k] = fun m ↦ (P.leg c (σ m)).1

/-- The simple diagram `Ω` of `(P, D)`, the boundary of a regular neighbourhood of `D`: two
untwisted arcs `T(2, 0)` beside the base interval in every annulus and the three triangular model
curves `T(2, 2, 2)` in every shrunken pair of pants.

Regime. The source's section works on a closed surface (p. 19), and Definition 3.16 (p. 20)
defines `Ω` in that setting. The declaration is wider: it is defined for every parametrized pants
decomposition, also of a surface with boundary (`0 < P.d`). In a boundary annulus (`i < P.d`) the
set has, as in every annulus, the two arcs `T(2, 0)` beside the base interval, which there end on
the boundary circle `∂F`, as the edge of `P.dualGraph` in that annulus does. Off closed surfaces
this set is NOT the `Ω` of `P.IsOmega`: that predicate asks the coordinate `n_i = 0` on a boundary
curve without marked point, where `P.omega` has its two arcs across the annulus. Where `P.d = 0`
(no boundary curve) there is no boundary annulus. A statement about `P.omega` as the source's `Ω`
carries: closed, `g > 1`, no marked point.
See more: fkl-unicity, Definition 3.16.
Catalogue: qt-def-the-simple-diagram-of-a-pants-decomposition-and-dual-graph. -/
def omega : Set F :=
  (⋃ i, P.annulus i '' DehnThurston.annulusDiagram 2 0) ∪
    ⋃ (c) (k), P.chart c '' DehnThurston.triangularModelArc k

/-- `Y ⊆ F` is in standard position with respect to `(P, D)`: an isotopy of `F` preserving every
annulus `A_i` and fixing the points `D ∩ ∂A_i` carries `Y` into canonical position, so that `Y`
forms no bigon with `∂A_i` and meets each `S_c` in arcs parallel to the `d_k` and/or the `u_k`.
See more: fkl-unicity, §3.5, unnumbered (p. 21, prose).
Catalogue: qt-def-standard-position-of-a-simple-diagram. -/
def IsInStandardPosition (Y : Set F) : Prop :=
  ∃ (n : Fin (P.d + P.s) → ℕ) (t : Fin (P.d + P.s) → ℤ) (h : unitInterval → F ≃ₜ F),
    Continuous (fun q : unitInterval × F ↦ h q.1 q.2) ∧ h 0 = Homeomorph.refl F ∧
    (∀ τ i, h τ '' P.annularNbhd i = P.annularNbhd i) ∧
    (∀ τ i ε, h τ (P.boundaryCurve i ε 1) = P.boundaryCurve i ε 1) ∧
    P.InStandardPosition (h 1 '' Y) n t

end ParametrizedPantsDecomposition
