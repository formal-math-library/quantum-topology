import Canon.Skein.Diagram.Curve
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Order.PiLex

open Set Topology CurveDiagram Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S] [ChartedSpace H S] (B : Finset S)

/-- A simple curve system in `(S, B)`: disjoint embedded arcs (on `[0, 1]`) and `1`-periodic loops,
interiors off `∂S`, arc ends in `∂S \ B` on a boundary component meeting `B`.
Convention: the part defined here is the disjoint properly embedded circles and arcs, trivial components allowed; multi-curves are the systems without a trivial circle and reduced multi-curves those without any trivial component, both imposed by restriction to such systems.
See more: Przytycki–Sikora, Skein algebras of surfaces, §1 (link diagram, multi-curve), p. 3.
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
structure SimpleCurveSystem where
  /-- The number of arcs. -/
  nA : ℕ
  /-- The number of loops. -/
  nL : ℕ
  /-- The parametrisation of each component: an arc on `[0, 1]`, a loop of period `1`. -/
  path : Fin nA ⊕ Fin nL → ℝ → S
  /-- Each component is continuous on its domain. -/
  continuousOn : ∀ c, ContinuousOn (path c) (dom c)
  /-- Loops are `1`-periodic. -/
  periodic : ∀ j, Function.Periodic (path (.inr j)) 1
  /-- The components are jointly injective (arcs on `[0, 1]`, loops on `[0, 1)`). -/
  injective : ∀ a b : (Fin nA ⊕ Fin nL) × ℝ,
    a.2 ∈ Sum.elim (fun _ ↦ Icc 0 1) (fun _ ↦ Ico 0 1) a.1 →
    b.2 ∈ Sum.elim (fun _ ↦ Icc 0 1) (fun _ ↦ Ico 0 1) b.1 → path a.1 a.2 = path b.1 b.2 → a = b
  /-- Interiors of components are off `∂S`. -/
  notMem_boundary : ∀ c, ∀ s ∈ openDom c, path c s ∉ I.boundary S
  /-- Arc ends lie in `∂S \ B`, on a boundary component that meets `B`. -/
  end_mem : ∀ i, ∀ e ∈ ({0, 1} : Set ℝ), path (.inl i) e ∈ I.boundary S \ B ∧
    ∃ b ∈ B, path (.inl i) e ∈ connectedComponentIn (I.boundary S) b

namespace SimpleCurveSystem
variable {I S B} (D : SimpleCurveSystem I S B)

/-- Component `c` bounds a disc (a loop) or cobounds one with a segment of `∂S` (an arc).  The segment
may contain points of `B`, so an arc round a marked point is trivial.
See more: Przytycki–Sikora, Skein algebras of surfaces, §1, p. 3 (multi-curve; reduced).
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
def IsTrivial (c : Fin D.nA ⊕ Fin D.nL) : Prop :=
  ∃ e : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e ∧ match c with
    | .inl _ => e '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} = D.path c '' Icc 0 1 ∧
        e '' {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ⊆ I.boundary S
    | .inr _ => e '' {z | ‖(z : ℂ)‖ = 1} = range (D.path c)

/-- Isotopy rel `K`: homeomorphisms `h_t` continuous in `t`, `h_0 = id`, fixing `K`, `h_1 X = Y`.
See more: Przytycki–Sikora, Skein algebras of surfaces, §1, p. 3.
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
def IsotopicRel (K X Y : Set S) : Prop :=
  ∃ h : unitInterval → S ≃ₜ S, Continuous (fun p : unitInterval × S ↦ h p.1 p.2) ∧
    h 0 = Homeomorph.refl S ∧ (∀ t, ∀ x ∈ K, h t x = x) ∧ h 1 '' X = Y

variable (I S B) in
/-- The empty curve system (no arcs, no loops).
See more: Przytycki–Sikora, Skein algebras of surfaces, §1, p. 5 (`∅` is a multi-curve).
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
def empty : SimpleCurveSystem I S B where
  nA := 0
  nL := 0
  path c := c.elim Fin.elim0 Fin.elim0
  continuousOn c := c.elim Fin.elim0 Fin.elim0
  periodic j := j.elim0
  injective a := a.1.elim Fin.elim0 Fin.elim0
  notMem_boundary c := c.elim Fin.elim0 Fin.elim0
  end_mem i := i.elim0

end SimpleCurveSystem

/-- `RMC(F, B)`: reduced multi-curves (no trivial component) up to isotopy rel `B`.
See more: Przytycki–Sikora, Skein algebras of surfaces, §1, p. 3.
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
def ReducedMultiCurve : Type _ :=
  Quot fun X Y : {D : SimpleCurveSystem I S B // ∀ c, ¬ D.IsTrivial c} ↦
    SimpleCurveSystem.IsotopicRel (B : Set S) (⋃ c, X.1.path c '' dom c)
      (⋃ c, Y.1.path c '' dom c)

variable {I S B} in
/-- The reduced multi-curve of a simple curve system `D` with no trivial component.
See more: Przytycki–Sikora, Skein algebras of surfaces, §1, p. 3.
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
def ReducedMultiCurve.mk (D : SimpleCurveSystem I S B) (hD : ∀ c, ¬ D.IsTrivial c) :
    ReducedMultiCurve I S B :=
  Quot.mk _ ⟨D, hD⟩

/-- The empty reduced multi-curve `∅`.
See more: Przytycki–Sikora, Skein algebras of surfaces, §1, p. 5 (`∅` is a multi-curve).
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
def ReducedMultiCurve.empty : ReducedMultiCurve I S B :=
  .mk (SimpleCurveSystem.empty I S B) fun c ↦ c.elim Fin.elim0 Fin.elim0

/-- The model annulus is `A = S¹ × [-1, 1]`, base interval `{1} × [-1, 1]`. `T(n, t) ⊆ A`: `n > 0`
arcs from angles `2π(k + 1/2)/n`, turning by `2πt/n` along `S¹` as the height rises; `T(0, t)` is
`t` parallel loops (`∅` for `t ≤ 0`).
See more: Przytycki–Sikora, Skein algebras of surfaces, §2, p. 11.
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
noncomputable def DehnThurston.annulusDiagram (n : ℕ) (t : ℤ) : Set (Circle × ℝ) :=
  if n = 0 then ⋃ k : Fin t.toNat, univ ×ˢ {-1 + 2 * ((k : ℕ) + 1 : ℝ) / (t.toNat + 1)}
  else ⋃ k : Fin n, (fun h : ℝ ↦
    (Circle.exp (2 * π * (((k : ℕ) : ℝ) + 1 / 2 + (t : ℝ) * (h + 1) / 2) / n), h)) '' Icc (-1) 1

/-- The model pair of pants `P`: boundary `∂₀P = |z| = 4`, `∂₁P = |z + 2| = 1`, `∂₂P = |z - 2| = 1`.
It is oriented as a part of `ℂ`.

See more: przytycki-sikora-skein-algebras-surfaces p.12
See more: przytycki-sikora-skein-algebras-surfaces p.10
See more: przytycki-sikora-skein-algebras-surfaces p.9
See more: przytycki-sikora-skein-algebras-surfaces p.10
Convention: the model is this subset of ℂ with the orientation of ℂ; its boundary components ∂_kP, in this order, are the three circles, parametrised by `pantsCircle`, and its graph Y is `pantsY`.

Catalogue: qt-def-dehn-thurston-coordinates-2. -/
def DehnThurston.pants : Set ℂ := Metric.closedBall 0 4 \ (Metric.ball (-2) 1 ∪ Metric.ball 2 1)

/-- The point at angle `θ` (counterclockwise, measured from the foot of `Y`) on the circle of
radius `r` concentric with `∂_k P`: centres `0, -2, 2`, feet at angles `π/2, 0, π`. So
`pantsCircle k (![4, 1, 1] k) θ` runs over `∂_k P`, with the foot `4i, -1, 1` of `Y` at `θ = 0`.
See more: Przytycki–Sikora, Skein algebras of surfaces, §2, p. 10 (base graph `Y`).
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
noncomputable def DehnThurston.pantsCircle (k : Fin 3) (r θ : ℝ) : ℂ :=
  ![0, -2, 2] k + r * Complex.exp ((![π / 2, 0, π] k + θ : ℝ) * Complex.I)

/-- The graph `Y` in the model pair of pants `P`: three straight edges from the common vertex `0`
to the feet `pantsCircle k _ 0 = 4i, -1, 1`, one on each of the boundary circles `∂₀P, ∂₁P, ∂₂P`.
At the vertex the three edges are in counterclockwise order.

See more: przytycki-sikora-skein-algebras-surfaces p.12
See more: przytycki-sikora-skein-algebras-surfaces p.10
See more: przytycki-sikora-skein-algebras-surfaces p.9
See more: przytycki-sikora-skein-algebras-surfaces p.10
Convention: Y is a subset of the model pair of pants `pants` in ℂ; the source fixes only that it has one edge from each boundary component to a common trivalent vertex, and here the edges are straight, from 0 to the angle-0 points of the circles. -/
noncomputable def DehnThurston.pantsY : Set ℂ :=
  DehnThurston.pants ∩ ⋃ k, segment ℝ 0 (DehnThurston.pantsCircle k (![4, 1, 1] k) 0)

/-- An arc of a pants diagram with core the polygonal path `l` in `P` (inside `|z| ≤ 15/4`,
outside `|z ± 2| < 5/4`), extended at both ends through the collar of `∂_k P` by a spiral, linear
in radius and angle, from the `m`-th end `pantsCircle k _ (2π(m + 1/2)/n_k)` to the end of `l`.
See more: Przytycki–Sikora, Skein algebras of surfaces, §2, p. 11 (canonical diagrams in `P`).
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
noncomputable def DehnThurston.pantsArc (n : Fin 3 → ℕ) (k₁ : Fin 3) (m₁ : ℕ) (l : List ℂ)
    (k₂ : Fin 3) (m₂ : ℕ) : Set ℂ :=
  let collar (k : Fin 3) (m : ℕ) (z : ℂ) : Set ℂ := (fun s : ℝ ↦ pantsCircle k
    ((1 - s) * ![4, 1, 1] k + s * ![15 / 4, 5 / 4, 5 / 4] k)
    ((1 - s) * (2 * π * ((m : ℝ) + 1 / 2) / n k) +
      s * toIcoMod two_pi_pos 0 (Complex.arg (z - ![0, -2, 2] k) - ![π / 2, 0, π] k))) '' Icc 0 1
  collar k₁ m₁ (l.headD 0) ∪
    (⋃ i : Fin (l.length - 1), segment ℝ (l.getD i 0) (l.getD (i + 1) 0)) ∪
    collar k₂ m₂ (l.getLastD 0)

/-- The canonical pants diagram `T(n₀, n₁, n₂) ⊆ P` (`∅` unless `n₀ + n₁ + n₂` is even). Its ends
on `∂_k P` are the `n_k` points at angles `2π(m + 1/2)/n_k` from the foot of `Y`.
(a) Triangle inequalities: `(n_{i+1} + n_{i+2} - n_i)/2` arcs `∂_{i+1}P – ∂_{i+2}P` missing `Y`
(horizontal cores: `∂₀–∂₁` left of `∂₁P`, `∂₂–∂₀` right of `∂₂P`, `∂₁–∂₂` under `e₁ ∪ e₂`).
(b) `n_i > n_{i+1} + n_{i+2}`: those `n_j` arcs `∂_i – ∂_j` and `(n_i - n_{i+1} - n_{i+2})/2`
nested arcs `∂_i – ∂_i` around `∂_{i+1}P`, each crossing `Y` once, on `e_{i+1}` (`i = 0`: vertical
chords `Re z = -x`, `0 < x < 3/4`; `i = 1`: hairpins round `∂₂P`; `i = 2`: hairpins round `∂₁P`).
See more: Przytycki–Sikora, Skein algebras of surfaces, §2, p. 11, cases (a), (b), Fig. 4.
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
noncomputable def DehnThurston.pantsDiagram (n : Fin 3 → ℕ) : Set ℂ :=
  let y (j N : ℕ) : ℝ := (j + 1) / (N + 1)
  let R (h : ℝ) : ℝ := √((15 / 4) ^ 2 - h ^ 2)
  let r (h : ℝ) : ℝ := √((5 / 4) ^ 2 - h ^ 2)
  let left (h : ℝ) (m₀ m₁ : ℕ) := pantsArc n 0 m₀ [⟨-R h, h⟩, ⟨-2 - r h, h⟩] 1 m₁
  let right (h : ℝ) (m₂ m₀ : ℕ) := pantsArc n 2 m₂ [⟨2 + r h, h⟩, ⟨R h, h⟩] 0 m₀
  let bottom (h : ℝ) (m₁ m₂ : ℕ) := pantsArc n 1 m₁ [⟨-2 + r h, -h⟩, ⟨2 - r h, -h⟩] 2 m₂
  let chord (x : ℝ) (m m' : ℕ) := pantsArc n 0 m [⟨-x, R x⟩, ⟨-x, -R x⟩] 0 m'
  let hairpin₂ (f : ℝ) (m m' : ℕ) :=
    let u := (1 - f) / 3; let w := (2 + f) / 3; let a := 5 / 4 + f / 8; let v := 3 * f / 4
    pantsArc n 1 m [⟨-2 + r u, -u⟩, ⟨2 - a, -u⟩, ⟨2 - a, a⟩, ⟨2 + a, a⟩, ⟨2 + a, -a⟩,
      ⟨-v, -a⟩, ⟨-v, -w⟩, ⟨-2 + r w, -w⟩] 1 m'
  let hairpin₁ (f : ℝ) (m m' : ℕ) :=
    let u := f; let w := (1 + f) / 2; let a := 5 / 4 + f / 8; let v := 3 * f / 4
    pantsArc n 2 m [⟨2 - r u, u⟩, ⟨-2 + a, u⟩, ⟨-2 + a, a⟩, ⟨-2 - a, a⟩, ⟨-2 - a, -a⟩,
      ⟨v, -a⟩, ⟨v, -w⟩, ⟨2 - r w, -w⟩] 2 m'
  if Odd (n 0 + n 1 + n 2) then ∅
  else if n 0 ≤ n 1 + n 2 ∧ n 1 ≤ n 0 + n 2 ∧ n 2 ≤ n 0 + n 1 then
    let a₀ := (n 1 + n 2 - n 0) / 2; let a₁ := (n 2 + n 0 - n 1) / 2
    let a₂ := (n 0 + n 1 - n 2) / 2
    (⋃ j : Fin a₂, left (y j a₂) (a₂ - 1 - j) (a₂ - 1 - j)) ∪
      (⋃ j : Fin a₀, bottom (y j a₀) (a₂ + a₀ - 1 - j) j) ∪
      ⋃ j : Fin a₁, right (y j a₁) (a₀ + j) (a₂ + j)
  else if n 1 + n 2 < n 0 then
    let N := (n 0 - n 1 - n 2) / 2
    (⋃ j : Fin N, chord (3 / 4 * y j N) j (2 * N + n 1 - 1 - j)) ∪
      (⋃ j : Fin (n 1), left (y j (n 1)) (N + n 1 - 1 - j) (n 1 - 1 - j)) ∪
      ⋃ j : Fin (n 2), right (y j (n 2)) j (2 * N + n 1 + j)
  else if n 0 + n 2 < n 1 then
    let N := (n 1 - n 0 - n 2) / 2
    (⋃ j : Fin N, hairpin₂ (y j N) (n 0 + N + n 2 + j) (n 0 + N - 1 - j)) ∪
      (⋃ j : Fin (n 0), left (y j (n 0)) (n 0 - 1 - j) (n 0 - 1 - j)) ∪
      ⋃ j : Fin (n 2), bottom ((1 + y j (n 2)) / 3) (n 0 + N + n 2 - 1 - j) j
  else
    let N := (n 2 - n 0 - n 1) / 2
    (⋃ j : Fin N, hairpin₁ (y j N) (n 1 + N + n 0 + N - 1 - j) (n 1 + j)) ∪
      (⋃ j : Fin (n 1), bottom (y j (n 1) / 2) (n 1 - 1 - j) j) ∪
      ⋃ j : Fin (n 0), right (y j (n 0)) (n 1 + N + j) j

/-- A parametrised pants decomposition of a marked surface `(S, B)`: annuli `A_i ≅ S¹ × [-1, 1]`
around the curves `γ_i`, the first `d` with the side `S¹ × {-1}` on `∂S`, which cut the compact
connected surface `S` into finitely many pairs of pants `P_p`, each identified with the model `P`.
Every side of an annulus that is not on `∂S` is glued to exactly one boundary circle of one pair of
pants; the side `S¹ × {1}` is on `∂S` only when there are no pants, that is, when `S` is one
annulus. The formula `chart_boundary` glues the orientations `dθ ∧ dh` of the annuli and that of
`P ⊆ ℂ` coherently, so they orient `S`, and it puts the feet of `Y` at ends of base intervals.

See more: przytycki-sikora-skein-algebras-surfaces p.12
See more: przytycki-sikora-skein-algebras-surfaces p.10
See more: przytycki-sikora-skein-algebras-surfaces p.9
See more: przytycki-sikora-skein-algebras-surfaces p.9
Convention: the orientation of S is the one its charts determine; the pants charts are normalised on ∂P to be rotations or reflections of angle; γ_i is recorded by its annulus, and that the curves are a maximal essential family follows from the cutting into pants. -/
structure ParametrizedPantsDecomposition where
  /-- The number of boundary curves `γ_1, …, γ_d`: the components of `∂S`, or one of the two
  when `S` is an annulus. -/
  d : ℕ
  /-- The number of interior curves `γ_{d+1}, …, γ_{d+s}`. -/
  s : ℕ
  /-- `S` is a connected surface: two-dimensional, Hausdorff and connected. -/
  isConnectedSurface : Module.finrank ℝ E = 2 ∧ T2Space S ∧ ConnectedSpace S
  /-- The chart `A = S¹ × [-1, 1] → A_i` of the annulus around `γ_i`. -/
  annulus : Fin (d + s) → Circle × ℝ → S
  /-- Each annulus chart is an embedding on `S¹ × [-1, 1]`. -/
  isEmbedding_annulus : ∀ i,
    IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ)).domRestrict (annulus i))
  /-- The annuli are pairwise disjoint. -/
  disjoint_annulus : Pairwise fun i j ↦
    Disjoint (annulus i '' univ ×ˢ Icc (-1) 1) (annulus j '' univ ×ˢ Icc (-1) 1)
  /-- The index set of the pairs of pants. -/
  Pants : Type
  /-- There are finitely many pairs of pants. -/
  finite_pants : Finite Pants
  /-- The side `γ_{i,ε}` of an annulus glued to `∂_k P_p` (`ε = true`: `S¹ × {1}`). -/
  leg : Pants → Fin 3 → Fin (d + s) × Bool
  /-- A side of an annulus is glued to at most one boundary circle of a pair of pants. -/
  leg_injective : Function.Injective fun q : Pants × Fin 3 ↦ leg q.1 q.2
  /-- The side `S¹ × {-1}` is glued to pants exactly for the interior curves. -/
  exists_leg_bottom : ∀ i, (∃ p k, leg p k = (i, false)) ↔ d ≤ (i : ℕ)
  /-- The side `S¹ × {1}` is glued to pants, unless there are none. -/
  exists_leg_top : ∀ i, IsEmpty Pants ∨ ∃ p k, leg p k = (i, true)
  /-- `A_i` meets `∂S` in its sides that are not glued: `S¹ × {-1}` for `i < d`, and also
  `S¹ × {1}` when there are no pants. -/
  inter_boundary : ∀ i, annulus i '' univ ×ˢ Icc (-1) 1 ∩ I.boundary S =
    annulus i '' (univ ×ˢ {h | (h = -1 ∧ (i : ℕ) < d) ∨ (h = 1 ∧ IsEmpty Pants)})
  /-- The annuli cover `∂S`. -/
  boundary_subset : I.boundary S ⊆ ⋃ i, annulus i '' univ ×ˢ Icc (-1) 1
  /-- The marked points lie on `∂S`. -/
  subset_boundary : (B : Set S) ⊆ I.boundary S
  /-- On a marked boundary component, the end of the base interval is marked. -/
  base_mem : ∀ i, ∀ h ∈ ({-1, 1} : Set ℝ),
    (annulus i '' (univ ×ˢ {h}) ∩ B).Nonempty → annulus i (1, h) ∈ B
  /-- The chart `P → P_p` of each pair of pants. -/
  chart : Pants → ℂ → S
  /-- Each pants chart is an embedding on the model `P`. -/
  isEmbedding_chart : ∀ p, IsEmbedding (DehnThurston.pants.domRestrict (chart p))
  /-- Pinned boundary: the point of `∂_k P` at angle `θ` from the foot of `Y` goes to angle `±θ`
  on the side `(leg p k).2` of its annulus, `+` exactly for `∂₀P` on `S¹ × {1}` and for
  `∂₁P, ∂₂P` on `S¹ × {-1}`. -/
  chart_boundary : ∀ p k θ, chart p (DehnThurston.pantsCircle k (![4, 1, 1] k) θ) =
    annulus (leg p k).1 (Circle.exp (if (k = 0 ↔ (leg p k).2 = true) then θ else -θ),
      if (leg p k).2 then 1 else -1)
  /-- A pants chart meets the annuli exactly in the image of `∂P`. -/
  inter_annulus : ∀ p, chart p '' DehnThurston.pants ∩ (⋃ i, annulus i '' univ ×ˢ Icc (-1) 1) =
    chart p '' frontier DehnThurston.pants
  /-- Distinct pants have disjoint interiors. -/
  disjoint_chart : Pairwise fun p q ↦
    Disjoint (chart p '' interior DehnThurston.pants) (chart q '' DehnThurston.pants)
  /-- The annuli and the pants cover `S`. -/
  cover : (⋃ i, annulus i '' univ ×ˢ Icc (-1) 1) ∪ (⋃ p, chart p '' DehnThurston.pants) = univ

namespace ParametrizedPantsDecomposition
variable {I S B} (P : ParametrizedPantsDecomposition I S B)

/-- `Y` is canonical: `Y ∩ A_i = T(n_i, t_i)` (`t_i ≥ 0` if `n_i = 0`), `Y ∩ P_p = T(n_{legs})`.
See more: Przytycki–Sikora, Skein algebras of surfaces, §2, p. 11 (canonical position).
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
def InStandardPosition (Y : Set S) (n : Fin (P.d + P.s) → ℕ) (t : Fin (P.d + P.s) → ℤ) :
    Prop :=
  (∀ i, (n i = 0 → 0 ≤ t i) ∧ Y ∩ P.annulus i '' univ ×ˢ Icc (-1) 1 =
    P.annulus i '' DehnThurston.annulusDiagram (n i) (t i)) ∧
  ∀ p, Y ∩ P.chart p '' DehnThurston.pants =
    P.chart p '' DehnThurston.pantsDiagram fun k ↦ n (P.leg p k).1

open Classical in
/-- The Dehn–Thurston coordinates `(n_i(C), t_i(C))` of `C`: the numbers of a curve in canonical
position isotopic to `C` rel the marked ends `B'` of the base intervals.

See more: przytycki-sikora-skein-algebras-surfaces p.12
See more: przytycki-sikora-skein-algebras-surfaces p.10
See more: przytycki-sikora-skein-algebras-surfaces p.9
See more: przytycki-sikora-skein-algebras-surfaces p.12
Convention: the n_i are read off the canonical position; that every class has exactly one, the theorem of Dehn and Thurston, is not proved here, and 0 is the value where none is found. -/
noncomputable def coords (C : ReducedMultiCurve I S B) :
    (Fin (P.d + P.s) → ℕ) × (Fin (P.d + P.s) → ℤ) :=
  if h : ∃ v : (Fin (P.d + P.s) → ℕ) × (Fin (P.d + P.s) → ℤ), ∃ Y, SimpleCurveSystem.IsotopicRel
    {x ∈ (B : Set S) | ∃ i, ∃ h ∈ ({-1, 1} : Set ℝ), P.annulus i (1, h) = x} (⋃ c, (Quot.out C).1.path c '' dom c) Y ∧
      P.InStandardPosition Y v.1 v.2
  then h.choose else 0

/-- `n_b(C)`: the ends of `C` in the interval of `∂S` from `b` along `S¹` to the next point of `B`.
See more: Przytycki–Sikora, Skein algebras of surfaces, §2, Corollary 14.
Catalogue: qt-def-h-spaces-and-realizable-dehn-thurston-coordinates. -/
noncomputable def boundaryCount (C : ReducedMultiCurve I S B) (b : S) : ℕ :=
  ((⋃ c, (Quot.out C).1.path c '' dom c) ∩
    {x | ∃ i z, ∃ h ∈ ({-1, 1} : Set ℝ), P.annulus i (z, h) = b ∧ ∃ u ∈ Ico 0 (2 * π),
      x = P.annulus i (z * Circle.exp u, h) ∧
        ∀ v ∈ Ioc 0 u, P.annulus i (z * Circle.exp v, h) ∉ B}).ncard

/-- The H-space `H_{ν, n_{d+1}, …, n_{d+s}}`: spanned by the `C` with `n_b = ν b`, `n_{d+j} = m j`.
See more: Przytycki–Sikora, Skein algebras of surfaces, §5, unnumbered, p. 16.
Catalogue: qt-def-h-spaces-and-realizable-dehn-thurston-coordinates. -/
def hSpace (R : Type*) [Semiring R] (ν : B → ℕ) (m : Fin P.s → ℕ) :
    Submodule R (ReducedMultiCurve I S B →₀ R) :=
  Finsupp.supported R R {C | (∀ b : B, P.boundaryCount C b = ν b) ∧
    ∀ j, (P.coords C).1 (Fin.natAdd P.d j) = m j}

/-- `(ν, m)` is realizable: some multi-curve has these intersection coordinates.
See more: Przytycki–Sikora, Skein algebras of surfaces, §5, unnumbered, p. 16.
Catalogue: qt-def-h-spaces-and-realizable-dehn-thurston-coordinates. -/
def Realizable (ν : B → ℕ) (m : Fin P.s → ℕ) : Prop :=
  ∃ C, (∀ b : B, P.boundaryCount C b = ν b) ∧ ∀ j, (P.coords C).1 (Fin.natAdd P.d j) = m j

/-- `H_{ν, m} → R[x_i^{±1}]`, `C ↦ x^{t(C)}`, into the Laurent ring `R[ℤ^{d+s}]`.
See more: Przytycki–Sikora, Skein algebras of surfaces, §5, unnumbered, p. 16.
Catalogue: qt-con-identification-of-an-h-space-with-a-laurent-polynomial-ring. -/
noncomputable def hSpaceToLaurent (R : Type*) [CommSemiring R] (ν : B → ℕ) (m : Fin P.s → ℕ) :
    P.hSpace R ν m →ₗ[R] AddMonoidAlgebra R (Fin (P.d + P.s) → ℤ) :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
    Finsupp.lmapDomain R R (fun C ↦ (P.coords C).2) ∘ₗ (P.hSpace R ν m).subtype

open Classical in
/-- `C` is a multi-curve `Ω`: `n_i = 0` on unmarked boundary curves, `2` elsewhere, `t = 0`.
See more: Przytycki–Sikora, Skein algebras of surfaces, §5, unnumbered (equation (9)), p. 17.
Catalogue: qt-con-the-multicurve. -/
def IsOmega (C : ReducedMultiCurve I S B) : Prop := P.coords C =
  (fun i : Fin (P.d + P.s) ↦
    if (i : ℕ) < P.d ∧ Disjoint (P.annulus i '' (univ ×ˢ {-1})) B then 0 else 2, 0)

/-- `D(n, t)`: the multi-curves with coordinates `(n, t)` (`D(n₀, n₁, n₂, t₀, t₁, t₂)` on `P`).
See more: Przytycki–Sikora, Skein algebras of surfaces, §6, unnumbered, p. 19.
Catalogue: qt-not-notation-d-n0-n1-n2-t0-t1-t2-for-a-pair-of-pants-multicurve. -/
def withCoords (n : Fin (P.d + P.s) → ℕ) (t : Fin (P.d + P.s) → ℤ) :
    Set (ReducedMultiCurve I S B) :=
  {C | P.coords C = (n, t)}

/-- The order `C < C'` is `orderKey C < orderKey C'`: weight `∑ n_i`, then lex `(n_b, n_{d+j}, t)`.
See more: Przytycki–Sikora, Skein algebras of surfaces, §6, unnumbered, p. 18.
Catalogue: qt-def-total-order-on-reduced-multi-curves-and-leading-term-lm. -/
noncomputable def orderKey (C : ReducedMultiCurve I S B) :
    ℕ ×ₗ (Lex (Fin B.card → ℕ) ×ₗ (Lex (Fin P.s → ℕ) ×ₗ Lex (Fin (P.d + P.s) → ℤ))) :=
  toLex (∑ i, (P.coords C).1 i, toLex (toLex fun k ↦ P.boundaryCount C (B.equivFin.symm k),
    toLex (toLex fun j ↦ (P.coords C).1 (Fin.natAdd P.d j), toLex (P.coords C).2)))

/-- `RMC△(F, B)`: triangle inequalities around every pants, `t_i = 0` where `n_i = 0`.
See more: Przytycki–Sikora, Skein algebras of surfaces, §6, unnumbered, p. 19.
Catalogue: qt-def-triangular-reduced-multi-curve. -/
def triangular : Set (ReducedMultiCurve I S B) := {C | let n k p := (P.coords C).1 (P.leg p k).1
  (∀ p, n 0 p ≤ n 1 p + n 2 p ∧ n 1 p ≤ n 0 p + n 2 p ∧ n 2 p ≤ n 0 p + n 1 p) ∧
    ∀ i, (P.coords C).1 i = 0 → (P.coords C).2 i = 0}

/-- The `R`-module freely spanned by the triangular reduced multi-curves.
See more: Przytycki–Sikora, Skein algebras of surfaces, §6, unnumbered, p. 19.
Catalogue: qt-def-triangular-reduced-multi-curve. -/
def triangularSpan (R : Type*) [Semiring R] : Submodule R (ReducedMultiCurve I S B →₀ R) :=
  Finsupp.supported R R P.triangular

end ParametrizedPantsDecomposition

open Classical in
/-- The leading term of `x = ∑ r_a a`: its terms of maximal key (`r_{a₀} a₀` if `key` injective).
See more: Przytycki–Sikora, Skein algebras of surfaces, §6, unnumbered, p. 18 (LM).
Catalogue: qt-def-total-order-on-reduced-multi-curves-and-leading-term-lm. -/
noncomputable def Finsupp.leadingTerm {α κ R : Type*} [Preorder κ] [Zero R] (key : α → κ)
    (x : α →₀ R) : α →₀ R := x.filter fun a ↦ ∀ a' ∈ x.support, key a' ≤ key a

/-- `p_{i,j,k} = A^{n'} x_j + A^{-n'} x_i x_k⁻¹`, `n' = (n_i - n_j - n_k)/2` (`n_i > n_j + n_k`).
See more: Przytycki–Sikora, Skein algebras of surfaces, p. 23 (before Lemma 28).
Catalogue: qt-def-pants-correction-factor-p-i-j-k. -/
noncomputable def DehnThurston.pantsCorrection {R ι : Type*} [CommSemiring R] [DecidableEq ι]
    (A : Rˣ) (n : ι → ℕ) (i j k : ι) : AddMonoidAlgebra R (ι → ℤ) :=
  AddMonoidAlgebra.single (Pi.single j 1) (↑(A ^ (((n i : ℤ) - n j - n k) / 2)) : R) +
    AddMonoidAlgebra.single (Pi.single i 1 - Pi.single k 1)
      (↑(A ^ (-(((n i : ℤ) - n j - n k) / 2))) : R)
