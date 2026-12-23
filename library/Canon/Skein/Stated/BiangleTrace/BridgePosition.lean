import Canon.Skein.Stated.BiangleTrace

noncomputable section

open Set unitInterval
open scoped Manifold

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

namespace ArcMarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)} {eL eR : S.Edge}

variable (S o eL eR) in
/-- The sweep of the biangle: an injective chart `(σ, pos)` of the bigon into `[0,1]²`, `σ⁻¹(0) =
e_l`, `σ⁻¹(1) = e_r`, with `(σ, pos, height)` orientation-preserving for `o`: some smooth oriented
cube chart of `o` (the half-size restriction of `T`, a member of `SkeinCube.orientedCharts o`) is,
up to a positive rescaling, the inverse of `(σ, pos)` times the height.
See more: bonahon-wong-quantum-traces, p. 18, prose (proof of Lemma 15).
Catalogue: qt-def-bridge-position. -/
structure BiangleSweep where
  isBigon : (S.IsPuncturedPolygon 2 0 ∧ eL ≠ eR)
  /-- The sweep coordinate. -/
  sweep : C(F, I)
  /-- The coordinate along the level lines. -/
  pos : C(F, I)
  injective : Function.Injective fun x => (sweep x, pos x)
  sweep_eq_zero : ∀ x, sweep x = 0 ↔ x ∈ range (S.edge eL)
  sweep_eq_one : ∀ x, sweep x = 1 ↔ x ∈ range (S.edge eR)
  oriented : ∃ (T : C(SkeinCube, F × Icc (-1 : ℝ) 1)) (c₁ c₂ r : ℝ), 0 < r ∧
    T.comp SkeinCube.halfBall ∈ SkeinCube.orientedCharts o ∧
    ∀ p : SkeinCube, ((T p).2 : ℝ) = p.1.2.2 ∧
      (sweep (T p).1 : ℝ) = c₁ + r * p.1.1 ∧ (pos (T p).1 : ℝ) = c₂ + r * p.1.2.1

/-- Bridge position: crossing-free (the core projects injectively), every level line meets the core
finitely often, finitely many local extrema of `σ`, at distinct values of `σ`.
See more: bonahon-wong-quantum-traces, p. 18, prose (proof of Lemma 15).
Catalogue: qt-def-bridge-position. -/
def Tangle.IsBridgePosition (L : S.Tangle) (Φ : S.BiangleSweep o eL eR) : Prop :=
  InjOn Prod.fst L.coreSet ∧ (∀ t, (L.coreSet ∩ {p | Φ.sweep p.1 = t}).Finite) ∧
    (L.sweepExtrema Φ.sweep true ∪ L.sweepExtrema Φ.sweep false).Finite ∧
    InjOn (fun p => Φ.sweep p.1) (L.sweepExtrema Φ.sweep true ∪ L.sweepExtrema Φ.sweep false)

/-- A subdivision `0 = t₀ < ⋯ < tₙ = 1` into biangles `Bᵢ = σ⁻¹[tᵢ₋₁, tᵢ]`, no extremum on a cut,
at most one in each `Bᵢ`.
See more: bonahon-wong-quantum-traces, p. 18, prose (proof of Lemma 15).
Catalogue: qt-def-bridge-position. -/
def Tangle.IsBridgeSubdivision (L : S.Tangle) (Φ : S.BiangleSweep o eL eR) {n : ℕ}
    (t : Fin (n + 1) → I) : Prop :=
  StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧ ∀ i : Fin n,
    ((L.sweepExtrema Φ.sweep true ∪ L.sweepExtrema Φ.sweep false) ∩
      {p | t i.castSucc ≤ Φ.sweep p.1 ∧ Φ.sweep p.1 ≤ t i.succ}).Subsingleton ∧
    ∀ p ∈ L.sweepExtrema Φ.sweep true ∪ L.sweepExtrema Φ.sweep false, Φ.sweep p.1 ≠ t i.succ

/-- The Snake Move cancelling a maximum `p` and a minimum `q` of `L` (the inverse move swaps
`L, L'`): isotopic, both in bridge position, equal off a connected `U ∋ p, q` holding no other
extremum; the extrema of `L'` are the others. `maxAbove`: the type, `pos q < pos p`.
See more: bonahon-wong-quantum-traces, p. 19-20, prose (Figure 8).
Catalogue: qt-def-snake-move-on-bridge-position-diagrams. -/
def Tangle.IsSnakeMove (Φ : S.BiangleSweep o eL eR) (L L' : S.Tangle) (maxAbove : Bool) :
    Prop :=
  L.IsBridgePosition Φ ∧ L'.IsBridgePosition Φ ∧ L.Isotopic L' ∧ ∃ (p q : F × Icc (-1 : ℝ) 1)
    (U : Set F), p ∈ L.sweepExtrema Φ.sweep true ∧ q ∈ L.sweepExtrema Φ.sweep false ∧
    L'.sweepExtrema Φ.sweep true = L.sweepExtrema Φ.sweep true \ {p} ∧
    L'.sweepExtrema Φ.sweep false = L.sweepExtrema Φ.sweep false \ {q} ∧ IsConnected U ∧ p.1 ∈ U ∧
    q.1 ∈ U ∧ L.coreSet \ Prod.fst ⁻¹' U = L'.coreSet \ Prod.fst ⁻¹' U ∧
    (∀ r ∈ L.sweepExtrema Φ.sweep true ∪ L.sweepExtrema Φ.sweep false, r.1 ∈ U → r = p ∨ r = q) ∧
    (Φ.pos q.1 < Φ.pos p.1 ↔ maxAbove = true)

/-- The Time Switch Move of type `(maxP, maxQ)`: extrema `p, q` of `L` (maxima iff `maxP`, `maxQ`),
`σ p < σ q`, become `p', q'` of `L'` of the same kinds with `σ q' < σ p'`, no other extremum at a
time between; both in bridge position, equal (with the same extrema) off a connected `U`, and
related by an isotopy supported over `U` carrying `p` to `p'` and `q` to `q'`; the two extrema sit
at distinct positions along the level lines and keep their order in `pos`.
See more: bonahon-wong-quantum-traces, p. 19-20, prose (Figures 9, 10).
Catalogue: qt-def-time-switch-move-on-bridge-position-diagrams. -/
def Tangle.IsTimeSwitchMove (Φ : S.BiangleSweep o eL eR) (L L' : S.Tangle) (maxP maxQ : Bool) :
    Prop :=
  L.IsBridgePosition Φ ∧ L'.IsBridgePosition Φ ∧ ∃ (p q p' q' : F × Icc (-1 : ℝ) 1)
    (U : Set F), p ∈ L.sweepExtrema Φ.sweep maxP ∧ q ∈ L.sweepExtrema Φ.sweep maxQ ∧
    p' ∈ L'.sweepExtrema Φ.sweep maxP ∧ q' ∈ L'.sweepExtrema Φ.sweep maxQ ∧
    Φ.sweep p.1 < Φ.sweep q.1 ∧ Φ.sweep q'.1 < Φ.sweep p'.1 ∧ IsConnected U ∧ p.1 ∈ U ∧
    q.1 ∈ U ∧ p'.1 ∈ U ∧ q'.1 ∈ U ∧
    L.coreSet \ Prod.fst ⁻¹' U = L'.coreSet \ Prod.fst ⁻¹' U ∧
    (∀ b, L.sweepExtrema Φ.sweep b \ Prod.fst ⁻¹' U = L'.sweepExtrema Φ.sweep b \ Prod.fst ⁻¹' U) ∧
    (∀ b, ∀ r ∈ L.sweepExtrema Φ.sweep b, r.1 ∈ U → r = p ∨ r = q) ∧
    (∀ b, ∀ r ∈ L'.sweepExtrema Φ.sweep b, r.1 ∈ U → r = p' ∨ r = q') ∧
    (∀ b, ∀ r ∈ L.sweepExtrema Φ.sweep b ∪ L'.sweepExtrema Φ.sweep b, r.1 ∉ U →
      Φ.sweep r.1 < min (Φ.sweep p.1) (Φ.sweep q'.1) ∨
        max (Φ.sweep q.1) (Φ.sweep p'.1) < Φ.sweep r.1) ∧
    Φ.pos p.1 ≠ Φ.pos q.1 ∧ Φ.pos p'.1 ≠ Φ.pos q'.1 ∧
    (Φ.pos p.1 < Φ.pos q.1 ↔ Φ.pos p'.1 < Φ.pos q'.1) ∧
    ∃ φ, L.IsIsotopy L' φ ∧ (∀ x, x.1 ∉ U → φ x = x) ∧ φ p = p' ∧ φ q = q'

variable {F₁ F₂ : Type*} [TopologicalSpace F₁] [ChartedSpace H F₁] [TopologicalSpace F₂]
  [ChartedSpace H F₂] {S₁ : ArcMarkedSurface 𝓝 F₁} {S₂ : ArcMarkedSurface 𝓝 F₂}

/-- Bridge position of a diagram with crossings: every level line meets the core finitely often,
the local extrema of `σ` and the crossings are finitely many, no extremum is at a crossing, exactly
two core points lie over each crossing, and distinct events (extrema, crossings) lie at distinct
values of `σ`. With no crossing this is `IsBridgePosition`.
See more: bonahon-wong-quantum-traces, §4, p. 21, unnumbered.
See more: bonahon-wong-quantum-traces, p. 18, prose (proof of Lemma 15).
Catalogue: qt-def-extension-of-the-biangle-trace-to-stated-skeins-with-crossin. -/
def Tangle.IsBridgeDiagram (L : S.Tangle) (Φ : S.BiangleSweep o eL eR) : Prop :=
  let X := L.sweepExtrema Φ.sweep true ∪ L.sweepExtrema Φ.sweep false
  (∀ t, (L.coreSet ∩ {p | Φ.sweep p.1 = t}).Finite) ∧ (X ∪ L.coreCrossings).Finite ∧
    Disjoint X L.coreCrossings ∧
    (∀ p ∈ L.coreCrossings, (L.coreSet ∩ Prod.fst ⁻¹' {p.1}).ncard = 2) ∧
    ∀ p ∈ X ∪ L.coreCrossings, ∀ p' ∈ X ∪ L.coreCrossings, Φ.sweep p.1 = Φ.sweep p'.1 →
      p.1 = p'.1

/-- A presentation of `[K, s]` in bridge position for the state sum (1): a subdivision `time`, the
core points `cut i` on each cut listed by `pos`, each slab a letter of `word` read through the
components of the core in it, the states `left`, `right` of `cut 0`, `cut n` (on `e_l`, `e_r`),
whose heights increase with `pos` (BW §3.5). A crossing lies inside a slab holding no other event,
whose letter is a crossing of the strands `j`, `j + 1` (they swap), the one from `j` over iff it
is the higher one over the crossing. Every band, of an arc or of a closed component, is vertical
and points up (BW §3.5's vertical framing), so a twisted band is read through a crossing letter.
See more: bonahon-wong-quantum-traces, p. 19, prose, formula (1).
See more: bonahon-wong-quantum-traces, §4, p. 21, unnumbered.
Catalogue: qt-def-state-sum-definition-of-tr-b-on-crossing-free-skeins,
qt-def-extension-of-the-biangle-trace-to-stated-skeins-with-crossin. -/
structure StatedTangle.BridgePresentation (L : S.StatedTangle) (Φ : S.BiangleSweep o eL eR) where
  /-- The slabs. -/
  word : List Kauffman.BiangleSlab
  /-- The cut times. -/
  time : Fin (word.length + 1) → I
  /-- The core points on each cut. -/
  cut : Fin (word.length + 1) → List (F × Icc (-1 : ℝ) 1)
  /-- The states on `e_l`. -/
  left : List ℤˣ
  /-- The states on `e_r`. -/
  right : List ℤˣ
  bridge : L.IsBridgeDiagram Φ
  vertical_arc : ∀ a t, (∀ s, (L.arc a (s, t, ½)).1 = (L.arc a (½, t, ½)).1) ∧
    StrictMono fun s => ((L.arc a (s, t, ½)).2 : ℝ)
  vertical_link : ∀ k θ, (∀ s, (L.link.toFun k (θ, s, ½)).1 = (L.link.toFun k (θ, ½, ½)).1) ∧
    StrictMono fun s => ((L.link.toFun k (θ, s, ½)).2 : ℝ)
  subdivision : L.IsBridgeSubdivision Φ time
  crossing : ∀ p ∈ L.coreCrossings, ∃ i : Fin word.length,
    time i.castSucc < Φ.sweep p.1 ∧ Φ.sweep p.1 < time i.succ ∧
    (∃ j over, word.get i = .crossing j over) ∧
    ∀ r ∈ L.sweepExtrema Φ.sweep true ∪ L.sweepExtrema Φ.sweep false ∪ L.coreCrossings,
      time i.castSucc ≤ Φ.sweep r.1 → Φ.sweep r.1 ≤ time i.succ → r.1 = p.1
  cut_eq : ∀ i, {p | p ∈ cut i} = L.coreSet ∩ {p | Φ.sweep p.1 = time i}
  sorted : ∀ i, (cut i).Pairwise fun p p' => Φ.pos p.1 < Φ.pos p'.1
  slab : ∀ i : Fin word.length, let c := cut i.castSucc; let c' := cut i.succ
    let J := fun p p' => p' ∈ connectedComponentIn
      (L.coreSet ∩ {z | time i.castSucc ≤ Φ.sweep z.1 ∧ Φ.sweep z.1 ≤ time i.succ}) p
    (word.get i = .strands ∧ c.Forall₂ J c') ∨ (∃ j p p', J p p' ∧
      ((word.get i = .cap j ∧ c.drop j = p :: p' :: c.drop (j + 2) ∧
        (c.take j ++ c.drop (j + 2)).Forall₂ J c') ∨
      (word.get i = .cup j ∧ c'.drop j = p :: p' :: c'.drop (j + 2) ∧
        c.Forall₂ J (c'.take j ++ c'.drop (j + 2))))) ∨
    ∃ j over p p' q q', word.get i = .crossing j over ∧ c.drop j = p :: p' :: c.drop (j + 2) ∧
      c'.drop j = q :: q' :: c'.drop (j + 2) ∧ J p q' ∧ J p' q ∧
      (c.take j ++ c.drop (j + 2)).Forall₂ J (c'.take j ++ c'.drop (j + 2)) ∧
      ∃ z z', J p z ∧ J p' z' ∧ z.1 = z'.1 ∧ ((z'.2 : ℝ) < z.2 ↔ over = true)
  left_eq : (cut 0).Forall₂ L.HasState left
  right_eq : (cut (Fin.last _)).Forall₂ L.HasState right
  height_left : (cut 0).Pairwise fun p p' => (p.2 : ℝ) < p'.2
  height_right : (cut (Fin.last _)).Pairwise fun p p' => (p.2 : ℝ) < p'.2

/-- `Tr_B([K, s])` through a presentation: the state sum (1) of its word, each crossing resolved
by the Kauffman relation.
See more: bonahon-wong-quantum-traces, p. 19, prose, formula (1).
See more: bonahon-wong-quantum-traces, §4, p. 21, unnumbered.
Catalogue: qt-def-state-sum-definition-of-tr-b-on-crossing-free-skeins,
qt-def-extension-of-the-biangle-trace-to-stated-skeins-with-crossin. -/
def StatedTangle.BridgePresentation.trace {L : S.StatedTangle} {Φ : S.BiangleSweep o eL eR}
    (D : L.BridgePresentation Φ) {R : Type*} [CommRing R] (P : Kauffman.BiangleTraceParameters R) :
    R :=
  Kauffman.biangleStateSum P D.word D.left D.right

end ArcMarkedSurface
