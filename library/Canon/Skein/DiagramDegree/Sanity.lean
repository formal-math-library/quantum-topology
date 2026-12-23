/-
Tests for the degree of a stated diagram.
-/
import Canon.Skein.DiagramDegree
import Canon.Skein.IncreasingState
import Canon.Skein.MullerBasis.Sanity
import Canon.Lemmas.Skein.TangleDiagram.Examples

/-!
# Tests for the degree of a stated diagram

The degree of a positively ordered stated diagram (`Skein.PositiveDiagram.degree`) is computed
for every diagram from the bands of its tangle, and on examples in the half-plane.

## Main statements

* `degree_eq`: a diagram with `n` closed curves, `m` arcs and `d` double points has the degree
  `2 d + (n + m) + 2 m + nd`, where `nd` is the number of its decreasing pairs.
* `ncard_decreasingPairs_eq_zero_iff`: a diagram has no decreasing pair exactly when its state
  is increasing.
* `connectedComponentIn_eq_of_mem_decreasingPairs`, `degree_eq_ncard_sameEdge`: the two points
  of a decreasing pair lie on one boundary edge.
* `degree_eq_zero_iff`, `degree_empty`: the empty diagram is the only one of degree `0`.
* `degree_eq_iff_isIncreasinglyStated`: the state contributes nothing to the degree exactly
  when it is increasing.
* `degree_archPair`: two arches that cross once form a diagram of degree `8 + nd`; the values
  `8` and `11` for two states, and the degree falls by one when a decreasing pair of states is
  exchanged.
* `degree_uTurn`: an arch is a diagram of degree `3` or `4`.
* `degree_stripTangle`: an arc across the bigon, whose ends lie on different boundary edges, is
  a diagram of degree `3` for all states.
* `not_exists_positiveDiagram_teardrop`, `not_exists_positiveDiagram_uTurn`: a tangle that is
  not the tangle of a diagram, and a diagram that is not positively ordered.
-/

namespace Skein.DiagramDegreeSanity

open scoped Manifold ContDiff

open Set Skein.MullerBasisSanity Skein.HalfPlaneBoundary

/-! ### Every diagram -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- An end of a positively ordered stated diagram lies over one of its boundary points. -/
theorem fst_mem_boundaryPoints (D : PositiveDiagram o) {l : ℤˣ} {p : S × ℝ}
    (hp : p ∈ D.1.1.2 l) : p.1 ∈ Prod.fst '' D.1.1.1 ∩ I.boundary S := by
  obtain ⟨n, m, c, a, σ, h, e⟩ := D.2.1
  rw [e] at hp ⊢
  obtain ⟨k, -, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
  have hrect : (endParam k.2, s) ∈ bandRect := endParam_mem_bandRect k.2 hs
  refine ⟨⟨_, Or.inr (mem_iUnion.2 ⟨k.1, _, hrect, rfl⟩), rfl⟩, ?_⟩
  have h1 := (h.1.1.2.2.2.2.1 k.1 (endParam k.2, s) hrect).2 (by simpa using endParam_mem k.2)
  rw [ModelWithCorners.boundary_of_boundaryless_right] at h1
  exact h1.1

/-- A positively ordered stated diagram has finitely many boundary points. -/
theorem finite_boundaryPoints (D : PositiveDiagram o) :
    (Prod.fst '' D.1.1.1 ∩ I.boundary S).Finite := by
  obtain ⟨n, m, c, a, σ, h, e⟩ := D.2.1
  rw [e, h.1.fst_image_inter_boundary]
  exact finite_range _

/-- A positively ordered stated diagram has finitely many decreasing pairs: they are pairs of
boundary points of the diagram. -/
theorem finite_decreasingPairs (D : PositiveDiagram o) : (D.1.decreasingPairs o).Finite := by
  refine ((finite_boundaryPoints D).prod (finite_boundaryPoints D)).subset ?_
  rintro p ⟨⟨h₁, m₁⟩, ⟨h₂, m₂⟩, -⟩
  exact ⟨fst_mem_boundaryPoints D m₁, fst_mem_boundaryPoints D m₂⟩

/-- In a decreasing pair `(x, y)` of a positively ordered stated diagram, the end with the state
`-` over `x` is higher than the end with the state `+` over `y`: the order `x > y` of the
boundary points is the order of the heights of the ends. -/
theorem exists_lt_of_mem_decreasingPairs (D : PositiveDiagram o) {p : S × S}
    (hp : p ∈ D.1.decreasingPairs o) :
    ∃ h₁ h₂ : ℝ, (p.1, h₁) ∈ D.1.1.2 (-1) ∧ (p.2, h₂) ∈ D.1.1.2 1 ∧ h₂ < h₁ := by
  obtain ⟨⟨h₁, m₁⟩, ⟨h₂, m₂⟩, hprec⟩ := hp
  obtain ⟨n, m, c, a, σ, h, e⟩ := D.2.1
  have hsub : ∀ {l : ℤˣ} {q : S × ℝ}, q ∈ D.1.1.2 l → q ∈ D.1.1.1 := by
    intro l q hq
    rw [e] at hq ⊢
    obtain ⟨k, -, s, hs, rfl⟩ := mem_bandEnds_iff.1 hq
    exact Or.inr (mem_iUnion.2 ⟨k.1, _, endParam_mem_bandRect k.2 hs, rfl⟩)
  exact ⟨h₁, h₂, m₁, m₂, D.2.2 (p.2, h₂) (hsub m₂) (p.1, h₁) (hsub m₁) hprec⟩

/-- Two boundary points of which one comes before the other lie on one boundary edge, that is,
in one connected component of the boundary: an orientation-preserving chart at the boundary
carries the boundary line, which holds the preimages of both points, into the boundary of the
surface. -/
theorem connectedComponentIn_eq_of_boundaryPrecedes {v w : S} (h : BoundaryPrecedes o v w) :
    connectedComponentIn (I.boundary S) v = connectedComponentIn (I.boundary S) w := by
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, -, rfl, rfl⟩ := h
  have hcont : Continuous fun u : ℝ => ψ (bpt u) := hψ.1.continuous.comp continuous_bpt
  have hsub : range (fun u : ℝ => ψ (bpt u)) ⊆ I.boundary S := by
    rintro _ ⟨u, rfl⟩
    exact (hψ.2.2.2 _).2 (bpt_val_zero u)
  have hx' : ψ x ∈ range fun u : ℝ => ψ (bpt u) := ⟨x.1 1, congrArg ψ (eq_bpt hx).symm⟩
  have hy' : ψ y ∈ range fun u : ℝ => ψ (bpt u) := ⟨y.1 1, congrArg ψ (eq_bpt hy).symm⟩
  exact connectedComponentIn_eq
    ((isPreconnected_range hcont).subset_connectedComponentIn hx' hsub hy')

/-- **A decreasing pair lies on one boundary edge.**  The two points of a decreasing pair of a
positively ordered stated diagram lie in the same connected component of the boundary of the
surface. -/
theorem connectedComponentIn_eq_of_mem_decreasingPairs (D : PositiveDiagram o) {p : S × S}
    (hp : p ∈ D.1.decreasingPairs o) :
    connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) p.2 :=
  (connectedComponentIn_eq_of_boundaryPrecedes hp.2.2).symm

/-- **`nd = 0` exactly for the increasing states.**  A positively ordered stated diagram has no
decreasing pair exactly when its state is increasing
(`Skein.StatedTangle.IsIncreasinglyStated`). -/
theorem ncard_decreasingPairs_eq_zero_iff (D : PositiveDiagram o) :
    (D.1.decreasingPairs o).ncard = 0 ↔ D.1.IsIncreasinglyStated o := by
  rw [ncard_eq_zero (finite_decreasingPairs D)]
  constructor
  · intro hempty l l' p hp q hq hpq
    by_contra hlt
    have hmem : (q.1, p.1) ∈ D.1.decreasingPairs o := by
      rcases Int.units_eq_one_or l with rfl | rfl <;>
        rcases Int.units_eq_one_or l' with rfl | rfl
      · exact absurd le_rfl hlt
      · exact ⟨⟨q.2, hq⟩, ⟨p.2, hp⟩, hpq⟩
      · exact absurd (by norm_num) hlt
      · exact absurd le_rfl hlt
    rw [hempty] at hmem
    exact hmem
  · intro hinc
    ext p
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨⟨h₁, m₁⟩, ⟨h₂, m₂⟩, hprec⟩
    have := hinc 1 (-1) (p.2, h₂) m₂ (p.1, h₁) m₁ hprec
    norm_num at this

/-- **The degree of a diagram from its curves.**  A positively ordered stated diagram whose
tangle has the bands `c i` (`i < n`) and `a j` (`j < m`) in diagram position, that is, a diagram
with `n` closed curves and `m` arcs, has the degree `2 d + (n + m) + 2 m + nd`, where `d` is the
number of double points of the curves (`Skein.coreDoublePoints`) and `nd` the number of
decreasing pairs: it has `n + m` components and `2 m` boundary points. -/
theorem degree_eq [T2Space S] {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → ℤˣ} (D : PositiveDiagram o)
    (h : IsDiagramPosition I (I.boundary S) c a)
    (hD : D.1.1 = (bandSystemSet c a, bandEnds a σ)) :
    D.degree = 2 * (coreDoublePoints c a).ncard + (n + m) + 2 * m +
      (D.1.decreasingPairs o).ncard := by
  have e : D.1.1.1 = bandSystemSet c a := congrArg Prod.fst hD
  unfold PositiveDiagram.degree
  rw [h.doublePoints_eq e, e, h.1.card_connectedComponents, h.ncard_boundaryPoints]

/-- **Only pairs on one boundary edge count.**  In the degree of a diagram the decreasing pairs
may be counted among the pairs of points lying in one connected component of the boundary, that
is, on one boundary edge: there are no others. -/
theorem degree_eq_ncard_sameEdge [T2Space S] {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → ℤˣ} (D : PositiveDiagram o)
    (h : IsDiagramPosition I (I.boundary S) c a)
    (hD : D.1.1 = (bandSystemSet c a, bandEnds a σ)) :
    D.degree = 2 * (coreDoublePoints c a).ncard + (n + m) + 2 * m +
      {p ∈ D.1.decreasingPairs o | connectedComponentIn (I.boundary S) p.1 =
        connectedComponentIn (I.boundary S) p.2}.ncard := by
  rw [degree_eq D h hD]
  congr 2
  exact (sep_eq_self_iff_mem_true.2
    fun _ hp => connectedComponentIn_eq_of_mem_decreasingPairs D hp).symm

/-- **Only the empty diagram has degree `0`.** -/
theorem degree_eq_zero_iff [T2Space S] (D : PositiveDiagram o) :
    D.degree = 0 ↔ D.1.1.1 = ∅ := by
  obtain ⟨n, m, c, a, σ, h, e⟩ := D.2.1
  rw [degree_eq D h e]
  have e1 : D.1.1.1 = bandSystemSet c a := congrArg Prod.fst e
  constructor
  · intro h0
    have hn : n = 0 := by omega
    have hm : m = 0 := by omega
    subst hn hm
    rw [e1, bandSystemSet, bandSet_fin_zero, arcBandSet, iUnion_of_empty, union_empty]
  · intro hempty
    have hnm : n + m = 0 := by
      rw [← h.1.card_connectedComponents, ← e1, hempty]
      have : IsEmpty (ConnectedComponents (∅ : Set (S × ℝ))) :=
        ⟨fun x => (ConnectedComponents.surjective_coe x).choose.2⟩
      exact Nat.card_of_isEmpty
    have hm : m = 0 := by omega
    have hdec : D.1.decreasingPairs o = ∅ := by
      ext p
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨⟨h₁, m₁⟩, -⟩
      have := (fst_mem_boundaryPoints D m₁).1
      rw [hempty, image_empty] at this
      exact this
    have hdp : coreDoublePoints c a = ∅ := by
      rw [← h.doublePoints_eq e1]
      ext z
      simp only [StatedTangle.doublePoints, hempty, mem_empty_iff_false, mem_ofPred_eq, iff_false]
      rintro ⟨h₁, h', h₂, -, -, hm, -⟩
      exact hm
    rw [hdec, hdp, hnm, hm]
    simp

/-- **The empty diagram** is a positively ordered stated diagram, of degree `0`. -/
theorem degree_empty [T2Space S] (o : Manifold.Orientation I S) :
    ∃ D : PositiveDiagram o, D.1 = StatedTangle.empty I (I.boundary S) ℤˣ ∧ D.degree = 0 :=
  ⟨⟨_, isInDiagramPosition_empty, isPositivelyOrdered_empty o⟩, rfl,
    (degree_eq_zero_iff _).2 rfl⟩

/-- **The degree is least exactly for the increasing states.**  A positively ordered stated
diagram with `n` closed curves, `m` arcs and `d` double points has the degree
`2 d + (n + m) + 2 m`, without a contribution of its state, exactly when its state is
increasing (`Skein.StatedTangle.IsIncreasinglyStated`): then it has no decreasing pair. -/
theorem degree_eq_iff_isIncreasinglyStated [T2Space S] {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → ℤˣ} (D : PositiveDiagram o)
    (h : IsDiagramPosition I (I.boundary S) c a)
    (hD : D.1.1 = (bandSystemSet c a, bandEnds a σ)) :
    D.degree = 2 * (coreDoublePoints c a).ncard + (n + m) + 2 * m ↔
      D.1.IsIncreasinglyStated o := by
  rw [degree_eq D h hD, ← ncard_decreasingPairs_eq_zero_iff]
  omega

end General

/-! ### Two crossing arches -/

section ArchPair

open ArchPair

/-- **The degree of two crossing arches.**  The two crossing arches of the half-plane, with any
states `σ` on their four ends, form a positively ordered stated diagram.  It has one double
point, two components and four boundary points, so its degree is `2 + 2 + 4 = 8` plus the number
of decreasing pairs: the pairs of ends with the state `-` on the first and the state `+` on the
second, where the first end comes later along the boundary, that is, has the smaller second
coordinate (`Skein.ArchPair.endRank`). -/
theorem degree_archPair (σ : Fin 2 → Bool → ℤˣ) :
    ∃ D : PositiveDiagram halfPlaneOrientation, D.1 = tangle σ ∧
      D.degree = 8 + (Finset.univ.filter fun q : (Fin 2 × Bool) × (Fin 2 × Bool) =>
        σ q.1.1 q.1.2 = -1 ∧ σ q.2.1 q.2.2 = 1 ∧ endRank q.1 < endRank q.2).card := by
  refine ⟨⟨tangle σ, isInDiagramPosition_tangle σ, isPositivelyOrdered_tangle σ⟩, rfl, ?_⟩
  unfold PositiveDiagram.degree StatedTangle.decreasingPairs
  rw [doublePoints_tangle, card_connectedComponents_tangle, ncard_boundaryPoints_tangle,
    ncard_endPairs, ncard_singleton]

/-- **Value.**  With the state `+` on all four ends the two crossing arches form a positively
ordered stated diagram of degree `2 · 1 + 2 + 4 + 0 = 8`. -/
theorem degree_archPair_plus :
    ∃ D : PositiveDiagram halfPlaneOrientation, D.1 = tangle (fun _ _ => 1) ∧ D.degree = 8 := by
  obtain ⟨D, hD, hdeg⟩ := degree_archPair fun _ _ => 1
  refine ⟨D, hD, ?_⟩
  rw [hdeg]
  decide

/-- **Value.**  With the state `-` on the highest end, the one over `(0, 0)`, which is the last
one along the boundary, and the state `+` on the three others, the two crossing arches have
three decreasing pairs and the degree `2 · 1 + 2 + 4 + 3 = 11`. -/
theorem degree_archPair_minus :
    ∃ D : PositiveDiagram halfPlaneOrientation,
      D.1 = tangle (fun j b => if j = 0 ∧ b = false then -1 else 1) ∧ D.degree = 11 := by
  obtain ⟨D, hD, hdeg⟩ := degree_archPair fun j b => if j = 0 ∧ b = false then -1 else 1
  refine ⟨D, hD, ?_⟩
  rw [hdeg]
  decide

/-- **Value.**  With the state `-` on the lowest end, the one over `(0, 5 / 4)`, which is the
first one along the boundary, and the state `+` on the three others, the state is increasing
and the degree of the two crossing arches is `8` again. -/
theorem degree_archPair_increasing :
    ∃ D : PositiveDiagram halfPlaneOrientation,
      D.1 = tangle (fun j b => if j = 1 ∧ b = true then -1 else 1) ∧ D.degree = 8 := by
  obtain ⟨D, hD, hdeg⟩ := degree_archPair fun j b => if j = 1 ∧ b = true then -1 else 1
  refine ⟨D, hD, ?_⟩
  rw [hdeg]
  decide

/-- **Exchanging the states of a decreasing pair lowers the degree.**  When the highest end of
the two crossing arches has the state `-` and the next one the state `+`, the two form a
decreasing pair; with these two states exchanged the diagram has one decreasing pair less, and
its degree is smaller by one.  This is how the degree decreases along the rewriting rule that
exchanges two neighbouring states. -/
theorem degree_archPair_exchange :
    ∃ D D' : PositiveDiagram halfPlaneOrientation,
      D.1 = tangle (fun j b => if j = 0 ∧ b = false then -1 else 1) ∧
      D'.1 = tangle (fun j b => if j = 1 ∧ b = false then -1 else 1) ∧
      D'.degree + 1 = D.degree := by
  obtain ⟨D, hD, hdeg⟩ := degree_archPair fun j b => if j = 0 ∧ b = false then -1 else 1
  obtain ⟨D', hD', hdeg'⟩ := degree_archPair fun j b => if j = 1 ∧ b = false then -1 else 1
  refine ⟨D, D', hD, hD', ?_⟩
  rw [hdeg, hdeg']
  decide

end ArchPair

/-! ### The U-turn -/

section UTurn

variable {h₀ h₁ : ℝ}

/-- The U-turn has a decreasing pair only when its higher end, the one over `(0, 0)`, has the
state `-` and its lower end, the one over `(0, 1)`, has the state `+`; the pair is then
`((0, 0), (0, 1))`. -/
theorem decreasingPairs_uTurn (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : ℤˣ) :
    (uTurnTangle h₀ h₁ hh ε₀ ε₁).decreasingPairs halfPlaneOrientation =
      if ε₀ = -1 ∧ ε₁ = 1 then {(bpt 0, bpt 1)} else ∅ := by
  have hsub : ∀ p ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).decreasingPairs halfPlaneOrientation,
      (ε₀ = -1 ∧ ε₁ = 1) ∧ p = (bpt 0, bpt 1) := by
    rintro ⟨x, y⟩ ⟨⟨h₁', m₁⟩, ⟨h₂', m₂⟩, hprec⟩
    obtain ⟨hy0, hx0, hlt⟩ := (boundaryPrecedes_halfPlane_iff _ _).1 hprec
    have ex := eq_or_eq_of_mem_uTurnTangle_ends hh ε₀ ε₁ m₁
    have ey := eq_or_eq_of_mem_uTurnTangle_ends hh ε₀ ε₁ m₂
    simp only at ex ey hlt hx0 hy0
    rcases ex with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases ey with ⟨e3, e4⟩ | ⟨e3, e4⟩
    · rw [e2, e4] at hlt
      exact absurd hlt (lt_irrefl _)
    · refine ⟨⟨e1, e3⟩, Prod.ext ?_ ?_⟩
      · rw [eq_bpt hx0, e2]
      · rw [eq_bpt hy0, e4]
    · rw [e2, e4] at hlt
      exact absurd hlt (by norm_num)
    · rw [e2, e4] at hlt
      exact absurd hlt (lt_irrefl _)
  split_ifs with hε
  · refine Subset.antisymm (fun p hp => (hsub p hp).2) ?_
    obtain ⟨rfl, rfl⟩ := hε
    rintro p rfl
    exact ⟨⟨h₀, bpt_zero_mem_uTurnTangle_ends hh (-1) 1⟩,
      ⟨h₁, bpt_one_mem_uTurnTangle_ends hh (-1) 1⟩, boundaryPrecedes_bpt zero_lt_one⟩
  · exact eq_empty_of_forall_notMem fun p hp => hε (hsub p hp).1

/-- **The degree of a U-turn.**  The U-turn of the half-plane whose end over `(0, 0)` is the
higher one is a positively ordered stated diagram without double points, with one component
and two boundary points: its degree is `0 + 1 + 2 + 1 = 4` when the higher end has the state
`-` and the lower end the state `+`, and `3` for the three other states. -/
theorem degree_uTurn (hh : 1 < |h₀ - h₁|) (hlt : h₁ < h₀) (ε₀ ε₁ : ℤˣ) :
    ∃ D : PositiveDiagram halfPlaneOrientation, D.1 = uTurnTangle h₀ h₁ hh ε₀ ε₁ ∧
      D.degree = if ε₀ = -1 ∧ ε₁ = 1 then 4 else 3 := by
  let D : PositiveDiagram halfPlaneOrientation := ⟨uTurnTangle h₀ h₁ hh ε₀ ε₁,
    isInDiagramPosition_uTurn hh ε₀ ε₁, (isPositivelyOrdered_uTurn_iff h₀ h₁ hh ε₀ ε₁).2 hlt⟩
  have hD : D.1 = uTurnTangle h₀ h₁ hh ε₀ ε₁ := rfl
  refine ⟨D, hD, ?_⟩
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  rw [degree_eq D (isDiagramPosition_uTurn hh) rfl, coreDoublePoints_uTurn, hD,
    decreasingPairs_uTurn]
  split_ifs <;> simp

/-- **A diagram that is not positively ordered.**  The U-turn whose end over `(0, 0)` is the
lower one stands in diagram position, but its ends are in the negative order: it is the tangle
of no positively ordered stated diagram. -/
theorem not_exists_positiveDiagram_uTurn (hh : 1 < |h₀ - h₁|) (hlt : h₀ < h₁) (ε₀ ε₁ : ℤˣ) :
    (uTurnTangle h₀ h₁ hh ε₀ ε₁).IsInDiagramPosition ∧
      ¬ ∃ D : PositiveDiagram halfPlaneOrientation, D.1 = uTurnTangle h₀ h₁ hh ε₀ ε₁ := by
  refine ⟨isInDiagramPosition_uTurn hh ε₀ ε₁, ?_⟩
  rintro ⟨D, hD⟩
  have := D.2.2
  rw [hD, isPositivelyOrdered_uTurn_iff] at this
  exact absurd this (not_lt.2 hlt.le)

end UTurn

/-! ### The arc across the strip -/

section Strip

open Skein.StripBoundary

variable {h₀ h₁ r : ℝ}

/-- The arc across the strip `[0, 1] × ℝ` has no decreasing pair, for every orientation of the
strip, all heights of its ends and all states: its two ends lie on different boundary edges. -/
theorem decreasingPairs_stripTangle
    (o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) (hr : 0 < r)
    (ε₀ ε₁ : ℤˣ) : (stripTangle h₀ h₁ r hr ε₀ ε₁).decreasingPairs o = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro ⟨x, y⟩ ⟨⟨k₁, m₁⟩, ⟨k₂, m₂⟩, ψ, hψ, u, huD, v, hvD, hu, hv, hvu, hpu, hqv⟩
  simp only at m₁ m₂ hpu hqv
  have hx := ((mem_stripTangle_ends hr ε₀ ε₁ _ _).1 m₁).1
  have hy := ((mem_stripTangle_ends hr ε₀ ε₁ _ _).1 m₂).1
  have h1 := fst_eq_of_boundary_iff hψ.1.continuous hψ.2.2.2 hu hv
  rw [hpu, hqv] at h1
  have h2 : ψ u = ψ v := by
    rw [hpu, hqv]
    exact Prod.ext (Subtype.ext h1) (hy.trans hx.symm)
  rw [hψ.2.2.1 huD hvD h2] at hvu
  exact absurd hvu (lt_irrefl _)

/-- **Two boundary edges.**  The arc across the bigon, the strip `[0, 1] × ℝ`, is a positively
ordered stated diagram for all heights and all states of its two ends.  The ends lie on
different boundary edges, so they form no decreasing pair, also when one of them has the state
`-` and the other one the state `+`, and the degree is `0 + 1 + 2 + 0 = 3`. -/
theorem degree_stripTangle (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    ∃ D : PositiveDiagram Bigon.orientation, D.1 = stripTangle h₀ h₁ r hr ε₀ ε₁ ∧
      D.degree = 3 := by
  let D : PositiveDiagram Bigon.orientation := ⟨stripTangle h₀ h₁ r hr ε₀ ε₁,
    isInDiagramPosition_stripTangle hr ε₀ ε₁, isPositivelyOrdered_strip _ h₀ h₁ r hr ε₀ ε₁⟩
  have hD : D.1 = stripTangle h₀ h₁ r hr ε₀ ε₁ := rfl
  refine ⟨D, hD, ?_⟩
  rw [degree_eq D (isDiagramPosition_stripPath hr) rfl, coreDoublePoints_stripPath, hD,
    decreasingPairs_stripTangle]
  simp

end Strip

/-! ### The teardrop -/

section Teardrop

/-- **A tangle that is not the tangle of a diagram.**  The teardrop tangle of the half-plane
leaves the boundary point `(0, 0)` and comes back to it at another height: its projection has a
double point on the boundary, so it does not stand in diagram position, and it is the tangle of
no positively ordered stated diagram. -/
theorem not_exists_positiveDiagram_teardrop (ε₀ ε₁ : ℤˣ) :
    ¬ ∃ D : PositiveDiagram halfPlaneOrientation, D.1 = teardropTangle ε₀ ε₁ := by
  rintro ⟨D, hD⟩
  have := D.2.1
  rw [hD] at this
  exact not_isInDiagramPosition_teardrop ε₀ ε₁ this

end Teardrop

end Skein.DiagramDegreeSanity
