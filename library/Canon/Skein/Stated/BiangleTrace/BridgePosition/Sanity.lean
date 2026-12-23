import Canon.Skein.Stated.BiangleTrace.BridgePosition
import Canon.Skein.Stated.BiangleTrace.Sanity

noncomputable section

open Set unitInterval ArcMarkedSurface Kauffman
open scoped Manifold

namespace BiangleTraceSanity

variable {R : Type*} [CommRing R] (P : BiangleTraceParameters R)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} {eL eR : S.Edge}

/-- Degenerate case: the empty tangle is in bridge position for every sweep.
Catalogue: qt-def-bridge-position. -/
theorem isBridgePosition_emptyStated [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    (Φ : S.BiangleSweep o eL eR) :
    (emptyStated S).IsBridgePosition Φ :=
  ⟨by simp [coreSet_emptyStated], fun t => by simp [coreSet_emptyStated],
    by simp [sweepExtrema_emptyStated], by simp [sweepExtrema_emptyStated]⟩

/-- Non-instance: a tangle whose diagram has a crossing (two core points over one point of `F`) is
not in bridge position.
Catalogue: qt-def-bridge-position. -/
theorem not_isBridgePosition_of_crossing [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    (Φ : S.BiangleSweep o eL eR) (L : S.Tangle)
    {p p' : F × Icc (-1 : ℝ) 1} (hp : p ∈ L.coreSet) (hp' : p' ∈ L.coreSet) (hne : p ≠ p')
    (h : p.1 = p'.1) : ¬ L.IsBridgePosition Φ := fun hL => hne (hL.1 hp hp' h)

/-- Non-instance: the single slab `0 < 1` is not a bridge subdivision of a tangle with two
distinct extrema (a slab holds at most one).
Catalogue: qt-def-bridge-position. -/
theorem not_isBridgeSubdivision_of_two_extrema [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    (Φ : S.BiangleSweep o eL eR) (L : S.Tangle)
    {p q : F × Icc (-1 : ℝ) 1}
    (hp : p ∈ L.sweepExtrema Φ.sweep true ∪ L.sweepExtrema Φ.sweep false)
    (hq : q ∈ L.sweepExtrema Φ.sweep true ∪ L.sweepExtrema Φ.sweep false) (hpq : p ≠ q) :
    ¬ L.IsBridgeSubdivision Φ (n := 1) ![0, 1] := by
  rintro ⟨-, -, -, h⟩
  refine hpq ((h 0).1 ⟨hp, ?_, ?_⟩ ⟨hq, ?_, ?_⟩) <;>
    simp [unitInterval.le_one']

/-- Degenerate case: the empty skein has a bridge presentation (one slab of no strands), and its
state sum is `1`.
Catalogue: qt-def-state-sum-definition-of-tr-b-on-crossing-free-skeins. -/
theorem exists_bridgePresentation_empty [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    (Φ : S.BiangleSweep o eL eR) :
    ∃ D : (emptyStated S).BridgePresentation Φ, D.trace P = 1 := by
  refine ⟨{
    word := [BiangleSlab.strands]
    time := ![0, 1]
    cut := fun _ => []
    left := []
    right := []
    bridge := ?_
    vertical_arc := fun a => a.elim
    vertical_link := fun k => Empty.elim k
    subdivision := ?_
    crossing := by simp [coreCrossings_emptyStated]
    cut_eq := ?_
    sorted := fun _ => List.Pairwise.nil
    slab := ?_
    left_eq := List.Forall₂.nil
    right_eq := List.Forall₂.nil
    height_left := List.Pairwise.nil
    height_right := List.Pairwise.nil }, ?_⟩
  · exact ⟨fun t => by simp [coreSet_emptyStated], by
      simp [sweepExtrema_emptyStated, coreCrossings_emptyStated], by
      simp [coreCrossings_emptyStated], by simp [coreCrossings_emptyStated], by
      simp [sweepExtrema_emptyStated, coreCrossings_emptyStated]⟩
  · refine ⟨?_, rfl, rfl, fun i => by simp [sweepExtrema_emptyStated]⟩
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    exact Subtype.coe_lt_coe.mp (by norm_num)
  · intro i
    simp [coreSet_emptyStated]
  · intro i c c' J
    exact Or.inl ⟨by fin_cases i; rfl, List.Forall₂.nil⟩
  · simp [StatedTangle.BridgePresentation.trace, biangleStateSum, BiangleSlab.transfer]

/-- Non-instance: no diagram is a Snake Move of itself (a Snake cancels two extrema).
Catalogue: qt-def-snake-move-on-bridge-position-diagrams. -/
theorem not_isSnakeMove_self [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    (Φ : S.BiangleSweep o eL eR) (L : S.Tangle) (b : Bool) :
    ¬ L.IsSnakeMove Φ L b := by
  rintro ⟨-, -, -, p, q, U, hp, -, hmax, -⟩
  rw [hmax] at hp
  exact hp.2 (mem_singleton p)

/-- A cancelling Snake Move from `L` to `L'` is not followed by one back: the inverse creates.
Catalogue: qt-def-snake-move-on-bridge-position-diagrams. -/
theorem not_isSnakeMove_of_isSnakeMove [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    (Φ : S.BiangleSweep o eL eR) (L L' : S.Tangle) (b b' : Bool)
    (h : L.IsSnakeMove Φ L' b) : ¬ L'.IsSnakeMove Φ L b' := by
  rintro ⟨-, -, -, p', q', U', -, -, hmax', -⟩
  obtain ⟨-, -, -, p, q, U, hp, -, hmax, -⟩ := h
  have h1 : p ∈ L'.sweepExtrema Φ.sweep true \ {p'} := by rw [← hmax']; exact hp
  have h2 := h1.1
  rw [hmax] at h2
  exact h2.2 (mem_singleton p)

/-- The inverse of a Time Switch Move of type `(a, b)` is one of type `(b, a)` (given that the
inverse of an isotopy from `L` to `L'` is one from `L'` to `L`).
Catalogue: qt-def-time-switch-move-on-bridge-position-diagrams. -/
theorem isTimeSwitchMove_symm [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    (Φ : S.BiangleSweep o eL eR) (L L' : S.Tangle) (a b : Bool)
    (h : L.IsTimeSwitchMove Φ L' a b)
    (hinv : ∀ φ, L.IsIsotopy L' φ → ∃ ψ, L'.IsIsotopy L ψ ∧ ∀ x, ψ (φ x) = x) :
    L'.IsTimeSwitchMove Φ L b a := by
  obtain ⟨hL, hL', p, q, p', q', U, hp, hq, hp', hq', hpq, hqp', hU, hpU, hqU, hp'U, hq'U,
    hcore, hext, hin, hin', hbtw, hne, hne', hpos, φ, hφ, hφU, hφp, hφq⟩ := h
  obtain ⟨ψ, hψ, hψφ⟩ := hinv φ hφ
  refine ⟨hL', hL, q', p', q, p, U, hq', hp', hq, hp, hqp', hpq, hU, hq'U, hp'U, hqU, hpU,
    hcore.symm, fun c => (hext c).symm, fun c r hr hrU => (hin' c r hr hrU).symm,
    fun c r hr hrU => (hin c r hr hrU).symm, fun c r hr hrU => ?_, hne'.symm, hne.symm, ?_,
    ψ, hψ, fun x hx => ?_, by rw [← hφq, hψφ], by rw [← hφp, hψφ]⟩
  · rw [min_comm, max_comm]
    exact hbtw c r hr.symm hrU
  · constructor
    · intro h'
      exact (hne.lt_or_gt.resolve_left fun h'' => lt_asymm h' (hpos.1 h''))
    · intro h'
      exact (hne'.lt_or_gt.resolve_left fun h'' => lt_asymm h' (hpos.2 h''))
  · conv_lhs => rw [← hφU x hx]
    exact hψφ x

/-- Non-instance: no tangle is a Time Switch Move of itself, of any type: the move switches the
times of two different extrema.
Catalogue: qt-def-time-switch-move-on-bridge-position-diagrams. -/
theorem not_isTimeSwitchMove_self [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    (Φ : S.BiangleSweep o eL eR) (L : S.Tangle) (a b : Bool) :
    ¬ L.IsTimeSwitchMove Φ L a b := by
  rintro ⟨-, -, p, q, p', q', U, -, -, hp', hq', hpq, hqp', -, -, -, hp'U, hq'U, -, -, hin, -, -,
    hne, -, hpos, -⟩
  rcases hin a p' hp' hp'U with rfl | rfl <;> rcases hin b q' hq' hq'U with rfl | rfl
  · exact lt_irrefl _ hqp'
  · exact lt_asymm hpq hqp'
  · rcases hne.lt_or_gt with h | h
    · exact lt_asymm h (hpos.1 h)
    · exact lt_asymm h (hpos.2 h)
  · exact lt_irrefl _ hqp'

end BiangleTraceSanity
