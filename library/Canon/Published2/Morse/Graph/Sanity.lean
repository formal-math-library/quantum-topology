import Canon.Lemmas.Export.Manifold.DiagonalQuadratic
import Canon.Lemmas.Links2.Morse.Increase
import Canon.Lemmas.Links2.Morse.LinearField
import Canon.Published2.Morse.Graph
import Canon.Published2.Morse.HeegaardFlow

/-!
# Tests for the graphs and curves of a gradient-like field

For a diagonal quadratic function `∑ wᵢ xᵢ²` and its gradient the lower graph is the plane of the
coordinates with negative weight as soon as their number is allowed as an index, and empty
otherwise; similarly for the upper graph. For a Heegaard flow the lower graph lies where the
function is at most one and the upper graph where it is at least two. For saddles in space the
`α`-curve and the `β`-curve on the levels next to them are circles.
-/

namespace Published2.MorseGraphSanity

open Published2.Morse Set Manifold Export.Manifold.DiagQuadratic
open scoped Manifold ContDiff Topology

section Quadratic

variable {n l : ℕ} {w : Fin n → ℝ}

/-- The lower graph of a diagonal quadratic function whose index is allowed is the plane of the
coordinates with negative weight. -/
theorem lowerGraph_quad (hw : ∀ i, w i ≠ 0) (hl : {i | w i < 0}.ncard ≤ l) :
    lowerGraph (I := 𝓡 n) (quad w) (fun v => (grad w v :)) l = {v | ∀ i, 0 < w i → v i = 0} := by
  have h := stableManifold_linear (ε := fun i => 2 * w i) fun i => mul_ne_zero two_ne_zero (hw i)
  simp only [Nat.ofNat_pos, mul_pos_iff_of_pos_left] at h
  rw [← h]
  ext x
  constructor
  · rintro ⟨p, hp, -, hx⟩
    rwa [← (isCriticalPoint_quad_iff w hw p).1 hp]
  · exact fun hx =>
      ⟨0, (isCriticalPoint_quad_iff w hw 0).2 rfl, (morseIndexB_quad w 0).trans_le hl, hx⟩

/-- If the index is too great, the lower graph is empty. -/
theorem lowerGraph_quad_eq_empty (hl : l < {i | w i < 0}.ncard) :
    lowerGraph (I := 𝓡 n) (quad w) (fun v => (grad w v :)) l = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨p, -, hp, -⟩
  rw [morseIndexB_quad] at hp
  omega

/-- The upper graph of a diagonal quadratic function whose index is allowed is the plane of the
coordinates with positive weight. -/
theorem upperGraph_quad (hw : ∀ i, w i ≠ 0) (hl : l ≤ {i | w i < 0}.ncard) :
    upperGraph (I := 𝓡 n) (quad w) (fun v => (grad w v :)) l = {v | ∀ i, w i < 0 → v i = 0} := by
  have h := unstableManifold_linear (ε := fun i => 2 * w i) fun i => mul_ne_zero two_ne_zero (hw i)
  have h' (i) : 2 * w i < 0 ↔ w i < 0 := by constructor <;> intro h <;> linarith
  simp only [h'] at h
  rw [← h]
  ext x
  constructor
  · rintro ⟨p, hp, -, hx⟩
    rwa [← (isCriticalPoint_quad_iff w hw p).1 hp]
  · exact fun hx =>
      ⟨0, (isCriticalPoint_quad_iff w hw 0).2 rfl, hl.trans_eq (morseIndexB_quad w 0).symm, hx⟩

/-- If the index is too small, the upper graph is empty. -/
theorem upperGraph_quad_eq_empty (hl : {i | w i < 0}.ncard < l) :
    upperGraph (I := 𝓡 n) (quad w) (fun v => (grad w v :)) l = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨p, -, hp, -⟩
  rw [morseIndexB_quad] at hp
  omega

/-- For the saddle `-x² + y² + z²` of index one the `α`-curve on the level `1` is the unit circle in
the plane `x = 0`. -/
theorem mem_alphaCurve_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ alphaCurve (I := 𝓡 3) (fun v => (grad ![-1, 1, 1] v :)) {v | quad ![-1, 1, 1] v = 1} 0 ↔
      v 0 = 0 ∧ v 1 ^ 2 + v 2 ^ 2 = 1 := by
  have h := unstableManifold_linear (ε := fun i => 2 * ![-1, 1, 1] i) fun i => by
    fin_cases i <;> norm_num
  refine (and_congr_left' (iff_of_eq (congrArg (v ∈ ·) h))).trans ?_
  simp +contextual [Fin.forall_fin_succ, quad_apply, Fin.sum_univ_succ]

/-- For the saddle `-x² - y² + z²` of index two the `β`-curve on the level `-1` is the unit circle
in the plane `z = 0`. -/
theorem mem_betaCurve_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ betaCurve (I := 𝓡 3) (fun v => (grad ![-1, -1, 1] v :)) {v | quad ![-1, -1, 1] v = -1} 0 ↔
      v 2 = 0 ∧ v 0 ^ 2 + v 1 ^ 2 = 1 := by
  have h := stableManifold_linear (ε := fun i => 2 * ![-1, -1, 1] i) fun i => by
    fin_cases i <;> norm_num
  refine (and_congr_left' (iff_of_eq (congrArg (v ∈ ·) h))).trans ?_
  simp +contextual only [Fin.forall_fin_succ, quad_apply, Fin.sum_univ_succ, mem_ofPred_eq]
  simp +contextual
  intro _
  constructor <;> intro h <;> linarith

end Quadratic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {f : M → ℝ}
  {ξ : ∀ x : M, TangentSpace (𝓡 3) x} {x : M}

/-- The function of a Heegaard flow is at most one on the lower graph. -/
theorem le_one_of_mem_lowerGraph (h : IsHeegaardFlow f ξ) (hx : x ∈ lowerGraph f ξ 1) : f x ≤ 1 := by
  obtain ⟨p, hp, hp', hx⟩ := hx
  refine (h.isGradientLike.le_of_mem_stableManifold hx).trans ?_
  rw [h.isSelfIndexing.apply_eq p hp]
  exact_mod_cast hp'

/-- The function of a Heegaard flow is at least two on the upper graph. -/
theorem two_le_of_mem_upperGraph (h : IsHeegaardFlow f ξ) (hx : x ∈ upperGraph f ξ 2) : 2 ≤ f x := by
  obtain ⟨p, hp, hp', hx⟩ := hx
  refine le_trans ?_ (h.isGradientLike.le_of_mem_unstableManifold hx)
  rw [h.isSelfIndexing.apply_eq p hp]
  exact_mod_cast hp'

end Published2.MorseGraphSanity
