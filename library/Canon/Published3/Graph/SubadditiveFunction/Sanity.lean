import Canon.Published3.Graph.SubadditiveFunction
import Canon.PrincipalGraph.Dynkin.Sanity
import Canon.Lemmas.Checks.AffineDynkin

/-!
# Tests for subadditive and superadditive functions

* a graph has not functions of both kinds;
* a strictly subadditive function bounds the norm of the graph below `2`, and a connected graph
  without loops whose norm is below `2` has one;
* a superadditive function gives norm at least `2`;
* such functions on Dynkin diagrams, on extended diagrams and on a complete graph.
-/

namespace Published3.SubadditiveFunctionSanity

universe u

open PointedGraph SmallNormGraph

open scoped Matrix

variable {V : Type u} [Fintype V]

/-- A graph with a vertex has no strictly subadditive function if it has a superadditive one. -/
theorem not_isSuperadditive_of_isStrictlySubadditive [Nonempty V] {B : Matrix V V ℕ}
    (hB : B.IsSymm) {x y : V → ℕ} (hx : IsStrictlySubadditive B x) : ¬ IsSuperadditive B y := by
  intro hy
  have h1 : y ⬝ᵥ (B *ᵥ x) < y ⬝ᵥ (2 • x) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ =>
      Nat.mul_lt_mul_of_pos_left (by simpa using hx.2 v) (hy.1 v)
  have h2 : x ⬝ᵥ (2 • y) ≤ x ⬝ᵥ (B *ᵥ y) :=
    Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (by simpa using hy.2 v)
  have h3 : x ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB.eq, dotProduct_comm]
  rw [h3, dotProduct_smul, dotProduct_comm x y, ← dotProduct_smul] at h2
  exact absurd h1 (not_lt.2 h2)

/-- A graph with a strictly subadditive function has norm less than `2`. -/
theorem graphNorm_lt_two (G : PointedGraph V) {x : V → ℕ}
    (hx : IsStrictlySubadditive (Matrix.of G.adj) x) : G.graphNorm < 2 :=
  Subharmonic.graphNorm_lt ⟨x, hx⟩ G ⟨Equiv.refl V, fun _ _ => rfl⟩

/-- A graph with a superadditive function has norm at least `2`. -/
theorem two_le_graphNorm (G : PointedGraph V) {x : V → ℕ}
    (hx : IsSuperadditive (Matrix.of G.adj) x) : 2 ≤ G.graphNorm := by
  have : Nonempty V := ⟨G.base⟩
  refine not_lt.1 fun hlt => ?_
  obtain ⟨c, hc, hc2, hN⟩ := exists_normLE_of_graphNorm_lt G hlt
  exact Superharmonic.not_normLE ⟨x, hx⟩ ⟨Equiv.refl V, fun _ _ => rfl⟩ hc hc2 hN

/-- **The criterion for norm below two**: a finite connected graph without loops has norm less than
`2` exactly if it has a strictly subadditive function. -/
theorem graphNorm_lt_two_iff (G : PointedGraph V) (loopless : ∀ v, G.adj v v = 0)
    (conn : G.IsConnected) :
    G.graphNorm < 2 ↔ ∃ x, IsStrictlySubadditive (Matrix.of G.adj) x := by
  refine ⟨fun h => ?_, fun ⟨x, hx⟩ => graphNorm_lt_two G hx⟩
  have key : ∀ {m : ℕ} {B : Fin m → Fin m → ℕ}, Iso G.adj B → Subharmonic B →
      ∃ x, IsStrictlySubadditive (Matrix.of G.adj) x := by
    rintro m B ⟨e, he⟩ ⟨x, hx, hB⟩
    refine ⟨fun v => x (e.symm v), fun v => hx _, fun v => ?_⟩
    calc ∑ w, G.adj v w * x (e.symm w) = ∑ b, B (e.symm v) b * x b := by
          rw [← e.sum_comp]
          exact Finset.sum_congr rfl fun b _ => by simp [← he]
      _ < 2 * x (e.symm v) := hB _
  rcases finite_of_graphNorm_lt G loopless conn h with ⟨n, -, h⟩ | ⟨n, hn, h⟩ | h | h | h
  · exact key h (subharmonic_path n)
  · exact key h (subharmonic_fork hn)
  · exact key h subharmonic_twig_six
  · exact key h subharmonic_twig_seven
  · exact key h subharmonic_twig_eight

/-- Strictly subadditive functions on the Dynkin diagrams `A₃`, `D₄` and `E₈`. -/
theorem isStrictlySubadditive_dynkin :
    IsStrictlySubadditive (Matrix.of (dynkinTypeA 3).adj) ![3, 4, 3] ∧
      IsStrictlySubadditive (Matrix.of (dynkinTypeD 4).adj) ![3, 5, 3, 3] ∧
      IsStrictlySubadditive (Matrix.of (dynkinTypeE 8).adj)
        ![58, 114, 168, 220, 270, 182, 92, 136] :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- The inequality is strict: on the path with three vertices the constant function, which has
`B x = 2 x` in the middle, is not strictly subadditive. -/
theorem not_isStrictlySubadditive_const :
    ¬ IsStrictlySubadditive (Matrix.of (dynkinTypeA 3).adj) fun _ => 1 := fun h =>
  absurd (h.2 1) (by decide)

/-- The marks of the extended diagram of `E₈`, the constant function on a cycle, on a double edge
and on the complete graph with four vertices are superadditive. -/
theorem isSuperadditive_examples :
    IsSuperadditive (Matrix.of affineDynkinE8.adj) ![1, 2, 3, 4, 5, 6, 4, 2, 3] ∧
      (∀ n, IsSuperadditive (Matrix.of (affineDynkinA n).adj) fun _ => 1) ∧
      IsSuperadditive (Matrix.of fun v w : Fin 4 => if v = w then 0 else 1) fun _ => 1 := by
  refine ⟨⟨by decide, by decide⟩, fun n => ⟨fun _ => one_pos, fun v => ?_⟩, by decide, by decide⟩
  calc 2 * 1 ≤ ∑ w, (affineDynkinA n).adj v w := (affineDynkinA_sum_adj n v).ge
    _ = ∑ w, (affineDynkinA n).adj v w * 1 := by simp

/-- The values must be positive: the zero function is neither. -/
theorem not_zero [Nonempty V] (B : Matrix V V ℕ) :
    ¬ IsSuperadditive B 0 ∧ ¬ IsStrictlySubadditive B 0 :=
  ⟨fun h => lt_irrefl _ (h.1 (Classical.arbitrary V)),
    fun h => lt_irrefl _ (h.1 (Classical.arbitrary V))⟩

/-- So the path with three vertices has no superadditive function at all. -/
theorem not_isSuperadditive_path (x : Fin 3 → ℕ) :
    ¬ IsSuperadditive (Matrix.of (dynkinTypeA 3).adj) x :=
  not_isSuperadditive_of_isStrictlySubadditive (by decide) isStrictlySubadditive_dynkin.1

end Published3.SubadditiveFunctionSanity
