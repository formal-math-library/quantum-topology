import Canon.Published2.Paragroup.EssentialPath
import Canon.Published2.Paragroup.FourGraphs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The four graphs of Goodman, de la Harpe and Jones

A Dynkin diagram with Coxeter number `n + 1` is a module over the Dynkin diagram `Aₙ`: its vertices
stand for the simple objects `M_a` of a module category over the category with the simple objects
`V_0, …, V_(n-1)`, the quantum analogues of the symmetric powers of a plane. Every vertex `a` gives
a subfactor, whose inclusion is described by four graphs: `Aₙ` above, the diagram below, and
vertically the multiplicities of the `M_b` in the `V_k ⊗ M_a`, which are the dimensions of the
spaces of essential paths.

## Main definition

* `Published2.Paragroup.ghjSquare G n a μ hμ`: the four graphs.
-/

namespace Published2.Paragroup

variable {V : Type}

/-- Paths of even length join vertices on the same side, those of odd length vertices on different
sides. -/
private theorem side_eq {G : BipartiteMultigraph V} {a b : V} {l : List G.Dart}
    (h : BipartiteMultigraph.IsPath a l b) : G.side b = (G.side a ^^ decide (Odd l.length)) := by
  induction l generalizing a with
  | nil =>
    obtain rfl : a = b := h
    simp
  | cons d l ih =>
    obtain ⟨rfl, h⟩ := h
    have h1 := G.side_ne d.src d.dst d.index.pos.ne'
    have h2 : decide (Odd (d :: l).length) = !decide (Odd l.length) := by
      rw [← decide_not]
      exact decide_eq_decide.2 Nat.odd_add_one
    rw [ih h, h2]
    revert h1
    cases G.side d.src <;> cases G.side d.dst <;> cases decide (Odd l.length) <;> decide

variable [Fintype V]

/-- The graph `G` is a Dynkin diagram with Coxeter number `n + 1`, and `μ` is its Perron–Frobenius
eigenvector: `G` is connected, and the weights `μ` are positive and form an eigenvector with the
eigenvalue `2 cos (π / (n + 1))` of `Aₙ`. It is scaled so that the squares of its entries have the
same sum as those of the quantum numbers `sin ((k + 1) π / (n + 1)) / sin (π / (n + 1))`, which form
the eigenvector of `Aₙ`. -/
def IsDynkinWeight (G : BipartiteMultigraph V) (n : ℕ) (μ : V → ℝ) : Prop :=
  G.simpleGraph.Connected ∧ (∀ v, 0 < μ v) ∧
    (∀ v, ∑ w, (G.adj v w : ℝ) * μ w = 2 * Real.cos (Real.pi / (n + 1)) * μ v) ∧
    ∑ v, μ v ^ 2 =
      ∑ k : Fin n, (Real.sin ((k + 1) * Real.pi / (n + 1)) / Real.sin (Real.pi / (n + 1))) ^ 2

/-- The four graphs of the subfactor that Goodman, de la Harpe and Jones attach to a vertex `a` of a
Dynkin diagram `G` with Coxeter number `n + 1`. The upper graph is `Aₙ`, with the vertices
`0, …, n - 1` and the quantum numbers `sin ((k + 1) π / (n + 1)) / sin (π / (n + 1))` as weights.
The lower graph is `G`, with its Perron–Frobenius eigenvector `μ`. The number of edges that join a
vertex `k` of `Aₙ` to a vertex `b` of `G` is the dimension of the space of essential paths of length
`k` from `a` to `b`.

The weights then satisfy the Perron–Frobenius condition for the vertical edges too, and the index of
the subfactor is the square of `μ a`. For `E₆` and the end of a long arm it is `3 + √3`.

See more: jones-morrison-snyder-index-5 p.26 -/
noncomputable def ghjSquare (G : BipartiteMultigraph V) (n : ℕ) (a : V) (μ : V → ℝ)
    (hμ : IsDynkinWeight G n μ) : FourGraphs (Fin n) V where
  upper :=
    { adj := fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
      adj_comm := fun i j => if_congr Or.comm rfl rfl
      side := fun i => G.side a ^^ decide (Odd i.val)
      side_ne := fun i j h => by
        have h1 : decide (Odd i.val) = !decide (Odd j.val) := by
          rw [← decide_not, decide_eq_decide]
          have : i.val + 1 = j.val ∨ j.val + 1 = i.val := by_contra fun hn => h (if_neg hn)
          rcases this with h | h <;> simp [← h, Nat.odd_add_one]
        rw [h1]
        cases G.side a <;> cases decide (Odd j.val) <;> decide }
  lower := G
  Edge k b := Fin (Module.finrank ℂ (essentialPaths G μ k a b))
  side_eq k b e := by
    have h : essentialPaths G μ k a b ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at e
      exact e.elim0
    obtain ⟨ξ, hξ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
    obtain ⟨h1, h2⟩ := hξ.1 l hl
    rw [side_eq h2, h1]
  upperWeight k := Real.sin ((k + 1) * Real.pi / (n + 1)) / Real.sin (Real.pi / (n + 1))
  lowerWeight := μ
  upperWeight_pos k := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hk : (k : ℝ) + 1 < n + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
    refine div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    · rw [div_lt_iff₀ hn, mul_comm]
      exact mul_lt_mul_of_pos_left hk Real.pi_pos
    · exact div_lt_self Real.pi_pos (by linarith [(Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)])
  lowerWeight_pos := hμ.2.1

end Published2.Paragroup
