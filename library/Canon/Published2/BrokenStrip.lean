/-
Sequences of strips that converge to a broken holomorphic strip.
-/
import Canon.Published2.BrokenTrajectory
import Canon.Published2.HolomorphicStrip
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.CompactOpen

/-!
# Convergence of strips to a broken holomorphic strip

The holomorphic strips between two intersection points of the subsets `Tα` and `Tβ` of a manifold do
not form a compact space, even up to translation: a sequence of them may break at further
intersection points. The limit is then a chain of holomorphic strips, each of which starts at the
intersection point where the one before it ends.

## Main definitions

* `Published2.BrokenStrip.HasBrokenLimit I J Tα Tβ u`: a subsequence of the strips `u n` converges
  to a broken holomorphic strip.

## See more

* A. Floer, *Morse theory for Lagrangian intersections*
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*
-/

open Set

open scoped Manifold

namespace Published2.BrokenStrip

open BrokenTrajectory HolomorphicStrip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A subsequence of the strips `u 0, u 1, …` in the manifold `X` **converges to a broken
holomorphic strip** `(w 0, …, w (k - 1))`. The components `w i` are holomorphic strips that are not
constant, for the family `J = J_s` and the boundary conditions `Tα` and `Tβ`; each leads from the
point `x i` of `Tα ∩ Tβ` to the next one, `x (i + 1)`. Translates of the strips of the subsequence
converge to every component, and between these the strips of the subsequence stay near the points
`x i`.

See more: standard textbooks
Convention: a strip `[0, 1] × ℝ → X` is given as a path of arcs, with the value `u n t s` at `(s, t)`. The strips `u n` are any; the convergence is uniform on compact sets, which implies that of all derivatives if the strips are holomorphic. Without components (`k = 0`) it is the convergence to a point. -/
def HasBrokenLimit (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p) (Tα Tβ : Set X)
    (u : ℕ → ℝ → C(unitInterval, X)) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (k : ℕ) (x : Fin (k + 1) → X) (w : Fin k → ℝ → C(unitInterval, X)),
      (∀ i, x i ∈ Tα ∩ Tβ) ∧
      (∀ i, IsStripBetween I J Tα Tβ (x i.castSucc) (x i.succ) (Icc 0 1 ×ˢ univ)
        fun p => w i p.2 (projIcc 0 1 zero_le_one p.1)) ∧
      ConvergesToBroken (fun _ => univ) (u ∘ φ) (fun i => .const _ (x i)) w

end Published2.BrokenStrip
