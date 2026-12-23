/-
Tests of the geometric braid of moving points.
-/
import Canon.Knot.BalancedTangle.Sanity
import Canon.Published3.Braid.PathTangle

/-!
# The geometric braid of moving points, tested

The geometric braid is a braid in the sense of balanced tangles and runs upwards. Points at rest
give vertical strands, and two points that exchange their places by a half turn give the crossing.
Two points that meet give no tangle.
-/

namespace Published3.PathTangleSanity

open Knot Knot.BalancedTangle Set
open scoped ContDiff

variable {n : ℕ} (b : Fin n → ℝ → ℂ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
  (hdisc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ‖b i t‖ < 1)
  (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective fun i => b i t)

/-- The points of the tangle at the height `t` are the positions of the moving points at the time
`t`. -/
theorem mem_carrier (z : ℂ) (t : ℝ) :
    (z, t) ∈ (pathTangle b hb hdisc hinj).carrier ↔ t ∈ Icc (0 : ℝ) 1 ∧ ∃ i, b i t = z := by
  simp only [carrier, pathTangle, iUnion_of_empty, union_empty, mem_iUnion, mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, s, hs, hz, rfl⟩
    exact ⟨hs, i, hz⟩
  · rintro ⟨ht, i, hz⟩
    exact ⟨i, t, ht, hz, rfl⟩

/-- The geometric braid is a braid that runs upwards. -/
theorem isBraid : (pathTangle b hb hdisc hinj).IsBraid ∧
    (pathTangle b hb hdisc hinj).IsUpwardOriented :=
  ⟨(BalancedTangleSanity.isBraid_iff _).2 ⟨rfl, fun i t _ => by
    change (deriv (fun t => (b i t, t)) t).2 ≠ 0
    rw [deriv_graph_snd (hb i)]
    exact one_ne_zero⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- The ends are matched exactly if the points are permuted. -/
theorem hasMatchedEnds_iff : (pathTangle b hb hdisc hinj).HasMatchedEnds ↔
    range (fun i => b i 0) = range fun i => b i 1 := by
  simp only [HasMatchedEnds, mem_carrier, Set.ext_iff, mem_range]
  simp

/-- Points at rest give vertical strands. -/
theorem pathTangle_const (x : Fin n → ℂ) (hx : Function.Injective x) (h1 : ∀ i, ‖x i‖ < 1) :
    pathTangle (fun i _ => x i) (fun _ => contDiff_const) (fun i _ _ => h1 i) (fun _ _ => hx) =
      BalancedTangleSanity.vertical x hx h1 :=
  rfl

/-- Two points that exchange their places by a half turn give the crossing of two strands. -/
theorem pathTangle_halfTurn (h1 h2 h3) :
    pathTangle (fun (i : Fin 2) t => (if i = 0 then 1 / 2 else -1 / 2) *
      Complex.exp ((Real.pi * t : ℝ) * Complex.I)) h1 h2 h3 = BalancedTangleSanity.crossing :=
  rfl

/-- Two points that meet give no tangle: the points `t - 1/2` and `1/2 - t`, divided by two, meet at
the time `1/2`. -/
theorem not_exists_of_meet : ¬ ∃ T : BalancedTangle 2 0, ∀ i t,
    T.arc i t = (((if i = 0 then (t - 1 / 2) / 2 else (1 / 2 - t) / 2 : ℝ) : ℂ), t) := by
  rintro ⟨T, hT⟩
  have h := (T.arc_injective 0 1 (1 / 2) (by norm_num) (1 / 2) (by norm_num) (by simp [hT])).1
  exact absurd h (by decide)

end Published3.PathTangleSanity
