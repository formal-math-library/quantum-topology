import Canon.Skein.Teichmuller.Higher.Snake
import Mathlib.Tactic.NormNum

noncomputable section

namespace HigherTeichmuller.DeltaHolonomyWidening

open HigherTeichmuller TrivalentRibbonGraph

/-- The tripod: one vertex, its three half-edges legs. -/
def tripod : TrivalentRibbonGraph where
  Vertex := Unit
  pair := id
  pair_involutive _ := rfl

/-- `2` as a unit of `ℚ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- The assignment that gives every oriented edge of `Δ` the value `2 ∈ ℚˣ`. -/
def constTwo : tripod.Vertex × HexagonVertex → DeltaKind → ℚˣ := fun _ _ => two

/-- The hexagon vertex `(0, 1)` at the tripod's vertex. -/
def start : tripod.Vertex × HexagonVertex := ((), ⟨(0, 1), by decide⟩)

/-- The `a`-edge at `(0, 1)` and then the `a`-edge back from `(1, 0)`. -/
def backAndForth : List ((tripod.Vertex × HexagonVertex) × DeltaKind) :=
  [(start, .a), (tripod.deltaStep start .a, .a)]

/-- The `a`-edge from `(0, 1)` ends at `(1, 0)`, and the `a`-edge from `(1, 0)` ends at `(0, 1)`:
the second edge is the first one run backwards. -/
theorem deltaStep_back :
    tripod.deltaStep start .a = ((), ⟨(1, 0), by decide⟩) ∧
      tripod.deltaStep (tripod.deltaStep start .a) .a = start := ⟨rfl, rfl⟩

/-- The declaration at the instance: the back-and-forth `a`-path is a path of `Δ`, and its
holonomy under `M ≡ 2` is `4`. -/
theorem isDeltaPath_backAndForth_and_holonomy :
    tripod.IsDeltaPath backAndForth ∧ tripod.deltaHolonomy constTwo backAndForth = two * two := by
  refine ⟨?_, ?_⟩
  · simp [IsDeltaPath, backAndForth]
  · simp [deltaHolonomy, backAndForth, constTwo]

/-- The source's assumption fails at the instance: the edge run backwards does not carry the
inverse, `M(ē) M(e) ≠ 1` (it is `4`). -/
theorem not_inverse_on_reverse :
    constTwo (tripod.deltaStep start .a) .a * constTwo start .a ≠ 1 := by
  intro h
  have h' := congrArg (fun u : ℚˣ => (u : ℚ)) h
  norm_num [constTwo, two] at h'

/-- The back-and-forth path, whose holonomy is `1` under any assignment from a framed local
system (in `PGL_m`), has holonomy `4 ≠ 1` here. -/
theorem holonomy_backAndForth_ne_one : tripod.deltaHolonomy constTwo backAndForth ≠ 1 := by
  rw [isDeltaPath_backAndForth_and_holonomy.2]
  exact not_inverse_on_reverse

end HigherTeichmuller.DeltaHolonomyWidening
