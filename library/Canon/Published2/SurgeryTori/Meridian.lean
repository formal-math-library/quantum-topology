/-
The meridians of the cores of disjoint solid tori, as based loops.
-/
import Canon.Knot.Complement
import Canon.Published2.SurgeryTori.Cores

/-!
# Meridians of the cores of solid tori

The boundary circle of a meridian disc of a solid torus runs around the core of the torus once.  It
is a loop in the complement of the link formed by the cores.

## Main definitions

* `Published2.SurgeryTori.meridianPath`: the meridian of a core as a based loop.
-/

open scoped Manifold

noncomputable section

namespace Published2.SurgeryTori

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {ν : Fin n → ℝ × ℂ → M}

private theorem mem_complement (hν : IsSolidTori ν) (i : Fin n) {w : ℂ} (hw : w ≠ 0) :
    ν i (0, w) ∈ (coreLink hν).complement := by
  rw [Knot.Link.mem_complement]
  intro j t h
  obtain ⟨L, T, rfl⟩ := hν
  exact hw (T.injective h).2.1.symm

/-- The **meridian loop of the `i`-th core** of the disjoint solid tori parametrized by `ν`: the
loop `s ↦ ν i (0, e^{2πis})`, for `0 ≤ s ≤ 1`, in the complement of the link formed by the cores. 
It runs once around the boundary of the meridian disc over the parameter `0` and is based at `ν i
(0, 1)`.

See more: standard textbooks -/
def meridianPath (hν : IsSolidTori ν) (i : Fin n) :
    Path (⟨ν i (0, 1), mem_complement hν i one_ne_zero⟩ : (coreLink hν).complement)
      ⟨ν i (0, 1), mem_complement hν i one_ne_zero⟩ where
  toFun s := ⟨ν i (0, Complex.exp (2 * Real.pi * s * Complex.I)),
    mem_complement hν i (Complex.exp_ne_zero _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.comp ?_ (by fun_prop)) _
    obtain ⟨L, T, rfl⟩ := hν
    exact (T.contMDiff i).continuous
  source' := by simp
  target' := by simp

end Published2.SurgeryTori
