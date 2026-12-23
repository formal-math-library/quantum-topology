import Canon.Lemmas.Links2.DehnTwist.TorusBands
import Canon.Published2.CollaredMulticurve
import Canon.Published2.ParallelCopies

/-!
# Tests for parallel copies of curves

* The copies of disjoint curves are disjoint simple closed curves, together an embedding.
* With one copy of each curve the multicurve is the system of curves itself.
* Every copy is moved to its curve by an isotopy.
* Two copies of the circle `S¹ × 1` on the torus.
-/

namespace Published2.ParallelCopiesSanity

open scoped Manifold ContDiff
open Set Topology

section Property

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {m : ℕ}
  (b : Fin m → DehnTwist.AnnularBand I S) (n : Fin m → ℕ)

/-- The copies of disjoint curves are disjoint simple closed curves. -/
theorem isEmbedding_parallelCopies (hb : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) :
    IsEmbedding (parallelCopies b n) := by
  refine ((parallelCopies b n).continuous.isClosedEmbedding ?_).isEmbedding
  rintro ⟨⟨l, k⟩, z⟩ ⟨⟨l', k'⟩, z'⟩ h
  obtain rfl : l = l' := by
    by_contra hl
    exact disjoint_left.1 (hb hl) (mem_range_self _) ⟨_, h.symm⟩
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((b l).isEmbedding.injective h)
  have h₃ : ((k : ℝ) + 1) / (n l + 1) = (k' + 1) / (n l + 1) := congrArg Subtype.val h₂
  rw [div_left_inj' (by positivity), add_left_inj, Nat.cast_inj] at h₃
  rw [Fin.ext h₃, show z = z' from h₁]

/-- One copy of each curve gives the curves themselves. -/
theorem parallelCopies_one (l : Fin m) (z : Circle) :
    parallelCopies b (fun _ => 1) (⟨l, 0⟩, z) = CollaredMulticurve.curves b (l, z) :=
  congrArg (fun s => b l (z, s)) (Subtype.ext (by norm_num))

/-- Every copy is moved to its curve through simple closed curves in the band. -/
theorem exists_isotopy (l : Fin m) (k : Fin (n l)) : ∃ F : C(unitInterval × Circle, S),
    (∀ z, F (0, z) = parallelCopies b n (⟨l, k⟩, z)) ∧ (∀ z, F (1, z) = (b l).core z) ∧
      ∀ t, IsEmbedding fun z => F (t, z) := by
  let s : Icc (0 : ℝ) 1 := ⟨(k + 1) / (n l + 1), unitInterval.div_mem (by positivity) (by positivity)
    (by exact_mod_cast Nat.succ_le_succ k.isLt.le)⟩
  let h : C(unitInterval, Icc (0 : ℝ) 1) := ⟨fun t => ⟨(1 - t) * s + t * (1 / 2),
    convex_Icc 0 1 s.2 (by norm_num) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)⟩, by fun_prop⟩
  refine ⟨⟨fun p => b l (p.2, h p.1), (b l).contMDiff.continuous.comp (by fun_prop)⟩, fun z => ?_,
    fun z => ?_, fun t => (b l).isEmbedding.comp (isEmbedding_prodMkLeft (h t))⟩
  · exact congrArg (fun s => b l (z, s)) (Subtype.ext (by simp [h, s]))
  · exact congrArg (fun s => b l (z, s)) (Subtype.ext (by simp [h]))

end Property

section Torus

/-- Two copies of the circle `S¹ × 1` on the torus. -/
theorem parallelCopies_torus (k : Fin 2) (z : Circle) :
    parallelCopies (fun _ : Fin 1 => Links.firstBand) (fun _ => 2) (⟨0, k⟩, z) =
      (z, Circle.exp ((k + 1) / 3 - 1 / 2)) := by
  refine (Links.firstBand_apply _ _).trans (congrArg (fun s => (z, Circle.exp (s - 1 / 2))) ?_)
  norm_num

end Torus

end Published2.ParallelCopiesSanity
