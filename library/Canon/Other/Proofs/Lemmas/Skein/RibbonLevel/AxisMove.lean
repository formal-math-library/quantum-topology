import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Moving a level onto the axis

Finitely many points of the plane can be moved onto the `x`-axis keeping them apart: a shear
`(x, z) ↦ (x + t a z, (1 - t) z)` is invertible for `t ≠ 1`, and at `t = 1` it keeps them apart
unless `a` is one of finitely many slopes. Their framings can meanwhile be turned to any given
ones without vanishing.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe w

variable {ι : Type w}

/-- Two nonzero vectors of the plane are joined by a path of nonzero vectors. -/
theorem exists_path_ne_zero {u v : ℝ × ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ h : ℝ → ℝ × ℝ, Continuous h ∧ h 0 = u ∧ h 1 = v ∧ ∀ s, h s ≠ 0 := by
  obtain ⟨γ, hγ⟩ :=
    (isPathConnected_compl_singleton_of_one_lt_rank (E := ℝ × ℝ)
      (Module.lt_rank_of_lt_finrank (n := 1) (by simp)) 0).joinedIn u hu v hv
  exact ⟨γ.extend, γ.continuous_extend, γ.extend_zero, γ.extend_one,
    fun s => hγ _⟩

/-- Finitely many points move onto the `x`-axis keeping apart. -/
theorem exists_path_axis [Finite ι] {p : ι → ℝ × ℝ} (hp : Function.Injective p) :
    ∃ γ : ℝ → ι → ℝ × ℝ, Continuous γ ∧ γ 0 = p ∧ (∀ s, Function.Injective (γ s)) ∧
      ∀ i, (γ 1 i).2 = 0 := by
  obtain ⟨a, ha⟩ := (finite_range fun k : ι × ι =>
    ((p k.2).1 - (p k.1).1) / ((p k.1).2 - (p k.2).2)).infinite_compl.nonempty
  refine ⟨fun t i => ((p i).1 + t * a * (p i).2, (1 - t) * (p i).2), by fun_prop, by simp,
    fun t i j hij => ?_, by simp⟩
  obtain ⟨hx, hz⟩ := Prod.mk_inj.1 hij
  by_contra hne
  by_cases hzz : (p i).2 = (p j).2
  · exact hne (hp (Prod.ext (by rw [hzz] at hx; linarith) hzz))
  · have ht : t = 1 := by
      by_contra ht
      exact hzz (mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm ht)) hz)
    subst ht
    refine ha ⟨(i, j), ?_⟩
    show ((p j).1 - (p i).1) / ((p i).2 - (p j).2) = a
    rw [div_eq_iff (sub_ne_zero.2 hzz)]
    linarith

/-- A level moves onto the `x`-axis through levels, its framings turning to given ones. -/
theorem IsLevel.exists_path_axis [Finite ι] {c : Level ι} (hc : IsLevel c) {f : ι → ℝ × ℝ}
    (hf : ∀ i, f i ≠ 0) :
    ∃ γ : ℝ → Level ι, Continuous γ ∧ γ 0 = c ∧ (∀ s, IsLevel (γ s)) ∧
      ∀ i, (γ 1 i).1.2 = 0 ∧ (γ 1 i).2 = f i := by
  obtain ⟨p, hpc, hp0, hpi, hp1⟩ := RibbonLevel.exists_path_axis hc.1
  choose h hhc hh0 hh1 hhne using fun i => exists_path_ne_zero (hc.2 i) (hf i)
  exact ⟨fun s i => (p s i, h i s),
    continuous_pi fun i => (((continuous_apply i).comp hpc)).prodMk (hhc i),
    funext fun i => Prod.ext (congrFun hp0 i) (hh0 i), fun s => ⟨hpi s, fun i => hhne i s⟩,
    fun i => ⟨hp1 i, hh1 i⟩⟩

end Canon.Skein.RibbonLevel

end
