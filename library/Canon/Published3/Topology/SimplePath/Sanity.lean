/-
Tests for simple paths.
-/
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Links3.Topology.CirclePath
import Canon.Published3.Topology.SimplePath

/-!
# Tests for simple paths

* A path between different points is simple exactly when it is injective.
* The closed paths are the maps of the circle, and a closed path is simple exactly when this map is
  injective.
* In the plane a simple path leaves a connected complement exactly when its ends are different.
* A constant path and a path that runs back to its start are not simple.
-/

namespace Published3

open scoped unitInterval Real
open Set

variable {X : Type*} [TopologicalSpace X]

/-- **The arcs**: a path between different points is simple exactly when it is injective. -/
theorem isSimplePath_iff_injective {γ : C(I, X)} (h : γ 0 ≠ γ 1) :
    IsSimplePath γ ↔ Function.Injective γ := by
  constructor
  · intro hγ s t hst
    rcases lt_trichotomy s t with hlt | rfl | hlt
    · obtain ⟨rfl, rfl⟩ := hγ s t hlt hst
      exact absurd hst h
    · rfl
    · obtain ⟨rfl, rfl⟩ := hγ t s hlt hst.symm
      exact absurd hst.symm h
  · intro hγ s t hlt hst
    exact absurd (hγ hst) hlt.ne

/-- **The simple closed curves**: a closed path is simple exactly when its map of the circle is
injective. -/
theorem isSimplePath_circlePath_iff {f : C(Circle, X)} :
    IsSimplePath (circlePath f) ↔ Function.Injective f := by
  constructor
  · intro hf z w hzw
    obtain ⟨s, hs, rfl⟩ := exists_exp_eq z
    obtain ⟨t, ht, rfl⟩ := exists_exp_eq w
    rcases lt_trichotomy s t with hlt | rfl | hlt
    · exact absurd (hf s t hlt hzw).2 ht.ne
    · rfl
    · exact absurd (hf t s hlt hzw.symm).2 hs.ne
  · intro hf s t hlt hst
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hf hst)
    have h1 : (s : ℝ) = t + m := by
      have := Real.pi_pos
      field_simp at hm
      linarith
    have h2 : (s : ℝ) < t := hlt
    have h3 : (m : ℝ) < 0 := by linarith
    have h4 : (-1 : ℝ) ≤ m := by linarith [s.2.1, t.2.2]
    have h5 : m = -1 := le_antisymm (by have : m < 0 := by exact_mod_cast h3
                                        omega) (by exact_mod_cast h4)
    rw [h5] at h1
    push_cast at h1
    have h6 := s.2.1
    have h7 := t.2.2
    exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith), Subtype.ext (show (t : ℝ) = 1 by linarith)⟩

/-- In the plane a simple path leaves a connected complement exactly when its ends are different: an
arc does not separate the plane, a simple closed curve does. -/
theorem isPreconnected_compl_range_iff {γ : C(I, ℂ)} (hγ : IsSimplePath γ) :
    IsPreconnected (range γ)ᶜ ↔ γ 0 ≠ γ 1 := by
  constructor
  · intro h h01
    obtain ⟨f, rfl⟩ := exists_circlePath_eq h01
    have h1 : range (circlePath f) = range f := by
      refine Subset.antisymm (range_subset_iff.2 fun t => mem_range_self _) ?_
      rintro _ ⟨z, rfl⟩
      obtain ⟨t, -, rfl⟩ := exists_exp_eq z
      exact mem_range_self t
    exact Jordan.not_isPreconnected_compl_range f.continuous (isSimplePath_circlePath_iff.1 hγ)
      (h1 ▸ h)
  · intro h
    exact (Jordan.IsArc.of_path ⟨γ, rfl, rfl⟩
      ((isSimplePath_iff_injective h).1 hγ)).isPreconnected_compl

/-- A constant path is not simple. -/
theorem not_isSimplePath_const (x : X) : ¬ IsSimplePath (ContinuousMap.const I x) := by
  intro h
  have h1 := (h 0 ⟨1 / 2, by norm_num, by norm_num⟩ (Subtype.mk_lt_mk.2 (by norm_num)) rfl).2
  have h2 := congrArg Subtype.val h1
  norm_num at h2

/-- A path that runs back to its start on the way on which it came is not simple. -/
theorem not_isSimplePath_there_and_back :
    ¬ IsSimplePath (⟨fun t : I => (t : ℝ) * (1 - t), by fun_prop⟩ : C(I, ℝ)) := by
  intro h
  have h1 := (h ⟨1 / 4, by norm_num, by norm_num⟩ ⟨3 / 4, by norm_num, by norm_num⟩
    (Subtype.mk_lt_mk.2 (by norm_num)) (by norm_num [ContinuousMap.coe_mk])).2
  have h2 := congrArg Subtype.val h1
  norm_num at h2

/-- A simple path run backwards is simple. -/
theorem IsSimplePath.reverse {γ : C(I, X)} (hγ : IsSimplePath γ) :
    IsSimplePath (γ.comp ⟨σ, unitInterval.continuous_symm⟩) := by
  intro s t hlt hst
  obtain ⟨h1, h2⟩ := hγ (σ t) (σ s) (unitInterval.symm_lt_symm.2 hlt) hst.symm
  exact ⟨by simpa using congrArg σ h2, by simpa using congrArg σ h1⟩

end Published3
