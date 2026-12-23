import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.Real.Lemmas

open unitInterval

namespace CofiberFurtherChecks

variable {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}

/-- Hatcher's square of a path homotopy: for `F : Path.Homotopy f₀ f₁` the map
`G (s, t) = F (t, s)` is continuous, `G (s, 0) = f₀ s`, `G (s, 1) = f₁ s`, and the endpoints
`G (0, t) = x₀`, `G (1, t) = x₁` do not depend on `t`. So Mathlib's `Path.Homotopy` is
Hatcher's homotopy of paths with the two coordinates exchanged.
See more: Friedl, Algebraic Topology I–VI, §14.1, Definition (path-homotopy); Lebl, Guide to
Cultivating Complex Analysis, Definition 10.2.12.
Catalogue: ht-def-path-homotopy-homotopy-rel-endpoints. -/
theorem homotopy_square {f₀ f₁ : Path x₀ x₁} (F : Path.Homotopy f₀ f₁) :
    let G : I × I → X := fun st => F (st.2, st.1)
    Continuous G ∧ ∀ s t : I, G (s, 0) = f₀ s ∧ G (s, 1) = f₁ s ∧ G (0, t) = x₀ ∧ G (1, t) = x₁ :=
  ⟨(map_continuous F).comp continuous_swap,
    fun s t => ⟨F.apply_zero s, F.apply_one s, F.source t, F.target t⟩⟩

/-- The stage `f_t` of a path homotopy is Mathlib's `Path.Homotopy.eval`: `F.eval t s = F (t, s)`
for all `t` and `s`, the stage at `0` is `f₀` and the stage at `1` is `f₁`.
See more: Friedl, Algebraic Topology I–VI, §14.1, Definition (path-homotopy): the family `f_t`; Lebl,
Guide to Cultivating Complex Analysis, Definition 10.2.12.
Catalogue: ht-def-path-homotopy-homotopy-rel-endpoints. -/
theorem eval_apply_and_ends {f₀ f₁ : Path x₀ x₁} (F : Path.Homotopy f₀ f₁) :
    (∀ t s : I, F.eval t s = F (t, s)) ∧ F.eval 0 = f₀ ∧ F.eval 1 = f₁ :=
  ⟨fun _ _ => rfl, F.eval_zero, F.eval_one⟩

/-- Every homotopy of paths in Hatcher's sense comes from a `Path.Homotopy`: a family
`f : I → Path x₀ x₁` (so the endpoints do not depend on `t`) whose map `(s, t) ↦ f t s` is
continuous is the family of stages `F.eval t` of some `F : Path.Homotopy (f 0) (f 1)`.
See more: Friedl, Algebraic Topology I–VI, §14.1, Definition (path-homotopy); Lebl, Guide to
Cultivating Complex Analysis, Definition 10.2.12.
Catalogue: ht-def-path-homotopy-homotopy-rel-endpoints. -/
theorem exists_homotopy_eval_eq (f : I → Path x₀ x₁)
    (hf : Continuous fun st : I × I => f st.2 st.1) :
    ∃ F : Path.Homotopy (f 0) (f 1), ∀ t : I, F.eval t = f t :=
  ⟨{ toFun := fun p => f p.1 p.2
     continuous_toFun := hf.comp continuous_swap
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl
     prop' := fun t x hx => by
       rcases hx with rfl | rfl
       · exact (f t).source.trans (f 0).source.symm
       · exact (f t).target.trans (f 0).target.symm },
    fun t => Path.ext rfl⟩

/-- Mathlib's `Path.Homotopic` is Hatcher's relation `f₀ ≃ f₁`: two paths are homotopic
exactly when some family `f : I → Path x₀ x₁` with `f 0 = f₀`, `f 1 = f₁` has a continuous
associated map `(s, t) ↦ f t s`.
See more: Friedl, Algebraic Topology I–VI, §14.1, Definition (1)–(2), where a homotopy of paths is
defined as such a family of paths with fixed endpoints whose associated map is continuous.
Catalogue: ht-def-path-homotopy-homotopy-rel-endpoints. -/
theorem homotopic_iff_exists_family (f₀ f₁ : Path x₀ x₁) :
    f₀.Homotopic f₁ ↔
      ∃ f : I → Path x₀ x₁, f 0 = f₀ ∧ f 1 = f₁ ∧ Continuous fun st : I × I => f st.2 st.1 := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.eval, F.eval_zero, F.eval_one, (map_continuous F).comp continuous_swap⟩
  · rintro ⟨f, rfl, rfl, hf⟩
    obtain ⟨F, -⟩ := exists_homotopy_eval_eq f hf
    exact ⟨F⟩

/-- The linear homotopy of Hatcher's Example 1.1 in `ℝ`: for two paths `f₀ f₁ : Path x y` there is
`F : f₀.Homotopy f₁` with `F (t, s) = (1 - t) • f₀ s + t • f₁ s`, the parameter `t : I` read
in `ℝ`.
See more: Friedl, Algebraic Topology I–VI, §14.1, Example (A), with `n = 1`.
Catalogue: ht-def-path-homotopy-homotopy-rel-endpoints. -/
theorem exists_linear_homotopy {x y : ℝ} (f₀ f₁ : Path x y) :
    ∃ F : f₀.Homotopy f₁, ∀ s t : I, F (t, s) = (1 - (t : ℝ)) • f₀ s + (t : ℝ) • f₁ s :=
  ⟨{ toFun := fun p => (1 - (p.1 : ℝ)) • f₀ p.2 + (p.1 : ℝ) • f₁ p.2
     continuous_toFun := by fun_prop
     map_zero_left := fun s => by
       simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
       rfl
     map_one_left := fun s => by
       simp only [Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]
       rfl
     prop' := fun t s hs => by
       rcases hs with rfl | rfl
       · show (1 - (t : ℝ)) • f₀ 0 + (t : ℝ) • f₁ 0 = f₀ 0
         rw [f₀.source, f₁.source, ← add_smul, sub_add_cancel, one_smul]
       · show (1 - (t : ℝ)) • f₀ 1 + (t : ℝ) • f₁ 1 = f₀ 1
         rw [f₀.target, f₁.target, ← add_smul, sub_add_cancel, one_smul] },
    fun _ _ => rfl⟩

end CofiberFurtherChecks
