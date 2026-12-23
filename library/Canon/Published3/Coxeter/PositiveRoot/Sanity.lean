import Canon.Lemmas.GarsideBaxter.Artin.PositiveRoot
import Canon.Lemmas.Links3.Coxeter.RootReflection
import Canon.Published3.Coxeter.BilinearForm.Sanity
import Canon.Published3.Coxeter.PositiveRoot

/-!
# Tests for the positive root of a reflection

* The positive root of a reflection `t` is a positive root, and `t` acts as the reflection in it.
  It is the only vector with these properties.
* The positive root of a simple reflection is the simple root, and different reflections have
  different positive roots.
* In type `A₂` the third reflection has the positive root `e₀ + e₁`.
-/

namespace Published3.Coxeter.PositiveRootSanity

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {t : M.Group}

/-- A positive root is the positive root of its reflection. -/
theorem positiveRoot_reflection {f : B → ℝ} (hf : f ∈ positiveRoots M) :
    positiveRoot M (reflection M f) = f := by
  have h : ∃ g ∈ positiveRoots M, reflection M g = reflection M f := ⟨f, hf, rfl⟩
  rw [positiveRoot, dif_pos h]
  exact eq_of_reflection_eq h.choose_spec.1 hf h.choose_spec.2

/-- Every reflection is the reflection of its positive root. -/
theorem reflection_positiveRoot (ht : M.toCoxeterSystem.IsReflection t) :
    positiveRoot M t ∈ positiveRoots M ∧ reflection M (positiveRoot M t) = t := by
  obtain ⟨f, hf, hp, h⟩ := GarsideBaxter.isReflection_iff.1 ht
  have hf' : f ∈ positiveRoots M := mem_positiveRoots_iff.2 ⟨hf, hp⟩
  rw [reflectionOf_eq_reflection] at h
  rw [← h, positiveRoot_reflection hf']
  exact ⟨hf', rfl⟩

/-- The positive root agrees with the one that is used in the proofs about Artin groups. -/
theorem positiveRoot_eq (M : CoxeterMatrix B) (t : M.Group) :
    GarsideBaxter.positiveRoot M t = positiveRoot M t := by
  by_cases h : ∃ f ∈ positiveRoots M, reflection M f = t
  · obtain ⟨f, hf, rfl⟩ := h
    rw [positiveRoot_reflection hf, ← reflectionOf_eq_reflection]
    exact GarsideBaxter.positiveRoot_reflectionOf (mem_positiveRoots_iff.1 hf).1 hf.2
  · rw [positiveRoot, dif_neg h]
    refine dif_neg fun ⟨f, hf, hp, ht⟩ => h ⟨f, mem_positiveRoots_iff.2 ⟨hf, hp⟩, ?_⟩
    rw [← reflectionOf_eq_reflection, ht]

/-- A reflection acts as the reflection `v ↦ v - 2 ⟨f, v⟩ f` in its positive root `f`. -/
theorem titsRepresentation_apply (ht : M.toCoxeterSystem.IsReflection t) (v : B → ℝ) :
    M.titsRepresentation t v =
      v - (2 * bilinearForm M (positiveRoot M t) v) • positiveRoot M t := by
  obtain ⟨h, h'⟩ := reflection_positiveRoot ht
  conv_lhs => rw [← h']
  exact BilinearFormSanity.reflection_apply M h.1 v

/-- The positive root is the only positive root in which `t` acts as the reflection. -/
theorem eq_positiveRoot {f : B → ℝ} (hf : f ∈ positiveRoots M)
    (h : ∀ v, M.titsRepresentation t v = v - (2 * bilinearForm M f v) • f) :
    positiveRoot M t = f := by
  have ht : reflection M f = t :=
    GarsideBaxter.titsRepresentation_injective M (LinearMap.ext fun v => by
      rw [h, BilinearFormSanity.reflection_apply M hf.1])
  rw [← ht, positiveRoot_reflection hf]

/-- The positive root of a simple reflection is the simple root. -/
theorem positiveRoot_simple (M : CoxeterMatrix B) (s : B) :
    positiveRoot M (M.simple s) = Pi.single s 1 := by
  rw [← reflection_single, positiveRoot_reflection (single_mem_positiveRoots M s)]

/-- Different reflections have different positive roots. -/
theorem positiveRoot_injOn (M : CoxeterMatrix B) :
    Set.InjOn (positiveRoot M) {t | M.toCoxeterSystem.IsReflection t} := fun s hs t ht h => by
  rw [← (reflection_positiveRoot hs).2, h, (reflection_positiveRoot ht).2]

/-- Elements that are not reflections have the value `0`. -/
theorem positiveRoot_eq_zero (ht : ¬ M.toCoxeterSystem.IsReflection t) : positiveRoot M t = 0 :=
  dif_neg fun ⟨f, hf, h⟩ => ht (by
    rw [← h, ← reflectionOf_eq_reflection]
    exact GarsideBaxter.isReflection_reflectionOf (mem_positiveRoots_iff.1 hf).1)

/-- In type `A₂` the reflection `s₀ s₁ s₀` has the positive root `e₀ + e₁`. -/
theorem positiveRoot_A₂ :
    positiveRoot (CoxeterMatrix.A 2) ((CoxeterMatrix.A 2).simple 0 * (CoxeterMatrix.A 2).simple 1 *
      ((CoxeterMatrix.A 2).simple 0)⁻¹) = ![1, 1] := by
  have h : (CoxeterMatrix.A 2).titsRepresentation ((CoxeterMatrix.A 2).simple 0)
      (Pi.single 1 1) = ![1, 1] := by
    ext i
    rw [CoxeterMatrix.titsRepresentation_simple_apply']
    fin_cases i
    · norm_num [CoxeterMatrix.geometricCartanMatrix, CoxeterMatrix.A, Real.cos_pi_div_three,
        Fin.sum_univ_two]
    · simp
  have h' : ![1, 1] ∈ positiveRoots (CoxeterMatrix.A 2) := by
    rw [mem_positiveRoots_iff, ← h]
    refine ⟨(GarsideBaxter.isRoot_single _ 1).apply _, fun i => ?_⟩
    rw [h]
    fin_cases i <;> simp
  rw [← reflection_single _ 1, ← reflectionOf_eq_reflection,
    ← GarsideBaxter.reflectionOf_titsRepresentation (GarsideBaxter.isRoot_single _ 1), h,
    reflectionOf_eq_reflection, positiveRoot_reflection h']

end Published3.Coxeter.PositiveRootSanity
