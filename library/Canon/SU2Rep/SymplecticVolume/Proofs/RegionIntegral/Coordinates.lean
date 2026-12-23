/-
Substitutions in tuples of uniform elements of a compact group.
-/
import Canon.RepresentationTheory.Compact.GroupAlgebra
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Substitutions in tuples of uniform elements

In a tuple of independent uniform elements of a compact group, replacing some coordinates by their
translates or the translates of their inverses by functions of the other coordinates does not
change the law, nor does resampling one coordinate, and a subfamily is again uniform.

## Main statements

* `ConjectureProofs.SymplecticVolume.measurePreserving_translateOn`
* `ConjectureProofs.SymplecticVolume.measurePreserving_comp_injective`
* `ConjectureProofs.SymplecticVolume.integral_eq_integral_update`
-/

open MeasureTheory Function Set

noncomputable section

namespace ConjectureProofs.SymplecticVolume

variable {α β G : Type*} [Fintype α] [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

/-- A subfamily of independent uniform elements is one. -/
theorem measurePreserving_comp_injective [Fintype β] {f : β → α} (hf : Injective f) :
    MeasurePreserving (fun (x : α → G) (b : β) => x (f b)) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  classical
  have hm : Measurable fun (x : α → G) (b : β) => x (f b) :=
    measurable_pi_lambda _ fun b => measurable_pi_apply _
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun (x : α → G) (b : β) => x (f b)) ⁻¹' univ.pi s =
      univ.pi (Function.extend f s fun _ => univ) := by
    ext x
    simp only [mem_preimage, mem_pi, mem_univ, true_implies]
    refine ⟨fun h a => ?_, fun h b => ?_⟩
    · by_cases ha : ∃ b, f b = a
      · obtain ⟨b, rfl⟩ := ha
        rw [hf.extend_apply]
        exact h b
      · rw [extend_apply' _ _ _ ha]
        exact mem_univ _
    · simpa [hf.extend_apply] using h (f b)
  rw [this, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f))
    fun a _ ha => ?_, Finset.prod_image fun _ _ _ _ h => hf h]
  · simp only [hf.extend_apply]
  · have : ¬∃ b, f b = a := fun ⟨b, hb⟩ => ha (by simp [← hb])
    rw [extend_apply' _ _ _ this, measure_univ]

/-- Resampling one coordinate does not change the law. -/
theorem measurePreserving_update [DecidableEq α] (i : α) :
    MeasurePreserving (fun p : (α → G) × G => update p.1 i p.2)
      ((Measure.pi fun _ => μ).prod μ) (Measure.pi fun _ => μ) := by
  have hm : Measurable fun p : (α → G) × G => update p.1 i p.2 := by
    refine measurable_pi_lambda _ fun a => ?_
    by_cases h : a = i
    · subst h
      simpa using measurable_snd
    · simp only [update_of_ne h]
      exact (measurable_pi_apply a).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun p : (α → G) × G => update p.1 i p.2) ⁻¹' univ.pi s =
      univ.pi (update s i univ) ×ˢ s i := by
    ext ⟨x, z⟩
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_prod]
    refine ⟨fun h => ⟨fun a => ?_, by simpa using h i⟩, fun h a => ?_⟩
    · by_cases ha : a = i
      · subst ha
        simp
      · simpa [update_of_ne ha] using h a
    · by_cases ha : a = i
      · subst ha
        simpa using h.2
      · simpa [update_of_ne ha] using h.1 a
  rw [this, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun a => μ (s a)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun a => μ (update s i univ a)) (Finset.mem_univ i),
    update_self, measure_univ, one_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun a ha => by rw [update_of_ne (Finset.ne_of_mem_erase ha)]

variable [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]

/-- An integral is the iterated integral which resamples one coordinate first. -/
theorem integral_eq_integral_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq α] (i : α) {f : (α → G) → E}
    (hf : Continuous f) :
    ∫ x, f x ∂Measure.pi (fun _ => μ) =
      ∫ x, ∫ z, f (update x i z) ∂μ ∂Measure.pi (fun _ => μ) := by
  have hg : Continuous fun p : (α → G) × G => f (update p.1 i p.2) :=
    hf.comp (continuous_fst.update i continuous_snd)
  rw [← (measurePreserving_update μ i).map_eq, integral_map
    (measurePreserving_update μ i).measurable.aemeasurable hf.aestronglyMeasurable,
    (measurePreserving_update μ i).map_eq]
  exact integral_prod _ (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

variable [Group G] [IsTopologicalGroup G] [μ.IsHaarMeasure]

omit [IsProbabilityMeasure μ] [SecondCountableTopology G] in
/-- Translations of an element or of its inverse preserve the uniform law. -/
theorem measurePreserving_translate (l r : G) (σ : Bool) :
    MeasurePreserving (fun z : G => l * (bif σ then z else z⁻¹) * r) μ μ := by
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  have : μ.IsInvInvariant := ContinuousMap.isInvInvariant_of_isHaarMeasure μ
  have h0 : MeasurePreserving (fun z : G => bif σ then z else z⁻¹) μ μ := by
    cases σ
    · exact Measure.measurePreserving_inv μ
    · exact MeasurePreserving.id μ
  exact ((measurePreserving_mul_right μ r).comp (measurePreserving_mul_left μ l)).comp h0

variable (s : α → Prop) [DecidablePred s] (L R : (α → G) → α → G) (σ : α → Bool)

/-- The substitution which translates the coordinates in `s`, inverted where `σ` is false, by `L`
and `R`. -/
def translateOn (x : α → G) (a : α) : G :=
  if s a then L x a * (bif σ a then x a else (x a)⁻¹) * R x a else x a

omit [IsProbabilityMeasure μ] in
/-- **Translations by functions of the other coordinates preserve the uniform law.** -/
theorem measurePreserving_translateOn (hL : Continuous L) (hR : Continuous R)
    (hLs : ∀ x y, (∀ a, ¬s a → x a = y a) → L x = L y)
    (hRs : ∀ x y, (∀ a, ¬s a → x a = y a) → R x = R y) :
    MeasurePreserving (translateOn s L R σ) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α => G) s with he
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : α => μ) s
  -- an extension of the coordinates outside
  let ext : ({a // ¬s a} → G) → α → G := fun y a => if h : s a then 1 else y ⟨a, h⟩
  have hext : Continuous ext := by
    refine continuous_pi fun a => ?_
    by_cases h : s a
    · simpa [ext, h] using continuous_const
    · simpa [ext, h] using continuous_apply (⟨a, h⟩ : {a // ¬s a})
  let f : ({a // ¬s a} → G) → ({a // s a} → G) → {a // s a} → G :=
    fun y z a => L (ext y) a * (bif σ a then z a else (z a)⁻¹) * R (ext y) a
  have hf : Continuous fun p : ({a // ¬s a} → G) × ({a // s a} → G) => f p.1 p.2 := by
    refine continuous_pi fun a => ?_
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · exact (continuous_apply _).comp (hL.comp (hext.comp continuous_fst))
    · cases σ a <;> simp only [cond_true, cond_false] <;> fun_prop
    · exact (continuous_apply _).comp (hR.comp (hext.comp continuous_fst))
  have hskew : MeasurePreserving (fun p : ({a // ¬s a} → G) × ({a // s a} → G) => (p.1, f p.1 p.2))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
    (MeasurePreserving.id _).skew_product hf.measurable (.of_forall fun y =>
      (measurePreserving_pi _ _ fun a => measurePreserving_translate μ _ _ _).map_eq)
  have h : MeasurePreserving
      (fun p : ({a // s a} → G) × ({a // ¬s a} → G) => (f p.2 p.1, p.2))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
    (Measure.measurePreserving_swap.comp hskew).comp Measure.measurePreserving_swap
  have hcomp : translateOn s L R σ = e.symm ∘
      (fun p : ({a // s a} → G) × ({a // ¬s a} → G) => (f p.2 p.1, p.2)) ∘ e := by
    funext x
    have hx : ∀ a, ¬s a → ext (fun a => x a) a = x a := fun a h => by simp [ext, h]
    funext a
    simp only [comp_apply, he, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
      MeasurableEquiv.piEquivPiSubtypeProd_apply, translateOn]
    split_ifs with ha
    · simp only [f, hLs _ _ hx, hRs _ _ hx]
    · rfl
  rw [hcomp]
  exact (hmp.symm e).comp (h.comp hmp)

end ConjectureProofs.SymplecticVolume
