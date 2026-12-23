import Canon.Other.Proofs.Lemmas.Manifold.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Morse
import Canon.Other.Proofs.Lemmas.TQFT.Morse.Cylinder
import Canon.Other.Proofs.Manifold.Morse
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Boundary values at the two ends of a cobordism

The interior of a manifold is dense, so when the extreme values `0` and `1` are taken only on the
boundary, both ends lie in the closure of the open slab between them.
A function that is `0` or `1` at each boundary point takes finitely many values on the boundary,
and none of them between two heights that do not straddle `0` or `1`. The real part on the disc is a
Morse function that takes infinitely many values on the boundary.
-/

namespace Canon.MorseExample

noncomputable section

open Set Canon.TQFT Canon.Manifold
open scoped _root_.Manifold ContDiff

/-- Boundary values among `0` and `1` stay out of an interval that contains neither. -/
theorem boundary_values_of_zero_one {M : Type*} {f : M → ℝ} {B : Set M}
    (h : ∀ x ∈ B, f x = 0 ∨ f x = 1) {a b : ℝ} (h₀ : (0 : ℝ) ∉ Ioo a b)
    (h₁ : (1 : ℝ) ∉ Ioo a b) : (f '' B).Finite ∧ Disjoint (f '' B) (Ioo a b) := by
  have hs : f '' B ⊆ {0, 1} := by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  refine ⟨(toFinite _).subset hs, disjoint_left.2 fun y hy => ?_⟩
  rcases hs hy with rfl | rfl
  exacts [h₀, h₁]

/-- An adapted function on a bordism takes only the values `0` and `1` on the boundary. -/
theorem boundary_values_bordism {X Y : ClosedOrientedManifold 1} {W : Bordism X Y}
    {f : W.carrier → ℝ}
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary) :
    ∀ x ∈ (collarModel 1).boundary W.carrier, f x = 0 ∨ f x = 1 := by
  intro x hx
  rw [W.boundary_eq] at hx
  rcases hx with ⟨⟨z, s⟩, hs, rfl⟩ | ⟨⟨z, s⟩, hs, rfl⟩
  · cases hs
    exact Or.inl (show W.inCollar (z, 0) ∈ f ⁻¹' {0} from hf.preimage_zero ▸ ⟨z, rfl⟩)
  · cases hs
    exact Or.inr (show W.outCollar (z, 0) ∈ f ⁻¹' {1} from hf.preimage_one ▸ ⟨z, rfl⟩)

/-- The height of a cylinder is `0` or `1` on the boundary. -/
theorem boundary_values_cylinder {X : ClosedOrientedManifold 1} :
    ∀ x ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (X.carrier × Icc (0 : ℝ) 1),
      cylinderHeight X x = 0 ∨ cylinderHeight X x = 1 :=
  boundary_values_bordism (W := Bordism.cylinder (Diffeomorph.refl (𝓡 1) X.carrier ∞)
    (isOrientationPreserving_id _)) (isAdaptedMorseFunction_cylinderHeight _ _)

/-- The height of the cylinder over the circle takes the value `1` on the boundary. -/
theorem one_mem_boundary_values_cylinder {X : ClosedOrientedManifold 1} [Nonempty X.carrier] :
    (1 : ℝ) ∈ cylinderHeight X '' ((𝓡 1).prod (𝓡∂ 1)).boundary (X.carrier × Icc (0 : ℝ) 1) := by
  obtain ⟨x⟩ := ‹Nonempty X.carrier›
  refine ⟨cylinderCollarTop X.carrier (x, 0), ?_, ?_⟩
  · show _ ∈ (collarModel 1).boundary _
    rw [boundary_cylinder]
    exact Or.inr ⟨x, rfl⟩
  · show ((cylinderCollarTop X.carrier (x, 0)).2 : ℝ) = 1
    rw [cylinderCollarTop_zero]

/-- The interior of a smooth manifold with boundary is dense. -/
theorem dense_interior {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] : Dense (I.interior M) := by
  intro x
  have hI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hy := mem_range_self (f := I) (chartAt H x x)
  have hcl : extChartAt I x x ∈ closure (interior (range I)) := I.range_eq_closure_interior ▸ hy
  have hnhds := extChartAt_target_mem_nhdsWithin (I := I) x
  have hmem : extChartAt I x x ∈ closure (interior (range I) ∩ (extChartAt I x).target) := by
    rw [mem_closure_iff_nhdsWithin_neBot] at hcl ⊢
    rwa [nhdsWithin_inter_of_mem' (nhdsWithin_mono _ interior_subset hnhds)]
  have hcont : ContinuousWithinAt (extChartAt I x).symm
      (interior (range I) ∩ (extChartAt I x).target) (extChartAt I x x) :=
    (continuousAt_extChartAt_symm x).continuousWithinAt
  have h := hcont.mem_closure hmem (t := I.interior M) fun y hy => ?_
  · rwa [(extChartAt I x).left_inv (mem_extChartAt_source x)] at h
  · have hs : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [← extChartAt_source I]
      exact (extChartAt I x).map_target hy.2
    refine (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas one_ne_zero
      (chart_mem_atlas H x) hs).2 ?_
    have he : I (chartAt H x ((extChartAt I x).symm y)) = y := (extChartAt I x).right_inv hy.2
    exact (chartAt H x).mem_interior_extend_target ((chartAt H x).map_source hs)
      (he.symm ▸ hy.1 : I (chartAt H x ((extChartAt I x).symm y)) ∈ interior (range I))

/-- If `0` and `1` are taken only on the boundary, both levels lie in the closure of the slab. -/
theorem ends_subset_closure {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {f : M → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (h : ∀ x, f x = 0 ∨ f x = 1 → x ∈ I.boundary M) :
    f ⁻¹' {0} ∪ f ⁻¹' {1} ⊆ closure (f ⁻¹' Ioo 0 1) := fun x _ =>
  closure_mono (fun y (hy : y ∈ I.interior M) => by
    have hy' := I.disjoint_interior_boundary.notMem_of_mem_left hy
    exact ⟨(hf y).1.lt_of_ne fun e => hy' (h y (Or.inl e.symm)),
      (hf y).2.lt_of_ne fun e => hy' (h y (Or.inr e))⟩) (dense_interior I x)

/-- Both ends of a bordism lie in the closure of the open slab of an adapted function. -/
theorem ends_subset_closure_bordism {X Y : ClosedOrientedManifold 1} {W : Bordism X Y}
    {f : W.carrier → ℝ}
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary) :
    f ⁻¹' {0} ∪ f ⁻¹' {1} ⊆ closure (f ⁻¹' Ioo 0 1) :=
  ends_subset_closure hf.mem_Icc fun x hx => by
    rw [W.boundary_eq]
    rcases hx with hx | hx
    · obtain ⟨z, hz⟩ := hf.preimage_zero.subset (show x ∈ f ⁻¹' {0} from hx)
      exact Or.inl ⟨(z, 0), rfl, hz⟩
    · obtain ⟨z, hz⟩ := hf.preimage_one.subset (show x ∈ f ⁻¹' {1} from hx)
      exact Or.inr ⟨(z, 0), rfl, hz⟩

/-- Both ends of a cylinder lie in the closure of the open slab. -/
theorem ends_subset_closure_cylinder {X : ClosedOrientedManifold 1} :
    cylinderHeight X ⁻¹' {0} ∪ cylinderHeight X ⁻¹' {1} ⊆
      closure (cylinderHeight X ⁻¹' Ioo 0 1) :=
  ends_subset_closure_bordism (W := Bordism.cylinder (Diffeomorph.refl (𝓡 1) X.carrier ∞)
    (isOrientationPreserving_id _)) (isAdaptedMorseFunction_cylinderHeight _ _)

/-- The rim lies in the closure of the open slab of a function of the disc that is extreme only
there. -/
theorem ends_subset_closure_disc {f : CollaredDisc → ℝ} (hf : ∀ z, f z ∈ Icc (0 : ℝ) 1)
    (h : ∀ z, f z = 0 ∨ f z = 1 → z ∈ CollaredDisc.collar '' {p | p.2 = 0}) :
    f ⁻¹' {0} ∪ f ⁻¹' {1} ⊆ closure (f ⁻¹' Ioo 0 1) :=
  ends_subset_closure (I := (𝓡 1).prod (𝓡∂ 1)) hf fun z hz => by
    rw [CollaredDisc.boundary_eq]
    exact h z hz

/-- A closed shell of the disc lies in the closure of the open one. -/
theorem shell_subset_closure {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    {z : CollaredDisc | ‖CollaredDisc.val z‖ ∈ Icc p q} ⊆
      closure {z | ‖CollaredDisc.val z‖ ∈ Ioo p q} := by
  intro z hz
  refine (Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image _).ge ?_
  obtain ⟨c, hc⟩ : ∃ c : Circle, CollaredDisc.val z = ‖CollaredDisc.val z‖ • (c : ℂ) :=
    ⟨Circle.exp (Complex.arg (CollaredDisc.val z)), by simp [Complex.real_smul]⟩
  show CollaredDisc.val z ∈ closure _
  rw [hc]
  refine map_mem_closure (f := fun s : ℝ => s • (c : ℂ)) (by fun_prop)
    (show ‖CollaredDisc.val z‖ ∈ closure (Ioo p q) by rw [closure_Ioo hpq.ne]; exact hz)
    fun s hs => ?_
  have hn : ‖s • (c : ℂ)‖ = s := by simp [abs_of_nonneg (hp.trans hs.1.le), Circle.norm_coe]
  refine ⟨⟨s • (c : ℂ), hn.le.trans (hs.2.le.trans hq)⟩, ?_, rfl⟩
  show ‖s • (c : ℂ)‖ ∈ Ioo p q
  rwa [hn]

/-- A function of the disc that is constant `0` or constant `1` on the rim. -/
theorem boundary_values_disc {f : CollaredDisc → ℝ} {c : ℝ} (hc : c = 0 ∨ c = 1)
    (h : ∀ z ∈ CollaredDisc.collar '' {p | p.2 = 0}, f z = c) :
    ∀ z ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary CollaredDisc, f z = 0 ∨ f z = 1 := by
  intro z hz
  rw [CollaredDisc.boundary_eq] at hz
  rw [h z hz]
  exact hc

/-- The real part on the disc. -/
def discRe (z : CollaredDisc) : ℝ :=
  (CollaredDisc.val z).re

/-- The real part on the disc has no critical point. -/
theorem not_isCriticalPoint_discRe (z : CollaredDisc) :
    ¬ IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) discRe z := by
  rw [show discRe = ⇑Complex.reCLM ∘ CollaredDisc.val from rfl,
    isCriticalPoint_comp_iff ((CollaredDisc.contMDiff_val z).mdifferentiableAt (by simp))
      (CollaredDisc.bijective_differential_val z).2 Complex.reCLM.differentiableAt,
    ContinuousLinearMap.fderiv]
  intro h
  simpa using DFunLike.congr_fun h (1 : ℂ)

theorem isMorseFunction_discRe : IsMorseFunction ((𝓡 1).prod (𝓡∂ 1)) discRe :=
  ⟨Complex.reCLM.contDiff.contMDiff.comp CollaredDisc.contMDiff_val,
    fun z hz => absurd hz (not_isCriticalPoint_discRe z)⟩

/-- Every number of `[-1, 1]` is a boundary value of the real part. -/
theorem discRe_boundary {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    t ∈ discRe '' ((𝓡 1).prod (𝓡∂ 1)).boundary CollaredDisc := by
  have hn : ‖(⟨t, √(1 - t ^ 2)⟩ : ℂ)‖ = 1 := by
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk,
      Real.mul_self_sqrt h1]
    simp [show t * t + (1 - t ^ 2) = 1 by ring]
  refine ⟨⟨⟨t, √(1 - t ^ 2)⟩, hn.le⟩, ?_, rfl⟩
  rw [CollaredDisc.boundary_eq, ← CollaredDisc.setOf_norm_val_eq_one]
  exact hn

end

end Canon.MorseExample
