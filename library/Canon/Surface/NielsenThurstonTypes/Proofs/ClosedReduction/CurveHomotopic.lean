/-
Simple closed curves up to free homotopy, as subsets.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.Surface.Curve

/-!
# Simple closed curves up to free homotopy

Two simple closed curves, as subsets, are freely homotopic when some parametrisations of them are
homotopic maps of the circle; any two parametrisations of a curve differ by a homeomorphism of the
circle, so this is an equivalence relation.

## Main definitions and results

* `Surface.CurveHomotopic C D`: the relation.
* `Surface.CurveHomotopic.trans`, `Surface.CurveHomotopic.of_isotopicB`,
  `Surface.CurveHomotopic.of_isotopy`: the equivalence relation, and isotopy refines it.
* `Surface.CurveHomotopic.isContractibleCurve`: it keeps contractibility.
-/

open Set Topology
open scoped unitInterval

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C D E : Set X}

/-- Some parametrisations of the two simple closed curves are homotopic maps of the circle. -/
def CurveHomotopic (C D : Set X) : Prop :=
  ∃ γ δ : C(Circle, X), IsEmbedding γ ∧ range γ = C ∧ IsEmbedding δ ∧ range δ = D ∧
    γ.Homotopic δ

/-- Two parametrisations of a simple closed curve differ by a homeomorphism of the circle. -/
theorem exists_reparam_of_range_eq {γ δ : C(Circle, X)} (hγ : IsEmbedding γ) (hδ : IsEmbedding δ)
    (h : range γ = range δ) : ∃ r : Circle ≃ₜ Circle, γ.comp (r : C(Circle, Circle)) = δ := by
  refine ⟨hδ.toHomeomorph.trans ((Homeomorph.setCongr h.symm).trans hγ.toHomeomorph.symm),
    ContinuousMap.ext fun z => ?_⟩
  have h1 : ∀ p, γ (hγ.toHomeomorph.symm p) = p.1 := fun p =>
    congrArg Subtype.val (hγ.toHomeomorph.apply_symm_apply p)
  exact h1 _

theorem CurveHomotopic.refl (hC : IsSimpleClosedCurve C) : CurveHomotopic C C := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  exact ⟨⟨γ, hγ.continuous⟩, ⟨γ, hγ.continuous⟩, hγ, rfl, hγ, rfl, .refl _⟩

theorem CurveHomotopic.symm (h : CurveHomotopic C D) : CurveHomotopic D C := by
  obtain ⟨γ, δ, hγ, hγr, hδ, hδr, h⟩ := h
  exact ⟨δ, γ, hδ, hδr, hγ, hγr, h.symm⟩

theorem CurveHomotopic.isSimpleClosedCurve_left (h : CurveHomotopic C D) :
    IsSimpleClosedCurve C := by
  obtain ⟨γ, -, hγ, hγr, -⟩ := h
  exact ⟨γ, hγ, hγr⟩

theorem CurveHomotopic.isSimpleClosedCurve_right (h : CurveHomotopic C D) :
    IsSimpleClosedCurve D :=
  h.symm.isSimpleClosedCurve_left

/-- A parametrisation of the first curve is homotopic to one of the second. -/
theorem CurveHomotopic.exists_param (h : CurveHomotopic C D) {γ : C(Circle, X)}
    (hγ : IsEmbedding γ) (hγr : range γ = C) :
    ∃ δ : C(Circle, X), IsEmbedding δ ∧ range δ = D ∧ γ.Homotopic δ := by
  obtain ⟨γ', δ, hγ', rfl, hδ, rfl, h⟩ := h
  obtain ⟨r, rfl⟩ := exists_reparam_of_range_eq hγ' hγ hγr.symm
  refine ⟨δ.comp (r : C(Circle, Circle)), hδ.comp r.isEmbedding, ?_, h.comp (.refl _)⟩
  rw [ContinuousMap.coe_comp, range_comp]
  simp

theorem CurveHomotopic.trans (h : CurveHomotopic C D) (h' : CurveHomotopic D E) :
    CurveHomotopic C E := by
  obtain ⟨γ, δ, hγ, hγr, hδ, hδr, h⟩ := h
  obtain ⟨ε, hε, hεr, hδε⟩ := h'.exists_param hδ hδr
  exact ⟨γ, ε, hγ, hγr, hε, hεr, h.trans hδε⟩

/-- Isotopic curves are freely homotopic. -/
theorem CurveHomotopic.of_isotopicB (hC : IsSimpleClosedCurve C) (h : IsotopicB C D) :
    CurveHomotopic C D := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  obtain ⟨F, hF, hemb, h0, rfl⟩ := h
  let γ' : Circle → range γ := fun z => ⟨γ z, mem_range_self z⟩
  have hγ'c : Continuous γ' := hγ.continuous.subtype_mk _
  refine ⟨⟨γ, hγ.continuous⟩, ⟨fun z => F (1, γ' z), by fun_prop⟩, hγ, rfl, ?_, ?_,
    ⟨{ toFun := fun p => F (p.1, γ' p.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun z => h0 _
       map_one_left := fun z => rfl }⟩⟩
  · exact (hemb 1).comp (hγ.codRestrict _ fun z => mem_range_self z)
  · refine (range_comp_subset_range γ' fun x => F (1, x)).antisymm ?_
    rintro _ ⟨⟨_, z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩

/-- An embedding of spaces keeps free homotopy of curves. -/
theorem CurveHomotopic.image (h : CurveHomotopic C D) {f : X → Y} (hf : IsEmbedding f) :
    CurveHomotopic (f '' C) (f '' D) := by
  obtain ⟨γ, δ, hγ, rfl, hδ, rfl, h⟩ := h
  let f' : C(X, Y) := ⟨f, hf.continuous⟩
  exact ⟨f'.comp γ, f'.comp δ, hf.comp hγ, range_comp f γ, hf.comp hδ, range_comp f δ,
    (ContinuousMap.Homotopic.refl f').comp h⟩

/-- An isotopy of the space moves a curve within its free homotopy class. -/
theorem CurveHomotopic.of_isotopy {G : I → X ≃ₜ X} (hG : Continuous fun p : I × X => G p.1 p.2)
    (h0 : G 0 = Homeomorph.refl X) (hC : IsSimpleClosedCurve C) :
    CurveHomotopic C (G 1 '' C) := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  exact ⟨⟨γ, hγ.continuous⟩, ⟨fun z => G 1 (γ z), (G 1).continuous.comp hγ.continuous⟩, hγ,
    rfl, (G 1).isEmbedding.comp hγ, range_comp (G 1) γ,
    ⟨{ toFun := fun p => G p.1 (γ p.2)
       continuous_toFun := hG.comp (continuous_fst.prodMk (hγ.continuous.comp continuous_snd))
       map_zero_left := fun z => by simp [h0]
       map_one_left := fun z => rfl }⟩⟩

/-- A curve freely homotopic to a contractible one is contractible. -/
theorem CurveHomotopic.isContractibleCurve (h : CurveHomotopic C D)
    (hC : IsContractibleCurve C) : IsContractibleCurve D := by
  obtain ⟨γ, hγ, hγr, x, hx⟩ := hC
  obtain ⟨δ, hδ, hδr, hγδ⟩ := h.exists_param hγ hγr
  exact ⟨δ, hδ, hδr, x, hγδ.symm.trans hx⟩

/-- A curve in a subset, read in the subspace. -/
theorem IsSimpleClosedCurve.preimage_val {U : Set X} (hC : IsSimpleClosedCurve C) (hCU : C ⊆ U) :
    IsSimpleClosedCurve ((↑) ⁻¹' C : Set U) := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  exact ⟨fun z => ⟨γ z, hCU (mem_range_self z)⟩, hγ.codRestrict U _, by ext; simp [Subtype.ext_iff]⟩

/-- Curves freely homotopic in a subspace are freely homotopic in the space. -/
theorem CurveHomotopic.of_preimage_val {U : Set X} (hC : C ⊆ U) (hD : D ⊆ U)
    (h : CurveHomotopic ((↑) ⁻¹' C : Set U) ((↑) ⁻¹' D : Set U)) : CurveHomotopic C D := by
  have := h.image IsEmbedding.subtypeVal
  rwa [image_preimage_eq_of_subset (by simpa using hC),
    image_preimage_eq_of_subset (by simpa using hD)] at this

end Surface
