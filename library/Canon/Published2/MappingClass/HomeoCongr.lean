/-
The isomorphism of mapping class groups induced by a homeomorphism.
-/
import Canon.Lemmas.Links2.Manifold.InteriorHomeomorph
import Canon.Surface.Homeotopy

/-!
# Mapping class groups of homeomorphic surfaces

An orientation-preserving homeomorphism `h : S → S'` that carries the marked points of `S` onto those
of `S'` identifies the topological mapping class groups of the two surfaces: the class of `f` goes to
the class of `h ∘ f ∘ h⁻¹`.

## Main definition

* `Published2.MappingClass.homeoCongr h ho hP`: the isomorphism from `Surface.HomeoMod o P` to
  `Surface.HomeoMod o' P'`.
-/

noncomputable section

namespace Published2.MappingClass

open Manifold Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' 1 S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {P : Set S} {P' : Set S'}

/-- Conjugation by `h`: the homeomorphism `f` of `S` goes to `h ∘ f ∘ h⁻¹`. -/
private def homeoConj (h : S ≃ₜ S') : (S ≃ₜ S) ≃* (S' ≃ₜ S') where
  toFun f := (h.symm.trans f).trans h
  invFun f := (h.trans f).trans h.symm
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_mul' f g := by ext x; simp [Homeomorph.mul_apply]

private theorem homeoConj_mem (h : S ≃ₜ S') (ho : o.HomeomorphPreserves o' h) (hP : h '' P = P')
    {f : S ≃ₜ S} (hf : f ∈ homeoGroup o P) : homeoConj h f ∈ homeoGroup o' P' := by
  have hs : ∀ y, I'.IsInteriorPoint y → I.IsInteriorPoint (h.symm y) := fun y hy => by
    rwa [← ho.isInteriorPoint_iff, h.apply_symm_apply]
  have hi : ∀ x, I.IsInteriorPoint x → I.IsInteriorPoint (f x) := fun x hx =>
    isInteriorPoint_of_mem_fixing_boundary hf.2.1 hx
  refine ⟨((ho.symm_of_isInteriorPoint hs).trans_of_isInteriorPoint hf.1 hs).trans_of_isInteriorPoint
    ho fun y hy => hi _ (hs y hy), fun y hy => ?_, ?_⟩
  · have hy' : h.symm y ∈ I.boundary S := by
      rw [ModelWithCorners.boundary, Set.mem_ofPred_eq, I.isBoundaryPoint_iff_not_isInteriorPoint,
        ← ho.isInteriorPoint_iff, h.apply_symm_apply]
      exact (I'.isBoundaryPoint_iff_not_isInteriorPoint y).1 hy
    change h (f (h.symm y)) = y
    rw [hf.2.1 _ hy', h.apply_symm_apply]
  · have hfP : f '' P = P := hf.2.2
    change (fun x => h (f (h.symm x))) '' P' = P'
    rw [← hP, Set.image_image]
    simp only [h.symm_apply_apply]
    rw [← Set.image_image h f, hfP]

private theorem symm_image (h : S ≃ₜ S') (hP : h '' P = P') : h.symm '' P' = P := by
  rw [← hP, Set.image_image]
  simp

private theorem preserves_symm {h : S ≃ₜ S'} (ho : o.HomeomorphPreserves o' h) :
    o'.HomeomorphPreserves o h.symm :=
  ho.symm_of_isInteriorPoint fun y hy => by rwa [← ho.isInteriorPoint_iff, h.apply_symm_apply]

private theorem map_homeoConj (h : S ≃ₜ S') (ho : o.HomeomorphPreserves o' h) (hP : h '' P = P') :
    (homeoGroup o P).map (homeoConj h).toMonoidHom = homeoGroup o' P' := by
  refine le_antisymm ?_ fun g hg => ⟨(homeoConj h).symm g, ?_, (homeoConj h).apply_symm_apply g⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact homeoConj_mem h ho hP hf
  · exact homeoConj_mem h.symm (preserves_symm ho) (symm_image h hP) hg

/-- Conjugation by `h` as an isomorphism between the groups of orientation-preserving homeomorphisms
that fix the boundary pointwise and keep the marked points. -/
private def homeoGroupCongr (h : S ≃ₜ S') (ho : o.HomeomorphPreserves o' h) (hP : h '' P = P') :
    homeoGroup o P ≃* homeoGroup o' P' :=
  ((homeoConj h).subgroupMap (homeoGroup o P)).trans
    (MulEquiv.subgroupCongr (map_homeoConj h ho hP))

private theorem isotopicThrough_homeoConj (h : S ≃ₜ S') (ho : o.HomeomorphPreserves o' h)
    (hP : h '' P = P') {f g : S ≃ₜ S} (hfg : Homeomorph.IsotopicThrough (homeoGroup o P) f g) :
    Homeomorph.IsotopicThrough (homeoGroup o' P') (homeoConj h f) (homeoConj h g) := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hfg
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => h (F (p.1, h.symm p.2)), by fun_prop⟩,
    fun x => congrArg h (h0 _), fun x => congrArg h (h1 _), fun t => ?_⟩
  obtain ⟨k, hk, hkF⟩ := hF t
  exact ⟨homeoConj h k, homeoConj_mem h ho hP hk, fun x => congrArg h (hkF _)⟩

private theorem map_homeoGroupCongr (h : S ≃ₜ S') (ho : o.HomeomorphPreserves o' h)
    (hP : h '' P = P') :
    (Homeomorph.isotopicToOne (homeoGroup o P)).map (homeoGroupCongr h ho hP).toMonoidHom =
      Homeomorph.isotopicToOne (homeoGroup o' P') := by
  refine le_antisymm ?_ fun g hg => ?_
  · rintro _ ⟨f, hf, rfl⟩
    have := isotopicThrough_homeoConj h ho hP (Homeomorph.mem_isotopicToOne.1 hf)
    rwa [map_one] at this
  · refine ⟨(homeoGroupCongr h ho hP).symm g, ?_, (homeoGroupCongr h ho hP).apply_symm_apply g⟩
    have := isotopicThrough_homeoConj h.symm (preserves_symm ho) (symm_image h hP)
      (Homeomorph.mem_isotopicToOne.1 hg)
    rwa [map_one] at this

/-- The **isomorphism of mapping class groups induced by a homeomorphism** `h : S → S'` that preserves
orientation and carries the set `P` of marked points of `S` onto the set `P'` of marked points of
`S'`: the class of `f` goes to the class of `h ∘ f ∘ h⁻¹`.

See more: standard notion (B. Farb and D. Margalit, A Primer on Mapping Class Groups)
Convention: stated for oriented manifolds of any dimension, possibly with boundary, as `Surface.HomeoMod` is; for diffeomorphisms see `Published2.MappingClass.congr`. -/
def homeoCongr (h : S ≃ₜ S') (ho : o.HomeomorphPreserves o' h) (hP : h '' P = P') :
    HomeoMod o P ≃* HomeoMod o' P' :=
  QuotientGroup.congr _ _ (homeoGroupCongr h ho hP) (map_homeoGroupCongr h ho hP)

end Published2.MappingClass
