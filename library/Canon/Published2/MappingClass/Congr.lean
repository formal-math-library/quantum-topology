import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Surface.MappingClassGroup

/-!
# Mapping class groups of diffeomorphic surfaces

An orientation-preserving diffeomorphism `h : S → S'` that carries the marked points of `S` onto
those of `S'` identifies the mapping class groups of the two surfaces: the class of `f` goes to the
class of `h ∘ f ∘ h⁻¹`.

## Main definitions

* `Published2.MappingClass.congr h ho hP`: the isomorphism from `Surface.Mod o P` to
  `Surface.Mod o' P'`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.MappingClass

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {S S' : Type*} [TopologicalSpace S] [ChartedSpace H S] [TopologicalSpace S'] [ChartedSpace H' S']

/-- Conjugation by `h`: the self-homeomorphism `f` of `S` goes to `h ∘ f ∘ h⁻¹`. -/
private def conj (h : S ≃ₘ⟮I, I'⟯ S') : (S ≃ₜ S) ≃* (S' ≃ₜ S') where
  toFun f := (h.toHomeomorph.symm.trans f).trans h.toHomeomorph
  invFun f := (h.toHomeomorph.trans f).trans h.toHomeomorph.symm
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_mul' f g := by ext x; simp [Homeomorph.mul_apply]

private theorem symm_image (h : S ≃ₘ⟮I, I'⟯ S') {P : Set S} {P' : Set S'} (hP : h '' P = P') :
    h.symm '' P' = P := by
  rw [← hP, Set.image_image]
  simp

variable [IsManifold I ∞ S] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {P : Set S} {P' : Set S'}

/-- If `f` is an orientation-preserving diffeomorphism of `S` that fixes the boundary pointwise and
keeps the marked points, then so is `h ∘ f ∘ h⁻¹` for `S'`. -/
theorem conj_mem_diffeoGroup (h : S ≃ₘ⟮I, I'⟯ S') (ho : o.Preserves o' h) (hP : h '' P = P')
    {f : S ≃ₜ S} (hf : f ∈ Surface.diffeoGroup o P) :
    (h.toHomeomorph.symm.trans f).trans h.toHomeomorph ∈ Surface.diffeoGroup o' P' := by
  obtain ⟨⟨⟨hs, hs', hfo⟩, hfix⟩, hfP⟩ := hf
  let F : S ≃ₘ⟮I, I⟯ S := ⟨f.toEquiv, hs, hs'⟩
  have hF : o'.Preserves o' ((h.symm.trans F).trans h) :=
    (ho.diffeomorph_symm.diffeomorph_trans (g := F) hfo).diffeomorph_trans ho
  refine ⟨⟨⟨((h.symm.trans F).trans h).contMDiff, ((h.symm.trans F).trans h).symm.contMDiff, hF⟩,
    fun x hx => ?_⟩, ?_⟩
  · have hx' : h.symm x ∈ I.boundary S := by
      rwa [← h.preimage_boundary (by simp), Set.mem_preimage, h.apply_symm_apply]
    change h (f (h.symm x)) = x
    rw [hfix _ hx', h.apply_symm_apply]
  · change f '' P = P at hfP
    change (fun x => h (f (h.symm x))) '' P' = P'
    rw [← hP, Set.image_image]
    simp only [Diffeomorph.symm_apply_apply]
    rw [← Set.image_image h f, hfP]

private theorem map_conj (h : S ≃ₘ⟮I, I'⟯ S') (ho : o.Preserves o' h) (hP : h '' P = P') :
    (Surface.diffeoGroup o P).map (conj h).toMonoidHom = Surface.diffeoGroup o' P' := by
  refine le_antisymm ?_ fun g hg => ?_
  · rintro _ ⟨f, hf, rfl⟩
    exact conj_mem_diffeoGroup h ho hP hf
  · exact ⟨(conj h).symm g, conj_mem_diffeoGroup h.symm ho.diffeomorph_symm (symm_image h hP) hg,
      (conj h).apply_symm_apply g⟩

/-- Conjugation by `h` as an isomorphism between the groups of orientation-preserving
diffeomorphisms that fix the boundary pointwise and keep the marked points. -/
private def diffeoCongr (h : S ≃ₘ⟮I, I'⟯ S') (ho : o.Preserves o' h) (hP : h '' P = P') :
    Surface.diffeoGroup o P ≃* Surface.diffeoGroup o' P' :=
  ((conj h).subgroupMap (Surface.diffeoGroup o P)).trans (MulEquiv.subgroupCongr (map_conj h ho hP))

private theorem isotopic_conj (h : S ≃ₘ⟮I, I'⟯ S') (ho : o.Preserves o' h) (hP : h '' P = P')
    {f g : S ≃ₜ S} (hfg : Surface.SmoothIsotopicThrough I (Surface.diffeoGroup o P) f g) :
    Surface.SmoothIsotopicThrough I' (Surface.diffeoGroup o' P') (conj h f) (conj h g) := by
  obtain ⟨F, hF, hs, rfl, rfl⟩ := hfg
  exact ⟨fun t => conj h (F t), fun t => conj_mem_diffeoGroup h ho hP (hF t), h.contMDiff.comp
    (hs.comp (contMDiff_fst.prodMk (h.symm.contMDiff.comp contMDiff_snd))), rfl, rfl⟩

private theorem map_diffeoCongr (h : S ≃ₘ⟮I, I'⟯ S') (ho : o.Preserves o' h) (hP : h '' P = P') :
    (Surface.smoothIsotopicToOne o P).map (diffeoCongr h ho hP).toMonoidHom =
      Surface.smoothIsotopicToOne o' P' := by
  refine le_antisymm ?_ fun g hg => ?_
  · rintro _ ⟨f, hf, rfl⟩
    have := isotopic_conj h ho hP hf
    rwa [map_one] at this
  · refine ⟨(diffeoCongr h ho hP).symm g, ?_, (diffeoCongr h ho hP).apply_symm_apply g⟩
    have := isotopic_conj h.symm ho.diffeomorph_symm (symm_image h hP) hg
    rwa [map_one] at this

/-- The **isomorphism of mapping class groups induced by a diffeomorphism** `h : S → S'` that
preserves orientation and carries the set `P` of marked points of `S` onto the set `P'` of marked
points of `S'`: the class of `f` goes to the class of `h ∘ f ∘ h⁻¹`.

See more: standard notion (B. Farb and D. Margalit, A Primer on Mapping Class Groups)
Convention: stated for oriented manifolds of any dimension, possibly with boundary and modelled on different spaces, as `Surface.Mod` is; the diffeomorphism need not be the identity on the boundary. -/
def congr (h : S ≃ₘ⟮I, I'⟯ S') (ho : o.Preserves o' h) (hP : h '' P = P') :
    Surface.Mod o P ≃* Surface.Mod o' P' :=
  QuotientGroup.congr (Surface.smoothIsotopicToOne o P) (Surface.smoothIsotopicToOne o' P')
    (diffeoCongr h ho hP) (map_diffeoCongr h ho hP)

end Published2.MappingClass
