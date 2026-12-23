import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Published2.MappingClass.Congr
import Canon.Surface.DehnTwist

/-!
# Tests for the isomorphism of mapping class groups induced by a diffeomorphism

* The class of `f` goes to the class of `h ∘ f ∘ h⁻¹`.
* The identity induces the identity and composites induce composites.
* A diffeomorphism of the surface itself induces conjugation by its own class.
* It carries a Dehn twist about `c` to a Dehn twist about the image of `c`.
* On the torus a matrix `A` of `SL(2, ℤ)` induces `B ↦ A * B * A⁻¹`, which is not the identity.
* The exchange of the two factors of the torus reverses the orientation.  For the two opposite
  orientations it carries the twist of the first factor to the twist of the second.
-/

noncomputable section

namespace Published2.MappingClass.CongrSanity

open scoped Manifold ContDiff
open Set Topology

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
  {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  [TopologicalSpace S''] [ChartedSpace H'' S''] [IsManifold I'' ∞ S'']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'}
  {o'' : Manifold.Orientation I'' S''} {P : Set S} {P' : Set S'} {P'' : Set S''}

/-- The isomorphism on representatives: the class of `f` goes to the class of `h ∘ f ∘ h⁻¹`. -/
theorem congr_mk (h : S ≃ₘ⟮I, I'⟯ S') (ho : o.Preserves o' h) (hP : h '' P = P')
    (f : Surface.diffeoGroup o P) :
    congr h ho hP (QuotientGroup.mk f) =
      QuotientGroup.mk ⟨(h.toHomeomorph.symm.trans f).trans h.toHomeomorph,
        conj_mem_diffeoGroup h ho hP f.2⟩ :=
  rfl

/-- The isomorphism on representatives: if `g ∘ h = h ∘ f`, the class of `f` goes to the class
of `g`. -/
theorem congr_mk_eq (h : S ≃ₘ⟮I, I'⟯ S') (ho : o.Preserves o' h) (hP : h '' P = P')
    (f : Surface.diffeoGroup o P) (g : Surface.diffeoGroup o' P')
    (hfg : ∀ x, (g : S' ≃ₜ S') (h x) = h ((f : S ≃ₜ S) x)) :
    congr h ho hP (QuotientGroup.mk f) = QuotientGroup.mk g := by
  refine (congr_mk h ho hP f).trans (congrArg _ (Subtype.ext (Homeomorph.ext fun x => ?_)))
  change h ((f : S ≃ₜ S) (h.symm x)) = _
  rw [← hfg, h.apply_symm_apply]

/-- The identity induces the identity. -/
theorem congr_refl (φ : Surface.Mod o P) :
    congr (Diffeomorph.refl I S ∞) o.preserves_diffeomorph_refl (image_id P) φ = φ := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact congr_mk_eq _ _ _ f f fun _ => rfl

/-- Composites induce composites. -/
theorem congr_trans (h : S ≃ₘ⟮I, I'⟯ S') (ho : o.Preserves o' h) (hP : h '' P = P')
    (k : S' ≃ₘ⟮I', I''⟯ S'') (ko : o'.Preserves o'' k) (kP : k '' P' = P'')
    (hkP : h.trans k '' P = P'') (φ : Surface.Mod o P) :
    congr (h.trans k) (ho.diffeomorph_trans ko) hkP φ = congr k ko kP (congr h ho hP φ) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rw [congr_mk h, congr_mk k]
  refine congr_mk_eq _ _ _ f _ fun x => ?_
  change k (h ((f : S ≃ₜ S) (h.symm (k.symm (k (h x)))))) = _
  rw [k.symm_apply_apply, h.symm_apply_apply]
  rfl

/-- A diffeomorphism `h` of the marked surface itself induces the inner automorphism of its
class: `φ ↦ [h] φ [h]⁻¹`. -/
theorem congr_eq_conj (h : S ≃ₘ⟮I, I⟯ S) (ho : o.Preserves o h) (hP : h '' P = P)
    (g : Surface.diffeoGroup o P) (hg : ∀ x, (g : S ≃ₜ S) x = h x) (φ : Surface.Mod o P) :
    congr h ho hP φ =
      (QuotientGroup.mk g : Surface.Mod o P) * φ * (QuotientGroup.mk g : Surface.Mod o P)⁻¹ := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  refine congr_mk_eq h ho hP f (g * f * g⁻¹) fun x => ?_
  change (g : S ≃ₜ S) ((f : S ≃ₜ S) ((g : S ≃ₜ S).symm (h x))) = _
  rw [← hg, ← hg, Homeomorph.symm_apply_apply]

/-- A Dehn twist about `c` goes to a Dehn twist about the image of `c`. -/
theorem isDehnTwist_congr [T2Space S] [T2Space S'] (h : S ≃ₘ⟮I, I'⟯ S') (ho : o.Preserves o' h)
    (hP : h '' P = P') {c : Set S} {φ : Surface.Mod o P} (hφ : Surface.IsDehnTwist o P c φ) :
    Surface.IsDehnTwist o' P' (h '' c) (congr h ho hP φ) := by
  obtain ⟨e, f, he, hs, heo, heP, rfl, hfe, hf, rfl⟩ := hφ
  refine ⟨h ∘ e, ⟨_, conj_mem_diffeoGroup h ho hP f.2⟩, h.toHomeomorph.isEmbedding.comp he,
    h.contMDiff.comp hs, fun p => ?_, ?_, image_comp _ _ _, fun p => ?_, fun x hx => ?_,
    (congr_mk h ho hP f).symm⟩
  · exact Manifold.Orientation.PreservesAt.comp (ho (e p)) (heo p)
      (h.mdifferentiable (by simp) _) (hs.mdifferentiableAt (by simp))
  · rw [← hP, range_comp]
    exact (disjoint_image_iff h.injective).2 heP
  · change h ((f : S ≃ₜ S) (h.symm (h (e p)))) = _
    rw [h.symm_apply_apply, hfe]
    rfl
  · change h ((f : S ≃ₜ S) (h.symm x)) = x
    rw [hf _ fun ⟨p, hp⟩ => hx ⟨p, by simp [hp]⟩, h.apply_symm_apply]

/-! ### The torus -/

/-- On the torus the diffeomorphism `h` of the matrix `A`, which is
`(z, w) ↦ (z ^ A 0 0 * w ^ A 0 1, z ^ A 1 0 * w ^ A 1 1)`, sends the class of `B` to the class of
`A * B * A⁻¹`. -/
theorem congr_modHom (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : (Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle))
    (hA : ∀ x, (Torus.slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle) x = h x)
    (ho : o.Preserves o h) :
    congr h ho (image_empty _) (Torus.modHom o B) = Torus.modHom o (A * B * A⁻¹) := by
  rw [congr_eq_conj _ _ _ (Torus.slDiffeo o A) hA, map_mul, map_mul, map_inv]
  rfl

/-- The cat map, `(z, w) ↦ (z ^ 2 * w, z * w)`, moves the class of the twist `(z, w) ↦ (z * w, w)`
to another one. -/
theorem exists_congr_ne (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ (h : (Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle))
      (ho : o.Preserves o h), congr h ho (image_empty _) (Torus.modHom o Torus.twistMatrix) ≠
        Torus.modHom o Torus.twistMatrix := by
  let f := Torus.slDiffeo o Torus.catMatrix
  refine ⟨⟨(f : Circle × Circle ≃ₜ Circle × Circle).toEquiv, Surface.contMDiff_of_mem_diffeoGroup f.2,
    Surface.contMDiff_symm_of_mem_diffeoGroup f.2⟩, f.2.1.1.2.2, ?_⟩
  rw [congr_modHom o Torus.catMatrix _ _ fun _ => rfl]
  intro h
  have h1 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ => A.1 1 0)
    (Torus.modHom_injective _ h)
  revert h1
  decide

/-- The exchange of the two factors of the torus. -/
def exchange : (Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) where
  toEquiv := Equiv.prodComm _ _
  contMDiff_toFun := contMDiff_snd.prodMk contMDiff_fst
  contMDiff_invFun := contMDiff_snd.prodMk contMDiff_fst

/-- The exchange of the two factors carries the class of `(z, w) ↦ (z * w, w)` for one orientation
of the torus to the class of `(z, w) ↦ (z, z * w)` for the other orientation. -/
theorem congr_exchange :
    congr exchange Surface.reverses_torusOrientation_swap (image_empty _)
      (Torus.modHom Surface.torusOrientation Torus.twistMatrix) =
        Torus.modHom (-Surface.torusOrientation) Torus.twistMatrix.transpose := by
  refine congr_mk_eq _ _ _ _ _ fun x => ?_
  change (Torus.slDiffeo _ _ : Circle × Circle ≃ₜ Circle × Circle) (x.2, x.1) =
    ((Torus.slDiffeo _ _ : Circle × Circle ≃ₜ Circle × Circle) x).swap
  rw [Torus.slDiffeo_twistMatrix_apply, Torus.slDiffeo_apply]
  simp [Torus.twistMatrix, Matrix.SpecialLinearGroup.transpose, mul_comm]

end Published2.MappingClass.CongrSanity

end
