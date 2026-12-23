/-
Alexander's theorem on smooth spheres in three-space: proofs.
-/
import Canon.Port.Alexander.Statements
import Canon.Lemmas.Port.Knot.Alexander.Sphere

/-!
# Smooth spheres in three-space: proofs

The surfaces are handled in the coordinates `ℂ × ℝ` of `EuclideanSpace ℝ (Fin 3)`, in which the
slicing argument is written.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace Port

/-- The unit sphere of space is carried onto the image of an embedded sphere by the end of a
smooth ambient isotopy.

Route: `Port.Alexander.exists_isotopy_image_sphere`, by Alexander's induction on the generic
horizontal sections of the sphere with the plane Schoenflies theorem in each level, and the path
of orientation preserving diffeomorphisms of space to the identity through linear maps. The
sources cut a polyhedral or smooth sphere in the same way. -/
theorem exists_smoothAmbientIsotopic_image_sphere_proved
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hf : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ContDiffAt ℝ ∞ f x)
    (hinj : Set.InjOn f (sphere 0 1))
    (himm : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ v,
      ⟪x, v⟫ = 0 → fderiv ℝ f x v = 0 → v = 0) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) id g ∧
        g '' sphere 0 1 = f '' sphere 0 1 := by
  obtain ⟨Ψ, hΨ⟩ := Alexander.exists_isotopy_image_sphere hf hinj himm
  let D : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3) := fun t =>
    { toFun := Ψ.toFun t
      invFun := Ψ.invFun t
      left_inv := Ψ.left_inv t
      right_inv := Ψ.right_inv t
      contMDiff_toFun := (Ψ.smooth.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (Ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  refine ⟨Ψ.toFun 1, ⟨inferInstance, inferInstance, D, ?_, ?_, rfl⟩, hΨ⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact Ψ.smooth.contMDiff
  · exact Diffeomorph.ext fun x => Ψ.map_zero x

/-- A compact connected regular surface of space on which every simple closed curve separates is
carried onto the round unit sphere by a diffeomorphism of space.

Route: `Port.Alexander.isRoundable_of_separatedByCircles`, Alexander's induction on the generic
horizontal sections of the surface with the plane Schoenflies theorem in each level, in the
coordinates `Port.Knot.cylCoord`. -/
theorem exists_diffeomorph_image_eq_sphere_proved
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (hu : ContDiff ℝ ∞ u)
    (hregular : ∀ x, u x = 0 → fderiv ℝ u x ≠ 0)
    (S : Set (EuclideanSpace ℝ (Fin 3))) (hS : S = {x | u x = 0})
    (hcompact : IsCompact S) (hconnected : IsConnected S)
    (hseparated : ∀ C : Set S, Surface.IsSimpleClosedCurve C → ¬ IsPreconnected Cᶜ) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3))
      (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧ Φ '' S = sphere c r := by
  set L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := Knot.cylCoord
  have hmem : ∀ y : ℂ × ℝ, y ∈ L '' S ↔ u (L.symm y) = 0 := fun y => by
    rw [hS, ← L.apply_symm_apply y, L.injective.mem_set_image, L.symm_apply_apply]
    rfl
  have hd : Alexander.DefiningFunction (L '' S) :=
    { toFun := fun y => u (L.symm y)
      dom := univ
      isOpen_dom := isOpen_univ
      subset_dom := subset_univ _
      contDiffOn := (hu.comp L.symm.contDiff).contDiffOn
      mem_iff := fun y _ => hmem y
      fderiv_ne_zero := fun y hy h0 => hregular _ ((hmem y).1 hy) <| by
        have h := ((hu.differentiable (by simp) (L.symm y)).hasFDerivAt.comp y
          L.symm.hasFDerivAt).fderiv
        rw [show u ∘ ⇑L.symm = fun y => u (L.symm y) from rfl, h0] at h
        ext v
        simpa using (DFunLike.congr_fun h (L v)).symm }
  have hsep : Alexander.SeparatedByCircles (L '' S) := by
    intro γ hγ hinj hsub hpre
    have he : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 :=
      fun z => mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
    have hin : ∀ z : Circle, L.symm (γ z) ∈ S := fun z => by
      obtain ⟨x, hx, e⟩ := hsub (mem_image_of_mem γ (he z))
      rw [← e, L.symm_apply_apply]
      exact hx
    let c : Circle → S := fun z => ⟨L.symm (γ z), hin z⟩
    have hc : IsEmbedding c := by
      refine (Continuous.isClosedEmbedding (X := Circle) ?_ fun a b h => ?_).isEmbedding
      · exact (L.symm.continuous.comp
          (hγ.comp_continuous (f := fun z : Circle => (z : ℂ))
            continuous_subtype_val he)).subtype_mk _
      · exact Subtype.ext (hinj (he a) (he b) (L.symm.injective (congrArg Subtype.val h)))
    have himg : (fun x : S => L x) '' (range c)ᶜ = L '' S \ γ '' sphere 0 1 := by
      rw [image_compl_eq_range_sdiff_image (f := fun x : S => L x)
          (L.injective.comp Subtype.val_injective),
        show range (fun x : S => L x) = L '' S from (image_eq_range _ _).symm,
        ← range_comp, image_eq_range γ (sphere 0 1)]
      congr 1
    refine hseparated _ ⟨c, hc, rfl⟩
      ((L.toHomeomorph.isInducing.comp IsEmbedding.subtypeVal.isInducing).isPreconnected_image.1 ?_)
    rw [show ⇑L.toHomeomorph ∘ Subtype.val = fun x : S => L x from rfl, himg]
    exact hpre
  obtain ⟨Φ, hΦ⟩ := Alexander.isRoundable_of_separatedByCircles hd
    (hcompact.image L.continuous) (hconnected.image _ L.continuous.continuousOn) hsep
  refine ⟨L.toDiffeomorph.trans (Φ.symm.trans L.symm.toDiffeomorph), 0, 1, one_pos, ?_⟩
  rw [show ⇑(L.toDiffeomorph.trans (Φ.symm.trans L.symm.toDiffeomorph)) = L.symm ∘ Φ.symm ∘ L
    from rfl, image_comp, image_comp, ← hΦ, ← image_comp Φ.symm Φ]
  simp [← Knot.image_cylCoord_sphere, ← image_comp, Function.comp_def, L]

end Port

end
