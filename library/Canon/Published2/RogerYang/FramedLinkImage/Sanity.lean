import Canon.Published2.RogerYang.FramedLinkImage
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.RogerYang.FramedKnot
import Canon.Skein.Algebra
import Canon.Skein.RogerYang

/-!
# Tests for framed links as generalized framed links

The image of a framed link respects stacking and isotopy, and it is empty only for the empty link.
For an open set without punctures, the images of its framed links are exactly the generalized framed
links that lie over it. The ring around the puncture of a plane is such an image.
-/

namespace Published2.RogerYang.FramedLinkImageSanity

open Set Function Skein Skein.RogerYang
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {f : F → Sbar}

/-- Stacking is respected: the image of `L₁` above `L₂` is the image of `L₁` above that of `L₂`. -/
theorem ofFramedLink_stack (hf : ContMDiff J (𝓡 2) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv J (𝓡 2) f x)) (hV : ∀ x, f x ∉ V)
    (L₁ L₂ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ofFramedLink hf hinj hd hV (L₁.stack L₂) =
      (ofFramedLink hf hinj hd hV L₁).stack (ofFramedLink hf hinj hd hV L₂) := by
  apply Subtype.ext
  change Prod.map f id '' (_ ∪ _) = Prod.map id _ '' (Prod.map f id '' _) ∪
    Prod.map id _ '' (Prod.map f id '' _)
  rw [image_union, image_image, image_image, image_image, image_image]
  rfl

/-- The image is empty only for the empty link. -/
theorem ofFramedLink_eq_empty_iff (hf : ContMDiff J (𝓡 2) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv J (𝓡 2) f x)) (hV : ∀ x, f x ∉ V)
    (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ofFramedLink hf hinj hd hV L = Link.empty V ↔ (L : Set (F × ℝ)) = ∅ :=
  ⟨fun h => image_eq_empty.1 (congrArg Subtype.val h), fun h => Subtype.ext (image_eq_empty.2 h)⟩

/-- Isotopic framed links have isotopic images. -/
theorem mk_ofFramedLink_eq (hf : ContMDiff J (𝓡 2) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv J (𝓡 2) f x)) (hV : ∀ x, f x ∉ V)
    {L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (h : L.IsotopicB L') :
    LinkClass.mk (ofFramedLink hf hinj hd hV L) = LinkClass.mk (ofFramedLink hf hinj hd hV L') := by
  induction h with
  | rel L L' h =>
    obtain ⟨n, G, hG, hb, h0, h1⟩ := h
    have hS (u : ℝ) : Prod.map f id '' bandSet (G u) = bandSystemSet
        (fun i p => Prod.map f id (G u i p)) (fun i : Fin 0 => i.elim0) := by
      rw [bandSystemSet, arcBandSet, iUnion_of_empty, union_empty, bandSet_comp]
    refine Quot.sound ⟨n, 0, fun u i p => Prod.map f id (G u i p), fun _ i => i.elim0,
      ⟨fun i => (hf.prodMap contMDiff_id).comp (hG i), fun i => i.elim0⟩, fun u hu =>
      isLinkParam_of_isBandFamily (isBandFamily_prodMap hf hinj hd (hb u hu)) ?_ _, ?_, ?_⟩
    · rintro _ ⟨i, s, t, -, rfl⟩
      exact hV _
    · exact (congrArg _ h0).trans (hS 0)
    · exact (congrArg _ h1).trans (hS 1)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The inclusion of an open subset has injective differential. -/
theorem injective_mfderiv_val (U : TopologicalSpace.Opens Sbar) (x : U) :
    Injective (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : U → Sbar) x) := by
  rw [Manifold.mfderiv_opens_subtype_val]
  exact injective_id

/-- For an open set `U` without punctures, the images of the framed links of `U × ℝ` are exactly the
generalized framed links that lie over `U`. -/
theorem exists_ofFramedLink_eq_iff (U : TopologicalSpace.Opens Sbar) (hU : ∀ x : U, (x : Sbar) ∉ V)
    (L : Link V) :
    (∃ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ), ofFramedLink contMDiff_subtype_val
      Subtype.val_injective (injective_mfderiv_val U) hU K = L) ↔ ∀ p ∈ L.1, p.1 ∈ U := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨K, rfl⟩ _ ⟨x, -, rfl⟩
    exact x.1.2
  · obtain ⟨n, m, c, a, hP, hL⟩ := L.2
    obtain ⟨hc, -, -, -, -, ha, -⟩ := hP
    have hm : m = 0 := by
      by_contra hm
      have h0 : ((0, 0) : ℝ × ℝ) ∈ bandRect := by constructor <;> constructor <;> norm_num
      let j : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      have hj : a j (0, 0) ∈ L.1 := hL ▸ Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ h0⟩)
      exact hU ⟨_, h _ hj⟩ ((ha j _ h0).2 (Or.inl rfl))
    subst hm
    have hL : L.1 = bandSet c := by
      rw [hL, bandSystemSet, arcBandSet, iUnion_of_empty, union_empty]
    let W : TopologicalSpace.Opens (Sbar × ℝ) := ⟨_, U.isOpen.preimage continuous_fst⟩
    obtain ⟨b, hb, hbc⟩ := hc.exists_opens (U := W) fun i s t ht =>
      h _ (hL ▸ ⟨i, s, t, ht, rfl⟩)
    let g : W → U × ℝ := fun p => (⟨p.1.1, p.2⟩, p.1.2)
    let g' : U × ℝ → W := fun p => ⟨(p.1.1, p.2), p.1.2⟩
    have hg : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ g :=
      (Manifold.contMDiff_opens_iff.2 (contMDiff_fst.comp contMDiff_subtype_val)).prodMk
        (contMDiff_snd.comp contMDiff_subtype_val)
    have hg' : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ g' :=
      Manifold.contMDiff_opens_iff.2 (contMDiff_subtype_val.prodMap contMDiff_id)
    have hgg : LeftInverse g' g := fun _ => rfl
    refine ⟨⟨bandSet fun i p => g (b i p), n, _, hb.comp_of_injOn hg hgg.injective.injOn
      (fun x _ => injective_mfderiv_of_leftInverse (hg.mdifferentiableAt (by simp))
        (hg'.mdifferentiableAt (by simp)) hgg) fun _ _ =>
      BoundarylessManifold.isInteriorPoint, rfl⟩, Subtype.ext ?_⟩
    rw [hL, ← image_val_bandSet hbc]
    change Prod.map Subtype.val id '' bandSet (fun i p => g (b i p)) = _
    rw [← bandSet_comp]
    exact bandSet_comp Subtype.val b

/-- The ring around the puncture of the plane comes from a framed link of the part without it. -/
theorem exists_ofFramedLink_eq_ring :
    ∃ (U : TopologicalSpace.Opens Plane.E2) (hU : ∀ x : U, (x : Plane.E2) ∉ {Plane.point 0 0})
      (K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)), (ofFramedLink contMDiff_subtype_val
        Subtype.val_injective (injective_mfderiv_val U) hU K).1 =
          bandSet fun _ : Fin 1 => Plane.ringBand fun _ => 2 := by
  obtain ⟨L, hL, h0, -⟩ := Plane.exists_knot
  let U : TopologicalSpace.Opens Plane.E2 := ⟨{Plane.point 0 0}ᶜ, isOpen_compl_singleton⟩
  obtain ⟨K, hK⟩ := (exists_ofFramedLink_eq_iff U (fun x => x.2) L).2 h0
  exact ⟨U, fun x => x.2, K, hK ▸ hL⟩

end Published2.RogerYang.FramedLinkImageSanity
