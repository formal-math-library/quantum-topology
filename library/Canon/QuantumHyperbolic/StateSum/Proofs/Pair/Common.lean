/-
A piecewise affine bijection of finite polyhedra gives a common subdivision.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex

/-!
# Common subdivisions

A piecewise affine bijection of the polyhedra of two finite complexes is affine on the faces of a
subdivision of the first whose image is a subdivision of the second.

## Main result

* `SpineCalculus.exists_common_subdivision_of_bijOn`
-/

noncomputable section

open Set Function Geometry Canon

namespace SpineCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open scoped Classical in
/-- **Common subdivision.**  A piecewise affine bijection of finite polyhedra is affine on the
faces of a subdivision, the images of which are the faces of a subdivision of the target. -/
theorem exists_common_subdivision_of_bijOn {K : SimplicialComplex ℝ E}
    {K' : SimplicialComplex ℝ F} {τ : E → F} (hK : K.faces.Finite) (hK' : K'.faces.Finite)
    (hpa : IsPiecewiseAffineOn τ K.space) (hbij : BijOn τ K.space K'.space) :
    ∃ (T : SimplicialComplex ℝ E) (T' : SimplicialComplex ℝ F),
      T.faces.Finite ∧ T'.faces.Finite ∧ IsSubdivision T K ∧ IsSubdivision T' K' ∧
      T'.faces = Finset.image τ '' T.faces ∧
      ∀ s ∈ T.faces, ∃ a : E →ᴬ[ℝ] F, EqOn τ a (convexHull ℝ (s : Set E)) := by
  obtain ⟨K₀, hK₀, hsub₀, haff⟩ := exists_subdivision_affineOn hK hpa
  have hinj : InjOn τ K₀.space := hsub₀.space_eq ▸ hbij.injOn
  obtain ⟨K₁, hK₁f, hK₁, hK₁sp⟩ := exists_imageComplex hK₀ haff
    (fun s hs => hinj.mono (K₀.convexHull_subset_space hs)) fun s hs t ht x hx y hy h =>
      ⟨t, ht, rfl,
        hinj (K₀.convexHull_subset_space hs hx) (K₀.convexHull_subset_space ht hy) h ▸ hy⟩
  rw [hsub₀.space_eq, hbij.image_eq] at hK₁sp
  -- a subdivision of both target complexes, read back through the map
  obtain ⟨T', hT', hsub', -, hcl⟩ := exists_subdivision hK' ∅ (hK'.union hK₁)
  have hface : ∀ u ∈ T'.faces, ∃ t ∈ K₁.faces, (u : Set F) ⊆ convexHull ℝ (t : Set F) := by
    intro u hu
    obtain ⟨y, hy⟩ := openFace_nonempty (SimplicialComplex.nonempty_of_mem_faces hu)
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1
      (hK₁sp.symm ▸ hsub'.space_eq ▸ openFace_subset_space hu hy : y ∈ K₁.space)
    have h := hcl {t} (singleton_subset_iff.2 (.inr ht)) u hu (.inr ⟨y, hy, by simpa using hyt⟩)
    exact ⟨t, ht, fun z hz => by simpa using h (subset_convexHull ℝ _ hz)⟩
  set θ := invFunOn τ K.space
  have hθτ : ∀ x ∈ K.space, θ (τ x) = x := fun x hx => hbij.injOn.leftInvOn_invFunOn hx
  have hθ : ∀ u ∈ T'.faces, ∃ s ∈ K₀.faces, (∃ b : F →ᴬ[ℝ] E,
      EqOn θ b (convexHull ℝ (u : Set F))) ∧ θ '' convexHull ℝ (u : Set F) ⊆
        convexHull ℝ (s : Set E) := by
    intro u hu
    obtain ⟨t, ht, hut⟩ := hface u hu
    obtain ⟨s, hs, rfl⟩ := hK₁f ▸ ht
    obtain ⟨a, ha⟩ := haff s hs
    have hus := convexHull_min hut (convex_convexHull ℝ _)
    obtain ⟨b, hb⟩ := exists_affine_interpolation (K₁.indep (hK₁f ▸ mem_image_of_mem _ hs)) θ
    have hsK : convexHull ℝ (s : Set E) ⊆ K.space :=
      hsub₀.space_eq ▸ K₀.convexHull_subset_space hs
    have hback : ∀ x ∈ convexHull ℝ (s : Set E), b (τ x) = x := fun x hx => by
      obtain ⟨w, hw, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hx
      rw [ha hx, affine_sum_smul a hw₁, affine_map_finsetSum b s hw₁ fun v => a v]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← ha (subset_convexHull ℝ _ hv), hb _ (Finset.mem_image_of_mem τ hv),
        hθτ v (hsK (subset_convexHull ℝ _ hv))]
    have himg : τ '' convexHull ℝ (s : Set E) =
        convexHull ℝ ((s.image τ : Finset F) : Set F) := by
      rw [ha.image_eq, Finset.coe_image,
        image_congr (fun v hv => ha (subset_convexHull ℝ (s : Set E) hv) : ∀ v ∈ (s : Set E),
          τ v = a v)]
      exact (a : E →ᵃ[ℝ] F).image_convexHull _
    refine ⟨s, hs, ⟨b, fun z hz => ?_⟩, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := himg.ge (hus hz)
      rw [hback x hx, hθτ x (hsK hx)]
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := himg.ge (hus hz)
      rwa [hθτ x (hsK hx)]
  have hθinj : InjOn θ K'.space := hbij.surjOn.rightInvOn_invFunOn.injOn
  have hT'K : ∀ u ∈ T'.faces, convexHull ℝ (u : Set F) ⊆ K'.space := fun u hu =>
    hsub'.space_eq ▸ T'.convexHull_subset_space hu
  obtain ⟨T, hTf, hT, hTsp⟩ := exists_imageComplex (f := θ) hT'
    (fun u hu => (hθ u hu).choose_spec.2.1)
    (fun u hu => hθinj.mono (hT'K u hu)) fun u hu v hv x hx y hy h =>
      ⟨v, hv, rfl, hθinj (hT'K u hu hx) (hT'K v hv hy) h ▸ hy⟩
  have hTK : T.space = K.space := by
    rw [hTsp, hsub'.space_eq, ← hbij.image_eq]
    exact (hbij.injOn.leftInvOn_invFunOn).image_image
  have hTsub : ∀ s ∈ T.faces, ∃ r ∈ K₀.faces, (s : Set E) ⊆ convexHull ℝ (r : Set E) := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := hTf ▸ hs
    obtain ⟨r, hr, -, hur⟩ := hθ u hu
    exact ⟨r, hr, fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact hur (mem_image_of_mem θ (subset_convexHull ℝ _ hy))⟩
  refine ⟨T, T', hT, hT', ⟨hTK, fun s hs => ?_⟩, hsub', ?_, fun s hs => ?_⟩
  · obtain ⟨r, hr, hsr⟩ := hTsub s hs
    obtain ⟨q, hq, hrq⟩ := hsub₀.exists_face r hr
    exact ⟨q, hq, hsr.trans (convexHull_min hrq (convex_convexHull ℝ _))⟩
  · rw [hTf, image_image]
    refine ((image_congr fun u hu => ?_).trans (image_id _)).symm
    rw [Finset.image_image, id]
    exact (Finset.image_congr fun y hy =>
      hbij.surjOn.rightInvOn_invFunOn (hT'K u hu (subset_convexHull ℝ _ hy))).trans Finset.image_id
  · obtain ⟨r, hr, hsr⟩ := hTsub s hs
    obtain ⟨a, ha⟩ := haff r hr
    exact ⟨a, ha.mono (convexHull_min hsr (convex_convexHull ℝ _))⟩

end SpineCalculus

end
