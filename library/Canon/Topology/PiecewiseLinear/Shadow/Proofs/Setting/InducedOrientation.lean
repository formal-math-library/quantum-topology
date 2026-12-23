/-
The orientation that an oriented complex gives to a finer one.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Dichotomy

/-!
# Orientations of subdivisions

The signed volumes in an oriented complex orient every finer complex, and the identity keeps
orientations both ways.

## Main results

* `HandleCalculus.inducedOrientation`: the orientation of the finer complex.
* `HandleCalculus.hasSign_inducedOrientation`, `HandleCalculus.hasSign_inducedOrientation_symm`:
  the identity keeps orientations.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Canon
  Canon.Ends Canon.GluingSpines

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {n : ℕ}
  {T K : SimplicialComplex ℝ E}

/-- The top simplices of a finer complex have a signed volume, which is not zero. -/
theorem exists_volume_ne_zero (ω : K.Orientation n) (hKc : ∀ s ∈ K.faces, s.card ≤ n + 1)
    (hsub : ∀ s ∈ T.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E))
    {u : Fin (n + 1) → E} (hu : T.IsOrderedFace u) :
    ∃ c, ω.HasSignedVolume u c ∧ c ≠ 0 := by
  obtain ⟨t, ht, htc, htu⟩ := exists_coarse_top hKc (T.indep hu.2)
    (by rw [Finset.card_image_of_injective _ hu.1, Finset.card_fin]) (hsub _ hu.2)
  obtain ⟨c, hc⟩ := HandleCalculus.exists_hasSignedVolume ω ht htc fun i ↦
    htu _ (Finset.mem_image_of_mem u (Finset.mem_univ i))
  exact ⟨c, hc, hc.ne_zero_iff.2 (affineIndependent_of_isOrderedFace' hu)⟩

variable [FiniteDimensional ℝ E] {m : ℕ}

open Classical in
/-- The orientation of a finer complex: the sign of the signed volume. -/
def inducedOrientation (ω : K.Orientation (m + 1)) (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2)
    (hsub : ∀ s ∈ T.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    T.Orientation (m + 1) where
  toFun u := if h : T.IsOrderedFace u then
    (if 0 < (exists_volume_ne_zero ω hKc hsub h).choose then 1 else -1) else 0
  toFun_eq_zero u hu := dif_neg hu
  toFun_eq_one_or u hu := by
    rw [dif_pos hu]
    split_ifs <;> simp
  toFun_comp_perm u π := by
    have himg : Finset.univ.image (u ∘ π) = Finset.univ.image u := by
      rw [← Finset.image_image]
      simp
    have hiff : T.IsOrderedFace (u ∘ π) ↔ T.IsOrderedFace u :=
      ⟨fun h ↦ ⟨fun a b hab ↦ π.symm.injective (h.1 (by simpa using hab)), himg ▸ h.2⟩,
        fun h ↦ ⟨h.1.comp π.injective, himg.symm ▸ h.2⟩⟩
    by_cases hu : T.IsOrderedFace u
    · rw [dif_pos hu, dif_pos (hiff.2 hu)]
      obtain ⟨h₁, hne⟩ := (exists_volume_ne_zero ω hKc hsub hu).choose_spec
      obtain ⟨h₂, -⟩ := (exists_volume_ne_zero ω hKc hsub (hiff.2 hu)).choose_spec
      have hval := h₂.unique (hasSignedVolume_comp_perm h₁ π)
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e
      · simp only [e] at hval ⊢
        simp only [Units.val_one, Int.cast_one, one_mul] at hval ⊢
        rw [hval]
      · simp only [e] at hval ⊢
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
          at hval ⊢
        rw [hval]
        rcases lt_or_gt_of_ne hne with h | h <;> simp [h, h.not_gt]
    · rw [dif_neg hu, dif_neg (hiff.not.2 hu), mul_zero]
  opposite a b g hab _ ha hb := by
    rw [dif_pos ha, dif_pos hb]
    obtain ⟨h₁, -⟩ := (exists_volume_ne_zero ω hKc hsub ha).choose_spec
    obtain ⟨h₂, -⟩ := (exists_volume_ne_zero ω hKc hsub hb).choose_spec
    have hlt := signedVolume_mul_neg ha hb hab h₁ h₂
    rcases mul_neg_iff.1 hlt with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h', h.not_gt, h'.not_gt]

omit [FiniteDimensional ℝ E] in
/-- The identity keeps the orientations from the finer complex to the coarser. -/
theorem hasSign_inducedOrientation (ω : K.Orientation (m + 1)) (hT : T.faces.Finite)
    (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2)
    (hsub : ∀ s ∈ T.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    HasSign (inducedOrientation ω hKc hsub) ω id T.space 1 := by
  classical
  have hTc : ∀ s ∈ T.faces, s.card ≤ m + 2 := fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := hsub s hs
    exact card_le_of_cover (finite_singleton t) (by simpa using hKc t ht) (T.indep hs)
      (by simpa using convexHull_min hst (convex_convexHull ℝ _))
  refine hasSign_of_cover (C := T.faces) hT hTc (fun x hx ↦ hx) fun s hs hsc ↦ ?_
  let e := s.equivFinOfCardEq hsc
  let u : Fin (m + 2) → E := fun i ↦ (e.symm i : E)
  have hinj : Function.Injective u := Subtype.val_injective.comp e.symm.injective
  have himg : Finset.univ.image u = s :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ ↦ (e.symm i).2)
      (by rw [Finset.card_image_of_injective _ hinj]; simp [hsc])
  have hu : T.IsOrderedFace u := ⟨hinj, himg.symm ▸ hs⟩
  obtain ⟨hc, hne⟩ := (exists_volume_ne_zero ω hKc hsub hu).choose_spec
  obtain ⟨d, hd⟩ := HandleCalculus.exists_hasSignedVolume (inducedOrientation ω hKc hsub) hs hsc
    fun i ↦ subset_convexHull ℝ _ (e.symm i).2
  rw [← himg]
  refine hasSign_of_top (a := ContinuousAffineMap.id ℝ E) (fun _ _ ↦ rfl) hd hc ?_
  have hd' : d = (inducedOrientation ω hKc hsub).toFun u := hd.unique
    ⟨u, 1, hu, fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h],
      fun i ↦ by simp [Matrix.one_apply], fun i ↦ by simp [Matrix.one_apply, u], by simp⟩
  simp only [hd', inducedOrientation, dif_pos hu]
  split_ifs with h
  · simpa using h.le
  · simpa using not_lt.1 h

omit [FiniteDimensional ℝ E] in
/-- The identity keeps the orientations from the coarser complex to the finer. -/
theorem hasSign_inducedOrientation_symm (ω : K.Orientation (m + 1)) (hT : T.faces.Finite)
    (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2)
    (hsub : ∀ s ∈ T.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    HasSign ω (inducedOrientation ω hKc hsub) id T.space 1 :=
  (hasSign_inducedOrientation ω hT hKc hsub).symm (mapsTo_id _) fun _ _ ↦ rfl

end HandleCalculus
