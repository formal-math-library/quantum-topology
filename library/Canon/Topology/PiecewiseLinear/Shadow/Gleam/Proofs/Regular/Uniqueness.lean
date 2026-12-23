/-
Derived neighbourhoods of a full subcomplex in different triangulations.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SubdivisionExtension
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Transfer
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Centres

/-!
# Uniqueness of derived neighbourhoods

Two derived neighbourhoods of a subpolyhedron, full in two triangulations of one space, differ by
changes of centres in the two triangulations and in a common subdivision: at a level close to the
maximum both functions give the superlevel sets in the subdivision.

## Main results

* `HandleCalculus.exists_derivedNhd_subdivision`: level centres in a subdivision.
* `HandleCalculus.exists_bijOn_derivedNhd_of_full`: the bijection.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Filter Topology

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {T T₁ : SimplicialComplex ℝ E} {c c₁ d : Finset E → E} {X : Set E}

open Classical in
/-- The function one at the vertices in a set and zero at the others. -/
def setValue (X : Set E) (v : E) : ℝ := if v ∈ X then 1 else 0

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- On a face the function of a set is one exactly on the hull of the vertices in the set. -/
theorem vertexMap_setValue_eq_one_iff (hX : fullSet T X = X) {y : E} (hy : y ∈ T.space) :
    vertexMap T (setValue X) y = 1 ↔ y ∈ X := by
  classical
  constructor
  · intro h
    obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace T hy
    obtain ⟨hnn, -, hsum, hyeq⟩ := bary_spec ht (openFace_subset_convexHull t hyt)
    rw [vertexMap_eq_sum ht (openFace_subset_convexHull t hyt)] at h
    have hpos : ∀ v ∈ t, 0 < bary T v y := fun v hv ↦ (bary_pos_iff ht hyt v).2 hv
    have hall : ∀ v ∈ t, v ∈ X := by
      by_contra! hne
      obtain ⟨v, hv, hvX⟩ := hne
      have : ∑ w ∈ t, bary T w y • setValue X w < ∑ w ∈ t, bary T w y :=
        Finset.sum_lt_sum (fun w hw ↦ by
          unfold setValue
          split_ifs <;> simp [(hnn w).trans_eq rfl]) ⟨v, hv, by simp [setValue, hvX, hpos v hv]⟩
      rw [h, hsum] at this
      exact lt_irrefl _ this
    rw [← hX]
    exact mem_iUnion₂.2 ⟨t, ⟨ht, hall⟩, openFace_subset_convexHull t hyt⟩
  · intro h
    rw [← hX] at h
    obtain ⟨t, ⟨ht, htX⟩, hyt⟩ := mem_iUnion₂.1 h
    rw [vertexMap_eq_sum ht hyt, ← (bary_spec ht hyt).2.2.1]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [setValue, htX hv]

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The function of a set is at most one. -/
theorem vertexMap_setValue_le_one {y : E} (hy : y ∈ T.space) :
    vertexMap T (setValue X) y ≤ 1 := by
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
  obtain ⟨hnn, -, hsum, -⟩ := bary_spec ht hyt
  rw [vertexMap_eq_sum ht hyt, ← hsum]
  exact Finset.sum_le_sum fun w _ ↦ by
    unfold setValue
    split_ifs <;> simp [hnn w]

/-- In a finite subdivision, at a level close to the maximum, the level centres give the same
neighbourhoods of a full set and of the other vertices as in the complex.  They are kept inside
the set. -/
theorem exists_derivedNhd_subdivision (hT₁ : T₁.faces.Finite) (hc : IsCentreMap T c)
    (hc₁ : IsCentreMap T₁ c₁) (hsub : IsSubdivision T₁ T) (hX : fullSet T X = X) :
    ∃ d d₁, IsCentreMap T d ∧ IsCentreMap T₁ d₁ ∧
      (∀ r ∈ T.faces, (r : Set E) ⊆ X → d r = c r) ∧
      (∀ r ∈ T₁.faces, (r : Set E) ⊆ X → d₁ r = c₁ r) ∧
      derivedNhd T d X = derivedNhd T₁ d₁ X ∧ derivedNhd T d Xᶜ = derivedNhd T₁ d₁ Xᶜ := by
  classical
  let P₁ : E → ℝ := vertexMap T (setValue X)
  have hvT : ∀ v, {v} ∈ T₁.faces → v ∈ T.space := fun v hv ↦
    hsub.space_eq ▸ T₁.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp))
  have hone : ∀ v, {v} ∈ T₁.faces → v ∈ X → P₁ v = 1 := fun v hv ↦
    (vertexMap_setValue_eq_one_iff hX (hvT v hv)).2
  obtain ⟨θ, ⟨h0, h1⟩, hlt⟩ : ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ v, {v} ∈ T₁.faces → v ∉ X → P₁ v < θ := by
    have hfin : {v | {v} ∈ T₁.faces}.Finite := hT₁.preimage Finset.singleton_injective.injOn
    refine (Eventually.and (Ioo_mem_nhdsLT one_pos)
      ((eventually_all_finite hfin).2 fun v hv ↦ ?_)).exists
    by_cases hvX : v ∈ X
    · exact .of_forall fun _ h ↦ absurd hvX h
    · filter_upwards [Ioo_mem_nhdsLT ((vertexMap_setValue_le_one (hvT v hv)).lt_of_ne fun h ↦
        hvX ((vertexMap_setValue_eq_one_iff hX (hvT v hv)).1 h))] with θ h _ using h.1
  -- the two sides of the level
  have key : ∀ (K : SimplicialComplex ℝ E) (e : Finset E → E) (P : E → ℝ), IsCentreMap K e →
      (∀ r ∈ K.faces, (∃ a ∈ r, θ < P a) → (∃ b ∈ r, P b < θ) → vertexMap K P (e r) = θ) →
      (∀ v, {v} ∈ K.faces → v ∈ X → θ < P v) → (∀ v, {v} ∈ K.faces → v ∉ X → P v < θ) →
      derivedNhd K e X = {y ∈ K.space | θ ≤ vertexMap K P y} ∧
        derivedNhd K e Xᶜ = {y ∈ K.space | vertexMap K P y ≤ θ} := fun K e P he hlev h h' ↦ by
    have hne : ∀ v, {v} ∈ K.faces → P v ≠ θ := fun v hv ↦
      (em (v ∈ X)).elim (fun hX ↦ (h v hv hX).ne') fun hX ↦ (h' v hv hX).ne
    rw [← derivedNhd_eq_superlevel he hne hlev, ← derivedNhd_eq_sublevel he hne hlev]
    exact ⟨derivedNhd_congr fun v hv ↦
        ⟨h v hv, fun hθ ↦ by_contra fun hX ↦ (h' v hv hX).not_gt hθ⟩,
      derivedNhd_congr fun v hv ↦ ⟨h' v hv, fun hθ hX ↦ (h v hv hX).not_gt hθ⟩⟩
  obtain ⟨d, hd, hlev, hkeep⟩ := exists_levelCentres hc (setValue X) θ
  obtain ⟨d₁, hd₁, hlev₁, hkeep₁⟩ := exists_levelCentres hc₁ P₁ θ
  have e := key T d _ hd hlev (fun v _ hv ↦ by simpa [setValue, hv]) fun v _ hv ↦ by
    simpa [setValue, hv]
  have e₁ := key T₁ d₁ P₁ hd₁ hlev₁ (fun v hv hvX ↦ (hone v hv hvX).symm ▸ h1) hlt
  refine ⟨d, d₁, hd, hd₁, fun r _ h ↦ hkeep r (.inl fun v hv ↦ by simp [setValue, h hv, h1.le]),
    fun r hr h ↦ hkeep₁ r (.inl fun v hv ↦ ?_), ?_, ?_⟩
  · exact ((hone v (T₁.down_closed hr (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)) (h hv)).symm ▸ h1).le
  · rw [e.1, e₁.1, hsub.space_eq]
    ext y
    exact and_congr_right fun hy ↦ by rw [vertexMap_subdivision hsub _ (hsub.space_eq.symm ▸ hy)]
  · rw [e.2, e₁.2, hsub.space_eq]
    ext y
    exact and_congr_right fun hy ↦ by rw [vertexMap_subdivision hsub _ (hsub.space_eq.symm ▸ hy)]

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A map that is the identity on the faces where two systems of centres agree fixes a full set in
which they agree. -/
theorem eqOn_id_of_centres (hsub : IsSubdivision T₁ T) (hX : fullSet T X = X) {h : E → E}
    (hh : ∀ t ∈ T₁.faces, (∀ r ∈ T₁.faces, r ⊆ t → c r = d r) →
      EqOn h id (convexHull ℝ (t : Set E)))
    (hcd : ∀ r ∈ T₁.faces, (r : Set E) ⊆ X → c r = d r) : EqOn h id X := fun x hx ↦ by
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hX.superset hx)
  obtain ⟨t, ht, hxt⟩ := exists_face_mem_openFace T₁
    (hsub.space_eq.superset (T.convexHull_subset_space hs.1 hxs))
  obtain ⟨u, hu, htu⟩ := hsub.exists_openFace_subset ht
  have htX : (t : Set E) ⊆ X := fun v hv ↦ hX.subset (mem_biUnion
    (show u ∈ {u | u ∈ T.faces ∧ ↑u ⊆ X} from
      ⟨hu, coe_subset_of_mem_openFace hX hu (htu hxt) hx⟩)
    (convexHull_subset_of_openFace_subset htu (subset_convexHull ℝ _ hv)))
  exact hh t ht (fun r hr hrt ↦ hcd r hr ((Finset.coe_subset.2 hrt).trans htX))
    (openFace_subset_convexHull t hxt)

/-- Two derived neighbourhoods of a subpolyhedron full in two triangulations of one space differ
by an orientation preserving bijection of the space fixed on it. -/
theorem exists_bijOn_derivedNhd_of_full {n : ℕ} {W : SimplicialComplex ℝ E}
    (ω : W.Orientation (n + 1)) (hW : W.faces.Finite) (hWc : ∀ s ∈ W.faces, s.card ≤ n + 2)
    (hTs : T.space = W.space) (hT₁s : T₁.space = W.space) (hT : T.faces.Finite)
    (hT₁ : T₁.faces.Finite) (hX : fullSet T X = X) (hX₁ : fullSet T₁ X = X)
    (hc : IsCentreMap T c) (hc₁ : IsCentreMap T₁ c₁) :
    ∃ h : E → E, IsPiecewiseAffineBijOn h T.space T.space ∧
      h '' derivedNhd T c X = derivedNhd T₁ c₁ X ∧ EqOn h id X ∧ HasSign ω ω h T.space 1 := by
  have hspace : T₁.space = T.space := hT₁s.trans hTs.symm
  obtain ⟨S, S', hS, -, hsub, hsub', hfaces, -⟩ := exists_common_subdivisions hT hT₁ (φ := id)
    (hspace.symm ▸ (.of_affine (ContinuousAffineMap.id ℝ E) (bijOn_id _)))
  obtain rfl : S' = S := SimplicialComplex.ext (by simpa using hfaces)
  obtain ⟨e₀, he₀⟩ := GluingSpines.exists_isCentreMap S'
  obtain ⟨d, e, hd, he, hdc, hec, heq, -⟩ := exists_derivedNhd_subdivision hS hc he₀ hsub hX
  obtain ⟨d₁, e₁, hd₁, he₁, hdc₁, hec₁, heq₁, -⟩ :=
    exists_derivedNhd_subdivision hS hc₁ he₀ hsub' hX₁
  obtain ⟨h, hh, hsh, -, -, hN, hfix⟩ :=
    exists_bijOn_centres_hasSign ω hT hW hWc hTs.le hc hd
  obtain ⟨k, hk, hsk, -, -, hNk, hfixk⟩ := exists_bijOn_centres_hasSign ω hS hW hWc
    (hsub.space_eq.trans hTs).le he he₁
  obtain ⟨h₁, hh₁, hsh₁, -, -, hN₁, hfix₁⟩ :=
    exists_bijOn_centres_hasSign ω hT₁ hW hWc hT₁s.le hd₁ hc₁
  rw [hsub.space_eq] at hk hsk
  rw [hspace] at hh₁ hsh₁
  have hrefl : ∀ K : SimplicialComplex ℝ E, IsSubdivision K K := fun K ↦
    ⟨rfl, fun s hs ↦ ⟨s, hs, subset_convexHull ℝ _⟩⟩
  have h₀ := eqOn_id_of_centres (hrefl T) hX hfix fun r hr hrX ↦ (hdc r hr hrX).symm
  have hk₀ := eqOn_id_of_centres hsub hX hfixk fun r hr hrX ↦ by
    rw [hec r hr hrX, hec₁ r hr hrX]
  have h₁₀ := eqOn_id_of_centres (hrefl T₁) hX₁ hfix₁ hdc₁
  have hTW : T.space ⊆ W.space := hTs.le
  have hkh := HasSign.comp_bijOn hW hW hWc hWc hT hT hTW hTW hh hk.1 hsh hsk
  rw [one_mul] at hkh
  have hall := HasSign.comp_bijOn hW hW hWc hWc hT hT hTW hTW (hk.comp hh) hh₁.1 hkh hsh₁
  rw [one_mul] at hall
  refine ⟨h₁ ∘ k ∘ h, hh₁.comp (hk.comp hh), ?_, fun x hx ↦ ?_, hall⟩
  · rw [image_comp, image_comp, hN, heq, hNk, ← heq₁, hN₁]
  · simp only [Function.comp_apply, h₀ hx, hk₀ hx, h₁₀ hx, id_eq]

end HandleCalculus
