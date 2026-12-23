/-
Tests for Whitney discs in general position.
-/
import Canon.Lemmas.Links3.FourManifold.ModelWhitneyDisc
import Canon.Published3.FourManifold.GenericWhitneyDisc

/-!
# Tests for Whitney discs in general position

* The Whitney disc of the plane and the bent plane of the model is in general position, also when a
  second sheet of the plane crosses it once.
* So is the Whitney disc of one surface that contains both planes, which pairs two double points.
* The disc is not in general position when the second sheet is tangent to the disc, or meets the
  boundary of the disc, or when infinitely many sheets cross it.
* The boundary of a disc in general position is embedded, and the disc does not return to it.
-/

namespace Published3.FourManifold
namespace GenericWhitneyDiscSanity

open Filter Set TopologicalFour TopologicalFour.Whitney
open scoped Manifold Topology

theorem mem_interior_bigon {z : ℝ × ℝ} :
    z ∈ interior FourManifold.bigon ↔ z.1 ^ 2 - 1 < z.2 ∧ z.2 < 0 := by
  rw [FourManifold.bigon, interior_bigon]
  rfl

/-- The Whitney disc of the two model surfaces is in general position. -/
theorem isGenericWhitneyDisc_model :
    IsGenericWhitneyDisc (twoSurfaces sheet) (twoSurfacesDisc sheet) := by
  have h : ∀ z ∈ FourManifold.bigon, ∀ a : ℝ × ℝ, 2 ≤ a.1 → sheet a ≠ ((z.1, 0, 0), z.2) := by
    intro z hz a ha he
    have h1 : a.1 = z.1 := congrArg (fun x : Space => x.1.1) he
    have h2 := hz.1.trans hz.2
    nlinarith
  have h' : ∀ z ∈ interior FourManifold.bigon, ∀ s : Σ _ : Bool, ℝ × ℝ,
      twoSurfaces sheet s.1 s.2 ≠ ((z.1, 0, 0), z.2) := fun z hz s hs => by
    obtain ⟨h1, h2⟩ := mem_interior_bigon.1 hz
    rcases twoSurfaces_eq hs with h0 | h0 | ⟨a, ha, h0, -⟩
    exacts [h2.ne h0.1, h1.ne' h0.1, h z (interior_subset hz) a ha h0]
  refine ⟨fun z hz => encard_sheetsAt_le hz ⟨false, (z.1, 0)⟩ ⟨true, (z.1, 0)⟩ ⟨true, 0⟩
    fun s hs => ?_, finite_empty.subset fun z ⟨hz, hne⟩ => hne
      (encard_sheetsAt_eq_one (interior_subset hz) (h' z hz)), fun z hz s hs he => ?_⟩
  · rcases twoSurfaces_eq hs with h0 | h0 | ⟨a, ha, h0, -⟩
    exacts [.inl h0, .inr (.inl h0), absurd h0 (h z hz a ha)]
  · rcases s with s | w
    · exact absurd he (h' z hz s)
    · exact absurd (congrArg Sum.inr (Subtype.ext (inr_mem_sheetsAt he))) hs

/-- It stays in general position when a second sheet crosses the disc once. -/
theorem isGenericWhitneyDisc_crossing :
    IsGenericWhitneyDisc (twoSurfaces crossingSheet) (twoSurfacesDisc crossingSheet) := by
  have hg : ∀ a z, crossingSheet a = ((z.1, 0, 0), z.2) → a = (3, 0) ∧ z = (0, -1 / 2) :=
    fun a z => crossingSheet_eq_iff.1
  refine ⟨fun z hz => encard_sheetsAt_twoSurfaces_le hg hz, finite_twoSurfaces hg,
    fun z hz s hs he => ?_⟩
  obtain ⟨h1, h2⟩ := mem_interior_bigon.1 hz
  rcases s with s | w
  · rcases twoSurfaces_eq he with h0 | h0 | ⟨a, -, h0, rfl⟩
    · exact absurd h0.1 h2.ne
    · exact absurd h0.1 h1.ne'
    · obtain ⟨rfl, -⟩ := hg a z h0
      exact (congrArg₂ (· ⊔ ·) (congrArg (fun L : ℝ × ℝ →L[ℝ] Space => L.range)
        (mfderiv_withSheet (by norm_num) (hasFDerivAt_crossingSheet _)))
        (congrArg (fun L : ℝ × ℝ →L[ℝ] Space => L.range) (mfderiv_disc z))).trans
          range_normalInclusion_sup
  · exact absurd (congrArg Sum.inr (Subtype.ext (inr_mem_sheetsAt he))) hs

/-- **Self-intersections.**  The Whitney disc of one surface that contains both planes pairs two of
its double points, and is in general position. -/
theorem isGenericWhitneyDisc_self :
    IsGenericWhitneyDisc (i := ()) (j := ()) (fun _ => withSheet bentSheet) oneSurfaceDisc := by
  have h : ∀ z ∈ interior FourManifold.bigon, ∀ s : Σ _ : Unit, ℝ × ℝ,
      withSheet bentSheet s.2 ≠ ((z.1, 0, 0), z.2) := fun z hz s hs => by
    obtain ⟨h1, h2⟩ := mem_interior_bigon.1 hz
    rcases oneSurface_eq hs with h0 | h0
    exacts [h2.ne h0.1, h1.ne' h0.1]
  refine ⟨fun z hz => encard_sheetsAt_le (F := fun s : Σ _ : Unit, ℝ × ℝ => withSheet bentSheet s.2)
    hz ⟨(), (z.1, 0)⟩ ⟨(), (z.1 + 5, 0)⟩ ⟨(), 0⟩ fun s hs => ?_, finite_empty.subset
      fun z ⟨hz, hne⟩ => hne (encard_sheetsAt_eq_one (interior_subset hz) (h z hz)),
    fun z hz s hs he => ?_⟩
  · rcases oneSurface_eq hs with h0 | h0
    exacts [.inl ⟨h0.1, congrArg (Sigma.mk ()) h0.2⟩,
      .inr (.inl ⟨h0.1, congrArg (Sigma.mk ()) h0.2⟩)]
  · rcases s with s | w
    · exact absurd he (h z hz s)
    · exact absurd (congrArg Sum.inr (Subtype.ext (inr_mem_sheetsAt he))) hs

/-- It is not in general position when a second sheet touches the disc. -/
theorem not_isGenericWhitneyDisc_tangent :
    ¬ IsGenericWhitneyDisc (twoSurfaces tangentSheet) (twoSurfacesDisc tangentSheet) := by
  intro h
  have hz : ((0, -1 / 2) : ℝ × ℝ) ∈ interior FourManifold.bigon :=
    mem_interior_bigon.2 (by norm_num)
  have h1 := h.transverse ⟨_, interior_subset hz⟩ hz (Sum.inl ⟨false, (3, 0)⟩) (by simp)
    ((withSheet_of_le _ (by norm_num)).trans (tangentSheet_eq_iff.2 ⟨rfl, rfl⟩))
  have h2 : discInclusion.range ⊔ discInclusion.range = ⊤ := (congrArg₂ (· ⊔ ·)
    (congrArg (fun L : ℝ × ℝ →L[ℝ] Space => L.range)
      (mfderiv_withSheet (by norm_num) hasFDerivAt_tangentSheet))
    (congrArg (fun L : ℝ × ℝ →L[ℝ] Space => L.range) (mfderiv_disc _))).symm.trans h1
  rw [sup_idem] at h2
  obtain ⟨x, hx⟩ := h2.symm ▸ Submodule.mem_top (x := (((0, 1, 0), 0) : Space))
  exact zero_ne_one (congrArg (fun y : Space => y.1.2.1) hx)

/-- It is not in general position when a second sheet passes through its boundary. -/
theorem not_isGenericWhitneyDisc_arc :
    ¬ IsGenericWhitneyDisc (twoSurfaces arcSheet) (twoSurfacesDisc arcSheet) := by
  intro h
  have hz : ((0, 0) : ℝ × ℝ) ∈ FourManifold.bigon := by simp [FourManifold.bigon]
  have h1 := h.encard_le _ hz
  have h2 : ({Sum.inl ⟨false, (0, 0)⟩, Sum.inl ⟨false, (3, 0)⟩, Sum.inr ⟨_, hz⟩} :
      Set ((Σ _ : Bool, ℝ × ℝ) ⊕ FourManifold.bigon)).encard = 3 :=
    encard_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
  refine absurd (h2.symm.le.trans ((encard_le_encard ?_).trans h1)) (by norm_num)
  rintro _ (rfl | rfl | rfl)
  · exact withSheet_of_lt _ _ (by norm_num)
  · exact (withSheet_of_le _ (by norm_num)).trans
      (by simp [arcSheet, discMap, twoSurfacesDisc, modelWhitneyDisc])
  · rfl

/-- It is not in general position when infinitely many sheets cross it. -/
theorem not_isGenericWhitneyDisc_many :
    ¬ IsGenericWhitneyDisc (twoSurfaces manySheets) (twoSurfacesDisc manySheets) := by
  intro h
  refine infinite_of_injective_forall_mem (f := fun n : ℕ => ((0, -1 / (n + 2 : ℝ)) : ℝ × ℝ))
    (fun m n hmn => ?_) (fun n => ?_) h.finite
  · have h1 := congrArg Prod.snd hmn
    simp only at h1
    field_simp at h1
    exact_mod_cast (by linarith : (m : ℝ) = n)
  · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hz : ((0, -1 / (n + 2 : ℝ)) : ℝ × ℝ) ∈ interior FourManifold.bigon := by
      refine mem_interior_bigon.2 ⟨?_, div_neg_of_neg_of_pos (by norm_num) (by linarith)⟩
      rw [lt_div_iff₀ (by linarith)]
      simp only
      linarith
    refine ⟨hz, fun h1 => ?_⟩
    obtain ⟨s, hs⟩ := encard_eq_one.1 h1
    have h2 : Sum.inr ⟨_, interior_subset hz⟩ ∈ ({s} : Set _) := hs ▸ rfl
    have h3 : Sum.inl (⟨false, (n + 5 / 2, 0)⟩ : Σ _ : Bool, ℝ × ℝ) ∈ ({s} : Set _) := by
      have hfl : ⌊(n + 5 / 2 : ℝ)⌋ = (n + 2 : ℕ) :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [← hs]
      refine (withSheet_of_le _ (by simp only; linarith)).trans (manySheets_eq_iff.2 ?_)
      rw [hfl]
      exact ⟨Prod.ext (by push_cast; ring) rfl, Prod.ext rfl (by push_cast; rfl)⟩
    exact Sum.inr_ne_inl (h2.trans h3.symm)

section Boundary

variable {ES HS E H M ι : Type*} {S : ι → Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
  [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [∀ i, TopologicalSpace (S i)]
  [∀ i, ChartedSpace HS (S i)] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : ∀ i, S i → M} {i j : ι}
  {p p' : S i × S j} {W : WhitneyDisc IS IS I (f i) (f j) p p'}

/-- At a corner two different sheets of the surfaces meet. -/
theorem strip_ne {t : ℝ} (ht : t ^ 2 = 1) :
    (⟨i, W.stripA (t, 0)⟩ : Σ i, S i) ≠ ⟨j, W.stripB (t, 0)⟩ := by
  intro h
  obtain rfl : i = j := congrArg Sigma.fst h
  have h1 : W.stripA (t, 0) = W.stripB (t, 0) := eq_of_heq (Sigma.mk.inj h).2
  have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  have hA := W.arcA_subset t ht'
  have hB := W.arcB_subset t ht'
  obtain ⟨V, hV, hVc, hinj⟩ := W.exists_injOn
  have hu : Tendsto (fun u : ℝ => ((t, u) : ℝ × ℝ)) (𝓝[≠] 0) (𝓝 (t, 0)) :=
    (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun u : ℝ => W.stripA (t, u)) (𝓝[≠] 0) (𝓝 (W.stripB (t, 0))) :=
    h1 ▸ ((W.stripA.continuousAt hA).tendsto.comp hu)
  have hb : Tendsto (fun u : ℝ => W.stripB.symm (W.stripA (t, u))) (𝓝[≠] 0) (𝓝 (t, 0)) := by
    have h2 := (W.stripB.continuousAt_symm (W.stripB.map_source hB)).tendsto.comp hs
    rwa [W.stripB.left_inv hB] at h2
  have h3 : Tendsto (fun u : ℝ => (((t, u, 0), 0) : (ℝ × ℝ × ℝ) × ℝ)) (𝓝[≠] 0)
      (𝓝 ((t, 0, 0), 0)) :=
    (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun b : ℝ × ℝ => (((b.1, 0, b.2), b.1 ^ 2 - 1) : (ℝ × ℝ × ℝ) × ℝ))
      (𝓝 (t, 0)) (𝓝 ((t, 0, 0), t ^ 2 - 1)) := Continuous.tendsto' (by fun_prop) _ _ rfl
  obtain ⟨u, ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, hu0⟩ := (((((hu.eventually
    (W.stripA.open_source.mem_nhds hA)).and (hs.eventually (W.stripB.open_target.mem_nhds
      (W.stripB.map_source hB)))).and (h3.eventually (hV.mem_nhds (hVc t ht').1))).and
        ((h4.comp hb).eventually (hV.mem_nhds (hVc t ht').2))).and self_mem_nhdsWithin).exists
  have h9 := (W.eq_plane _ h5).2.symm.trans ((congrArg (f i) (W.stripB.right_inv h6).symm).trans
    (W.eq_bentPlane _ (W.stripB.map_target h6)).2)
  exact hu0 (congrArg (fun x : Space => x.1.2.1) (hinj h7 h8 h9))

/-- A disc in general position has an embedded boundary, to which it does not return. -/
theorem eq_of_discMap_eq (h : IsGenericWhitneyDisc f W) {z w : ℝ × ℝ} (hz : z ∈ FourManifold.bigon)
    (hz' : z ∉ interior FourManifold.bigon) (hw : w ∈ FourManifold.bigon)
    (he : discMap f W w = discMap f W z) : w = z := by
  by_contra hne
  have h1 := h.encard_le z hz
  have ht : z.1 ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2
    (by nlinarith [hz.1, hz.2]))
  set T := sheetMap f W ⁻¹' {discMap f W z}
  have hA : z.2 = 0 → Sum.inl ⟨i, W.stripA (z.1, 0)⟩ ∈ T := fun h0 =>
    (W.eq_plane _ (W.arcA_subset _ ht)).2.trans (by rw [discMap, h0])
  have hB : z.2 = z.1 ^ 2 - 1 → Sum.inl ⟨j, W.stripB (z.1, 0)⟩ ∈ T := fun h0 =>
    (W.eq_bentPlane _ (W.arcB_subset _ ht)).2.trans (by rw [discMap, h0])
  let d₁ : (Σ i, S i) ⊕ FourManifold.bigon := Sum.inr ⟨z, hz⟩
  let d₂ : (Σ i, S i) ⊕ FourManifold.bigon := Sum.inr ⟨w, hw⟩
  have hd : d₁ ≠ d₂ := by simpa [d₁, d₂] using Ne.symm hne
  have h3 : ∀ x : Σ i, S i, ({Sum.inl x, d₁, d₂} : Set ((Σ i, S i) ⊕ FourManifold.bigon)).encard =
      3 := fun x => encard_eq_three.2 ⟨_, d₁, d₂, by simp [d₁], by simp [d₂], hd, rfl⟩
  have hsub : ∀ x, Sum.inl x ∈ T → {Sum.inl x, d₁, d₂} ⊆ T := by
    rintro x hx _ (rfl | rfl | rfl)
    exacts [hx, rfl, he]
  by_cases h1A : z.2 = 0
  · by_cases h1B : z.2 = z.1 ^ 2 - 1
    · have h4 := encard_insert_of_notMem
        (a := (Sum.inl ⟨i, W.stripA (z.1, 0)⟩ : (Σ i, S i) ⊕ FourManifold.bigon))
        (s := {Sum.inl ⟨j, W.stripB (z.1, 0)⟩, d₁, d₂})
        (by simpa [d₁, d₂] using strip_ne (W := W) (t := z.1) (by linarith))
      rw [h3] at h4
      have h5 := h4.symm.le.trans ((encard_le_encard
        (insert_subset (hA h1A) (hsub _ (hB h1B)))).trans h1)
      rw [if_pos (by linarith)] at h5
      norm_num at h5
    · have h5 := (h3 _).symm.le.trans ((encard_le_encard (hsub _ (hA h1A))).trans h1)
      rw [if_neg fun h => h1B (by linarith)] at h5
      norm_num at h5
  · have h1B : z.2 = z.1 ^ 2 - 1 := by
      by_contra h0
      exact hz' (mem_interior_bigon.2 ⟨hz.1.lt_of_ne' h0, hz.2.lt_of_ne h1A⟩)
    have h5 := (h3 _).symm.le.trans ((encard_le_encard (hsub _ (hB h1B))).trans h1)
    rw [if_neg fun h => h1A (by linarith)] at h5
    norm_num at h5

end Boundary

end GenericWhitneyDiscSanity
end Published3.FourManifold
