/-
The mapping torus of a punctured surface and the compact mapping torus of the complement of the
discs round the punctures.
-/
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Lemmas.Topology.MappingTorus.Restrict
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.PeripheralTori
import Canon.TopManifold.Boundary

/-!
# The exterior of the punctures in the mapping torus

Let `f` permute discs round the punctures rigidly, and let `M` be the mapping torus of the
restriction to the complement of the open discs.  Then `M` is a retract of the mapping torus of
`f`, by the radial retraction, with the boundary going to the tori round the punctures and back,
and the interior of `M` is homeomorphic to the mapping torus of `f`, by squeezing radially.

## Main results

* `FareySet.exists_exterior_comparison`
-/

open Set Function Topology Metric

noncomputable section

namespace FareySet

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {k : ℕ} {j : S → Y}
  {D : Fin k → EuclideanSpace ℝ (Fin 2) → Y}

/-- **Maps radial in the discs.** A continuous change of the parameters outside the radius `a`
which is the identity from the radius two on defines a map of the surface. -/
theorem exists_discMap [T2Space Y] (hje : IsOpenEmbedding j) (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i i' => Disjoint (range (D i)) (range (D i')))
    (hj : range j = (range fun i => D i 0)ᶜ) {a : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : ContinuousOn g {v | v ≠ 0 ∧ a < ‖v‖}) (hg0 : ∀ v, v ≠ 0 → g v ≠ 0)
    (hid : ∀ v, 2 ≤ ‖v‖ → g v = v) :
    ∃ h : S → S, ContinuousOn h {s | ∀ i v, j s = D i v → a < ‖v‖} ∧
      (∀ i s v, j s = D i v → j (h s) = D i (g v)) ∧
      ∀ s, (∀ i v, ‖v‖ ≤ 2 → j s ≠ D i v) → h s = s := by
  classical
  have hne : ∀ {i s v}, j s = D i v → v ≠ 0 := fun {i s v} h h0 => by
    have hr : j s ∈ range j := mem_range_self s
    rw [hj] at hr
    exact hr ⟨i, (h.trans (by rw [h0])).symm⟩
  have huniq : ∀ {i i' v v'}, D i v = D i' v' → i = i' ∧ v = v' := fun {i i' v v'} h => by
    obtain rfl : i = i' := by_contra fun hne' =>
      disjoint_left.1 (hdisj hne') ⟨_, rfl⟩ ⟨_, h.symm⟩
    exact ⟨rfl, (hD i).injective h⟩
  have hex : ∀ s i v, j s = D i v → ∃ s', j s' = D i (g v) := fun s i v h =>
    IdealTriangulation.mem_range_of_ne_zero hD hdisj hj i (hg0 v (hne h))
  let h : S → S := fun s => if hs : ∃ p : Fin k × EuclideanSpace ℝ (Fin 2), j s = D p.1 p.2 then
    (hex s _ _ hs.choose_spec).choose else s
  have hon : ∀ i s v, j s = D i v → j (h s) = D i (g v) := fun i s v hsv => by
    have hs : ∃ p : Fin k × EuclideanSpace ℝ (Fin 2), j s = D p.1 p.2 := ⟨(i, v), hsv⟩
    simp only [h, dif_pos hs]
    obtain ⟨hi, hv⟩ := huniq (hs.choose_spec.symm.trans hsv)
    rw [(hex s _ _ hs.choose_spec).choose_spec, hi, hv]
  have hoff : ∀ s, (∀ i v, ‖v‖ ≤ 2 → j s ≠ D i v) → h s = s := fun s hs => by
    by_cases hp : ∃ p : Fin k × EuclideanSpace ℝ (Fin 2), j s = D p.1 p.2
    · obtain ⟨⟨i, v⟩, hsv⟩ := hp
      refine hje.injective ((hon i s v hsv).trans ?_)
      rw [hid v (le_of_lt (not_le.1 fun hv => hs i v hv hsv)), hsv]
    · simp only [h, dif_neg hp]
  refine ⟨h, fun s hs => ?_, hon, hoff⟩
  by_cases hp : ∃ i, j s ∈ range (D i)
  · obtain ⟨i, v, hv⟩ := hp
    have hU : IsOpen (j ⁻¹' range (D i)) := (hD i).isOpen_range.preimage hje.continuous
    refine ContinuousAt.continuousWithinAt ?_
    rw [hje.isEmbedding.isInducing.continuousAt_iff]
    let e := (hD i).isEmbedding.toHomeomorph
    have hfor : ∀ t : j ⁻¹' range (D i), j (h t) = D i (g (e.symm ⟨_, t.2⟩)) := fun t =>
      hon i t _ (congrArg Subtype.val (e.apply_symm_apply ⟨_, t.2⟩)).symm
    have hval : ContinuousAt (fun t : j ⁻¹' range (D i) => j (h t)) ⟨s, v, hv⟩ := by
      rw [funext hfor]
      refine (hD i).continuous.continuousAt.comp (ContinuousAt.comp ?_
        (e.symm.continuous.comp ((hje.continuous.comp continuous_subtype_val).subtype_mk _)
          ).continuousAt)
      have hve : e.symm ⟨j s, v, hv⟩ = v := (hD i).injective
        ((congrArg Subtype.val (e.apply_symm_apply ⟨j s, v, hv⟩)).trans hv.symm)
      show ContinuousAt g (e.symm ⟨j s, v, hv⟩)
      rw [hve]
      exact hg.continuousAt ((isOpen_ne.inter (isOpen_lt continuous_const continuous_norm)).mem_nhds
        ⟨hne hv.symm, hs i v hv.symm⟩)
    exact (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (g := fun t => j (h t))).1 hval
  · push Not at hp
    have hK : IsClosed (⋃ i, D i '' closedBall 0 2) := isClosed_iUnion_of_finite fun i =>
      ((isCompact_closedBall 0 2).image (hD i).continuous).isClosed
    have hmem : s ∈ j ⁻¹' (⋃ i, D i '' closedBall 0 2)ᶜ := fun h' => by
      obtain ⟨i, w, -, hw⟩ := mem_iUnion.1 h'
      exact hp i ⟨w, hw⟩
    refine (continuousAt_id.congr ?_).continuousWithinAt
    filter_upwards [(hK.isOpen_compl.preimage hje.continuous).mem_nhds hmem] with t ht
    exact (hoff t fun i w hw e => ht (mem_iUnion.2 ⟨i, w, mem_closedBall_zero_iff.2 hw, e.symm⟩)).symm

omit [TopologicalSpace Y] in
/-- A map radial in the discs commutes with a map permuting them rigidly. -/
theorem discMap_comm (hje : Injective j) (hmem : ∀ i v, v ≠ 0 → D i v ∈ range j)
    (hne : ∀ s i, j s ≠ D i 0) {f : S ≃ₜ S} {σ : Equiv.Perm (Fin k)}
    (hf : ∀ i s v, ‖v‖ ≤ 2 → j s = D i v → j (f s) = D (σ i) v)
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {h : S → S}
    (hle : ∀ v, ‖v‖ ≤ 2 → ‖g v‖ ≤ 2) (hon : ∀ i s v, j s = D i v → j (h s) = D i (g v))
    (hoff : ∀ s, (∀ i v, ‖v‖ ≤ 2 → j s ≠ D i v) → h s = s) (s : S) : h (f s) = f (h s) := by
  by_cases hs : ∃ i v, ‖v‖ ≤ 2 ∧ j s = D i v
  · obtain ⟨i, v, hv, hsv⟩ := hs
    refine hje ((hon _ _ _ (hf i s v hv hsv)).trans ?_)
    exact (hf i (h s) (g v) (hle v hv) (hon i s v hsv)).symm
  · push Not at hs
    rw [hoff s hs, hoff]
    intro i v hv e
    obtain ⟨t, ht⟩ := hmem (σ.symm i) v fun h0 => hne _ i (h0 ▸ e)
    have h' := hf _ t v hv ht
    rw [Equiv.apply_symm_apply, ← e] at h'
    exact hs _ v hv (f.injective (hje h') ▸ ht)

/-- The retraction of the punctured plane onto the outside of the open unit disc. -/
private def rimPush (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (max ‖v‖ 1 / ‖v‖) • v

/-- The radial squeeze of the punctured plane onto the outside of the closed unit disc. -/
private def squeeze (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (max ‖v‖ (1 + ‖v‖ / 2) / ‖v‖) • v

/-- The inverse of the squeeze, and the identity in the closed unit disc. -/
private def stretch (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if 1 < ‖v‖ then (min ‖v‖ (2 * (‖v‖ - 1)) / ‖v‖) • v else v

private theorem norm_radial {c : ℝ} (hc : 0 ≤ c) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ‖(c / ‖v‖) • v‖ = c := by
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hc (norm_nonneg v)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]

private theorem radial_radial {c c' : ℝ} (hc : 0 < c) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) : (c' / ‖(c / ‖v‖) • v‖) • (c / ‖v‖) • v = (c' / ‖v‖) • v := by
  rw [norm_radial hc.le hv, smul_smul]
  congr 1
  field_simp

private theorem radial_self {v : EuclideanSpace ℝ (Fin 2)} : (‖v‖ / ‖v‖) • v = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [div_self (norm_ne_zero_iff.2 hv), one_smul]

private theorem squeeze_props {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    1 < ‖squeeze v‖ ∧ stretch (squeeze v) = v := by
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 : 1 < max ‖v‖ (1 + ‖v‖ / 2) := lt_max_of_lt_right (by linarith)
  have hn : ‖squeeze v‖ = max ‖v‖ (1 + ‖v‖ / 2) := norm_radial (by linarith) hv
  refine ⟨hn ▸ h1, ?_⟩
  rw [stretch, if_pos (hn ▸ h1), hn]
  have hm : min (max ‖v‖ (1 + ‖v‖ / 2)) (2 * (max ‖v‖ (1 + ‖v‖ / 2) - 1)) = ‖v‖ := by
    rcases le_total ‖v‖ (1 + ‖v‖ / 2) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, min_eq_left (by linarith)]
  rw [hm, squeeze, smul_smul, div_mul_div_cancel₀ (by linarith), div_self h0.ne', one_smul]

private theorem squeeze_stretch {v : EuclideanSpace ℝ (Fin 2)} (hv : 1 < ‖v‖) :
    stretch v ≠ 0 ∧ squeeze (stretch v) = v := by
  have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 : 0 < min ‖v‖ (2 * (‖v‖ - 1)) := lt_min (by linarith) (by linarith)
  have hn : ‖stretch v‖ = min ‖v‖ (2 * (‖v‖ - 1)) := by
    rw [stretch, if_pos hv, norm_radial h1.le hv0]
  refine ⟨norm_pos_iff.1 (hn ▸ h1), ?_⟩
  rw [squeeze, hn]
  have hm : max (min ‖v‖ (2 * (‖v‖ - 1))) (1 + min ‖v‖ (2 * (‖v‖ - 1)) / 2) = ‖v‖ := by
    rcases le_total ‖v‖ (2 * (‖v‖ - 1)) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]
      ring
  rw [hm, stretch, if_pos hv, smul_smul, div_mul_div_cancel₀ h1.ne',
    div_self (norm_ne_zero_iff.2 hv0), one_smul]

/-- **The exterior in the mapping torus.** The mapping torus of the complement of the discs is a
retract of the mapping torus of `f`, boundary to tori, and its interior is homeomorphic to it. -/
theorem exists_exterior_comparison [T2Space Y] (hje : IsOpenEmbedding j)
    (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i i' => Disjoint (range (D i)) (range (D i')))
    (hj : range j = (range fun i => D i 0)ᶜ) {f : S ≃ₜ S} {σ : Equiv.Perm (Fin k)}
    (hf : ∀ i s v, ‖v‖ ≤ 2 → j s = D i v → j (f s) = D (σ i) v) {F : Y → Y}
    (hjf : ∀ s, j (f s) = F (j s))
    {G : ↥(⋃ i, D i '' ball 0 1)ᶜ ≃ₜ ↥(⋃ i, D i '' ball 0 1)ᶜ} (hG : ∀ x, (G x : Y) = F x)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    {q : ↥(⋃ i, D i '' ball 0 1)ᶜ × ℝ → M} (hq : MappingTorusB.IsPresentation G q)
    (hbd : ∀ a, q a ∈ TopManifold.boundary 3 M ↔ (a.1 : Y) ∈ ⋃ i, D i '' sphere 0 1) :
    ∃ (ρ : C(M, MappingTorusB f)) (r : C(MappingTorusB f, M)), (∀ m, r (ρ m) = m) ∧
      MapsTo ρ (TopManifold.boundary 3 M) (rimTori f j D) ∧
      MapsTo r (rimTori f j D) (TopManifold.boundary 3 M) ∧
      Nonempty (↥(TopManifold.boundary 3 M)ᶜ ≃ₜ MappingTorusB f) := by
  have hne : ∀ s i, j s ≠ D i 0 := fun s i h => by
    have hr : j s ∈ range j := mem_range_self s
    rw [hj] at hr
    exact hr ⟨i, h.symm⟩
  have hmem : ∀ i v, v ≠ 0 → D i v ∈ range j := fun i v hv =>
    IdealTriangulation.mem_range_of_ne_zero hD hdisj hj i hv
  have hK : ∀ s, j s ∈ (⋃ i, D i '' ball 0 1)ᶜ ↔ ∀ i v, j s = D i v → 1 ≤ ‖v‖ := fun s => by
    simp only [mem_compl_iff, mem_iUnion, mem_image, mem_ball_zero_iff, not_exists, not_and]
    exact ⟨fun h i v e => not_lt.1 fun hv => h i v hv e.symm,
      fun h i v hv e => not_lt.2 (h i v e.symm) hv⟩
  have hKj : ∀ x : ↥(⋃ i, D i '' ball 0 1)ᶜ, (x : Y) ∈ range j := fun x => by
    rw [hj]
    rintro ⟨i, hi⟩
    exact x.2 (mem_iUnion.2 ⟨i, 0, mem_ball_self one_pos, hi⟩)
  have hq₀ := MappingTorusB.isPresentation_mk f
  -- the inclusion
  let jK : C(↥(⋃ i, D i '' ball 0 1)ᶜ, S) := ⟨fun x =>
    hje.isEmbedding.toHomeomorph.symm ⟨x, hKj x⟩,
    hje.isEmbedding.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hjK : ∀ x, j (jK x) = x := fun x =>
    congrArg Subtype.val (hje.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hjKG : ∀ x, jK (G x) = f (jK x) := fun x => hje.injective (by rw [hjK, hjf, hjK, hG])
  let gρ : ↥(⋃ i, D i '' ball 0 1)ᶜ × ℝ → MappingTorusB f :=
    fun a => MappingTorusB.mk f (jK a.1, a.2)
  have hgρ : ∀ (n : ℤ) a, gρ (MappingTorusB.shift G n a) = gρ a :=
    MappingTorusB.apply_shift_of_invariant G fun a => by
      show MappingTorusB.mk f (jK (G a.1), a.2 + 1) = _
      rw [hjKG]
      exact hq₀.apply_apply_add_one _ _
  let ρ : C(M, MappingTorusB f) := ⟨hq.desc gρ, hq.continuous_desc
    (hq₀.continuous.comp ((jK.continuous.comp continuous_fst).prodMk continuous_snd)) hgρ⟩
  -- the retraction
  obtain ⟨h, hhc, hon, hoff⟩ := exists_discMap (a := 0) (g := rimPush) hje hD hdisj hj
    (fun v hv => (((continuous_norm.max continuous_const).continuousAt.div
      continuous_norm.continuousAt (norm_ne_zero_iff.2 hv.1)).smul continuousAt_id
        ).continuousWithinAt)
    (fun v hv => norm_pos_iff.1 (by rw [rimPush, norm_radial (by positivity) hv]; positivity))
    (fun v hv => by rw [rimPush, max_eq_left (by linarith), radial_self])
  have hhK : ∀ s, j (h s) ∈ (⋃ i, D i '' ball 0 1)ᶜ := fun s => (hK _).2 fun i v e => by
    by_cases hs : ∃ i v, ‖v‖ ≤ 2 ∧ j s = D i v
    · obtain ⟨i', v', -, hs⟩ := hs
      rw [hon i' s v' hs] at e
      obtain rfl : i' = i := by_contra fun hii =>
        disjoint_left.1 (hdisj hii) ⟨_, rfl⟩ ⟨_, e.symm⟩
      rw [← (hD _).injective e, rimPush, norm_radial (by positivity) fun h0 =>
        hne s _ (h0 ▸ hs)]
      exact le_max_right _ _
    · push Not at hs
      rw [hoff s hs] at e
      by_contra hv
      exact hs i v (by linarith [not_le.1 hv]) e
  have hhc' : Continuous h := continuousOn_univ.1 (hhc.mono fun s _ i v e =>
    norm_pos_iff.2 fun h0 => hne s i (h0 ▸ e))
  have hhf : ∀ s, h (f s) = f (h s) := discMap_comm hje.injective hmem hne hf (fun v hv => by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp [rimPush]
    · rw [rimPush, norm_radial (by positivity) hv0]
      exact max_le hv one_le_two) hon hoff
  let hS : C(S, ↥(⋃ i, D i '' ball 0 1)ᶜ) :=
    ⟨fun s => ⟨j (h s), hhK s⟩, (hje.continuous.comp hhc').subtype_mk _⟩
  let gr : S × ℝ → M := fun a => q (hS a.1, a.2)
  have hgr : ∀ (n : ℤ) a, gr (MappingTorusB.shift f n a) = gr a :=
    MappingTorusB.apply_shift_of_invariant f fun a => by
      show q (hS (f a.1), a.2 + 1) = _
      rw [show hS (f a.1) = G (hS a.1) from Subtype.ext (by
        show j (h (f a.1)) = _
        rw [hG, hhf, hjf]
        rfl)]
      exact hq.apply_apply_add_one _ _
  let r : C(MappingTorusB f, M) := ⟨hq₀.desc gr, hq₀.continuous_desc
    (hq.continuous.comp ((hS.continuous.comp continuous_fst).prodMk continuous_snd)) hgr⟩
  have hρ : ∀ a, ρ (q a) = MappingTorusB.mk f (jK a.1, a.2) := fun a => hq.desc_apply hgρ a
  have hr : ∀ a, r (MappingTorusB.mk f a) = q (hS a.1, a.2) := fun a => hq₀.desc_apply hgr a
  have hhid : ∀ s, j s ∈ (⋃ i, D i '' ball 0 1)ᶜ → h s = s := fun s hs => by
    by_cases hp : ∃ i v, ‖v‖ ≤ 2 ∧ j s = D i v
    · obtain ⟨i, v, -, hsv⟩ := hp
      refine hje.injective ((hon i s v hsv).trans ?_)
      rw [rimPush, max_eq_left ((hK s).1 hs i v hsv), radial_self, hsv]
    · push Not at hp
      exact hoff s hp
  refine ⟨ρ, r, fun m => ?_, fun m hm => ?_, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := hq.surjective m
    rw [hρ, hr]
    congr 1
    refine Prod.ext (Subtype.ext ?_) rfl
    show j (h (jK a.1)) = a.1
    rw [hhid _ (by rw [hjK]; exact a.1.2), hjK]
  · obtain ⟨a, rfl⟩ := hq.surjective m
    obtain ⟨i, v, hv, hav⟩ := mem_iUnion.1 ((hbd a).1 hm)
    rw [hρ]
    exact ⟨_, ⟨⟨i, v, mem_sphere_zero_iff_norm.1 hv, (hjK _).trans hav.symm⟩, mem_univ _⟩, rfl⟩
  · rintro _ ⟨a, ⟨⟨i, v, hv, hav⟩, -⟩, rfl⟩
    rw [hr, hbd]
    show j (h a.1) ∈ _
    rw [hon i a.1 v hav, rimPush, hv, max_self, div_one, one_smul]
    exact mem_iUnion.2 ⟨i, v, mem_sphere_zero_iff_norm.2 hv, rfl⟩
  -- the interior
  obtain ⟨p, hpc, pon, poff⟩ := exists_discMap (a := 0) (g := squeeze) hje hD hdisj hj
    (fun v hv => (((continuous_norm.max (continuous_const.add
      (continuous_norm.div_const 2))).continuousAt.div
      continuous_norm.continuousAt (norm_ne_zero_iff.2 hv.1)).smul continuousAt_id
        ).continuousWithinAt)
    (fun v hv => norm_pos_iff.1 (zero_lt_one.trans (squeeze_props hv).1))
    (fun v hv => by rw [squeeze, max_eq_left (by linarith), radial_self])
  obtain ⟨u, huc, uon, uoff⟩ := exists_discMap (a := 1) (g := stretch) hje hD hdisj hj
    (ContinuousOn.congr (f := fun v => (min ‖v‖ (2 * (‖v‖ - 1)) / ‖v‖) • v)
      (fun v hv => (((continuous_norm.min (continuous_const.mul
        (continuous_norm.sub continuous_const))).continuousAt.div
        continuous_norm.continuousAt (norm_ne_zero_iff.2 hv.1)).smul continuousAt_id
          ).continuousWithinAt)
      fun v hv => if_pos hv.2)
    (fun v hv => by
      by_cases h1 : 1 < ‖v‖
      · exact (squeeze_stretch h1).1
      · rwa [stretch, if_neg h1])
    (fun v hv => by rw [stretch, if_pos (by linarith), min_eq_left (by linarith), radial_self])
  let U : Set S := {s | ∀ i v, j s = D i v → 1 < ‖v‖}
  have hpU : ∀ s, p s ∈ U ∧ u (p s) = s := fun s => by
    by_cases hs : ∃ i v, ‖v‖ ≤ 2 ∧ j s = D i v
    · obtain ⟨i, v, -, hs⟩ := hs
      have hv0 : v ≠ 0 := fun h0 => hne s i (h0 ▸ hs)
      refine ⟨fun i' v' e => ?_, hje.injective ?_⟩
      · rw [pon i s v hs] at e
        obtain rfl : i = i' := by_contra fun hii =>
          disjoint_left.1 (hdisj hii) ⟨_, rfl⟩ ⟨_, e.symm⟩
        rw [← (hD i).injective e]
        exact (squeeze_props hv0).1
      · rw [uon i _ _ (pon i s v hs), (squeeze_props hv0).2, hs]
    · push Not at hs
      rw [poff s hs, uoff s hs]
      exact ⟨fun i v e => lt_of_not_ge fun hv => hs i v (by linarith) e, rfl⟩
  have hup : ∀ s ∈ U, p (u s) = s := fun s hsU => by
    by_cases hs : ∃ i v, ‖v‖ ≤ 2 ∧ j s = D i v
    · obtain ⟨i, v, -, hs⟩ := hs
      refine hje.injective ?_
      rw [pon i _ _ (uon i s v hs), (squeeze_stretch (hsU i v hs)).2, hs]
    · push Not at hs
      rw [uoff s hs, poff s hs]
  have hpc' : Continuous p := continuousOn_univ.1 (hpc.mono fun s _ i v e =>
    norm_pos_iff.2 fun h0 => hne s i (h0 ▸ e))
  let P : S ≃ₜ U :=
    { toFun := fun s => ⟨p s, (hpU s).1⟩
      invFun := fun s => u s
      left_inv := fun s => (hpU s).2
      right_inv := fun s => Subtype.ext (hup s s.2)
      continuous_toFun := hpc'.subtype_mk _
      continuous_invFun := huc.comp_continuous continuous_subtype_val fun s => s.2 }
  have hPK : ∀ s, j (p s) ∈ (⋃ i, D i '' ball 0 1)ᶜ := fun s =>
    (hK _).2 fun i v e => ((hpU s).1 i v e).le
  let ι : S → ↥(⋃ i, D i '' ball 0 1)ᶜ := fun s => ⟨j (p s), hPK s⟩
  have hι : IsEmbedding ι := IsEmbedding.of_comp
    ((hje.continuous.comp hpc').subtype_mk _) continuous_subtype_val
    ((hje.isEmbedding.comp IsEmbedding.subtypeVal).comp P.isEmbedding)
  have hsq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 2 → ‖squeeze v‖ ≤ 2 := fun v hv => by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp [squeeze]
    · rw [squeeze, norm_radial (by positivity) hv0]
      exact max_le hv (by linarith)
  have hres := hq.restrict (φ' := f) hι (fun s => Subtype.ext (by
    show (G (ι s) : Y) = j (p (f s))
    rw [hG, discMap_comm hje.injective hmem hne hf hsq pon poff, hjf]))
    (K := (TopManifold.boundary 3 M)ᶜ) fun a => by
      rw [mem_compl_iff, hbd]
      constructor
      · intro ha
        have hsU : jK a.1 ∈ U := fun i v e => lt_of_le_of_ne
          ((hK _).1 (by rw [hjK]; exact a.1.2) i v e) fun h1 => ha (mem_iUnion.2
            ⟨i, v, mem_sphere_zero_iff_norm.2 h1.symm, by rw [← e, hjK]⟩)
        exact ⟨u (jK a.1), Subtype.ext (by
          show j (p (u (jK a.1))) = a.1
          rw [hup _ hsU, hjK])⟩
      · rintro ⟨s, hs⟩ h'
        obtain ⟨i, v, hv, he⟩ := mem_iUnion.1 h'
        rw [← hs] at he
        exact ((hpU s).1 i v he.symm).ne' (mem_sphere_zero_iff_norm.1 hv)
  exact ⟨hres.homeomorph hq₀⟩

end FareySet

end
