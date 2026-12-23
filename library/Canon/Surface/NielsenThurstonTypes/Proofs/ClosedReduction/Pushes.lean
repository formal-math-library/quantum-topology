/-
Pushes inside discs: moving a point to the centre, and pushing loops out of punctured discs.
-/
import Canon.Lemmas.Surface.Homogeneous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

/-!
# Pushes inside discs

For an open embedding `ι` of the plane into a Hausdorff space an isotopy supported in the disc
`ι '' closedBall 0 1` moves a given point of the open disc to the centre, and finitely many
disjoint discs, each without its centre, can be emptied by a homotopy of the space less the
centres.

## Main results

* `Surface.exists_isotopy_push_to_centre`: the isotopy.
* `Surface.exists_homotopy_off_discs`: the homotopy.
-/

open Set Metric Topology Function
open scoped unitInterval

noncomputable section

namespace Surface

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A point of the open disc is moved to the centre by an isotopy supported in the disc. -/
theorem exists_isotopy_push_to_centre {ι : ℂ → M} (hι : IsOpenEmbedding ι) {a : ℂ}
    (ha : ‖a‖ < 1) :
    ∃ G : I → M ≃ₜ M, Continuous (fun p : I × M => G p.1 p.2) ∧ G 0 = Homeomorph.refl M ∧
      G 1 (ι a) = ι 0 ∧ ∀ t, ∀ m ∉ ι '' closedBall 0 1, G t m = m := by
  let L := Complex.orthonormalBasisOneI.repr
  set j : EuclideanSpace ℝ (Fin 2) → M := ι ∘ L.symm with hj
  have hje : IsOpenEmbedding j := hι.comp L.symm.toHomeomorph.isOpenEmbedding
  have hjB : j '' closedBall 0 1 = ι '' closedBall 0 1 := by
    rw [hj, image_comp, LinearIsometryEquiv.image_closedBall, map_zero]
  set b : EuclideanSpace ℝ (Fin 2) := L a with hb
  have hb1 : ‖b‖ < 1 := by rwa [hb, LinearIsometryEquiv.norm_map]
  have hs : ∀ t : I, ‖(1 - (t : ℝ)) • b‖ < 1 := fun t => by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [t.2.2])]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg b) (by linarith [t.2.1])) hb1
  let g : I → EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) := fun t =>
    (pushHomeomorph ((1 - (t : ℝ)) • b) (hs t)).trans (pushHomeomorph b hb1).symm
  have hfix : ∀ t x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → g t x = x := by
    intro t x hx
    rw [mem_closedBall_zero_iff, not_le] at hx
    simp only [g, Homeomorph.trans_apply, pushHomeomorph_apply, pushMap_of_one_le_norm _ hx.le,
      Homeomorph.symm_apply_eq]
  have hgc : Continuous fun p : I × EuclideanSpace ℝ (Fin 2) => g p.1 p.2 := by
    refine (pushHomeomorph b hb1).symm.continuous.comp ?_
    show Continuous fun p : I × EuclideanSpace ℝ (Fin 2) => pushMap ((1 - (p.1 : ℝ)) • b) p.2
    unfold pushMap
    fun_prop
  refine ⟨fun t => transplantHomeomorph hje (g t) (isCompact_closedBall 0 1) (hfix t), ?_, ?_, ?_,
    fun t m hm => transplantHomeomorph_of_notMem hje _ _ _ (hjB ▸ hm)⟩
  · -- the family is the transplant on the cylinder
    have hemb : IsOpenEmbedding (Prod.map (id : I → I) j) := IsOpenEmbedding.id.prodMap hje
    have hc := continuous_transplant hemb (continuous_fst.prodMk hgc)
      (isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
      fun p hp => Prod.ext rfl (hfix p.1 p.2 fun h => hp ⟨mem_univ _, h⟩)
    refine (continuous_snd.comp hc).congr fun p => ?_
    obtain ⟨t, m⟩ := p
    by_cases hm : m ∈ range j
    · obtain ⟨x, rfl⟩ := hm
      show (transplant _ _ (Prod.map id j (t, x))).2 = _
      rw [transplant_apply hemb.injective, transplantHomeomorph_apply]
      rfl
    · show (transplant _ _ (t, m)).2 = _
      rw [transplant_of_notMem_range, transplantHomeomorph_of_notMem hje _ _ _
        fun h => hm (image_subset_range _ _ h)]
      rintro ⟨⟨s, x⟩, hx⟩
      exact hm ⟨x, congrArg Prod.snd hx⟩
  · refine Homeomorph.ext fun m => ?_
    by_cases hm : m ∈ range j
    · obtain ⟨x, rfl⟩ := hm
      rw [transplantHomeomorph_apply]
      simp [g]
    · exact transplantHomeomorph_of_notMem hje _ _ _ fun h => hm (image_subset_range _ _ h)
  · have ha' : j b = ι a := by simp [hj, hb]
    have h0 : j 0 = ι 0 := by simp [hj]
    rw [← ha', ← h0, transplantHomeomorph_apply]
    refine congrArg j ?_
    simp only [g, Homeomorph.trans_apply, Homeomorph.symm_apply_eq, pushHomeomorph_apply,
      pushMap_zero]
    simp [pushMap]

/-- A punctured disc is emptied by a homotopy of the space less its centre, supported in a
slightly larger disc, which keeps the complement of the disc. -/
theorem exists_radial_deformation {ι : ℂ → M} (hι : IsOpenEmbedding ι) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ R : I × {m : M // m ≠ ι 0} → M, Continuous R ∧ (∀ m, R (0, m) = m) ∧
      (∀ s m, R (s, m) = m ∨ R (s, m) ∈ ι '' (closedBall 0 ρ \ {0})) ∧
      (∀ s m, ↑m ∉ ι '' closedBall 0 1 → R (s, m) ∉ ι '' closedBall 0 1) ∧
      ∀ m, R (1, m) ∉ ι '' closedBall 0 1 := by
  classical
  -- the map read in the plane
  set r : I × ℂ → ℂ := fun p =>
    ((max ‖p.2‖ ((1 - (p.1 : ℝ)) * ‖p.2‖ + (p.1 : ℝ) * ρ) / ‖p.2‖ : ℝ) : ℂ) * p.2 with hr
  have hrnorm : ∀ s z, z ≠ 0 →
      ‖r (s, z)‖ = max ‖z‖ ((1 - (s : ℝ)) * ‖z‖ + (s : ℝ) * ρ) := fun s z hz => by
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [hr, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg ((norm_nonneg z).trans (le_max_left _ _)) hz'.le),
      div_mul_cancel₀ _ hz'.ne']
  have hrid : ∀ s z, z ≠ 0 → ρ ≤ ‖z‖ → r (s, z) = z := fun s z hz hle => by
    have hz' : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz
    have : max ‖z‖ ((1 - (s : ℝ)) * ‖z‖ + (s : ℝ) * ρ) = ‖z‖ := by
      refine max_eq_left ?_
      nlinarith [s.2.1]
    simp only [hr, this, div_self hz'.ne', Complex.ofReal_one, one_mul]
  let k : ℂ ≃ₜ range ι := hι.isEmbedding.toHomeomorph
  let R : I × {m : M // m ≠ ι 0} → M := fun p =>
    if h : p.2.1 ∈ range ι then ι (r (p.1, k.symm ⟨p.2.1, h⟩)) else p.2.1
  have hRι : ∀ s z, ∀ hz : ι z ≠ ι 0, R (s, ⟨ι z, hz⟩) = ι (r (s, z)) := fun s z hz => by
    have hk : k.symm ⟨ι z, mem_range_self z⟩ = z := k.symm_apply_apply z
    simp [R, hk]
  have hRout : ∀ s (m : {m : M // m ≠ ι 0}), m.1 ∉ ι '' closedBall 0 ρ → R (s, m) = m := by
    rintro s ⟨m, hm⟩ hout
    by_cases h : m ∈ range ι
    · obtain ⟨z, rfl⟩ := h
      rw [hRι, hrid s z (fun h0 => hm (h0 ▸ rfl))]
      exact (not_le.1 fun hle => hout ⟨z, mem_closedBall_zero_iff.2 hle, rfl⟩).le
    · exact dif_neg h
  refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2.1 ∈ range ι
    · have hopen : IsOpen {q : I × {m : M // m ≠ ι 0} | q.2.1 ∈ range ι} :=
        hι.isOpen_range.preimage (continuous_subtype_val.comp continuous_snd)
      refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds hp)
      rw [continuousOn_iff_continuous_domRestrict]
      have hz : Continuous fun q : {q : I × {m : M // m ≠ ι 0} | q.2.1 ∈ range ι} =>
          k.symm ⟨q.1.2.1, q.2⟩ := k.symm.continuous.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
      have hne : ∀ q : {q : I × {m : M // m ≠ ι 0} | q.2.1 ∈ range ι},
          k.symm ⟨q.1.2.1, q.2⟩ ≠ 0 := fun q h0 => by
        have := congrArg Subtype.val (k.apply_symm_apply ⟨q.1.2.1, q.2⟩)
        rw [h0] at this
        exact q.1.2.2 this.symm
      refine Continuous.congr (f := fun q : {q : I × {m : M // m ≠ ι 0} | q.2.1 ∈ range ι} =>
        ι (r (q.1.1, k.symm ⟨q.1.2.1, q.2⟩))) ?_ fun q => ?_
      · refine hι.continuous.comp ?_
        simp only [hr]
        refine (Complex.continuous_ofReal.comp (Continuous.div ?_ hz.norm
          fun q => norm_ne_zero_iff.2 (hne q))).mul hz
        fun_prop
      · show _ = R q.1
        have hq : q.1.2.1 ∈ range ι := q.2
        simp only [R, dif_pos hq]
    · have hopen : IsOpen {q : I × {m : M // m ≠ ι 0} | q.2.1 ∉ ι '' closedBall 0 ρ} :=
        (((isCompact_closedBall (0 : ℂ) ρ).image hι.continuous).isClosed.isOpen_compl).preimage
          (continuous_subtype_val.comp continuous_snd)
      refine (continuous_subtype_val.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [hopen.mem_nhds fun h => hp (image_subset_range _ _ h)] with q hq
      exact (hRout q.1 q.2 hq).symm
  · rintro ⟨m, hm⟩
    by_cases h : m ∈ range ι
    · obtain ⟨z, rfl⟩ := h
      have hz : z ≠ 0 := fun h0 => hm (h0 ▸ rfl)
      rw [hRι]
      have : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz
      simp [hr, this.ne']
    · exact dif_neg h
  · intro s m
    by_cases hout : m.1 ∈ ι '' closedBall 0 ρ
    · obtain ⟨z, hz, hzm⟩ := hout
      obtain ⟨m, hm⟩ := m
      obtain rfl : ι z = m := hzm
      have hz0 : z ≠ 0 := fun h0 => hm (h0 ▸ rfl)
      rw [hRι]
      refine Or.inr ⟨_, ⟨mem_closedBall_zero_iff.2 ?_, fun h0 => ?_⟩, rfl⟩
      · rw [hrnorm s z hz0]
        rw [mem_closedBall_zero_iff] at hz
        exact max_le hz (by nlinarith [s.2.2, norm_nonneg z])
      · have := hrnorm s z hz0
        rw [show r (s, z) = 0 from h0, norm_zero] at this
        exact hz0 (norm_le_zero_iff.1 (this ▸ le_max_left _ _))
    · exact Or.inl (hRout s m hout)
  · rintro s ⟨m, hm⟩ hout ⟨w, hw, hwm⟩
    by_cases h : m ∈ range ι
    · obtain ⟨z, rfl⟩ := h
      rw [hRι] at hwm
      have := hrnorm s z fun h0 => hm (h0 ▸ rfl)
      rw [← hι.injective hwm] at this
      rw [mem_closedBall_zero_iff, this] at hw
      exact hout ⟨z, mem_closedBall_zero_iff.2 ((le_max_left _ _).trans hw), rfl⟩
    · exact h ⟨w, hwm.trans (dif_neg h)⟩
  · rintro ⟨m, hm⟩ ⟨w, hw, hwm⟩
    by_cases h : m ∈ range ι
    · obtain ⟨z, rfl⟩ := h
      rw [hRι] at hwm
      have hz0 : z ≠ 0 := fun h0 => hm (h0 ▸ rfl)
      have := hrnorm 1 z hz0
      rw [← hι.injective hwm] at this
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add] at this
      rw [mem_closedBall_zero_iff, this] at hw
      linarith [le_max_right ‖z‖ ρ]
    · exact h ⟨w, hwm.trans (dif_neg h)⟩

/-- **Finitely many disjoint discs, less their centres, are emptied by a homotopy** of the space
less the centres, which keeps the complement of the discs. -/
theorem exists_homotopy_off_discs {L : ℕ} {ι : Fin L → ℂ → M} (hι : ∀ i, IsOpenEmbedding (ι i))
    (hd : Pairwise (Disjoint on fun i => ι i '' closedBall 0 1)) :
    ∃ H : C(I × ↥(range fun i => ι i 0)ᶜ, ↥(range fun i => ι i 0)ᶜ),
      (∀ z, H (0, z) = z) ∧ (∀ z i, (H (1, z) : M) ∉ ι i '' closedBall 0 1) ∧
      ∀ s (z : ↥(range fun i => ι i 0)ᶜ), (∀ i, ↑z ∉ ι i '' closedBall 0 1) →
        ∀ i, (H (s, z) : M) ∉ ι i '' closedBall 0 1 := by
  classical
  suffices h : ∀ A : Finset (Fin L),
      ∃ H : C(I × ↥(range fun i => ι i 0)ᶜ, ↥(range fun i => ι i 0)ᶜ),
        (∀ z, H (0, z) = z) ∧ (∀ z, ∀ i ∈ A, (H (1, z) : M) ∉ ι i '' closedBall 0 1) ∧
        ∀ s (z : ↥(range fun i => ι i 0)ᶜ), (∀ i, ↑z ∉ ι i '' closedBall 0 1) →
          ∀ i, (H (s, z) : M) ∉ ι i '' closedBall 0 1 by
    obtain ⟨H, h0, h1, hs⟩ := h Finset.univ
    exact ⟨H, h0, fun z i => h1 z i (Finset.mem_univ i), hs⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨⟨Prod.snd, continuous_snd⟩, fun z => rfl, by simp, fun s z hz => hz⟩
  | @insert a A _ ih =>
    obtain ⟨H, h0, h1, hs⟩ := ih
    -- a larger disc about the disc of `a` off the other discs
    set K : Set M := ⋃ i ∈ {i | i ≠ a}, ι i '' closedBall 0 1 with hK
    have hKc : IsClosed K := (Set.toFinite _).isClosed_biUnion fun i _ =>
      ((isCompact_closedBall _ _).image (hι i).continuous).isClosed
    obtain ⟨δ, hδ, hδK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
      (hKc.isOpen_compl.preimage (hι a).continuous) fun z hz => by
        simp only [hK, mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
        intro i hi hmem
        exact Set.disjoint_left.1 (hd (Ne.symm hi)) (mem_image_of_mem _ hz) hmem
    rw [thickening_closedBall hδ zero_le_one] at hδK
    have hρK : ∀ w ∈ closedBall (0 : ℂ) (1 + δ / 2), ι a w ∉ K := fun w hw =>
      hδK (mem_ball_zero_iff.2 (by rw [mem_closedBall_zero_iff] at hw; linarith))
    obtain ⟨R, hR, r0, rs, rout, r1⟩ :=
      exists_radial_deformation (hι a) (ρ := 1 + δ / 2) (by linarith)
    have hoff : ∀ p, R p ∈ (range fun i => ι i 0)ᶜ ∨ R p = p.2.1 := by
      rintro ⟨s, m⟩
      rcases rs s m with h | ⟨w, ⟨hw, hw0⟩, hwm⟩
      · exact Or.inr h
      · refine Or.inl ?_
        rintro ⟨i, hi⟩
        by_cases hia : i = a
        · subst hia
          exact hw0 ((hι i).injective (hwm.trans hi.symm))
        · refine hρK w hw ?_
          rw [hwm, ← hi, hK]
          exact mem_biUnion (s := {i | i ≠ a}) hia ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    let q : ↥(range fun i => ι i 0)ᶜ → {m : M // m ≠ ι a 0} := fun z =>
      ⟨z.1, fun h => z.2 ⟨a, h.symm⟩⟩
    have hmem : ∀ p : I × ↥(range fun i => ι i 0)ᶜ,
        R (p.1, q (H p)) ∈ (range fun i => ι i 0)ᶜ := fun p => by
      rcases hoff (p.1, q (H p)) with h | h
      · exact h
      · rw [h]; exact (H p).2
    refine ⟨⟨fun p => ⟨R (p.1, q (H p)), hmem p⟩, (hR.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp H.continuous).subtype_mk _))).subtype_mk _⟩, fun z => ?_,
      fun z i hi => ?_, fun s z hz i => ?_⟩
    · refine Subtype.ext ?_
      show R (0, q (H (0, z))) = z.1
      rw [r0, h0]
    · show R (1, q (H (1, z))) ∉ _
      rcases Finset.mem_insert.1 hi with rfl | hiA
      · exact r1 _
      · rcases rs 1 (q (H (1, z))) with h | ⟨w, ⟨hw, -⟩, hwm⟩
        · rw [h]; exact h1 z i hiA
        · by_cases hia : i = a
          · subst hia; exact r1 _
          · intro hmem'
            refine hρK w hw ?_
            rw [hwm, hK]
            exact mem_biUnion (s := {i | i ≠ a}) hia hmem'
    · show R (s, q (H (s, z))) ∉ _
      by_cases hia : i = a
      · subst hia
        exact rout s _ (hs s z hz i)
      · rcases rs s (q (H (s, z))) with h | ⟨w, ⟨hw, -⟩, hwm⟩
        · rw [h]; exact hs s z hz i
        · intro hmem'
          refine hρK w hw ?_
          rw [hwm, hK]
          exact mem_biUnion (s := {i | i ≠ a}) hia hmem'

end Surface
