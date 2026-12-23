import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Sliding a band off the side of a compact space

A band in a compact space is open apart from its top. Sliding it along itself towards the top
gives a homeomorphism of the space onto what lies over the graph of a height below the top, so
cutting off the part of a band below a graph does not change the space.

## Main results

* `Canon.exists_bandSlide`
-/

open Set Topology

namespace Canon

/-- A compact space with a band whose part below the top is open is homeomorphic to the part over
the graph of a height below the top, each point of the bottom going to the point of the graph
over it. -/
theorem exists_bandSlide {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace Z] [CompactSpace Z] {L : ℝ} (hL : 0 ≤ L) {e : Z × Icc 0 L → Y}
    (he : Continuous e) (hinj : Function.Injective e) (ho : IsOpen (e '' {p | (p.2 : ℝ) < L}))
    {g : Z → ℝ} (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z) (hgL : ∀ z, g z < L) :
    ∃ F : Y ≃ₜ ↥(e '' {p | (p.2 : ℝ) < g p.1})ᶜ,
      ∀ z (h : g z ∈ Icc 0 L), (F (e (z, ⟨0, left_mem_Icc.2 hL⟩)) : Y) = e (z, ⟨g z, h⟩) := by
  classical
  have hgI : ∀ z, g z ∈ Icc 0 L := fun z ↦ ⟨hg0 z, (hgL z).le⟩
  -- the slide of the band
  let s : Z × Icc (0 : ℝ) L → Z × Icc (0 : ℝ) L := fun p ↦
    (p.1, ⟨g p.1 + p.2 * (1 - g p.1 / L), by
      obtain ⟨z, t, ht0, htL⟩ := p
      have hp := (hg0 z).trans_lt (hgL z)
      have h1 : 0 ≤ 1 - g z / L := by rw [sub_nonneg, div_le_one hp]; exact (hgL z).le
      refine ⟨add_nonneg (hg0 z) (mul_nonneg ht0 h1), ?_⟩
      calc g z + t * (1 - g z / L) ≤ g z + L * (1 - g z / L) := by gcongr
        _ = L := by field_simp; ring⟩)
  have hsc : Continuous s := by fun_prop
  have hsinj : Function.Injective s := fun p q h ↦ by
    obtain ⟨z, t⟩ := p
    obtain ⟨z', t'⟩ := q
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h
    have h1 : 0 < 1 - g z / L := by
      rw [sub_pos, div_lt_one ((hg0 z).trans_lt (hgL z))]; exact hgL z
    have := congrArg Subtype.val h2
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel₀ h1.ne' (add_left_cancel this)))
  have hsge : ∀ p, g p.1 ≤ ((s p).2 : ℝ) := fun p ↦ by
    have h1 : 0 ≤ 1 - g p.1 / L := by
      rw [sub_nonneg, div_le_one ((hg0 p.1).trans_lt (hgL p.1))]; exact (hgL p.1).le
    exact le_add_of_nonneg_right (mul_nonneg p.2.2.1 h1)
  have hssurj : ∀ p : Z × Icc (0 : ℝ) L, g p.1 ≤ p.2 → ∃ q, s q = p := fun p hp ↦ by
    obtain ⟨z, t, ht0, htL⟩ := p
    have hp' := (hg0 z).trans_lt (hgL z)
    have h1 : 0 < L - g z := sub_pos.2 (hgL z)
    refine ⟨(z, ⟨(t - g z) * L / (L - g z), ?_, ?_⟩), Prod.ext rfl (Subtype.ext ?_)⟩
    · exact div_nonneg (mul_nonneg (sub_nonneg.2 hp) hp'.le) h1.le
    · rw [div_le_iff₀ h1]; nlinarith
    · show g z + (t - g z) * L / (L - g z) * (1 - g z / L) = t
      field_simp
      ring
  have hstop : ∀ p : Z × Icc (0 : ℝ) L, (p.2 : ℝ) = L → s p = p := fun p hp ↦ by
    refine Prod.ext rfl (Subtype.ext ?_)
    show g p.1 + p.2 * (1 - g p.1 / L) = p.2
    have := (hg0 p.1).trans_lt (hgL p.1)
    rw [hp]; field_simp; ring
  let f : Y → Y := Function.extend e (e ∘ s) id
  have hfe : ∀ p, f (e p) = e (s p) := fun p ↦ hinj.extend_apply _ _ p
  have hfo : ∀ y ∉ range e, f y = y := fun y hy ↦ Function.extend_apply' _ _ _ fun h ↦ hy h
  have hcl : IsClosedEmbedding e := he.isClosedEmbedding hinj
  have hfid : ∀ y ∈ (e '' {p | (p.2 : ℝ) < L})ᶜ, f y = y := fun y hy ↦ by
    by_cases h : y ∈ range e
    · obtain ⟨p, rfl⟩ := h
      rw [hfe, hstop p (le_antisymm p.2.2.2 (not_lt.1 fun h ↦ hy ⟨p, h, rfl⟩))]
    · exact hfo y h
  have hfc : Continuous f := by
    refine continuousOn_univ.1 (((ContinuousOn.union_of_isClosed ?_ ?_ hcl.isClosed_range
      ho.isClosed_compl)).mono fun y _ ↦ ?_)
    · refine continuousOn_iff_continuous_domRestrict.2
        (hcl.isEmbedding.toHomeomorph.comp_continuous_iff'.1 ?_)
      exact ((he.comp hsc).congr fun p ↦ (hfe p).symm)
    · exact continuousOn_id.congr hfid
    · by_cases h : y ∈ range e
      · exact Or.inl h
      · exact Or.inr fun ⟨p, _, hp⟩ ↦ h ⟨p, hp⟩
  have hfinj : Function.Injective f := fun a b h ↦ by
    by_cases ha : a ∈ range e <;> by_cases hb : b ∈ range e
    · obtain ⟨p, rfl⟩ := ha
      obtain ⟨q, rfl⟩ := hb
      rw [hfe, hfe] at h
      rw [hsinj (hinj h)]
    · obtain ⟨p, rfl⟩ := ha
      rw [hfe, hfo b hb] at h
      exact absurd ⟨_, h⟩ hb
    · obtain ⟨q, rfl⟩ := hb
      rw [hfe, hfo a ha] at h
      exact absurd ⟨_, h.symm⟩ ha
    · rwa [hfo a ha, hfo b hb] at h
  have hmem : ∀ y, f y ∈ (e '' {p | (p.2 : ℝ) < g p.1})ᶜ := fun y ⟨q, hq, hqy⟩ ↦ by
    by_cases hy : y ∈ range e
    · obtain ⟨p, rfl⟩ := hy
      rw [hfe] at hqy
      obtain rfl := hinj hqy
      exact absurd (hsge p) (not_le.2 hq)
    · rw [hfo y hy] at hqy
      exact hy ⟨q, hqy⟩
  have hsurj : ∀ y ∈ (e '' {p | (p.2 : ℝ) < g p.1})ᶜ, ∃ x, f x = y := fun y hy ↦ by
    by_cases h : y ∈ range e
    · obtain ⟨p, rfl⟩ := h
      obtain ⟨q, hq⟩ := hssurj p (not_lt.1 fun h ↦ hy ⟨p, h, rfl⟩)
      exact ⟨e q, by rw [hfe, hq]⟩
    · exact ⟨y, hfo y h⟩
  let F : Y → ↥(e '' {p | (p.2 : ℝ) < g p.1})ᶜ := fun y ↦ ⟨f y, hmem y⟩
  have hbij : Function.Bijective F :=
    ⟨fun a b h ↦ hfinj (congrArg Subtype.val h),
      fun y ↦ (hsurj y.1 y.2).imp fun x hx ↦ Subtype.ext hx⟩
  refine ⟨(hfc.subtype_mk hmem).homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij),
    fun z h ↦ ?_⟩
  show f (e (z, ⟨0, _⟩)) = _
  rw [hfe]
  exact congrArg e (Prod.ext rfl (Subtype.ext (by simp [s])))

end Canon
