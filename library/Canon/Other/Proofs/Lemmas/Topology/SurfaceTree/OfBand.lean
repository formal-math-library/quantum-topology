import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides
import Mathlib.Data.Real.Sign
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.Basic

/-!
# Collared sets from bands

An embedded product of a compact space with `[-1, 1]` whose inside is open is a collar of its
middle. What is left of the space off the middle is pushed along the fibres onto what is left off
the inside.

## Main definitions

* `Canon.openLevel`: the line as the inside of `[-1, 1]`.
* `Canon.TwoSidedCut.ofBand`: the collared set of a band.

## Main results

* `Canon.exists_pushOut_band`: the retraction onto what is left off the inside of a band.
-/

noncomputable section

open Set Function Topology

namespace Canon

/-- The line as the inside of `[-1, 1]`. -/
def openLevel (t : ℝ) : Icc (-1 : ℝ) 1 :=
  Set.inclusion Ioo_subset_Icc_self (orderIsoIooNegOneOne ℝ t)

/-- The middle of `[-1, 1]`. -/
abbrev bandMiddle : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩

theorem openLevel_zero : openLevel 0 = bandMiddle :=
  Subtype.ext (by simp [openLevel, orderIsoIooNegOneOne, Set.codRestrict])

theorem abs_openLevel_lt (t : ℝ) : |(openLevel t : ℝ)| < 1 :=
  abs_lt.2 (orderIsoIooNegOneOne ℝ t).2

theorem isEmbedding_openLevel : IsEmbedding openLevel :=
  (IsEmbedding.inclusion Ioo_subset_Icc_self).comp
    (orderIsoIooNegOneOne ℝ).toHomeomorph.isEmbedding

theorem exists_openLevel_eq {s : Icc (-1 : ℝ) 1} (h : |(s : ℝ)| < 1) : ∃ t, openLevel t = s :=
  ⟨(orderIsoIooNegOneOne ℝ).symm ⟨s, abs_lt.1 h⟩, Subtype.ext (congrArg Subtype.val
    ((orderIsoIooNegOneOne ℝ).apply_symm_apply ⟨(s : ℝ), abs_lt.1 h⟩) :)⟩

theorem openLevel_ne_middle {t : ℝ} (h : t ≠ 0) : (openLevel t : ℝ) ≠ 0 := fun h0 =>
  h (isEmbedding_openLevel.injective ((Subtype.ext h0).trans openLevel_zero.symm))

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] {k : A × Icc (-1 : ℝ) 1 → X}

private theorem isEmbedding_middle (hk : IsEmbedding k) :
    IsEmbedding fun a => k (a, bandMiddle) :=
  hk.comp (isEmbedding_prodMkLeft _)

namespace TwoSidedCut

/-- An embedded band with open inside is a collar of its middle. -/
def ofBand [CompactSpace A] (hk : IsEmbedding k)
    (hopen : IsOpen (k '' {q | |(q.2 : ℝ)| < 1})) : TwoSidedCut X where
  surface := range fun a => k (a, bandMiddle)
  collar z := k ((isEmbedding_middle hk).toHomeomorph.symm z.1, openLevel z.2)
  isCompact := isCompact_range (isEmbedding_middle hk).continuous
  isOpenEmbedding := by
    refine ⟨hk.comp ((isEmbedding_middle hk).toHomeomorph.symm.isEmbedding.prodMap
      isEmbedding_openLevel), ?_⟩
    convert hopen using 1
    refine Subset.antisymm (range_subset_iff.2 fun z => ⟨_, abs_openLevel_lt z.2, rfl⟩) ?_
    rintro _ ⟨⟨a, s⟩, hs, rfl⟩
    obtain ⟨t, rfl⟩ := exists_openLevel_eq hs
    exact ⟨((isEmbedding_middle hk).toHomeomorph a, t), congrArg k (Prod.ext
      ((isEmbedding_middle hk).toHomeomorph.symm_apply_apply a) rfl)⟩
  collar_zero z := by
    rw [openLevel_zero]
    exact congrArg Subtype.val ((isEmbedding_middle hk).toHomeomorph.apply_symm_apply z)

variable [CompactSpace A] (hk : IsEmbedding k) (hopen : IsOpen (k '' {q | |(q.2 : ℝ)| < 1}))

theorem collar_ofBand {a : A} (h : k (a, bandMiddle) ∈ (ofBand hk hopen).surface) (t : ℝ) :
    (ofBand hk hopen).collar (⟨k (a, bandMiddle), h⟩, t) = k (a, openLevel t) :=
  congrArg (fun b => k (b, openLevel t))
    ((isEmbedding_middle hk).toHomeomorph.symm_apply_apply a)

theorem band_notMem_surface {a : A} {s : Icc (-1 : ℝ) 1} (hs : (s : ℝ) ≠ 0) :
    k (a, s) ∉ (ofBand hk hopen).surface := fun ⟨_, hb⟩ =>
  hs (congrArg (fun q : A × Icc (-1 : ℝ) 1 => (q.2 : ℝ)) (hk.injective hb)).symm

end TwoSidedCut

/-- What is left off the middle of an embedded band retracts onto what is left off its inside,
each fibre to its end on the same side. -/
theorem exists_pushOut_band [T2Space X] [CompactSpace A] (hk : IsEmbedding k)
    (hopen : IsOpen (k '' {q | |(q.2 : ℝ)| < 1})) :
    ∃ r : C(↥(range fun a => k (a, bandMiddle))ᶜ, ↥(k '' {q | |(q.2 : ℝ)| < 1})ᶜ),
      (∀ z : ↥(range fun a => k (a, bandMiddle))ᶜ,
        (z : X) ∉ k '' {q | |(q.2 : ℝ)| < 1} → (r z : X) = z) ∧
      ∀ (z : ↥(range fun a => k (a, bandMiddle))ᶜ) a s, (z : X) = k (a, s) → ∃ b : Icc (-1 : ℝ) 1,
        (b : ℝ) = Real.sign s ∧
        (r z : X) = k (a, b) := by
  classical
  set O := k '' {q | |(q.2 : ℝ)| < 1}
  set C := range fun a => k (a, bandMiddle)
  have hne : ∀ {a s}, k (a, s) ∈ Cᶜ → (s : ℝ) ≠ 0 := fun {a s} h h0 =>
    h ⟨a, congrArg k (Prod.ext rfl (Subtype.ext h0.symm))⟩
  let e := hk.toHomeomorph.symm
  have hsign : ∀ s : ℝ, Real.sign s ∈ Icc (-1 : ℝ) 1 := fun s => by
    rcases Real.sign_apply_eq s with h | h | h <;> rw [h] <;> norm_num
  let f : ↥Cᶜ → X := fun z =>
    if h : (z : X) ∈ range k then k ((e ⟨z, h⟩).1, ⟨_, hsign ((e ⟨z, h⟩).2 : ℝ)⟩) else z
  have hband : ∀ (z : ↥Cᶜ) a s, (z : X) = k (a, s) → f z = k (a, ⟨_, hsign (s : ℝ)⟩) := by
    intro z a s hz
    have h : (z : X) ∈ range k := ⟨_, hz.symm⟩
    have he : e ⟨(z : X), h⟩ = (a, s) := hk.toHomeomorph.symm_apply_eq.2 (Subtype.ext hz)
    refine (dif_pos h).trans ?_
    exact congrArg (fun q : A × Icc (-1 : ℝ) 1 => k (q.1, ⟨_, hsign (q.2 : ℝ)⟩)) he
  have hout : ∀ z : ↥Cᶜ, (z : X) ∉ O → f z = z := fun z hz => by
    by_cases h : (z : X) ∈ range k
    · obtain ⟨⟨a, s⟩, hq⟩ := h
      have hs : |(s : ℝ)| = 1 :=
        le_antisymm (abs_le.2 s.2) (not_lt.1 fun hlt => hz ⟨(a, s), hlt, hq⟩)
      rw [hband z a s hq.symm, ← hq]
      refine congrArg k (Prod.ext rfl (Subtype.ext ?_))
      rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hs with h1 | h1 <;> rw [h1] <;> norm_num [Real.sign]
    · exact dif_neg h
  have hmem : ∀ z, f z ∈ Oᶜ := fun z => by
    by_cases hz : (z : X) ∈ O
    · obtain ⟨⟨a, s⟩, hs, hq⟩ := hz
      rw [hband z a s hq.symm]
      rintro ⟨q, hq', hq''⟩
      obtain rfl := hk.injective hq''
      have hq1 : |Real.sign (s : ℝ)| < 1 := hq'
      rcases (hne (show k (a, s) ∈ Cᶜ from hq ▸ z.2)).lt_or_gt with h | h
      · rw [Real.sign_of_neg h] at hq1; norm_num at hq1
      · rw [Real.sign_of_pos h] at hq1; norm_num at hq1
    · rw [hout z hz]
      exact hz
  have hcont : Continuous f := by
    have hcl : IsClosed (Subtype.val ⁻¹' range k : Set ↥Cᶜ) :=
      ((isCompact_range hk.continuous).isClosed).preimage continuous_subtype_val
    have hcl' : IsClosed (Subtype.val ⁻¹' Oᶜ : Set ↥Cᶜ) :=
      hopen.isClosed_compl.preimage continuous_subtype_val
    have hcov : Subtype.val ⁻¹' range k ∪ Subtype.val ⁻¹' Oᶜ = (univ : Set ↥Cᶜ) :=
      eq_univ_of_forall fun z => (em ((z : X) ∈ O)).elim
        (fun h => .inl (image_subset_range _ _ h)) .inr
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl hcl'
    · rw [continuousOn_iff_continuous_domRestrict]
      let g : ↥(Subtype.val ⁻¹' range k : Set ↥Cᶜ) → A × Icc (-1 : ℝ) 1 := fun z => e ⟨z.1, z.2⟩
      have hg : Continuous g := e.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      refine (hk.continuous.comp (Continuous.prodMk (continuous_fst.comp hg)
        (Continuous.subtype_mk (ContinuousOn.comp_continuous (g := Real.sign) (s := {0}ᶜ) ?_
          (continuous_subtype_val.comp (continuous_snd.comp hg)) fun z => ?_)
            fun z => hsign ((g z).2 : ℝ)))).congr fun z => ?_
      · intro t ht
        refine ContinuousAt.continuousWithinAt ?_
        rcases (show t ≠ 0 from ht).lt_or_gt with h | h
        · exact continuousAt_const.congr (Filter.eventually_of_mem (Iio_mem_nhds h)
            fun u hu => (Real.sign_of_neg hu).symm)
        · exact continuousAt_const.congr (Filter.eventually_of_mem (Ioi_mem_nhds h)
            fun u hu => (Real.sign_of_pos hu).symm)
      · have hz : k (g z) = (z.1 : X) := congrArg Subtype.val (e.symm_apply_apply ⟨_, z.2⟩)
        exact hne (a := (g z).1) (show k ((g z).1, (g z).2) ∈ Cᶜ from hz ▸ z.1.2)
      · exact (hband z.1 (g z).1 (g z).2
          (congrArg Subtype.val (e.symm_apply_apply ⟨_, z.2⟩)).symm).symm
    · exact continuous_subtype_val.continuousOn.congr fun z hz => hout z hz
  exact ⟨⟨fun z => ⟨f z, hmem z⟩, hcont.subtype_mk _⟩, hout,
    fun z a s hz => ⟨⟨_, hsign (s : ℝ)⟩, rfl, hband z a s hz⟩⟩

end Canon

end
