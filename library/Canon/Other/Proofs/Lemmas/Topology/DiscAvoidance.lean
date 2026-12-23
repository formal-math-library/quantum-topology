import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Topology.TwoOpenSets
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Avoiding a compact part of an embedded vector space

A compact set with path connected complement in a vector space, embedded as an open subset of a
path connected space, can be avoided there by paths and by loops: the complement is path connected
and its fundamental group maps onto that of the space.

## Main results

* `Canon.fromPath_eq_one_of_range_subset`
* `Canon.isPathConnected_compl_image_and_surjective`
* `Canon.isPathConnected_compl_two_discs`
-/

noncomputable section

open Set Function Topology Metric
open scoped unitInterval

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [T2Space X] [PathConnectedSpace X] in
/-- A loop in the range of an embedding of a vector space is null. -/
theorem fromPath_eq_one_of_range_subset {f : E → X} (hf : IsEmbedding f) {x : X} (q : Path x x)
    (hq : range q ⊆ range f) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = 1 := by
  choose p hp using fun t => hq (mem_range_self t)
  obtain ⟨b, rfl⟩ : ∃ b, f b = x := ⟨p 0, (hp 0).trans q.source⟩
  let p' : Path b b :=
    { toFun := p
      continuous_toFun := hf.isInducing.continuous_iff.2 (by
        convert q.continuous using 1; exact funext hp)
      source' := hf.injective ((hp 0).trans q.source)
      target' := hf.injective ((hp 1).trans q.target) }
  rw [show q = p'.map hf.continuous from Path.ext (funext fun t => (hp t).symm),
    Path.Homotopic.Quotient.eq.2
      ((SimplyConnectedSpace.paths_homotopic p' (Path.refl b)).map ⟨f, hf.continuous⟩)]
  rfl

/-- Removing from a path connected space the image of a compact set with path connected complement
under an open embedding of a vector space leaves it path connected and onto on fundamental
groups. -/
theorem isPathConnected_compl_image_and_surjective {f : E → X} (hf : IsOpenEmbedding f)
    {K : Set E} (hK : IsCompact K) (hKc : IsPathConnected Kᶜ) :
    IsPathConnected (f '' K)ᶜ ∧ ∀ x : ((f '' K)ᶜ : Set X), Surjective
      (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(((f '' K)ᶜ : Set X), X)) x) := by
  obtain ⟨b, hb⟩ := hKc.nonempty
  have hclosed : IsClosed (f '' K) := (hK.image hf.continuous).isClosed
  have hAB : (f '' K)ᶜ ∩ range f = f '' Kᶜ := by
    rw [image_compl_eq_range_sdiff_image hf.injective, sdiff_eq, inter_comm]
  have hABc : IsPathConnected ((f '' K)ᶜ ∩ range f) := hAB ▸ hKc.image hf.continuous
  have hbA : f b ∈ (f '' K)ᶜ := fun h => hb (hf.injective.mem_set_image.1 h)
  -- every point is joined to `f b` outside the image
  have hA : IsPathConnected (f '' K)ᶜ := by
    refine ⟨f b, hbA, fun {a} ha => JoinedIn.symm ?_⟩
    let γ := PathConnectedSpace.somePath a (f b)
    by_cases hmeet : ∀ t, γ t ∉ f '' K
    · exact ⟨γ, hmeet⟩
    push Not at hmeet
    set S := γ.extend ⁻¹' (f '' K) ∩ Icc 0 1
    have hSne : S.Nonempty := by
      obtain ⟨t, ht⟩ := hmeet
      exact ⟨t, by simpa using ht, t.2⟩
    have hSc : IsClosed S := (hclosed.preimage γ.continuous_extend).inter isClosed_Icc
    have hSb : BddBelow S := bddBelow_Icc.mono inter_subset_right
    set t₀ := sInf S
    obtain ⟨ht₀, ht₀I⟩ : t₀ ∈ S := hSc.csInf_mem hSne hSb
    have hpos : 0 < t₀ := lt_of_le_of_ne ht₀I.1 fun e => ha (by simpa [← e] using ht₀)
    obtain ⟨k, hk, hkt⟩ := ht₀
    obtain ⟨t, htr, ht₀', htp⟩ : ∃ t, γ.extend t ∈ range f ∧ t < t₀ ∧ 0 < t := by
      have hev : ∀ᶠ t in 𝓝[<] t₀, γ.extend t ∈ range f ∧ t < t₀ ∧ 0 < t := by
        filter_upwards [nhdsWithin_le_nhds (γ.continuous_extend.continuousAt.preimage_mem_nhds
          (hf.isOpen_range.mem_nhds ⟨k, hkt⟩)), self_mem_nhdsWithin,
          nhdsWithin_le_nhds (lt_mem_nhds hpos)] with t h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
      exact hev.exists
    have hsub : γ.extend '' Icc 0 t ⊆ (f '' K)ᶜ := by
      rintro _ ⟨s, hs, rfl⟩ hsK
      exact absurd (csInf_le hSb ⟨hsK, hs.1, hs.2.trans (ht₀'.le.trans ht₀I.2)⟩)
        (not_le.2 (hs.2.trans_lt ht₀'))
    have hjoin : JoinedIn (f '' K)ᶜ a (γ.extend t) := by
      refine (((convex_Icc 0 t).isPathConnected (nonempty_Icc.2 htp.le)).image
        γ.continuous_extend |>.joinedIn _ ⟨0, left_mem_Icc.2 htp.le, γ.extend_zero⟩ _
        ⟨t, right_mem_Icc.2 htp.le, rfl⟩).mono hsub
    exact hjoin.trans ((hABc.joinedIn _ ⟨hsub ⟨t, right_mem_Icc.2 htp.le, rfl⟩, htr⟩ _
      ⟨hbA, b, rfl⟩).mono inter_subset_left)
  refine ⟨hA, ?_⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hA
  let i : C(((f '' K)ᶜ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hb' : Surjective (FundamentalGroup.map i ⟨f b, hbA⟩) := by
    refine MonoidHom.range_eq_top.1 (eq_top_iff.2 fun γ _ => ?_)
    refine mem_subgroup_of_two_open hclosed.isOpen_compl hf.isOpen_range (fun x => ?_) hA
      (isPathConnected_range hf.continuous) hABc (⟨hbA, b, rfl⟩ : f b ∈ (f '' K)ᶜ ∩ range f) _
      (fun q hq => ?_) γ
    · by_cases h : x ∈ f '' K
      · exact Or.inr (image_subset_range f K h)
      · exact Or.inl h
    · rcases hq with hq | hq
      · exact ⟨FundamentalGroup.fromPath ⟦
          { toFun := fun t => (⟨q t, hq (mem_range_self t)⟩ : ((f '' K)ᶜ : Set X))
            source' := Subtype.ext q.source
            target' := Subtype.ext q.target }⟧, congrArg (Quotient.mk _) (Path.ext rfl)⟩
      · rw [fromPath_eq_one_of_range_subset hf.isEmbedding q hq]
        exact one_mem _
  intro x γ
  let τ : Path (⟨f b, hbA⟩ : ((f '' K)ᶜ : Set X)) x := PathConnectedSpace.somePath _ _
  obtain ⟨δ, hδ⟩ := hb'
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath (τ.map i.continuous)).symm γ)
  refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath τ δ, ?_⟩
  rw [map_equivOfPath, hδ, MulEquiv.apply_symm_apply]

/-- The complement of the discs of radius `1/2` about `2` and `-2` is path connected. -/
theorem isPathConnected_compl_two_discs :
    IsPathConnected (closedBall (2 : ℂ) (1 / 2) ∪ closedBall (-2 : ℂ) (1 / 2))ᶜ := by
  set D := (closedBall (2 : ℂ) (1 / 2) ∪ closedBall (-2 : ℂ) (1 / 2))ᶜ
  have hmem : ∀ z : ℂ, z ∈ D ↔ 1 / 4 < (z.re - 2) ^ 2 + z.im ^ 2 ∧
      1 / 4 < (z.re + 2) ^ 2 + z.im ^ 2 := fun z => by
    simp only [D, mem_compl_iff, mem_union, mem_closedBall, dist_eq_norm, not_or, not_le]
    rw [← sq_lt_sq₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num) (norm_nonneg _),
      ← sq_lt_sq₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num) (norm_nonneg (z - -2)),
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    norm_num [← sq]
  have hup : ∀ z ∈ D, ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 ≤ s * z.im →
      JoinedIn D z (s * Complex.I) := fun z hz s hs hzs => by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h1 : JoinedIn D z (z + s * Complex.I) := by
      refine JoinedIn.of_segment_subset fun w hw => ?_
      rw [segment_eq_image'] at hw
      obtain ⟨t, ht, rfl⟩ := hw
      rw [hmem] at hz ⊢
      simp only [add_sub_cancel_left, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      constructor <;> nlinarith [mul_nonneg ht.1 hzs, sq_nonneg t]
    refine h1.trans (JoinedIn.of_segment_subset fun w hw => ?_)
    rw [segment_eq_image'] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    rw [hmem]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hzs,
      mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ht.2)]
  have haxis : ∀ y : ℝ, (y : ℂ) * Complex.I ∈ D := fun y => by
    rw [hmem]; simp; nlinarith
  have hflip : JoinedIn D ((-1 : ℝ) * Complex.I) ((1 : ℝ) * Complex.I) := by
    refine JoinedIn.of_segment_subset fun w hw => ?_
    rw [segment_eq_image'] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    convert haxis (-1 + t * 2) using 1
    simp
    ring
  refine ⟨(1 : ℝ) * Complex.I, haxis 1, fun {z} hz => JoinedIn.symm ?_⟩
  rcases le_total 0 z.im with h | h
  · exact hup z hz 1 (.inl rfl) (by linarith)
  · exact (hup z hz (-1) (.inr rfl) (by linarith)).trans hflip

end Canon

end
