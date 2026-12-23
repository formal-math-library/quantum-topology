/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Smooth structures of non-compact three-manifolds relative to an end

On a second countable three-manifold a smooth family of charts covering a set where a height is
large extends, up to a smaller such set, to a smooth family covering the manifold.

Route: smooth neighbourhoods of compact sets (Hamilton's handle straightening) are taken along a
compact exhaustion, each agreeing with the one before near a smaller compact set and with the
given family above a level that rises to a limit.

## Main results

* `Manifold3.exists_smoothCharts_step`: a smooth family carried over one more compact set;
* `Manifold3.exists_smoothCharts_extend`: a smooth family on all of the manifold.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Canon.Smoothing
open scoped Manifold ContDiff

namespace Manifold3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M]

/-- The charts of `A` and of `B` change smoothly into each other at the points of `S`. -/
def SmoothlyRelated (A B : Set (OpenPartialHomeomorph M E3)) (S : Set M) : Prop :=
  ∀ e ∈ A, ∀ e' ∈ B, ∀ x ∈ S, x ∈ e.source → x ∈ e'.source →
    ContDiffAt ℝ ∞ (e' ∘ e.symm) (e x) ∧ ContDiffAt ℝ ∞ (e ∘ e'.symm) (e' x)

/-- The charts of `A` restricted to an open set. -/
def restrictCharts (A : Set (OpenPartialHomeomorph M E3)) {O : Set M} (hO : IsOpen O) :
    Set (OpenPartialHomeomorph M E3) :=
  (fun e => e.restrOpen O hO) '' A

variable {A B C : Set (OpenPartialHomeomorph M E3)} {S T : Set M}

theorem SmoothlyRelated.symm (h : SmoothlyRelated A B S) : SmoothlyRelated B A S :=
  fun e he e' he' x hx hxe hxe' => (h e' he' e he x hx hxe' hxe).symm

theorem SmoothlyRelated.mono (h : SmoothlyRelated A B S) (hTS : T ⊆ S) : SmoothlyRelated A B T :=
  fun e he e' he' x hx => h e he e' he' x (hTS hx)

theorem SmoothlyRelated.restrict (h : SmoothlyRelated A B S) {O : Set M} (hO : IsOpen O) :
    SmoothlyRelated (restrictCharts A hO) B S := by
  rintro _ ⟨e, he, rfl⟩ e' he' x hx hxe hxe'
  exact h e he e' he' x hx hxe.1 hxe'

theorem SmoothlyRelated.union {A' : Set (OpenPartialHomeomorph M E3)}
    (h : SmoothlyRelated A B S) (h' : SmoothlyRelated A' B S) : SmoothlyRelated (A ∪ A') B S := by
  rintro e (he | he)
  exacts [h e he, h' e he]

/-- Charts related to those of a family covering `S` are related to each other on `S`. -/
theorem SmoothlyRelated.trans (h₁ : SmoothlyRelated A B S) (h₂ : SmoothlyRelated B C S)
    (hcov : ∀ x ∈ S, ∃ f ∈ B, x ∈ f.source) : SmoothlyRelated A C S := by
  intro e he e' he' x hx hxe hxe'
  obtain ⟨f, hf, hxf⟩ := hcov x hx
  have key : ∀ {a b : OpenPartialHomeomorph M E3}, x ∈ a.source → x ∈ b.source →
      ContDiffAt ℝ ∞ (f ∘ a.symm) (a x) → ContDiffAt ℝ ∞ (b ∘ f.symm) (f x) →
      ContDiffAt ℝ ∞ (b ∘ a.symm) (a x) := by
    intro a b hxa hxb ha hb
    have hb' : ContDiffAt ℝ ∞ (b ∘ f.symm) ((f ∘ a.symm) (a x)) := by
      rwa [Function.comp_apply, a.left_inv hxa]
    refine (hb'.comp (a x) ha).congr_of_eventuallyEq ?_
    filter_upwards [(a.continuousAt_symm (a.map_source hxa)).preimage_mem_nhds
      (f.open_source.mem_nhds (by rwa [a.left_inv hxa]))] with y hy
    exact congrArg b (f.left_inv hy).symm
  exact ⟨key hxe hxe' (h₁ e he f hf x hx hxe hxf).1 (h₂ f hf e' he' x hx hxf hxe').1,
    key hxe' hxe (h₂ f hf e' he' x hx hxf hxe').2 (h₁ e he f hf x hx hxe hxf).2⟩

/-- A smooth family covering a space makes it a smooth manifold with those charts. -/
theorem exists_chartedSpace_of_smoothCharts (hA : SmoothlyRelated A A univ)
    (hcov : ∀ x, ∃ e ∈ A, x ∈ e.source) :
    ∃ cs : ChartedSpace E3 M, @IsManifold ℝ _ _ _ _ _ _ (𝓡 3) ∞ M _ cs ∧ cs.atlas = A := by
  choose c hc hxc using hcov
  let cs : ChartedSpace E3 M :=
    { atlas := A, chartAt := c, mem_chart_source := hxc, chart_mem_atlas := hc }
  refine ⟨cs, @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ (𝓡 3) ∞ M _ cs ?_, rfl⟩
  intro e e' he he' y hy
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, id_eq] at hy ⊢
  obtain ⟨hy, hy'⟩ := hy
  have := (hA e he e' he' (e.symm y) (mem_univ _) (e.map_target hy) hy').1
  rw [e.right_inv hy] at this
  exact this.contDiffWithinAt

variable [T2Space M]

/-- A smooth family is carried over one more compact set by a new one which is related to it near
a given compact set that it covers. -/
theorem exists_smoothCharts_step (hchart : ∀ x : M, ∃ φ : OpenPartialHomeomorph M E3, x ∈ φ.source)
    (hA : SmoothlyRelated A A univ) {K K' : Set M} (hK : IsCompact K)
    (hKA : ∀ x ∈ K, ∃ e ∈ A, x ∈ e.source) (hK' : IsCompact K') :
    ∃ (A' : Set (OpenPartialHomeomorph M E3)) (V : Set M), IsOpen V ∧ K ⊆ V ∧
      SmoothlyRelated A' A' univ ∧ (∀ x ∈ K', ∃ e ∈ A', x ∈ e.source) ∧
      SmoothlyRelated A A' V := by
  let W : Opens M := ⟨⋃ e ∈ A, e.source, isOpen_biUnion fun e _ => e.open_source⟩
  obtain ⟨cs, hcs, hLD⟩ := exists_isManifold_of_charts (W := W) A
    (fun x hx => by simpa [W] using hx)
    fun e he e' he' y hy hy' => contMDiffAt_iff_contDiffAt.2 (by
      have := (hA e he e' he' _ (mem_univ _) (e.map_target hy) hy').1
      rwa [e.right_inv hy] at this)
  have hKW : K ⊆ W := fun x hx => by simpa [W] using hKA x hx
  obtain ⟨W', cs', hcs', hK'W', V, g, hKV, hg, hgd⟩ := exists_smoothNeighbourhood handleStraightens
    (P := W) W.isOpen.isOpenEmbedding_subtypeVal (K := Subtype.val ⁻¹' K)
    (Subtype.isCompact_iff.2 (by
      rwa [image_preimage_eq_of_subset (fun x hx => by simpa using hKW hx)]))
    hK' fun x _ => hchart x
  let ψ : W' → OpenPartialHomeomorph M E3 := fun x =>
    (W'.openPartialHomeomorphSubtypeCoe ⟨x⟩).symm.trans (chartAt E3 x)
  have hψs : ∀ (x z : W'), (z : M) ∈ (ψ x).source → z ∈ (chartAt E3 x).source ∧
      ψ x z = chartAt E3 x z := by
    intro x z hz
    have hz' : (W'.openPartialHomeomorphSubtypeCoe ⟨x⟩).symm (z : M) = z :=
      (W'.openPartialHomeomorphSubtypeCoe ⟨x⟩).left_inv (mem_univ z)
    exact ⟨(congrArg (· ∈ (chartAt E3 x).source) hz').mp hz.2, congrArg (chartAt E3 x) hz'⟩
  refine ⟨range ψ, Subtype.val '' (V : Set W),
    W.isOpen.isOpenMap_subtype_val _ V.isOpen, fun x hx => ⟨⟨x, hKW hx⟩, hKV hx, rfl⟩, ?_,
    fun x hx => ⟨ψ ⟨x, hK'W' hx⟩, mem_range_self _, ?_⟩, ?_⟩
  · -- the charts of the new structure among themselves
    suffices h : ∀ (a b : W') (p : M), p ∈ (ψ a).source → p ∈ (ψ b).source →
        ContDiffAt ℝ ∞ (ψ b ∘ (ψ a).symm) (ψ a p) by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ p - hpa hpb
      exact ⟨h a b p hpa hpb, h b a p hpb hpa⟩
    intro a b p hpa hpb
    obtain ⟨z, rfl⟩ : ∃ z : W', (z : M) = p := ⟨⟨p, by simpa using hpa.1⟩, rfl⟩
    obtain ⟨hza, ha⟩ := hψs a z hpa
    obtain ⟨hzb, -⟩ := hψs b z hpb
    rw [ha]
    have hsymm : (chartAt E3 a).symm (chartAt E3 a z) = z := (chartAt E3 a).left_inv hza
    refine (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_chartAt_comp_symm
      ((chartAt E3 a).map_source hza) (by rwa [hsymm]))).congr_of_eventuallyEq ?_
    filter_upwards [((chartAt E3 a).continuousAt_symm ((chartAt E3 a).map_source hza)
      ).preimage_mem_nhds ((chartAt E3 b).open_source.mem_nhds (by rwa [hsymm]))] with y hy
    exact congrArg (chartAt E3 b)
      ((W'.openPartialHomeomorphSubtypeCoe ⟨b⟩).left_inv (mem_univ _))
  · exact ⟨by simpa using hK'W' hx, (congrArg (· ∈ (chartAt E3 (⟨x, hK'W' hx⟩ : W')).source)
      ((W'.openPartialHomeomorphSubtypeCoe ⟨⟨x, hK'W' hx⟩⟩).left_inv (mem_univ
        (⟨x, hK'W' hx⟩ : W')))).mpr (mem_chart_source E3 _)⟩
  · rintro e he _ ⟨a, rfl⟩ p ⟨w, hw, rfl⟩ hwe hwa
    have hgc : Continuous g := continuous_iff_continuousAt.2 fun z =>
      (hgd z).contMDiffAt.continuousAt
    -- both coordinates are local diffeomorphisms on the common open part
    have h₁ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun z : V => e (z : W)) ⟨w, hw⟩ :=
      (V.isLocalDiffeomorph_val (⟨w, hw⟩ : V)).comp (K := 𝓡 3) (P := E3) (hLD w e he hwe)
    have hgw : ((g ⟨w, hw⟩ : W') : M) = w := hg _
    have h₂ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun z : V => ψ a ((z : W) : M)) ⟨w, hw⟩ := by
      refine ((hgd _).comp (K := 𝓡 3) (P := E3) (isLocalDiffeomorphAt_of_mem_atlas
        (chart_mem_atlas E3 a) (hψs a (g ⟨w, hw⟩) (hgw ▸ hwa)).1)).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_subtype_val.comp hgc).continuousAt.preimage_mem_nhds
        ((ψ a).open_source.mem_nhds (show ((g ⟨w, hw⟩ : W') : M) ∈ (ψ a).source from hgw ▸ hwa))]
        with z hz
      show ψ a ((z : W) : M) = chartAt E3 a (g z)
      rw [← (hψs a (g z) hz).2, hg]
    have key : ∀ {c d : OpenPartialHomeomorph M E3}, (w : M) ∈ c.source → (w : M) ∈ d.source →
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun z : V => c (z : W)) ⟨w, hw⟩ →
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun z : V => d (z : W)) ⟨w, hw⟩ →
        ContDiffAt ℝ ∞ (d ∘ c.symm) (c w) := by
      intro c d hwc _ hc hd
      have hcd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
          ((d ∘ c.symm) ∘ fun z : V => c (z : W)) ⟨w, hw⟩ := by
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).continuousAt
          |>.preimage_mem_nhds (c.open_source.mem_nhds hwc)] with z hz
        exact congrArg d (c.left_inv hz)
      exact contMDiffAt_iff_contDiffAt.1 (hc.of_comp_right hcd).contMDiffAt
    exact ⟨key hwe hwa h₁ h₂, key hwa hwe h₂ h₁⟩

variable [LocallyCompactSpace M] [SecondCountableTopology M]

/-- A smooth family covering the part of a second countable three-manifold above a level extends,
above any higher level, to a smooth family on all of it. -/
theorem exists_smoothCharts_extend
    (hchart : ∀ x : M, ∃ φ : OpenPartialHomeomorph M E3, x ∈ φ.source)
    {P : Set (OpenPartialHomeomorph M E3)} (hP : SmoothlyRelated P P univ) {h : M → ℝ}
    (hh : Continuous h) {a b : ℝ} (hab : a < b) (hPcov : ∀ x, a < h x → ∃ e ∈ P, x ∈ e.source) :
    ∃ F : Set (OpenPartialHomeomorph M E3), SmoothlyRelated F F univ ∧
      (∀ x, ∃ e ∈ F, x ∈ e.source) ∧
      restrictCharts P (isOpen_lt continuous_const hh : IsOpen {x | b < h x}) ⊆ F := by
  classical
  let c : ℕ → ℝ := fun m => b - (b - a) / (m + 1)
  have hcb : ∀ m, c m < b := fun m => sub_lt_self _ (by have := sub_pos.2 hab; positivity)
  have hcs : ∀ m, c m < c (m + 1) := fun m => by
    simp only [c, Nat.cast_add, Nat.cast_one]
    refine sub_lt_sub_left (div_lt_div_of_pos_left (sub_pos.2 hab) (by positivity) (by linarith)) _
  have hac : ∀ m, a ≤ c m := fun m => by
    simp only [c]
    have : (b - a) / (m + 1) ≤ b - a :=
      div_le_self (sub_nonneg.2 hab.le) (le_add_of_nonneg_left m.cast_nonneg)
    linarith
  set L : CompactExhaustion M := (CompactExhaustion.choice M).shiftr
  -- the states: a smooth family over a compact set, related to the given one above a level
  let Good : ℕ → Set (OpenPartialHomeomorph M E3) → Prop := fun m A =>
    SmoothlyRelated A A univ ∧ (∀ x ∈ L m, ∃ e ∈ A, x ∈ e.source) ∧
      SmoothlyRelated A P {x | c m < h x}
  have hnext : ∀ m A, Good m A →
      ∃ A', Good (m + 1) A' ∧ SmoothlyRelated A A' (L m) := by
    rintro m A ⟨hAA, hAcov, hAP⟩
    have hOm : IsOpen {x | c m < h x} := isOpen_lt continuous_const hh
    set B := A ∪ restrictCharts P hOm
    have hAP' : SmoothlyRelated A (restrictCharts P hOm) univ := by
      rintro e he _ ⟨p, hp, rfl⟩ x - hxe hxp
      exact hAP e he p hp x hxp.2 hxe hxp.1
    have hBB : SmoothlyRelated B B univ :=
      (SmoothlyRelated.union hAA hAP'.symm).symm.union
        (SmoothlyRelated.union hAP' ((hP.restrict hOm).symm.restrict hOm)).symm
    set K := L m ∪ (L (m + 2) ∩ {x | c (m + 1) ≤ h x})
    have hK : IsCompact K := (L.isCompact m).union
      ((L.isCompact (m + 2)).inter_right (isClosed_le continuous_const hh))
    have hKB : ∀ x ∈ K, ∃ e ∈ B, x ∈ e.source := by
      rintro x (hx | ⟨-, hx⟩)
      · obtain ⟨e, he, hxe⟩ := hAcov x hx
        exact ⟨e, Or.inl he, hxe⟩
      · obtain ⟨e, he, hxe⟩ := hPcov x ((hac m).trans_lt ((hcs m).trans_le hx))
        exact ⟨_, Or.inr ⟨e, he, rfl⟩, hxe, (hcs m).trans_le hx⟩
    obtain ⟨A', V, hV, hKV, hA'A', hA'cov, hBA'⟩ :=
      exists_smoothCharts_step hchart hBB hK hKB (L.isCompact (m + 1))
    have hO : IsOpen (interior (L (m + 2)) ∩ (V ∪ {x | h x < c (m + 1)})) :=
      isOpen_interior.inter (hV.union (isOpen_lt hh continuous_const))
    refine ⟨restrictCharts A' hO, ⟨((hA'A'.restrict hO).symm.restrict hO), fun x hx => ?_, ?_⟩,
      ?_⟩
    · obtain ⟨e, he, hxe⟩ := hA'cov x hx
      refine ⟨_, ⟨e, he, rfl⟩, hxe, L.subset_interior_succ (m + 1) hx, ?_⟩
      rcases lt_or_ge (h x) (c (m + 1)) with hlt | hge
      · exact Or.inr hlt
      · exact Or.inl (hKV (Or.inr ⟨L.subset (Nat.le_succ _) hx, hge⟩))
    · rintro _ ⟨e, he, rfl⟩ p hp x (hx : c (m + 1) < h x) hxe hxp
      obtain ⟨hxe, -, hxV | hlt⟩ := hxe
      · exact (hBA' _ (Or.inr ⟨p, hp, rfl⟩) e he x hxV ⟨hxp, (hcs m).trans hx⟩ hxe).symm
      · exact absurd hx (not_lt.2 (le_of_lt hlt))
    · rintro e he _ ⟨e', he', rfl⟩ x hx hxe hxe'
      exact hBA' e (Or.inl he) e' he' x (hKV (Or.inl hx)) hxe hxe'.1
  have h0 : Good 0 ∅ := ⟨fun e he => absurd he (notMem_empty e),
    fun x hx => by simp [show L 0 = ∅ from rfl] at hx, fun e he => absurd he (notMem_empty e)⟩
  choose next hgood hrel using hnext
  let stage : ∀ m, {A // Good m A} :=
    Nat.rec ⟨_, h0⟩ fun m A => ⟨next m A.1 A.2, hgood m A.1 A.2⟩
  have hlater : ∀ m l, m ≤ l → SmoothlyRelated (stage m).1 (stage l).1 (L m) := by
    intro m l hml
    induction l, hml using Nat.le_induction with
    | base => exact (stage m).2.1.mono (subset_univ _)
    | succ l hml ih =>
      exact ih.trans ((hrel l (stage l).1 (stage l).2).mono (L.subset hml))
        fun x hx => (stage l).2.2.1 x (L.subset hml hx)
  refine ⟨(⋃ m, restrictCharts (stage m).1 (isOpen_interior (s := L m))) ∪
    restrictCharts P (isOpen_lt continuous_const hh), ?_, fun x => ?_, subset_union_right⟩
  · have hAA : ∀ m l, SmoothlyRelated (restrictCharts (stage m).1 (isOpen_interior (s := L m)))
        (restrictCharts (stage l).1 (isOpen_interior (s := L l))) univ := by
      rintro m l _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x - hxe hxe'
      rcases le_total m l with hml | hml
      · exact hlater m l hml e he e' he' x (interior_subset hxe.2) hxe.1 hxe'.1
      · exact (hlater l m hml).symm e he e' he' x (interior_subset hxe'.2) hxe.1 hxe'.1
    have hAP : ∀ m, SmoothlyRelated (restrictCharts (stage m).1 (isOpen_interior (s := L m)))
        (restrictCharts P (isOpen_lt continuous_const hh : IsOpen {x | b < h x})) univ := by
      rintro m _ ⟨e, he, rfl⟩ _ ⟨p, hp, rfl⟩ x - hxe hxp
      exact (stage m).2.2.2 e he p hp x ((hcb m).trans hxp.2) hxe.1 hxp.1
    rintro e (he | he) e' (he' | he')
    · obtain ⟨m, hm⟩ := mem_iUnion.1 he
      obtain ⟨l, hl⟩ := mem_iUnion.1 he'
      exact hAA m l e hm e' hl
    · obtain ⟨m, hm⟩ := mem_iUnion.1 he
      exact hAP m e hm e' he'
    · obtain ⟨l, hl⟩ := mem_iUnion.1 he'
      exact (hAP l).symm e he e' hl
    · exact ((hP.restrict _).symm.restrict _) e he e' he'
  · obtain ⟨m, hm⟩ := L.exists_mem x
    obtain ⟨e, he, hxe⟩ := (stage (m + 1)).2.2.1 x (L.subset (Nat.le_succ m) hm)
    exact ⟨_, Or.inl (mem_iUnion.2 ⟨m + 1, e, he, rfl⟩), hxe, L.subset_interior_succ m hm⟩

end Manifold3

end
