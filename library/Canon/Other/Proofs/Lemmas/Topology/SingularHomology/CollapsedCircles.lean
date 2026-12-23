import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerPieces
import Mathlib.Analysis.Convex.Contractible

/-!
# Collapsing boundary circles to points

A map of a compact space that collapses the circles at the start of finitely many disjoint half
open collars to points, whose images are discs, and is injective elsewhere, raises the Euler
characteristic by one for each collar.

## Main results

* `Canon.HasEulerChar.of_collapse`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A collapse of the circles of finitely many half open collars onto the centres of discs raises
the Euler characteristic by the number of collars. -/
theorem HasEulerChar.of_collapse [CompactSpace X] [T2Space Y] {κ : Type} [Fintype κ] {f : X → Y}
    (hf : Continuous f) (hfs : Surjective f) {j : κ → Circle × Ico (0 : ℝ) 1 → X}
    (hj : ∀ i, IsOpenEmbedding (j i)) {k : κ → ball (0 : ℂ) 1 → Y}
    (hk : ∀ i, IsOpenEmbedding (k i))
    (hd : Pairwise fun i l => Disjoint (range (k i)) (range (k l)))
    (hfj : ∀ i p, ∃ w : ball (0 : ℂ) 1, (w : ℂ) = (p.2 : ℝ) • (p.1 : ℂ) ∧ f (j i p) = k i w)
    (hpre : ∀ i, f ⁻¹' range (k i) ⊆ range (j i))
    (hinj : ∀ a b, f a = f b → a = b ∨ ∃ i, a ∈ range (j i))
    {χ : ℤ} (h : HasEulerChar X χ) : HasEulerChar Y (χ + Fintype.card κ) := by
  classical
  have hpre' : ∀ i, f ⁻¹' range (k i) = range (j i) := fun i => (hpre i).antisymm <| by
    rintro _ ⟨p, rfl⟩
    obtain ⟨w, -, hw⟩ := hfj i p
    exact ⟨w, hw.symm⟩
  -- the two covers
  set c : κ → Y := fun i => k i ⟨0, mem_ball_self one_pos⟩
  set UY : Set Y := (range c)ᶜ
  set UX : Set X := f ⁻¹' UY
  have hUY : IsOpen UY := (finite_range c).isClosed.isOpen_compl
  have hUX : IsOpen UX := hUY.preimage hf
  have hcol : ∀ i p, j i p ∈ UX ↔ (p.2 : ℝ) ≠ 0 := fun i p => by
    obtain ⟨w, hw, hwe⟩ := hfj i p
    refine ⟨fun hU h0 => hU ⟨i, ?_⟩, ?_⟩
    · rw [hwe]
      exact congrArg (k i) (Subtype.ext (by rw [hw, h0, zero_smul]))
    rintro h0 ⟨l, hl⟩
    rw [hwe] at hl
    obtain rfl : l = i := by_contra fun hli =>
      disjoint_left.1 (hd hli) (mem_range_self _) ⟨w, hl.symm⟩
    have h1 : ‖(w : ℂ)‖ = ‖(0 : ℂ)‖ :=
      congrArg (fun v : ball (0 : ℂ) 1 => ‖(v : ℂ)‖) ((hk l).injective hl.symm)
    simp [hw, h0] at h1
  -- off the circles the map is a homeomorphism
  have hbij : Bijective (UY.restrictPreimage f) := by
    refine ⟨fun a b hab => Subtype.ext ?_, fun y => ?_⟩
    · have hab' : f a.1 = f b.1 := congrArg Subtype.val hab
      refine (hinj a.1 b.1 hab').elim id fun ⟨i, p, hp⟩ => ?_
      obtain ⟨w, hw, hwe⟩ := hfj i p
      obtain ⟨q, hq⟩ := hpre i (show f b.1 ∈ range (k i) from ⟨w, by rw [← hab', ← hp, hwe]⟩)
      obtain ⟨v, hv, hve⟩ := hfj i q
      have hwv : (p.2 : ℝ) • (p.1 : ℂ) = (q.2 : ℝ) • (q.1 : ℂ) := by
        rw [← hw, ← hv, (hk i).injective (hwe.symm.trans ((congrArg f hp).trans
          (hab'.trans ((congrArg f hq).symm.trans hve))))]
      have hn : (p.2 : ℝ) = q.2 := by
        have := congrArg norm hwv
        simpa [norm_smul, Circle.norm_coe, abs_of_nonneg p.2.2.1, abs_of_nonneg q.2.2.1] using this
      have hq0 : (q.2 : ℝ) ≠ 0 := (hcol i q).1 (hq.symm ▸ b.2)
      rw [← hp, ← hq, show p = q from Prod.ext
        (Subtype.ext (smul_right_injective ℂ hq0 (by rwa [hn] at hwv))) (Subtype.ext hn)]
    · obtain ⟨x, hx⟩ := hfs y
      exact ⟨⟨x, show f x ∈ UY from hx.symm ▸ y.2⟩, Subtype.ext hx⟩
  let g : UX ≃ₜ UY := (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed
    hf.restrictPreimage (hf.isClosedMap.restrictPreimage UY)
  set VY : Set Y := ⋃ i, range (k i)
  set VX : Set X := ⋃ i, range (j i)
  have hVeq : f ⁻¹' VY = VX := by simp only [VY, VX, preimage_iUnion, hpre']
  have hjd : Pairwise fun i l => Disjoint (range (j i)) (range (j l)) := fun i l hil => by
    show Disjoint (range (j i)) (range (j l))
    rw [← hpre' i, ← hpre' l]
    exact (hd hil).preimage f
  have hcoverY : UY ∪ VY = univ := eq_univ_of_forall fun y =>
    (em (y ∈ range c)).elim (fun ⟨i, hi⟩ => .inr (mem_iUnion.2 ⟨i, _, hi⟩)) Or.inl
  have hcoverX : UX ∪ VX = univ := by
    rw [← hVeq, ← preimage_union, hcoverY, preimage_univ]
  have : ContractibleSpace (Ico (0 : ℝ) 1) := (convex_Ico 0 1).contractibleSpace ⟨0, by norm_num⟩
  have : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo 0 1).contractibleSpace ⟨1 / 2, by norm_num⟩
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have hVX : HasEulerChar VX 0 := by
    have := HasEulerChar.iUnion_sum (fun i => range (j i)) (fun i => (hj i).isOpen_range)
      Finset.univ (fun i _ l _ hil => hjd hil) (fun _ => 0) fun i _ =>
        hasEulerChar_circle.prod_contractible.of_homeomorph (hj i).isEmbedding.toHomeomorph
    simpa [VX] using this.of_homeomorph (Homeomorph.setCongr (by simp [VX] :
      (⋃ i ∈ Finset.univ, range (j i)) = VX))
  have hVY : HasEulerChar VY (Fintype.card κ) := by
    have := HasEulerChar.iUnion_sum (fun i => range (k i)) (fun i => (hk i).isOpen_range)
      Finset.univ (fun i _ l _ hil => hd hil) (fun _ => 1) fun i _ =>
        hasEulerChar_range_of_contractible (hk i).isEmbedding
    simpa [VY] using this.of_homeomorph (Homeomorph.setCongr (by simp [VY] :
      (⋃ i ∈ Finset.univ, range (k i)) = VY))
  have hIX : HasEulerChar ↥(UX ∩ VX) 0 := by
    let j' : κ → Circle × Ioo (0 : ℝ) 1 → X := fun i =>
      j i ∘ Prod.map id (inclusion Ioo_subset_Ico_self)
    have hj' : ∀ i, IsOpenEmbedding (j' i) := fun i => (hj i).comp <|
      IsOpenEmbedding.id.prodMap ⟨IsEmbedding.inclusion _, by
        rw [range_inclusion]
        exact isOpen_Ioo.preimage continuous_subtype_val⟩
    have := HasEulerChar.iUnion_sum (fun i => range (j' i)) (fun i => (hj' i).isOpen_range)
      Finset.univ (fun i _ l _ hil => (hjd hil).mono (range_comp_subset_range _ _)
        (range_comp_subset_range _ _)) (fun _ => 0) fun i _ =>
        hasEulerChar_circle.prod_contractible.of_homeomorph (hj' i).isEmbedding.toHomeomorph
    have heq : (⋃ i ∈ Finset.univ, range (j' i)) = UX ∩ VX := by
      ext x
      simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_inter_iff, VX]
      constructor
      · rintro ⟨i, ⟨u, t⟩, rfl⟩
        exact ⟨(hcol i _).2 t.2.1.ne', i, _, rfl⟩
      · rintro ⟨hxU, i, ⟨u, t⟩, rfl⟩
        exact ⟨i, (u, ⟨t, lt_of_le_of_ne t.2.1 (Ne.symm ((hcol i _).1 hxU)), t.2.2⟩), rfl⟩
    simpa using this.of_homeomorph (Homeomorph.setCongr heq)
  have hVXo : IsOpen VX := isOpen_iUnion fun i => (hj i).isOpen_range
  obtain ⟨u, hu⟩ := h.exists_of_cover hUX hVXo hcoverX hIX
  have hχ : u = χ := by simpa using (hu.of_cover hUX hVXo hcoverX hVX hIX).unique h
  have hIY : HasEulerChar ↥(UY ∩ VY) 0 := hIX.of_homeomorph
    { toFun := fun x => ⟨(g ⟨x.1, x.2.1⟩).1, (g ⟨x.1, x.2.1⟩).2, hVeq.ge x.2.2⟩
      invFun := fun y => ⟨(g.symm ⟨y.1, y.2.1⟩).1, (g.symm ⟨y.1, y.2.1⟩).2, hVeq.le (by
        show (g (g.symm ⟨y.1, y.2.1⟩)).1 ∈ VY
        rw [g.apply_symm_apply]
        exact y.2.2)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  simpa [hχ] using (hu.of_homeomorph g).of_cover hUY (isOpen_iUnion fun i => (hk i).isOpen_range)
    hcoverY hVY hIY

end Canon

end
