/-
Bijections of a torus extend over the solid torus.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Annulus.LoopMaps
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Annulus.Twist
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CellDouble

/-!
# Extending over a solid torus

A bijection of a torus that keeps one meridian and the two arcs of a division of the longitude,
and under which the image of the longitude does not turn round the meridian, is isotopic to the
product of its values on the two.  So a bijection between the boundary tori `RA × RB`, `RA' × RB'`
of `A × RB`, `A' × RB'`, for discs `A`, `A'`, with these properties extends to the solid tori.

## Main results

* `Canon.MarkedSphere.exists_torus_isotopy`: the isotopy.
* `Canon.MarkedSphere.exists_solidTorus_extension`: **the extension.**
-/

noncomputable section

open Set Topology Function

namespace Canon.MarkedSphere

variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']

section Isotopy

variable {SA : Set E} {SB : Set F} {α : ℝ → E} {β : ℝ → F} {t₁ : ℝ}

omit [FiniteDimensional ℝ F] in
/-- A bijection of the torus keeping the meridian and the two arcs is read on the cut-open
torus. -/
theorem exists_cut (hα : IsLoopParam α SA) (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) {u : E × F → E × F}
    (hu : IsPiecewiseAffineBijOn u (SA ×ˢ SB) (SA ×ˢ SB)) (hSB : IsClosed SB)
    (hfix : ∀ q ∈ SB, u (α 0, q) = (α 0, q))
    (harc₁ : MapsTo u ((α '' Icc 0 t₁) ×ˢ SB) ((α '' Icc 0 t₁) ×ˢ SB))
    (harc₂ : MapsTo u ((α '' Icc t₁ 1) ×ˢ SB) ((α '' Icc t₁ 1) ×ˢ SB)) :
    ∃ u' : F × ℝ → F × ℝ, IsPiecewiseAffineBijOn u' (SB ×ˢ Icc 0 1) (SB ×ˢ Icc 0 1) ∧
      EqOn u' id (SB ×ˢ ({0, 1} : Set ℝ)) ∧
      ∀ z ∈ SB ×ˢ Icc (0 : ℝ) 1, (α (u' z).2, (u' z).1) = u (α z.2, z.1) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have key : ∀ a b : ℝ, Icc a b ⊆ Icc 0 1 → InjOn α (Icc a b) →
      MapsTo u ((α '' Icc a b) ×ˢ SB) ((α '' Icc a b) ×ˢ SB) →
      ∃ v : F × ℝ → F × ℝ, IsPiecewiseAffineOn v (SB ×ˢ Icc a b) ∧
        ∀ z ∈ SB ×ˢ Icc a b, (v z).1 = (u (α z.2, z.1)).2 ∧ (v z).2 ∈ Icc a b ∧
          α (v z).2 = (u (α z.2, z.1)).1 := by
    intro a b hab hinj hmaps
    obtain ⟨ν, hν, hinv⟩ := (IsConvexUnion.of_convex (convex_Icc a b) isCompact_Icc).exists_inverse
      (F := E) ⟨hα.pl.mono hab, hinj.bijOn_image⟩
    have hin : IsPiecewiseAffineOn (fun z : F × ℝ ↦ (α z.2, z.1)) (SB ×ˢ Icc a b) :=
      ((hα.pl.mono hab).comp (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ F ℝ).toContinuousAffineMap _) fun z hz ↦ hz.2).prodMk
        (isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.fst ℝ F ℝ).toContinuousAffineMap _)
    have hm : MapsTo (fun z : F × ℝ ↦ (α z.2, z.1)) (SB ×ˢ Icc a b) ((α '' Icc a b) ×ˢ SB) :=
      fun z hz ↦ ⟨mem_image_of_mem α hz.2, hz.1⟩
    have huc : IsPiecewiseAffineOn (fun z : F × ℝ ↦ u (α z.2, z.1)) (SB ×ˢ Icc a b) :=
      hu.isPiecewiseAffineOn.comp hin fun z hz ↦
        ⟨hα.image ▸ mem_image_of_mem α (hab hz.2), hz.1⟩
    have hmem : ∀ z ∈ SB ×ˢ Icc a b, (u (α z.2, z.1)).1 ∈ α '' Icc a b := fun z hz ↦
      (hmaps (hm hz)).1
    refine ⟨fun z ↦ ((u (α z.2, z.1)).2, ν (u (α z.2, z.1)).1),
      ((isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap univ).comp huc
          (mapsTo_univ _ _)).prodMk
        (hν.isPiecewiseAffineOn.comp ((isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap univ).comp huc
            (mapsTo_univ _ _)) hmem),
      fun z hz ↦ ⟨rfl, hν.bijOn.mapsTo (hmem z hz), hinv.2 (hmem z hz)⟩⟩
  have hinj₁ : InjOn α (Icc 0 t₁) := hα.injOn.mono (Icc_subset_Ico_right ht₁.2)
  have hinj₂ : InjOn α (Icc t₁ 1) := by
    intro x hx y hy he
    rcases hx.2.lt_or_eq with hx1 | rfl <;> rcases hy.2.lt_or_eq with hy1 | rfl
    · exact hα.injOn ⟨ht₁.1.le.trans hx.1, hx1⟩ ⟨ht₁.1.le.trans hy.1, hy1⟩ he
    · linarith [hα.injOn ⟨ht₁.1.le.trans hx.1, hx1⟩ ⟨le_rfl, one_pos⟩ (he.trans hα.closed.symm),
        hx.1, ht₁.1]
    · linarith [hα.injOn ⟨le_rfl, one_pos⟩ ⟨ht₁.1.le.trans hy.1, hy1⟩ (hα.closed.trans he),
        hy.1, ht₁.1]
    · rfl
  obtain ⟨v₁, hv₁, hv₁s⟩ := key 0 t₁ (Icc_subset_Icc_right ht₁.2.le) hinj₁ harc₁
  obtain ⟨v₂, hv₂, hv₂s⟩ := key t₁ 1 (Icc_subset_Icc_left ht₁.1.le) hinj₂ harc₂
  classical
  -- on the middle meridian both give the parameter `t₁`
  have hmid : ∀ q ∈ SB, v₁ (q, t₁) = v₂ (q, t₁) := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := hv₁s (q, t₁) ⟨hq, right_mem_Icc.2 ht₁.1.le⟩
    obtain ⟨h4, h5, h6⟩ := hv₂s (q, t₁) ⟨hq, left_mem_Icc.2 ht₁.2.le⟩
    refine Prod.ext (h1.trans h4.symm) ?_
    have he := h3.trans h6.symm
    rcases h5.2.lt_or_eq with hlt | h1'
    · exact hα.injOn ⟨h2.1, h2.2.trans_lt ht₁.2⟩ ⟨ht₁.1.le.trans h5.1, hlt⟩ he
    · -- the meridian at the start is kept, so the middle one cannot go there
      rw [h1', ← hα.closed] at h6
      have h7 : u (α t₁, q) = u (α 0, (u (α t₁, q)).2) := by
        rw [hfix _ (hu.bijOn.mapsTo ⟨hα.image ▸ mem_image_of_mem α (Ioo_subset_Icc_self ht₁), hq⟩).2]
        exact Prod.ext h6.symm rfl
      have hy1 : (α t₁, q) ∈ SA ×ˢ SB :=
        ⟨hα.image ▸ mem_image_of_mem α (Ioo_subset_Icc_self ht₁), hq⟩
      have hy2 : (α 0, (u (α t₁, q)).2) ∈ SA ×ˢ SB :=
        ⟨hα.image ▸ mem_image_of_mem α h01, (hu.bijOn.mapsTo hy1).2⟩
      have h8 := hu.bijOn.injOn hy1 hy2 h7
      linarith [hα.injOn ⟨ht₁.1.le, ht₁.2⟩ ⟨le_rfl, one_pos⟩ (Prod.mk.inj h8).1, ht₁.1]
  set u' : F × ℝ → F × ℝ := fun z ↦ if z.2 ≤ t₁ then v₁ z else v₂ z
  have hu₁ : EqOn u' v₁ (SB ×ˢ Icc 0 t₁) := fun z hz ↦ if_pos hz.2.2
  have hu₂ : EqOn u' v₂ (SB ×ˢ Icc t₁ 1) := by
    rintro ⟨q, t⟩ ⟨hq, ht⟩
    by_cases h : t ≤ t₁
    · obtain rfl : t = t₁ := le_antisymm h ht.1
      exact (if_pos le_rfl).trans (hmid q hq)
    · exact if_neg h
  have hcover : SB ×ˢ Icc (0 : ℝ) t₁ ∪ SB ×ˢ Icc t₁ 1 = SB ×ˢ Icc (0 : ℝ) 1 := by
    rw [← prod_union, Icc_union_Icc_eq_Icc ht₁.1.le ht₁.2.le]
  have hpl : IsPiecewiseAffineOn u' (SB ×ˢ Icc (0 : ℝ) 1) := hcover ▸
    (hv₁.congr hu₁).union (hSB.prod isClosed_Icc) (hSB.prod isClosed_Icc) (hv₂.congr hu₂)
  have hsplit : ∀ z ∈ SB ×ˢ Icc (0 : ℝ) 1, (u' z).2 ∈ Icc (0 : ℝ) 1 ∧
      α (u' z).2 = (u (α z.2, z.1)).1 ∧ (u' z).1 = (u (α z.2, z.1)).2 := by
    intro z hz
    rcases hcover.ge hz with h | h
    · obtain ⟨h1, h2, h3⟩ := hv₁s z h
      rw [hu₁ h]
      exact ⟨Icc_subset_Icc_right ht₁.2.le h2, h3, h1⟩
    · obtain ⟨h1, h2, h3⟩ := hv₂s z h
      rw [hu₂ h]
      exact ⟨Icc_subset_Icc_left ht₁.1.le h2, h3, h1⟩
  have hcomm : ∀ z ∈ SB ×ˢ Icc (0 : ℝ) 1, (α (u' z).2, (u' z).1) = u (α z.2, z.1) := fun z hz ↦
    Prod.ext (hsplit z hz).2.1 (hsplit z hz).2.2
  have hμ : ∀ z ∈ SB ×ˢ Icc (0 : ℝ) 1, (α z.2, z.1) ∈ SA ×ˢ SB := fun z hz ↦
    ⟨hα.image ▸ mem_image_of_mem α hz.2, hz.1⟩
  have hmaps : MapsTo u' (SB ×ˢ Icc (0 : ℝ) 1) (SB ×ˢ Icc 0 1) := fun z hz ↦
    ⟨(hsplit z hz).2.2 ▸ (hu.bijOn.mapsTo (hμ z hz)).2, (hsplit z hz).1⟩
  have hends : ∀ q ∈ SB, u' (q, 0) = (q, 0) ∧ u' (q, 1) = (q, 1) := by
    intro q hq
    have hq0 : (q, (0 : ℝ)) ∈ SB ×ˢ Icc 0 t₁ := ⟨hq, left_mem_Icc.2 ht₁.1.le⟩
    have hq1 : (q, (1 : ℝ)) ∈ SB ×ˢ Icc t₁ 1 := ⟨hq, right_mem_Icc.2 ht₁.2.le⟩
    obtain ⟨h1, h2, h3⟩ := hv₁s _ hq0
    obtain ⟨h4, h5, h6⟩ := hv₂s _ hq1
    simp only [hfix q hq] at h1 h3
    simp only [← hα.closed, hfix q hq] at h4 h6
    rw [hα.closed] at h6
    exact ⟨(hu₁ hq0).trans (Prod.ext h1 (hinj₁ h2 (left_mem_Icc.2 ht₁.1.le) h3)),
      (hu₂ hq1).trans (Prod.ext h4 (hinj₂ h5 (right_mem_Icc.2 ht₁.2.le) h6))⟩
  have hfibre : ∀ z ∈ SB ×ˢ Icc (0 : ℝ) 1, ∀ w ∈ SB ×ˢ Icc (0 : ℝ) 1,
      α z.2 = α w.2 → z.1 = w.1 → z = w ∨ (z.2 ∈ ({0, 1} : Set ℝ) ∧ w.2 ∈ ({0, 1} : Set ℝ)) := by
    intro z hz w hw he he'
    rcases hz.2.2.lt_or_eq with hz1 | hz1 <;> rcases hw.2.2.lt_or_eq with hw1 | hw1
    · exact Or.inl (Prod.ext he' (hα.injOn ⟨hz.2.1, hz1⟩ ⟨hw.2.1, hw1⟩ he))
    · rw [hw1, ← hα.closed] at he
      exact Or.inr ⟨Or.inl (hα.injOn ⟨hz.2.1, hz1⟩ ⟨le_rfl, one_pos⟩ he), Or.inr hw1⟩
    · rw [hz1, ← hα.closed] at he
      exact Or.inr ⟨Or.inr hz1, Or.inl (hα.injOn ⟨hw.2.1, hw1⟩ ⟨le_rfl, one_pos⟩ he.symm)⟩
    · exact Or.inl (Prod.ext he' (hz1.trans hw1.symm))
  have hid : ∀ z ∈ SB ×ˢ ({0, 1} : Set ℝ), u' z = z := by
    rintro ⟨q, t⟩ ⟨hq, rfl | rfl⟩
    exacts [(hends q hq).1, (hends q hq).2]
  refine ⟨u', ⟨hpl, hmaps, fun z hz w hw he ↦ ?_, fun y hy ↦ ?_⟩, hid, hcomm⟩
  · have h := hcomm z hz
    rw [he, hcomm w hw] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hu.bijOn.injOn (hμ w hw) (hμ z hz) h)
    rcases hfibre z hz w hw h1.symm h2.symm with h3 | ⟨h3, h4⟩
    · exact h3
    · rwa [hid z ⟨hz.1, h3⟩, hid w ⟨hw.1, h4⟩] at he
  · obtain ⟨⟨a, q⟩, ⟨ha, hq⟩, he⟩ := hu.bijOn.surjOn (hμ y hy)
    obtain ⟨t, ht, rfl⟩ := hα.image.ge ha
    have h := hcomm (q, t) ⟨hq, ht⟩
    rw [he] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rcases hfibre _ (hmaps (⟨hq, ht⟩ : (q, t) ∈ SB ×ˢ Icc (0 : ℝ) 1)) y hy h1 h2 with h3 | ⟨-, h4⟩
    · exact ⟨(q, t), ⟨hq, ht⟩, h3⟩
    · exact ⟨y, hy, hid y ⟨hy.1, h4⟩⟩

/-- **An isotopy of the torus.**  A bijection keeping the meridian and the two arcs, the image of
whose longitude does not turn round the meridian, is isotopic to the identity. -/
theorem exists_torus_isotopy (hα : IsLoopParam α SA) (hβ : IsLoopParam β SB)
    (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) {u : E × F → E × F}
    (hu : IsPiecewiseAffineBijOn u (SA ×ˢ SB) (SA ×ˢ SB))
    (hfix : ∀ q ∈ SB, u (α 0, q) = (α 0, q))
    (harc₁ : MapsTo u ((α '' Icc 0 t₁) ×ˢ SB) ((α '' Icc 0 t₁) ×ˢ SB))
    (harc₂ : MapsTo u ((α '' Icc t₁ 1) ×ˢ SB) ((α '' Icc t₁ 1) ×ˢ SB)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1))
    (hfl : ∀ t ∈ Icc (0 : ℝ) 1, loopCover β (f t) = (u (α t, β 0)).2)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    IsotopicToId (SA ×ˢ SB) ({α 0} ×ˢ SB) u := by
  obtain ⟨u', hu', hid, hcomm⟩ :=
    exists_cut hα ht₁ hu hβ.isCompact.isClosed hfix harc₁ harc₂
  have hβ0 : β 0 ∈ SB := hβ.image ▸ mem_image_of_mem β (left_mem_Icc.2 zero_le_one)
  obtain ⟨H, hH, h0, h1, hrim⟩ := hβ.isotopicToId_of_turning_zero hu' hid hf (fun t ht ↦ by
    rw [hfl t ht, ← hcomm (β 0, t) ⟨hβ0, ht⟩]
    simp [annulusMap, hβ.loopCover_eq (left_mem_Icc.2 zero_le_one)]) hf0 hf1
  obtain ⟨Sec, hSec, hsec⟩ := hα.exists_segment_sections
  set Z := SB ×ˢ Icc (0 : ℝ) 1
  set X := Z ×ˢ Icc (0 : ℝ) 1
  set p : (F × ℝ) × ℝ → (E × F) × ℝ := fun w ↦ ((α w.1.2, w.1.1), w.2)
  have hsnd : IsPiecewiseAffineOn (fun w : (F × ℝ) × ℝ ↦ w.2) X :=
    isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ (F × ℝ) ℝ).toContinuousAffineMap _
  have hfst : ∀ (g : (F × ℝ) × ℝ → F × ℝ), IsPiecewiseAffineOn g X → MapsTo g X Z →
      IsPiecewiseAffineOn (fun w ↦ ((α (g w).2, (g w).1) : E × F)) X := fun g hg hgm ↦
    (hα.pl.comp ((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ F ℝ).toContinuousAffineMap univ).comp hg (mapsTo_univ _ _))
        fun w hw ↦ (hgm hw).2).prodMk
      ((isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ F ℝ).toContinuousAffineMap univ).comp hg (mapsTo_univ _ _))
  have hp : IsPiecewiseAffineOn p X :=
    (hfst (fun w ↦ w.1) (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (F × ℝ) ℝ).toContinuousAffineMap _) fun w hw ↦ hw.1).prodMk hsnd
  have hpX : p '' X = (SA ×ˢ SB) ×ˢ Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨hα.image ▸ mem_image_of_mem α hw.1.2, hw.1.1⟩, hw.2⟩
    · rintro ⟨⟨a, q⟩, τ⟩ ⟨⟨ha, hq⟩, hτ⟩
      obtain ⟨t, ht, rfl⟩ := hα.image.ge ha
      exact ⟨((q, t), τ), ⟨⟨hq, ht⟩, hτ⟩, rfl⟩
  have hlevel : ∀ τ ∈ Icc (0 : ℝ) 1, BijOn (fun z ↦ H (z, τ)) Z Z := fun τ hτ ↦ hH.bijOn_level hτ
  set k : (F × ℝ) × ℝ → E × F := fun w ↦ (α (H w).2, (H w).1)
  have hk : IsPiecewiseAffineOn k X :=
    hfst H hH.isPiecewiseAffineOn fun w hw ↦ (hlevel w.2 hw.2).mapsTo hw.1
  have hfib : ∀ z ∈ Z, ∀ w ∈ Z, α z.2 = α w.2 → z.1 = w.1 →
      z = w ∨ (z ∈ SB ×ˢ ({0, 1} : Set ℝ) ∧ w ∈ SB ×ˢ ({0, 1} : Set ℝ)) := by
    intro z hz w hw he he'
    rcases hz.2.2.lt_or_eq with hz1 | hz1 <;> rcases hw.2.2.lt_or_eq with hw1 | hw1
    · exact Or.inl (Prod.ext he' (hα.injOn ⟨hz.2.1, hz1⟩ ⟨hw.2.1, hw1⟩ he))
    · rw [hw1, ← hα.closed] at he
      exact Or.inr ⟨⟨hz.1, Or.inl (hα.injOn ⟨hz.2.1, hz1⟩ ⟨le_rfl, one_pos⟩ he)⟩,
        hw.1, Or.inr hw1⟩
    · rw [hz1, ← hα.closed] at he
      exact Or.inr ⟨⟨hz.1, Or.inr hz1⟩,
        hw.1, Or.inl (hα.injOn ⟨hw.2.1, hw1⟩ ⟨le_rfl, one_pos⟩ he.symm)⟩
    · exact Or.inl (Prod.ext he' (hz1.trans hw1.symm))
  let lift : (E →ᴬ[ℝ] ℝ) → ((E × F) × ℝ →ᴬ[ℝ] (F × ℝ) × ℝ) := fun a ↦
    (((ContinuousLinearMap.snd ℝ E F).comp
        (ContinuousLinearMap.fst ℝ (E × F) ℝ)).toContinuousAffineMap.prod
      (a.comp ((ContinuousLinearMap.fst ℝ E F).comp
        (ContinuousLinearMap.fst ℝ (E × F) ℝ)).toContinuousAffineMap)).prod
      (ContinuousLinearMap.snd ℝ (E × F) ℝ).toContinuousAffineMap
  obtain ⟨G, hG, hGk⟩ := exists_descend ((hβ.isCompact.prod isCompact_Icc).prod isCompact_Icc) hp
    hpX (hSec.image lift) (fun w hw ↦ by
      obtain ⟨a, ha, hat⟩ := hsec w.1.2 hw.1.2
      refine ⟨lift a, mem_image_of_mem _ ha, ?_⟩
      simp [lift, p, hat]) hk (by
      rintro ⟨z, τ⟩ ⟨hz, hτ⟩ ⟨w, τ'⟩ ⟨hw, -⟩ he
      obtain ⟨he1, rfl : τ = τ'⟩ := Prod.mk.inj he
      obtain ⟨he2, he3⟩ := Prod.mk.inj he1
      rcases hfib z hz w hw he2 he3 with rfl | ⟨hr, hr'⟩
      · rfl
      · simp only [k]
        rw [hrim z ⟨hr, hz⟩ τ hτ, hrim w ⟨hr', hw⟩ τ hτ]
        exact Prod.ext he2 he3)
  have hval : ∀ z ∈ Z, ∀ τ ∈ Icc (0 : ℝ) 1,
      G ((α z.2, z.1), τ) = (α (H (z, τ)).2, (H (z, τ)).1) := fun z hz τ hτ ↦
    hGk (z, τ) ⟨hz, hτ⟩
  have hsurj : ∀ y ∈ SA ×ˢ SB, ∃ z ∈ Z, y = (α z.2, z.1) := by
    rintro ⟨a, q⟩ ⟨ha, hq⟩
    obtain ⟨t, ht, rfl⟩ := hα.image.ge ha
    exact ⟨(q, t), ⟨hq, ht⟩, rfl⟩
  have hfam : IsFamily (SA ×ˢ SB) G := by
    refine .of_levels hG fun τ hτ ↦ ⟨fun y hy ↦ ?_, fun y hy y' hy' he ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨z, hz, rfl⟩ := hsurj y hy
      simp only [hval z hz τ hτ]
      exact ⟨hα.image ▸ mem_image_of_mem α ((hlevel τ hτ).mapsTo hz).2,
        ((hlevel τ hτ).mapsTo hz).1⟩
    · obtain ⟨z, hz, rfl⟩ := hsurj y hy
      obtain ⟨w, hw, rfl⟩ := hsurj y' hy'
      simp only [hval z hz τ hτ, hval w hw τ hτ, Prod.mk.injEq] at he
      rcases hfib _ ((hlevel τ hτ).mapsTo hz) _ ((hlevel τ hτ).mapsTo hw) he.1 he.2 with
        h | ⟨hr, hr'⟩
      · rw [(hlevel τ hτ).injOn hz hw h]
      · have hz' : H (z, τ) = z :=
          (hlevel τ hτ).injOn ((hlevel τ hτ).mapsTo hz) hz (hrim _ ⟨hr, (hlevel τ hτ).mapsTo hz⟩ τ hτ)
        have hw' : H (w, τ) = w :=
          (hlevel τ hτ).injOn ((hlevel τ hτ).mapsTo hw) hw (hrim _ ⟨hr', (hlevel τ hτ).mapsTo hw⟩ τ hτ)
        rw [hz', hw'] at he
        exact Prod.ext he.1 he.2
    · obtain ⟨z, hz, rfl⟩ := hsurj y hy
      obtain ⟨w, hw, hwz⟩ := (hlevel τ hτ).surjOn hz
      refine ⟨(α w.2, w.1), ⟨hα.image ▸ mem_image_of_mem α hw.2, hw.1⟩, ?_⟩
      simp only [hval w hw τ hτ]
      rw [show H (w, τ) = z from hwz]
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨G, hfam, fun y hy ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hsurj y hy
    rw [hval z hz 0 hI0, h0 z hz]
  · obtain ⟨z, hz, rfl⟩ := hsurj y hy
    rw [hval z hz 1 hI1, h1 z hz, hcomm z hz]
  · rintro ⟨a, q⟩ ⟨⟨rfl, hq⟩, -⟩ τ hτ
    have hz : (q, (0 : ℝ)) ∈ Z := ⟨hq, hI0⟩
    rw [hval (q, 0) hz τ hτ, hrim (q, 0) ⟨⟨hq, Or.inl rfl⟩, hz⟩ τ hτ]

end Isotopy

/-- A disc is the bottom and the wall of a box, by a bijection with prescribed values on the
rim. -/
theorem exists_cupChart {A RA : Set E} (hA : Ends.IsPLCell 1 A RA)
    {ψ : (Fin 2 → ℝ) → E} (hψ : IsPiecewiseAffineBijOn ψ (plSphere 1) RA) :
    ∃ (χ : (Fin 2 → ℝ) × ℝ → E) (χ' : E → (Fin 2 → ℝ) × ℝ),
      IsPiecewiseAffineBijOn χ (plBall 2 ×ˢ {0} ∪ plSphere 1 ×ˢ Icc 0 (1 / 2)) A ∧
      IsPiecewiseAffineBijOn χ' A (plBall 2 ×ˢ {0} ∪ plSphere 1 ×ˢ Icc 0 (1 / 2)) ∧
      InvOn χ' χ (plBall 2 ×ˢ {0} ∪ plSphere 1 ×ˢ Icc 0 (1 / 2)) A ∧
      ∀ x ∈ plSphere 1, χ (x, 1 / 2) = ψ x := by
  set C : Set ((Fin 2 → ℝ) × ℝ) := plBall 2 ×ˢ {0} ∪ plSphere 1 ×ˢ Icc 0 (1 / 2)
  set W := Ends.wallPoint 1
  have hcup := Ends.isPLCell_cup 1
  set back : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ) × ℝ :=
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i.castSucc).toContinuousAffineMap.prod
    ((1 / 4 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
      (Fin.last 2)).toContinuousAffineMap + ContinuousAffineMap.const ℝ _ 1))
  have hback : ∀ z, back (W z) = z := fun z ↦ by
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · simp [back, W, Ends.wallPoint_apply]
    · have h : W z (Fin.last 2) = 4 * z.2 - 1 := by
        rw [Ends.wallPoint_apply]
        exact Fin.snoc_last _ _
      simp [back]
      rw [show (2 : Fin (1 + 2)) = Fin.last 2 from rfl, h]
      ring
  have hW : IsPiecewiseAffineBijOn W C (W '' C) :=
    .of_affine _ Ends.wallPoint_injective.injOn.bijOn_image
  have hW' : IsPiecewiseAffineBijOn back (W '' C) C := by
    refine .of_affine back ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rwa [hback]
    · rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ he
      rw [hback, hback] at he
      rw [he]
    · exact fun z hz ↦ ⟨W z, mem_image_of_mem _ hz, hback z⟩
  have hrim : IsPiecewiseAffineBijOn (fun w ↦ ψ (back w).1)
      (W '' (plSphere 1 ×ˢ {(1 / 2 : ℝ)})) RA := by
    refine hψ.comp (t := plSphere 1) ⟨(isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap.comp back) _).congr
        fun _ _ ↦ rfl, ?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      simp only [hback]
      exact hz.1
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
      simp only [hback] at he
      rw [Prod.ext he (hz.2.trans (mem_singleton_iff.1 hw.2).symm)]
    · exact fun x hx ↦ ⟨W (x, 1 / 2), mem_image_of_mem _ ⟨hx, rfl⟩, by simp [hback]⟩
  have h0 : W ((0 : Fin 2 → ℝ), 0) ∈ W '' C := mem_image_of_mem _
    (Or.inl ⟨(Ends.zero_mem_plBall_sdiff 1).1, rfl⟩)
  have h0' : W ((0 : Fin 2 → ℝ), 0) ∉ W '' (plSphere 1 ×ˢ {(1 / 2 : ℝ)}) := by
    rintro ⟨z, hz, he⟩
    rw [Ends.wallPoint_injective he] at hz
    have := mem_singleton_iff.1 hz.2
    norm_num at this
  obtain ⟨j, -, hj, -, -, hjs, -⟩ := hA.exists_chart
  have hy0 : j 0 ∈ A := hj.bijOn.mapsTo (Ends.zero_mem_plBall_sdiff 1).1
  have hy0' : j 0 ∉ RA := fun hmem ↦ by
    obtain ⟨x, hx, hxe⟩ := hjs.bijOn.surjOn hmem
    exact (Ends.zero_mem_plBall_sdiff 1).2
      (hj.bijOn.injOn (plSphere_subset_plBall 1 hx) (Ends.zero_mem_plBall_sdiff 1).1 hxe ▸ hx)
  obtain ⟨g, hg, hgrim, -⟩ := hcup.exists_extend hA hrim h0 h0' hy0 hy0'
  have hχ : IsPiecewiseAffineBijOn (g ∘ W) C A := hg.comp hW
  obtain ⟨k, k', hk, -, hkk, -, -⟩ := hcup.exists_chart
  obtain ⟨m, hm, hminv⟩ := (IsConvexUnion.of_convex (convex_plBall 2)
    (isCompact_plBall 2)).exists_inverse (F := E) (hg.comp hk)
  refine ⟨g ∘ W, back ∘ k ∘ m, hχ, hW'.comp (hk.comp hm),
    ⟨fun z hz ↦ ?_, fun y hy ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have h1 := hW.bijOn.mapsTo hz
    obtain ⟨x, hx, hxe⟩ := hk.bijOn.surjOn h1
    simp only [comp_apply]
    have h2 : m ((g ∘ k) x) = x := hminv.1 hx
    rw [comp_apply, hxe] at h2
    rw [h2, hxe, hback]
  · obtain ⟨z, hz, hze⟩ := hW.bijOn.surjOn (hk.bijOn.mapsTo (hm.bijOn.mapsTo hy))
    simp only [comp_apply]
    rw [← hze, hback, hze]
    exact hminv.2 hy
  · simp only [comp_apply]
    rw [hgrim (mem_image_of_mem _ (show (x, (1 / 2 : ℝ)) ∈ plSphere 1 ×ˢ {(1 / 2 : ℝ)} from ⟨hx, rfl⟩))]
    exact congrArg (fun z ↦ ψ z.1) (hback (x, 1 / 2))

omit [FiniteDimensional ℝ F] in
/-- **Extending over the solid torus.**  A bijection of the boundary tori of two solid tori which
respects a meridian and a division of the longitude, the image of whose longitude does not turn,
extends to the solid tori. -/
theorem exists_solidTorus_extension {A RA : Set E} {A' RA' : Set E'} {RB : Set F} {RB' : Set F'}
    (hA : Ends.IsPLCell 1 A RA) (hA' : Ends.IsPLCell 1 A' RA') {α : ℝ → E} {α' : ℝ → E'}
    {β : ℝ → F} {β' : ℝ → F'} (hα : IsLoopParam α RA) (hα' : IsLoopParam α' RA')
    (hβ : IsLoopParam β RB) (hβ' : IsLoopParam β' RB') {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1)
    {h : E × F → E' × F'} (hh : IsPiecewiseAffineBijOn h (RA ×ˢ RB) (RA' ×ˢ RB'))
    (hmer : h '' ({α 0} ×ˢ RB) = {α' 0} ×ˢ RB')
    (harc₁ : MapsTo h ((α '' Icc 0 t₁) ×ˢ RB) ((α' '' Icc 0 t₁) ×ˢ RB'))
    (harc₂ : MapsTo h ((α '' Icc t₁ 1) ×ˢ RB) ((α' '' Icc t₁ 1) ×ˢ RB'))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hfl : ∀ t ∈ Icc (0 : ℝ) 1, loopCover β' (f t) = (h (α t, β 0)).2) (hf01 : f 0 = f 1) :
    ∃ g, IsPiecewiseAffineBijOn g (A ×ˢ RB) (A' ×ˢ RB') ∧ EqOn g h (RA ×ˢ RB) := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hα0 : α 0 ∈ RA := hα.image ▸ mem_image_of_mem α hI0
  -- the meridian
  set ρ : F → F' := fun q ↦ (h (α 0, q)).2
  have hρmem : ∀ q ∈ RB, h (α 0, q) = (α' 0, ρ q) := fun q hq ↦ by
    have := hmer.le (mem_image_of_mem h (⟨rfl, hq⟩ : (α 0, q) ∈ ({α 0} : Set E) ×ˢ RB))
    exact Prod.ext this.1 rfl
  have hρ : IsPiecewiseAffineBijOn ρ RB RB' := by
    refine ⟨((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ E' F').toContinuousAffineMap univ).comp
      (hh.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousAffineMap.const ℝ F (α 0)).prod (ContinuousAffineMap.id ℝ F)) RB)
        fun q hq ↦ ⟨hα0, hq⟩) (mapsTo_univ _ _)).congr fun _ _ ↦ rfl,
      fun q hq ↦ (hh.bijOn.mapsTo ⟨hα0, hq⟩).2, fun q hq q' hq' he ↦ ?_, fun y hy ↦ ?_⟩
    · exact (Prod.mk.inj (hh.bijOn.injOn ⟨hα0, hq⟩ ⟨hα0, hq'⟩ (by rw [hρmem q hq, hρmem q' hq', he]))).2
    · obtain ⟨⟨a, q⟩, ⟨ha, hq⟩, he⟩ := hmer.ge (⟨rfl, hy⟩ : (α' 0, y) ∈ ({α' 0} : Set E') ×ˢ RB')
      obtain rfl : a = α 0 := ha
      exact ⟨q, hq, by simp only [ρ, he]⟩
  -- the longitude, and the torus in the second pair
  obtain ⟨φ, hφ, hφα⟩ := hα.exists_bijOn hα'
  obtain ⟨φ', hφ', hφ'α⟩ := hα'.exists_bijOn hα
  set δ := ρ ∘ β
  have hδ : IsLoopParam δ RB' := hβ.map hρ
  obtain ⟨ρ', hρ', hρ'δ⟩ := hδ.exists_bijOn hβ
  have hρinv : ∀ q' ∈ RB', ρ' q' ∈ RB ∧ ρ (ρ' q') = q' := fun q' hq' ↦ by
    obtain ⟨s, hs, rfl⟩ := hδ.image.ge hq'
    refine ⟨hρ'.bijOn.mapsTo hq', ?_⟩
    rw [← hδ.loopCover_eq hs, hρ'δ]
    rfl
  have hφinv : ∀ a ∈ RA', φ' a ∈ RA ∧ φ (φ' a) = a := fun a ha ↦ by
    obtain ⟨s, hs, rfl⟩ := hα'.image.ge ha
    exact ⟨hφ'.bijOn.mapsTo ha, by rw [← hα'.loopCover_eq hs, hφ'α, hφα]⟩
  have hφ'α' : ∀ t ∈ Icc (0 : ℝ) 1, φ' (α' t) = α t := fun t ht ↦ by
    rw [← hα'.loopCover_eq ht, hφ'α, hα.loopCover_eq ht]
  set u : E' × F' → E' × F' := h ∘ Prod.map φ' ρ'
  have hu : IsPiecewiseAffineBijOn u (RA' ×ˢ RB') (RA' ×ˢ RB') :=
    hh.comp (isPiecewiseAffineBijOn_prodMap hφ' hρ')
  have hfix : ∀ q ∈ RB', u (α' 0, q) = (α' 0, q) := fun q hq ↦ by
    simp only [u, comp_apply, Prod.map, hφ'α' 0 hI0]
    rw [hρmem _ (hρinv q hq).1, (hρinv q hq).2]
  have harc : ∀ a b : ℝ, Icc a b ⊆ Icc 0 1 →
      MapsTo h ((α '' Icc a b) ×ˢ RB) ((α' '' Icc a b) ×ˢ RB') →
      MapsTo u ((α' '' Icc a b) ×ˢ RB') ((α' '' Icc a b) ×ˢ RB') := by
    rintro a b hab hm ⟨x, q⟩ ⟨⟨t, ht, rfl⟩, hq⟩
    exact hm ⟨⟨t, ht, (hφ'α' t (hab ht)).symm⟩, (hρinv q hq).1⟩
  have hδ0 : δ 0 ∈ RB' := hδ.image ▸ mem_image_of_mem δ hI0
  have hρ'0 : ρ' (δ 0) = β 0 := by
    rw [← hδ.loopCover_eq hI0, hρ'δ, hβ.loopCover_eq hI0]
  obtain ⟨f', hf', hf'l, hf'0, hf'1⟩ := hβ'.exists_lift_other hδ
    (v := fun t ↦ (u (α' t, δ 0)).2) hf (fun t ht ↦ by
      simp only [u, comp_apply, Prod.map, hφ'α' t ht, hρ'0]
      exact hfl t ht) hf01 (by simp only [hfix _ hδ0])
  obtain ⟨G, hG, hG0, hG1, -⟩ := exists_torus_isotopy hα' hδ ht₁ hu hfix
    (harc 0 t₁ (Icc_subset_Icc_right ht₁.2.le) harc₁)
    (harc t₁ 1 (Icc_subset_Icc_left ht₁.1.le) harc₂) hf' hf'l hf'0 hf'1
  -- the model
  obtain ⟨j, -, -, -, -, hjs, -⟩ := hA.exists_chart
  have hball : Ends.IsPLCell 1 (plBall 2) (plSphere 1) :=
    ⟨id, .of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _), image_id _⟩
  obtain ⟨σ, hσ⟩ := exists_loopParam_of_cell hball
  obtain ⟨ψ, hψ, hψσ⟩ := hσ.exists_bijOn hα
  obtain ⟨ψ₁, hψ₁, hψ₁α⟩ := hα'.exists_bijOn hσ
  have hψ' : IsPiecewiseAffineBijOn (φ ∘ ψ) (plSphere 1) RA' := hφ.comp hψ
  obtain ⟨χ, χi, hχ, hχi, hχinv, hχrim⟩ := exists_cupChart hA hψ
  obtain ⟨χ', χi', hχ', hχi', hχ'inv, hχ'rim⟩ := exists_cupChart hA' hψ'
  have hψ₁inv : ∀ x ∈ plSphere 1, ψ₁ (φ (ψ x)) = x := fun x hx ↦ by
    obtain ⟨s, hs, rfl⟩ := hσ.image.ge hx
    rw [← hσ.loopCover_eq hs, hψσ, hφα, hψ₁α]
  have hψ₁' : ∀ a ∈ RA', ψ₁ a ∈ plSphere 1 ∧ φ (ψ (ψ₁ a)) = a := fun a ha ↦ by
    refine ⟨hψ₁.bijOn.mapsTo ha, ?_⟩
    obtain ⟨s, hs, rfl⟩ := hα'.image.ge ha
    rw [← hα'.loopCover_eq hs, hψ₁α, hψσ, hφα]
  set Wall : Set (((Fin 2 → ℝ) × ℝ) × F) := (plSphere 1 ×ˢ Icc 0 (1 / 2)) ×ˢ RB
  set Wall' : Set (((Fin 2 → ℝ) × ℝ) × F') := (plSphere 1 ×ˢ Icc 0 (1 / 2)) ×ˢ RB'
  let swap : ((E' × ℝ) × F') →ᴬ[ℝ] (E' × F') × ℝ :=
    ((((ContinuousLinearMap.fst ℝ E' ℝ).comp (ContinuousLinearMap.fst ℝ (E' × ℝ) F')).prod
      (ContinuousLinearMap.snd ℝ (E' × ℝ) F')).prod
      ((ContinuousLinearMap.snd ℝ E' ℝ).comp
        (ContinuousLinearMap.fst ℝ (E' × ℝ) F'))).toContinuousAffineMap
  let swap' : ((E' × F') × ℝ) →ᴬ[ℝ] (E' × ℝ) × F' :=
    ((((ContinuousLinearMap.fst ℝ E' F').comp (ContinuousLinearMap.fst ℝ (E' × F') ℝ)).prod
      (ContinuousLinearMap.snd ℝ (E' × F') ℝ)).prod
      ((ContinuousLinearMap.snd ℝ E' F').comp
        (ContinuousLinearMap.fst ℝ (E' × F') ℝ))).toContinuousAffineMap
  have hscale : ∀ c a b a' b' : ℝ, 0 < c → c * a = a' → c * b = b' →
      IsPiecewiseAffineBijOn (fun x : ℝ ↦ c * x) (Icc a b) (Icc a' b') := fun c a b a' b' hc ha hb ↦
    ⟨(isPiecewiseAffineOn_continuousAffineMap (c • ContinuousAffineMap.id ℝ ℝ) _).congr
      fun x _ ↦ by simp, fun x hx ↦ ⟨ha ▸ mul_le_mul_of_nonneg_left hx.1 hc.le,
        hb ▸ mul_le_mul_of_nonneg_left hx.2 hc.le⟩,
      fun x _ y _ he ↦ mul_left_cancel₀ hc.ne' he, fun y hy ↦ ⟨y / c,
        ⟨(le_div_iff₀ hc).2 (by linarith [hy.1]), (div_le_iff₀ hc).2 (by linarith [hy.2])⟩,
        mul_div_cancel₀ y hc.ne'⟩⟩
  have hin : IsPiecewiseAffineBijOn (fun z ↦ swap (Prod.map (Prod.map (φ ∘ ψ) (fun s ↦ 2 * s)) ρ z))
      Wall ((RA' ×ˢ RB') ×ˢ Icc 0 1) := by
    refine (IsPiecewiseAffineBijOn.of_affine (s := (RA' ×ˢ Icc (0 : ℝ) 1) ×ˢ RB')
      (t := (RA' ×ˢ RB') ×ˢ Icc (0 : ℝ) 1) swap ⟨fun z hz ↦ ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩,
      fun z _ w _ he ↦ ?_, fun z hz ↦ ⟨((z.1.1, z.2), z.1.2), ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩, rfl⟩⟩).comp
      (isPiecewiseAffineBijOn_prodMap (isPiecewiseAffineBijOn_prodMap hψ'
        (hscale 2 0 (1 / 2) 0 1 two_pos (mul_zero _) (by norm_num))) hρ)
    obtain ⟨h1, h2⟩ := Prod.mk.inj (he : ((z.1.1, z.2), z.1.2) = ((w.1.1, w.2), w.1.2))
    exact Prod.ext (Prod.ext (Prod.mk.inj h1).1 h2) (Prod.mk.inj h1).2
  have hout : IsPiecewiseAffineBijOn (fun z ↦ Prod.map (Prod.map ψ₁ (fun τ ↦ 1 / 2 * τ)) id (swap' z))
      ((RA' ×ˢ RB') ×ˢ Icc 0 1) Wall' := by
    refine (isPiecewiseAffineBijOn_prodMap (isPiecewiseAffineBijOn_prodMap hψ₁
      (hscale (1 / 2) 0 1 0 (1 / 2) one_half_pos (mul_zero _) (mul_one _)))
        (IsPiecewiseAffineBijOn.of_affine (ContinuousAffineMap.id ℝ F') (bijOn_id RB'))).comp
      (IsPiecewiseAffineBijOn.of_affine (s := (RA' ×ˢ RB') ×ˢ Icc (0 : ℝ) 1)
        (t := (RA' ×ˢ Icc (0 : ℝ) 1) ×ˢ RB') swap' ⟨fun z hz ↦ ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩,
        fun z _ w _ he ↦ ?_, fun z hz ↦ ⟨((z.1.1, z.2), z.1.2), ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩, rfl⟩⟩)
    obtain ⟨h1, h2⟩ := Prod.mk.inj (he : ((z.1.1, z.2), z.1.2) = ((w.1.1, w.2), w.1.2))
    exact Prod.ext (Prod.ext (Prod.mk.inj h1).1 h2) (Prod.mk.inj h1).2
  set wallMap : ((Fin 2 → ℝ) × ℝ) × F → ((Fin 2 → ℝ) × ℝ) × F' := fun z ↦
    Prod.map (Prod.map ψ₁ (fun τ ↦ 1 / 2 * τ)) id (swap'
      (levelMap G (swap (Prod.map (Prod.map (φ ∘ ψ) (fun s ↦ 2 * s)) ρ z))))
  have hwall : IsPiecewiseAffineBijOn wallMap Wall Wall' := (hout.comp hG).comp hin
  have hbot : IsPiecewiseAffineBijOn (Prod.map id ρ) ((plBall 2 ×ˢ {(0 : ℝ)}) ×ˢ RB)
      ((plBall 2 ×ˢ {(0 : ℝ)}) ×ˢ RB') :=
    isPiecewiseAffineBijOn_prodMap
      (IsPiecewiseAffineBijOn.of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _)) hρ
  have hwall0 : ∀ x ∈ plSphere 1, ∀ q ∈ RB, wallMap ((x, 0), q) = ((x, 0), ρ q) := by
    intro x hx q hq
    have hy : (φ (ψ x), ρ q) ∈ RA' ×ˢ RB' := ⟨hψ'.bijOn.mapsTo hx, hρ.bijOn.mapsTo hq⟩
    simp [wallMap, swap, swap', levelMap, hG0 _ hy, hψ₁inv x hx]
  have hwall1 : ∀ x ∈ plSphere 1, ∀ q ∈ RB,
      wallMap ((x, 1 / 2), q) = ((ψ₁ (h (ψ x, q)).1, 1 / 2), (h (ψ x, q)).2) := by
    intro x hx q hq
    have hy : (φ (ψ x), ρ q) ∈ RA' ×ˢ RB' := ⟨hψ'.bijOn.mapsTo hx, hρ.bijOn.mapsTo hq⟩
    have hρ'q : ρ' (ρ q) = q := hρ.bijOn.injOn (hρinv _ hy.2).1 hq (hρinv _ hy.2).2
    have hφ'x : φ' (φ (ψ x)) = ψ x :=
      hφ.bijOn.injOn (hφinv _ hy.1).1 (hψ.bijOn.mapsTo hx) (hφinv _ hy.1).2
    simp [wallMap, swap, swap', levelMap, hG1 _ hy, u, hφ'x, hρ'q]
  have hclosed : ∀ {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] (R : Set V), IsClosed R →
      IsClosed ((plBall 2 ×ˢ {(0 : ℝ)}) ×ˢ R) ∧
        IsClosed ((plSphere 1 ×ˢ Icc (0 : ℝ) (1 / 2)) ×ˢ R) := fun R hR ↦
    ⟨((isCompact_plBall 2).isClosed.prod isClosed_singleton).prod hR,
      ((isCompact_plSphere 1).isClosed.prod isClosed_Icc).prod hR⟩
  obtain ⟨m, hm, hmb, hmw⟩ := IsPiecewiseAffineBijOn.exists_union
    (hclosed RB hβ.isCompact.isClosed).1 (hclosed RB hβ.isCompact.isClosed).2 hbot hwall (by
      rintro ⟨⟨x, s⟩, q⟩ ⟨⟨⟨-, rfl : s = 0⟩, hq⟩, ⟨hx, -⟩, -⟩
      exact (hwall0 x hx q hq).symm) (by
      rintro ⟨⟨x, s⟩, q⟩ ⟨⟨⟨hx, rfl : s = 0⟩, hq⟩, ⟨hx', hs⟩, -⟩
      obtain ⟨q', hq', rfl⟩ := hρ.bijOn.surjOn hq
      exact ⟨((x, 0), q'), ⟨⟨⟨hx, rfl⟩, hq'⟩, ⟨hx', hs⟩, hq'⟩, rfl⟩)
  rw [← union_prod, ← union_prod] at hm
  have hid' : IsPiecewiseAffineBijOn (fun q : F ↦ q) RB RB :=
    IsPiecewiseAffineBijOn.of_affine (ContinuousAffineMap.id ℝ F) (bijOn_id RB)
  have hid'' : IsPiecewiseAffineBijOn (fun q : F' ↦ q) RB' RB' :=
    IsPiecewiseAffineBijOn.of_affine (ContinuousAffineMap.id ℝ F') (bijOn_id RB')
  refine ⟨_, (isPiecewiseAffineBijOn_prodMap hχ' hid'').comp
    (hm.comp (isPiecewiseAffineBijOn_prodMap hχi hid')), ?_⟩
  rintro ⟨a, q⟩ ⟨ha, hq⟩
  obtain ⟨x, hx, rfl⟩ := hψ.bijOn.surjOn ha
  have hxC : (x, (1 / 2 : ℝ)) ∈ plBall 2 ×ˢ {0} ∪ plSphere 1 ×ˢ Icc 0 (1 / 2) :=
    Or.inr ⟨hx, by norm_num⟩
  have h1 : χi (ψ x) = (x, 1 / 2) := hχrim x hx ▸ hχinv.1 hxC
  simp only [comp_apply, Prod.map]
  rw [h1, hmw ⟨⟨hx, by norm_num⟩, hq⟩, hwall1 x hx q hq]
  simp only
  have h2 := hψ₁' _ (hh.bijOn.mapsTo (⟨ha, hq⟩ : (ψ x, q) ∈ RA ×ˢ RB)).1
  rw [hχ'rim _ h2.1, comp_apply, h2.2]

end Canon.MarkedSphere
