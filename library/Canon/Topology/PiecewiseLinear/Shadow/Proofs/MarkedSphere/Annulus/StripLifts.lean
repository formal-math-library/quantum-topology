/-
Lifts to the strip of bijections of an annulus fixing both rims.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Annulus.Slab

/-!
# Lifts to the strip

A piecewise-affine bijection of the annulus which fixes both rims and carries the radial arc to an
arc of turning zero lifts to a bijection of the strip fixing both edges, which commutes with the
whole turns and is piecewise affine on compact sets.  If the lift keeps the vertical line point by
point, the bijection is isotopic to the identity fixing the rims.

## Main definitions

* `Canon.MarkedSphere.strip`, `Canon.MarkedSphere.IsStripLift`.

## Main results

* `Canon.MarkedSphere.IsLoopParam.exists_stripLift`.
* `Canon.MarkedSphere.IsStripLift.isotopicToId_of_line`: the straight case.
-/

noncomputable section

open Set Topology Function

namespace Canon.MarkedSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {γ : ℝ → E} {u : E × ℝ → E × ℝ} {F F' : ℝ × ℝ → ℝ × ℝ} {a : ℝ}

/-- The strip over the annulus. -/
def strip : Set (ℝ × ℝ) :=
  univ ×ˢ Icc (0 : ℝ) 1

/-- The strip is connected. -/
theorem isPreconnected_strip : IsPreconnected strip :=
  isPreconnected_univ.prod isPreconnected_Icc

/-- A slab lies in the strip. -/
theorem slab_subset_strip : slab a ⊆ strip :=
  prod_mono (subset_univ _) subset_rfl

omit [FiniteDimensional ℝ E] in
/-- Points of the strip lie over the annulus. -/
theorem IsLoopParam.annulusMap_mem (h : IsLoopParam γ S) {z : ℝ × ℝ} (hz : z ∈ strip) :
    annulusMap γ z ∈ S ×ˢ Icc (0 : ℝ) 1 :=
  ⟨h.loopCover_mem _, hz.2⟩

omit [FiniteDimensional ℝ E] in
/-- Two maps into the strip over the same map which agree at one point agree. -/
theorem IsLoopParam.strip_eqOn (h : IsLoopParam γ S) {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : IsPreconnected D) {f g : X → ℝ × ℝ} (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (he : ∀ z ∈ D, annulusMap γ (f z) = annulusMap γ (g z)) {z₀ : X} (hz₀ : z₀ ∈ D)
    (h₀ : f z₀ = g z₀) : EqOn f g D := fun z hz ↦
  Prod.ext (h.lift_eqOn hD hf.fst hg.fst (fun w hw ↦ congrArg Prod.fst (he w hw)) hz₀
    (congrArg Prod.fst h₀) hz) (Prod.ext_iff.1 (he z hz)).2

/-- The lift of a bijection of the annulus to the strip, with its inverse. -/
structure IsStripLift (γ : ℝ → E) (u : E × ℝ → E × ℝ) (F F' : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The lift is continuous. -/
  continuousOn : ContinuousOn F strip
  /-- The inverse is continuous. -/
  continuousOn' : ContinuousOn F' strip
  /-- The lift keeps the strip. -/
  mapsTo : MapsTo F strip strip
  /-- The inverse keeps the strip. -/
  mapsTo' : MapsTo F' strip strip
  /-- The inverse undoes the lift. -/
  invOn : InvOn F' F strip strip
  /-- It lies over the bijection. -/
  lift : ∀ z ∈ strip, annulusMap γ (F z) = u (annulusMap γ z)
  /-- The lower edge is fixed. -/
  bottom : ∀ s, F (s, 0) = (s, 0)
  /-- The upper edge is fixed. -/
  top : ∀ s, F (s, 1) = (s, 1)
  /-- It commutes with the whole turns. -/
  translate : ∀ (k : ℤ), ∀ z ∈ strip, F (z + ((k : ℝ), 0)) = F z + ((k : ℝ), 0)
  /-- The inverse is piecewise affine on compact parts of the strip. -/
  pl' : ∀ D, IsCompact D → D ⊆ strip → IsPiecewiseAffineOn F' D

/-- A piecewise-affine bijection of the annulus has a piecewise-affine inverse. -/
theorem IsLoopParam.exists_inverse_annulus (h : IsLoopParam γ S)
    (hu : IsPiecewiseAffineBijOn u (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ Icc (0 : ℝ) 1)) :
    ∃ u', IsPiecewiseAffineOn u' (S ×ˢ Icc (0 : ℝ) 1) ∧
      InvOn u' u (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ Icc (0 : ℝ) 1) ∧
      MapsTo u' (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ Icc (0 : ℝ) 1) := by
  set A := S ×ˢ Icc (0 : ℝ) 1
  set u' := invFunOn u A
  have hinv : InvOn u' u A A := hu.bijOn.invOn_invFunOn
  refine ⟨u', ?_, hinv, hu.bijOn.surjOn.mapsTo_invFunOn⟩
  set P : Fin 2 → Set (ℝ × ℝ) := ![Icc 0 (1 / 2) ×ˢ Icc 0 1, Icc (1 / 2) 1 ×ˢ Icc 0 1]
  have hPc : ∀ i, IsCompact (P i) ∧ Convex ℝ (P i) ∧ P i ⊆ slab 0 := fun i ↦ by
    fin_cases i <;>
      exact ⟨isCompact_Icc.prod isCompact_Icc, (convex_Icc _ _).prod (convex_Icc _ _),
        prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) subset_rfl⟩
  have hinj : ∀ i, InjOn (annulusMap γ) (P i) := by
    intro i z hz z' hz' he
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    obtain ⟨k, hk⟩ := h.loopCover_eq_iff.1 he1
    have hk' : |(k : ℝ)| ≤ 1 / 2 := by
      fin_cases i <;> obtain ⟨⟨h1, h2⟩, -⟩ := hz <;> obtain ⟨⟨h1', h2'⟩, -⟩ := hz' <;>
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have hk0 : k = 0 := by
      have : |(k : ℝ)| < ((1 : ℤ) : ℝ) := hk'.trans_lt (by norm_num)
      rw [← Int.cast_abs, Int.cast_lt] at this
      exact Int.abs_lt_one_iff.1 this
    subst hk0
    exact Prod.ext (by simpa using hk) he2
  have hpl : ∀ i, IsPiecewiseAffineOn (u ∘ annulusMap γ) (P i) := fun i ↦
    hu.isPiecewiseAffineOn.comp ((h.isPiecewiseAffineOn_annulusMap (hPc i).1))
      fun z hz ↦ h.annulusMap_mem (slab_subset_strip ((hPc i).2.2 hz))
  set Q : Fin 2 → Set (E × ℝ) := fun i ↦ (u ∘ annulusMap γ) '' P i
  have hQc : ∀ i, IsClosed (Q i) := fun i ↦
    ((hPc i).1.image_of_continuousOn (hpl i).1).isClosed
  have hQ : ∀ i, IsPiecewiseAffineOn u' (Q i) := by
    intro i
    have hmem : ∀ z ∈ P i, annulusMap γ z ∈ A := fun z hz ↦
      h.annulusMap_mem (slab_subset_strip ((hPc i).2.2 hz))
    obtain ⟨G, hG, hGinv⟩ := (IsConvexUnion.of_convex (hPc i).2.1 (hPc i).1).exists_inverse
      (F := E × ℝ) ⟨hpl i, (hu.bijOn.injOn.comp (hinj i) hmem).bijOn_image⟩
    refine ((h.isPiecewiseAffineOn_annulusMap (hPc i).1).comp hG.isPiecewiseAffineOn
      hG.bijOn.mapsTo).congr fun y hy ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hy
    simp only [comp_apply]
    rw [hinv.1 (hmem z hz), show G (u (annulusMap γ z)) = z from hGinv.1 hz]
  have hcover : Q 0 ∪ Q 1 = A := by
    simp only [Q, ← image_union]
    have : P 0 ∪ P 1 = slab (0 : ℝ) := by
      simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ← union_prod, slab, zero_add]
      rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [this, image_comp, h.image_slab, hu.bijOn.image_eq]
  exact hcover ▸ (hQ 0).union (hQc 0) (hQc 1) (hQ 1)

omit [FiniteDimensional ℝ E] in
/-- A continuous map of the annulus which fixes a point over `(0, 0)` lifts to the strip. -/
theorem IsLoopParam.exists_lift_map (h : IsLoopParam γ S)
    (hu : ContinuousOn u (S ×ˢ Icc (0 : ℝ) 1))
    (hmaps : MapsTo u (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ Icc (0 : ℝ) 1))
    (h₀ : u (annulusMap γ (0, 0)) = annulusMap γ (0, 0)) :
    ∃ G, ContinuousOn G strip ∧ MapsTo G strip strip ∧
      (∀ z ∈ strip, annulusMap γ (G z) = u (annulusMap γ z)) ∧ G (0, 0) = (0, 0) := by
  set cl : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, max 0 (min 1 z.2))
  have hcl : ∀ z, cl z ∈ strip := fun z ↦
    ⟨mem_univ _, le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclid : ∀ z ∈ strip, cl z = z := fun z hz ↦ by
    simp [cl, hz.2.1, hz.2.2]
  set v : ℝ × ℝ → E × ℝ := fun z ↦ u (annulusMap γ (cl z))
  have hv : Continuous v := hu.comp_continuous (h.continuous_annulusMap.comp (by fun_prop))
    fun z ↦ h.annulusMap_mem (hcl z)
  have hvm : ∀ z, v z ∈ S ×ˢ Icc (0 : ℝ) 1 := fun z ↦ hmaps (h.annulusMap_mem (hcl z))
  have hstart : v (0, 0) = annulusMap γ (0, 0) := by
    simp only [v]
    rw [hclid _ ⟨mem_univ _, le_rfl, zero_le_one⟩, h₀]
  obtain ⟨g, hg, hg₀, hgl⟩ := h.exists_lift hv.fst (fun z ↦ (hvm z).1) (z₀ := (0, 0)) (s₀ := 0)
    (by rw [hstart]; rfl)
  refine ⟨fun z ↦ (g z, (v z).2), (hg.prodMk hv.snd).continuousOn,
    fun z _ ↦ ⟨mem_univ _, (hvm z).2⟩, fun z hz ↦ ?_, ?_⟩
  · refine Prod.ext (by simp only [annulusMap, hgl]; simp only [v, hclid z hz]; rfl) ?_
    simp only [annulusMap, v, hclid z hz]
  · simp only [hg₀, hstart]
    rfl

/-- **The lift.**  If the image of the radial arc has turning zero, a bijection of the annulus
fixing the rims has a lift to the strip fixing both edges. -/
theorem IsLoopParam.exists_stripLift (h : IsLoopParam γ S)
    (hu : IsPiecewiseAffineBijOn u (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ Icc (0 : ℝ) 1))
    (hfix : EqOn u id (S ×ˢ ({0, 1} : Set ℝ))) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hfl : ∀ t ∈ Icc (0 : ℝ) 1, loopCover γ (f t) = (u (annulusMap γ (0, t))).1)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) : ∃ F F', IsStripLift γ u F F' := by
  obtain ⟨u', hu', hinv, hu'm⟩ := h.exists_inverse_annulus hu
  have hrim : ∀ s : ℝ, ∀ t ∈ ({0, 1} : Set ℝ), annulusMap γ (s, t) ∈ S ×ˢ ({0, 1} : Set ℝ) :=
    fun s t ht ↦ ⟨h.loopCover_mem _, ht⟩
  have hrim' : ∀ s : ℝ, ∀ t ∈ ({0, 1} : Set ℝ), (s, t) ∈ strip := fun s t ht ↦ by
    rcases ht with rfl | rfl <;> exact ⟨mem_univ _, by simp, by simp⟩
  obtain ⟨F, hFc, hFm, hFl, hF0⟩ := h.exists_lift_map hu.isPiecewiseAffineOn.1 hu.bijOn.mapsTo
    (hfix (hrim 0 0 (by simp)))
  obtain ⟨F', hF'c, hF'm, hF'l, hF'0⟩ := h.exists_lift_map hu'.1 hu'm (by
    have := hinv.1 (h.annulusMap_mem (γ := γ) (hrim' 0 0 (by simp)))
    rwa [show u (annulusMap γ (0, 0)) = annulusMap γ (0, 0) from hfix (hrim 0 0 (by simp))] at this)
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ strip := hrim' 0 0 (by simp)
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, F (0, t) = (f t, (u (annulusMap γ (0, t))).2) := by
    have hm : MapsTo (fun t : ℝ ↦ ((0 : ℝ), t)) (Icc 0 1) strip := fun t ht ↦ ⟨mem_univ _, ht⟩
    refine h.strip_eqOn isPreconnected_Icc (hFc.comp (by fun_prop) hm)
      (hf.prodMk ((hu.isPiecewiseAffineOn.1.comp (h.continuous_annulusMap.comp
        (by fun_prop : Continuous fun t : ℝ ↦ ((0 : ℝ), t))).continuousOn
          fun t ht ↦ h.annulusMap_mem (hm ht)).snd))
      (fun t ht ↦ (hFl _ (hm ht)).trans (Prod.ext (hfl t ht).symm rfl))
      (left_mem_Icc.2 zero_le_one) ?_
    simp only [hF0, hf0, show u (annulusMap γ (0, 0)) = _ from hfix (hrim 0 0 (by simp))]
    rfl
  have hedge : ∀ t ∈ ({0, 1} : Set ℝ), F (0, t) = (0, t) → ∀ s, F (s, t) = (s, t) := by
    intro t ht h0 s
    have hm : MapsTo (fun s : ℝ ↦ (s, t)) univ strip := fun s _ ↦ hrim' s t ht
    exact h.strip_eqOn isPreconnected_univ (hFc.comp (by fun_prop) hm) (by fun_prop)
      (fun s _ ↦ (hFl _ (hrim' s t ht)).trans (hfix (hrim s t ht))) (mem_univ (0 : ℝ)) h0
      (mem_univ s)
  have hbot : ∀ s, F (s, 0) = (s, 0) := hedge 0 (by simp) hF0
  have htop : ∀ s, F (s, 1) = (s, 1) := hedge 1 (by simp) (by
    rw [hline 1 (right_mem_Icc.2 zero_le_one), hf1,
      show u (annulusMap γ (0, 1)) = _ from hfix (hrim 0 1 (by simp))]
    rfl)
  have htr : ∀ (k : ℤ), ∀ z ∈ strip, F (z + ((k : ℝ), 0)) = F z + ((k : ℝ), 0) := by
    intro k
    have hm : MapsTo (fun z : ℝ × ℝ ↦ z + ((k : ℝ), 0)) strip strip := fun z hz ↦
      ⟨mem_univ _, by simpa using hz.2⟩
    have hπ : ∀ z : ℝ × ℝ, annulusMap γ (z + ((k : ℝ), 0)) = annulusMap γ z := fun z ↦ by
      simp [annulusMap, IsLoopParam.loopCover_add_int]
    refine h.strip_eqOn isPreconnected_strip (hFc.comp (by fun_prop) hm) (hFc.add continuousOn_const)
      (fun z hz ↦ ?_) h00 ?_
    · simp only [hπ]
      rw [hFl _ (hm hz), hπ, hFl z hz]
    · simp [hbot]
  have hπ' : ∀ z ∈ strip, annulusMap γ z ∈ S ×ˢ Icc (0 : ℝ) 1 := fun z hz ↦ h.annulusMap_mem hz
  have hinv' : InvOn F' F strip strip := by
    refine ⟨h.strip_eqOn isPreconnected_strip (hF'c.comp hFc hFm) continuousOn_id (fun z hz ↦ ?_)
      h00 (by simp [hF0, hF'0]), h.strip_eqOn isPreconnected_strip (hFc.comp hF'c hF'm)
      continuousOn_id (fun z hz ↦ ?_) h00 (by simp [hF0, hF'0])⟩
    · simp only [hF'l _ (hFm hz), hFl z hz, hinv.1 (hπ' z hz)]
    · simp only [hFl _ (hF'm hz), hF'l z hz, hinv.2 (hπ' z hz)]
  refine ⟨F, F', hFc, hF'c, hFm, hF'm, hinv', hFl, hbot, htop, htr, fun D hD hDs ↦ ?_⟩
  have hv : IsPiecewiseAffineOn (fun z ↦ u' (annulusMap γ z)) D :=
    hu'.comp (h.isPiecewiseAffineOn_annulusMap hD) fun z hz ↦ hπ' z (hDs hz)
  have hfst : IsPiecewiseAffineOn (fun z ↦ (u' (annulusMap γ z)).1) D :=
    (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap univ).comp hv (mapsTo_univ _ _)
  have hsnd : IsPiecewiseAffineOn (fun z ↦ (u' (annulusMap γ z)).2) D :=
    (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap univ).comp hv (mapsTo_univ _ _)
  exact ((h.isPiecewiseAffineOn_lift hD (hF'c.mono hDs).fst hfst
    fun z hz ↦ congrArg Prod.fst (hF'l z (hDs hz))).prodMk hsnd).congr fun z hz ↦
      Prod.ext rfl (Prod.ext_iff.1 (hF'l z (hDs hz))).2

namespace IsStripLift

variable (hF : IsStripLift γ u F F')
include hF

omit [FiniteDimensional ℝ E] in
/-- A path over the image of the radial arc which starts at `(0, 0)` is that of the lift. -/
theorem eqOn_line (h : IsLoopParam γ S) {p : ℝ → ℝ × ℝ} (hp : ContinuousOn p (Icc 0 1))
    (hpl : ∀ t ∈ Icc (0 : ℝ) 1, annulusMap γ (p t) = u (annulusMap γ (0, t)))
    (hp0 : p 0 = (0, 0)) : EqOn (fun t ↦ F (0, t)) p (Icc 0 1) :=
  h.strip_eqOn isPreconnected_Icc
    (hF.continuousOn.comp (by fun_prop) fun t ht ↦ ⟨mem_univ _, ht⟩) hp
    (fun t ht ↦ (hF.lift _ ⟨mem_univ _, ht⟩).trans (hpl t ht).symm)
    (left_mem_Icc.2 zero_le_one) (by simp only [hF.bottom, hp0])

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The vertical line at a whole number is kept when the line at zero is. -/
theorem apply_int_line (hline : ∀ t ∈ Icc (0 : ℝ) 1, F (0, t) = (0, t)) (k : ℤ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : F ((k : ℝ), t) = ((k : ℝ), t) := by
  have := hF.translate k (0, t) ⟨mem_univ _, ht⟩
  simpa [hline t ht] using this

/-- **The straight case.**  A lift keeping the vertical line gives an isotopy to the identity. -/
theorem isotopicToId_of_line (h : IsLoopParam γ S)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, F (0, t) = (0, t)) :
    IsotopicToId (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ ({0, 1} : Set ℝ)) u := by
  have hline' : ∀ t ∈ Icc (0 : ℝ) 1, F' (0, t) = (0, t) := fun t ht ↦ by
    conv_lhs => rw [← hline t ht]
    exact hF.invOn.1 ⟨mem_univ _, ht⟩
  have hint' : ∀ k : ℤ, ∀ t ∈ Icc (0 : ℝ) 1, F' ((k : ℝ), t) = ((k : ℝ), t) := fun k t ht ↦ by
    conv_lhs => rw [← hF.apply_int_line hline k ht]
    exact hF.invOn.1 ⟨mem_univ _, ht⟩
  have key : ∀ (G G' : ℝ × ℝ → ℝ × ℝ), ContinuousOn G strip → MapsTo G strip strip →
      LeftInvOn G' G strip → (∀ s, G (s, 0) = (s, 0)) →
      (∀ k : ℤ, ∀ t ∈ Icc (0 : ℝ) 1, G ((k : ℝ), t) = ((k : ℝ), t) ∧
        G' ((k : ℝ), t) = ((k : ℝ), t)) → MapsTo G (slab 0) (slab 0) := by
    intro G G' hG hGm hinv hbot hk z hz
    obtain ⟨hz1, hz2⟩ := hz
    rw [zero_add] at hz1
    rcases hz1.1.eq_or_lt with h0 | h0
    · rw [show z = (((0 : ℤ) : ℝ), z.2) from Prod.ext (by simpa using h0.symm) rfl,
        (hk 0 z.2 hz2).1]
      exact ⟨by simp, hz2⟩
    rcases hz1.2.eq_or_lt with h1 | h1
    · rw [show z = (((1 : ℤ) : ℝ), z.2) from Prod.ext (by simpa using h1) rfl, (hk 1 z.2 hz2).1]
      exact ⟨by simp, hz2⟩
    set O := Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    have hO : O ⊆ strip := prod_mono (subset_univ _) subset_rfl
    have hconn : IsPreconnected ((fun w ↦ (G w).1) '' O) :=
      (isPreconnected_Ioo.prod isPreconnected_Icc).image _ ((hG.mono hO).fst)
    have hnot : ∀ k : ℤ, (k : ℝ) ∉ (fun w ↦ (G w).1) '' O := by
      rintro k ⟨w, hw, he⟩
      have h3 : G w = ((k : ℝ), (G w).2) := Prod.ext he rfl
      have h4 := (hk k _ (hGm (hO hw)).2).2
      rw [← h3, hinv (hO hw), h3] at h4
      have h5 : w.1 = k := by rw [h4]
      obtain ⟨h6, h7⟩ := hw.1
      rw [h5] at h6 h7
      have h8 : (0 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast h6, by exact_mod_cast h7⟩
      omega
    have hhalf : (1 / 2 : ℝ) ∈ (fun w ↦ (G w).1) '' O :=
      ⟨(1 / 2, 0), ⟨by norm_num, le_rfl, zero_le_one⟩, by simp [hbot]⟩
    have hzO : (G z).1 ∈ (fun w ↦ (G w).1) '' O := ⟨z, ⟨⟨h0, h1⟩, hz2⟩, rfl⟩
    refine ⟨⟨le_of_not_gt fun hlt ↦ hnot 0 ?_, le_of_not_gt fun hlt ↦ hnot 1 ?_⟩,
      (hGm ⟨mem_univ _, hz2⟩).2⟩
    · exact hconn.Icc_subset hzO hhalf ⟨by push_cast; exact hlt.le, by push_cast; norm_num⟩
    · rw [zero_add] at hlt
      exact hconn.Icc_subset hhalf hzO ⟨by push_cast; norm_num, by push_cast; exact hlt.le⟩
  have hb : BijOn F (slab 0) (slab 0) :=
    BijOn.mk (key F F' hF.continuousOn hF.mapsTo hF.invOn.1 hF.bottom
      fun k t ht ↦ ⟨hF.apply_int_line hline k ht, hint' k t ht⟩)
      (hF.invOn.1.injOn.mono slab_subset_strip) fun z hz ↦
      ⟨F' z, key F' F hF.continuousOn' hF.mapsTo' hF.invOn.2 (fun s ↦ by
          conv_lhs => rw [← hF.bottom s]
          exact hF.invOn.1 ⟨mem_univ _, le_rfl, zero_le_one⟩)
        (fun k t ht ↦ ⟨hint' k t ht, hF.apply_int_line hline k ht⟩) hz,
        hF.invOn.2 (slab_subset_strip hz)⟩
  obtain ⟨G, hG, hGinv⟩ := (IsConvexUnion.of_convex ((convex_Icc (0 : ℝ) (0 + 1)).prod
    (convex_Icc (0 : ℝ) 1)) isCompact_slab).exists_inverse (F := ℝ × ℝ)
      (φ := F') ⟨hF.pl' _ isCompact_slab slab_subset_strip, by
        exact InvOn.bijOn (f := F') (f' := F)
          ⟨fun z hz ↦ hF.invOn.2 (slab_subset_strip hz), fun z hz ↦ hF.invOn.1 (slab_subset_strip hz)⟩
          (key F' F hF.continuousOn' hF.mapsTo' hF.invOn.2 (fun s ↦ by
            conv_lhs => rw [← hF.bottom s]
            exact hF.invOn.1 ⟨mem_univ _, le_rfl, zero_le_one⟩)
            (fun k t ht ↦ ⟨hint' k t ht, hF.apply_int_line hline k ht⟩)) hb.mapsTo⟩
  have hGF : EqOn F G (slab 0) := fun z hz ↦ by
    have h1 := hGinv.1 (hb.mapsTo hz)
    rw [hF.invOn.1 (slab_subset_strip hz)] at h1
    exact h1.symm
  have hrim : EqOn F id (slabRim 0) := by
    rintro ⟨s, t⟩ ⟨hz, h' | h' | h' | h'⟩ <;> simp only at h' <;> subst h'
    · simpa using hF.apply_int_line hline 0 hz.2
    · simpa using hF.apply_int_line hline 1 hz.2
    · exact hF.bottom s
    · exact hF.top s
  obtain ⟨d, hd, hdv⟩ := h.exists_isotopicToId_annulus
    (isotopicToId_slab (hG.congr hGF) hrim)
  refine hd.congr fun y hy ↦ ?_
  obtain ⟨z, hz, rfl⟩ := h.image_slab.ge hy
  rw [hdv z hz, hF.lift z (slab_subset_strip hz)]

end IsStripLift

/-- **Arcs in a slab moved.**  An arc across a slab gives two inverse isotopies of the annulus,
one of which carries the radial arc to it. -/
theorem IsLoopParam.exists_slab_factor (h : IsLoopParam γ S) (ha : a < 0) (ha' : 0 < a + 1)
    {b : ℝ → ℝ × ℝ} (hb : IsPiecewiseAffineOn b (Icc 0 1)) (hbi : InjOn b (Icc 0 1))
    (hb0 : b 0 = (0, 0)) (hb1 : b 1 = (0, 1))
    (hbin : MapsTo b (Ioo 0 1) (Ioo a (a + 1) ×ˢ Ioo 0 1)) :
    ∃ d d', IsotopicToId (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ ({0, 1} : Set ℝ)) d ∧
      IsotopicToId (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ ({0, 1} : Set ℝ)) d' ∧
      InvOn d' d (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, d (annulusMap γ (0, t)) = annulusMap γ (b t) := by
  obtain ⟨g, hg, hgrim, hgb⟩ := exists_slab_move ha ha' hb hbi hb0 hb1 hbin
  obtain ⟨g', hg', hinv⟩ := (IsConvexUnion.of_convex ((convex_Icc a (a + 1)).prod
    (convex_Icc (0 : ℝ) 1)) isCompact_slab).exists_inverse (F := ℝ × ℝ) hg
  have hg'rim : EqOn g' id (slabRim a) := fun z hz ↦ by
    have h1 := hinv.1 hz.1
    rwa [show g z = z from hgrim hz] at h1
  obtain ⟨d, hd, hdv⟩ := h.exists_isotopicToId_annulus (isotopicToId_slab hg hgrim)
  obtain ⟨d', hd', hdv'⟩ := h.exists_isotopicToId_annulus (isotopicToId_slab hg' hg'rim)
  refine ⟨d, d', hd, hd', ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩, fun t ht ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := h.image_slab.ge hy
    rw [hdv z hz, hdv' _ (hg.bijOn.mapsTo hz)]
    exact congrArg _ (hinv.1 hz)
  · obtain ⟨z, hz, rfl⟩ := h.image_slab.ge hy
    rw [hdv' z hz, hdv _ (hg'.bijOn.mapsTo hz)]
    exact congrArg _ (hinv.2 hz)
  · rw [hdv _ ⟨⟨ha.le, ha'.le⟩, ht⟩, hgb t ht]

end Canon.MarkedSphere
