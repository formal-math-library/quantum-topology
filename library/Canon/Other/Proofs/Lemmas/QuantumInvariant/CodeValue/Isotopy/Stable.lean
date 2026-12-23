import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Band
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Cuts
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Reparam
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Stable intervals about the common points with one curve

The common points of a family of curves with the core of a band, unless they fill it, fall into
finitely many intervals of angles. The points over each lie in one interval of one curve, on which
the angle or the height has a derivative without zeros; all these conditions are open.

## Main results

* `CodeValue.exists_stableIntervals`: the intervals.
-/

noncomputable section

open Set Function Module Filter
open scoped Manifold ContDiff Topology

namespace Canon.CodeValue

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {f : ℝ × ℝ → F} {m : ℕ}

/-- The curve `g` meets the core of the band `f` over the angles between `d` and `e` only between
`l` and `r`, with open conditions on its angle and height there; `C` are all points of interest. -/
structure IsStableInterval (f : ℝ × ℝ → F) (c : ℝ) (C : Set F) (g : SimpleClosedCurve (𝓡 2) F)
    (l r d e : ℝ) : Prop where
  /-- The interval has inner points. -/
  lt : l < r
  /-- It is shorter than a period. -/
  lt_add_one : r < l + 1
  /-- It runs in the band, over the given angles. -/
  mem : ∀ t ∈ Icc l r, g t ∈ range f ∧ bandAngle f c (g t) ∈ Ioo d e
  /-- The angle or the height has a derivative without zeros. -/
  deriv_ne_zero : (∀ t ∈ Icc l r, deriv (fun u => bandAngle f c (g u)) t ≠ 0) ∨
    ∀ t ∈ Icc l r, deriv (fun u => bandHeight f (g u)) t ≠ 0
  /-- It starts off the core. -/
  height_left : bandHeight f (g l) ≠ 0
  /-- It ends off the core. -/
  height_right : bandHeight f (g r) ≠ 0
  /-- It has all points of the core over the given angles. -/
  complete : ∀ x ∈ Icc d e, f (x, 0) ∈ C → ∃ t ∈ Ioo l r, g t = f (x, 0)

omit [IsManifold (𝓡 2) ∞ F] in
/-- A function with a derivative without zeros takes no value twice. -/
theorem injOn_of_deriv_ne_zero {φ : ℝ → ℝ} {l r : ℝ} (h : ∀ t ∈ Icc l r, deriv φ t ≠ 0) :
    InjOn φ (Icc l r) := by
  intro s hs t ht he
  by_contra hne
  wlog hlt : s < t generalizing s t
  · exact this ht hs he.symm (Ne.symm hne) ((not_lt.1 hlt).lt_of_ne' hne)
  obtain ⟨x, hx, hx'⟩ := exists_deriv_eq_zero hlt (fun u hu =>
    (differentiableAt_of_deriv_ne_zero (h u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩)).continuousAt
      |>.continuousWithinAt) he
  exact h x ⟨hs.1.trans hx.1.le, hx.2.le.trans ht.2⟩ hx'

omit [IsManifold (𝓡 2) ∞ F] in
/-- A function with a derivative without zeros is strictly monotone. -/
theorem strictMonoOn_or_strictAntiOn_of_deriv_ne_zero {φ : ℝ → ℝ} {l r : ℝ}
    (h : ∀ t ∈ Icc l r, deriv φ t ≠ 0) :
    StrictMonoOn φ (Icc l r) ∨ StrictAntiOn φ (Icc l r) := by
  have hd : ∀ t ∈ Icc l r, DifferentiableAt ℝ φ t := fun t ht =>
    differentiableAt_of_deriv_ne_zero (h t ht)
  have hc : ContinuousOn φ (Icc l r) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc l r)
      (fun t ht => (hd t ht).hasDerivAt.hasDerivWithinAt) h with hneg | hpos
  · exact .inr (strictAntiOn_of_deriv_neg (convex_Icc _ _) hc fun t ht =>
      hneg t (interior_subset ht))
  · exact .inl (strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun t ht =>
      hpos t (interior_subset ht))

omit [IsManifold (𝓡 2) ∞ F] in
/-- A stable interval moved by periods is one. -/
theorem IsStableInterval.translate {c l r d e : ℝ} {C : Set F} {g : SimpleClosedCurve (𝓡 2) F}
    (h : IsStableInterval f c C g l r d e) (z : ℤ) :
    IsStableInterval f c C g (l + z) (r + z) d e := by
  have hg : ∀ t : ℝ, g (t - z) = g t := fun t => by
    simpa using (apply_add_int g (t - z) z).symm
  have hmem : ∀ {t : ℝ}, t ∈ Icc (l + z) (r + z) → t - z ∈ Icc l r := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd : ∀ φ : F → ℝ, ∀ t : ℝ, deriv (fun u => φ (g u)) t =
      deriv (fun u => φ (g u)) (t - z) := fun φ t => by
    rw [← deriv_comp_sub_const (f := fun u => φ (g u)) (a := (z : ℝ))]
    simp only [hg]
  refine ⟨by linarith [h.lt], by linarith [h.lt_add_one], fun t ht => hg t ▸ h.mem _ (hmem ht),
    h.deriv_ne_zero.imp (fun h' t ht => hd (bandAngle f c) t ▸ h' _ (hmem ht))
      (fun h' t ht => hd (bandHeight f) t ▸ h' _ (hmem ht)),
    by rw [apply_add_int]; exact h.height_left, by rw [apply_add_int]; exact h.height_right,
    fun x hx hxC => ?_⟩
  obtain ⟨t, ht, htx⟩ := h.complete x hx hxC
  exact ⟨t + z, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by rw [apply_add_int, htx]⟩

variable [T2Space F]

omit [IsManifold (𝓡 2) ∞ F] in
/-- A connected set of points of disjoint curves lies on one of them. -/
theorem exists_subset_range_of_isPreconnected (b : Fin m → SimpleClosedCurve (𝓡 2) F)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range) {A : Set F}
    (hA : IsPreconnected A) (hne : A.Nonempty) (hsub : A ⊆ ⋃ i, (b i).range) :
    ∃ i, A ⊆ (b i).range := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hy₀)
  refine ⟨i, fun x hx => by_contra fun hxi => ?_⟩
  have hsubU : A ⊆ (b i).range ∪ ⋃ j : {j // j ≠ i}, (b j).range := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hz)
    by_cases h : j = i
    · exact .inl (h ▸ hj)
    · exact .inr (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩)
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hA _ _ (b i).isCompact_range.isClosed
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => (b j.1).isCompact_range.isClosed) hsubU
    ⟨_, hy₀, hi⟩ ⟨x, hx, (hsubU hx).resolve_left hxi⟩
  obtain ⟨⟨j, hj⟩, hyj⟩ := mem_iUnion.1 hy'
  exact disjoint_left.1 (hb hj) hyj hy

/-- Where the core is not filled, its common points with disjoint curves fall into finitely many
stable intervals. -/
theorem exists_stableIntervals (hf : IsAnnularBand (𝓡 2) f)
    (b : Fin m → SimpleClosedCurve (𝓡 2) F)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hnot : ¬(hf.parallel 0).range ⊆ ⋃ i, (b i).range) :
    ∃ c, ∃ S : Finset (ℝ × ℝ),
      (∀ q ∈ S, c ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ c + 1 ∧
        ∃ i l r, IsStableInterval f c (⋃ i, (b i).range) (b i) l r q.1 q.2) ∧
      (∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → q.2 ≤ q'.1 ∨ q'.2 ≤ q.1) ∧
      ∀ x, f (x, 0) ∈ ⋃ i, (b i).range → ∃ q ∈ S, ∃ z : ℤ, x + z ∈ Ioo q.1 q.2 := by
  set C := ⋃ i, (b i).range
  set a := hf.parallel 0
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := not_subset.1 hnot
  set W := a.toFun ⁻¹' C
  have hW : IsClosed W := (isClosed_iUnion_of_finite fun i => (b i).isCompact_range.isClosed
    ).preimage a.contMDiff_toFun.continuous
  have hc' : c + 1 ∉ W := fun h => hc ((a.periodic c) ▸ h : a.toFun c ∈ C)
  have hWper : ∀ (x : ℝ) (z : ℤ), x + z ∈ W ↔ x ∈ W := fun x z => by
    show a (x + z) ∈ C ↔ a x ∈ C
    rw [apply_add_int]
  have hangle : ∀ x, bandAngle f c (a x) = toIcoMod one_pos c x := fun x => bandAngle_apply hf c _
  have hheight : ∀ x, bandHeight f (a x) = 0 := fun x => hf.bandHeight_apply _
  -- a point of a curve on the core, read at that curve
  have hpoint : ∀ i t, b i t ∈ range f → bandHeight f (b i t) = 0 →
      b i t = a (bandAngle f c (b i t)) := fun i t ht h0 => by
    have := apply_bandAngle_bandHeight hf c ht
    rw [h0] at this
    exact this.symm
  have hzero : ∀ i t x, b i t = a x → b i t ∈ range f ∧ bandHeight f (b i t) = 0 := fun i t x h =>
    ⟨⟨(x, 0), h.symm⟩, by rw [h, hheight]⟩
  -- the property asked of the pieces
  let Good : ℝ → ℝ → Prop := fun d e => ∃ i l r, l < r ∧ r < l + 1 ∧
    (∀ t ∈ Icc l r, b i t ∈ range f ∧ bandAngle f c (b i t) ≠ c) ∧
    ((∀ t ∈ Icc l r, deriv (fun u => bandAngle f c (b i u)) t ≠ 0) ∨
      ∀ t ∈ Icc l r, deriv (fun u => bandHeight f (b i u)) t ≠ 0) ∧
    ∀ x ∈ Icc d e, a x ∈ C → ∃ t ∈ Ioo l r, b i t = a x
  have hgood : ∀ u v, u ≤ v → Icc u v ⊆ W → Icc u v ⊆ Ioo c (c + 1) →
      ∃ ε > 0, Good (u - ε) (v + ε) := by
    intro u v huv hsub hI
    set A := a.toFun '' Icc u v
    have hAc : IsPreconnected A :=
      isPreconnected_Icc.image _ a.contMDiff_toFun.continuous.continuousOn
    obtain ⟨i, hi⟩ := exists_subset_range_of_isPreconnected b hb hAc
      ⟨_, mem_image_of_mem _ (left_mem_Icc.2 huv)⟩ (image_subset_iff.2 hsub)
    -- the curve leaves the arc
    obtain ⟨tc, htc⟩ : ∃ tc, b i tc ∉ A := by
      by_contra hall
      push Not at hall
      have hrange : (b i).range ⊆ a.range := by
        rintro - ⟨t, rfl⟩
        obtain ⟨s, -, hs⟩ := hall t
        exact ⟨s, hs⟩
      obtain ⟨w, -, hw, -, hbij, -⟩ := exists_reparam hrange
      obtain ⟨t, ht⟩ := hbij.2 c
      exact hc (mem_iUnion.2 ⟨i, t, by rw [← hw, ht]⟩)
    -- the parameters over the arc form an interval
    set T₀ := Icc tc (tc + 1) ∩ (b i).toFun ⁻¹' A
    have hT₀c : IsCompact T₀ := isCompact_Icc.inter_right
      ((isCompact_Icc.image a.contMDiff_toFun.continuous).isClosed.preimage
        (b i).contMDiff_toFun.continuous)
    have hT₀I : T₀ ⊆ Ioo tc (tc + 1) := fun t ⟨ht, htA⟩ =>
      ⟨ht.1.lt_of_ne fun h => htc (by rw [h]; exact htA),
        ht.2.lt_of_ne fun h => htc (by rw [← (b i).periodic tc, ← h]; exact htA)⟩
    have hinj : InjOn (b i).toFun T₀ :=
      ((b i).injOn_Ico tc).mono (hT₀I.trans Ioo_subset_Ico_self)
    have himage : (b i).toFun '' T₀ = A := by
      refine subset_antisymm (image_subset_iff.2 fun t ht => ht.2) fun y hy => ?_
      obtain ⟨t, rfl⟩ := hi hy
      obtain ⟨t', ht', htt⟩ := (b i).periodic.exists_mem_Ico one_pos t tc
      exact ⟨t', ⟨Ico_subset_Icc_self ht', show b i t' ∈ A from htt ▸ hy⟩, htt.symm⟩
    have hT₀n : T₀.Nonempty := by
      obtain ⟨t, ht, -⟩ : a.toFun u ∈ (b i).toFun '' T₀ :=
        himage ▸ mem_image_of_mem _ (left_mem_Icc.2 huv)
      exact ⟨t, ht⟩
    have hT₀p : IsPreconnected T₀ := by
      have : CompactSpace T₀ := isCompact_iff_compactSpace.1 hT₀c
      have hemb : Topology.IsClosedEmbedding (T₀.domRestrict (b i).toFun) :=
        (continuousOn_iff_continuous_domRestrict.1
          (b i).contMDiff_toFun.continuous.continuousOn).isClosedEmbedding
          (injOn_iff_injective.1 hinj)
      have hA' : T₀.domRestrict (b i).toFun '' univ = A := by
        rw [image_univ, range_domRestrict, himage]
      have := hemb.toIsEmbedding.toIsInducing.isPreconnected_image.1 (hA'.symm ▸ hAc)
      simpa using this.image _ continuous_subtype_val.continuousOn
    set t₁ := sInf T₀
    set t₂ := sSup T₀
    have h₁ : t₁ ∈ T₀ := hT₀c.sInf_mem hT₀n
    have h₂ : t₂ ∈ T₀ := hT₀c.sSup_mem hT₀n
    have hIcc : Icc t₁ t₂ ⊆ T₀ := hT₀p.Icc_subset h₁ h₂
    have h12 : t₁ ≤ t₂ := csInf_le hT₀c.bddBelow h₂
    have hT₀sub : ∀ t ∈ T₀, t ∈ Icc t₁ t₂ := fun t ht =>
      ⟨csInf_le hT₀c.bddBelow ht, le_csSup hT₀c.bddAbove ht⟩
    -- on it the curve is on the core at angles between `u` and `v`
    have hon : ∀ t ∈ T₀, b i t ∈ range f ∧ bandHeight f (b i t) = 0 ∧
        bandAngle f c (b i t) ≠ c := by
      rintro t ⟨-, x, hx, hxt⟩
      obtain ⟨hr, hh⟩ := hzero i t x hxt.symm
      refine ⟨hr, hh, ?_⟩
      rw [← hxt, hangle, (toIcoMod_eq_self one_pos).2 (Ioo_subset_Ico_self (hI hx))]
      exact (hI hx).1.ne'
    have hsmA : ∀ t ∈ T₀, ContDiffAt ℝ ∞ (fun u => bandAngle f c (b i u)) t := fun t ht =>
      contDiffAt_bandAngle_comp hf ((b i).contMDiff_toFun t) (hon t ht).1 (hon t ht).2.2
    have hsmH : ∀ t ∈ T₀, ContDiffAt ℝ ∞ (fun u => bandHeight f (b i u)) t := fun t ht =>
      contDiffAt_bandHeight_comp hf ((b i).contMDiff_toFun t) (hon t ht).1
    have hevT : ∀ t ∈ T₀, ∀ᶠ u in 𝓝 t, b i u ∈ range f ∧ bandAngle f c (b i u) ≠ c := fun t ht =>
      ((b i).contMDiff_toFun.continuous.continuousAt.eventually
        (hf.isOpen_range.mem_nhds (hon t ht).1)).and
        ((hsmA t ht).continuousAt.eventually_ne (hon t ht).2.2)
    have himm : ∀ t ∈ T₀, deriv (fun u => bandAngle f c (b i u)) t ≠ 0 ∨
        deriv (fun u => bandHeight f (b i u)) t ≠ 0 := by
      intro t ht
      by_contra hcon
      push Not at hcon
      refine (b i).immersion t (show (b i).velocity t = 0 from ?_)
      rw [velocity_eq_of_lift hf
        ((hevT t ht).mono fun u hu => apply_bandAngle_bandHeight hf c hu.1)
        ((hsmA t ht).differentiableAt (by simp)) ((hsmH t ht).differentiableAt (by simp)),
        hcon.1, hcon.2]
      exact map_zero _
    have hcont : ∀ {φ : ℝ → ℝ} {t}, ContDiffAt ℝ ∞ φ t → deriv φ t ≠ 0 →
        ∀ᶠ u in 𝓝 t, deriv φ u ≠ 0 := fun {φ t} hφ hne => by
      have hc : ContinuousAt (fun u => fderiv ℝ φ u 1) t :=
        ((hφ.fderiv_right (m := ∞) (by simp)).continuousAt).clm_apply continuousAt_const
      exact (hc.congr (.of_forall fun u => fderiv_apply_one_eq_deriv)).eventually_ne hne
    obtain ⟨ε, hε, hεP⟩ : ∃ ε > 0,
        ((∀ t ∈ Icc (t₁ - ε) (t₂ + ε), (b i t ∈ range f ∧ bandAngle f c (b i t) ≠ c) ∧
            deriv (fun u => bandAngle f c (b i u)) t ≠ 0) ∨
          ∀ t ∈ Icc (t₁ - ε) (t₂ + ε), (b i t ∈ range f ∧ bandAngle f c (b i t) ≠ c) ∧
            deriv (fun u => bandHeight f (b i u)) t ≠ 0) := by
      by_cases hall : ∀ t ∈ T₀, deriv (fun u => bandAngle f c (b i u)) t ≠ 0
      · obtain ⟨ε, hε, h⟩ := exists_Icc_of_forall_eventually fun t ht =>
          (hevT t (hIcc ht)).and (hcont (hsmA t (hIcc ht)) (hall t (hIcc ht)))
        exact ⟨ε, hε, .inl h⟩
      · push Not at hall
        obtain ⟨t, ht, h0⟩ := hall
        have hy : deriv (fun u => bandHeight f (b i u)) t ≠ 0 :=
          (himm t ht).resolve_left (not_not.2 h0)
        have heq : t₁ = t₂ := h12.eq_or_lt.resolve_right fun hlt => hy (by
          have hd := ((hsmH t ht).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
            (s := Icc t₁ t₂)
          exact (uniqueDiffOn_Icc hlt t (hT₀sub t ht)).eq_deriv _ hd
            ((hasDerivWithinAt_const t _ (0 : ℝ)).congr (fun u hu => (hon u (hIcc hu)).2.1)
              (hon t ht).2.1))
        obtain rfl : t = t₁ := le_antisymm (heq ▸ (hT₀sub t ht).2) (hT₀sub t ht).1
        obtain ⟨ε, hε, h⟩ := exists_Icc_of_forall_eventually (u := t₁) (v := t₂) fun s hs => by
          obtain rfl : s = t₁ := le_antisymm (heq ▸ hs.2) hs.1
          exact (hevT _ h₁).and (hcont (hsmH _ h₁) hy)
        exact ⟨ε, hε, .inr h⟩
    set δ := min ε (min ((t₁ - tc) / 2) ((tc + 1 - t₂) / 2)) with hδdef
    have hδ : 0 < δ := by
      refine lt_min hε (lt_min ?_ ?_) <;> linarith [(hT₀I h₁).1, (hT₀I h₂).2]
    have hδε : δ ≤ ε := min_le_left _ _
    have hl : tc < t₁ - δ := by
      linarith [min_le_right ε (min ((t₁ - tc) / 2) ((tc + 1 - t₂) / 2)),
        min_le_left ((t₁ - tc) / 2) ((tc + 1 - t₂) / 2), (hT₀I h₁).1]
    have hr : t₂ + δ < tc + 1 := by
      linarith [min_le_right ε (min ((t₁ - tc) / 2) ((tc + 1 - t₂) / 2)),
        min_le_right ((t₁ - tc) / 2) ((tc + 1 - t₂) / 2), (hT₀I h₂).2]
    -- the points over nearby angles come from the interval
    set C' := (⋃ j : {j // j ≠ i}, (b j).range) ∪
      (b i).toFun '' (Icc tc (tc + 1) \ Ioo (t₁ - δ) (t₂ + δ)) with hC'
    have hC'c : IsClosed C' := (isClosed_iUnion_of_finite fun j : {j // j ≠ i} =>
      (b j.1).isCompact_range.isClosed).union
      (((isCompact_Icc.diff isOpen_Ioo).image (b i).contMDiff_toFun.continuous).isClosed)
    obtain ⟨η, hη, hηP⟩ := exists_Icc_of_forall_eventually (u := u) (v := v)
      (p := fun x => a x ∉ C') fun x hx => by
        refine a.contMDiff_toFun.continuous.continuousAt.eventually
          (hC'c.isOpen_compl.mem_nhds ?_)
        rintro (hy | ⟨t, ⟨ht, htn⟩, hty⟩)
        · obtain ⟨⟨j, hj⟩, hyj⟩ := mem_iUnion.1 hy
          exact disjoint_left.1 (hb hj) hyj (hi ⟨x, hx, rfl⟩)
        · obtain ⟨h₁', h₂'⟩ := hT₀sub t ⟨ht, show b i t ∈ A from hty ▸ ⟨x, hx, rfl⟩⟩
          exact htn ⟨by linarith, by linarith⟩
    refine ⟨η, hη, i, t₁ - δ, t₂ + δ, by linarith, by linarith, fun t ht => ?_, ?_,
      fun x hx hxC => ?_⟩
    · have ht' : t ∈ Icc (t₁ - ε) (t₂ + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hεP.elim (fun h => (h t ht').1) fun h => (h t ht').1
    · exact hεP.imp (fun h t ht => (h t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2)
        fun h t ht => (h t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
    · obtain ⟨j, t, ht⟩ := mem_iUnion.1 hxC
      by_cases hji : j = i
      · subst hji
        obtain ⟨t', ht', htt⟩ := (b j).periodic.exists_mem_Ico one_pos t tc
        have hbt : b j t' = a x := htt.symm.trans ht
        refine ⟨t', by_contra fun hn => hηP x hx (.inr ⟨t', ⟨Ico_subset_Icc_self ht', hn⟩, hbt⟩),
          hbt⟩
      · exact absurd (.inl (mem_iUnion.2 ⟨⟨j, hji⟩, t, ht⟩)) (hηP x hx)
  -- the pieces
  obtain ⟨S, hS, hScov, hSdis⟩ := exists_cuts (W := W) hW hc hc' (Good := Good)
    (fun d e d' e' hd he ⟨i, l, r, h₁, h₂, h₃, h₄, h₅⟩ =>
      ⟨i, l, r, h₁, h₂, h₃, h₄, fun x hx => h₅ x ⟨hd.trans hx.1, hx.2.trans he⟩⟩) hgood
  refine ⟨c, S, fun q hq => ?_, hSdis, fun x hx => ?_⟩
  swap
  · obtain ⟨x', hx', z, hz⟩ : ∃ x' ∈ Icc c (c + 1), ∃ z : ℤ, x + z = x' :=
      ⟨toIcoMod one_pos c x, Ico_subset_Icc_self (toIcoMod_mem_Ico _ _ _), -toIcoDiv one_pos c x, by
        simp [toIcoMod, sub_eq_add_neg]⟩
    obtain ⟨q, hq, hxq⟩ := hScov x' (hz ▸ (hWper x z).2 hx) hx'
    exact ⟨q, hq, z, hz ▸ hxq⟩
  obtain ⟨hcq, hlt, hqc, hd, he, ⟨i, l, r, hlr, hr1, hmem, hmono, hcompl⟩, x₀, hx₀W, hx₀⟩ :=
    hS q hq
  refine ⟨hcq, hlt, hqc, i, ?_⟩
  have hangI : ∀ {t x}, x ∈ Ioo q.1 q.2 → b i t = a x → bandAngle f c (b i t) = x :=
    fun {t x} hx h => by
      rw [h, hangle, toIcoMod_eq_self]
      exact ⟨hcq.trans hx.1.le, hx.2.trans_le hqc⟩
  have hcontH : ContinuousOn (fun t => bandHeight f (b i t)) (Icc l r) := fun t ht =>
    (contDiffAt_bandHeight_comp hf ((b i).contMDiff_toFun t) (hmem t ht).1
      ).continuousAt.continuousWithinAt
  have hcontA : ContinuousOn (fun t => bandAngle f c (b i t)) (Icc l r) := fun t ht =>
    (contDiffAt_bandAngle_comp hf ((b i).contMDiff_toFun t) (hmem t ht).1 (hmem t ht).2
      ).continuousAt.continuousWithinAt
  set Z := {t ∈ Icc l r | bandHeight f (b i t) = 0 ∧ bandAngle f c (b i t) ∈ Icc q.1 q.2}
  have hZ : ∀ t ∈ Z, t ∈ Ioo l r ∧ bandAngle f c (b i t) ∈ Ioo q.1 q.2 := by
    rintro t ⟨ht, h0, hA⟩
    have hbt := hpoint i t (hmem t ht).1 h0
    have hW' : bandAngle f c (b i t) ∈ W := mem_iUnion.2 ⟨i, t, hbt⟩
    obtain ⟨t', ht', htt⟩ := hcompl _ hA hW'
    rw [← hbt] at htt
    obtain ⟨z, hz⟩ := (b i).injective_mod _ _ htt
    have hz0 : z = 0 := int_eq_zero_of_abs_lt (abs_lt.2
      ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩)
    rw [hz0, Int.cast_zero, add_zero] at hz
    exact ⟨hz ▸ ht', hA.1.lt_of_ne fun h => hd (h ▸ hW'), hA.2.lt_of_ne fun h => he (h ▸ hW')⟩
  have hZc : IsCompact Z := by
    have h₁ := hcontH.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
    have h₂ := hcontA.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Icc (a := q.1) (b := q.2))
    refine isCompact_Icc.of_isClosed_subset ?_ fun t ht => ht.1
    convert h₁.inter h₂ using 1
    ext t
    exact ⟨fun ⟨ht, h0, hA⟩ => ⟨⟨ht, h0⟩, ht, hA⟩, fun ⟨⟨ht, h0⟩, _, hA⟩ => ⟨ht, h0, hA⟩⟩
  have hZn : Z.Nonempty := by
    obtain ⟨t, ht, hbt⟩ := hcompl x₀ (Ioo_subset_Icc_self hx₀) hx₀W
    refine ⟨t, Ioo_subset_Icc_self ht, (hzero i t x₀ hbt).2, ?_⟩
    rw [hangI hx₀ hbt]
    exact Ioo_subset_Icc_self hx₀
  set h₁ := sInf Z
  set h₂ := sSup Z
  have m₁ := hZ h₁ (hZc.sInf_mem hZn)
  have m₂ := hZ h₂ (hZc.sSup_mem hZn)
  have hsubI : Icc h₁ h₂ ⊆ Ioo l r := fun t ht =>
    ⟨m₁.1.1.trans_le ht.1, ht.2.trans_lt m₂.1.2⟩
  have hbetween : ∀ t ∈ Icc h₁ h₂, bandAngle f c (b i t) ∈ Ioo q.1 q.2 := by
    intro t ht
    rcases hmono with hA | hH
    · have htI := Ioo_subset_Icc_self (hsubI ht)
      rcases strictMonoOn_or_strictAntiOn_of_deriv_ne_zero hA with hm | hm
      · exact ⟨m₁.2.1.trans_le (hm.monotoneOn (Ioo_subset_Icc_self m₁.1) htI ht.1),
          (hm.monotoneOn htI (Ioo_subset_Icc_self m₂.1) ht.2).trans_lt m₂.2.2⟩
      · exact ⟨m₂.2.1.trans_le (hm.antitoneOn htI (Ioo_subset_Icc_self m₂.1) ht.2),
          (hm.antitoneOn (Ioo_subset_Icc_self m₁.1) htI ht.1).trans_lt m₁.2.2⟩
    · have heq : h₁ = h₂ := injOn_of_deriv_ne_zero hH (Ioo_subset_Icc_self m₁.1)
        (Ioo_subset_Icc_self m₂.1)
        ((hZc.sInf_mem hZn).2.1.trans (hZc.sSup_mem hZn).2.1.symm)
      obtain rfl : t = h₁ := le_antisymm (heq ▸ ht.2) ht.1
      exact m₁.2
  obtain ⟨η, hη, hηP⟩ := exists_Icc_of_forall_eventually (u := h₁) (v := h₂)
    (p := fun t => t ∈ Ioo l r ∧ bandAngle f c (b i t) ∈ Ioo q.1 q.2) fun t ht =>
      (isOpen_Ioo.eventually_mem (hsubI ht)).and
        ((hcontA.continuousAt (Icc_mem_nhds (hsubI ht).1 (hsubI ht).2)).eventually
          (isOpen_Ioo.mem_nhds (hbetween t ht)))
  have h12 : h₁ ≤ h₂ := csInf_le hZc.bddBelow (hZc.sSup_mem hZn)
  have hsub : ∀ t ∈ Icc (h₁ - η) (h₂ + η), t ∈ Icc l r := fun t ht =>
    Ioo_subset_Icc_self (hηP t ht).1
  have hzeroZ : ∀ t ∈ Icc (h₁ - η) (h₂ + η), bandHeight f (b i t) = 0 → t ∈ Icc h₁ h₂ :=
    fun t ht h0 => by
      have hm : t ∈ Z := ⟨hsub t ht, h0, Ioo_subset_Icc_self (hηP t ht).2⟩
      exact ⟨csInf_le hZc.bddBelow hm, le_csSup hZc.bddAbove hm⟩
  refine ⟨h₁ - η, h₂ + η, by linarith, ?_, fun t ht => ⟨(hmem t (hsub t ht)).1, (hηP t ht).2⟩,
    hmono.imp (fun h t ht => h t (hsub t ht)) (fun h t ht => h t (hsub t ht)),
    fun h0 => ?_, fun h0 => ?_, fun x hx hxC => ?_⟩
  · linarith [(hsub _ (left_mem_Icc.2 (by linarith : h₁ - η ≤ h₂ + η))).1,
      (hsub _ (right_mem_Icc.2 (by linarith : h₁ - η ≤ h₂ + η))).2]
  · linarith [(hzeroZ _ (left_mem_Icc.2 (by linarith)) h0).1]
  · linarith [(hzeroZ _ (right_mem_Icc.2 (by linarith)) h0).2]
  · obtain ⟨t, ht, hbt⟩ := hcompl x hx hxC
    have hxd : x ≠ q.1 := fun h => hd (h ▸ hxC)
    have hxe : x ≠ q.2 := fun h => he (h ▸ hxC)
    have hxI : x ∈ Ioo q.1 q.2 := ⟨hx.1.lt_of_ne' hxd, hx.2.lt_of_ne hxe⟩
    have hm : t ∈ Z := ⟨Ioo_subset_Icc_self ht, (hzero i t x hbt).2, by
      rw [hangI hxI hbt]; exact hx⟩
    exact ⟨t, ⟨by linarith [csInf_le hZc.bddBelow hm], by linarith [le_csSup hZc.bddAbove hm]⟩, hbt⟩

end Canon.CodeValue

end
