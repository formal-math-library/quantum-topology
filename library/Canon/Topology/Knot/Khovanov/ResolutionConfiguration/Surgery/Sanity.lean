import Canon.Topology.Knot.Khovanov.ResolutionConfiguration.Surgery
import Canon.Topology.Knot.Khovanov.ResolutionConfiguration.Sanity
import Mathlib.Topology.Order.IntermediateValue

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 : ℝ)

open Set Topology

noncomputable section

namespace Khovanov.ResolutionConfiguration.Surgery.Sanity

open Khovanov.ResolutionConfiguration.Sanity (pt continuous_pt sq_sum ext3 isEmbedding_of_inj
  r3_sq r3_pos r3_param u_sq circ_sq cpt pd_two Zeq A1 T3)

/-- The affine homeomorphism `s ↦ (s + 1) / 2` of `[-1, 1]` onto `[0, 1]`. -/
def reparam : Set.Icc (-1 : ℝ) 1 ≃ₜ unitInterval := iccHomeoI (-1) 1 (by norm_num)

theorem reparam_coe (s : Set.Icc (-1 : ℝ) 1) : (reparam s : ℝ) = ((s : ℝ) + 1) / 2 :=
  (iccHomeoI_apply_coe (-1 : ℝ) 1 (by norm_num) s).trans (by ring)

theorem reparam_symm_coe (y : unitInterval) : (reparam.symm y : ℝ) = 2 * (y : ℝ) - 1 :=
  (iccHomeoI_symm_apply_coe (-1 : ℝ) 1 (by norm_num) y).trans (by ring)

/-- The homeomorphism `(t, s) ↦ (t, (s + 1) / 2)` of the rectangles. -/
def psi : unitInterval × Set.Icc (-1 : ℝ) 1 ≃ₜ unitInterval × unitInterval :=
  (Homeomorph.refl unitInterval).prodCongr reparam

theorem psi_symm_fst (p : unitInterval × unitInterval) : (psi.symm p).1 = p.1 := rfl

theorem psi_symm_snd (p : unitInterval × unitInterval) :
    ((psi.symm p).2 : ℝ) = 2 * (p.2 : ℝ) - 1 :=
  reparam_symm_coe p.2

theorem psi_core :
    psi '' {q | (q.2 : ℝ) = 0} = {p : unitInterval × unitInterval | (p.2 : ℝ) = 1 / 2} := by
  rw [← Homeomorph.preimage_symm]
  ext p
  simp only [mem_preimage, mem_ofPred_eq, psi_symm_snd]
  constructor <;> intro h <;> linarith

theorem psi_short :
    psi '' (⋃ i : Bool, {cond i 1 0} ×ˢ {s : Set.Icc (-1 : ℝ) 1 | s.1 ≠ -1 ∧ s.1 ≠ 1}) =
      {p : unitInterval × unitInterval |
        ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
  rw [← Homeomorph.preimage_symm]
  ext p
  simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff, mem_ofPred_eq,
    Bool.exists_bool, cond_false, cond_true, psi_symm_fst, psi_symm_snd, Set.Icc.coe_eq_zero,
    Set.Icc.coe_eq_one]
  have hV : (2 * (p.2 : ℝ) - 1 ≠ -1 ∧ 2 * (p.2 : ℝ) - 1 ≠ 1) ↔ (0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1) := by
    constructor
    · rintro ⟨a, b⟩
      exact ⟨lt_of_le_of_ne p.2.2.1 (fun h => a (by rw [← h]; norm_num)),
        lt_of_le_of_ne p.2.2.2 (fun h => b (by rw [h]; norm_num))⟩
    · rintro ⟨a, b⟩
      exact ⟨fun h => by linarith, fun h => by linarith⟩
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    exacts [⟨Or.inl h1, hV.1 h2⟩, ⟨Or.inr h1, hV.1 h2⟩]
  · rintro ⟨h1 | h1, h2⟩
    exacts [Or.inl ⟨h1, hV.2 h2⟩, Or.inr ⟨h1, hV.2 h2⟩]

theorem psi_long :
    psi '' (univ ×ˢ {s : Set.Icc (-1 : ℝ) 1 | s.1 = -1 ∨ s.1 = 1}) =
      {p : unitInterval × unitInterval | (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1} := by
  rw [← Homeomorph.preimage_symm]
  ext p
  simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_ofPred_eq, psi_symm_snd]
  constructor
  · rintro (h | h)
    exacts [Or.inl (by linarith), Or.inr (by linarith)]
  · rintro (h | h)
    exacts [Or.inl (by linarith), Or.inr (by linarith)]

theorem iUnion_coe_finset {β : Type*} {n : ℕ} (A' : Finset (Fin n))
    (F : ↥(↑A' : Set (Fin n)) → Set β) (G : Fin n → Set β) (h : ∀ A, F A = G A.1) :
    ⋃ A, F A = ⋃ i ∈ A', G i := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun A =>
      (h A).subset.trans (Set.subset_iUnion₂ (s := fun i (_ : i ∈ A') => G i) A.1 A.2)
  · exact Set.iUnion₂_subset fun i hi =>
      (h ⟨i, hi⟩).symm.subset.trans (Set.subset_iUnion F ⟨i, hi⟩)

theorem zero_ne_one' : (0 : unitInterval) ≠ 1 := fun h =>
  zero_ne_one ((Set.Icc.coe_eq_zero.2 rfl).symm.trans (Set.Icc.coe_eq_one.2 h))

theorem cond_inj {i j : Bool} (h : cond i (1 : unitInterval) 0 = cond j 1 0) : i = j := by
  cases i <;> cases j
  · rfl
  · exact absurd h zero_ne_one'
  · exact absurd h.symm zero_ne_one'
  · rfl

theorem subset_circle (D : ResolutionConfiguration) (K : Set S2) (hK : IsPreconnected K)
    (hne : K.Nonempty) (hsub : K ⊆ ⋃₀ D.circles) : ∃ C ∈ D.circles, K ⊆ C := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 (hsub hx)
  have hclosed : ∀ C' ∈ D.circles, IsClosed C' := by
    intro C' hC'
    obtain ⟨f, hf, rfl⟩ := D.isEmbedding_circles C' hC'
    exact (isCompact_range hf.continuous).isClosed
  have hR : IsClosed (⋃ C' ∈ D.circles \ {C}, C') :=
    (D.finite_circles.subset sdiff_subset).isClosed_biUnion fun C' hC' => hclosed C' hC'.1
  have hcover : K ⊆ C ∪ ⋃ C' ∈ D.circles \ {C}, C' := by
    intro y hy
    obtain ⟨C', hC', hyC'⟩ := Set.mem_sUnion.1 (hsub hy)
    by_cases h : C' = C
    · exact Or.inl (h ▸ hyC')
    · exact Or.inr (Set.mem_biUnion ⟨hC', h⟩ hyC')
  have hdisj : ∀ y ∈ C, y ∉ ⋃ C' ∈ D.circles \ {C}, C' := by
    intro y hyC hyR
    obtain ⟨C', ⟨hC', hne'⟩, hyC'⟩ := Set.mem_iUnion₂.1 hyR
    exact Set.disjoint_left.1 (D.pairwiseDisjoint_circles hC hC'
      (fun h => hne' (Set.mem_singleton_iff.2 h.symm))) hyC hyC'
  have hempty : K ∩ (C ∩ ⋃ C' ∈ D.circles \ {C}, C') = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy => hdisj y hy.2.1 hy.2.2
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hK) _ _ (hclosed C hC) hR hcover hempty
    with h | h
  · exact ⟨C, hC, h⟩
  · exact absurd (h hx) (hdisj x hxC)

theorem exists_of_band (D E : ResolutionConfiguration) (A' : Set (Fin D.index))
    (band : A' → unitInterval × Set.Icc (-1 : ℝ) 1 → S2)
    (hemb : ∀ A, IsEmbedding (band A))
    (hcore : ∀ A, range (fun t => band A (t, ⟨0, by norm_num, by norm_num⟩)) = D.arcs A.1)
    (hmeet : ∀ A, band A ⁻¹' ⋃₀ D.circles = {x | x.1 = 0 ∨ x.1 = 1})
    (hdisj : Pairwise (Function.onFun Disjoint fun A => range (band A)))
    (hmiss : ∀ A (B : Fin D.index), B ≠ A.1 → Disjoint (range (band A)) (D.arcs B))
    (hcirc : ⋃₀ E.circles =
      (⋃₀ D.circles \ ⋃ A, ⋃ i, band A '' ({cond i 1 0} ×ˢ {s | s.1 ≠ -1 ∧ s.1 ≠ 1})) ∪
        ⋃ A, band A '' (univ ×ˢ {s | s.1 = -1 ∨ s.1 = 1}))
    (e : Fin E.index ≃o {A : Fin D.index // A ∉ A'}) (he : ∀ a, E.arcs a = D.arcs (e a).1) :
    ∃ S : Surgery D A', S.result = E := by
  have : PreconnectedSpace (Set.Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  refine ⟨{ result := E
            nbhd := fun A i => band A '' ({cond i 1 0} ×ˢ univ)
            band := band
            band_isEmbedding := hemb
            band_core := hcore
            nbhd_eq := fun _ _ => rfl
            nbhd_sub := fun A i => ?_
            nbhd_disjoint := ?_
            nbhd_ends := fun A i B x hx hxn => ?_
            band_meet_circles := hmeet
            band_disjoint := hdisj
            band_misses_arcs := hmiss
            circles_eq := hcirc
            arcs_eq := e
            arc_eq := he }, rfl⟩
  · refine subset_circle D _ ((isPreconnected_singleton.prod isPreconnected_univ).image _
      (hemb A).continuous.continuousOn) ⟨_, _, Set.mk_mem_prod (Set.mem_singleton _)
        (Set.mem_univ (⟨0, by norm_num, by norm_num⟩ : Set.Icc (-1 : ℝ) 1)), rfl⟩ ?_
    rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    have : q ∈ band A ⁻¹' ⋃₀ D.circles := by
      rw [hmeet A]
      show q.1 = 0 ∨ q.1 = 1
      rw [Set.mem_singleton_iff.1 hq]
      cases i
      exacts [Or.inl rfl, Or.inr rfl]
    exact this
  · rintro ⟨A, i⟩ ⟨B, j⟩ hne
    show Disjoint (band A '' _) (band B '' _)
    by_cases hAB : A = B
    · subst hAB
      have hij : i ≠ j := fun h => hne (by rw [h])
      rw [Set.disjoint_image_iff (hemb A).injective]
      refine Set.disjoint_left.2 ?_
      rintro q ⟨hq, -⟩ ⟨hq', -⟩
      exact hij (cond_inj ((Set.mem_singleton_iff.1 hq).symm.trans (Set.mem_singleton_iff.1 hq')))
    · exact Disjoint.mono (image_subset_range _ _) (image_subset_range _ _) (hdisj hAB)
  · by_cases hB : B = A.1
    · subst hB
      have hx1 := hx.1
      rw [← hcore A] at hx1
      obtain ⟨t, rfl⟩ := hx1
      obtain ⟨q, ⟨hq, -⟩, hqt⟩ := hxn
      have hq2 := (hemb A).injective hqt
      have ht : t = cond i 1 0 :=
        (congrArg Prod.fst hq2).symm.trans (Set.mem_singleton_iff.1 hq)
      exact ⟨rfl, by rw [ht]⟩
    · obtain ⟨q, -, rfl⟩ := hxn
      exact absurd hx.1 (Set.disjoint_left.1 (hmiss A B hB) ⟨q, rfl⟩)

theorem endpoint_eq (D : ResolutionConfiguration) (A' : Set (Fin D.index)) (S : Surgery D A')
    (A : A') (x : S2) (hx : x ∈ {p ∈ D.arcs A.1 | IsPreconnected (D.arcs A.1 \ {p})}) :
    ∃ i : Bool, x = S.band A (cond i 1 0, ⟨0, by norm_num, by norm_num⟩) := by
  have hZ : x ∈ ⋃₀ D.circles :=
    ((Set.ext_iff.1 D.inter_eq_endpoints x).2 (Set.mem_iUnion.2 ⟨A.1, hx⟩)).2
  have hx1 := hx.1
  rw [← S.band_core A] at hx1
  obtain ⟨t, rfl⟩ := hx1
  have h : (t, (⟨0, by norm_num, by norm_num⟩ : Set.Icc (-1 : ℝ) 1)) ∈
      S.band A ⁻¹' ⋃₀ D.circles := hZ
  rw [S.band_meet_circles A] at h
  rcases h with h | h
  · have h' : t = 0 := h
    subst h'
    exact ⟨false, rfl⟩
  · have h' : t = 1 := h
    subst h'
    exact ⟨true, rfl⟩

/-- The surgery along no arcs: the configuration itself, with no band. -/
def surgeryEmpty (D : ResolutionConfiguration) : Surgery D ∅ where
  result := D
  nbhd A := isEmptyElim A
  band A := isEmptyElim A
  band_isEmbedding A := isEmptyElim A
  band_core A := isEmptyElim A
  nbhd_eq A := isEmptyElim A
  nbhd_sub A := isEmptyElim A
  nbhd_disjoint p := isEmptyElim p.1
  nbhd_ends A := isEmptyElim A
  band_meet_circles A := isEmptyElim A
  band_disjoint A := isEmptyElim A
  band_misses_arcs A := isEmptyElim A
  circles_eq := by simp
  arcs_eq :=
    { toFun := fun a => ⟨a, Set.notMem_empty a⟩
      invFun := fun a => a.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  arc_eq _ := rfl

/-- The half-width `√(1 - s² / 4)` of the band of `T3` over the parameter `s`. -/
def bw (s : Set.Icc (-1 : ℝ) 1) : ℝ := √(1 - (s : ℝ) ^ 2 / 4)

theorem bw_sq (s : Set.Icc (-1 : ℝ) 1) : bw s ^ 2 = 1 - (s : ℝ) ^ 2 / 4 :=
  Real.sq_sqrt (by nlinarith [s.2.1, s.2.2])

theorem bw_pos (s : Set.Icc (-1 : ℝ) 1) : 0 < bw s :=
  Real.sqrt_pos.2 (by nlinarith [s.2.1, s.2.2])

theorem continuous_bw : Continuous bw := by
  unfold bw; fun_prop

theorem band_sq (q : unitInterval × Set.Icc (-1 : ℝ) 1) :
    (bw q.2 * (2 * (q.1 : ℝ) - 1)) ^ 2 + ((q.2 : ℝ) / 2) ^ 2 +
      (bw q.2 * √(1 - (2 * (q.1 : ℝ) - 1) ^ 2)) ^ 2 = 1 := by
  rw [mul_pow, mul_pow, bw_sq, Real.sq_sqrt (by linarith [u_sq q.1])]; ring

/-- The band along the arc `A1` of `T3`: `(t, s) ↦ (w (2t - 1), s / 2, w √(1 - (2t - 1)²))` with
`w = √(1 - s² / 4)`; its core `s = 0` is the parametrisation of `A1`, its short ends are the
sub-arcs `|x 1| ≤ 1/2` of the equator about `(±1, 0, 0)`, its long edges the half circles
`x 1 = ±1/2, x 2 ≥ 0`. -/
def bandT3 (q : unitInterval × Set.Icc (-1 : ℝ) 1) : S2 := pt _ _ _ (band_sq q)

theorem continuous_bandT3 : Continuous bandT3 :=
  continuous_pt (h := band_sq)
    ((continuous_bw.comp continuous_snd).mul (by fun_prop))
    (by fun_prop)
    ((continuous_bw.comp continuous_snd).mul (by fun_prop))

theorem bandT3_isEmbedding : IsEmbedding bandT3 := by
  refine isEmbedding_of_inj continuous_bandT3 fun p q hpq => ?_
  have h1 : (p.2 : ℝ) / 2 = (q.2 : ℝ) / 2 := congrArg (fun x : S2 => x.1 1) hpq
  have h2 : p.2 = q.2 := Subtype.ext (by linarith)
  have h0 : bw p.2 * (2 * (p.1 : ℝ) - 1) = bw q.2 * (2 * (q.1 : ℝ) - 1) :=
    congrArg (fun x : S2 => x.1 0) hpq
  rw [h2] at h0
  have h3 := mul_left_cancel₀ (bw_pos q.2).ne' h0
  exact Prod.ext (Subtype.ext (by linarith)) h2

theorem bandT3_two_eq_zero (q : unitInterval × Set.Icc (-1 : ℝ) 1) :
    (bandT3 q).1 2 = 0 ↔ q.1 = 0 ∨ q.1 = 1 := by
  rw [← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_one]
  show bw q.2 * √(1 - (2 * (q.1 : ℝ) - 1) ^ 2) = 0 ↔ _
  rw [mul_eq_zero, or_iff_right (bw_pos q.2).ne', Real.sqrt_eq_zero']
  have ht0 := q.1.2.1
  have ht1 := q.1.2.2
  constructor
  · intro h
    have h' : (q.1 : ℝ) * (1 - q.1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h' with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> rw [h] <;> norm_num

theorem bw_zero : bw ⟨0, by norm_num, by norm_num⟩ = 1 := by
  simp [bw]

theorem bandT3_core :
    range (fun t => bandT3 (t, ⟨0, by norm_num, by norm_num⟩)) = A1 := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨show ((0 : ℝ)) / 2 = 0 by norm_num, ?_⟩
    exact mul_nonneg (bw_pos _).le (Real.sqrt_nonneg _)
  · rintro ⟨h1, h2⟩
    have hs := sq_sum x
    rw [h1] at hs
    refine ⟨⟨(x.1 0 + 1) / 2, ⟨by nlinarith, by nlinarith⟩⟩, ext3 ?_ ?_ ?_⟩
    · show bw _ * (2 * ((x.1 0 + 1) / 2) - 1) = x.1 0
      rw [bw_zero]; ring
    · show ((0 : ℝ)) / 2 = x.1 1
      rw [h1]; norm_num
    · show bw _ * √(1 - (2 * ((x.1 0 + 1) / 2) - 1) ^ 2) = x.1 2
      rw [bw_zero, one_mul, show 1 - (2 * ((x.1 0 + 1) / 2) - 1) ^ 2 = x.1 2 ^ 2 by
        linear_combination -hs, Real.sqrt_sq h2]

/-- The open short ends of the band of `T3` are the points `|x 1| < 1/2` of the equator. -/
theorem bandT3_short :
    (⋃ i : Bool, bandT3 '' ({cond i 1 0} ×ˢ {s : Set.Icc (-1 : ℝ) 1 | s.1 ≠ -1 ∧ s.1 ≠ 1})) =
      {x : S2 | x.1 2 = 0 ∧ |x.1 1| < 1 / 2} := by
  ext x
  simp only [mem_iUnion, mem_image, mem_prod, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨i, q, ⟨hq1, hq2⟩, rfl⟩
    refine ⟨(bandT3_two_eq_zero q).2 (by cases i <;> simp_all), ?_⟩
    show |(q.2 : ℝ) / 2| < 1 / 2
    have h1 := lt_of_le_of_ne q.2.2.1 (Ne.symm hq2.1)
    have h2 := lt_of_le_of_ne q.2.2.2 hq2.2
    rw [abs_lt]; constructor <;> linarith
  · rintro ⟨hz, hy⟩
    have hs := sq_sum x
    rw [hz] at hs
    rw [abs_lt] at hy
    obtain ⟨hy1, hy2⟩ := hy
    let s : Set.Icc (-1 : ℝ) 1 := ⟨2 * x.1 1, by linarith, by linarith⟩
    have hbw : bw s = √(x.1 0 ^ 2) := by
      show √(1 - (2 * x.1 1) ^ 2 / 4) = _
      congr 1; linear_combination -hs
    have hx0 : x.1 0 ≠ 0 := fun h => by rw [h] at hs; nlinarith
    have hsm : s.1 ≠ -1 ∧ s.1 ≠ 1 :=
      ⟨fun h => by simp only [s] at h; linarith, fun h => by simp only [s] at h; linarith⟩
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · refine ⟨false, (0, s), ⟨rfl, hsm⟩, ext3 ?_ ?_ ?_⟩
      · show bw s * (2 * ((0 : unitInterval) : ℝ) - 1) = x.1 0
        rw [hbw, Real.sqrt_sq_eq_abs, abs_of_neg hneg]; simp
      · show (2 * x.1 1) / 2 = x.1 1
        ring
      · show bw s * √(1 - (2 * ((0 : unitInterval) : ℝ) - 1) ^ 2) = x.1 2
        rw [hz]; simp
    · refine ⟨true, (1, s), ⟨rfl, hsm⟩, ext3 ?_ ?_ ?_⟩
      · show bw s * (2 * ((1 : unitInterval) : ℝ) - 1) = x.1 0
        rw [hbw, Real.sqrt_sq_eq_abs, abs_of_pos hpos]; simp; ring
      · show (2 * x.1 1) / 2 = x.1 1
        ring
      · show bw s * √(1 - (2 * ((1 : unitInterval) : ℝ) - 1) ^ 2) = x.1 2
        rw [hz]; simp; norm_num

/-- The long edges of the band of `T3` are the half circles `x 1 = ±1/2, x 2 ≥ 0`. -/
theorem bandT3_long :
    bandT3 '' (univ ×ˢ {s : Set.Icc (-1 : ℝ) 1 | s.1 = -1 ∨ s.1 = 1}) =
      {x : S2 | |x.1 1| = 1 / 2 ∧ 0 ≤ x.1 2} := by
  ext x
  simp only [mem_image, mem_prod, mem_univ, true_and, mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, mul_nonneg (bw_pos _).le (Real.sqrt_nonneg _)⟩
    show |(q.2 : ℝ) / 2| = 1 / 2
    rcases hq with h | h <;> rw [h] <;> norm_num
  · rintro ⟨hy, hz⟩
    have hs := sq_sum x
    have hy2 : x.1 1 ^ 2 = 1 / 4 := by
      rcases (abs_eq (by norm_num)).1 hy with h | h <;> rw [h] <;> norm_num
    have hx2 : x.1 0 ^ 2 ≤ 3 / 4 := by nlinarith
    obtain ⟨ht, htx⟩ := r3_param (x.1 0) hx2
    let s : Set.Icc (-1 : ℝ) 1 := ⟨2 * x.1 1, by
      rcases (abs_eq (by norm_num)).1 hy with h | h <;> rw [h] <;> norm_num, by
      rcases (abs_eq (by norm_num)).1 hy with h | h <;> rw [h] <;> norm_num⟩
    have hbw : bw s = √3 / 2 := by
      show √(1 - (2 * x.1 1) ^ 2 / 4) = _
      rw [show 1 - (2 * x.1 1) ^ 2 / 4 = (√3 / 2) ^ 2 by rw [r3_sq]; linear_combination -hy2]
      exact Real.sqrt_sq r3_pos.le
    refine ⟨(⟨_, ht⟩, s), ?_, ext3 ?_ ?_ ?_⟩
    · rcases (abs_eq (by norm_num)).1 hy with h | h
      · right; show 2 * x.1 1 = 1; rw [h]; norm_num
      · left; show 2 * x.1 1 = -1; rw [h]; norm_num
    · show bw s * (2 * ((x.1 0 / (√3 / 2) + 1) / 2) - 1) = x.1 0
      rw [hbw, htx]
    · show (2 * x.1 1) / 2 = x.1 1
      ring
    · show bw s * √(1 - (2 * ((x.1 0 / (√3 / 2) + 1) / 2) - 1) ^ 2) = x.1 2
      rw [hbw]
      set u := 2 * ((x.1 0 / (√3 / 2) + 1) / 2) - 1 with hu
      have hxu : x.1 0 = √3 / 2 * u := htx.symm
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [r3_sq, r3_pos]
      have hprod : √3 / 2 * √(1 - u ^ 2) = √(x.1 2 ^ 2) := by
        rw [← Real.sqrt_sq r3_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
        congr 1
        rw [r3_sq]
        have : x.1 0 ^ 2 = 3 / 4 * u ^ 2 := by rw [hxu, mul_pow, r3_sq]
        linarith
      rw [hprod, Real.sqrt_sq hz]

/-- The circle `σ = ±1` of the surgery of `T3`: the arc `x 2 = 0, σ x 1 ≥ 1/2` of the equator
joined to the half circle `σ x 1 = 1/2, x 2 ≥ 0`. -/
def Cσ (σ : ℝ) : Set S2 :=
  {x | (x.1 2 = 0 ∧ 1 / 2 ≤ σ * x.1 1) ∨ (σ * x.1 1 = 1 / 2 ∧ 0 ≤ x.1 2)}

theorem min_max_sq (b : ℝ) : min b 0 ^ 2 + max b 0 ^ 2 = b ^ 2 := by
  rcases le_total b 0 with h | h <;> simp [h]

theorem circ_param_sq (σ : ℝ) (hσ : σ ^ 2 = 1) (z : Circle) :
    (√3 / 2 * (z : ℂ).re) ^ 2 + (σ * √(1 / 4 + 3 / 4 * min (z : ℂ).im 0 ^ 2)) ^ 2 +
      (√3 / 2 * max (z : ℂ).im 0) ^ 2 = 1 := by
  rw [mul_pow, mul_pow, mul_pow, hσ, r3_sq, Real.sq_sqrt (by positivity)]
  linear_combination (3 / 4 : ℝ) * circ_sq z + (3 / 4 : ℝ) * min_max_sq (z : ℂ).im

/-- The parametrisation of `Cσ σ` by `Circle`: the upper half circle of `Circle` onto the half
circle `σ x 1 = 1/2`, the lower onto the arc of the equator. -/
def cσ (σ : ℝ) (hσ : σ ^ 2 = 1) (z : Circle) : S2 := pt _ _ _ (circ_param_sq σ hσ z)

theorem half_sqrt : √(1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem circle_Cσ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ f : Circle → S2, IsEmbedding f ∧ range f = Cσ σ := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ2
  have hcont : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hre : Continuous fun z : Circle => (z : ℂ).re := Complex.continuous_re.comp hcont
  have him : Continuous fun z : Circle => (z : ℂ).im := Complex.continuous_im.comp hcont
  refine ⟨cσ σ hσ2, isEmbedding_of_inj ?_ ?_, ?_⟩
  · exact continuous_pt (h := circ_param_sq σ hσ2) (continuous_const.mul hre)
      (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.add (continuous_const.mul ((him.min continuous_const).pow 2)))))
      (continuous_const.mul (him.max continuous_const))
  · intro z w hzw
    have h0 : √3 / 2 * (z : ℂ).re = √3 / 2 * (w : ℂ).re := congrArg (fun x : S2 => x.1 0) hzw
    have h1 : σ * √(1 / 4 + 3 / 4 * min (z : ℂ).im 0 ^ 2) =
        σ * √(1 / 4 + 3 / 4 * min (w : ℂ).im 0 ^ 2) := congrArg (fun x : S2 => x.1 1) hzw
    have h2 : √3 / 2 * max (z : ℂ).im 0 = √3 / 2 * max (w : ℂ).im 0 :=
      congrArg (fun x : S2 => x.1 2) hzw
    have hre' := mul_left_cancel₀ r3_pos.ne' h0
    have hmax := mul_left_cancel₀ r3_pos.ne' h2
    have hsq := (Real.sqrt_inj (by positivity) (by positivity)).1 (mul_left_cancel₀ hσ0 h1)
    have hm1 : min (z : ℂ).im 0 ≤ 0 := min_le_right _ _
    have hm2 : min (w : ℂ).im 0 ≤ 0 := min_le_right _ _
    have hmin : min (z : ℂ).im 0 = min (w : ℂ).im 0 := by nlinarith
    have him' : (z : ℂ).im = (w : ℂ).im := by
      have a := min_add_max (z : ℂ).im 0
      have b := min_add_max (w : ℂ).im 0
      linarith
    exact Circle.ext (Complex.ext hre' him')
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      show ((√3 / 2 * max (z : ℂ).im 0 = 0 ∧
          1 / 2 ≤ σ * (σ * √(1 / 4 + 3 / 4 * min (z : ℂ).im 0 ^ 2))) ∨
        (σ * (σ * √(1 / 4 + 3 / 4 * min (z : ℂ).im 0 ^ 2)) = 1 / 2 ∧
          0 ≤ √3 / 2 * max (z : ℂ).im 0))
      rw [← mul_assoc, ← sq, hσ2, one_mul]
      rcases le_total (z : ℂ).im 0 with h | h
      · left
        refine ⟨by rw [max_eq_right h, mul_zero], ?_⟩
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        nlinarith [sq_nonneg (min (z : ℂ).im 0)]
      · right
        refine ⟨by rw [min_eq_right h, show (1 / 4 : ℝ) + 3 / 4 * 0 ^ 2 = 1 / 4 by norm_num,
          half_sqrt], ?_⟩
        exact mul_nonneg r3_pos.le (le_max_right _ _)
    · intro hx
      have hs := sq_sum x
      rcases hx with ⟨hz, hy⟩ | ⟨hy, hz⟩
      · rw [hz] at hs
        have hyy : (σ * x.1 1) ^ 2 = x.1 1 ^ 2 := by rw [mul_pow, hσ2, one_mul]
        have hx2 : x.1 0 ^ 2 ≤ 3 / 4 := by nlinarith
        have ha2 : (x.1 0 / (√3 / 2)) ^ 2 ≤ 1 := by
          rw [div_pow, r3_sq, div_le_one (by norm_num)]; exact hx2
        have hab : (x.1 0 / (√3 / 2)) ^ 2 + (-√(1 - (x.1 0 / (√3 / 2)) ^ 2)) ^ 2 = 1 := by
          rw [neg_sq, Real.sq_sqrt (by linarith)]; ring
        have hb0 : -√(1 - (x.1 0 / (√3 / 2)) ^ 2) ≤ 0 := neg_nonpos.2 (Real.sqrt_nonneg _)
        refine ⟨cpt _ _ hab, ext3 ?_ ?_ ?_⟩
        · show √3 / 2 * (x.1 0 / (√3 / 2)) = x.1 0
          field_simp
        · show σ * √(1 / 4 + 3 / 4 * min (-√(1 - (x.1 0 / (√3 / 2)) ^ 2)) 0 ^ 2) = x.1 1
          rw [min_eq_left hb0, neg_sq, Real.sq_sqrt (by linarith), div_pow, r3_sq,
            show 1 / 4 + 3 / 4 * (1 - x.1 0 ^ 2 / (3 / 4)) = (σ * x.1 1) ^ 2 by
              rw [hyy]; field_simp; linarith,
            Real.sqrt_sq (by linarith), ← mul_assoc, ← sq, hσ2, one_mul]
        · show √3 / 2 * max (-√(1 - (x.1 0 / (√3 / 2)) ^ 2)) 0 = x.1 2
          rw [max_eq_right hb0, hz, mul_zero]
      · have hyy : x.1 1 ^ 2 = 1 / 4 := by
          have : (σ * x.1 1) ^ 2 = (1 / 2) ^ 2 := by rw [hy]
          rw [mul_pow, hσ2, one_mul] at this; linarith
        have hab : (x.1 0 / (√3 / 2)) ^ 2 + (x.1 2 / (√3 / 2)) ^ 2 = 1 := by
          rw [show (x.1 0 / (√3 / 2)) ^ 2 + (x.1 2 / (√3 / 2)) ^ 2 =
            (x.1 0 ^ 2 + x.1 2 ^ 2) / (√3 / 2) ^ 2 by ring, r3_sq,
            div_eq_one_iff_eq (by norm_num)]
          linarith
        have hb0 : 0 ≤ x.1 2 / (√3 / 2) := div_nonneg hz r3_pos.le
        refine ⟨cpt _ _ hab, ext3 ?_ ?_ ?_⟩
        · show √3 / 2 * (x.1 0 / (√3 / 2)) = x.1 0
          field_simp
        · show σ * √(1 / 4 + 3 / 4 * min (x.1 2 / (√3 / 2)) 0 ^ 2) = x.1 1
          rw [min_eq_right hb0, show (1 / 4 : ℝ) + 3 / 4 * 0 ^ 2 = 1 / 4 by norm_num, half_sqrt]
          have : σ * (σ * x.1 1) = σ * (1 / 2) := by rw [hy]
          rw [← mul_assoc, ← sq, hσ2, one_mul] at this
          linarith
        · show √3 / 2 * max (x.1 2 / (√3 / 2)) 0 = x.1 2
          rw [max_eq_left hb0]
          field_simp

theorem disj_Cσ : Disjoint (Cσ 1) (Cσ (-1)) := Set.disjoint_left.2 fun x h1 h2 => by
  rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩ <;> rcases h2 with ⟨-, h2⟩ | ⟨h2, -⟩ <;> linarith

/-- The result of the surgery of `T3` along its arc: the two circles `Cσ 1` and `Cσ (-1)`, no
arcs. -/
def resT3 : ResolutionConfiguration where
  circles := {Cσ 1, Cσ (-1)}
  finite_circles := (finite_singleton _).insert _
  isEmbedding_circles := by
    rintro C (rfl | rfl)
    exacts [circle_Cσ 1 (Or.inl rfl), circle_Cσ (-1) (Or.inr rfl)]
  pairwiseDisjoint_circles := pd_two _ _ disj_Cσ
  index := 0
  arcs := ![]
  isEmbedding_arcs := fun i => i.elim0
  pairwise_disjoint_arcs := fun i => i.elim0
  inter_eq_endpoints := by simp

theorem fin_T3_eq (a b : Fin T3.index) : a = b := Subsingleton.elim (α := Fin 1) a b

/-- The standard inhabitant (R6): the maximal surgery of `T3`, the equator with the arc `A1` over
the north pole, along its one arc, with the band `bandT3` of half-width `1/2`; its result `resT3`
has the two circles `Cσ 1` and `Cσ (-1)`. -/
def surgeryT3 : Surgery T3 Set.univ where
  result := resT3
  nbhd _ i := bandT3 '' ({cond i 1 0} ×ˢ univ)
  band _ := bandT3
  band_isEmbedding _ := bandT3_isEmbedding
  band_core _ := bandT3_core
  nbhd_eq _ _ := rfl
  nbhd_sub _ i := ⟨Zeq, mem_singleton _, by
    rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    refine (bandT3_two_eq_zero q).2 ?_
    rw [mem_singleton_iff.1 hq]
    cases i
    exacts [Or.inl rfl, Or.inr rfl]⟩
  nbhd_disjoint := by
    rintro ⟨A, i⟩ ⟨B, j⟩ hne
    have hij : i ≠ j := fun h => hne (by rw [Subtype.ext (fin_T3_eq A.1 B.1), h])
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨q, ⟨hq, -⟩, rfl⟩ ⟨q', ⟨hq', -⟩, hqq⟩
    have h := bandT3_isEmbedding.injective hqq
    rw [h] at hq'
    exact hij (cond_inj ((mem_singleton_iff.1 hq).symm.trans (mem_singleton_iff.1 hq')))
  nbhd_ends A i B x hx hxn := by
    refine ⟨fin_T3_eq _ _, ?_⟩
    obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hxn
    have hy : (q.2 : ℝ) / 2 = 0 := hx.1.1
    have h2 : q.2 = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext (by linarith)
    rw [← mem_singleton_iff.1 hq, ← h2]
  band_meet_circles _ := by
    show bandT3 ⁻¹' ⋃₀ {Zeq} = _
    rw [sUnion_singleton]
    ext q
    exact bandT3_two_eq_zero q
  band_disjoint A B h := absurd (Subtype.ext (fin_T3_eq A.1 B.1)) h
  band_misses_arcs A B h := absurd (fin_T3_eq B A.1) h
  circles_eq := by
    show ⋃₀ {Cσ 1, Cσ (-1)} = (⋃₀ {Zeq} \ ⋃ _A : ↥(Set.univ : Set (Fin T3.index)), ⋃ i : Bool,
        bandT3 '' ({cond i 1 0} ×ˢ {s : Set.Icc (-1 : ℝ) 1 | s.1 ≠ -1 ∧ s.1 ≠ 1})) ∪
      ⋃ _A : ↥(Set.univ : Set (Fin T3.index)),
        bandT3 '' (univ ×ˢ {s : Set.Icc (-1 : ℝ) 1 | s.1 = -1 ∨ s.1 = 1})
    have : Nonempty (↥(Set.univ : Set (Fin T3.index))) :=
      ⟨⟨⟨0, show 0 < 1 by omega⟩, mem_univ _⟩⟩
    rw [sUnion_pair, sUnion_singleton, iUnion_const, iUnion_const, bandT3_short, bandT3_long]
    ext x
    simp only [Cσ, Zeq, mem_union, mem_sdiff, mem_ofPred_eq]
    constructor
    · rintro ((⟨hz, hy⟩ | ⟨hy, hz⟩) | (⟨hz, hy⟩ | ⟨hy, hz⟩))
      · exact Or.inl ⟨hz, fun ⟨_, h⟩ => by rw [abs_lt] at h; linarith⟩
      · exact Or.inr ⟨(abs_eq (by norm_num)).2 (Or.inl (by linarith)), hz⟩
      · exact Or.inl ⟨hz, fun ⟨_, h⟩ => by rw [abs_lt] at h; linarith⟩
      · exact Or.inr ⟨(abs_eq (by norm_num)).2 (Or.inr (by linarith)), hz⟩
    · rintro (⟨hz, hn⟩ | ⟨hy, hz⟩)
      · have h : 1 / 2 ≤ |x.1 1| := not_lt.1 fun h => hn ⟨hz, h⟩
        rcases le_abs'.1 h with h | h
        · exact Or.inr (Or.inl ⟨hz, by linarith⟩)
        · exact Or.inl (Or.inl ⟨hz, by linarith⟩)
      · rcases (abs_eq (by norm_num)).1 hy with h | h
        · exact Or.inl (Or.inr ⟨by linarith, hz⟩)
        · exact Or.inr (Or.inr ⟨by linarith, hz⟩)
  arcs_eq :=
    { toFun := fun a => Fin.elim0 a
      invFun := fun a => absurd (mem_univ a.1) a.2
      left_inv := fun a => Fin.elim0 a
      right_inv := fun a => absurd (mem_univ a.1) a.2
      map_rel_iff' := fun {a} => Fin.elim0 a }
  arc_eq a := Fin.elim0 a

/-- Test of the fallback row of `bw`: at `s = 1` the guard `0 ≤ 1 - s² / 4` holds and the
half-width is `√3 / 2`, not the fallback `0`. -/
theorem bw_one : bw ⟨1, by norm_num, by norm_num⟩ = √3 / 2 := by
  rw [bw, show ((1 : ℝ) - (1 : ℝ) ^ 2 / 4) = (√3 / 2) ^ 2 by rw [r3_sq]; norm_num,
    Real.sqrt_sq r3_pos.le]

/-- Test of the fallback row of `bandT3`: at `(t, s) = (1/2, 0)` the guard
`0 ≤ 1 - (2t - 1)²` holds and the band passes through the north pole `(0, 0, 1)`, whose third
coordinate is `1`, not the fallback `0`. -/
theorem bandT3_apex :
    bandT3 (⟨1 / 2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩) =
      pt 0 0 1 (by norm_num) := by
  apply ext3
  · show bw _ * (2 * (1 / 2 : ℝ) - 1) = 0
    ring
  · show (0 : ℝ) / 2 = 0
    ring
  · show bw _ * √(1 - (2 * (1 / 2 : ℝ) - 1) ^ 2) = 1
    rw [bw_zero]
    norm_num

end Khovanov.ResolutionConfiguration.Surgery.Sanity

namespace Khovanov.ResolutionConfiguration

open Surgery.Sanity

/-- R1 (printed, pdf p. 8): the surgery has as many arcs as `D` has arcs outside `A'`. -/
theorem Surgery.card_arcs (D : ResolutionConfiguration) (A' : Set (Fin D.index))
    (S : Surgery D A') : Nat.card (Fin S.result.index) = Nat.card {A : Fin D.index // A ∉ A'} :=
  Nat.card_congr S.arcs_eq.toEquiv

/-- R2: the arcs of the surgery carry the order induced from the arcs of `D`. -/
theorem Surgery.arc_lt_iff (D : ResolutionConfiguration) (A' : Set (Fin D.index))
    (S : Surgery D A') (a b : Fin S.result.index) :
    a < b ↔ (S.arcs_eq a).1 < (S.arcs_eq b).1 :=
  S.arcs_eq.lt_iff_lt.symm.trans Subtype.coe_lt_coe.symm

/-- R3: a surgery along no arcs keeps the union of the circles. -/
theorem Surgery.circles_empty (D : ResolutionConfiguration) (S : Surgery D ∅) :
    ⋃₀ S.result.circles = ⋃₀ D.circles := by
  rw [S.circles_eq]
  simp

/-- R4: the maximal surgery `Surgery D Set.univ` has no arcs. -/
theorem Surgery.maximal_no_arcs (D : ResolutionConfiguration) (S : Surgery D Set.univ) :
    IsEmpty (Fin S.result.index) :=
  ⟨fun a => (S.arcs_eq a).2 (Set.mem_univ _)⟩

/-- R12: a surgery along no arcs keeps every arc of `D`: `A(s_∅(D)) = A(D) \ ∅` has as many
elements as `A(D)`. -/
theorem Surgery.index_empty (D : ResolutionConfiguration) (S : Surgery D ∅) :
    S.result.index = D.index :=
  Fin.equiv_iff_eq.1 ⟨S.arcs_eq.toEquiv.trans
    (Equiv.subtypeUnivEquiv fun A => Set.notMem_empty A)⟩

/-- R13: a surgery along no arcs has the arcs of `D`, as subsets of `S²`. -/
theorem Surgery.range_arcs_empty (D : ResolutionConfiguration) (S : Surgery D ∅) :
    Set.range S.result.arcs = Set.range D.arcs := by
  ext X
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(S.arcs_eq a).1, (S.arc_eq a).symm⟩
  · rintro ⟨A, rfl⟩
    refine ⟨S.arcs_eq.symm ⟨A, Set.notMem_empty A⟩, ?_⟩
    rw [S.arc_eq, OrderIso.apply_symm_apply]

/-- R14 (a value): `T3` has one arc and so has its surgery along no arcs; a surgery along no arcs
need not be without arcs. -/
theorem Surgery.exists_empty_one_arc :
    ∃ (D : ResolutionConfiguration) (S : Surgery D ∅), D.index = 1 ∧ S.result.index = 1 :=
  ⟨Sanity.T3, surgeryEmpty Sanity.T3, rfl, rfl⟩

/-- R5: each endpoint of an arc of `A'` lies in one of the deleted sub-arcs of its band. -/
theorem Surgery.endpoint_mem_nbhd (D : ResolutionConfiguration) (A' : Set (Fin D.index))
    (S : Surgery D A') (A : A') (x : S2)
    (hx : x ∈ {p ∈ D.arcs A.1 | IsPreconnected (D.arcs A.1 \ {p})}) : ∃ i, x ∈ S.nbhd A i := by
  obtain ⟨i, hi⟩ := endpoint_eq D A' S A x hx
  refine ⟨i, ?_⟩
  rw [S.nbhd_eq A i, hi]
  exact ⟨_, Set.mk_mem_prod (Set.mem_singleton _) (Set.mem_univ _), rfl⟩

/-- R7: no endpoint of a kept arc (not in `A'`) lies in a deleted sub-arc. -/
theorem Surgery.kept_end_not_mem_nbhd (D : ResolutionConfiguration) (A' : Set (Fin D.index))
    (S : Surgery D A') (A : A') (i : Bool) (B : Fin D.index) (hB : B ∉ A') (x : S2)
    (hx : x ∈ {p ∈ D.arcs B | IsPreconnected (D.arcs B \ {p})}) : x ∉ S.nbhd A i := by
  rw [S.nbhd_eq A i]
  rintro ⟨q, -, rfl⟩
  exact Set.disjoint_left.1 (S.band_misses_arcs A B (fun h => hB (by rw [h]; exact A.2)))
    ⟨q, rfl⟩ hx.1

/-- R8: an endpoint of an arc of `A'` lies on no circle of the surgery. -/
theorem Surgery.end_not_mem_result (D : ResolutionConfiguration) (A' : Set (Fin D.index))
    (S : Surgery D A') (A : A') (x : S2)
    (hx : x ∈ {p ∈ D.arcs A.1 | IsPreconnected (D.arcs A.1 \ {p})}) :
    x ∉ ⋃₀ S.result.circles := by
  obtain ⟨i, rfl⟩ := endpoint_eq D A' S A x hx
  rw [S.circles_eq]
  rintro (⟨-, hdel⟩ | hedge)
  · exact hdel (Set.mem_iUnion.2 ⟨A, Set.mem_iUnion.2 ⟨i, ⟨_, Set.mk_mem_prod
      (Set.mem_singleton _) ⟨show (0 : ℝ) ≠ -1 by norm_num, show (0 : ℝ) ≠ 1 by norm_num⟩, rfl⟩⟩⟩)
  · obtain ⟨B, q, hq, hqx⟩ := Set.mem_iUnion.1 hedge
    by_cases hAB : B = A
    · subst hAB
      have hq2 := (S.band_isEmbedding _).injective hqx
      have h0 : ((q.2 : Set.Icc (-1 : ℝ) 1) : ℝ) = 0 :=
        congrArg (fun q : unitInterval × Set.Icc (-1 : ℝ) 1 => (q.2 : ℝ)) hq2
      rcases hq.2 with h | h
      · have h' : ((q.2 : Set.Icc (-1 : ℝ) 1) : ℝ) = -1 := h
        linarith
      · have h' : ((q.2 : Set.Icc (-1 : ℝ) 1) : ℝ) = 1 := h
        linarith
    · exact Set.disjoint_left.1 (S.band_disjoint hAB) ⟨q, hqx⟩ ⟨_, rfl⟩

/-- R11: a point of a band over an interior parameter `0 < t < 1` lies on no circle of `D`. -/
theorem Surgery.inner_not_mem_circles (D : ResolutionConfiguration) (A' : Set (Fin D.index))
    (S : Surgery D A') (A : A') (t : unitInterval) (s : Set.Icc (-1 : ℝ) 1)
    (h0 : (t : ℝ) ≠ 0) (h1 : (t : ℝ) ≠ 1) : S.band A (t, s) ∉ ⋃₀ D.circles := by
  intro h
  have h' : (t, s) ∈ S.band A ⁻¹' ⋃₀ D.circles := h
  rw [S.band_meet_circles A] at h'
  rcases h' with h' | h'
  · exact h0 (Set.Icc.coe_eq_zero.2 h')
  · exact h1 (Set.Icc.coe_eq_one.2 h')

/-- R10: a point of a long edge `s = 1` over an interior parameter lies on no circle of `D`. -/
theorem Surgery.edge_not_mem_circles (D : ResolutionConfiguration) (A' : Set (Fin D.index))
    (S : Surgery D A') (A : A') (t : unitInterval) (h0 : (t : ℝ) ≠ 0) (h1 : (t : ℝ) ≠ 1) :
    S.band A (t, ⟨1, by norm_num, by norm_num⟩) ∉ ⋃₀ D.circles :=
  Surgery.inner_not_mem_circles D A' S A t _ h0 h1

/-- R15: the two ends of the core of a band lie on the circles of `D`. -/
theorem Surgery.core_end_mem_circles (D : ResolutionConfiguration) (A' : Set (Fin D.index))
    (S : Surgery D A') (A : A') (i : Bool) :
    S.band A (cond i 1 0, ⟨0, by norm_num, by norm_num⟩) ∈ ⋃₀ D.circles := by
  have h : ((cond i 1 0 : unitInterval), (⟨0, by norm_num, by norm_num⟩ : Set.Icc (-1 : ℝ) 1)) ∈
      S.band A ⁻¹' ⋃₀ D.circles := by
    rw [S.band_meet_circles A]
    cases i
    exacts [Or.inl rfl, Or.inr rfl]
  exact h

/-- R16: the two ends of the core of a band lie inside the deleted sub-arcs: they are on no
circle of the surgery. -/
theorem Surgery.core_end_not_mem_result (D : ResolutionConfiguration) (A' : Set (Fin D.index))
    (S : Surgery D A') (A : A') (i : Bool) :
    S.band A (cond i 1 0, ⟨0, by norm_num, by norm_num⟩) ∉ ⋃₀ S.result.circles := by
  rw [S.circles_eq]
  rintro (⟨-, hdel⟩ | hedge)
  · exact hdel (Set.mem_iUnion.2 ⟨A, Set.mem_iUnion.2 ⟨i, ⟨_, Set.mk_mem_prod
      (Set.mem_singleton _) ⟨show (0 : ℝ) ≠ -1 by norm_num, show (0 : ℝ) ≠ 1 by norm_num⟩, rfl⟩⟩⟩)
  · obtain ⟨B, q, hq, hqx⟩ := Set.mem_iUnion.1 hedge
    by_cases hAB : B = A
    · subst hAB
      have hq2 := (S.band_isEmbedding _).injective hqx
      have h0 : ((q.2 : Set.Icc (-1 : ℝ) 1) : ℝ) = 0 :=
        congrArg (fun q : unitInterval × Set.Icc (-1 : ℝ) 1 => (q.2 : ℝ)) hq2
      rcases hq.2 with h | h
      · have h' : ((q.2 : Set.Icc (-1 : ℝ) 1) : ℝ) = -1 := h
        linarith
      · have h' : ((q.2 : Set.Icc (-1 : ℝ) 1) : ℝ) = 1 := h
        linarith
    · exact Set.disjoint_left.1 (S.band_disjoint hAB) ⟨q, hqx⟩ ⟨_, rfl⟩

/-- R17: the long edge `s = 1` of each band lies on the circles of the surgery. -/
theorem Surgery.edge_mem_result (D : ResolutionConfiguration) (A' : Set (Fin D.index))
    (S : Surgery D A') (A : A') (t : unitInterval) :
    S.band A (t, ⟨1, by norm_num, by norm_num⟩) ∈ ⋃₀ S.result.circles := by
  rw [S.circles_eq]
  exact Or.inr (Set.mem_iUnion.2 ⟨A, ⟨_, Set.mk_mem_prod (Set.mem_univ _) (Or.inr rfl), rfl⟩⟩)

/-- R18 (a value): a surgery can delete points of the circles: the end `t = 0` of the arc of `T3`
lies on the equator and on no circle of the maximal surgery of `T3`. -/
theorem Surgery.exists_removed_point :
    ∃ (D : ResolutionConfiguration) (A' : Set (Fin D.index)) (S : Surgery D A') (x : S2),
      x ∈ ⋃₀ D.circles ∧ x ∉ ⋃₀ S.result.circles :=
  ⟨Sanity.T3, Set.univ, surgeryT3, _,
    Surgery.core_end_mem_circles _ _ surgeryT3 ⟨⟨0, Nat.one_pos⟩, trivial⟩ false,
    Surgery.core_end_not_mem_result _ _ surgeryT3 ⟨⟨0, Nat.one_pos⟩, trivial⟩ false⟩

/-- R19 (a value): a surgery can have points on its circles that are on no circle of `D`: the
middle of the long edge `s = 1` of the band of `T3` lies on a circle of its maximal surgery and
off the equator. -/
theorem Surgery.exists_new_point :
    ∃ (D : ResolutionConfiguration) (A' : Set (Fin D.index)) (S : Surgery D A') (x : S2),
      x ∈ ⋃₀ S.result.circles ∧ x ∉ ⋃₀ D.circles :=
  ⟨Sanity.T3, Set.univ, surgeryT3, _,
    Surgery.edge_mem_result _ _ surgeryT3 ⟨⟨0, Nat.one_pos⟩, trivial⟩
      ⟨1 / 2, by norm_num, by norm_num⟩,
    Surgery.edge_not_mem_circles _ _ surgeryT3 ⟨⟨0, Nat.one_pos⟩, trivial⟩
      ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)⟩

/-- R20 (the standard inhabitant): `T3`, with its one arc, has a maximal surgery. -/
theorem Surgery.exists_maximal_surgery :
    ∃ (D : ResolutionConfiguration) (_ : Surgery D Set.univ), D.index = 1 :=
  ⟨Sanity.T3, surgeryT3, rfl⟩

/-- O1: `IsSurgery D A' E` (the existence form of the imported module) holds exactly when there is
a surgery of `D` along `A'` with result `E`. -/
theorem isSurgery_iff_exists_surgery (D E : ResolutionConfiguration) (A' : Finset (Fin D.index)) :
    D.IsSurgery A' E ↔ ∃ S : Surgery D ↑A', S.result = E := by
  constructor
  · rintro ⟨⟨e, he⟩, b, hb1, hb2, hb3, hb4, hb5, hb6⟩
    refine exists_of_band D E ↑A' (fun A => b A.1 ∘ psi) (fun A => (hb1 A.1 A.2).comp
      psi.isEmbedding) (fun A => ?_) (fun A => ?_) ?_ (fun A B hB => ?_) ?_ e he
    · rw [← hb2 A.1 A.2, ← psi_core, ← Set.image_comp]
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨(t, ⟨0, by norm_num, by norm_num⟩), rfl, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.1, congrArg (b A.1 ∘ psi) (Prod.ext rfl (Subtype.ext hq.symm))⟩
    · ext q
      constructor
      · intro hq
        have h : b A.1 (psi q) ∈ range (b A.1) ∩ ⋃₀ D.circles := ⟨⟨_, rfl⟩, hq⟩
        rw [hb3 A.1 A.2] at h
        obtain ⟨p, hp, hpq⟩ := h
        have hp' := (hb1 A.1 A.2).injective hpq
        rw [hp'] at hp
        rcases hp with h | h
        exacts [Or.inl (Set.Icc.coe_eq_zero.1 h), Or.inr (Set.Icc.coe_eq_one.1 h)]
      · intro hq
        have h : b A.1 (psi q) ∈ b A.1 '' {p | (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1} := by
          refine ⟨psi q, ?_, rfl⟩
          rcases hq with h | h
          exacts [Or.inl (Set.Icc.coe_eq_zero.2 h), Or.inr (Set.Icc.coe_eq_one.2 h)]
        rw [← hb3 A.1 A.2] at h
        exact h.2
    · intro A B hAB
      exact Disjoint.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
        (hb5 A.1 A.2 B.1 B.2 (fun h => hAB (Subtype.ext h)))
    · exact Disjoint.mono_left (range_comp_subset_range _ _) (hb4 A.1 A.2 B hB)
    · rw [hb6]
      congr 1
      · congr 1
        refine (iUnion_coe_finset A' _ _ fun A => ?_).symm
        calc ⋃ i : Bool, (b A.1 ∘ psi) '' ({cond i 1 0} ×ˢ
                {s : Set.Icc (-1 : ℝ) 1 | s.1 ≠ -1 ∧ s.1 ≠ 1})
            = (b A.1 ∘ psi) '' ⋃ i : Bool, ({cond i 1 0} ×ˢ
                {s : Set.Icc (-1 : ℝ) 1 | s.1 ≠ -1 ∧ s.1 ≠ 1}) := Set.image_iUnion.symm
          _ = b A.1 '' (psi '' ⋃ i : Bool, ({cond i 1 0} ×ˢ
                {s : Set.Icc (-1 : ℝ) 1 | s.1 ≠ -1 ∧ s.1 ≠ 1})) := Set.image_comp _ _ _
          _ = b A.1 '' {p : unitInterval × unitInterval |
                ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
            rw [psi_short]
      · refine (iUnion_coe_finset A' _ _ fun A => ?_).symm
        rw [Set.image_comp, psi_long]
  · rintro ⟨S, rfl⟩
    refine ⟨⟨S.arcs_eq, S.arc_eq⟩, ?_⟩
    let x0 : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let b : Fin D.index → unitInterval × unitInterval → S2 := fun i =>
      if h : i ∈ A' then S.band ⟨i, h⟩ ∘ psi.symm else fun _ => x0
    have hb : ∀ i (hi : i ∈ A'), b i = S.band ⟨i, hi⟩ ∘ psi.symm := fun i hi => dif_pos hi
    have hshort : psi.symm '' {p : unitInterval × unitInterval |
        ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} =
        ⋃ i : Bool, {cond i 1 0} ×ˢ {s : Set.Icc (-1 : ℝ) 1 | s.1 ≠ -1 ∧ s.1 ≠ 1} := by
      rw [Homeomorph.image_symm, ← psi_short, Set.preimage_image_eq _ psi.injective]
    have hlong : psi.symm '' {p : unitInterval × unitInterval | (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1} =
        univ ×ˢ {s : Set.Icc (-1 : ℝ) 1 | s.1 = -1 ∨ s.1 = 1} := by
      rw [Homeomorph.image_symm, ← psi_long, Set.preimage_image_eq _ psi.injective]
    have hcore : psi.symm '' {p : unitInterval × unitInterval | (p.2 : ℝ) = 1 / 2} =
        {q | (q.2 : ℝ) = 0} := by
      rw [Homeomorph.image_symm, ← psi_core, Set.preimage_image_eq _ psi.injective]
    refine ⟨b, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_,
      fun i hi j hj hij => ?_, ?_⟩
    · rw [hb i hi]
      exact (S.band_isEmbedding _).comp psi.symm.isEmbedding
    · rw [hb i hi, Set.image_comp, hcore, ← S.band_core ⟨i, hi⟩]
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.1, congrArg (S.band ⟨i, hi⟩) (Prod.ext rfl (Subtype.ext hq.symm))⟩
      · rintro ⟨t, rfl⟩
        exact ⟨(t, ⟨0, by norm_num, by norm_num⟩), rfl, rfl⟩
    · rw [hb i hi]
      ext x
      constructor
      · rintro ⟨⟨p, rfl⟩, hZ⟩
        refine ⟨p, ?_, rfl⟩
        have h : psi.symm p ∈ S.band ⟨i, hi⟩ ⁻¹' ⋃₀ D.circles := hZ
        rw [S.band_meet_circles] at h
        rcases h with h | h
        exacts [Or.inl (Set.Icc.coe_eq_zero.2 h), Or.inr (Set.Icc.coe_eq_one.2 h)]
      · rintro ⟨p, hp, rfl⟩
        refine ⟨⟨p, rfl⟩, ?_⟩
        have h : psi.symm p ∈ S.band ⟨i, hi⟩ ⁻¹' ⋃₀ D.circles := by
          rw [S.band_meet_circles]
          show (psi.symm p).1 = 0 ∨ (psi.symm p).1 = 1
          rcases hp with h | h
          exacts [Or.inl (Set.Icc.coe_eq_zero.1 h), Or.inr (Set.Icc.coe_eq_one.1 h)]
        exact h
    · rw [hb i hi]
      exact Disjoint.mono_left (range_comp_subset_range _ _) (S.band_misses_arcs ⟨i, hi⟩ j hj)
    · rw [hb i hi, hb j hj]
      exact Disjoint.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
        (S.band_disjoint (show (⟨i, hi⟩ : ↥(↑A' : Set (Fin D.index))) ≠ ⟨j, hj⟩ from
          fun h => hij (congrArg Subtype.val h)))
    · rw [S.circles_eq]
      congr 1
      · congr 1
        refine iUnion_coe_finset A' _ _ fun A => ?_
        rw [hb A.1 A.2, Set.image_comp, hshort, Set.image_iUnion]
      · refine iUnion_coe_finset A' _ _ fun A => ?_
        rw [hb A.1 A.2, Set.image_comp, hlong]

end Khovanov.ResolutionConfiguration
