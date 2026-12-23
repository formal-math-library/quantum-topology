import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Slide
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SubTangle
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RowNet

/-!
# Small caps of a net moved through the band of the holes

In a net over a clear row let a matching, below or above, have a cap between two neighbours with
clear positions between them. The net is isotopic to the banded one in which that cap has passed
the band of the holes: two legs fewer, and the matching on the other side composed with the cup.

## Main results

* `Canon.BHMVPlanar.exists_banded_lift`, `Canon.BHMVPlanar.exists_banded_lower`
-/

noncomputable section

open Set Function Sum Real
open Canon.PlanarMatching (cupAt capAt loopCount rowMap)
open Canon.Skein (IsPlanarTangle stripEnd)
open Canon.Skein.Encircling (capCurve capSet capDepth planarLift)
open Canon.Skein.LineKink (framed)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g n : ℕ}

lemma isOpen_isClearAt (g : ℕ) : IsOpen {t | IsClearAt g t} := by
  simp only [IsClearAt, Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_lt continuous_const continuous_id).inter ((isOpen_lt continuous_id
    continuous_const).inter (isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const (continuous_id.sub continuous_const).abs))

lemma skipEquiv_inr_outside {x : Fin (n + 2) → ℝ} (hx : StrictMono x) (k : Fin (n + 1))
    (j : Fin n) :
    x (PlanarMatching.skipEquiv k (inr j)) < x k.castSucc ∨
      x k.succ < x (PlanarMatching.skipEquiv k (inr j)) := by
  rcases lt_or_ge (j : ℕ) k with h | h
  · refine .inl (hx ?_)
    rw [Fin.lt_def]
    simp [h]
  · refine .inr (hx ?_)
    rw [Fin.lt_def]
    simp [not_lt.2 h]
    omega

/-- An interval round the gap of two neighbours with clear positions, clear and free of others. -/
lemma exists_gapWindow {x : Fin (n + 2) → ℝ} (hx : StrictMono x) (k : Fin (n + 1))
    (hgap : ∀ t ∈ Icc (x k.castSucc) (x k.succ), IsClearAt g t) :
    ∃ l r, l < x k.castSucc ∧ x k.succ < r ∧
      (∀ j, x (PlanarMatching.skipEquiv k (inr j)) ∉ Ioo l r) ∧
      ∀ t ∈ Ioo l r, IsClearAt g t := by
  set S : Set ℝ := {t | IsClearAt g t} \
    range fun j => x (PlanarMatching.skipEquiv k (inr j)) with hS
  have hSo : IsOpen S := (isOpen_isClearAt g).sdiff (finite_range _).isClosed
  have hgap' : Icc (x k.castSucc) (x k.succ) ⊆ S := fun t ht => ⟨hgap t ht, by
    rintro ⟨j, e⟩
    simp only at e
    rcases skipEquiv_inr_outside hx k j with h | h <;> linarith [ht.1, ht.2]⟩
  have hk := (hx k.castSucc_lt_succ).le
  obtain ⟨δ, hδ, hδS⟩ := Metric.isOpen_iff.1 hSo _ (hgap' (left_mem_Icc.2 hk))
  obtain ⟨δ', hδ', hδ'S⟩ := Metric.isOpen_iff.1 hSo _ (hgap' (right_mem_Icc.2 hk))
  have hsub : Ioo (x k.castSucc - δ) (x k.succ + δ') ⊆ S := fun t ht => by
    rcases lt_or_ge t (x k.castSucc) with h1 | h1
    · exact hδS (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1])
    rcases lt_or_ge (x k.succ) t with h2 | h2
    · exact hδ'S (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2])
    exact hgap' ⟨h1, h2⟩
  exact ⟨_, _, by linarith, by linarith, fun j hj => (hsub hj).2 ⟨j, rfl⟩, fun t ht => (hsub ht).1⟩

/-- The motion of a lift over a clear window moves only clear points, within the levels of the
region. -/
lemma LiftData.moves_clear {l r A : ℝ} (Λ : LiftData l r A)
    (hlr : ∀ t ∈ Ioo l r, IsClearAt g t) (hA : -(3 / 2) ≤ A) (s : ℝ) {p : ℝ × ℝ}
    (hp : |p.2| ≤ 3 / 2) :
    Λ.motion s p = p ∨ IsClearAt g p.1 ∧ (Λ.motion s p).1 = p.1 ∧ |(Λ.motion s p).2| ≤ 3 / 2 := by
  by_cases h : p.1 ∈ Ioo l r
  · exact .inr ⟨hlr _ h, rfl,
      abs_le.2 (Λ.motion_snd_mem s hA (by norm_num) (abs_le.1 hp))⟩
  · exact .inl (Λ.motion_fix s (.inl h))

/-- In a tangle below whose matching has a cap between two neighbours, that cap is lifted. -/
lemma exists_lifted {h : ℝ → ℝ} (hh : IsCapLevel (n + 2) h) {x : Fin (n + 2) → ℝ}
    (hx : StrictMono x) (k : Fin (n + 1))
    (hgap : ∀ t ∈ Icc (x k.castSucc) (x k.succ), IsClearAt g t)
    {D : PlanarMatching 0 (n + 2)} {D₀ : PlanarMatching 0 n} (hD : D = D₀.comp (cupAt k))
    {hi : ℝ} (hhi : 103 / 100 < hi) {V : Set (ℝ × ℝ)} {Q : PlanarMatching (n + 2) 0}
    (hV : IsPlanarTangle x Fin.elim0 (103 / 100) hi V Q 0) :
    ∃ (l r A : ℝ) (Λ : LiftData l r A) (U' V' : Set (ℝ × ℝ)) (lo : ℝ),
      (∀ t ∈ Ioo l r, IsClearAt g t) ∧ -(3 / 2) ≤ A ∧
      IsPlanarTangle Fin.elim0 (x ∘ PlanarMatching.skipEquiv k ∘ inr) lo (-(101 / 100)) U' D₀ 0 ∧
      IsPlanarTangle (x ∘ PlanarMatching.skipEquiv k ∘ inr) Fin.elim0 (101 / 100) hi V'
        ((cupAt k).comp Q) (loopCount (cupAt k) Q) ∧
      Λ.motion 1 '' (capsBelow h x D ∪ V ∪ legSegments x (-(103 / 100)) (103 / 100)) =
        U' ∪ V' ∪ middleLegs (x ∘ PlanarMatching.skipEquiv k ∘ inr) := by
  obtain ⟨l, r, hl, hr, hout, hlr⟩ := exists_gapWindow hx k hgap
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm := hh.strictMono
  have hlev : h (-12) < h (-9) ∧ h (-9) < -(103 / 100) ∧ -(3 / 2) ≤ h (-12) :=
    ⟨hm (by norm_num), hh.at_neg_one ▸ hm (by norm_num),
      hh.at_bottom ▸ hm.monotone (by push_cast; linarith)⟩
  have hT := isPlanarTangle_capsBelow hh.continuous hm hx D
  rw [hh.at_neg_one] at hT
  have hk0 : PlanarMatching.skipEquiv k (inl 0) = k.castSucc := Fin.ext (by simp)
  have hk1 : PlanarMatching.skipEquiv k (inl 1) = k.succ := Fin.ext (by simp)
  have hpair : ∀ e : Fin 2, rowMap D (PlanarMatching.skipEquiv k (inl e)) =
      PlanarMatching.skipEquiv k (inl e.rev) := fun e => by
    apply inr_injective (α := Fin 0)
    rw [← PlanarMatching.partner_inr_eq, hD, PlanarMatching.comp_cupAt_partner_pair]
  have hrest : ∀ j, rowMap D (PlanarMatching.skipEquiv k (inr j)) =
      PlanarMatching.skipEquiv k (inr (rowMap D₀ j)) := fun j => by
    apply inr_injective (α := Fin 0)
    rw [← PlanarMatching.partner_inr_eq, hD]
    have := PlanarMatching.comp_cupAt_partner_map D₀ k (inr j)
    simpa [PlanarMatching.partner_inr_eq] using this
  have h0 : ∀ s : Fin 2, PlanarMatching.skipEquiv (0 : Fin 1) (inl s) = s := fun s =>
    Fin.ext (by simp)
  obtain ⟨T₁, T₂, hT12, hdis, hT₁, hT₂⟩ := hT.split (Equiv.equivOfIsEmpty (Fin 0 ⊕ Fin 0) (Fin 0))
    (PlanarMatching.skipEquiv k) (D₁ := cupAt (0 : Fin 1)) (D₂ := D₀)
    (fun z => by
      rcases z with i | s
      · exact i.elim0
      · have e := PlanarMatching.cupAt_partner_inr (0 : Fin 1) s
        rw [h0, h0] at e
        rw [e]
        simpa [PlanarMatching.partner_inr_eq] using hpair s)
    (fun z => by
      rcases z with i | j
      · exact i.elim0
      · simpa [PlanarMatching.partner_inr_eq] using hrest j)
  -- the pieces of the two tangles
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, h p.2)
  set piece : Fin (n + 2) → Set (ℝ × ℝ) :=
    fun i => F '' (capCurve x (-1) i (rowMap D i) '' Icc (1 / 6) (1 - 1 / 6)) with hpiece
  have hcaps : capsBelow h x D = ⋃ i, piece i := by simp only [capsBelow, capSet, image_iUnion]; rfl
  have hFc : Continuous F := continuous_fst.prodMk (hh.continuous.comp continuous_snd)
  have hpc : ∀ i, IsCompact (piece i) ∧ IsConnected (piece i) ∧
      (x i, -(103 / 100)) ∈ piece i := fun i =>
    ⟨(isCompact_Icc.image (Skein.Encircling.contDiff_capCurve _ _ _ _).continuous).image hFc,
      ((isConnected_Icc (by norm_num)).image _ (Skein.Encircling.contDiff_capCurve _ _ _
        _).continuous.continuousOn).image _ hFc.continuousOn,
      _, ⟨1 / 6, ⟨le_rfl, by norm_num⟩, rfl⟩, by
        rw [(Skein.Encircling.capCurve_cut x (-1) i _ (by norm_num)).1]
        simp [F, hh.at_neg_one]⟩
  have hcpt : ∀ {p q : ℕ} {u : Fin p → ℝ} {u' : Fin q → ℝ} {a b : ℝ} {T : Set (ℝ × ℝ)}
      {P : PlanarMatching p q}, IsPlanarTangle u u' a b T P 0 → IsCompact T := fun h => by
    obtain ⟨K, O, rfl, hK, hO, -⟩ := h.exists_pieces
    exact (isCompact_iUnion fun z => (hK z).1).union (isCompact_iUnion fun i => (hO i).1)
  have hside : ∀ i, (x i, -(103 / 100)) ∈ T₁ → piece i ⊆ T₁ := fun i hi =>
    (isPreconnected_iff_subset_of_disjoint_closed.1 (hpc i).2.1.isPreconnected _ _
      (hcpt hT₁).isClosed (hcpt hT₂).isClosed
      (hT12 ▸ hcaps ▸ subset_iUnion piece i) (by rw [hdis.inter_eq, inter_empty])).resolve_right
      fun h' => hdis.notMem_of_mem_left hi (h' (hpc i).2.2)
  have hside' : ∀ i, (x i, -(103 / 100)) ∈ T₂ → piece i ⊆ T₂ := fun i hi =>
    (isPreconnected_iff_subset_of_disjoint_closed.1 (hpc i).2.1.isPreconnected _ _
      (hcpt hT₁).isClosed (hcpt hT₂).isClosed
      (hT12 ▸ hcaps ▸ subset_iUnion piece i) (by rw [hdis.inter_eq, inter_empty])).resolve_left
      fun h' => hdis.notMem_of_mem_left (h' (hpc i).2.2) hi
  have hin1 : ∀ e : Fin 2, piece (PlanarMatching.skipEquiv k (inl e)) ⊆ T₁ := fun e =>
    hside _ (hT₁.end_mem (inr e))
  have hin2 : ∀ j, piece (PlanarMatching.skipEquiv k (inr j)) ⊆ T₂ := fun j =>
    hside' _ (hT₂.end_mem (inr j))
  have hT₁eq : T₁ = piece k.castSucc := by
    refine subset_antisymm (fun p hp => ?_) (hk0 ▸ hin1 0)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcaps ▸ hT12.symm.subset (.inl hp) : p ∈ ⋃ i, piece i)
    obtain ⟨z, rfl⟩ := (PlanarMatching.skipEquiv k).surjective i
    rcases z with e | j
    · fin_cases e
      · exact hk0 ▸ hi
      · have e : piece (PlanarMatching.skipEquiv k (inl 1)) = piece k.castSucc := by
          simp only [piece]
          rw [hpair, show (Fin.rev (1 : Fin 2)) = 0 from rfl, hk0, hk1,
            ← (Skein.Encircling.image_capCurve_rowMap hx (by norm_num : (-1 : ℝ) ≠ 0) D (1 / 6)
              k.castSucc).1]
          congr 2
          rw [← hk0, hpair, show (Fin.rev (0 : Fin 2)) = 1 from rfl, hk0, hk1]
          congr 1
          rw [← hk1, hpair, show (Fin.rev (1 : Fin 2)) = 0 from rfl, hk0]
        exact e ▸ hi
    · exact absurd (hin2 j hi) (hdis.notMem_of_mem_left hp)
  have hrow0 : rowMap D k.castSucc = k.succ := by
    rw [← hk0, hpair, show (Fin.rev (0 : Fin 2)) = 1 from rfl, hk1]
  have hC₀ : ∀ q ∈ piece k.castSucc,
      q.1 ∈ Icc (x k.castSucc) (x k.succ) ∧ h (-9) < q.2 ∧ q.2 ≤ -(103 / 100) := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨X, H, e, hX, hH, hle, -⟩ := capCurve_depth_cases x (i := k.castSucc)
      (k := rowMap D k.castSucc) (t := t) ⟨ht.1, by linarith [ht.2]⟩
    rw [e]
    rw [hrow0, uIcc_of_le (hx k.castSucc_lt_succ).le] at hX
    have hd : capDepth k.castSucc (rowMap D k.castSucc) = 5 := by
      rw [hrow0, capDepth]; simp
    exact ⟨hX, hm (by linarith), (hh.level_mem hH).2⟩
  have hT₀J : ∀ q ∈ T₂, q.1 ∈ Ioo l r → q.2 ≤ h (-12) := by
    intro q hq hJ
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcaps ▸ hT12.symm.subset (.inr hq) : q ∈ ⋃ i, piece i)
    obtain ⟨z, rfl⟩ := (PlanarMatching.skipEquiv k).surjective i
    rcases z with e | j
    · exact absurd hq (hdis.notMem_of_mem_left (hin1 e hi))
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hi
    obtain ⟨X, H, e, ⟨hX₁, hX₂⟩, hH, -, hc⟩ := capCurve_depth_cases x
      (i := PlanarMatching.skipEquiv k (inr j))
      (k := rowMap D (PlanarMatching.skipEquiv k (inr j))) (t := t) ⟨ht.1, by linarith [ht.2]⟩
    rw [e] at hJ ⊢
    rw [hrest] at hX₁ hX₂ hc
    rcases hc with hc | hc | hc
    · exact absurd (hc ▸ hJ) (hout j)
    · exact absurd (hc ▸ hJ) (hout _)
    refine hm.monotone ?_
    -- the cap passes over the whole gap
    set j' := rowMap D₀ j
    have hd : (15 : ℝ) ≤ capDepth (PlanarMatching.skipEquiv k (inr j))
        (PlanarMatching.skipEquiv k (inr j')) := by
      have hlo : ∀ u : Fin n, x (PlanarMatching.skipEquiv k (inr u)) < r →
          x (PlanarMatching.skipEquiv k (inr u)) ≤ l ∧ (u : ℕ) < k := fun u hu => by
        have hul : x (PlanarMatching.skipEquiv k (inr u)) ≤ l :=
          not_lt.1 fun h => hout u ⟨h, hu⟩
        refine ⟨hul, not_le.1 fun hku => ?_⟩
        have : x k.succ < x (PlanarMatching.skipEquiv k (inr u)) := hx (by
          rw [Fin.lt_def]
          simp [not_lt.2 hku]
          omega)
        linarith [hx k.castSucc_lt_succ]
      have hhi : ∀ u : Fin n, r ≤ x (PlanarMatching.skipEquiv k (inr u)) → (k : ℕ) ≤ u :=
        fun u hu => not_lt.1 fun h => by
          have : x (PlanarMatching.skipEquiv k (inr u)) < x k.castSucc := hx (by
            rw [Fin.lt_def]; simp [h])
          linarith [hx k.castSucc_lt_succ]
      rw [hrest] at e
      rcases le_total (x (PlanarMatching.skipEquiv k (inr j)))
        (x (PlanarMatching.skipEquiv k (inr j'))) with ho | ho
      · rw [min_eq_left ho] at hX₁
        rw [max_eq_right ho] at hX₂
        have h₁ := (hlo j (by linarith [hJ.2])).2
        have h₂ : (k : ℕ) ≤ j' := not_lt.1 fun h => by
          have : x (PlanarMatching.skipEquiv k (inr j')) < x k.castSucc := hx (by
            rw [Fin.lt_def]; simp [h])
          exact hout j' ⟨by linarith [hJ.1], by linarith [hx k.castSucc_lt_succ]⟩
        rw [capDepth]
        have : ((PlanarMatching.skipEquiv k (inr j) : Fin (n + 2)) : ℝ) + 3 ≤
            (PlanarMatching.skipEquiv k (inr j') : Fin (n + 2)) := by
          have : (PlanarMatching.skipEquiv k (inr j) : ℕ) + 3 ≤
              PlanarMatching.skipEquiv k (inr j') := by simp [h₁, not_lt.2 h₂]; omega
          exact_mod_cast this
        nlinarith [abs_sub_comm ((PlanarMatching.skipEquiv k (inr j) : Fin (n + 2)) : ℝ)
          (PlanarMatching.skipEquiv k (inr j') : Fin (n + 2)), le_abs_self
          (((PlanarMatching.skipEquiv k (inr j') : Fin (n + 2)) : ℝ) -
            (PlanarMatching.skipEquiv k (inr j) : Fin (n + 2)))]
      · rw [min_eq_right ho] at hX₁
        rw [max_eq_left ho] at hX₂
        have h₁ := (hlo j' (by linarith [hJ.2])).2
        have h₂ : (k : ℕ) ≤ j := not_lt.1 fun h => by
          have : x (PlanarMatching.skipEquiv k (inr j)) < x k.castSucc := hx (by
            rw [Fin.lt_def]; simp [h])
          exact hout j ⟨by linarith [hJ.1], by linarith [hx k.castSucc_lt_succ]⟩
        rw [capDepth]
        have : ((PlanarMatching.skipEquiv k (inr j') : Fin (n + 2)) : ℝ) + 3 ≤
            (PlanarMatching.skipEquiv k (inr j) : Fin (n + 2)) := by
          have : (PlanarMatching.skipEquiv k (inr j') : ℕ) + 3 ≤
              PlanarMatching.skipEquiv k (inr j) := by simp [h₁, not_lt.2 h₂]; omega
          exact_mod_cast this
        nlinarith [le_abs_self (((PlanarMatching.skipEquiv k (inr j) : Fin (n + 2)) : ℝ) -
            (PlanarMatching.skipEquiv k (inr j') : Fin (n + 2)))]
    linarith
  have hlo : h (-(5 * ((n + 2 : ℕ) : ℝ) + 4)) < -(103 / 100) :=
    hh.at_neg_one ▸ hm (by push_cast; linarith)
  have hT₂' : IsPlanarTangle Fin.elim0 (x ∘ PlanarMatching.skipEquiv k ∘ inr)
      (h (-(5 * ((n + 2 : ℕ) : ℝ) + 4))) (-(103 / 100)) T₂ D₀ 0 := by
    have e : (Fin.elim0 : Fin 0 → ℝ) ∘
        (Equiv.equivOfIsEmpty (Fin 0 ⊕ Fin 0) (Fin 0)) ∘ inr = Fin.elim0 :=
      funext fun i => i.elim0
    rwa [e] at hT₂
  obtain ⟨Λ, U', V', hU', hV', himg⟩ := exists_capLift hx k hl hr hout hlev.1 hlev.2.1 hlo hhi
    hT₂' hT₀J (hpc k.castSucc).1 (hpc k.castSucc).2.1 hC₀ (hpc k.castSucc).2.2
    (by
      have := (hT₁.end_mem (inr (1 : Fin 2)))
      rw [hT₁eq] at this
      simpa [stripEnd, hk1] using this) hV
  rw [zero_add] at hV'
  refine ⟨l, r, _, Λ, U', V', _, hlr, hlev.2.2, hU', hV', ?_⟩
  rw [hT12, hT₁eq, union_comm (piece _) T₂]
  exact himg

variable {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}

/-- The points of a squashed net lie in the levels of the region. -/
lemma abs_snd_le_of_mem_squashed {x : Fin n → ℝ} (hc : ∀ r, IsClearAt g (x r))
    {D E : PlanarMatching 0 n} {q : ℝ × ℝ}
    (hq : q ∈ capsBelow (lowLevel n) x D ∪ axisMirror '' capsBelow (highLevel n) x E ∪
      legSegments x (-(103 / 100)) (103 / 100)) :
    0 < q.1 ∧ q.1 < 3 * g + 6 / 5 ∧ |q.2| ≤ 3 / 2 ∧ (IsClearAt g q.1 ∨ 1 < |q.2|) := by
  rcases hq with (hq | ⟨p, hp, rfl⟩) | ⟨ht, i, hi⟩
  · obtain ⟨h₁, h₂, h₃⟩ := capsBelow_bounds (isCapLevel_lowLevel n) hc hq
    exact ⟨h₁, h₂, abs_le.2 ⟨h₃.1.le, by linarith [h₃.2]⟩,
      .inr (lt_abs.2 (.inr (by linarith [h₃.2])))⟩
  · obtain ⟨h₁, h₂, h₃⟩ := capsBelow_bounds (isCapLevel_highLevel n) hc hp
    exact ⟨h₁, h₂, by simp only [axisMirror, abs_neg]; exact abs_le.2 ⟨h₃.1.le, by linarith [h₃.2]⟩,
      .inr (by simp only [axisMirror, abs_neg]; exact lt_abs.2 (.inr (by linarith [h₃.2])))⟩
  · refine ⟨hi ▸ (hc i).1, hi ▸ (hc i).2.1, abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      .inl (hi ▸ hc i)⟩

/-- A motion of a squashed net that moves only clear points gives an isotopic banded net. -/
lemma exists_banded_of_motion {x : Fin (n + 2) → ℝ} (hc : ∀ r, IsClearAt g (x r))
    {D E : PlanarMatching 0 (n + 2)}
    (hL : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift (rowNet x D E))
    {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hΦ : IsEmbeddingFamily Φ)
    (hmove : ∀ s (p : ℝ × ℝ), |p.2| ≤ 3 / 2 →
      Φ s p = p ∨ IsClearAt g p.1 ∧ (Φ s p).1 = p.1 ∧ |(Φ s p).2| ≤ 3 / 2)
    {y : Fin n → ℝ} {P : PlanarMatching 0 n} {Q : PlanarMatching n 0} {c c' : ℕ}
    {U V : Set (ℝ × ℝ)} {lo hi : ℝ} (hU : IsPlanarTangle Fin.elim0 y lo (-(101 / 100)) U P c)
    (hV : IsPlanarTangle y Fin.elim0 (101 / 100) hi V Q c')
    (himg : Φ 1 '' (capsBelow (lowLevel (n + 2)) x D ∪
        axisMirror '' capsBelow (highLevel (n + 2)) x E ∪
        legSegments x (-(103 / 100)) (103 / 100)) = U ∪ V ∪ middleLegs y) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      IsBandedNet y P Q c c' L' := by
  obtain ⟨L₁, hiso₁, hs₁⟩ := exists_squashed hc (ξ := id) contDiff_id (fun t => by simp)
    (fun r t ht => by rw [id_eq, uIcc_self, mem_singleton_iff] at ht; exact ht ▸ hc r) hL
  simp only [id_eq, Prod.mk.eta, image_id'] at hs₁
  have hbd : ∀ p, p ∈ capsBelow (lowLevel (n + 2)) x D ∪
      axisMirror '' capsBelow (highLevel (n + 2)) x E ∪
        legSegments x (-(103 / 100)) (103 / 100) → ∀ s,
      0 < (Φ s p).1 ∧ (Φ s p).1 < 3 * g + 6 / 5 ∧ |(Φ s p).2| ≤ 3 / 2 ∧
        (IsClearAt g (Φ s p).1 ∨ 1 < |(Φ s p).2|) := fun p hp s => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := abs_snd_le_of_mem_squashed hc hp
    rcases hmove s p h₃ with e | ⟨hcl, e, hy⟩
    · rw [e]; exact ⟨h₁, h₂, h₃, h₄⟩
    · rw [e]; exact ⟨h₁, h₂, hy, .inl hcl⟩
  obtain ⟨L', hiso, hs⟩ := exists_moved_flat hs₁ hΦ fun s p hp =>
    let h := hbd p hp s
    mem_planarRegion_of_clear ⟨h.1, h.2.1⟩ h.2.2.1 h.2.2.2
  rw [himg] at hs
  refine ⟨L', Relation.EqvGen.trans _ _ _ hiso₁ hiso, U, V, lo, hi, hU, hV, fun q hq => ?_, hs⟩
  obtain ⟨p, hp, rfl⟩ := himg.symm.subset (show q ∈ U ∪ V ∪ middleLegs y from .inl hq)
  obtain ⟨h₁, h₂, h₃, -⟩ := hbd p hp 1
  exact ⟨h₁, h₂, h₃.trans_lt (by norm_num)⟩

/-- **A cap below is lifted.** -/
theorem exists_banded_lift {x : Fin (n + 2) → ℝ} (hx : StrictMono x)
    (hc : ∀ r, IsClearAt g (x r)) (k : Fin (n + 1))
    (hgap : ∀ t ∈ Icc (x k.castSucc) (x k.succ), IsClearAt g t)
    {D₀ : PlanarMatching 0 n} {E : PlanarMatching 0 (n + 2)}
    (hL : (inSpace L).support =
      framed (𝓡 3) (slabMap id) '' planarLift (rowNet x (D₀.comp (cupAt k)) E)) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      IsBandedNet (x ∘ PlanarMatching.skipEquiv k ∘ inr) D₀ ((cupAt k).comp E.reflect) 0
        (loopCount (cupAt k) E.reflect) L' := by
  have hh := isCapLevel_highLevel (n + 2)
  have hV := IsPlanarTangle.axisMirror (isPlanarTangle_capsBelow hh.continuous hh.strictMono hx E)
  rw [hh.at_neg_one, neg_neg] at hV
  obtain ⟨l, r, A, Λ, U', V', lo, hlr, hA, hU', hV', himg⟩ := exists_lifted
    (isCapLevel_lowLevel (n + 2)) hx k hgap (D₀ := D₀) rfl
    (lt_neg.2 (hh.at_neg_one ▸ hh.strictMono
        (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])))
    hV
  exact exists_banded_of_motion hc hL Λ.isEmbeddingFamily_motion
    (fun s p hp => Λ.moves_clear hlr hA s hp) hU' hV' himg

/-- **A cap above is lowered.** -/
theorem exists_banded_lower {x : Fin (n + 2) → ℝ} (hx : StrictMono x)
    (hc : ∀ r, IsClearAt g (x r)) (k : Fin (n + 1))
    (hgap : ∀ t ∈ Icc (x k.castSucc) (x k.succ), IsClearAt g t)
    {D : PlanarMatching 0 (n + 2)} {E₀ : PlanarMatching 0 n}
    (hL : (inSpace L).support =
      framed (𝓡 3) (slabMap id) '' planarLift (rowNet x D (E₀.comp (cupAt k)))) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      IsBandedNet (x ∘ PlanarMatching.skipEquiv k ∘ inr) (D.comp (capAt k)) E₀.reflect
        (loopCount D (capAt k)) 0 L' := by
  have hl := isCapLevel_lowLevel (n + 2)
  have hV := IsPlanarTangle.axisMirror (isPlanarTangle_capsBelow hl.continuous hl.strictMono hx D)
  rw [hl.at_neg_one, neg_neg] at hV
  obtain ⟨l, r, A, Λ, U', V', lo, hlr, hA, hU', hV', himg⟩ := exists_lifted
    (isCapLevel_highLevel (n + 2)) hx k hgap (D₀ := E₀) rfl
    (lt_neg.2 (hl.at_neg_one ▸ hl.strictMono
        (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])))
    hV
  set τ : ℝ → ℝ := fun t => -Λ.level (-t) with hτ
  have hτd : ∀ t, deriv τ t = deriv Λ.level (-t) := fun t => by
    have h := (((Λ.contDiff_level.differentiable (by simp)) (-t)).hasDerivAt.comp t
      (hasDerivAt_neg t)).fun_neg
    simp only [mul_neg, mul_one, neg_neg] at h
    exact h.deriv
  set Φ := squeezeSnd τ Λ.share
  have hΦ : IsEmbeddingFamily Φ := isEmbeddingFamily_squeezeSnd
    (Λ.contDiff_level.comp contDiff_neg).neg (fun t => hτd t ▸ Λ.deriv_level _)
    Λ.contDiff_share Λ.share_mem
  have hconj : ∀ s p, Φ s p = axisMirror (Λ.motion s (axisMirror p)) := fun s p => by
    refine Prod.ext rfl ?_
    simp only [Φ, τ, axisMirror, LiftData.motion_eq, squeezeSnd, squeezeFst, Prod.swap, neg_add]
    ring
  have hV'' := IsPlanarTangle.axisMirror hV'
  have hU'' := IsPlanarTangle.axisMirror hU'
  have e₁ : ((cupAt k).comp D.reflect).reflect = D.comp (capAt k) := by
    rw [PlanarMatching.reflect_comp, PlanarMatching.reflect_reflect, cupAt,
      PlanarMatching.reflect_reflect]
  have e₂ : loopCount (cupAt k) D.reflect = loopCount D (capAt k) := by
    rw [cupAt, ← PlanarMatching.loopCount_reflect, PlanarMatching.reflect_reflect,
      PlanarMatching.reflect_reflect]
  rw [e₁, e₂] at hV''
  rw [neg_neg] at hU''
  refine exists_banded_of_motion hc hL hΦ (fun s p hp => ?_) hV'' hU'' ?_
  · rw [hconj]
    rcases Λ.moves_clear hlr hA s (p := axisMirror p) (by simpa [axisMirror] using hp) with
      h | ⟨h₁, h₂, h₃⟩
    · exact .inl (by rw [h, axisMirror_axisMirror])
    · exact .inr ⟨h₁, h₂, by simpa [axisMirror] using h₃⟩
  · rw [show Φ 1 = axisMirror ∘ Λ.motion 1 ∘ axisMirror from funext fun p => hconj 1 p,
      image_comp, image_comp]
    have hseg : ∀ {m : ℕ} (u : Fin m → ℝ) (b : ℝ),
        axisMirror '' legSegments u (-b) b = legSegments u (-b) b := fun u b => by
      ext q
      constructor
      · rintro ⟨p, ⟨⟨h₁, h₂⟩, hi⟩, rfl⟩
        exact ⟨⟨neg_le_neg h₂, neg_le.1 h₁⟩, hi⟩
      · rintro ⟨⟨h₁, h₂⟩, hi⟩
        exact ⟨axisMirror q, ⟨⟨neg_le_neg h₂, neg_le.1 h₁⟩, hi⟩, axisMirror_axisMirror q⟩
    have hmid : axisMirror '' middleLegs (x ∘ PlanarMatching.skipEquiv k ∘ inr) =
        middleLegs (x ∘ PlanarMatching.skipEquiv k ∘ inr) := by
      ext q
      constructor
      · rintro ⟨p, ⟨hi, h⟩, rfl⟩
        exact ⟨hi, by simpa [axisMirror] using h⟩
      · rintro ⟨hi, h⟩
        exact ⟨axisMirror q, ⟨hi, by simpa [axisMirror] using h⟩, axisMirror_axisMirror q⟩
    have hswap : ∀ A B : Set (ℝ × ℝ), axisMirror '' (A ∪ axisMirror '' B ∪
        legSegments x (-(103 / 100)) (103 / 100)) = B ∪ axisMirror '' A ∪
        legSegments x (-(103 / 100)) (103 / 100) := fun A B => by
      rw [image_union, image_union, hseg, ← image_comp,
        show axisMirror ∘ axisMirror = id from funext axisMirror_axisMirror, image_id,
        union_comm (axisMirror '' A)]
    rw [hswap, himg, image_union, image_union, hmid, union_comm (axisMirror '' U')]

end Canon.BHMVPlanar

end
