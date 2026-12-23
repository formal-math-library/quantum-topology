import Canon.Other.Proofs.Lemmas.Analysis.AxisSqueeze
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingFixedOutside
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapCup
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.Realisation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.BandNet

/-!
# A small cap lifted through the band of the holes

Below the band of the holes let a tangle from no points consist of a small cap between two
neighbouring legs and of the rest, which under that cap lies deep. A motion of the plane supported
over the cap lifts it and its two legs above the band. What is left is banded with two legs fewer,
and the upper tangle is stacked on a cup.

## Main results

* `Canon.BHMVPlanar.exists_capLift`
-/

noncomputable section

open Set Function Sum Real
open Canon.PlanarMatching (cupAt loopCount)
open Canon.Skein (IsPlanarTangle stripEnd)
open scoped ContDiff

namespace Canon.BHMVPlanar

/-- The segments over given positions between two levels. -/
def legSegments {k : ℕ} (x : Fin k → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc a b ∧ ∃ i, p.1 = x i}

lemma isPlanarTangle_legSegments {k : ℕ} {x : Fin k → ℝ} (hx : Injective x) {a b : ℝ}
    (hab : a < b) :
    IsPlanarTangle x x a b (legSegments x a b) (PlanarMatching.id k) 0 := by
  rw [show legSegments x a b = ⋃ i, Skein.graphPiece (fun _ => x i) a b by
    ext p; exact Skein.BoxAlgebra.mem_segments.symm]
  exact Skein.BoxAlgebra.isPlanarTangle_segments hx hab

variable {n : ℕ}

/-- A connected set over the cap with its two ends on a level, beside the straight lines of the
other positions, is the tangle of a cup. -/
lemma isPlanarTangle_cupBand {x : Fin (n + 2) → ℝ} (hx : StrictMono x) (k : Fin (n + 1))
    {a b : ℝ} (hab : a < b) {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hCc : IsConnected C)
    (hCx : ∀ p ∈ C, p.1 ∈ Icc (x k.castSucc) (x k.succ) ∧ a < p.2 ∧ p.2 ≤ b)
    (hC0 : (x k.castSucc, b) ∈ C) (hC1 : (x k.succ, b) ∈ C)
    (hCb : ∀ p ∈ C, p.2 = b → p.1 = x k.castSucc ∨ p.1 = x k.succ) :
    IsPlanarTangle (x ∘ PlanarMatching.skipEquiv k ∘ inr) x a b
      (legSegments (x ∘ PlanarMatching.skipEquiv k ∘ inr) a b ∪ C) (cupAt k) 0 := by
  have hk0 : PlanarMatching.skipEquiv k (inl 0) = k.castSucc := Fin.ext (by simp)
  have hk1 : PlanarMatching.skipEquiv k (inl 1) = k.succ := Fin.ext (by simp)
  have houter : ∀ j, x (PlanarMatching.skipEquiv k (inr j)) < x k.castSucc ∨
      x k.succ < x (PlanarMatching.skipEquiv k (inr j)) := fun j => by
    rcases lt_or_ge (j : ℕ) k with h | h
    · refine .inl (hx ?_)
      rw [Fin.lt_def]
      simp [h]
    · refine .inr (hx ?_)
      rw [Fin.lt_def]
      simp [not_lt.2 h]
      omega
  set seg : Fin n → Set (ℝ × ℝ) := fun j =>
    (fun t => (x (PlanarMatching.skipEquiv k (inr j)), t)) '' Icc a b with hseg
  have hsegd : ∀ j, Disjoint (seg j) C := fun j => Set.disjoint_left.2 fun p ⟨t, _, e⟩ hp => by
    obtain ⟨h1, h2⟩ := (hCx p hp).1
    rw [← e] at h1 h2
    rcases houter j with h | h <;> linarith
  have hsd : ∀ i j, i ≠ j → Disjoint (seg i) (seg j) := fun i j hij =>
    Set.disjoint_left.2 fun p ⟨t, _, e⟩ ⟨t', _, e'⟩ =>
      hij (inr_injective ((PlanarMatching.skipEquiv k).injective (hx.injective
        (congrArg Prod.fst (e.trans e'.symm) :))))
  let P : Fin n ⊕ (Fin 2 ⊕ Fin n) → Set (ℝ × ℝ) := Sum.elim seg (Sum.elim (fun _ => C) seg)
  let e : Fin n ⊕ (Fin 2 ⊕ Fin n) ≃ Fin n ⊕ Fin (n + 2) :=
    Equiv.sumCongr (Equiv.refl _) (PlanarMatching.skipEquiv k)
  have hpart : ∀ z, (cupAt k).partner (e z) =
      e (Sum.elim (fun j => inr (inr j))
          (Sum.elim (fun s => inr (inl s.rev)) fun j => inl j) z) := by
    rintro (j | s | j)
    · exact PlanarMatching.cupAt_partner_inl k j
    · exact PlanarMatching.cupAt_partner_inr k s
    · show (cupAt k).partner (inr (PlanarMatching.skipEquiv k (inr j))) = inl j
      rw [← PlanarMatching.cupAt_partner_inl k j, PlanarMatching.partner_partner]
  have hseg' : ∀ j, IsCompact (seg j) ∧ IsConnected (seg j) := fun j =>
    ⟨isCompact_Icc.image (by fun_prop), (isConnected_Icc hab.le).image _ (by fun_prop :
      Continuous fun t => (x (PlanarMatching.skipEquiv k (inr j)), t)).continuousOn⟩
  refine ⟨⟨fun z => P (e.symm z), fun i => i.elim0, ?_, fun z => ?_, fun i => i.elim0,
    fun z w h₁ h₂ => ?_, fun _ i => i.elim0, fun i => i.elim0⟩⟩
  · rw [iUnion_of_empty (fun i : Fin 0 => _), union_empty, e.symm.surjective.iUnion_comp
        fun z => P z]
    ext p
    simp only [P, seg, legSegments, mem_union, mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr,
      mem_image, mem_ofPred_eq, comp_apply]
    constructor
    · rintro (⟨ht, j, e⟩ | hp)
      · exact .inl ⟨j, p.2, ht, Prod.ext e.symm rfl⟩
      · exact .inr (.inl ⟨0, hp⟩)
    · rintro (⟨j, t, ht, rfl⟩ | ⟨-, hp⟩ | ⟨j, t, ht, rfl⟩)
      exacts [.inl ⟨ht, j, rfl⟩, .inr hp, .inl ⟨ht, j, rfl⟩]
  · obtain ⟨z, rfl⟩ := e.surjective z
    rw [hpart]
    simp only [Equiv.symm_apply_apply]
    rcases z with j | s | j
    · refine ⟨(hseg' j).1, (hseg' j).2, ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, rfl, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨ht, fun h => ?_⟩
      rcases h with h | h <;> simp only at h <;> subst h
      exacts [.inl rfl, .inr rfl]
    · refine ⟨hC, hCc, ?_, rfl, fun p hp => ⟨⟨(hCx p hp).2.1.le, (hCx p hp).2.2⟩, fun h => ?_⟩⟩
      · show (x (PlanarMatching.skipEquiv k (inl s)), b) ∈ C
        fin_cases s
        exacts [hk0.symm ▸ hC0, hk1.symm ▸ hC1]
      · have hb := h.resolve_left (hCx p hp).2.1.ne'
        have hends : ∀ t : Fin 2, p.1 = x (PlanarMatching.skipEquiv k (inl t)) → p = stripEnd
            (x ∘ PlanarMatching.skipEquiv k ∘ inr) x a b (e (inr (inl t))) := fun t h =>
                Prod.ext h hb
        rcases hCb p hp hb with hx0 | hx1
        · fin_cases s
          exacts [.inl (hends 0 (hk0.symm ▸ hx0)), .inr (hends 0 (hk0.symm ▸ hx0))]
        · fin_cases s
          exacts [.inr (hends 1 (hk1.symm ▸ hx1)), .inl (hends 1 (hk1.symm ▸ hx1))]
    · refine ⟨(hseg' j).1, (hseg' j).2, ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, rfl, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨ht, fun h => ?_⟩
      rcases h with h | h <;> simp only at h <;> subst h
      exacts [.inr rfl, .inl rfl]
  · obtain ⟨z, rfl⟩ := e.surjective z
    obtain ⟨w, rfl⟩ := e.surjective w
    rw [hpart] at h₂
    simp only [ne_eq, e.apply_eq_iff_eq] at h₁ h₂
    simp only [Equiv.symm_apply_apply]
    rcases z with i | s | i <;> rcases w with j | t | j <;>
      simp only [P, Sum.elim_inl, Sum.elim_inr] at h₁ h₂ ⊢
    · exact hsd i j fun h => h₁ (by rw [h])
    · exact hsegd i
    · exact hsd i j fun h => h₂ (by rw [h])
    · exact (hsegd j).symm
    · fin_cases s <;> fin_cases t <;> simp at h₁ h₂
    · exact (hsegd j).symm
    · exact hsd i j fun h => h₂ (by rw [h])
    · exact hsegd i
    · exact hsd i j fun h => h₁ (by rw [h])

/-- A map of the levels over a window of positions. -/
structure LiftData (l r A : ℝ) where
  /-- The change of levels. -/
  level : ℝ → ℝ
  /-- Its share. -/
  share : ℝ → ℝ
  contDiff_level : ContDiff ℝ ∞ level
  deriv_level : ∀ t, 0 < deriv level t
  level_fix : ∀ t ∉ Ioo A (103 / 100), level t = t
  contDiff_share : ContDiff ℝ ∞ share
  share_mem : ∀ t, share t ∈ Icc (0 : ℝ) 1
  share_zero : ∀ t ∉ Ioo l r, share t = 0

namespace LiftData

variable {l r A : ℝ} (Λ : LiftData l r A)

/-- The motion of a lift. -/
def motion : ℝ → ℝ × ℝ → ℝ × ℝ := squeezeSnd Λ.level Λ.share

lemma isEmbeddingFamily_motion : IsEmbeddingFamily Λ.motion :=
  isEmbeddingFamily_squeezeSnd Λ.contDiff_level Λ.deriv_level Λ.contDiff_share Λ.share_mem

lemma motion_eq (s : ℝ) (q : ℝ × ℝ) :
    Λ.motion s q = (q.1, q.2 + smoothTransition s * Λ.share q.1 * (Λ.level q.2 - q.2)) := rfl

/-- Points outside the window and points at levels beyond the moved ones stay. -/
lemma motion_fix (s : ℝ) {q : ℝ × ℝ} (h : q.1 ∉ Ioo l r ∨ q.2 ≤ A ∨ 103 / 100 ≤ q.2) :
    Λ.motion s q = q :=
  squeezeSnd_fix s (h.imp (Λ.share_zero _) fun h => Λ.level_fix _ fun hm =>
    h.elim (fun h => not_lt.2 h hm.1) fun h => not_lt.2 h hm.2)

/-- A moved point stays between the levels. -/
lemma motion_snd_mem (s : ℝ) {q : ℝ × ℝ} {c d : ℝ} (hc : c ≤ A) (hd : 103 / 100 ≤ d)
    (hq : q.2 ∈ Icc c d) : (Λ.motion s q).2 ∈ Icc c d := by
  have hm := (strictMono_of_deriv_pos Λ.deriv_level).monotone
  have h' : Λ.level q.2 ∈ Icc c d :=
    ⟨(Λ.level_fix c fun h => not_lt.2 hc h.1) ▸ hm hq.1,
      (Λ.level_fix d fun h => not_lt.2 hd h.2) ▸ hm hq.2⟩
  obtain ⟨s0, s1⟩ := Λ.share_mem q.1
  rw [motion_eq]
  exact (convex_Icc c d).add_smul_sub_mem hq h'
    ⟨mul_nonneg (smoothTransition.nonneg s) s0,
      mul_le_one₀ (smoothTransition.le_one s) s0 s1⟩

end LiftData

/-- **The lift.** The motion carries the small cap and its legs above the band. -/
theorem exists_capLift {x : Fin (n + 2) → ℝ} (hx : StrictMono x) (k : Fin (n + 1))
    {l r A A' lo hi : ℝ}
    (hl : l < x k.castSucc) (hr : x k.succ < r)
    (hout : ∀ j, x (PlanarMatching.skipEquiv k (inr j)) ∉ Ioo l r)
    (hA : A < A') (hA' : A' < -(103 / 100)) (hlo : lo < -(103 / 100)) (hhi : 103 / 100 < hi)
    {T₀ C₀ V : Set (ℝ × ℝ)} {D₀ : PlanarMatching 0 n} {Q : PlanarMatching (n + 2) 0} {c : ℕ}
    (hT₀ : IsPlanarTangle Fin.elim0 (x ∘ PlanarMatching.skipEquiv k ∘ inr) lo
        (-(103 / 100)) T₀ D₀ 0)
    (hT₀J : ∀ q ∈ T₀, q.1 ∈ Ioo l r → q.2 ≤ A)
    (hC : IsCompact C₀) (hCc : IsConnected C₀)
    (hCx : ∀ q ∈ C₀, q.1 ∈ Icc (x k.castSucc) (x k.succ) ∧ A' < q.2 ∧ q.2 ≤ -(103 / 100))
    (hC0 : (x k.castSucc, -(103 / 100)) ∈ C₀) (hC1 : (x k.succ, -(103 / 100)) ∈ C₀)
    (hV : IsPlanarTangle x Fin.elim0 (103 / 100) hi V Q c) :
    ∃ (Λ : LiftData l r A) (U' V' : Set (ℝ × ℝ)),
      IsPlanarTangle Fin.elim0 (x ∘ PlanarMatching.skipEquiv k ∘ inr) lo (-(101 / 100)) U' D₀ 0 ∧
      IsPlanarTangle (x ∘ PlanarMatching.skipEquiv k ∘ inr) Fin.elim0 (101 / 100) hi V'
        ((cupAt k).comp Q) (c + loopCount (cupAt k) Q) ∧
      Λ.motion 1 '' (T₀ ∪ C₀ ∪ V ∪ legSegments x (-(103 / 100)) (103 / 100)) =
        U' ∪ V' ∪ middleLegs (x ∘ PlanarMatching.skipEquiv k ∘ inr) := by
  set y := x ∘ PlanarMatching.skipEquiv k ∘ inr with hy
  have hyi : Injective y :=
    hx.injective.comp ((PlanarMatching.skipEquiv k).injective.comp inr_injective)
  have hxk : x k.castSucc < x k.succ := hx k.castSucc_lt_succ
  obtain ⟨τ, hτ, hτ', hτfix, hτA'⟩ := exists_increasing_fixed_outside (l := A) (r := 103 / 100) 0
    (fun _ => A') (fun _ => 1013 / 1000) (Fin.strictMono_iff_lt_succ.2 fun i => i.elim0)
    (Fin.strictMono_iff_lt_succ.2 fun i => i.elim0) (fun _ => ⟨hA, by linarith⟩)
    fun _ => ⟨by linarith, by norm_num⟩
  let σ : ℝ → ℝ := fun t =>
    smoothTransition ((t - l) / (x k.castSucc - l)) * smoothTransition ((r - t) / (r - x k.succ))
  have hσ0 : ∀ t ∉ Ioo l r, σ t = 0 := fun t ht => by
    rcases not_and_or.1 ht with h | h <;> simp only [not_lt] at h
    · refine mul_eq_zero_of_left (smoothTransition.zero_of_nonpos ?_) _
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · refine mul_eq_zero_of_right _ (smoothTransition.zero_of_nonpos ?_)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  let Λ : LiftData l r A :=
    { level := τ
      share := σ
      contDiff_level := hτ
      deriv_level := hτ'
      level_fix := hτfix
      contDiff_share := (smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _)).mul
          (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
      share_mem := fun t => ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
        mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
          (smoothTransition.le_one _)⟩
      share_zero := hσ0 }
  set Φ := Λ.motion 1 with hΦ
  have hτm := strictMono_of_deriv_pos hτ'
  have hmid : ∀ q : ℝ × ℝ, q.1 ∈ Icc (x k.castSucc) (x k.succ) → Φ q = (q.1, τ q.2) :=
      fun q hq => by
    have h1 : σ q.1 = 1 := by
      simp only [σ]
      rw [smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, mul_one]
      · rw [le_div_iff₀ (by linarith)]; linarith [hq.2]
      · rw [le_div_iff₀ (by linarith)]; linarith [hq.1]
    rw [hΦ, Λ.motion_eq, smoothTransition.one]
    simp [Λ, h1]
  set C₁ := C₀ ∪ (fun t => (x k.castSucc, t)) '' Icc (-(103 / 100)) (103 / 100) ∪
    (fun t => (x k.succ, t)) '' Icc (-(103 / 100)) (103 / 100) with hC₁
  have hC₁x : ∀ q ∈ C₁, q.1 ∈ Icc (x k.castSucc) (x k.succ) ∧ A' < q.2 ∧ q.2 ≤ 103 / 100 ∧
      (q.2 = 103 / 100 → q.1 = x k.castSucc ∨ q.1 = x k.succ) := by
    rintro q ((hq | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · obtain ⟨h1, h2, h3⟩ := hCx q hq
      exact ⟨h1, h2, by linarith, fun h => by linarith⟩
    · exact ⟨left_mem_Icc.2 hxk.le, by linarith [ht.1], ht.2, fun _ => .inl rfl⟩
    · exact ⟨right_mem_Icc.2 hxk.le, by linarith [ht.1], ht.2, fun _ => .inr rfl⟩
  have hΦc : Continuous Φ := (Λ.isEmbeddingFamily_motion.contDiff_member 1).continuous
  have hsegc : ∀ u : ℝ, IsCompact ((fun t => (u, t)) '' Icc (-(103 / 100) : ℝ) (103 / 100)) ∧
      IsConnected ((fun t => (u, t)) '' Icc (-(103 / 100) : ℝ) (103 / 100)) := fun u =>
    ⟨isCompact_Icc.image (by fun_prop), (isConnected_Icc (by norm_num)).image _
      (by fun_prop : Continuous fun t : ℝ => (u, t)).continuousOn⟩
  have hlast : ∀ q : ℝ × ℝ, q.1 ∈ Icc (x k.castSucc) (x k.succ) → q.2 = 103 / 100 → Φ q = q :=
    fun q _ e => Λ.motion_fix 1 (.inr (.inr e.ge))
  have hconn : IsConnected C₁ :=
    IsConnected.union ⟨(x k.succ, -(103 / 100)), .inl hC1, -(103 / 100),
        ⟨le_rfl, by norm_num⟩, rfl⟩
      (IsConnected.union ⟨(x k.castSucc, -(103 / 100)), hC0, -(103 / 100),
        ⟨le_rfl, by norm_num⟩, rfl⟩ hCc (hsegc _).2) (hsegc _).2
  have hband := isPlanarTangle_cupBand hx k (a := 101 / 100) (b := 103 / 100) (by norm_num)
    (C := Φ '' C₁) (((hC.union (hsegc _).1).union (hsegc _).1).image hΦc)
    (hconn.image Φ hΦc.continuousOn)
    (fun p ⟨q, hq, e⟩ => by
      obtain ⟨h1, h2, h3, -⟩ := hC₁x q hq
      rw [← e, hmid q h1]
      refine ⟨h1, ?_, ?_⟩
      · have := hτm h2
        have e' : τ A' = 1013 / 1000 := hτA' 0
        simp only
        linarith
      · rw [← hτfix (103 / 100) fun h => lt_irrefl _ h.2]
        exact hτm.monotone h3)
    ⟨(x k.castSucc, 103 / 100), .inl (.inr ⟨_, ⟨by norm_num, le_rfl⟩, rfl⟩),
      hlast _ (left_mem_Icc.2 hxk.le) rfl⟩
    ⟨(x k.succ, 103 / 100), .inr ⟨_, ⟨by norm_num, le_rfl⟩, rfl⟩,
      hlast _ (right_mem_Icc.2 hxk.le) rfl⟩
    fun p ⟨q, hq, e⟩ hp => by
      obtain ⟨h1, -, -, h4⟩ := hC₁x q hq
      rw [← e, hmid q h1] at hp ⊢
      exact h4 (hτm.injective (hp.trans (hτfix _ fun h => lt_irrefl _ h.2).symm))
  have hU := hT₀.stack hlo (by norm_num) hyi
    (isPlanarTangle_legSegments hyi (show -(103 / 100 : ℝ) < -(101 / 100) by norm_num))
  rw [PlanarMatching.comp_id, PlanarMatching.loopCount_id_right] at hU
  have hW := hband.stack (by norm_num) hhi hx.injective hV
  rw [zero_add] at hW
  refine ⟨Λ, _, _, hU, hW, ?_⟩
  have hfixT : Φ '' T₀ = T₀ := (image_congr fun q hq => Λ.motion_fix 1
    (or_iff_not_imp_left.2 fun h => .inl (hT₀J q hq (not_not.1 h)))).trans (image_id' _)
  have hfixV : Φ '' V = V := (image_congr fun q hq => Λ.motion_fix 1
    (.inr (.inr (hV.level_mem hq).1))).trans (image_id' _)
  have hfixL : Φ '' legSegments y (-(103 / 100)) (103 / 100) =
      legSegments y (-(103 / 100)) (103 / 100) :=
    (image_congr fun q hq => Λ.motion_fix 1 (.inl (by
      obtain ⟨-, j, hj⟩ := hq
      exact hj.symm ▸ hout j))).trans (image_id' _)
  have hsplit : legSegments x (-(103 / 100)) (103 / 100) =
      legSegments y (-(103 / 100)) (103 / 100) ∪
        (fun t => (x k.castSucc, t)) '' Icc (-(103 / 100)) (103 / 100) ∪
        (fun t => (x k.succ, t)) '' Icc (-(103 / 100)) (103 / 100) := by
    ext p
    constructor
    · rintro ⟨ht, i, hi⟩
      obtain ⟨z, rfl⟩ := (PlanarMatching.skipEquiv k).surjective i
      rcases z with s | j
      · fin_cases s
        · exact .inl (.inr ⟨_, ht, Prod.ext (hi.trans (congrArg x (Fin.ext (by simp)))).symm rfl⟩)
        · exact .inr ⟨_, ht, Prod.ext (hi.trans (congrArg x (Fin.ext (by simp)))).symm rfl⟩
      · exact .inl (.inl ⟨ht, j, hi⟩)
    · rintro ((⟨ht, j, hj⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
      exacts [⟨ht, _, hj⟩, ⟨ht, _, rfl⟩, ⟨ht, _, rfl⟩]
  have hcut : legSegments y (-(103 / 100)) (103 / 100) = legSegments y (-(103 / 100)) (-(101 / 100))
      ∪ middleLegs y ∪ legSegments y (101 / 100) (103 / 100) := by
    ext p
    simp only [legSegments, middleLegs, mem_union, mem_ofPred_eq, mem_Icc, abs_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, hi⟩
      rcases le_or_gt p.2 (-(101 / 100)) with h | h
      · exact .inl (.inl ⟨⟨h1, h⟩, hi⟩)
      rcases le_or_gt p.2 (101 / 100) with h' | h'
      · exact .inl (.inr ⟨hi, h.le, h'⟩)
      · exact .inr ⟨⟨h'.le, h2⟩, hi⟩
    · rintro ((⟨⟨h1, h2⟩, hi⟩ | ⟨hi, h1, h2⟩) | ⟨⟨h1, h2⟩, hi⟩) <;>
        exact ⟨⟨by linarith, by linarith⟩, hi⟩
  rw [hsplit, image_union, image_union, image_union, image_union, image_union, hfixT, hfixV,
    hfixL, hcut]
  simp only [hC₁, image_union]
  ac_rfl

end Canon.BHMVPlanar

end
