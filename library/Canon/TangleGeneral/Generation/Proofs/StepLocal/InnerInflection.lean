import Canon.TangleGeneral.Generation.Proofs.StepLocal.InflectionPoints
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairUpTo

/-!
# The inner inflection along families of pair members up to trimming

A pair member up to trimming has one inflection between the middles of its outer intervals and
this inflection is at no middle of an interval.  It moves continuously, so along families of such
members the parameters at which it lies between two given middles form an open and closed set.

## Main results

* `TangleGeneral.Generation.IsPairUpTo.exists_inflection`: the inflection.
* `TangleGeneral.Generation.isClopen_hasInnerInflection`: it decides selections openly and closedly.
-/

open Set Filter Canon.Bordism HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Excision (regridMember trimLo trimHi timesInside)
open scoped Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K K' : Fin (k + 1) → ℕ}

/-- The middle of an interval of a member. -/
def intervalMiddle (μ : FamilyMember (k + 1) 1 K) (i : Fin (k + 1)) (j : Fin (K i + 1)) : ℝ :=
  (μ.lo i j + μ.hi i j) / 2

/-- The middles follow a family continuously. -/
theorem continuous_intervalMiddle {n : ℕ} {P : Type} [TopologicalSpace P]
    {v : P → FamilyMember (k + 1) 1 K} (hv : IsMemberFamily n v) (i : Fin (k + 1))
    (j : Fin (K i + 1)) : Continuous fun q ↦ intervalMiddle (v q) i j := by
  obtain ⟨F, rfl⟩ := hv
  exact ((F.grid.lo i j).continuous.add (F.grid.hi i j).continuous).div_const 2

variable {μ : FamilyMember (k + 1) 1 K}
  {u : Canon.Bordism.Ambient (k + 1) → Option (Fin (k + 1) → ℝ)}

/-- **The inflection of a pair member up to trimming:** one between the outer middles, at no
middle, and the member is bent there. -/
theorem IsPairUpTo.exists_inflection (h : IsPairUpTo μ u) (hlt : ∀ i j, μ.lo i j < μ.hi i j)
    (hlo : ∀ i, Monotone (μ.lo i)) (hhi : ∀ i, Monotone (μ.hi i)) :
    ∃ y₀ ∈ memberSlice μ, IsInflectionAt (memberSlice μ) y₀ ∧
      (∃ w ξ, IsBentAt (memberSlice μ) y₀ w ξ) ∧ (∀ i j, y₀ i ≠ intervalMiddle μ i j) ∧
      (∀ i, y₀ i ∈ Ioo (intervalMiddle μ i 0) (intervalMiddle μ i (Fin.last _))) ∧
      ∀ y ∈ memberSlice μ, IsInflectionAt (memberSlice μ) y →
        (∀ i, y i ∈ Ioo (intervalMiddle μ i 0) (intervalMiddle μ i (Fin.last _))) → y = y₀ := by
  obtain ⟨r, hr, hp⟩ := h
  have hr' : r ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hr.1, hr.2.le⟩
  set a := trimLo r μ.lo μ.hi with ha
  set b := trimHi r μ.lo μ.hi with hb
  have hab : ∀ i j, a i j < b i j := fun i j ↦ Excision.trimLo_lt_trimHi hr'.1 (hlt i j)
  have hmid : ∀ i j, a i j < intervalMiddle μ i j ∧ intervalMiddle μ i j < b i j := fun i j ↦ by
    have : (a i j + b i j) / 2 = intervalMiddle μ i j := by
      simp only [a, b, trimLo, trimHi, intervalMiddle]
      ring
    constructor <;> linarith [hab i j]
  have hin : ∀ y : Fin (k + 1) → ℝ,
      (∀ i, y i ∈ Ioo (intervalMiddle μ i 0) (intervalMiddle μ i (Fin.last _))) →
        ((0 : ℕ → ℝ), y) ∈ timesInside a b :=
    fun y hy i ↦ ⟨(hmid i 0).1.trans (hy i).1, (hy i).2.trans (hmid i _).2⟩
  obtain ⟨ξ, hbent, hone, -⟩ := IsPairMember.bent hp
  obtain ⟨c, D, γ, hγ, hS, -⟩ := hp
  have hgap : ∀ i, γ 0 i ∈ Ioo (b i (c i).castSucc) (a i (c i).succ) := fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact ⟨hγ.profile.above 0 hγ.zero_mem le_rfl, hγ.profile.below 0 hγ.zero_mem le_rfl⟩
    | cast i => exact hγ.cell 0 hγ.zero_mem i
  have hne : ∀ i j, γ 0 i ≠ intervalMiddle μ i j := fun i j ↦ by
    rcases le_or_gt j (c i).castSucc with hj | hj
    · exact ((hmid i j).2.trans_le
        ((Excision.monotone_trimHi hr' (hlo i) (hhi i) hj).trans (hgap i).1.le)).ne'
    · exact ((hgap i).2.le.trans (Excision.monotone_trimLo hr' (hlo i) (hhi i)
        (Fin.castSucc_lt_iff_succ_le.1 hj)) |>.trans_lt (hmid i j).1).ne
  have hbetween : ∀ i, γ 0 i ∈ Ioo (intervalMiddle μ i 0) (intervalMiddle μ i (Fin.last _)) :=
    fun i ↦ ⟨(hmid i 0).2.trans_le
      ((Excision.monotone_trimHi hr' (hlo i) (hhi i) (Fin.zero_le _)).trans (hgap i).1.le),
      ((hgap i).2.le.trans (Excision.monotone_trimLo hr' (hlo i) (hhi i) (Fin.le_last _))).trans_lt
        (hmid i _).1⟩
  have hy₀ : γ 0 ∈ memberSlice (regridMember a b μ) := hS ▸ mem_image_of_mem γ hγ.zero_mem
  have hi₀ : IsInflectionAt (memberSlice (regridMember a b μ)) (γ 0) :=
    hS ▸ hγ.isInflectionAt_zero
  have hnhds := eventually_mem_memberSlice_regrid (μ := μ) (hin _ hbetween)
  refine ⟨γ 0, hy₀.1, hi₀.congr_nhds hnhds, ⟨_, ξ, (hbent _ hy₀).congr_nhds hnhds⟩, hne,
    hbetween, fun y hy hi hyb ↦ ?_⟩
  exact hone y ⟨hy, hin y hyb⟩ _ hy₀
    (hi.congr_nhds (Eventually.of_forall fun _ hz ↦ hz.1)) hi₀

variable {P : Type} [TopologicalSpace P] {v : P → FamilyMember (k + 1) 1 K}
  {u' : P → Canon.Bordism.Ambient (k + 1) → Option (Fin (k + 1) → ℝ)}

/-- **Selections are decided openly and closedly:** along a family of curves without heights all
members of which are pair members up to trimming, the parameters with an inflection between two
given middles form an open and closed set. -/
theorem isClopen_hasInnerInflection (hv : IsMemberFamily 1 v)
    (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) (hpair : ∀ s, IsPairUpTo (v s) (u' s))
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    IsClopen {s | HasInnerInflection g (v s)} := by
  have hS := isFibrewiseSubmanifold_memberTimes hv h0
  have hI := fun s ↦ intervals_of_isMemberFamily hv s
  have hm := fun s i ↦ (fun j j' (hjj : j ≤ j') ↦ (by
    have := (hI s).2.1 i hjj
    have := (hI s).2.2 i hjj
    unfold intervalMiddle
    linarith : intervalMiddle (v s) i j ≤ intervalMiddle (v s) i j'))
  have hfst : ∀ (i : Fin (k + 1)), Continuous fun p : (Fin (k + 1) → ℝ) × P ↦ p.1 i :=
    fun i ↦ (continuous_apply i).comp continuous_fst
  have hsnd : ∀ i j, Continuous fun p : (Fin (k + 1) → ℝ) × P ↦ intervalMiddle (v p.2) i j :=
    fun i j ↦ (continuous_intervalMiddle hv i j).comp continuous_snd
  constructor
  · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs ↦ ?_)
    obtain ⟨y₀, hy₀, hi₀, ⟨w, ξ, hb⟩, hne, hbetween, -⟩ :=
      (hpair s).exists_inflection (hI s).1 (hI s).2.1 (hI s).2.2
    obtain ⟨i, hi⟩ : ∃ i, y₀ i < intervalMiddle (v s) i (g i 0) ∨
        intervalMiddle (v s) i (g i (Fin.last _)) < y₀ i := by
      by_contra! hall
      exact hs ⟨y₀, hy₀, hi₀, fun i ↦ ⟨lt_of_le_of_ne (hall i).1 (hne i _).symm,
        lt_of_le_of_ne (hall i).2 (hne i _)⟩⟩
    have hev : ∀ᶠ p in 𝓝 (y₀, s),
        (∀ j, p.1 j ∈ Ioo (intervalMiddle (v p.2) j 0) (intervalMiddle (v p.2) j (Fin.last _))) ∧
          (p.1 i < intervalMiddle (v p.2) i (g i 0) ∨
            intervalMiddle (v p.2) i (g i (Fin.last _)) < p.1 i) := by
      refine Eventually.and (eventually_all.2 fun j ↦ ?_) ?_
      · exact (((hsnd j 0).continuousAt.eventually_lt (hfst j).continuousAt (hbetween j).1).and
          ((hfst j).continuousAt.eventually_lt (hsnd j _).continuousAt (hbetween j).2))
      · rcases hi with h | h
        · exact ((hfst i).continuousAt.eventually_lt (hsnd i _).continuousAt h).mono fun _ ↦ Or.inl
        · exact ((hsnd i _).continuousAt.eventually_lt (hfst i).continuousAt h).mono fun _ ↦ Or.inr
    obtain ⟨U, hU, N, hN, hUN⟩ := mem_nhds_prod_iff.1 hev
    filter_upwards [eventually_exists_isInflectionAt hS (p := (y₀, s)) hy₀ hb hi₀ hU, hN]
      with q hq hqN
    obtain ⟨y, hyU, hyS, hyi⟩ := hq
    obtain ⟨hyb, hyn⟩ := hUN (mk_mem_prod hyU hqN)
    rintro ⟨y', hy', hyi', hy'b⟩
    obtain ⟨z₀, -, -, -, -, -, huniq⟩ :=
      (hpair q).exists_inflection (hI q).1 (hI q).2.1 (hI q).2.2
    have e : y' = y := (huniq y' hy' hyi' fun j ↦
      ⟨(hm q j 0 _ (Fin.zero_le _)).trans_lt (hy'b j).1,
        (hy'b j).2.trans_le (hm q j _ _ (Fin.le_last _))⟩).trans (huniq y hyS hyi hyb).symm
    subst e
    exact hyn.elim (fun h ↦ h.not_gt (hy'b i).1) fun h ↦ h.not_gt (hy'b i).2
  · refine isOpen_iff_mem_nhds.2 fun s ⟨y, hy, hyi, hyb⟩ ↦ ?_
    obtain ⟨y₀, -, -, ⟨w, ξ, hb⟩, -, -, huniq⟩ :=
      (hpair s).exists_inflection (hI s).1 (hI s).2.1 (hI s).2.2
    obtain rfl : y = y₀ := huniq y hy hyi fun j ↦
      ⟨(hm s j 0 _ (Fin.zero_le _)).trans_lt (hyb j).1,
        (hyb j).2.trans_le (hm s j _ _ (Fin.le_last _))⟩
    have hev : ∀ᶠ p in 𝓝 (y, s), ∀ j, p.1 j ∈
        Ioo (intervalMiddle (v p.2) j (g j 0)) (intervalMiddle (v p.2) j (g j (Fin.last _))) :=
      eventually_all.2 fun j ↦
        (((hsnd j (g j 0)).continuousAt (x := (y, s))).eventually_lt (hfst j).continuousAt
          (hyb j).1).and
          (((hfst j).continuousAt (x := (y, s))).eventually_lt
            (hsnd j (g j (Fin.last _))).continuousAt (hyb j).2)
    obtain ⟨U, hU, N, hN, hUN⟩ := mem_nhds_prod_iff.1 hev
    filter_upwards [eventually_exists_isInflectionAt hS (p := (y, s)) hy hb hyi hU, hN]
      with q hq hqN
    obtain ⟨y', hy'U, hy'S, hy'i⟩ := hq
    exact ⟨y', hy'S, hy'i, hUN (mk_mem_prod hy'U hqN)⟩

end TangleGeneral.Generation
