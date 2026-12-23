import Canon.TangleGeneral.Continuous.Proofs.OpenCondition
import Canon.TangleGeneral.Generation.Proofs.Pair.BirthPiece
import Canon.TangleGeneral.Generation.Proofs.StepLocal.BirthPieces
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairBoxes

/-!
# Pair members up to trimming

A member with values is a pair member up to trimming when trimmed by some factor above one half
and below one it is a pair member.  Pair members are such members, trimming keeps them, and in
selected intervals such a member of a marked family is one again or has only extrema.

## Main definitions

* `TangleGeneral.Generation.IsPairValued μ u`, `IsPairUpTo μ u`.
* `TangleGeneral.Generation.HasInnerInflection g μ`: decides selections.

## Main results

* `TangleGeneral.Generation.IsPairValued.trim`, `IsPairUpTo.trim`: trimming keeps them.
* `TangleGeneral.Generation.IsPairUpTo.isPairValued_trim`: halving makes pair members.
* `TangleGeneral.Generation.IsPairUpTo.select`: selected intervals.
* `TangleGeneral.Generation.IsPairValued.isBentMember`: pair members are bent members.
-/

open Set Filter Canon.Bordism HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Excision (CutModel regridMember trimLo trimHi timesInside)
open TangleGeneral.Labels (regridLabels)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K K' : Fin (k + 1) → ℕ} {μ : FamilyMember (k + 1) 1 K}
  {u : Canon.Bordism.Ambient (k + 1) → Option (Fin (k + 1) → ℝ)}

/-- A member with values is a pair member. -/
def IsPairValued (μ : FamilyMember (k + 1) 1 K)
    (u : Canon.Bordism.Ambient (k + 1) → Option (Fin (k + 1) → ℝ)) : Prop :=
  IsPairMember μ.lo μ.hi (memberSlice μ) fun y ↦ (u (0, y)).getD 0

/-- A member with values is a pair member once trimmed by some factor in `(1/2, 1)`. -/
def IsPairUpTo (μ : FamilyMember (k + 1) 1 K)
    (u : Canon.Bordism.Ambient (k + 1) → Option (Fin (k + 1) → ℝ)) : Prop :=
  ∃ r ∈ Ioo (1 / 2 : ℝ) 1,
    IsPairValued (regridMember (trimLo r μ.lo μ.hi) (trimHi r μ.lo μ.hi) μ) u

/-- A member has an inflection between the middles of the outer selected intervals. -/
def HasInnerInflection (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (μ : FamilyMember (k + 1) 1 K) : Prop :=
  ∃ y ∈ memberSlice μ, IsInflectionAt (memberSlice μ) y ∧
    ∀ i, y i ∈ Ioo ((μ.lo i (g i 0) + μ.hi i (g i 0)) / 2)
      ((μ.lo i (g i (Fin.last _)) + μ.hi i (g i (Fin.last _))) / 2)

/-- Only the values at the points matter. -/
theorem IsPairValued.congr {u' : Canon.Bordism.Ambient (k + 1) → Option (Fin (k + 1) → ℝ)}
    (h : IsPairValued μ u) (he : ∀ y ∈ memberSlice μ, u (0, y) = u' (0, y)) : IsPairValued μ u' :=
  IsPairMember.congr h fun y hy ↦ congrArg (Option.getD · 0) (he y hy)

/-- Only the values at the points matter up to trimming. -/
theorem IsPairUpTo.congr {u' : Canon.Bordism.Ambient (k + 1) → Option (Fin (k + 1) → ℝ)}
    (h : IsPairUpTo μ u) (he : ∀ y ∈ memberSlice μ, u (0, y) = u' (0, y)) : IsPairUpTo μ u' :=
  h.imp fun _ hr ↦ ⟨hr.1, hr.2.congr fun y hy ↦ he y hy.1⟩

/-- The intervals of a member of a family are ordered. -/
theorem intervals_of_isMemberFamily {n : ℕ} {P : Type} [TopologicalSpace P]
    {v : P → FamilyMember (k + 1) 1 K} (hv : IsMemberFamily n v) (s : P) :
    (∀ i j, (v s).lo i j < (v s).hi i j) ∧ (∀ i, Monotone ((v s).lo i)) ∧
      ∀ i, Monotone ((v s).hi i) := by
  obtain ⟨F, rfl⟩ := hv
  exact ⟨fun i j ↦ F.grid.lo_lt_hi i j s, fun i ↦ F.grid.monotone_lo i s,
    fun i ↦ F.grid.monotone_hi i s⟩

/-- **A birth makes the height injective** on a pair member. -/
theorem IsPairMember.injOn_height_of_birth {a b : ∀ i, Fin (K i + 1) → ℝ}
    {S : Set (Fin (k + 1) → ℝ)} {w : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ}
    (h : IsPairMember a b S w) {y : Fin (k + 1) → ℝ} (hy : y ∈ S) (hi : IsInflectionAt S y)
    (hl : IsLevelAt 1 S y) : InjOn (fun z ↦ z (Fin.last k)) S := by
  obtain ⟨c, D, γ, hγ, rfl, -⟩ := h
  obtain ⟨v, hv, rfl⟩ := hy
  obtain rfl := hγ.eq_zero_of_isInflectionAt hv hi
  obtain ⟨hp, hd, hA⟩ := hγ.translate hγ.zero_mem
  obtain ⟨d, hd0, -, e₂, -, -⟩ := hγ.slope_data hp hd hA hγ.zero_mem (by simp)
  have hl₁ := (hl _ hp (by simp) hd hA).1
  rw [e₂] at hl₁
  have hz := (mul_eq_zero.1 hl₁).resolve_left (div_ne_zero hd0 (abs_ne_zero.2 hd0))
  rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ he
  rw [(hγ.profile.strictMonoOn_of_deriv_eq_zero hγ.isOpen hγ.ordConnected hγ.zero_mem hz).injOn
    hu hu' he]

variable (hlt : ∀ i j, μ.lo i j < μ.hi i j) (hlo : ∀ i, Monotone (μ.lo i))
  (hhi : ∀ i, Monotone (μ.hi i))
include hlt hlo hhi

/-- **Trimming keeps pair members.** -/
theorem IsPairValued.trim (h : IsPairValued μ u) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsPairValued (regridMember (trimLo r μ.lo μ.hi) (trimHi r μ.lo μ.hi) μ) u := by
  exact IsPairMember.narrower h (fun i j ↦ Excision.trimLo_lt_trimHi hr.1 (hlt i j))
    (fun i ↦ Excision.monotone_trimLo hr (hlo i) (hhi i))
    (fun i ↦ Excision.monotone_trimHi hr (hlo i) (hhi i))
    (fun i j ↦ Excision.le_trimLo hr.2 (hlt i j).le)
    (fun i j ↦ Excision.trimHi_le hr.2 (hlt i j).le)

omit hlo hhi in
/-- Trimming in two steps is trimming by the product. -/
theorem regridMember_trim_trim {r r' : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hr' : r' ∈ Ioc (0 : ℝ) 1) :
    regridMember (trimLo r' (trimLo r μ.lo μ.hi) (trimHi r μ.lo μ.hi))
        (trimHi r' (trimLo r μ.lo μ.hi) (trimHi r μ.lo μ.hi))
        (regridMember (trimLo r μ.lo μ.hi) (trimHi r μ.lo μ.hi) μ) =
      regridMember (trimLo (r * r') μ.lo μ.hi) (trimHi (r * r') μ.lo μ.hi) μ := by
  rw [Excision.trimLo_trimLo, Excision.trimHi_trimHi]
  refine FamilyMember.ext rfl rfl (funext fun β ↦ ?_)
  have hsub : timesInside (trimLo (r * r') μ.lo μ.hi) (trimHi (r * r') μ.lo μ.hi) ⊆
      timesInside (trimLo r μ.lo μ.hi) (trimHi r μ.lo μ.hi) := fun e he i ↦ by
    have hle : r * r' ≤ r := mul_le_of_le_one_right hr.1.le hr'.2
    refine ⟨lt_of_le_of_lt ?_ (he i).1, (he i).2.trans_le ?_⟩
    · unfold trimLo
      nlinarith [hlt i 0]
    · unfold trimHi
      nlinarith [hlt i (Fin.last _)]
  change μ.part β ∩ timesInside _ _ ∩ timesInside _ _ = μ.part β ∩ timesInside _ _
  rw [inter_assoc, inter_eq_right.2 hsub]

/-- Pair members are pair members up to trimming. -/
theorem IsPairValued.isPairUpTo (h : IsPairValued μ u) : IsPairUpTo μ u :=
  ⟨3 / 4, by norm_num, h.trim hlt hlo hhi (by norm_num)⟩

/-- **Trimming keeps pair members up to trimming.** -/
theorem IsPairUpTo.trim (h : IsPairUpTo μ u) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsPairUpTo (regridMember (trimLo r μ.lo μ.hi) (trimHi r μ.lo μ.hi) μ) u := by
  obtain ⟨r₁, hr₁, h⟩ := h
  -- a factor after which the member trimmed by `r` is trimmed by at most `r₁`
  obtain ⟨r₂, hr₂, hle⟩ : ∃ r₂ ∈ Ioo (1 / 2 : ℝ) 1, r * r₂ ≤ r₁ := by
    rcases le_or_gt r r₁ with hle | hlt₁
    · exact ⟨3 / 4, by norm_num, by nlinarith [hr.1, hr₁.1]⟩
    · have hpos : 0 < r₁ := lt_trans (by norm_num) hr₁.1
      refine ⟨r₁ / r, ⟨hr₁.1.trans_le ?_, (div_lt_one hr.1).2 hlt₁⟩, ?_⟩
      · rw [le_div_iff₀ hr.1]
        nlinarith [hr.2]
      · rw [mul_div_cancel₀ _ hr.1.ne']
  have hr₂' : r₂ ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hr₂.1, hr₂.2.le⟩
  have hr₁' : r₁ ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hr₁.1, hr₁.2.le⟩
  have hq : r * r₂ / r₁ ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (mul_pos hr.1 hr₂'.1) hr₁'.1, (div_le_one hr₁'.1).2 hle⟩
  refine ⟨r₂, hr₂, ?_⟩
  change IsPairValued (regridMember (trimLo r₂ (trimLo r μ.lo μ.hi) (trimHi r μ.lo μ.hi))
    (trimHi r₂ (trimLo r μ.lo μ.hi) (trimHi r μ.lo μ.hi))
    (regridMember (trimLo r μ.lo μ.hi) (trimHi r μ.lo μ.hi) μ)) u
  rw [regridMember_trim_trim hlt hr hr₂']
  have := h.trim (fun i j ↦ Excision.trimLo_lt_trimHi hr₁'.1 (hlt i j))
    (fun i ↦ Excision.monotone_trimLo hr₁' (hlo i) (hhi i))
    (fun i ↦ Excision.monotone_trimHi hr₁' (hlo i) (hhi i)) hq
  change IsPairValued (regridMember (trimLo _ (trimLo r₁ μ.lo μ.hi) (trimHi r₁ μ.lo μ.hi))
    (trimHi _ (trimLo r₁ μ.lo μ.hi) (trimHi r₁ μ.lo μ.hi))
    (regridMember (trimLo r₁ μ.lo μ.hi) (trimHi r₁ μ.lo μ.hi) μ)) u at this
  rw [regridMember_trim_trim hlt hr₁' hq, mul_div_cancel₀ _ hr₁'.1.ne'] at this
  exact this

/-- **A pair member up to trimming is a pair member once trimmed by one half or less.** -/
theorem IsPairUpTo.isPairValued_trim (h : IsPairUpTo μ u) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    IsPairValued (regridMember (trimLo r μ.lo μ.hi) (trimHi r μ.lo μ.hi) μ) u := by
  obtain ⟨r₁, hr₁, h⟩ := h
  have hr₁' : r₁ ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hr₁.1, hr₁.2.le⟩
  have hq : r / r₁ ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos hr.1 hr₁'.1, (div_le_one hr₁'.1).2 (hr.2.trans hr₁.1.le)⟩
  have h' := h.trim (fun i j ↦ Excision.trimLo_lt_trimHi hr₁'.1 (hlt i j))
    (fun i ↦ Excision.monotone_trimLo hr₁' (hlo i) (hhi i))
    (fun i ↦ Excision.monotone_trimHi hr₁' (hlo i) (hhi i)) hq
  change IsPairValued (regridMember (trimLo _ (trimLo r₁ μ.lo μ.hi) (trimHi r₁ μ.lo μ.hi))
    (trimHi _ (trimLo r₁ μ.lo μ.hi) (trimHi r₁ μ.lo μ.hi))
    (regridMember (trimLo r₁ μ.lo μ.hi) (trimHi r₁ μ.lo μ.hi) μ)) u at h'
  rwa [regridMember_trim_trim hlt hr₁' hq, mul_div_cancel₀ _ hr₁'.1.ne'] at h'

omit hlt hlo hhi

/-- Trimming changes no value at a point of the trimmed member. -/
theorem markValue_trim {X : Type} [TopologicalSpace X] {π : C(X, Plane k 1)}
    {a : TangMember (markProj π (Fin (k + 1) → ℝ)) K} {r : ℝ} {y : Fin (k + 1) → ℝ}
    (hy : y ∈ memberSlice
      (regridMember (trimLo r a.base.lo a.base.hi) (trimHi r a.base.lo a.base.hi) a.base)) :
    markValue a (0, y) = markValue
      (regridLabels (trimLo r a.base.lo a.base.hi) (trimHi r a.base.lo a.base.hi) a) (0, y) :=
  congrArg (Option.map _) (Labels.label_regridLabels_of_mem a hy.2).symm

section Family

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k 1)} {P : Type} [TopologicalSpace P]
  {G : MarkCondition k 1 (Fin (k + 1) → ℝ)}
  {v : P → TangMember (markProj π (Fin (k + 1) → ℝ)) K}

/-- **A pair member up to trimming in selected intervals** is one again or has only extrema, as
it has an inner inflection or not. -/
theorem IsPairUpTo.select (hv : IsMarkedFamily G v) {s : P}
    (h : IsPairUpTo (v s).base (markValue (v s))) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    HasInnerInflection g (v s).base ∧ IsPairUpTo ((markedCutModel G π).select g (v s)).base
        (markValue ((markedCutModel G π).select g (v s))) ∨
      ¬ HasInnerInflection g (v s).base ∧
        IsMarkedAt (extremaCondition k) ((markedCutModel G π).select g (v s)) := by
  have hM : (markedCutModel G π).IsFamily v := isFamily_markedCutModel_iff.2 hv
  have hf : IsMemberFamily 1 fun q ↦ (v q).base := (markedCutModel G π).isMemberFamily hM
  obtain ⟨hlt, hlo, hhi⟩ := intervals_of_isMemberFamily hf s
  obtain ⟨r, hr, hp⟩ := h
  have hr' : r ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hr.1, hr.2.le⟩
  set a := trimLo r (v s).base.lo (v s).base.hi with ha
  set b := trimHi r (v s).base.lo (v s).base.hi with hb
  have hab : ∀ i j, a i j < b i j := fun i j ↦ Excision.trimLo_lt_trimHi hr'.1 (hlt i j)
  have hmid : ∀ i j, (a i j + b i j) / 2 = ((v s).base.lo i j + (v s).base.hi i j) / 2 :=
    fun i j ↦ by simp only [a, b, trimLo, trimHi]; ring
  -- near a point of the trimmed box the member is the trimmed one
  have hin_ab : ∀ y : Fin (k + 1) → ℝ, (∀ i, y i ∈ Ioo (((v s).base.lo i (g i 0) +
      (v s).base.hi i (g i 0)) / 2) (((v s).base.lo i (g i (Fin.last _)) +
        (v s).base.hi i (g i (Fin.last _))) / 2)) → ((0 : ℕ → ℝ), y) ∈ timesInside a b := by
    intro y hy i
    have h₁ : a i 0 ≤ a i (g i 0) := Excision.monotone_trimLo hr' (hlo i) (hhi i) (Fin.zero_le _)
    have h₂ : b i (g i (Fin.last _)) ≤ b i (Fin.last _) :=
      Excision.monotone_trimHi hr' (hlo i) (hhi i) (Fin.le_last _)
    refine ⟨?_, ?_⟩
    · linarith [(hy i).1, hmid i (g i 0), hab i (g i 0)]
    · linarith [(hy i).2, hmid i (g i (Fin.last _)), hab i (g i (Fin.last _))]
  have hinner : HasInnerInflection g (v s).base ↔ ∃ y ∈ memberSlice (regridMember a b (v s).base),
      IsInflectionAt (memberSlice (regridMember a b (v s).base)) y ∧
        ∀ i, y i ∈ Ioo ((a i (g i 0) + b i (g i 0)) / 2)
          ((a i (g i (Fin.last _)) + b i (g i (Fin.last _))) / 2) := by
    simp only [hmid]
    exact ⟨fun ⟨y, hy, hi, hb⟩ ↦ ⟨y, ⟨hy, hin_ab y hb⟩,
        hi.congr_nhds (Eventually.of_forall fun _ hz ↦ hz.1), hb⟩,
      fun ⟨y, hy, hi, hb⟩ ↦ ⟨y, hy.1,
        hi.congr_nhds (eventually_mem_memberSlice_regrid (hin_ab y hb)), hb⟩⟩
  rw [hinner]
  rcases IsPairMember.select g hab (fun i ↦ Excision.monotone_trimLo hr' (hlo i) (hhi i))
    (fun i ↦ Excision.monotone_trimHi hr' (hlo i) (hhi i)) hp with ⟨hi, hp'⟩ | ⟨hi, hp'⟩
  · refine Or.inl ⟨hi, r, hr, ?_⟩
    have hsub : ∀ y : Fin (k + 1) → ℝ, (∀ i, y i ∈ Ioo (a i (g i 0)) (b i (g i (Fin.last _)))) →
        ((0 : ℕ → ℝ), y) ∈ timesInside (fun i j ↦ (v s).base.lo i (g i j))
          (fun i j ↦ (v s).base.hi i (g i j)) := fun y hy i ↦
      ⟨(Excision.le_trimLo hr'.2 (hlt i _).le).trans_lt (hy i).1,
        (hy i).2.trans_le (Excision.trimHi_le hr'.2 (hlt i _).le)⟩
    have hset : memberSlice (regridMember (fun i j ↦ a i (g i j)) (fun i j ↦ b i (g i j))
        (regridMember (fun i j ↦ (v s).base.lo i (g i j)) (fun i j ↦ (v s).base.hi i (g i j))
          (v s).base)) =
        memberSlice (regridMember a b (v s).base) ∩
          {y | ∀ i, y i ∈ Ioo (a i (g i 0)) (b i (g i (Fin.last _)))} := by
      ext y
      refine ⟨fun hy ↦ ⟨⟨hy.1.1, fun i ↦ ⟨?_, ?_⟩⟩, hy.2⟩,
        fun hy ↦ ⟨⟨hy.1.1, hsub y hy.2⟩, hy.2⟩⟩
      · exact (Excision.monotone_trimLo hr' (hlo i) (hhi i) (Fin.zero_le _)).trans_lt (hy.2 i).1
      · exact (hy.2 i).2.trans_le (Excision.monotone_trimHi hr' (hlo i) (hhi i) (Fin.le_last _))
    change IsPairMember (fun i j ↦ a i (g i j)) (fun i j ↦ b i (g i j))
      (memberSlice (regridMember (fun i j ↦ a i (g i j)) (fun i j ↦ b i (g i j))
        (regridMember (fun i j ↦ (v s).base.lo i (g i j)) (fun i j ↦ (v s).base.hi i (g i j))
          (v s).base))) fun y ↦ (markValue ((markedCutModel G π).select g (v s)) (0, y)).getD 0
    rw [hset]
    refine hp'.congr fun y hy ↦ congrArg (Option.getD · 0) ?_
    change _ = ((regridLabels (fun i j ↦ (v s).base.lo i (g i j))
      (fun i j ↦ (v s).base.hi i (g i j)) (v s)).label (0, y)).map _
    rw [Labels.label_regridLabels_of_mem _ (hsub y hy.2)]
    rfl
  · refine Or.inr ⟨fun ⟨y, hy, hy', hb⟩ ↦ hi y hy hy' hb, fun e z hz ↦ ?_⟩
    change (regridLabels (fun i j ↦ (v s).base.lo i (g i j)) (fun i j ↦ (v s).base.hi i (g i j))
      (v s)).label e = some z at hz
    by_cases he : e ∈ timesInside (fun i j ↦ (v s).base.lo i (g i j))
        (fun i j ↦ (v s).base.hi i (g i j))
    swap
    · exact absurd ((Labels.label_regridLabels_of_notMem _ he).symm.trans hz)
        (Option.some_ne_none z).symm
    rw [Labels.label_regridLabels_of_mem _ he] at hz
    have he₀ : e.1 = 0 := hv.isTangFamily.fst_eq_zero s e (hv.isTangFamily.mem_union hz)
    have heM : e ∈ (v s).base.part 0 :=
      union_eq_part_zero (v s).base ▸ hv.isTangFamily.mem_union hz
    have key : ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = e.2 → deriv c 0 ≠ 0 →
        (∀ᶠ t in 𝓝 0, c t ∈ {y | ((e.1, y) : Canon.Bordism.Ambient (k + 1)) ∈
          (regridMember (fun i j ↦ (v s).base.lo i (g i j)) (fun i j ↦ (v s).base.hi i (g i j))
            (v s).base).union}) → heightDeriv c 1 ≠ 0 := by
      intro c hc h0 hd hA h1
      have hA' : ∀ᶠ t in 𝓝 0, ((0 : ℕ → ℝ), c t) ∈ (v s).base.part 0 := hA.mono fun t ht ↦ by
        rw [mem_ofPred_eq, he₀, Labels.union_regridMember, union_eq_part_zero] at ht
        exact ht.1
      have hh : IsHorizontalIn (v s).base e :=
        (isHorizontalIn_iff hf (fun q y hy ↦ hv.isTangFamily.fst_eq_zero q y
          (mem_iUnion.2 ⟨0, hy⟩)) heM hc h0 hd hA').2 h1
      have hin : ∀ i, e.2 i ∈ Ioo (a i (g i 0)) (b i (g i (Fin.last _))) := fun i ↦ by
        have h₀ := hh.notMem_interval (v := fun q ↦ (v q).base) hf i (g i 0)
        have h₁ := hh.notMem_interval (v := fun q ↦ (v q).base) hf i (g i (Fin.last _))
        exact ⟨(Excision.trimLo_lt_trimHi hr'.1 (hlt i _)).trans_le
            (Excision.trimHi_le hr'.2 (hlt i _).le) |>.trans
              (not_le.1 fun h ↦ h₀ ⟨(he i).1.le, h⟩),
          (not_le.1 fun h ↦ h₁ ⟨h, (he i).2.le⟩).trans ((Excision.le_trimLo hr'.2
            (hlt i _).le).trans_lt (Excision.trimLo_lt_trimHi hr'.1 (hlt i _)))⟩
      have hmem : ∀ᶠ t in 𝓝 0, c t ∈ memberSlice (regridMember a b (v s).base) := by
        have hin' : ((0 : ℕ → ℝ), c 0) ∈ timesInside a b := fun i ↦ by
          rw [h0]
          exact ⟨(Excision.monotone_trimLo hr' (hlo i) (hhi i) (Fin.zero_le _)).trans_lt (hin i).1,
            (hin i).2.trans_le (Excision.monotone_trimHi hr' (hlo i) (hhi i) (Fin.le_last _))⟩
        filter_upwards [hA', (continuousAt_const.prodMk hc.continuousAt).eventually
          ((Excision.isOpen_timesInside a b).mem_nhds hin')] with t h₁ h₂
        exact ⟨h₁, h₂⟩
      refine hp' e.2 (h0 ▸ hmem.self_of_nhds) hin c hc h0 hd hmem ?_
      rwa [heightDeriv, iteratedDeriv_one] at h1
    exact ⟨fun c hc h0 hd hA ↦ Or.inl (key c hc h0 hd hA),
      fun c hc h0 hd hA ↦ Or.inl (key c hc h0 hd hA)⟩

/-- **Pair members of marked families are bent members.** -/
theorem IsPairValued.isBentMember (hv : IsMarkedFamily G v) {s : P}
    (h : IsPairValued (v s).base (markValue (v s))) : IsBentMember (v s) := by
  obtain ⟨ξ, hbent, hinf, hlev⟩ := IsPairMember.bent h
  refine ⟨ξ, fun y hy ↦ ?_, fun y hy y' hy' ↦ hinf y hy.1 y' hy'.1 hy.2 hy'.2,
    fun ε hε y hy y' hy' ↦ hlev ε hε y hy.1 y' hy'.1 hy.2 hy'.2, fun y hy hyi hyl ↦ ?_⟩
  swap
  · exact IsPairMember.injOn_height_of_birth h hy hyi hyl
  have hy' : ((0 : ℕ → ℝ), y) ∈ (v s).base.union := (union_eq_part_zero (v s).base).symm ▸ hy
  obtain ⟨z, hz, -⟩ := hv.exists_good hy'
  refine ⟨z, hz, ?_⟩
  have := hbent y hy
  rwa [show (markValue (v s) (0, y)).getD 0 = z.1.1.2 by simp [markValue, hz]] at this

end Family

end TangleGeneral.Generation
