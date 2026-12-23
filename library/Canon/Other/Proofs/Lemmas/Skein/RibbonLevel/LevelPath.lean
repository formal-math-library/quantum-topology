import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Layered

/-!
# The word of a path of levels

A path of levels is cut so finely that on each piece it stays close to one level. The composite
of the small moves of the pieces is a word from the ends at the start to those at the end, and its
class up to isotopy of diagrams does not depend on the cutting: it is additive along the interval,
invariant under reparametrisation and homotopy, and trivial if the order and the framings stay
away from change.
-/

noncomputable section

open Set Real

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w w'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}

section Close

variable {o a b c : Level ι} {i j : ι}

/-- A level is close to itself. -/
theorem IsLevel.isClose_self (h : IsLevel o) : IsClose o o := by
  intro i
  refine ⟨by simp [h.2 i], fun j hj => ?_⟩
  have hne : (o i).1 - (o j).1 ≠ 0 := sub_ne_zero.2 fun he => hj (h.1 he).symm
  simp [hne]

/-- Near a level two points have moved against each other by less than half their distance
there. -/
theorem IsClose.norm_sub_sub_lt (ha : IsClose o a) (hij : i ≠ j) :
    ‖((a i).1 - (a j).1) - ((o i).1 - (o j).1)‖ < ‖(o i).1 - (o j).1‖ / 2 := by
  have h := norm_sub_le ((a i).1 - (o i).1) ((a j).1 - (o j).1)
  have hi := (ha i).2 j hij.symm
  have hj := (ha j).2 i hij
  rw [norm_sub_rev (o j).1] at hj
  rw [sub_sub_sub_comm]
  linarith

/-- What is close to a level is a level. -/
theorem IsClose.isLevel (hc : IsClose o c) : IsLevel c := by
  refine ⟨fun i j hij => ?_, fun i hi => ?_⟩
  · by_contra hne
    have h := hc.norm_sub_sub_lt hne
    replace hij : (c i).1 = (c j).1 := hij
    rw [hij, sub_self, zero_sub, norm_neg] at h
    linarith [norm_nonneg ((o i).1 - (o j).1)]
  · have h := (hc i).1
    rw [hi, zero_sub, norm_neg] at h
    linarith [norm_nonneg (o i).2]

/-- The levels close to a given one form an open set. -/
theorem isOpen_setOf_isClose [Finite ι] (o : Level ι) : IsOpen {c | IsClose o c} := by
  simp only [IsClose, ofPred_forall, ofPred_and, ne_eq]
  refine isOpen_iInter_of_finite fun i => (isOpen_lt (by fun_prop) continuous_const).inter ?_
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (by fun_prop) continuous_const

/-- Points that change their order near a level are at different `z` there, in the same order as
at every level near it. -/
theorem IsClose.lt_iff_lt (ha : IsClose o a) (hb : IsClose o b) (hc : IsClose o c) (hij : i ≠ j)
    (hab : leftOf a i j) (hba : leftOf b j i) :
    (o i).1.2 ≠ (o j).1.2 ∧ ((c j).1.2 < (c i).1.2 ↔ (o j).1.2 < (o i).1.2) := by
  have hA := ha.norm_sub_sub_lt hij
  have hB := hb.norm_sub_sub_lt hij
  have hC := hc.norm_sub_sub_lt hij
  simp only [Prod.norm_def, max_lt_iff, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_lt]
    at hA hB hC
  have hax : (a i).1.1 ≤ (a j).1.1 := by
    rcases of_decide_eq_true hab with h | ⟨h, -⟩
    exacts [h.le, h.le]
  have hbx : (b j).1.1 ≤ (b i).1.1 := by
    rcases of_decide_eq_true hba with h | ⟨h, -⟩
    exacts [h.le, h.le]
  set X := (o i).1.1 - (o j).1.1
  set Z := (o i).1.2 - (o j).1.2 with hZ
  have key : |X| < |Z| := by
    by_contra! hle
    rw [max_eq_left hle] at hA hB
    rcases le_or_gt 0 X with h | h
    · rw [abs_of_nonneg h] at hA
      linarith
    · rw [abs_of_neg h] at hB
      linarith
  rw [max_eq_right key.le] at hC
  rcases lt_trichotomy Z 0 with h | h | h
  · rw [abs_of_neg h] at hC
    exact ⟨fun he => by linarith, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  · rw [h, abs_zero] at key
    linarith [abs_nonneg X]
  · rw [abs_of_pos h] at hC
    exact ⟨fun he => by linarith, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

/-- Framings near one vector are at less than a right angle. -/
theorem inner_pos_of_near {u v f : ℝ × ℝ} (hA : ‖u - f‖ < ‖f‖ / 4) (hC : ‖v - f‖ < ‖f‖ / 4) :
    0 < u.1 * v.1 + u.2 * v.2 := by
  simp only [Prod.norm_def, max_lt_iff, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_lt]
    at hA hC
  obtain ⟨⟨a1, a1'⟩, a2, a2'⟩ := hA
  obtain ⟨⟨c1, c1'⟩, c2, c2'⟩ := hC
  rcases le_total |f.2| |f.1| with h | h
  · rw [max_eq_left h] at *
    rcases abs_cases f.1 with ⟨e, s⟩ | ⟨e, s⟩ <;> rw [e] at a1 a1' a2 a2' c1 c1' c2 c2' h <;>
      nlinarith [sq_nonneg (u.2 + v.2)]
  · rw [max_eq_right h] at *
    rcases abs_cases f.2 with ⟨e, s⟩ | ⟨e, s⟩ <;> rw [e] at a1 a1' a2 a2' c1 c1' c2 c2' h <;>
      nlinarith [sq_nonneg (u.1 + v.1)]

variable (e : ι → TangleEnd κ)

/-- In a small move a framing turns, its passages of the cut apart, by less than a right angle. -/
theorem abs_frameArg_sub_lt {f : ℝ × ℝ} (ha : ‖(a i).2 - f‖ < ‖f‖ / 4)
    (hc : ‖(c i).2 - f‖ < ‖f‖ / 4) :
    |frameArg (e i) (c i).2 - frameArg (e i) (a i).2 - 2 * π * turns e a c i| < π / 2 := by
  have hd := inner_pos_of_near ha hc
  suffices h : ∃ z w : ℂ, 0 < z.re * w.re + z.im * w.im ∧ frameArg (e i) (a i).2 = Complex.arg z ∧
      frameArg (e i) (c i).2 = Complex.arg w by
    obtain ⟨z, w, hp, hz, hw⟩ := h
    have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hp
    have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hp
    have hre : 0 < (w / z).re := by
      rw [Complex.div_re, ← add_div]
      exact div_pos (by linarith) (Complex.normSq_pos.2 hz0)
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (((Complex.arg_div_coe_angle hw0 hz0).trans (Real.Angle.coe_sub _ _).symm).symm)
    have hsmall : |Complex.arg (w / z)| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
    have hdiff : frameArg (e i) (c i).2 - frameArg (e i) (a i).2 =
        Complex.arg (w / z) + 2 * π * m := by rw [hz, hw]; linarith
    have hturn : turns e a c i = m := by
      rw [turns, hdiff, round_eq, Int.floor_eq_iff]
      have hπ := Real.pi_pos
      rw [abs_lt] at hsmall
      constructor
      · rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
        linarith
      · rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
        linarith
    rwa [hturn, hdiff, add_sub_cancel_right]
  unfold frameArg
  cases (e i).2
  · exact ⟨⟨(a i).2.1, (a i).2.2⟩, ⟨(c i).2.1, (c i).2.2⟩, hd, rfl, rfl⟩
  · exact ⟨⟨-(a i).2.1, -(a i).2.2⟩, ⟨-(c i).2.1, -(c i).2.2⟩, by simpa using hd, rfl, rfl⟩

/-- The passages of the cut in two small moves near one level add up. -/
theorem turns_add {f : ℝ × ℝ} (ha : ‖(a i).2 - f‖ < ‖f‖ / 4) (hb : ‖(b i).2 - f‖ < ‖f‖ / 4)
    (hc : ‖(c i).2 - f‖ < ‖f‖ / 4) : turns e a b i + turns e b c i = turns e a c i := by
  have h1 := abs_lt.1 (abs_frameArg_sub_lt e ha hb)
  have h2 := abs_lt.1 (abs_frameArg_sub_lt e hb hc)
  have h3 := abs_lt.1 (abs_frameArg_sub_lt e ha hc)
  have hπ := Real.pi_pos
  set n : ℤ := turns e a b i + turns e b c i - turns e a c i with hn
  have h : ((n : ℤ) : ℝ) = (turns e a b i : ℝ) + turns e b c i - turns e a c i := by simp [hn]
  have h0 : n = 0 := by
    have hlt : |(n : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  omega

end Close

variable [Fintype ι] (e : ι → TangleEnd κ)

section Listing

variable (c : Level ι)

/-- Every point of a level is listed once. -/
theorem listing_perm : (listing c).Perm Finset.univ.toList :=
  List.mergeSort_perm _ _

theorem nodup_listing : (listing c).Nodup :=
  (listing_perm c).nodup_iff.2 (Finset.nodup_toList _)

theorem mem_listing (i : ι) : i ∈ listing c :=
  (listing_perm c).mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ i))

/-- The listing runs from left to right. -/
theorem pairwise_listing : (listing c).Pairwise (leftOf c · ·) := by
  refine List.pairwise_mergeSort (fun i j k h h' => ?_) (fun i j => ?_) _
  · simp only [leftOf, decide_eq_true_eq] at h h' ⊢
    rcases h with h | ⟨h, hz⟩ <;> rcases h' with h' | ⟨h', hz'⟩
    exacts [Or.inl (h.trans h'), Or.inl (h' ▸ h), Or.inl (h ▸ h'),
      Or.inr ⟨h.trans h', hz.trans hz'⟩]
  · simp only [leftOf, Bool.or_eq_true, decide_eq_true_eq]
    rcases lt_trichotomy (c i).1.1 (c j).1.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (c i).1.2 (c j).1.2 with hz | hz
      exacts [Or.inl (Or.inr ⟨h, hz⟩), Or.inr (Or.inr ⟨h.symm, hz⟩)]
    · exact Or.inr (Or.inl h)

/-- The word of a small move runs between the ends of its levels. -/
theorem isPath_stepWord (a c : Level ι) :
    IsPath (levelEnds e a) (stepWord (Coupon := Coupon) e a c) (levelEnds e c) := by
  classical
  exact (isPath_layeredWord e _ ((listing_perm a).trans (listing_perm c).symm)).append
    (isPath_curlsWord e _ _)

/-- The word of no move is empty. -/
theorem stepWord_self (a : Level ι) : stepWord (Coupon := Coupon) e a a = [] := by
  have h : turns e a a = fun _ => 0 := funext fun i => by simp [turns]
  let := Classical.decEq ι
  rw [stepWord, h, curlsWord_eq_nil e fun _ _ => rfl, List.append_nil, layeredWord_self]

/-- Small moves compose while the order in `z` of the points that change places is that of a key
and no framing turns by a right angle. -/
theorem wordIsotopic_stepWord_comp_of_key {α : Type*} [LinearOrder α] {k : ι → α}
    (hk : Function.Injective k) {o a b c : Level ι}
    (hS : ∀ x ∈ ({a, b, c} : Set (Level ι)), ∀ y ∈ ({a, b, c} : Set (Level ι)), ∀ i j, i ≠ j →
      leftOf x i j → leftOf y j i → ((x j).1.2 < (x i).1.2 ↔ k j < k i))
    (hF : ∀ x ∈ ({a, b, c} : Set (Level ι)), ∀ i, ‖(x i).2 - (o i).2‖ < ‖(o i).2‖ / 4) :
    WordIsotopic (Coupon := Coupon) (levelEnds e a) (levelEnds e c)
      (stepWord e a b ++ stepWord e b c) (stepWord e a c) := by
  let := Classical.decEq ι
  set over : ι → ι → Bool := fun i j => decide (k j < k i)
  have hperm : ∀ x y : Level ι, (listing x).Perm (listing y) := fun x y =>
    (listing_perm x).trans (listing_perm y).symm
  have hover : ∀ x ∈ ({a, b, c} : Set (Level ι)), ∀ y ∈ ({a, b, c} : Set (Level ι)),
      layeredWord (Coupon := Coupon) e (fun i j => decide ((x j).1.2 < (x i).1.2)) (listing x)
          (listing y) =
        layeredWord e over (listing x) (listing y) := by
    refine fun x hx y hy =>
      layeredWord_congr e _ (hperm x y) fun i j hl hm => ?_
    have hij : i ≠ j := by
      rintro rfl
      simpa using hl.nodup (nodup_listing x)
    exact decide_eq_decide.2 (hS x hx y hy i j hij
      (List.pairwise_iff_forall_sublist.1 (pairwise_listing x) hl)
      (List.pairwise_iff_forall_sublist.1 (pairwise_listing y) hm))
  have hsum : turns e a c = fun i => turns e a b i + turns e b c i :=
    funext fun i => (turns_add e (hF a (by simp) i) (hF b (by simp) i) (hF c (by simp) i)).symm
  simp only [stepWord, hover a (by simp) b (by simp), hover b (by simp) c (by simp),
    hover a (by simp) c (by simp), hsum, List.append_assoc]
  have h1 := isPath_layeredWord (Coupon := Coupon) e over (hperm a b)
  have h2 := isPath_curlsWord (Coupon := Coupon) e (turns e b c) (listing c)
  have slide := ((wordIsotopic_curlsWord_layeredWord (Coupon := Coupon) e over (turns e a b)
    (hperm b c)).appendLeft h1).appendRight h2
  have glue := (wordIsotopic_layeredWord_comp (Coupon := Coupon) e k (hperm a b) (hperm b c)
    (nodup_listing a) hk.injOn).append
      (wordIsotopic_curlsWord_add (Coupon := Coupon) e (turns e a b) (turns e b c) (listing c))
  simp only [List.append_assoc] at slide glue
  exact slide.trans glue

/-- Small moves near one level compose. -/
theorem wordIsotopic_stepWord_comp {o a b c : Level ι} (ha : IsClose o a) (hb : IsClose o b)
    (hc : IsClose o c) :
    WordIsotopic (Coupon := Coupon) (levelEnds e a) (levelEnds e c)
      (stepWord e a b ++ stepWord e b c) (stepWord e a c) := by
  have hclose : ∀ x ∈ ({a, b, c} : Set (Level ι)), IsClose o x := by
    simp [ha, hb, hc]
  refine wordIsotopic_stepWord_comp_of_key (o := o)
    (k := fun i => toLex ((o i).1.2, Fintype.equivFin ι i)) e
    (fun i j h => (Fintype.equivFin ι).injective (congrArg Prod.snd (toLex_inj.1 h)))
    (fun x hx y hy i j hij hl hm => ?_) fun x hx i => (hclose x hx i).1
  obtain ⟨hne, hiff⟩ := (hclose x hx).lt_iff_lt (hclose y hy) (hclose x hx) hij hl hm
  simp [Prod.Lex.toLex_lt_toLex, hiff, hne.symm]

/-- A list of all points, once each, that runs from left to right is the listing. -/
theorem listing_eq (hc : IsLevel c) {l : List ι} (hd : l.Nodup) (hl : ∀ i, i ∈ l)
    (hs : l.Pairwise (leftOf c · ·)) : listing c = l := by
  refine List.Perm.eq_of_pairwise (le := fun i j => leftOf c i j = true)
    (fun i j _ _ hij hji => hc.1 ?_) (pairwise_listing c) hs
    ((List.perm_ext_iff_of_nodup (nodup_listing c) hd).2 fun i =>
      ⟨fun _ => hl i, fun _ => mem_listing c i⟩)
  simp only [leftOf, decide_eq_true_eq] at hij hji
  rcases hij with h | ⟨h, hz⟩ <;> rcases hji with h' | ⟨h', hz'⟩
  exacts [absurd h h'.not_gt, absurd h' h.ne', absurd h h'.ne',
    Prod.ext h (le_antisymm hz hz')]

/-- Levels with the same order from left to right have the same listing. -/
theorem listing_congr {c c' : Level ι} (h : ∀ i j, leftOf c i j = leftOf c' i j) :
    listing c = listing c' := by
  rw [listing, listing, funext₂ h]

end Listing
section Path

variable {e} {γ γ' : ℝ → Level ι} {p q r : ℝ} {w w' : List (Slice κ Coupon)}

/-- The word of a chain of small moves runs between the ends of its first and its last level. -/
theorem isPath_chainWord (γ : ℝ → Level ι) (t : ℕ → ℝ) :
    ∀ n, IsPath (levelEnds e (γ (t 0))) (chainWord (Coupon := Coupon) e γ t n)
      (levelEnds e (γ (t n)))
  | 0 => rfl
  | n + 1 => (isPath_chainWord γ t n).append (isPath_stepWord e _ _)

/-- Chains with the same levels have the same word. -/
theorem chainWord_congr {t t' : ℕ → ℝ} :
    ∀ {n}, (∀ k ≤ n, γ (t k) = γ' (t' k)) →
      chainWord (Coupon := Coupon) e γ t n = chainWord e γ' t' n
  | 0, _ => rfl
  | n + 1, h => by
    simp [chainWord, chainWord_congr fun k hk => h k (hk.trans n.le_succ), h n n.le_succ,
      h (n + 1) le_rfl]

theorem IsLevelWord.isPath (h : IsLevelWord e γ p q w) :
    IsPath (levelEnds e (γ p)) w (levelEnds e (γ q)) := by
  obtain ⟨n, t, rfl, rfl, -, rfl⟩ := h
  exact isPath_chainWord γ t n

/-- The times of a cutting lie in its interval. -/
theorem mem_Icc_of_monotone_below {n : ℕ} {t : ℕ → ℝ} (h0 : t 0 = p) (hn : t n = q)
    (ht : ∀ k < n, t k ≤ t (k + 1)) : ∀ k ≤ n, t k ∈ Icc p q := by
  have hle : ∀ i j, i ≤ j → j ≤ n → t i ≤ t j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (ht j (by omega))
  exact fun k hk => ⟨h0 ▸ hle 0 k k.zero_le hk, hn ▸ hle k n hk le_rfl⟩

theorem IsLevelWord.le (h : IsLevelWord e γ p q w) : p ≤ q := by
  obtain ⟨n, t, rfl, rfl, ht, -⟩ := h
  exact (mem_Icc_of_monotone_below rfl rfl (fun k hk => (ht k hk).1) 0 n.zero_le).2

/-- A path that stays close to one level has the word of one small move. -/
theorem isLevelWord_stepWord {o : Level ι} (hpq : p ≤ q) (ho : IsLevel o)
    (h : ∀ s ∈ Icc p q, IsClose o (γ s)) :
    IsLevelWord e γ p q (stepWord (Coupon := Coupon) e (γ p) (γ q)) := by
  refine ⟨1, fun k => if k = 0 then p else q, by simp, by simp, fun k hk => ?_, by simp [chainWord]⟩
  obtain rfl : k = 0 := by omega
  exact ⟨by simpa, o, ho, by simpa using h⟩

/-- The word of a path depends only on the path on its interval. -/
theorem IsLevelWord.congr (h : IsLevelWord e γ p q w) (hγ : EqOn γ γ' (Icc p q)) :
    IsLevelWord e γ' p q w := by
  obtain ⟨n, t, h0, hn, ht, rfl⟩ := h
  have hmem := mem_Icc_of_monotone_below h0 hn fun k hk => (ht k hk).1
  refine ⟨n, t, h0, hn, fun k hk => ?_, chainWord_congr fun k hk => hγ (hmem k hk)⟩
  obtain ⟨hle, o, ho, hc⟩ := ht k hk
  refine ⟨hle, o, ho, fun s hs => ?_⟩
  rw [← hγ ⟨(hmem k hk.le).1.trans hs.1, hs.2.trans (hmem (k + 1) hk).2⟩]
  exact hc s hs

/-- Two cuttings of one interval give isotopic words: induction on the number of pieces, the last
piece of the one being cut at the last but one time of the other. -/
private theorem wordIsotopic_chainWord (γ : ℝ → Level ι) : ∀ (N n m : ℕ) (t u : ℕ → ℝ),
    n + m ≤ N →
    (∀ k < n, t k ≤ t (k + 1) ∧ ∃ o, IsLevel o ∧ ∀ s ∈ Icc (t k) (t (k + 1)), IsClose o (γ s)) →
    (∀ k < m, u k ≤ u (k + 1) ∧ ∃ o, IsLevel o ∧ ∀ s ∈ Icc (u k) (u (k + 1)), IsClose o (γ s)) →
    t 0 = u 0 → t n = u m →
    WordIsotopic (Coupon := Coupon) (levelEnds e (γ (t 0))) (levelEnds e (γ (t n)))
      (chainWord e γ t n) (chainWord e γ u m) := by
  have trivialChain : ∀ (m : ℕ) (u : ℕ → ℝ), (∀ k < m, u k ≤ u (k + 1)) → u m ≤ u 0 →
      chainWord (Coupon := Coupon) e γ u m = [] := by
    intro m u hu hm
    have hconst : ∀ k ≤ m, u k = u 0 := fun k hk =>
      have h := mem_Icc_of_monotone_below rfl rfl hu k hk
      le_antisymm (h.2.trans hm) h.1
    clear hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [chainWord, hconst m m.le_succ, hconst (m + 1) le_rfl, stepWord_self, List.append_nil]
      exact ih (fun k hk => hu k (by omega)) fun k hk => hconst k (by omega)
  intro N
  induction N with
  | zero =>
    intro n m t u hN _ _ _ _
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
    exact .refl rfl
  | succ N ih =>
    intro n m t u hN ht hu h0 he
    rcases n with _ | n
    · exact .of_eq
          (by exact rfl) (trivialChain m u (fun k hk => (hu k hk).1) (by rw [← he, h0])).symm
    rcases m with _ | m
    · exact .of_eq (isPath_chainWord γ t _)
        (trivialChain _ t (fun k hk => (ht k hk).1) (by rw [he, h0]))
    obtain ⟨hle, o, ho, hc⟩ := ht n n.lt_succ_self
    obtain ⟨hle', o', ho', hc'⟩ := hu m m.lt_succ_self
    wlog h : t n ≤ u m generalizing n m t u o o'
    · have := this u t h0.symm m hu n ht (by omega) he.symm hle' o' ho' hc' hle o ho hc
        (le_of_not_ge h)
      rw [← h0, ← he] at this
      exact this.symm
    have hum : u m ∈ Icc (t n) (t (n + 1)) := ⟨h, he ▸ hle'⟩
    have hprev := ih (n + 1) m (Function.update t (n + 1) (u m)) u (by omega) (fun k hk => ?_)
      (fun k hk => hu k (by omega)) (by simpa using h0) (by simp)
    · rw [Function.update_self, Function.update_of_ne n.succ_ne_zero.symm] at hprev
      have hsame : chainWord (Coupon := Coupon) e γ (Function.update t (n + 1) (u m)) n =
          chainWord e γ t n :=
        chainWord_congr fun k hk => by rw [Function.update_of_ne (by omega)]
      simp only [chainWord, hsame, Function.update_self,
        Function.update_of_ne n.lt_succ_self.ne] at hprev ⊢
      rw [← he]
      have hlast := isPath_stepWord (Coupon := Coupon) e (γ (u m)) (γ (t (n + 1)))
      have hsplit := (wordIsotopic_stepWord_comp (Coupon := Coupon) e (hc _ (left_mem_Icc.2 hle))
        (hc _ hum) (hc _ (right_mem_Icc.2 hle))).symm.appendLeft (isPath_chainWord γ t n)
      refine hsplit.trans ?_
      simpa only [List.append_assoc] using hprev.appendRight hlast
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact ht k (by omega)
      · rw [Function.update_self, Function.update_of_ne k.lt_succ_self.ne]
        exact ⟨h, o, ho, fun s hs => hc s ⟨hs.1, hs.2.trans hum.2⟩⟩

/-- The word of a path is unique up to isotopy of diagrams. -/
theorem IsLevelWord.wordIsotopic (h : IsLevelWord e γ p q w) (h' : IsLevelWord e γ p q w') :
    WordIsotopic (levelEnds e (γ p)) (levelEnds e (γ q)) w w' := by
  obtain ⟨n, t, rfl, rfl, ht, rfl⟩ := h
  obtain ⟨m, u, h0, hm, hu, rfl⟩ := h'
  exact wordIsotopic_chainWord γ (n + m) n m t u le_rfl ht hu h0.symm hm.symm

/-- The word of an interval of no length may be empty. -/
theorem isLevelWord_nil (γ : ℝ → Level ι) (p : ℝ) :
    IsLevelWord e γ p p ([] : List (Slice κ Coupon)) :=
  ⟨0, fun _ => p, rfl, rfl, fun k hk => absurd hk k.not_lt_zero, rfl⟩

/-- Words of adjacent intervals compose. -/
theorem IsLevelWord.append (h : IsLevelWord e γ p q w) (h' : IsLevelWord e γ q r w') :
    IsLevelWord e γ p r (w ++ w') := by
  obtain ⟨n, t, h0, hn, ht, rfl⟩ := h
  obtain ⟨m, u, h0', hm, hu, rfl⟩ := h'
  set v : ℕ → ℝ := fun k => if k ≤ n then t k else u (k - n)
  have hv : ∀ k ≤ n, v k = t k := fun k hk => if_pos hk
  have hv' : ∀ k, v (n + k) = u k := by
    rintro (_ | k)
    · rw [Nat.add_zero, hv n le_rfl, hn, h0']
    · exact (if_neg (by omega)).trans (by rw [Nat.add_sub_cancel_left])
  refine ⟨n + m, v, (hv 0 n.zero_le).trans h0, (hv' m).trans hm, fun k hk => ?_, ?_⟩
  · rcases lt_or_ge k n with hkn | hkn
    · rw [hv k hkn.le, hv (k + 1) hkn]
      exact ht k hkn
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
      rw [hv' j, Nat.add_assoc, hv' (j + 1)]
      exact hu j (by omega)
  · have hj : ∀ j, chainWord (Coupon := Coupon) e γ v (n + j) =
        chainWord e γ t n ++ chainWord e γ u j := by
      intro j
      induction j with
      | zero =>
        simp only [Nat.add_zero, chainWord, List.append_nil]
        exact chainWord_congr fun k hk => by rw [hv k hk]
      | succ j ih =>
        change chainWord e γ v (n + j) ++ stepWord e (γ (v (n + j))) (γ (v (n + (j + 1)))) = _
        rw [ih, hv', hv', List.append_assoc]
        rfl
    exact (hj m).symm

/-- A continuous path of levels has a word. -/
theorem exists_isLevelWord (hpq : p ≤ q) (hγ : ContinuousOn γ (Icc p q))
    (h : ∀ s ∈ Icc p q, IsLevel (γ s)) :
    ∃ w : List (Slice κ Coupon), IsLevelWord e γ p q w := by
  obtain ⟨t, h0, hmono, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hpq
    (c := fun o : {o : Level ι // IsLevel o} => {s : Icc p q | IsClose o.1 (γ s)})
    (fun o => (isOpen_setOf_isClose o.1).preimage hγ.domRestrict)
    fun s _ => mem_iUnion.2 ⟨⟨γ s, h s s.2⟩, (h s s.2).isClose_self⟩
  refine ⟨_, m, fun k => (t k : ℝ), h0, hm m le_rfl, fun k _ => ⟨hmono k.le_succ, ?_⟩, rfl⟩
  obtain ⟨o, ho⟩ := hsub k
  exact ⟨o.1, o.2, fun s hs =>
    ho (a := ⟨s, (t k).2.1.trans hs.1, hs.2.trans (t (k + 1)).2.2⟩) hs⟩

/-- The chosen word is a word of the path. -/
theorem isLevelWord_levelWord (hpq : p ≤ q) (hγ : ContinuousOn γ (Icc p q))
    (h : ∀ s ∈ Icc p q, IsLevel (γ s)) :
    IsLevelWord e γ p q (levelWord (Coupon := Coupon) e γ p q) :=
  Classical.epsilon_spec (exists_isLevelWord hpq hγ h)

theorem isPath_levelWord (hpq : p ≤ q) (hγ : ContinuousOn γ (Icc p q))
    (h : ∀ s ∈ Icc p q, IsLevel (γ s)) :
    IsPath (levelEnds e (γ p)) (levelWord (Coupon := Coupon) e γ p q) (levelEnds e (γ q)) :=
  (isLevelWord_levelWord hpq hγ h).isPath

/-- Every word of the path is isotopic to the chosen one. -/
theorem IsLevelWord.wordIsotopic_levelWord (h : IsLevelWord e γ p q w) :
    WordIsotopic (levelEnds e (γ p)) (levelEnds e (γ q)) w (levelWord e γ p q) :=
  h.wordIsotopic (Classical.epsilon_spec ⟨w, h⟩)

/-- The chosen words of adjacent intervals compose. -/
theorem wordIsotopic_levelWord_append (hpq : p ≤ q) (hqr : q ≤ r)
    (hγ : ContinuousOn γ (Icc p r)) (h : ∀ s ∈ Icc p r, IsLevel (γ s)) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (γ p)) (levelEnds e (γ r))
      (levelWord e γ p q ++ levelWord e γ q r) (levelWord e γ p r) :=
  ((isLevelWord_levelWord hpq (hγ.mono (Icc_subset_Icc_right hqr))
      fun s hs => h s (Icc_subset_Icc_right hqr hs)).append
    (isLevelWord_levelWord hqr (hγ.mono (Icc_subset_Icc_left hpq))
      fun s hs => h s (Icc_subset_Icc_left hpq hs))).wordIsotopic_levelWord

/-- The chosen word depends only on the path on its interval. -/
theorem levelWord_congr (hγ : EqOn γ γ' (Icc p q)) :
    levelWord (Coupon := Coupon) e γ p q = levelWord e γ' p q := by
  have h : IsLevelWord (Coupon := Coupon) e γ p q = IsLevelWord e γ' p q :=
    funext fun w => propext
      ⟨fun h => IsLevelWord.congr h hγ, fun h => IsLevelWord.congr h hγ.symm⟩
  rw [levelWord, levelWord, h]

/-- A continuous monotone change of the parameter keeps the words. -/
theorem IsLevelWord.of_comp {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc p q))
    (hmono : MonotoneOn φ (Icc p q)) (h : IsLevelWord e (fun s => γ (φ s)) p q w) :
    IsLevelWord e γ (φ p) (φ q) w := by
  obtain ⟨n, t, h0, hn, ht, rfl⟩ := h
  have hmem := mem_Icc_of_monotone_below h0 hn fun k hk => (ht k hk).1
  refine ⟨n, fun k => φ (t k), congrArg φ h0, congrArg φ hn, fun k hk => ?_,
    chainWord_congr fun k _ => rfl⟩
  obtain ⟨hle, o, ho, hc⟩ := ht k hk
  refine ⟨hmono (hmem k hk.le) (hmem (k + 1) hk) hle, o, ho, fun x hx => ?_⟩
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hle
    (hφ.mono (Icc_subset_Icc (hmem k hk.le).1 (hmem (k + 1) hk).2)) hx
  exact hc s hs

/-- The path run through with another parameter has the same word. -/
theorem wordIsotopic_levelWord_comp {φ : ℝ → ℝ} (hpq : p ≤ q) (hφ : ContinuousOn φ (Icc p q))
    (hmono : MonotoneOn φ (Icc p q)) (hγ : ContinuousOn γ (Icc (φ p) (φ q)))
    (h : ∀ s ∈ Icc (φ p) (φ q), IsLevel (γ s)) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (γ (φ p))) (levelEnds e (γ (φ q)))
      (levelWord e (fun s => γ (φ s)) p q) (levelWord e γ (φ p) (φ q)) :=
  have hmaps : MapsTo φ (Icc p q) (Icc (φ p) (φ q)) := fun _ hs =>
    ⟨hmono (left_mem_Icc.2 hpq) hs hs.1, hmono hs (right_mem_Icc.2 hpq) hs.2⟩
  ((isLevelWord_levelWord hpq (hγ.comp hφ hmaps) fun _ hs => h _ (hmaps hs)).of_comp hφ
    hmono).wordIsotopic_levelWord

variable (e) in
omit [Fintype ι] in
/-- Away from the cut the angle of a framing is continuous. -/
theorem continuousAt_frameArg (i : ι) {v : ℝ × ℝ} (hv : v ≠ 0) (h : frameArg (e i) v ≠ π) :
    ContinuousAt (frameArg (e i)) v := by
  unfold frameArg at h ⊢
  cases hε : (e i).2 <;> rw [hε] at h <;> dsimp only [cond] at h ⊢
  · exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨h, fun h0 =>
      hv (Prod.ext (congrArg Complex.re h0) (congrArg Complex.im h0))⟩)).comp
        (f := fun h : ℝ × ℝ => Complex.equivRealProdCLM.symm h)
        Complex.equivRealProdCLM.symm.continuous.continuousAt
  · exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨h, fun h0 =>
      hv (Prod.ext (neg_eq_zero.1 (congrArg Complex.re h0))
        (neg_eq_zero.1 (congrArg Complex.im h0)))⟩)).comp
        (f := fun h : ℝ × ℝ => Complex.equivRealProdCLM.symm (-h.1, -h.2))
        (Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_fst.neg.prodMk continuous_snd.neg)).continuousAt

omit [Fintype ι] in
/-- On a short piece on which a framing keeps off the cut it does not pass it. -/
theorem turns_eq_zero {o : Level ι} {i : ι} (hpq : p ≤ q) (hγ : ContinuousOn γ (Icc p q))
    (hc : ∀ s ∈ Icc p q, IsClose o (γ s))
    (hcut : ∀ s ∈ Icc p q, frameArg (e i) (γ s i).2 ≠ π) : turns e (γ p) (γ q) i = 0 := by
  set g : ℝ → ℝ := fun s => frameArg (e i) (γ s i).2 - frameArg (e i) (γ p i).2 with hg
  have hcont : ContinuousOn g (Icc p q) := by
    refine ContinuousOn.sub (fun s hs => ?_) continuousOn_const
    exact (continuousAt_frameArg e i ((hc s hs).isLevel.2 i) (hcut s hs)).comp_continuousWithinAt
      (f := fun s => (γ s i).2)
      ((continuous_snd.comp
        (continuous_apply (A := fun _ : ι => (ℝ × ℝ) × (ℝ × ℝ)) i)).comp_continuousOn hγ s hs)
  have hπ := Real.pi_pos
  -- otherwise the angle would differ by a half turn from the first on the way
  have never : ∀ x ∈ g '' Icc p q, x ≠ π ∧ x ≠ -π := by
    rintro _ ⟨s, hs, rfl⟩
    have hm := abs_lt.1 (abs_frameArg_sub_lt e (hc p (left_mem_Icc.2 hpq) i).1 (hc s hs i).1)
    constructor <;> intro hgs <;> simp only [hg] at hgs <;> rw [hgs] at hm
    · have : (0 : ℝ) < turns e (γ p) (γ s) i ∧ (turns e (γ p) (γ s) i : ℝ) < 1 :=
        ⟨by nlinarith, by nlinarith⟩
      norm_cast at this
      omega
    · have : (-1 : ℝ) < turns e (γ p) (γ s) i ∧ (turns e (γ p) (γ s) i : ℝ) < 0 :=
        ⟨by nlinarith, by nlinarith⟩
      norm_cast at this
      omega
  have h2 := abs_lt.1
    (abs_frameArg_sub_lt e (hc p (left_mem_Icc.2 hpq) i).1 (hc q (right_mem_Icc.2 hpq) i).1)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have : (turns e (γ p) (γ q) i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    exact (never (-π) (intermediate_value_Icc' hpq hcont
      ⟨by simp only [hg]; nlinarith, by simp [hg, hπ.le]⟩)).2 rfl
  · have : (1 : ℝ) ≤ turns e (γ p) (γ q) i := by exact_mod_cast Int.add_one_le_iff.2 hpos
    exact (never π (intermediate_value_Icc hpq hcont
      ⟨by simp [hg, hπ.le], by simp only [hg]; nlinarith⟩)).1 rfl

omit [Fintype ι] in
/-- A framing that points to the left of its strand, as in a drawing, is off the cut. -/
theorem frameArg_ne_pi {a : TangleEnd κ} {v : ℝ × ℝ} (h : bif a.2 then v.1 < 0 else 0 < v.1) :
    frameArg a v ≠ π := by
  unfold frameArg
  cases hε : a.2 <;> rw [hε] at h <;> dsimp only [cond] at h ⊢ <;>
    exact fun h' => not_lt.2 (by linarith [(Complex.arg_eq_pi_iff.1 h').1]) h

/-- A path along which the crossing points keep the order of a key and no framing turns by a
right angle has the word of one small move. -/
theorem IsLevelWord.wordIsotopic_stepWord_of_key {α : Type*} [LinearOrder α] {k : ι → α}
    (hk : Function.Injective k) {o : Level ι} (h : IsLevelWord e γ p q w)
    (hS : ∀ s ∈ Icc p q, ∀ u ∈ Icc p q, ∀ i j, i ≠ j →
      leftOf (γ s) i j → leftOf (γ u) j i → ((γ s j).1.2 < (γ s i).1.2 ↔ k j < k i))
    (hF : ∀ s ∈ Icc p q, ∀ i, ‖(γ s i).2 - (o i).2‖ < ‖(o i).2‖ / 4) :
    WordIsotopic (levelEnds e (γ p)) (levelEnds e (γ q)) w (stepWord e (γ p) (γ q)) := by
  obtain ⟨n, t, h0, hn, ht, rfl⟩ := h
  have hmem := mem_Icc_of_monotone_below h0 hn fun k hk => (ht k hk).1
  suffices ∀ j ≤ n, WordIsotopic (levelEnds e (γ p)) (levelEnds e (γ (t j)))
      (chainWord (Coupon := Coupon) e γ t j) (stepWord e (γ p) (γ (t j))) from hn ▸ this n le_rfl
  intro j hj
  induction j with
  | zero =>
    rw [h0, stepWord_self]
    exact .refl rfl
  | succ j ih =>
    refine ((ih (by omega)).appendRight (isPath_stepWord e _ _)).trans
      (wordIsotopic_stepWord_comp_of_key e hk ?_ (o := o) ?_)
    · intro x hx y hy
      obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc p q, γ s = x := by
        rcases hx with rfl | rfl | rfl
        exacts [⟨p, h0 ▸ hmem 0 n.zero_le, rfl⟩,
          ⟨_, hmem j (by omega), rfl⟩, ⟨_, hmem (j + 1) hj, rfl⟩]
      obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc p q, γ u = y := by
        rcases hy with rfl | rfl | rfl
        exacts [⟨p, ⟨le_rfl, hs.1.trans hs.2⟩, rfl⟩,
          ⟨_, hmem j (by omega), rfl⟩, ⟨_, hmem (j + 1) hj, rfl⟩]
      exact hS s hs u hu
    · rintro x (rfl | rfl | rfl)
      exacts [hF p (h0 ▸ hmem 0 n.zero_le), hF _ (hmem j (by omega)), hF _ (hmem (j + 1) hj)]

/-- A path whose listing stays and whose framings keep off the cut has the empty word. -/
theorem IsLevelWord.wordIsotopic_nil (h : IsLevelWord e γ p q w) (hγ : ContinuousOn γ (Icc p q))
    (hlist : ∀ s ∈ Icc p q, listing (γ s) = listing (γ p))
    (hcut : ∀ i, ∀ s ∈ Icc p q, frameArg (e i) (γ s i).2 ≠ π) :
    WordIsotopic (levelEnds e (γ p)) (levelEnds e (γ q)) w [] := by
  obtain ⟨n, t, h0, hn, ht, rfl⟩ := h
  have hmem := mem_Icc_of_monotone_below h0 hn fun k hk => (ht k hk).1
  suffices hnil : ∀ j ≤ n, chainWord (Coupon := Coupon) e γ t j = [] by
    refine .of_eq ?_ (hnil n le_rfl)
    rw [← h0, ← hn]
    exact isPath_chainWord γ t n
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨hle, o, -, hc⟩ := ht j hj
    have hsub : Icc (t j) (t (j + 1)) ⊆ Icc p q :=
      Icc_subset_Icc (hmem j (by omega)).1 (hmem (j + 1) hj).2
    have hturn : turns e (γ (t j)) (γ (t (j + 1))) = fun _ => 0 := funext fun i =>
      turns_eq_zero hle (hγ.mono hsub) hc fun s hs => hcut i s (hsub hs)
    let := Classical.decEq ι
    rw [chainWord, ih (by omega), stepWord, hlist _ (hmem j (by omega)), hlist _ (hmem (j + 1) hj),
      hturn, layeredWord_self, curlsWord_eq_nil e fun _ _ => rfl]
    rfl

end Path

section Square

variable {e}

/-- The square `[a, b] × [c, d]` commutes: its lower and right sides have the same word as its
left and upper ones, whichever words they are given. -/
private def Commutes (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v)
    (e : ι → TangleEnd κ) (H : ℝ × ℝ → Level ι) (a b c d : ℝ) : Prop :=
  ∀ wb wr wl wt : List (Slice κ Coupon), IsLevelWord e (fun s => H (s, c)) a b wb →
    IsLevelWord e (fun u => H (b, u)) c d wr → IsLevelWord e (fun u => H (a, u)) c d wl →
    IsLevelWord e (fun s => H (s, d)) a b wt →
    WordIsotopic (levelEnds e (H (a, c))) (levelEnds e (H (b, d))) (wb ++ wr) (wl ++ wt)

variable {H : ℝ × ℝ → Level ι} {a b c d : ℝ}

private theorem Commutes.swap (h : Commutes Coupon e H a b c d) :
    Commutes Coupon e (fun x => H (x.2, x.1)) c d a b :=
  fun _ _ _ _ hb hr hl ht => (h _ _ _ _ hl ht hb hr).symm

/-- A square whose levels are all close to one commutes. -/
private theorem commutes_of_isClose {o : Level ι} (ho : IsLevel o) (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ x ∈ Icc a b ×ˢ Icc c d, IsClose o (H x)) : Commutes Coupon e H a b c d := by
  intro wb wr wl wt hb hr hl ht
  have hA : ∀ {s u}, s ∈ Icc a b → u ∈ Icc c d → IsClose o (H (s, u)) := fun hs hu =>
    h _ ⟨hs, hu⟩
  have ha := left_mem_Icc.2 hab
  have hb' := right_mem_Icc.2 hab
  have hc := left_mem_Icc.2 hcd
  have hd := right_mem_Icc.2 hcd
  have e1 := (hb.wordIsotopic (isLevelWord_stepWord hab ho fun _ hs => hA hs hc)).append
    (hr.wordIsotopic (isLevelWord_stepWord hcd ho fun _ hu => hA hb' hu))
  have e2 := (hl.wordIsotopic (isLevelWord_stepWord hcd ho fun _ hu => hA ha hu)).append
    (ht.wordIsotopic (isLevelWord_stepWord hab ho fun _ hs => hA hs hd))
  exact (e1.trans (wordIsotopic_stepWord_comp e (hA ha hc) (hA hb' hc) (hA hb' hd))).trans
    (e2.trans (wordIsotopic_stepWord_comp e (hA ha hc) (hA ha hd) (hA hb' hd))).symm

/-- Two commuting squares side by side commute. -/
private theorem Commutes.join {m : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hcd : c ≤ d)
    (hH : ContinuousOn H (Icc a b ×ˢ Icc c d)) (hlev : ∀ x ∈ Icc a b ×ˢ Icc c d, IsLevel (H x))
    (h₁ : Commutes Coupon e H a m c d) (h₂ : Commutes Coupon e H m b c d) :
    Commutes Coupon e H a b c d := by
  intro wb wr wl wt hb hr hl ht
  have hsub₁ : Icc a m ⊆ Icc a b := Icc_subset_Icc_right hmb
  have hsub₂ : Icc m b ⊆ Icc a b := Icc_subset_Icc_left ham
  have piece : ∀ {p q u}, p ≤ q → u ∈ Icc c d → Icc p q ⊆ Icc a b →
      ∃ w : List (Slice κ Coupon), IsLevelWord e (fun s => H (s, u)) p q w := fun hpq hu hs =>
    exists_isLevelWord hpq
      (hH.comp (Continuous.prodMk_left _).continuousOn fun _ hx => ⟨hs hx, hu⟩)
      fun _ hx => hlev _ ⟨hs hx, hu⟩
  obtain ⟨b₁, hb₁⟩ := piece ham (left_mem_Icc.2 hcd) hsub₁
  obtain ⟨b₂, hb₂⟩ := piece hmb (left_mem_Icc.2 hcd) hsub₂
  obtain ⟨t₁, ht₁⟩ := piece ham (right_mem_Icc.2 hcd) hsub₁
  obtain ⟨t₂, ht₂⟩ := piece hmb (right_mem_Icc.2 hcd) hsub₂
  obtain ⟨wm, hwm⟩ := exists_isLevelWord (Coupon := Coupon) (e := e) hcd
    (γ := fun u => H (m, u))
    (hH.comp (Continuous.prodMk_right m).continuousOn fun _ hu => ⟨⟨ham, hmb⟩, hu⟩)
    fun _ hu => hlev _ ⟨⟨ham, hmb⟩, hu⟩
  have s1 := (hb.wordIsotopic (hb₁.append hb₂)).appendRight hr.isPath
  have s2 := (h₂ _ _ _ _ hb₂ hr hwm ht₂).appendLeft hb₁.isPath
  have s3 := (h₁ _ _ _ _ hb₁ hwm hl ht₁).appendRight ht₂.isPath
  have s4 := ((ht₁.append ht₂).wordIsotopic ht).appendLeft hl.isPath
  simp only [List.append_assoc] at s1 s2 s3 s4
  exact ((s1.trans s2).trans s3).trans s4

/-- Commuting squares in a row commute. -/
private theorem commutes_row {n : ℕ} {t : ℕ → ℝ} (hcd : c ≤ d) (h0 : t 0 = a) (hn : t n = b)
    (hmono : ∀ k < n, t k ≤ t (k + 1)) (hH : ContinuousOn H (Icc a b ×ˢ Icc c d))
    (hlev : ∀ x ∈ Icc a b ×ˢ Icc c d, IsLevel (H x))
    (h : ∀ k < n, Commutes Coupon e H (t k) (t (k + 1)) c d) : Commutes Coupon e H a b c d := by
  have hmem := mem_Icc_of_monotone_below h0 hn hmono
  suffices ∀ j ≤ n, Commutes Coupon e H a (t j) c d from hn ▸ this n le_rfl
  intro j hj
  induction j with
  | zero =>
    intro wb wr wl wt hb hr hl ht
    rw [h0] at hb hr ht ⊢
    have e1 := (hb.wordIsotopic (isLevelWord_nil _ a)).append (hr.wordIsotopic hl)
    have e2 := ((isLevelWord_nil _ a).wordIsotopic ht).appendLeft hl.isPath
    rw [List.nil_append] at e1
    rw [List.append_nil] at e2
    exact e1.trans e2
  | succ j ih =>
    have hsub : Icc a (t (j + 1)) ×ˢ Icc c d ⊆ Icc a b ×ˢ Icc c d :=
      prod_mono (Icc_subset_Icc_right (hmem _ hj).2) le_rfl
    exact .join (hmem j (by omega)).1 (hmono j hj) hcd (hH.mono hsub) (fun x hx => hlev x (hsub hx))
      (ih (by omega)) (h j hj)

/-- The lower and right sides of a continuous square of levels have the same word as its left and
upper sides. -/
theorem wordIsotopic_square (hab : a ≤ b) (hcd : c ≤ d)
    (hH : ContinuousOn H (Icc a b ×ˢ Icc c d)) (hlev : ∀ x ∈ Icc a b ×ˢ Icc c d, IsLevel (H x))
    {wb wr wl wt : List (Slice κ Coupon)} (hb : IsLevelWord e (fun s => H (s, c)) a b wb)
    (hr : IsLevelWord e (fun u => H (b, u)) c d wr)
    (hl : IsLevelWord e (fun u => H (a, u)) c d wl)
    (ht : IsLevelWord e (fun s => H (s, d)) a b wt) :
    WordIsotopic (levelEnds e (H (a, c))) (levelEnds e (H (b, d))) (wb ++ wr) (wl ++ wt) := by
  suffices Commutes Coupon e H a b c d from this _ _ _ _ hb hr hl ht
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (c := fun o : {o : Level ι // IsLevel o} => {x : Icc a b ×ˢ Icc c d | IsClose o.1 (H x.1)})
    (isCompact_iff_isCompact_univ.1 (isCompact_Icc.prod isCompact_Icc))
    (fun o => (isOpen_setOf_isClose o.1).preimage hH.domRestrict)
    fun x _ => mem_iUnion.2 ⟨⟨H x.1, hlev _ x.2⟩, (hlev _ x.2).isClose_self⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (((b - a) + (d - c)) / δ)
  set t : ℝ → ℝ → ℕ → ℝ := fun p q k => p + (q - p) * (k / (N + 1)) with htdef
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have hmono : ∀ {p q}, p ≤ q → ∀ k : ℕ, t p q k ≤ t p q (k + 1) := fun hpq k => by
    simp only [htdef]
    gcongr
    linarith
  have hlast : ∀ p q, t p q (N + 1) = q := fun p q => by
    simp only [htdef, Nat.cast_succ, div_self hN1.ne', mul_one, add_sub_cancel]
  have hfirst : ∀ p q, t p q 0 = p := fun p q => by simp [htdef]
  have hstep : ∀ p q (k : ℕ), t p q (k + 1) - t p q k = (q - p) / (N + 1) := fun p q k => by
    simp only [htdef, Nat.cast_succ]
    field_simp
    ring
  have hsmall : ∀ {p q}, p ≤ q → q - p ≤ (b - a) + (d - c) → (q - p) / (N + 1) < δ := fun _ h => by
    rw [div_lt_iff₀ hN1]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  refine commutes_row hcd (hfirst a b) (hlast a b) (fun k _ => hmono hab k) hH hlev fun i hi => ?_
  have hti := mem_Icc_of_monotone_below (hfirst a b) (hlast a b) fun k _ => hmono hab k
  have hsub : Icc (t a b i) (t a b (i + 1)) ×ˢ Icc c d ⊆ Icc a b ×ˢ Icc c d :=
    prod_mono (Icc_subset_Icc (hti i (by omega)).1 (hti (i + 1) hi).2) le_rfl
  refine Commutes.swap (commutes_row (H := fun x => H (x.2, x.1)) (hmono hab i) (hfirst c d)
    (hlast c d) (fun k _ => hmono hcd k)
    ((hH.mono hsub).comp continuous_swap.continuousOn fun x hx => ⟨hx.2, hx.1⟩)
    (fun x hx => hlev _ (hsub ⟨hx.2, hx.1⟩)) fun j hj => Commutes.swap ?_)
  have htj := mem_Icc_of_monotone_below (hfirst c d) (hlast c d) fun k _ => hmono hcd k
  have hcorner : (t a b i, t c d j) ∈ Icc a b ×ˢ Icc c d := ⟨hti i (by omega), htj j (by omega)⟩
  obtain ⟨o, ho⟩ := hball ⟨_, hcorner⟩ (mem_univ _)
  refine commutes_of_isClose o.2 (hmono hab i) (hmono hcd j) fun x hx => ?_
  have hx' : x ∈ Icc a b ×ˢ Icc c d :=
    hsub ⟨hx.1, (htj j (by omega)).1.trans hx.2.1, hx.2.2.trans (htj (j + 1) hj).2⟩
  refine ho (a := ⟨x, hx'⟩) ?_
  rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  have hi' := hstep a b i
  have hj' := hstep c d j
  have := hsmall hab (by linarith)
  have := hsmall hcd (by linarith)
  constructor <;> rw [abs_lt] <;>
    constructor <;> linarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]

/-- A constant path of levels has the empty word. -/
theorem wordIsotopic_nil_of_const {γ : ℝ → Level ι} {p q : ℝ} {w : List (Slice κ Coupon)}
    (h : IsLevelWord e γ p q w) (hlev : IsLevel (γ p)) (hconst : ∀ s ∈ Icc p q, γ s = γ p) :
    WordIsotopic (levelEnds e (γ p)) (levelEnds e (γ q)) w [] := by
  refine (h.wordIsotopic (isLevelWord_stepWord h.le hlev fun s hs => ?_)).trans (.of_eq ?_ ?_)
  · rw [hconst s hs]
    exact hlev.isClose_self
  · exact isPath_stepWord e _ _
  · rw [hconst q (right_mem_Icc.2 h.le), stepWord_self]

/-- Paths of levels that are homotopic with their ends fixed have the same word. -/
theorem wordIsotopic_homotopy (hab : a ≤ b) (hcd : c ≤ d)
    (hH : ContinuousOn H (Icc a b ×ˢ Icc c d)) (hlev : ∀ x ∈ Icc a b ×ˢ Icc c d, IsLevel (H x))
    (ha : ∀ u ∈ Icc c d, H (a, u) = H (a, c)) (hb : ∀ u ∈ Icc c d, H (b, u) = H (b, c))
    {w w' : List (Slice κ Coupon)} (hw : IsLevelWord e (fun s => H (s, c)) a b w)
    (hw' : IsLevelWord e (fun s => H (s, d)) a b w') :
    WordIsotopic (levelEnds e (H (a, c))) (levelEnds e (H (b, c))) w w' := by
  have side : ∀ s ∈ Icc a b, ∃ v : List (Slice κ Coupon),
      IsLevelWord e (fun u => H (s, u)) c d v := fun s hs =>
    exists_isLevelWord hcd (hH.comp (Continuous.prodMk_right s).continuousOn fun _ hu => ⟨hs, hu⟩)
      fun _ hu => hlev _ ⟨hs, hu⟩
  obtain ⟨wr, hr⟩ := side b (right_mem_Icc.2 hab)
  obtain ⟨wl, hl⟩ := side a (left_mem_Icc.2 hab)
  have hc := left_mem_Icc.2 hcd
  have hbd := hb d (right_mem_Icc.2 hcd)
  have s1 := (wordIsotopic_nil_of_const hr (hlev _ ⟨right_mem_Icc.2 hab, hc⟩) hb).symm.appendLeft
    hw.isPath
  have s2 := wordIsotopic_square hab hcd hH hlev hw hr hl hw'
  have s3 := (wordIsotopic_nil_of_const hl (hlev _ ⟨left_mem_Icc.2 hab, hc⟩) ha).appendRight
    hw'.isPath
  rw [List.append_nil] at s1
  rw [List.nil_append] at s3
  rw [← hbd]
  exact (s1.trans s2).trans s3

end Square

section Relabel

variable {ι' : Type w'} [Fintype ι']

/-- Renaming the points renames the listing. -/
theorem map_listing_comp (σ : ι' ≃ ι) {c : Level ι} (hc : IsLevel c) :
    (listing (fun i => c (σ i))).map σ = listing c :=
  (listing_eq c hc ((nodup_listing _).map σ.injective)
    (fun i => List.mem_map.2 ⟨σ.symm i, mem_listing _ _, σ.apply_symm_apply i⟩)
    (List.pairwise_map.2 (pairwise_listing _))).symm

/-- Renamed points have the same ends. -/
theorem levelEnds_comp (σ : ι' ≃ ι) {c : Level ι} (hc : IsLevel c) :
    levelEnds (fun i => e (σ i)) (fun i => c (σ i)) = levelEnds e c := by
  rw [levelEnds, levelEnds, ← map_listing_comp σ hc, List.map_map]
  rfl

/-- Renamed points make the same small moves. -/
theorem stepWord_comp (σ : ι' ≃ ι) {a c : Level ι} (ha : IsLevel a) (hc : IsLevel c) :
    stepWord (Coupon := Coupon) (fun i => e (σ i)) (fun i => a (σ i)) (fun i => c (σ i)) =
      stepWord e a c := by
  let := Classical.decEq ι
  let := Classical.decEq ι'
  simp only [stepWord]
  rw [← map_listing_comp σ ha, ← map_listing_comp σ hc, layeredWord_map e _ σ.injective,
    curlsWord_map]
  rfl

variable {e} in
/-- Renaming the points keeps the words of a path. -/
theorem IsLevelWord.relabel (σ : ι' ≃ ι) {γ : ℝ → Level ι} {p q : ℝ} {w : List (Slice κ Coupon)}
    (h : IsLevelWord e γ p q w) :
    IsLevelWord (fun i => e (σ i)) (fun s i => γ s (σ i)) p q w := by
  obtain ⟨n, t, h0, hn, ht, rfl⟩ := h
  refine ⟨n, t, h0, hn, fun k hk => ?_, ?_⟩
  · obtain ⟨hle, o, ho, hc⟩ := ht k hk
    exact ⟨hle, fun i => o (σ i), ⟨fun i j hij => σ.injective (ho.1 hij), fun i => ho.2 _⟩,
      fun s hs i => ⟨(hc s hs (σ i)).1, fun j hj => (hc s hs (σ i)).2 _ (σ.injective.ne hj)⟩⟩
  · clear hn
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨hle, o, ho, hc⟩ := ht n n.lt_succ_self
      rw [chainWord, chainWord, ← ih fun k hk => ht k (by omega),
        stepWord_comp e σ (hc _ (left_mem_Icc.2 hle)).isLevel
          (hc _ (right_mem_Icc.2 hle)).isLevel]

end Relabel

end Canon.Skein.RibbonLevel

end
