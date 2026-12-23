import Canon.Other.Proofs.Lemmas.Skein.Bigon.PairExchange
import Mathlib.Algebra.BigOperators.Fin

/-!
# Oriented arcs are parallel arcs up to a power of `u²`

Horizontal arcs may exchange two left heights that are consecutive and rise with the position, at
the price of a power of `u²`, when the signs on the left do not rise with the position. Repeating
this turns parallel arcs into oriented ones.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.Bigon

/-! ### The normal form around two arcs -/

/-- Positions increasing with the number, with the arcs `i` and `j` at `∓1/4`. -/
def pinnedPos {n : ℕ} (i j l : Fin n) : ℝ := ((l : ℝ) - i) / ((j : ℝ) - i) / 2 - 1 / 4

lemma strictMono_pinnedPos {n : ℕ} {i j : Fin n} (h : i < j) : StrictMono (pinnedPos i j) :=
  fun a b hab => by
    have h' : (0 : ℝ) < (j : ℝ) - i := sub_pos.2 (Nat.cast_lt.2 h)
    have : (a : ℝ) < b := Nat.cast_lt.2 hab
    simp only [pinnedPos]
    gcongr

lemma pinnedPos_left {n : ℕ} (i j : Fin n) : pinnedPos i j i = -(1 / 4) := by simp [pinnedPos]

lemma pinnedPos_right {n : ℕ} {i j : Fin n} (h : i ≠ j) : pinnedPos i j j = 1 / 4 := by
  have : (j : ℝ) - i ≠ 0 := sub_ne_zero.2 fun e => h (Fin.ext (Nat.cast_injective e.symm))
  rw [pinnedPos, div_self this]
  norm_num

/-- Heights increasing with the rank, those of the ranks `m` and `m + 1` in the window, the
others outside. -/
def pinnedHeight (n m : ℕ) (s : Fin n) : ℝ :=
  if (s : ℕ) < m then ((s : ℝ) + 1) / (4 * (n + 1))
  else if (s : ℕ) = m then 7 / 16
  else if (s : ℕ) = m + 1 then 9 / 16
  else 3 / 4 + ((s : ℝ) + 1) / (4 * (n + 1))

lemma rank_fraction_mem {n : ℕ} (s : Fin n) :
    ((s : ℝ) + 1) / (4 * (n + 1)) ∈ Ioo (0 : ℝ) (1 / 4) := by
  have : (s : ℝ) < n := Nat.cast_lt.2 s.isLt
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma pinnedHeight_mem {n : ℕ} (m : ℕ) (s : Fin n) : pinnedHeight n m s ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := rank_fraction_mem s
  simp only [pinnedHeight, mem_Ioo]
  split_ifs <;> constructor <;> linarith

lemma pinnedHeight_not_mem {n m : ℕ} {s : Fin n} (h : (s : ℕ) ≠ m) (h' : (s : ℕ) ≠ m + 1) :
    pinnedHeight n m s ∉ Ioo (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨h0, h1⟩ := rank_fraction_mem s
  simp only [pinnedHeight, if_neg h, if_neg h']
  split_ifs <;> rintro ⟨a, b⟩ <;> linarith

lemma strictMono_pinnedHeight (n m : ℕ) : StrictMono (pinnedHeight n m) := fun a b hab => by
  have hab' : (a : ℕ) < b := hab
  obtain ⟨a0, a1⟩ := rank_fraction_mem a
  obtain ⟨b0, b1⟩ := rank_fraction_mem b
  have hlt : ((a : ℝ) + 1) / (4 * (n + 1)) < ((b : ℝ) + 1) / (4 * (n + 1)) := by
    have : (a : ℝ) < b := Nat.cast_lt.2 hab'
    gcongr
  simp only [pinnedHeight]
  split_ifs <;> first | linarith | omega

lemma isChordData_pinned {n : ℕ} {i j : Fin n} (h : i < j) (m : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsChordData (pinnedPos i j) (fun l => pinnedHeight n m (σ l))
      fun l => endHeight n l true where
  left_mem _ := pinnedHeight_mem _ _
  right_mem _ := endHeight_mem _ _ _
  left_inj := (strictMono_pinnedHeight n m).injective.comp σ.injective
  right_inj := (endHeight_strictMono n true).injective
  separated _ _ hne := .inl ((strictMono_pinnedPos h).injective.ne hne)

/-- Horizontal arcs in the normal form around two of them. -/
lemma horizontalArcs_isIsotopic_pinned {n : ℕ} {i j : Fin n} (h : i < j) (m : ℕ)
    (σ : Equiv.Perm (Fin n)) (η μ : Fin n → ℤˣ) :
    (horizontalArcs σ η μ).IsIsotopic
      (chordTangle isProfile_lateRamp (isChordData_pinned h m σ) quarter_pos η μ) := by
  have hp : StrictMono fun l : Fin n => stripPos (arcPos n l) := fun a b hab =>
    stripPos_lt (sq_arcPos_lt n a) (sq_arcPos_lt n b) (arcPos_strictMono n hab)
  refine .trans _ _ _ (horizontalArcs_isIsotopic σ η μ) (.trans _ _ _
    (isIsotopic_chordTangle isProfile_id (isChordData_horizontal n σ) (isChordData_pinned h m σ)
      one_pos quarter_pos η μ ?_ ?_ ?_)
    (isIsotopic_chordTangle_profile isProfile_id isProfile_lateRamp _ _ η μ))
  · exact fun a b hab =>
      strictMono_pinnedHeight n m ((endHeight_strictMono n false).lt_iff_lt.1 hab)
  · exact fun a b hab => hab
  · intro a b ha hb
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact .inl ⟨hp hab, strictMono_pinnedPos h hab⟩
    · exact absurd hb (lt_irrefl _)
    · exact .inr ⟨hp hab, strictMono_pinnedPos h hab⟩

section Exchange

open StatedSkeinAlgebra
open BigonSkeinAlgebra (mk_eq_of_isIsotopic)

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- Two consecutive left heights that rise with the position may be exchanged. -/
theorem mk_horizontalArcs_swap {n : ℕ} {σ : Equiv.Perm (Fin n)} {η μ : Fin n → ℤˣ} {i j : Fin n}
    (hij : i < j) (hσ : (σ j : ℕ) = σ i + 1) (hη : η j ≤ η i) :
    mk bigon.puncturedOrientation u (horizontalArcs σ η μ) =
      (((u ^ 2) ^ (if η i = η j then (-1 : ℤ) else 1) : Rˣ) : R) •
        mk bigon.puncturedOrientation u
          (horizontalArcs (Equiv.swap (σ i) (σ j) * σ) η μ) := by
  classical
  set τ := Equiv.swap (σ i) (σ j) * σ with hτdef
  set m : ℕ := (σ i : ℕ) with hm
  set f := pinnedHeight n m with hf
  have hne : i ≠ j := hij.ne
  have fi : f (σ i) = 7 / 16 := by simp [hf, pinnedHeight, hm]
  have fj : f (σ j) = 9 / 16 := by simp [hf, pinnedHeight, hσ]
  have hτi : τ i = σ j := by simp [hτdef]
  have hτj : τ j = σ i := by simp [hτdef]
  have hτl : ∀ l, l ≠ i → l ≠ j → τ l = σ l := fun l hi hj => by
    simp [hτdef, Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hi) (σ.injective.ne hj)]
  -- the other arcs
  let g := (Fintype.equivFin {l : Fin n // l ≠ i ∧ l ≠ j}).symm
  let e₀ : Fin (2 + Fintype.card {l : Fin n // l ≠ i ∧ l ≠ j}) → Fin n :=
    Fin.append ![i, j] fun x => (g x).1
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun x y hxy => ?_, fun l => ?_⟩
    · induction x using Fin.addCases with
      | left x =>
        induction y using Fin.addCases with
        | left y =>
          simp only [e₀, Fin.append_left] at hxy
          fin_cases x <;> fin_cases y <;> simp_all
        | right y =>
          simp only [e₀, Fin.append_left, Fin.append_right] at hxy
          fin_cases x
          exacts [absurd hxy.symm (g y).2.1, absurd hxy.symm (g y).2.2]
      | right x =>
        induction y using Fin.addCases with
        | left y =>
          simp only [e₀, Fin.append_left, Fin.append_right] at hxy
          fin_cases y
          exacts [absurd hxy (g x).2.1, absurd hxy (g x).2.2]
        | right y =>
          simp only [e₀, Fin.append_right] at hxy
          rw [g.injective (Subtype.ext hxy)]
    · rcases eq_or_ne l i with rfl | hi
      · exact ⟨Fin.castAdd _ 0, by simp [e₀]⟩
      rcases eq_or_ne l j with rfl | hj
      · exact ⟨Fin.castAdd _ 1, by simp [e₀]⟩
      exact ⟨Fin.natAdd _ (g.symm ⟨l, hi, hj⟩), by simp [e₀]⟩
  let e := Equiv.ofBijective e₀ he₀
  have hrest : ∀ l, l ≠ i → l ≠ j → (σ l : ℕ) ≠ m ∧ (σ l : ℕ) ≠ m + 1 := fun l hi hj =>
    ⟨fun h => hi (σ.injective (Fin.ext h)), fun h => hj (σ.injective (Fin.ext (h.trans hσ.symm)))⟩
  let K : Bystanders (Fintype.card {l : Fin n // l ≠ i ∧ l ≠ j}) (endHeight n i true)
      (endHeight n j true) :=
    { y := fun x => pinnedPos i j (g x).1
      a := fun x => f (σ (g x).1)
      b := fun x => endHeight n (g x).1 true
      ν := fun x => η (g x).1
      μ := fun x => μ (g x).1
      data :=
        { left_mem := fun _ => pinnedHeight_mem _ _
          right_mem := fun _ => endHeight_mem _ _ _
          left_inj := (strictMono_pinnedHeight n m).injective.comp
            (σ.injective.comp (Subtype.val_injective.comp g.injective))
          right_inj := (endHeight_strictMono n true).injective.comp
            (Subtype.val_injective.comp g.injective)
          separated := fun _ _ h => .inl ((strictMono_pinnedPos hij).injective.ne
            ((Subtype.val_injective.comp g.injective).ne h)) }
      y_ne := fun x h => by
        have hy := (strictMono_pinnedPos hij).injective
        rcases (abs_eq (by norm_num)).1 h with h | h
        · exact (g x).2.2 (hy (h.trans (pinnedPos_right hne).symm))
        · exact (g x).2.1 (hy (h.trans (pinnedPos_left i j).symm))
      a_ne := fun x =>
        pinnedHeight_not_mem (hrest _ (g x).2.1 (g x).2.2).1 (hrest _ (g x).2.1 (g x).2.2).2
      b_ne := fun x => ⟨(endHeight_strictMono n true).injective.ne (g x).2.1,
        (endHeight_strictMono n true).injective.ne (g x).2.2⟩ }
  have hl : endHeight n i true ∈ Ioo (0 : ℝ) 1 := endHeight_mem _ _ _
  have ht : endHeight n j true ∈ Ioo (0 : ℝ) 1 := endHeight_mem _ _ _
  have hb : endHeight n i true ≠ endHeight n j true :=
    (endHeight_strictMono n true).injective.ne hne
  -- the chords of a permutation are the pair with the bystanders
  have key : ∀ (ρ : Equiv.Perm (Fin n)) {arc : Fin 2 → StripCurve}
      (hp : IsPairPart (endHeight n i true) (endHeight n j true) (fun x : Fin 0 => x.elim0) arc),
      (∀ l, l ≠ i → l ≠ j → ρ l = σ l) →
      arc 0 = chordCurve lateRamp (-(1 / 4)) (f (ρ i)) (endHeight n i true) →
      arc 1 = chordCurve lateRamp (1 / 4) (f (ρ j)) (endHeight n j true) →
      mk bigon.puncturedOrientation u (horizontalArcs ρ η μ) =
        mk bigon.puncturedOrientation u (K.stated hp ![η i, η j] ![μ i, μ j]) := by
    intro ρ arc hp hρ h0 h1
    rw [mk_eq_of_isIsotopic (horizontalArcs_isIsotopic_pinned hij m ρ η μ)]
    refine (mk_eq_of_isIsotopic ?_).symm
    refine (K.isStripTangle_arcs hp).isIsotopic_of_eqOn
      (isStripTangle_chords isProfile_lateRamp (isChordData_pinned hij m ρ)) quarter_pos
      (Equiv.refl (Fin 0)) e (fun x => x.elim0) (fun x t _ =>
        congrArg (fun c : StripCurve => c.coord t) ?_)
      _ _ _ _ (fun x => ?_) fun x => ?_
    · induction x using Fin.addCases with
      | left x =>
        simp only [Bystanders.arcs, Fin.append_left, e, e₀, Equiv.ofBijective_apply]
        fin_cases x
        · exact (h0.trans (by simp [pinnedPos_left, hf])).symm
        · exact (h1.trans (by simp [pinnedPos_right hne, hf])).symm
      | right x =>
        simp only [Bystanders.arcs, Fin.append_right, e, e₀, Equiv.ofBijective_apply]
        rw [hρ _ (g x).2.1 (g x).2.2]
        rfl
    all_goals
      induction x using Fin.addCases with
      | left x => fin_cases x <;> simp [e, e₀]
      | right x => simp [e, e₀, K]
  rw [key σ (isPairPart_risingChords hl ht hb) (fun _ _ _ => rfl)
      (by rw [fi]; rfl) (by rw [fj]; rfl),
    key τ (isPairPart_edgeChords hl ht hb) hτl
      (by rw [hτi, fj]; rfl) (by rw [hτj, fi]; rfl)]
  exact mk_exchange K hl ht hb _ _ _ _ hη

/-- Horizontal arcs are oriented arcs up to a power of `u²`, for signs that do not rise on the
left. -/
theorem exists_smul_mk_horizontalArcs_forall {n : ℕ} {η : Fin n → ℤˣ} (hη : Antitone η)
    (σ : Equiv.Perm (Fin n)) :
    ∃ k : ℤ, ∀ μ : Fin n → ℤˣ, mk bigon.puncturedOrientation u (horizontalArcs σ η μ) =
      (((u ^ 2) ^ k : Rˣ) : R) • mk bigon.puncturedOrientation u (orientedTangle η μ) := by
  induction hN : ∑ l : Fin n, (l : ℕ) * (σ l : ℕ) using Nat.strong_induction_on generalizing σ with
  | h N ih =>
    subst hN
    by_cases hex : ∃ i j, i < j ∧ (σ j : ℕ) = σ i + 1
    · obtain ⟨i, j, hij, hσ⟩ := hex
      set τ := Equiv.swap (σ i) (σ j) * σ with hτ
      have hlt : ∑ l : Fin n, (l : ℕ) * (τ l : ℕ) < ∑ l : Fin n, (l : ℕ) * (σ l : ℕ) := by
        have h := Fintype.sum_eq_add (f := fun l : Fin n => ((l : ℕ) : ℤ) * ((τ l : ℕ) - (σ l : ℕ)))
          i j hij.ne fun l hl => by
            simp [hτ, Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hl.1) (σ.injective.ne hl.2)]
        have e1 : τ i = σ j := by simp [hτ]
        have e2 : τ j = σ i := by simp [hτ]
        simp only [mul_sub, Finset.sum_sub_distrib, e1, e2, hσ] at h
        have hij' : ((i : ℕ) : ℤ) < (j : ℕ) := by exact_mod_cast hij
        zify
        push_cast at h ⊢
        linarith
      obtain ⟨k, hk⟩ := ih _ hlt τ rfl
      refine ⟨(if η i = η j then -1 else 1) + k, fun μ => ?_⟩
      rw [mk_horizontalArcs_swap hij hσ (hη hij.le), hk, smul_smul, ← Units.val_mul, ← zpow_add]
    · refine ⟨0, fun μ => ?_⟩
      obtain rfl : σ = Fin.revPerm := by
        have hmono : StrictMono fun s => Fin.rev (σ.symm s) := by
          cases n with
          | zero => exact fun s => s.elim0
          | succ n =>
            refine Fin.strictMono_iff_lt_succ.2 fun s => Fin.rev_lt_rev.2 ?_
            refine lt_of_le_of_ne (not_lt.1 fun h => hex ⟨_, _, h, ?_⟩)
              (σ.symm.injective.ne s.castSucc_lt_succ.ne')
            simp
        have h := (hmono.range_inj strictMono_id).1
          (by rw [range_id]; exact (Fin.rev_surjective.comp σ.symm.surjective).range_eq)
        refine Equiv.ext fun l => ?_
        have := congrFun h (σ l)
        simpa using this.symm
      rw [zpow_zero, Units.val_one, one_smul]
      rfl

/-- The same for one assignment of signs on the right. -/
theorem exists_smul_mk_horizontalArcs {n : ℕ} {η μ : Fin n → ℤˣ} (hη : Antitone η)
    (σ : Equiv.Perm (Fin n)) :
    ∃ k : ℤ, mk bigon.puncturedOrientation u (horizontalArcs σ η μ) =
      (((u ^ 2) ^ k : Rˣ) : R) • mk bigon.puncturedOrientation u (orientedTangle η μ) :=
  (exists_smul_mk_horizontalArcs_forall hη σ).imp fun _ h => h μ

end Exchange

end Canon.Skein.Bigon

end
