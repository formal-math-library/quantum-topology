import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Knot.TwistedPair
import Canon.Published3.Braid.ClosedBraidLink

/-!
# Tests of the link of a closed braid

Two points that turn about each other form links with one or two components.  The links of closed
braids are exactly the links around the axis with increasing angle, and they are closures of
elements of the braid group.
-/

noncomputable section

namespace Published3.ClosedBraid.Tests

open Braid.ClosedBraid

open scoped Manifold ContDiff

/-- The signs of the two points that turn about each other. -/
def sign (k : Fin 2) : ℂ := if k = 0 then -1 else 1

theorem sign_zpow_swap (j : ℤ) (k : Fin 2) :
    sign ((Equiv.swap 0 1 ^ j : Equiv.Perm (Fin 2)) k) = (-1) ^ j * sign k := by
  have h2 : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ^ (2 : ℤ) = 1 := by decide
  obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' j
  · simp [zpow_mul, h2]
  · rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one, zpow_add₀ (by norm_num), zpow_mul]
    fin_cases k <;> simp [sign]

/-- Two opposite points on a circle about `1 / 2` that make `j` half turns, counterclockwise, while
the parameter runs once around. -/
def twist (j : ℤ) : ClosedBraid 2 where
  perm := Equiv.swap 0 1 ^ j
  strand k s := 1 / 2 + sign k * (1 / 2 * Complex.exp (j * s / 2 * Complex.I))
  contDiff_strand k := by
    refine contDiff_const.add (contDiff_const.mul (contDiff_const.mul ?_))
    exact Complex.contDiff_exp.comp (((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const
      2).mul contDiff_const)
  injective_strand s k l h := by
    have e := Complex.exp_ne_zero (j * s / 2 * Complex.I)
    simp only [add_right_inj, mul_eq_mul_right_iff, one_div, mul_eq_zero, inv_eq_zero,
      OfNat.ofNat_ne_zero, e, or_false] at h
    fin_cases k <;> fin_cases l <;> simp [sign] at h ⊢ <;> norm_num at h
  strand_add_two_pi k s := by
    rw [sign_zpow_swap]
    have : Complex.exp (j * ((s + 2 * Real.pi : ℝ) : ℂ) / 2 * Complex.I) =
        (-1) ^ j * Complex.exp (j * s / 2 * Complex.I) := by
      rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [this]
    ring

/-- Two points that make an odd number of half turns about each other form a knot, and a link with
two components if the number is even. -/
theorem numCycles_twist (j : ℤ) : numCycles (twist j).perm = if Even j then 2 else 1 := by
  have h2 : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ^ (2 : ℤ) = 1 := by decide
  show numCycles (Equiv.swap 0 1 ^ j : Equiv.Perm (Fin 2)) = _
  obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' j
  · rw [if_pos (even_two_mul i), zpow_mul, h2, one_zpow]
    decide
  · rw [if_neg (by simp), zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    decide

/-- The components of the link of a closed braid are its closed curves. -/
theorem link_apply {n : ℕ} (B : ClosedBraid n) (c : Fin (numCycles B.perm)) (t : ℝ) :
    B.link c t = B.curve (cycleMin B.perm c) t := rfl

theorem curve_eq_imp {n : ℕ} {B : ClosedBraid n} {k l : Fin n} {s t : ℝ}
    (h : B.curve k s = B.curve l t) : ∃ i : ℤ, (B.perm ^ i) k = l ∧
      Function.minimalPeriod B.perm k * s =
        Function.minimalPeriod B.perm l * t + i * (2 * Real.pi) := by
  obtain ⟨hp, i, hi⟩ := cyl_eq_cyl (B.page_fst_pos _ _) (B.page_fst_pos _ _) h
  have hi' := eq_add_of_sub_eq' hi
  rw [hi', apply_add_int_mul_two_pi B.perm B.page B.page_add_two_pi] at hp
  exact ⟨i, B.injective_page _ hp, hi'⟩

/-- A closed curve of a closed braid runs once through each of its points in a period: the number
of turns is the least after which the strand closes up. -/
theorem curve_eq_curve_iff {n : ℕ} (B : ClosedBraid n) (k : Fin n) (s t : ℝ) :
    B.curve k s = B.curve k t ↔ ∃ i : ℤ, s - t = i * (2 * Real.pi) := by
  constructor
  · intro h
    obtain ⟨i, hk, hi⟩ := curve_eq_imp h
    obtain ⟨j, rfl⟩ := minimalPeriod_dvd_of_zpow_apply B.perm k hk
    refine ⟨j, mul_left_cancel₀ (Nat.cast_ne_zero.2 (minimalPeriod_pos B.perm k).ne') ?_⟩
    push_cast at hi
    linear_combination hi
  · rintro ⟨i, hi⟩
    rw [eq_add_of_sub_eq' hi]
    exact (periodic_strandCurve B.perm B.page B.page_add_two_pi k).int_mul i t

/-- The closed curves through two points of a closed braid have a common point only if they run
through the same cycle of points. -/
theorem range_curve_inter_nonempty_iff {n : ℕ} (B : ClosedBraid n) (k l : Fin n) :
    (Set.range (B.curve k) ∩ Set.range (B.curve l)).Nonempty ↔ B.perm.SameCycle k l := by
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, t, h⟩
    obtain ⟨i, hk, -⟩ := curve_eq_imp h.symm
    exact ⟨i, hk⟩
  · rintro ⟨i, rfl⟩
    have hk : (Function.minimalPeriod B.perm k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (minimalPeriod_pos B.perm k).ne'
    refine ⟨_, ⟨i * (2 * Real.pi) / Function.minimalPeriod B.perm k, rfl⟩, 0, ?_⟩
    rw [curve, curve, mul_div_cancel₀ _ hk, mul_zero, ← zero_add (i * (2 * Real.pi)),
      apply_add_int_mul_two_pi B.perm B.page B.page_add_two_pi, cyl_add_int_mul_two_pi]

/-- The link of a closed braid runs around the axis with increasing angle, and the closed braid is
the one that it is. -/
theorem isBraidOf_link {n : ℕ} (B : ClosedBraid n) : B.IsBraidOf B.link :=
  ⟨Braid.ClosedBraid.isBraided_of_strands B.perm B.page B.contDiff_page B.page_fst_pos
      (cycleMin B.perm) B.link fun _ _ => rfl,
    carrier_eq_of_strands B.perm B.page B.page_add_two_pi
      (existsUnique_sameCycle_cycleMin B.perm) B.link fun _ _ => rfl⟩

/-- The link of a closed braid on `n` strands is the closure of an element of the braid group on
`n` strands. -/
theorem exists_isClosure_link {n : ℕ} (B : ClosedBraid n) :
    ∃ β : Braid.BraidGroup n, Braid.IsClosure β B.link := by
  obtain ⟨w, h⟩ := Braid.isClosure_of_confLoop (Equiv.refl (Fin n)) (π := B.perm)
    (r := fun k s => (B.page k s).1) (z := fun k s => (B.page k s).2)
    { contDiff_r := fun k => (B.contDiff_page k).fst
      contDiff_z := fun k => (B.contDiff_page k).snd
      pos := B.page_fst_pos
      inj := fun s k l h h' => B.injective_page s (Prod.ext h h')
      shift_r := fun k s => by rw [B.page_add_two_pi]
      shift_z := fun k s => by rw [B.page_add_two_pi] }
    (cycleMin B.perm) (existsUnique_sameCycle_cycleMin B.perm) B.link fun _ _ => rfl
  exact ⟨_, h⟩

/-- The closed braid with given distances from the axis and heights. -/
def ofConfLoop {n : ℕ} {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (h : Braid.IsConfLoop π r z) : ClosedBraid n where
  perm := π
  strand k s := (-Real.log (r k s) : ℝ) + (z k s : ℝ) * Complex.I
  contDiff_strand k := by
    refine (Complex.ofRealCLM.contDiff.comp ?_).add
      ((Complex.ofRealCLM.contDiff.comp (h.contDiff_z k)).mul contDiff_const)
    exact ((h.contDiff_r k).log fun s => (h.pos k s).ne').neg
  injective_strand s k l hkl := by
    have h1 := congrArg Complex.re hkl
    have h2 := congrArg Complex.im hkl
    simp at h1 h2
    exact h.inj s k l (Real.log_injOn_pos (h.pos k s) (h.pos l s) h1) h2
  strand_add_two_pi k s := by rw [h.shift_r, h.shift_z]

theorem page_ofConfLoop {n : ℕ} {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (h : Braid.IsConfLoop π r z) (k : Fin n) (s : ℝ) :
    (ofConfLoop h).page k s = (r k s, z k s) := by
  simp [page, ofConfLoop, Real.exp_log (h.pos k s)]

/-- **Every link around the axis is a closed braid.** -/
theorem exists_isBraidOf {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (h : L.IsClosedBraidAboutAxis) : ∃ (n : ℕ) (B : ClosedBraid n), B.IsBraidOf L := by
  obtain ⟨d, ρ, ζ, ψ, hψ, hpos, hper, hd, hρ, hζ, hρp, hζp, hρpos, hform⟩ :=
    L.exists_reparam_angular_form h
  obtain ⟨r, z, f, hc, hf, hL⟩ := Braid.exists_confLoop_of_angular_form d ρ ζ
    (L.reparam ψ hψ hpos hper) hd hρ hζ hρp hζp hρpos hform
  let ι : (Σ i : Fin m, Fin (d i)) ≃ Fin (∑ i, d i) := finSigmaFinEquiv
  have hc' := hc.relabel ι
  refine ⟨_, ofConfLoop hc', h, ?_⟩
  rw [← L.carrier_reparam ψ hψ hpos hper,
    carrier_eq_of_strands _ (ofConfLoop hc').page (ofConfLoop hc').page_add_two_pi
      (f := fun c => ι (f c)) (fun a => ?_) (L.reparam ψ hψ hpos hper) fun c t => ?_]
  · obtain ⟨c, hc1, hc2⟩ := hf (ι.symm a)
    exact ⟨c, (Braid.sameCycle_conj_iff ι _ _ _).2 hc1,
      fun c' hc' => hc2 c' ((Braid.sameCycle_conj_iff ι _ _ _).1 hc')⟩
  · rw [hL, page_ofConfLoop]
    show _ = cyl _ (Function.minimalPeriod ((ι.symm.trans _).trans ι) (ι (f c)) * t)
    rw [show Function.minimalPeriod (ofConfLoop hc').perm (ι (f c)) =
      Function.minimalPeriod (Braid.AngularStrands.blockRotate d) (f c) from
        Braid.minimalPeriod_conj ι _ _, Braid.minimalPeriod_conj]
    simp only [Equiv.symm_apply_apply]

/-- The points of the complement of the axis determine the points of a closed braid. -/
theorem strand_eq_of_page_eq {n n' : ℕ} {B : ClosedBraid n} {B' : ClosedBraid n'} {k : Fin n}
    {l : Fin n'} {s : ℝ} (h : B.page k s = B'.page l s) : B.strand k s = B'.strand l s :=
  Complex.ext (neg_injective (Real.exp_injective (congrArg Prod.fst h))) (congrArg Prod.snd h)

/-- The closed braids of one link have the same points in every fibre. -/
theorem exists_strand_eq {n n' m : ℕ} {B : ClosedBraid n} {B' : ClosedBraid n'}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : B.IsBraidOf L) (h' : B'.IsBraidOf L)
    (k : Fin n) (s : ℝ) : ∃ l, B.strand k s = B'.strand l s := by
  have hx : cyl (B.page k s) s ∈ L.carrier := h.2 ▸ ⟨k, s, rfl⟩
  rw [h'.2] at hx
  obtain ⟨l, s', hx⟩ := hx
  obtain ⟨hp, i, hi⟩ := cyl_eq_cyl (B.page_fst_pos k s) (B'.page_fst_pos l s') hx
  refine ⟨(B'.perm ^ (-i)) l, strand_eq_of_page_eq ?_⟩
  rw [hp, ← apply_add_int_mul_two_pi B'.perm B'.page B'.page_add_two_pi]
  congr 1
  push_cast
  linarith

/-- The closed braid of a link around the axis is determined up to the numbering of its points. -/
theorem exists_equiv_of_isBraidOf {n n' m : ℕ} {B : ClosedBraid n} {B' : ClosedBraid n'}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : B.IsBraidOf L)
    (h' : B'.IsBraidOf L) : ∃ e : Fin n ≃ Fin n', ∀ k s, B.strand k s = B'.strand (e k) s := by
  have key : ∀ k, ∃ l, ∀ s, B.strand k s = B'.strand l s := by
    intro k
    obtain ⟨l, hl⟩ := exists_strand_eq h h' k 0
    refine ⟨l, ?_⟩
    have hc : IsClopen {s | B.strand k s = B'.strand l s} := by
      refine ⟨isClosed_eq (B.contDiff_strand k).continuous (B'.contDiff_strand l).continuous, ?_⟩
      have : {s | B.strand k s = B'.strand l s} =
          (⋃ i : {i // i ≠ l}, {s | B.strand k s = B'.strand i s})ᶜ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists,
          Subtype.forall]
        refine ⟨fun e i hi e' => hi (B'.injective_strand s (e'.symm.trans e)), fun e => ?_⟩
        obtain ⟨i, hi⟩ := exists_strand_eq h h' k s
        by_cases hil : i = l
        · exact hil ▸ hi
        · exact absurd hi (e i hil)
      rw [this]
      exact (isClosed_iUnion_of_finite fun i => isClosed_eq (B.contDiff_strand k).continuous
        (B'.contDiff_strand _).continuous).isOpen_compl
    exact Set.eq_univ_iff_forall.1 (hc.eq_univ ⟨0, hl⟩)
  choose e he using key
  refine ⟨Equiv.ofBijective e ⟨fun k l hkl => B.injective_strand 0 ?_, fun l => ?_⟩, he⟩
  · show B.strand k 0 = B.strand l 0
    rw [he, he, hkl]
  · obtain ⟨k, hk⟩ := exists_strand_eq h' h l 0
    exact ⟨k, B'.injective_strand 0 (show B'.strand (e k) 0 = B'.strand l 0 by rw [← he, hk])⟩

/-- A link and its reverse are not both closed braids about the axis. -/
theorem not_isBraidOf_reverse {n n' m : ℕ} {B : ClosedBraid n} {B' : ClosedBraid n'}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)} (h : B.IsBraidOf L) :
    ¬ B'.IsBraidOf L.reverse := by
  intro h'
  have h1 := h.1 0 0
  have h2 := h'.1 0 0
  have e : (L.reverse 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t => L 0 (-t) := rfl
  rw [e, deriv_comp_neg] at h2
  simp only [neg_zero, PiLp.neg_apply] at h2
  linarith

/-- A strand that turns once clockwise about a strand at rest has linking number `-1` with it: the
solid torus is embedded with the right orientation. -/
theorem exists_linkingIntegral_curve : ∃ B : ClosedBraid 2, (∀ s, B.strand 0 s = 0) ∧
    (∀ s, B.strand 1 s = ⟨-Real.log (1 + 1 / 10 * Real.cos s), 1 / 10 * Real.sin s⟩) ∧
    Knot.linkingIntegral (B.curve 0) (B.curve 1) = -(4 * Real.pi) := by
  have hr : ∀ s, 0 < 1 + 1 / 10 * Real.cos s := fun s => by linarith [Real.neg_one_le_cos s]
  let f : ℝ → ℂ := fun s => ⟨-Real.log (1 + 1 / 10 * Real.cos s), 1 / 10 * Real.sin s⟩
  have hf : ∀ s, f s ≠ 0 := by
    intro s h
    have h1 : Real.sin s = 0 := by simpa [f] using congrArg Complex.im h
    have h2 : Real.log (1 + 1 / 10 * Real.cos s) = 0 := neg_eq_zero.1 (congrArg Complex.re h)
    have h3 := Real.eq_one_of_pos_of_log_eq_zero (hr s) h2
    have := Real.sin_sq_add_cos_sq s
    rw [h1, show Real.cos s = 0 by linarith] at this
    norm_num at this
  let B : ClosedBraid 2 := {
    perm := 1
    strand := ![0, f]
    contDiff_strand := Fin.forall_fin_two.2 ⟨contDiff_const,
      Complex.equivRealProdCLM.symm.contDiff.comp (((contDiff_const.add
        (contDiff_const.mul Real.contDiff_cos)).log fun s => (hr s).ne').neg.prodMk
          (contDiff_const.mul Real.contDiff_sin))⟩
    injective_strand := fun s k l h => by
      fin_cases k <;> fin_cases l
      · rfl
      · exact absurd h.symm (hf s)
      · exact absurd h (hf s)
      · rfl
    strand_add_two_pi := Fin.forall_fin_two.2 ⟨fun _ => rfl, fun s => by simp [f]⟩ }
  refine ⟨B, fun _ => rfl, fun _ => rfl, ?_⟩
  have h0 : B.curve 0 = Knot.twistedPair 0 := by
    show _ = Knot.unknotCurve
    funext t
    ext i
    fin_cases i <;> simp [curve, cyl, page, B, Knot.unknotCurve]
  have h1 : B.curve 1 = Knot.twistedPair 1 := by
    show _ = Knot.twistedCurve (1 / 10)
    have h : ∀ t, B.page 1 t = (1 + 1 / 10 * Real.cos t, 1 / 10 * Real.sin t) := fun t =>
      Prod.ext ((congrArg Real.exp (neg_neg _)).trans (Real.exp_log (hr t))) rfl
    funext t
    ext i
    fin_cases i <;> simp [curve, cyl, h, show B.perm = 1 from rfl, Knot.twistedCurve]
  rw [h0, h1, Knot.twistedPair.linkingIntegral_eq_four_pi_mul_linkingNumber (by decide),
    Knot.linkingNumber_twistedPair]
  push_cast
  ring

end Published3.ClosedBraid.Tests

end
