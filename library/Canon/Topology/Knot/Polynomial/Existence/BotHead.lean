import Canon.Topology.Knot.Polynomial.Existence.TopHead

namespace Khovanov.Code
open LinkCode

namespace Params
variable {R : Type*} [CommRing R] (P : Params R)
namespace P4B
open OCode

theorem stdBase_valid' (s : OCode) : s.Valid s.stdBase :=
  Classical.epsilon_spec (valid_exists s)

/-- The value is the self-writhe factor times the normalised value. -/
theorem value_eq_norm (s : OCode) : P.value s = ((P.a ^ s.sw : Rˣ) : R) * P.norm s := by
  rw [norm, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_mul]

/-- The skein relation up to level `n`. -/
theorem skein_le {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ t : OCode, t.card = n → P.IndepAt t) (s : OCode) (hs : s.card ≤ n)
    (hP : s.M.Planar) (c : s.M.C) :
    P.value s = P.value (s.switch c) + (s.sign c : ℤ) * P.z * P.value (s.smooth c) := by
  have hb := stdBase_valid' s
  have hb' := valid_bswitch s _ c hb
  have hP' := planar_switch s c hP
  have hc : (s.switch c).card = s.card := rfl
  rcases hs.lt_or_eq with h | h
  · rw [← ih.indep s h hP _ hb, ih.switch s h hP _ hb c, ih.indep _ (hc ▸ h) hP' _ hb']
  · rw [← hind s h hP _ hb, hsw s h hP _ hb c, hind _ (hc ▸ h) hP' _ hb']

/-- A code with a descending valid base has the stacked value, up to level `n`. -/
theorem value_desc {n : ℕ} (ih : P.IH n) (hind : ∀ t : OCode, t.card = n → P.IndepAt t)
    (s : OCode) (hs : s.card ≤ n) (hP : s.M.Planar) (b : s.Starts) (hb : s.Valid b)
    (hd : s.Desc b) : P.value s = P.stacked s := by
  rw [← valueAt_desc P s b hd]
  rcases hs.lt_or_eq with h | h
  · exact (ih.indep s h hP b hb).symm
  · exact (hind s h hP b hb).symm

/-- The normalised value of a descending code. -/
theorem norm_desc {n : ℕ} (ih : P.IH n) (hind : ∀ t : OCode, t.card = n → P.IndepAt t)
    (s : OCode) (hs : s.card ≤ n) (hP : s.M.Planar) (b : s.Starts) (hb : s.Valid b)
    (hd : s.Desc b) : P.norm s = P.δ ^ (s.ncomp - 1) := by
  rw [norm, value_desc P ih hind s hs hP b hb hd, stacked, ← mul_assoc, ← Units.val_mul,
    ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]

/-- One skein step on the normalised value. -/
theorem norm_step (N : OCode) (g : N.M.C)
    (h : P.value N = P.value (N.switch g) + (N.sign g : ℤ) * P.z * P.value (N.smooth g)) :
    P.norm N = ((P.a ^ ((N.switch g).sw - N.sw) : Rˣ) : R) * P.norm (N.switch g) +
      (N.sign g : ℤ) * P.z * (((P.a ^ ((N.smooth g).sw - N.sw) : Rˣ) : R) *
        P.norm (N.smooth g)) := by
  rw [norm, h, value_eq_norm P (N.switch g), value_eq_norm P (N.smooth g), sub_eq_add_neg,
    sub_eq_add_neg, zpow_add, zpow_add, Units.val_mul, Units.val_mul]
  ring

/-- Generic parallel switching: a graded relation closed under switching a corresponding pair
of crossings, with matching smoothing terms and self-writhe changes, has equal normalised
values. -/
theorem norm_eq_of_rel (Φ : ℕ → OCode → OCode → Prop)
    (h0 : ∀ N N', Φ 0 N N' → P.norm N = P.norm N')
    (hs : ∀ k N N', Φ (k + 1) N N' → Φ k N N' ∨ ∃ (g : N.M.C) (g' : N'.M.C),
      Φ k (N.switch g) (N'.switch g') ∧
      P.value N = P.value (N.switch g) + (N.sign g : ℤ) * P.z * P.value (N.smooth g) ∧
      P.value N' = P.value (N'.switch g') + (N'.sign g' : ℤ) * P.z * P.value (N'.smooth g') ∧
      N'.sign g' = N.sign g ∧ (N.switch g).sw - N.sw = (N'.switch g').sw - N'.sw ∧
      (N.smooth g).sw - N.sw = (N'.smooth g').sw - N'.sw ∧
      P.norm (N.smooth g) = P.norm (N'.smooth g')) :
    ∀ k N N', Φ k N N' → P.norm N = P.norm N' := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ihk =>
    intro N N' h
    rcases hs k N N' h with h | ⟨g, g', hΦ, hv, hv', hsg, h1, h2, h3⟩
    · exact ihk N N' h
    · rw [norm_step P N g hv, norm_step P N' g' hv', hsg, h1, h2, h3, ihk _ _ hΦ]

end P4B

namespace P4B
open OCode

/-- The base ends with the component of the arc, started just after the arc. -/
def ArcLast {N : OCode} (A : N.Arc) (b : N.Starts) : Prop := ∃ b₀, b = b₀ ++ [A.pass A.len]

/-- Number of bad crossings off the arc. -/
def nbad {N : OCode} (A : N.Arc) (b : N.Starts) : ℕ :=
  (Finset.univ.filter fun c => c ∉ A.cross ∧ N.Bad b c).card

end P4B

namespace P4B
open OCode

theorem out_next (s : OCode) (d : s.Leg) : s.o.out (s.next d) = s.o.out d := by
  change s.o.out (s.M.α (d.1, d.2 + 2)) = _
  rw [s.o.edge, s.o.opp, Bool.not_not]

theorem inc_next (s : OCode) (d : s.Leg) : s.Inc (s.next d) ↔ s.Inc d := by
  unfold Inc; rw [out_next]

theorem inc_pow (s : OCode) (d : s.Leg) (k : ℕ) : s.Inc ((s.next ^ k) d) ↔ s.Inc d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, inc_next, ih]

theorem inc_pass {s : OCode} (A : s.Arc) (hA : A.OK) (j : ℕ) : s.Inc (A.pass j) :=
  (inc_pow s _ j).2 hA.1

/-- Every arc admits a valid base ending with its component, started just after the arc. -/
theorem arcLast_exists (N : OCode) (A : N.Arc) (hA : A.OK) : ∃ b, N.Valid b ∧ ArcLast A b := by
  obtain ⟨b, h1, h2, h3⟩ := valid_exists N
  set m := A.pass A.len
  refine ⟨b.filter (fun e => ¬ N.next.SameCycle e m) ++ [m], ⟨?_, ?_, ?_⟩, _, rfl⟩
  · intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact h1 d (List.mem_filter.1 hd).1
    · rw [List.mem_singleton.1 hd]; exact inc_pass A hA _
  · refine List.pairwise_append.2 ⟨h2.filter _, List.pairwise_singleton _ _, ?_⟩
    intro a ha c hc
    rw [List.mem_singleton.1 hc]
    simpa using (List.mem_filter.1 ha).2
  · intro d hd
    obtain ⟨e, he, hed⟩ := h3 d hd
    by_cases hem : N.next.SameCycle e m
    · exact ⟨m, List.mem_append_right _ (List.mem_singleton_self _), hem.symm.trans hed⟩
    · exact ⟨e, List.mem_append_left _ (List.mem_filter.2 ⟨he, by simpa using hem⟩), hed⟩

end P4B

namespace P4B
open OCode

section oiso
variable {s t : OCode} (e : OIso s.o t.o)

theorem next_leg (d : s.Leg) : t.next (e.leg d) = e.leg (s.next d) := by
  have h := e.toIso.α_leg (d.1, d.2 + 2)
  change t.M.α (e.e d.1, d.2 + e.r d.1 + 2) = e.leg (s.M.α (d.1, d.2 + 2))
  rw [← h]
  simp only [Iso.leg, add_right_comm]

theorem pow_leg (k : ℕ) (d : s.Leg) : (t.next ^ k) (e.leg d) = e.leg ((s.next ^ k) d) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, next_leg, ← Equiv.Perm.mul_apply,
      ← pow_succ']

theorem sameCycle_leg (d d' : s.Leg) :
    t.next.SameCycle (e.leg d) (e.leg d') ↔ s.next.SameCycle d d' := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [pow_leg] at hk
    exact ⟨k, by simpa using e.toIso.legEquiv.injective hk⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by simpa using (pow_leg e k d).trans (congrArg e.leg hk)⟩

theorem inc_leg (d : s.Leg) : t.Inc (e.leg d) ↔ s.Inc d := by
  unfold Inc; rw [Iso.leg, e.out_eq]

theorem leg_r (c : s.M.C) (i : ZMod 4) :
    ((e.e c, i) : t.Leg) = e.leg (c, i - e.r c) := by
  simp [Iso.leg]

theorem underIn_leg (c : s.M.C) : t.underIn (e.e c) = e.leg (s.underIn c) := by
  have h0 := e.out_eq c (0 - e.r c)
  rw [sub_add_cancel] at h0
  unfold underIn; rw [h0]
  rcases e.r_even c with h | h
  · rw [h, sub_zero]
    split_ifs <;> simp [Iso.leg, h]
  · have h2 := s.o.opp c 0
    rw [h, show (0 : ZMod 4) - 2 = 0 + 2 by decide, h2]
    have hr : e.toIso.r c = 2 := h
    cases hb : s.o.out (c, 0) <;> simp [Iso.leg, hr]
    decide

theorem overIn_leg (c : s.M.C) : t.overIn (e.e c) = e.leg (s.overIn c) := by
  have h0 := e.out_eq c (1 - e.r c)
  rw [sub_add_cancel] at h0
  unfold overIn; rw [h0]
  rcases e.r_even c with h | h
  · rw [h, sub_zero]
    split_ifs <;> simp [Iso.leg, h]
  · have h2 := s.o.opp c 1
    rw [h, show (1 : ZMod 4) - 2 = 1 + 2 by decide, h2]
    have hr : e.toIso.r c = 2 := h
    cases hb : s.o.out (c, 1) <;> simp [Iso.leg, hr] <;>
      decide

theorem self_leg (c : s.M.C) : t.Self (e.e c) ↔ s.Self c := by
  unfold Self; rw [underIn_leg, overIn_leg, sameCycle_leg]

end oiso

/-- Oriented isomorphisms keep the self-writhe. -/
theorem sw_oiso (s t : OCode) (e : OIso s.o t.o) : s.sw = t.sw := by
  unfold sw
  refine Finset.sum_nbij' e.e e.e.symm ?_ ?_ ?_ ?_ ?_
  · intro c hc; simpa [self_leg e] using hc
  · intro c hc
    have := (self_leg e (e.e.symm c)).1 (by simpa using hc)
    simpa using this
  · intro c _; simp
  · intro c _; simp
  · intro c _; rw [OCode.sign, OCode.sign, e.sign_eq]

/-- Oriented isomorphisms keep the number of components. -/
theorem ncomp_oiso (s t : OCode) (e : OIso s.o t.o) : s.ncomp = t.ncomp := by
  unfold ncomp ncycles
  rw [← e.free_eq]
  congr 1
  have hf : (Finset.univ.filter t.Inc) = (Finset.univ.filter s.Inc).map
      e.toIso.legEquiv.toEmbedding := by
    ext x
    obtain ⟨d, rfl⟩ := e.toIso.legEquiv.surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
    rw [Iso.legEquiv_apply]; exact inc_leg e d
  have hg : ∀ d : s.Leg, (Finset.univ.filter fun y => t.next.SameCycle (e.leg d) y) =
      (Finset.univ.filter fun y => s.next.SameCycle d y).map e.toIso.legEquiv.toEmbedding := by
    intro d
    ext x
    obtain ⟨d', rfl⟩ := e.toIso.legEquiv.surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
    rw [Iso.legEquiv_apply]; exact sameCycle_leg e d d'
  rw [hf, Finset.map_eq_image, Finset.image_image]
  have : ((fun d => Finset.univ.filter fun y => t.next.SameCycle d y) ∘
      e.toIso.legEquiv.toEmbedding) = (Finset.map e.toIso.legEquiv.toEmbedding) ∘
      (fun d => Finset.univ.filter fun y => s.next.SameCycle d y) := by
    funext d; exact hg d
  rw [this, ← Finset.image_image, Finset.card_image_of_injective _ (Finset.map_injective _)]

end P4B

namespace P4B
open OCode

theorem exists_pow_lt (s : OCode) {x y : s.Leg} (h : s.next.SameCycle x y) :
    ∃ k < 4 * s.card + 1, (s.next ^ k) x = y := by
  by_cases hx : x ∈ s.next.support
  · obtain ⟨i, hi, hxy⟩ := h.exists_pow_eq_of_mem_support hx
    refine ⟨i, lt_of_lt_of_le hi ?_, hxy⟩
    have := Finset.card_le_univ (s.next.cycleOf x).support
    rw [Fintype.card_prod, ZMod.card] at this
    unfold card; omega
  · rw [Equiv.Perm.notMem_support] at hx
    exact ⟨0, by omega, (h.eq_of_left hx).symm ▸ rfl⟩

theorem findIdx_range_le {K k : ℕ} {p : ℕ → Bool} (_hk : k < K) (h : p k = true) :
    (List.range K).findIdx p ≤ k := by
  by_contra hlt
  have := List.not_of_lt_findIdx (Nat.lt_of_not_le hlt)
  simp [h] at this

theorem findIdx_range_spec {K : ℕ} {p : ℕ → Bool} (h : (List.range K).findIdx p < K) :
    p ((List.range K).findIdx p) = true := by
  have h' : (List.range K).findIdx p < (List.range K).length := by simpa using h
  have := List.findIdx_getElem (w := h')
  simpa using this

theorem findIdx_range_le_len (K : ℕ) (p : ℕ → Bool) : (List.range K).findIdx p ≤ K := by
  simpa using List.findIdx_le_length (xs := List.range K) (p := p)

theorem pow_apply_pow (s : OCode) (a c : ℕ) (x : s.Leg) :
    (s.next ^ a) ((s.next ^ c) x) = (s.next ^ (a + c)) x := by
  rw [pow_add, Equiv.Perm.mul_apply]

theorem inc_overIn (s : OCode) (c : s.M.C) : s.Inc (s.overIn c) := by
  unfold Inc overIn
  have := s.o.opp c 1
  split_ifs with h
  · rw [show ((3 : ZMod 4)) = 1 + 2 by decide, this, h]; rfl
  · simpa using h

/-- For a base ending just after a bottom arc, no crossing of the arc is bad. -/
theorem not_bad_of_bottom (N : OCode) (A : N.Arc) (hA : A.IsBottom) (b : N.Starts)
    (hb : N.Valid b) (hl : ArcLast A b) (c : N.M.C) (hc : c ∈ A.cross) : ¬ N.Bad b c := by
  obtain ⟨b₀, rfl⟩ := hl
  obtain ⟨hOK, hbot⟩ := hA
  obtain ⟨j, hj, hju, hjo⟩ := hbot c hc
  set m := A.pass A.len with hm
  set K := 4 * N.card + 1 with hK
  have hb0 : ∀ e ∈ b₀, ¬ N.next.SameCycle e m := by
    have := (List.pairwise_append.1 hb.2.1).2.2
    intro e he; exact this e he m (List.mem_singleton_self _)
  have hpass : ∀ i, A.pass i = (N.next ^ i) A.start := fun _ => rfl
  have hmj : (N.next ^ (A.len - j)) (A.pass j) = m := by
    rw [hpass, pow_apply_pow, Nat.sub_add_cancel hj.le]; rfl
  have hum : N.next.SameCycle m (N.underIn c) := by
    rw [← hju, ← hmj]; exact (Equiv.Perm.sameCycle_pow_left).2 (Equiv.Perm.SameCycle.refl _ _)
  have hidx : ∀ d, N.next.SameCycle m d →
      (b₀ ++ [m]).findIdx (fun e => decide (N.next.SameCycle e d)) = b₀.length := by
    intro d hd
    rw [List.findIdx_append]
    have h0 : b₀.findIdx (fun e => decide (N.next.SameCycle e d)) = b₀.length :=
      List.findIdx_eq_length.2 fun x hx => by
        simpa using fun h => hb0 x hx (h.trans hd.symm)
    rw [h0, if_neg (lt_irrefl _), List.findIdx_singleton, if_pos (by simpa using hd)]
    simp
  have hget : ∀ d, (b₀ ++ [m]).getD b₀.length d = m := by
    intro d; simp [List.getD_eq_getElem?_getD]
  obtain ⟨ku0, hku0, hku0'⟩ := exists_pow_lt N hum
  set ku := (List.range K).findIdx (fun k => decide ((N.next ^ k) m = N.underIn c)) with hku
  have hkuK : ku < K := lt_of_le_of_lt (findIdx_range_le hku0 (by simpa using hku0')) hku0
  have hkuE : (N.next ^ ku) m = N.underIn c := by simpa using findIdx_range_spec hkuK
  set q := (A.len - j) + ku with hq
  have hqm : (N.next ^ q) m = m := by
    rw [hq, ← pow_apply_pow, hkuE, ← hju, hmj]
  have hqs : (N.next ^ q) A.start = A.start := by
    have h1 : (N.next ^ A.len) ((N.next ^ q) A.start) = (N.next ^ A.len) A.start := by
      rw [pow_apply_pow, add_comm, ← pow_apply_pow]; exact hqm
    exact (N.next ^ A.len).injective h1
  have hqlen : A.len ≤ q := by
    by_contra hlt
    have := hOK.2 q (by omega) 0 (by omega) (by rw [hpass, hqs]; rfl)
    omega
  have hpq : ∀ i, (N.next ^ (q - A.len + i)) m = A.pass i := by
    intro i
    rw [hm, hpass, hpass, pow_apply_pow, show q - A.len + i + A.len = i + q by omega,
      ← pow_apply_pow, hqs]
  have hkuq : ku = q - A.len + j := by omega
  simp only [OCode.Bad, OCode.rank, not_lt]
  rw [hidx _ hum, hget, ← hK, ← hku]
  by_cases hom : N.next.SameCycle m (N.overIn c)
  · rw [hidx _ hom, hget]
    obtain ⟨ko0, hko0, hko0'⟩ := exists_pow_lt N hom
    set ko := (List.range K).findIdx (fun k => decide ((N.next ^ k) m = N.overIn c)) with hko
    have hkoK : ko < K := lt_of_le_of_lt (findIdx_range_le hko0 (by simpa using hko0')) hko0
    have hkoE : (N.next ^ ko) m = N.overIn c := by simpa using findIdx_range_spec hkoK
    have hper : Function.IsPeriodicPt N.next q m := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]; exact hqm
    have hmod : (N.next ^ (ko % q)) m = N.overIn c := by
      rw [← Equiv.Perm.iterate_eq_pow, hper.iterate_mod_apply, Equiv.Perm.iterate_eq_pow, hkoE]
    have hqpos : 0 < q := by omega
    have hkoq : ko < q := by
      have h1 : ko ≤ ko % q :=
        findIdx_range_le (lt_of_le_of_lt (Nat.mod_le _ _) hkoK) (by simpa using hmod)
      exact lt_of_le_of_lt h1 (Nat.mod_lt _ hqpos)
    have : ko ≤ ku := by
      by_contra hlt
      push Not at hlt
      have hi := hpq (ko - (q - A.len))
      rw [show q - A.len + (ko - (q - A.len)) = ko by omega, hkoE] at hi
      have := hjo _ (by omega) hi.symm
      omega
    show _ + _ ≤ _ + _
    omega
  · obtain ⟨e, he, hed⟩ := hb.2.2 _ (inc_overIn N c)
    have he0 : e ∈ b₀ := by
      rcases List.mem_append.1 he with h | h
      · exact h
      · rw [List.mem_singleton.1 h] at hed; exact absurd hed hom
    have hlt : (b₀ ++ [m]).findIdx (fun x => decide (N.next.SameCycle x (N.overIn c))) <
        b₀.length := by
      rw [List.findIdx_append]
      have h1 : b₀.findIdx (fun x => decide (N.next.SameCycle x (N.overIn c))) < b₀.length :=
        List.findIdx_lt_length_of_exists ⟨e, he0, by simpa using hed⟩
      rw [if_pos h1]; exact h1
    have h2 := findIdx_range_le_len K
      (fun k => decide ((N.next ^ k) ((b₀ ++ [m]).getD ((b₀ ++ [m]).findIdx
        (fun x => decide (N.next.SameCycle x (N.overIn c)))) (N.overIn c)) = N.overIn c))
    have h3 : ((b₀ ++ [m]).findIdx (fun x => decide (N.next.SameCycle x (N.overIn c))) + 1) *
        K ≤ b₀.length * K := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at h3
    omega

end P4B

namespace P4B
open OCode

section switch
variable (N : OCode) (g : N.M.C)

theorem turn_shift2 (k : ZMod 4) (d : N.Leg) :
    N.M.turn g k (N.shift2 d) = N.shift2 (N.M.turn g k d) := by
  obtain ⟨c, i⟩ := d
  change N.M.turn g k (c, i + 2) = ((N.M.turn g k (c, i)).1, (N.M.turn g k (c, i)).2 + 2)
  unfold LinkCode.turn; split_ifs <;> simp [add_right_comm]

theorem next_switch (d : N.Leg) :
    (N.switch g).next (N.M.turn g 1 d) = N.M.turn g 1 (N.next d) := by
  change N.M.turn g 1 (N.M.α (N.M.turn g (-1) (N.shift2 (N.M.turn g 1 d)))) = _
  rw [← turn_shift2, LinkCode.turn_neg_turn]; rfl

theorem pow_next_switch (k : ℕ) (d : N.Leg) :
    ((N.switch g).next ^ k) (N.M.turn g 1 d) = N.M.turn g 1 ((N.next ^ k) d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change (N.switch g).next (((N.switch g).next ^ k) (N.M.turn g 1 d)) =
      N.M.turn g 1 (N.next ((N.next ^ k) d))
    rw [ih]; exact next_switch N g _

theorem turn_inj {d e : N.Leg} (h : N.M.turn g 1 d = N.M.turn g 1 e) : d = e := by
  have := congrArg (N.M.turn g (-1)) h
  rwa [LinkCode.turn_neg_turn, LinkCode.turn_neg_turn] at this

theorem sameCycle_switch (d e : N.Leg) :
    (N.switch g).next.SameCycle (N.M.turn g 1 d) (N.M.turn g 1 e) ↔ N.next.SameCycle d e := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [pow_next_switch] at hk
    exact ⟨k, by simpa using turn_inj N g hk⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by simpa using (pow_next_switch N g k d).trans (congrArg _ hk)⟩

theorem out_switch (d : N.Leg) : (N.switch g).o.out (N.M.turn g 1 d) = N.o.out d := by
  change N.o.out (N.M.turn g (-1) (N.M.turn g 1 d)) = _
  rw [LinkCode.turn_neg_turn]

theorem inc_switch (d : N.Leg) : (N.switch g).Inc (N.M.turn g 1 d) ↔ N.Inc d := by
  unfold Inc; rw [out_switch]

theorem turn_ne (c : N.M.C) (hc : c ≠ g) (i : ZMod 4) : N.M.turn g 1 (c, i) = (c, i) := by
  unfold LinkCode.turn; simp [hc]

theorem out_switch_ne (c : N.M.C) (hc : c ≠ g) (i : ZMod 4) :
    (N.switch g).o.out (c, i) = N.o.out (c, i) := by
  have := out_switch N g (c, i)
  rwa [turn_ne N g c hc] at this

theorem underIn_switch (c : N.M.C) (hc : c ≠ g) :
    (N.switch g).underIn c = N.M.turn g 1 (N.underIn c) := by
  unfold underIn; rw [out_switch_ne N g c hc]
  split_ifs <;> exact (turn_ne N g c hc _).symm

theorem overIn_switch (c : N.M.C) (hc : c ≠ g) :
    (N.switch g).overIn c = N.M.turn g 1 (N.overIn c) := by
  unfold overIn; rw [out_switch_ne N g c hc]
  split_ifs <;> exact (turn_ne N g c hc _).symm

theorem turn_self (i : ZMod 4) : N.M.turn g 1 (g, i) = (g, i + 1) := by
  unfold LinkCode.turn; simp

theorem underIn_switch_self : (N.switch g).underIn g = N.M.turn g 1 (N.overIn g) := by
  have h0 : (N.switch g).o.out (g, 0) = !N.o.out (g, 1) := by
    have h1 := out_switch N g (g, 3)
    rw [turn_self, show (3 : ZMod 4) + 1 = 0 by decide] at h1
    exact h1.trans (by rw [show (3 : ZMod 4) = 1 + 2 by decide, N.o.opp])
  have e1 : (N.switch g).underIn g =
      if (N.switch g).o.out (g, 0) then ((g, 2) : N.Leg) else (g, 0) := rfl
  rw [e1, h0]
  unfold overIn
  cases N.o.out (g, 1) <;>
    simp only [Bool.not_true, Bool.not_false, if_true, if_false, turn_self,
      Bool.false_eq_true] <;> exact Prod.ext rfl (by dsimp only; decide)

theorem overIn_switch_self : (N.switch g).overIn g = N.M.turn g 1 (N.underIn g) := by
  have h0 : (N.switch g).o.out (g, 1) = N.o.out (g, 0) := by
    have h1 := out_switch N g (g, 0)
    rw [turn_self, zero_add] at h1
    exact h1
  have e1 : (N.switch g).overIn g =
      if (N.switch g).o.out (g, 1) then ((g, 3) : N.Leg) else (g, 1) := rfl
  rw [e1, h0]
  unfold underIn
  cases N.o.out (g, 0) <;>
    simp only [if_true, if_false, turn_self, Bool.false_eq_true] <;>
    exact Prod.ext rfl (by dsimp only; decide)

theorem findIdx_bswitch (b : N.Starts) (d : N.Leg) (d' : (N.switch g).Leg)
    (hd : d' = N.M.turn g 1 d) :
    (N.bswitch b g).findIdx (fun e => decide ((N.switch g).next.SameCycle e d')) =
      b.findIdx (fun e => decide (N.next.SameCycle e d)) := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    have h : (N.switch g).next.SameCycle (N.M.turn g 1 x) d' ↔ N.next.SameCycle x d := by
      rw [hd]; exact sameCycle_switch N g x d
    change List.findIdx _ ((N.M.turn g 1 x : (N.switch g).Leg) :: N.bswitch b g) = _
    refine List.findIdx_cons.trans (Eq.trans ?_ List.findIdx_cons.symm)
    have hb : ∀ y : (N.switch g).Leg, y = N.M.turn g 1 x →
        decide ((N.switch g).next.SameCycle y d') = decide (N.next.SameCycle x d) := by
      intro y hy; subst hy; exact decide_eq_decide.2 h
    exact congrArg₂ (fun a n => bif a then 0 else n + 1) (hb _ rfl) ih

theorem getD_bswitch (b : N.Starts) (i : ℕ) (d : N.Leg) :
    (N.bswitch b g).getD i (N.M.turn g 1 d) = N.M.turn g 1 (b.getD i d) := by
  unfold bswitch; exact List.getD_map b d (N.M.turn g 1)

theorem rank_switch (b : N.Starts) (d : N.Leg) :
    (N.switch g).rank (N.bswitch b g) (N.M.turn g 1 d) = N.rank b d := by
  unfold rank
  have hcard : (N.switch g).card = N.card := rfl
  simp only [hcard]
  rw [findIdx_bswitch N g b d (N.M.turn g 1 d) (by rfl), getD_bswitch]
  congr 2
  funext k
  rw [pow_next_switch]
  simp only [decide_eq_decide]
  exact ⟨turn_inj N g, fun h => congrArg (N.M.turn g 1) h⟩

theorem bad_switch (b : N.Starts) (c : N.M.C) (hc : c ≠ g) :
    (N.switch g).Bad (N.bswitch b g) c ↔ N.Bad b c := by
  unfold Bad; rw [underIn_switch N g c hc, overIn_switch N g c hc, rank_switch, rank_switch]

theorem not_bad_switch_self (b : N.Starts) (h : N.Bad b g) :
    ¬ (N.switch g).Bad (N.bswitch b g) g := by
  unfold Bad at *
  rw [underIn_switch_self, overIn_switch_self, rank_switch, rank_switch]
  omega

/-- The arc carried along a crossing change. -/
def swArc (A : N.Arc) : (N.switch g).Arc := ⟨N.M.turn g 1 A.start, A.len⟩

theorem swArc_pass (A : N.Arc) (j : ℕ) : (swArc N g A).pass j = N.M.turn g 1 (A.pass j) :=
  pow_next_switch N g j A.start

theorem mem_cross {s : OCode} (A : s.Arc) (c : s.M.C) :
    c ∈ A.cross ↔ ∃ j < A.len, (A.pass j).1 = c := by
  simp [Arc.cross, Arc.passes]

theorem mem_swArc_cross (A : N.Arc) (c : N.M.C) : c ∈ (swArc N g A).cross ↔ c ∈ A.cross := by
  refine (mem_cross (swArc N g A) c).trans
    ((exists_congr fun j => and_congr_right fun _ => ?_).trans (mem_cross A c).symm)
  rw [swArc_pass, LinkCode.turn_fst]
  exact Iff.rfl

theorem swArc_bottom (A : N.Arc) (hA : A.IsBottom) (hg : g ∉ A.cross) :
    (swArc N g A).IsBottom := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hA
  refine ⟨⟨(inc_switch N g _).2 h1, fun i hi j hj h => h2 i hi j hj ?_⟩, ?_⟩
  · rw [swArc_pass, swArc_pass] at h; exact turn_inj N g h
  · intro c hc
    replace hc := (mem_swArc_cross N g A c).1 hc
    have hcg : c ≠ g := fun h => hg (h ▸ hc)
    obtain ⟨j, hj, hju, hjo⟩ := h3 c hc
    refine ⟨j, hj, ?_, fun i hi h => hjo i hi ?_⟩
    · rw [swArc_pass, hju, underIn_switch N g c hcg]
    · rw [swArc_pass, overIn_switch N g c hcg] at h; exact turn_inj N g h

theorem swArc_closed (A : N.Arc) (hc : A.Closed) : (swArc N g A).Closed := by
  unfold Arc.Closed at *
  rw [swArc_pass]
  exact congrArg _ hc

theorem swArc_last (A : N.Arc) (b : N.Starts) (hl : ArcLast A b) :
    ArcLast (swArc N g A) (N.bswitch b g) := by
  obtain ⟨b₀, rfl⟩ := hl
  refine ⟨b₀.map (N.M.turn g 1), ?_⟩
  rw [swArc_pass]
  exact List.map_append

theorem swArc_nbad (A : N.Arc) (hg : g ∉ A.cross) (b : N.Starts) (h : N.Bad b g) :
    nbad (swArc N g A) (N.bswitch b g) + 1 = nbad A b := by
  have key : nbad (swArc N g A) (N.bswitch b g) =
      ((Finset.univ.filter fun c => c ∉ A.cross ∧ N.Bad b c).erase g).card := by
    unfold nbad
    refine Finset.card_nbij' (fun c => c) (fun c => c) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Finset.coe_erase] at hc ⊢
      obtain ⟨hc1, hc2⟩ := hc
      have hcg : c ≠ g := fun e => not_bad_switch_self N g b h (e ▸ hc2)
      exact ⟨⟨(mem_swArc_cross N g A c).not.1 hc1, (bad_switch N g b c hcg).1 hc2⟩, hcg⟩
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hc ⊢
      obtain ⟨⟨hc1, hc2⟩, hcg⟩ := hc
      exact ⟨(mem_swArc_cross N g A c).not.2 hc1, (bad_switch N g b c hcg).2 hc2⟩
  rw [key, Finset.card_erase_add_one (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, h⟩)]
  rfl

end switch

end P4B

namespace P4B
open OCode

section switchsw
variable (N : OCode) (g : N.M.C)

theorem self_switch (c : N.M.C) : (N.switch g).Self c ↔ N.Self c := by
  unfold Self
  by_cases hc : c = g
  · subst hc
    rw [underIn_switch_self, overIn_switch_self, sameCycle_switch]
    exact Equiv.Perm.sameCycle_comm
  · rw [underIn_switch N g c hc, overIn_switch N g c hc, sameCycle_switch]

theorem sign_switch_ne (c : N.M.C) (hc : c ≠ g) : (N.switch g).sign c = N.sign c := by
  simp only [OCode.sign, LinkCode.sign, out_switch_ne N g c hc]

theorem out_switch_self (i : ZMod 4) : (N.switch g).o.out (g, i + 1) = N.o.out (g, i) := by
  have h := out_switch N g (g, i)
  rw [turn_self] at h
  exact h

theorem sign_switch_self : (N.switch g).sign g = -N.sign g := by
  have hs0 : (N.switch g).o.out (g, 0) = !N.o.out (g, 1) := by
    have h := out_switch_self N g 3
    rw [show (3 : ZMod 4) + 1 = 0 by decide] at h
    exact h.trans (by rw [show (3 : ZMod 4) = 1 + 2 by decide, N.o.opp])
  have hs1 : (N.switch g).o.out (g, 1) = N.o.out (g, 0) := by
    have h := out_switch_self N g 0
    rw [zero_add] at h
    exact h
  have hs3 : (N.switch g).o.out (g, 3) = !N.o.out (g, 0) := by
    have h := out_switch_self N g 2
    rw [show (2 : ZMod 4) + 1 = 3 by decide] at h
    exact h.trans (by rw [show (2 : ZMod 4) = 0 + 2 by decide, N.o.opp])
  have h3 : N.o.out (g, 3) = !N.o.out (g, 1) := by
    rw [show (3 : ZMod 4) = 1 + 2 by decide, N.o.opp]
  simp only [OCode.sign, LinkCode.sign]
  rw [hs0]
  cases hu : N.o.out (g, 0) <;> cases hv : N.o.out (g, 1) <;>
    simp [hs1, hs3, h3, hu, hv]

theorem sw_term (c : N.M.C) :
    ((N.switch g).sign c : ℤ) = (N.sign c : ℤ) - if c = g then 2 * (N.sign c : ℤ) else 0 := by
  by_cases hc : c = g
  · subst hc
    rw [if_pos rfl, sign_switch_self]
    push_cast; ring
  · rw [if_neg hc, sign_switch_ne N g c hc, sub_zero]

/-- A crossing change lowers the self-writhe by twice the sign of a changed self-crossing. -/
theorem sw_switch : (N.switch g).sw = N.sw - if N.Self g then 2 * (N.sign g : ℤ) else 0 := by
  have h1 : (N.switch g).sw = ∑ c ∈ Finset.univ.filter N.Self,
      ((N.sign c : ℤ) - if c = g then 2 * (N.sign c : ℤ) else 0) := by
    unfold sw
    refine Finset.sum_nbij' (fun c => c) (fun c => c) (fun c hc => ?_) (fun c hc => ?_)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun c _ => sw_term N g c)
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (self_switch N g c).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2⟩)
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (self_switch N g c).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2⟩)
  rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [sw]

end switchsw

end P4B

end Params

end Khovanov.Code
