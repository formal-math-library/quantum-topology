import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Closed

namespace Khovanov.Code
open LinkCode

namespace KParams
variable {R : Type*} [CommRing R] (P : KParams R)

namespace BaseMove
open OCode

/-- The stacked value after switching a self-crossing. -/
theorem stacked_switch (s : OCode) (c : s.M.C) (hc : s.Self c) :
    P.stacked (s.switch c) = ((P.a ^ (s.sw - 2 * (s.sign c : ℤ)) : Rˣ) : R) *
      P.δ ^ (s.ncomp - 1) := by
  rw [stacked, Params.P5A.sw_switch s c hc, Params.P5A.ncomp_switch]

/-- The value is `a ^ swU` times the normalised value. -/
theorem value_eq_norm (M : LinkCode) : P.value M = ((P.a ^ M.swU : Rˣ) : R) * P.norm M := by
  rw [norm, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_mul]

/-- The oriented smoothing at the over pass of a self-crossing starting a descending base. -/
theorem value_smooth_ori {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n)
    (hP : s.M.Planar) (b : s.Starts) (hb : s.Valid b) (hd : s.Desc b) (j : ℕ)
    (hj : j < b.length) (x : s.M.C) (hx : s.Self x) (ho : b[j] = s.overIn x) :
    P.value (s.M.smooth x (decide (s.sign x = -1))) =
      ((P.a ^ (s.sw - (s.sign x : ℤ)) : Rˣ) : R) * P.δ ^ s.ncomp := by
  obtain ⟨b₀, hv₀, hd₀⟩ := Params.P5A.smooth_desc_base s b hb hd j hj x hx ho
  have hcard : (s.smooth x).card < n := by
    have h1 : (s.smooth x).card = s.card - 1 := LinkCode.card_smooth s.M x _
    have h2 : 0 < s.card := Fintype.card_pos_iff.2 ⟨x⟩
    omega
  have e := ih.indep (s.smooth x).M hcard (Params.planar_smooth s x hP) (s.smooth x).o b₀ hv₀
  change P.value (s.smooth x).M = _
  rw [← e, P.valueAt_desc _ b₀ hd₀, stacked, Params.P5A.sw_smooth s hP b hb hd j hj x hx ho,
    Params.P5A.ncomp_smooth s x hx, Nat.add_sub_cancel]

/-- The skein identity behind the base move, the smoothings given by `L`
(`L (decide (ε = -1))` is the oriented one). -/
theorem step_eq (k : ℤ) (N : ℕ) (ε : ℤˣ) (L : Bool → R)
    (h₁ : L (decide (ε = -1)) = ((P.a ^ (k - (ε : ℤ)) : Rˣ) : R) * P.δ ^ (N + 1))
    (h₂ : L (!decide (ε = -1)) = ((P.a ^ (k - (ε : ℤ)) : Rˣ) : R) * P.δ ^ N) :
    ((P.a ^ k : Rˣ) : R) * P.δ ^ N = P.κ * (((P.a ^ (k - 2 * (ε : ℤ)) : Rˣ) : R) * P.δ ^ N) +
      P.z * (L false - P.κ * L true) := by
  have hr := P.rel
  have hk := P.κκ
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h₁' : L false = _ := h₁
    have h₂' : L true = _ := h₂
    rw [h₁', h₂']
    have e1 : P.a ^ k = P.a ^ (k - 1) * P.a := by rw [← zpow_add_one, sub_add_cancel]
    have e2 : P.a ^ (k - 2 * ((1 : ℤˣ) : ℤ)) = P.a ^ (k - 1) * P.a⁻¹ := by
      rw [← zpow_sub_one]; congr 1; push_cast; ring
    rw [e1, e2, show k - ((1 : ℤˣ) : ℤ) = k - 1 by simp]
    push_cast
    linear_combination (((P.a ^ (k - 1) : Rˣ) : R) * P.δ ^ N) * hr
  · have h₁' : L true = _ := h₁
    have h₂' : L false = _ := h₂
    rw [h₁', h₂']
    have e1 : P.a ^ k = P.a ^ (k + 1) * P.a⁻¹ := by rw [← zpow_sub_one, add_sub_cancel_right]
    have e2 : P.a ^ (k - 2 * ((-1 : ℤˣ) : ℤ)) = P.a ^ (k + 1) * P.a := by
      rw [← zpow_add_one]; congr 1; push_cast; ring
    rw [e1, e2, show k - ((-1 : ℤˣ) : ℤ) = k + 1 by simp]
    push_cast
    set u := ((P.a ^ (k + 1) : Rˣ) : R)
    set i := ((P.a⁻¹ : Rˣ) : R)
    linear_combination (-(P.κ * u * P.δ ^ N)) * hr + ((P.z * u - u * i) * P.δ ^ N) * hk

/-- An orientation of a splice from a labelling of the legs reversed along edges, across the
connection and between opposite legs off `S`. -/
def spliceOrient (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
    (hok : M.ConnOK S conn) (f : M.C × ZMod 4 → Bool) (hα : ∀ d, f (M.α d) = !f d)
    (hopp : ∀ c i, c ∉ S → f (c, i + 2) = !f (c, i))
    (hc : ∀ d, d.1 ∈ S → f (conn d) = !f d) : (M.splice S conn).Orientation where
  out d := f (d.1.1, d.2)
  opp c i := hopp c.1 i c.2
  edge d := by
    obtain ⟨n, hn, hk⟩ := (M.spliceα_eq_iff S conn d _).1 rfl
    change f ((M.spliceα S conn d).1.1, (M.spliceα S conn d).2) = _
    have hc' : ∀ e : M.C × ZMod 4, e.1 ∈ S → f (M.effConn S conn e) = !f e := by
      intro e he
      rw [M.effConn_of_mem S conn hok e he]; exact hc e he
    have step : ∀ k ≤ n, f ((M.walk S conn ^ (k + 1)) (d.1.1, d.2)) = !f (d.1.1, d.2) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [zero_add, pow_one, walk_apply, M.effConn_of_not_mem S conn _ d.1.2, hα]
      | succ k ih =>
        intro hkn
        rw [pow_succ', Equiv.Perm.mul_apply, walk_apply, hα, hc' _ (hk k (by omega)),
          Bool.not_not, ih (by omega)]
    rw [← step n le_rfl, hn]

/-- Whether the edge of a leg runs on the half of the component of `x` through its over pass. -/
def onB (s : OCode) (x : s.M.C) (e : s.Leg) : Bool :=
  decide ((Params.P5C.sig s x).SameCycle (s.overIn x) (if s.Inc e then e else s.M.α e))

/-- The orientation of `s` reversed on the half through the over pass of `x`. -/
def fB (s : OCode) (x : s.M.C) (e : s.Leg) : Bool := xor (s.o.out e) (onB s x e)

theorem onB_α (s : OCode) (x : s.M.C) (e : s.Leg) : onB s x (s.M.α e) = onB s x e := by
  unfold onB
  by_cases h : s.Inc e
  · have h' : ¬ s.Inc (s.M.α e) := by
      unfold OCode.Inc at h ⊢; rw [s.o.edge, h]; decide
    rw [if_neg h', if_pos h, s.M.α_α]
  · have h' : s.Inc (s.M.α e) := by
      unfold OCode.Inc at h ⊢; rw [s.o.edge]; simpa using h
    rw [if_pos h', if_neg h]

theorem add_two_two (i : ZMod 4) : i + 2 + 2 = i := by
  rw [add_assoc]; exact add_eq_left.2 (by decide)

theorem onB_opp (s : OCode) (x : s.M.C) (c : s.M.C) (i : ZMod 4) (hc : c ≠ x) :
    onB s x (c, i + 2) = onB s x (c, i) := by
  unfold onB
  have hsig : ∀ j : ZMod 4, s.M.α (c, j + 2) = Params.P5C.sig s x (c, j) := fun j =>
    (Params.P5C.sig_ne s x (c, j) hc).symm
  by_cases h : s.Inc (c, i)
  · have h' : ¬ s.Inc (c, i + 2) := by
      unfold OCode.Inc at h ⊢; rw [s.o.opp, h]; decide
    rw [if_neg h', if_pos h, hsig]
    exact decide_eq_decide.2 Equiv.Perm.sameCycle_apply_right
  · have h' : s.Inc (c, i + 2) := by
      unfold OCode.Inc at h ⊢; rw [s.o.opp]; simpa using h
    rw [if_pos h', if_neg h]
    have e : s.M.α (c, i) = Params.P5C.sig s x (c, i + 2) := by rw [← hsig, add_two_two]
    rw [e]
    exact decide_eq_decide.2 Equiv.Perm.sameCycle_apply_right.symm

theorem fB_α (s : OCode) (x : s.M.C) (e : s.Leg) : fB s x (s.M.α e) = !fB s x e := by
  unfold fB; rw [onB_α, s.o.edge]; cases s.o.out e <;> cases onB s x e <;> rfl

theorem fB_opp (s : OCode) (x : s.M.C) (c : s.M.C) (i : ZMod 4) (hc : c ≠ x) :
    fB s x (c, i + 2) = !fB s x (c, i) := by
  unfold fB; rw [onB_opp s x c i hc, s.o.opp]
  cases s.o.out (c, i) <;> cases onB s x (c, i) <;> rfl

theorem smoothConn_not (b : Bool) (i : ZMod 4) : smoothConn (!b) i = smoothConn b i + 2 := by
  revert i; cases b <;> decide

theorem fB_conn (s : OCode) (x : s.M.C) (hx : s.Self x) (d : s.Leg)
    (hd : d.1 ∈ ({x} : Finset s.M.C)) :
    fB s x (d.1, smoothConn (!decide (s.sign x = -1)) d.2) = !fB s x d := by
  rw [Finset.mem_singleton] at hd
  obtain ⟨c, i⟩ := d
  simp only at hd
  subst hd
  have hn := Params.P5C.not_sameCycle_uv hx
  have ht : (c, smoothConn (!decide (s.sign c = -1)) i) = Params.P5C.tau s c (c, i) := by
    rw [Params.P5C.tau_apply, Params.P5C.tauF, if_pos rfl, smoothConn_not]; rfl
  rw [ht]
  obtain ⟨t1, t2, t3, t4⟩ := Params.P5C.tau_local s c
  have hiu := Params.P5C.underIn_inc s c
  have hiv := Params.P5C.overIn_inc s c
  have hu : fB s c (s.underIn c) = false := by
    unfold fB onB
    rw [if_pos hiu, hiu]
    simpa using fun h => hn h.symm
  have hv : fB s c (s.overIn c) = true := by
    unfold fB onB
    rw [if_pos hiv, hiv]
    simpa using Equiv.Perm.SameCycle.refl _ _
  have hu' : fB s c ((s.underIn c).1, (s.underIn c).2 + 2) = false := by
    have ho : s.o.out ((s.underIn c).1, (s.underIn c).2 + 2) = true := by
      rw [s.o.opp]; simpa [OCode.Inc] using hiu
    have hα : s.M.α ((s.underIn c).1, (s.underIn c).2 + 2) = Params.P5C.sig s c (s.overIn c) := by
      change _ = s.next (Params.P5C.tau s c (s.overIn c))
      rw [t2]; rfl
    unfold fB onB
    rw [if_neg (by simp [OCode.Inc, ho]), ho, hα]
    simpa using Equiv.Perm.SameCycle.refl _ _
  have hv' : fB s c ((s.overIn c).1, (s.overIn c).2 + 2) = true := by
    have ho : s.o.out ((s.overIn c).1, (s.overIn c).2 + 2) = true := by
      rw [s.o.opp]; simpa [OCode.Inc] using hiv
    have hα : s.M.α ((s.overIn c).1, (s.overIn c).2 + 2) = Params.P5C.sig s c (s.underIn c) := by
      change _ = s.next (Params.P5C.tau s c (s.underIn c))
      rw [t1]; rfl
    unfold fB onB
    rw [if_neg (by simp [OCode.Inc, ho]), ho, hα]
    simpa using fun h => hn h.symm
  rcases Params.P5C.legs_at s c i with h | h | h | h <;> rw [h]
  · rw [t1, hu, hv]; rfl
  · rw [t2, hu, hv]; rfl
  · rw [t3, hu', hv']; rfl
  · rw [t4, hu', hv']; rfl

/-- The orientation of the non-oriented smoothing at a self-crossing `x`: that of `s`, reversed
on the half through the over pass of `x`. -/
def oOther (s : OCode) (x : s.M.C) (hx : s.Self x) :
    (s.M.smooth x (!decide (s.sign x = -1))).Orientation :=
  spliceOrient s.M {x} _ (s.M.connOK_smooth x _) (fB s x) (fB_α s x)
    (fun c i hc => fB_opp s x c i (by simpa using hc)) (fB_conn s x hx)

/-- Crossings other than `x` with both passes on one cycle of the oriented smoothing at `x`. -/
def D0 (s : OCode) (x : s.M.C) (c : s.M.C) : Prop :=
  c ≠ x ∧ (Params.P5C.sig s x).SameCycle (s.underIn c) (s.overIn c)

/-- Crossings other than `x` with their passes on the two halves of the component of `x`. -/
def Dx (s : OCode) (x : s.M.C) (c : s.M.C) : Prop :=
  c ≠ x ∧ (((Params.P5C.sig s x).SameCycle (s.overIn x) (s.underIn c) ∧
      (Params.P5C.sig s x).SameCycle (s.underIn x) (s.overIn c)) ∨
    ((Params.P5C.sig s x).SameCycle (s.underIn x) (s.underIn c) ∧
      (Params.P5C.sig s x).SameCycle (s.overIn x) (s.overIn c)))

instance (s : OCode) (x : s.M.C) : DecidablePred (D0 s x) := fun _ => by
  unfold D0; infer_instance

instance (s : OCode) (x : s.M.C) : DecidablePred (Dx s x) := fun _ => by
  unfold Dx; infer_instance

/-- The self-writhe split at a self-crossing `x`: `x`, one-cycle crossings, crossings between
the halves. -/
theorem sw_split (s : OCode) (x : s.M.C) (hx : s.Self x) :
    s.sw = (s.sign x : ℤ) + ∑ c ∈ Finset.univ.filter (D0 s x), (s.sign c : ℤ) +
      ∑ c ∈ Finset.univ.filter (Dx s x), (s.sign c : ℤ) := by
  have hn := Params.P5C.not_sameCycle_uv hx
  unfold OCode.sw
  simp only [Finset.sum_filter]
  rw [show (s.sign x : ℤ) = ∑ c, if c = x then (s.sign c : ℤ) else 0 by simp,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hcx : c = x
  · subst hcx; simp [hx, D0, Dx]
  · have hs := Params.P5C.self_split hx c
    have hA0 : D0 s x c ↔ (Params.P5C.sig s x).SameCycle (s.underIn c) (s.overIn c) :=
      and_iff_right hcx
    have hB0 : Dx s x c ↔ _ := and_iff_right hcx
    rw [if_neg hcx, zero_add]
    by_cases hA : D0 s x c <;> by_cases hB : Dx s x c
    · exfalso
      rcases hB0.1 hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hn (h2.trans ((hA0.1 hA).symm.trans h1.symm))
      · exact hn (h1.trans ((hA0.1 hA).trans h2.symm))
    · rw [if_pos (hs.2 (Or.inl (hA0.1 hA))), if_pos hA, if_neg hB, add_zero]
    · rw [if_pos (hs.2 (Or.inr (hB0.1 hB))), if_neg hA, if_pos hB, zero_add]
    · rw [if_neg (fun h => ((hs.1 h).elim (fun h' => hA (hA0.2 h'))
        fun h' => hB (hB0.2 h'))), if_neg hA, if_neg hB, add_zero]

/-- The self-writhe of the oriented smoothing at `x` sums over the one-cycle crossings. -/
theorem sw_smooth_split (s : OCode) (x : s.M.C) :
    (s.smooth x).sw = ∑ c ∈ Finset.univ.filter (D0 s x), (s.sign c : ℤ) := by
  unfold OCode.sw
  rw [show Finset.univ.filter (D0 s x) = Finset.univ.filter (fun c => c ≠ x ∧
      (Params.P5C.sig s x).SameCycle (s.underIn c) (s.overIn c)) from
    Finset.filter_congr fun _ _ => Iff.rfl, ← Params.P5C.sum_smooth]
  exact Finset.sum_congr (Finset.filter_congr fun c _ => Params.P5C.self_smooth s x c)
    fun _ _ => rfl

/-- On a descending base started at the over pass of `x`, the crossings between the halves have
signs summing to zero. -/
theorem sum_Dx_zero (s : OCode) (hP : s.M.Planar) (b : s.Starts) (hb : s.Valid b)
    (hd : s.Desc b) (j : ℕ) (hj : j < b.length) (x : s.M.C) (hx : s.Self x)
    (ho : b[j] = s.overIn x) : ∑ c ∈ Finset.univ.filter (Dx s x), (s.sign c : ℤ) = 0 := by
  have h1 := sw_split s x hx
  have h2 := sw_smooth_split s x
  have h3 := Params.P5A.sw_smooth s hP b hb hd j hj x hx ho
  omega

/-- A crossing of the non-oriented smoothing changes sign iff its two strands lie on different
halves. -/
theorem sign_oOther (s : OCode) (x : s.M.C) (hx : s.Self x)
    (c : (s.M.smooth x (!decide (s.sign x = -1))).C) :
    (s.M.smooth x (!decide (s.sign x = -1))).sign (oOther s x hx) c =
      if onB s x (s.underIn c.1) = onB s x (s.overIn c.1) then s.sign c.1 else -s.sign c.1 := by
  have hc : c.1 ≠ x := by simpa using c.2
  have e2 : onB s x (c.1, 2) = onB s x (c.1, 0) := onB_opp s x c.1 0 hc
  have e3 : onB s x (c.1, 3) = onB s x (c.1, 1) := onB_opp s x c.1 1 hc
  have o3 : s.o.out (c.1, 3) = !s.o.out (c.1, 1) := s.o.opp c.1 1
  change (if fB s x (c.1, if fB s x (c.1, 0) then 3 else 1) then 1 else -1) = _
  simp only [OCode.underIn, OCode.overIn, OCode.sign, LinkCode.sign, fB]
  by_cases hu : s.o.out (c.1, 0) <;> by_cases hv : s.o.out (c.1, 1) <;>
    by_cases hbu : onB s x (c.1, 0) <;> by_cases hbv : onB s x (c.1, 1) <;>
    simp [hu, hv, hbu, hbv, o3, e2, e3]

theorem onB_inc (s : OCode) (x : s.M.C) (e : s.Leg) (h : s.Inc e) :
    onB s x e = decide ((Params.P5C.sig s x).SameCycle (s.overIn x) e) := by
  unfold onB; rw [if_pos h]

section other
variable (s : OCode) (x : s.M.C)

/-- The exchange at `x` of the non-oriented smoothing. -/
def tau2F (d : s.Leg) : s.Leg :=
  if d.1 = x then (x, smoothConn (Params.P5C.sb s x) d.2) else d

theorem tau2F_inv : Function.Involutive (tau2F s x) := by
  intro d
  unfold tau2F
  by_cases h : d.1 = x
  · have key : ∀ b i, smoothConn b (smoothConn b i) = i := by decide
    simp only [h, if_true, key]
    exact Prod.ext h.symm rfl
  · simp [h]

/-- The exchange at `x` of the non-oriented smoothing, as a permutation. -/
def tau2 : Equiv.Perm s.Leg := (tau2F_inv s x).toPerm _

/-- The successor with the non-oriented exchange at `x`. -/
def sig2 : Equiv.Perm s.Leg := s.next * tau2 s x

theorem sig2_ne (d : s.Leg) (h : d.1 ≠ x) : sig2 s x d = s.next d := by
  change s.next (tau2F s x d) = _
  rw [tau2F, if_neg h]

/-- Legs of the non-oriented smoothing as legs of `s`. -/
def emb2 (d : (s.M.smooth x (!decide (s.sign x = -1))).C × ZMod 4) : s.Leg := (d.1.1, d.2)

theorem emb2_inj {d e : (s.M.smooth x (!decide (s.sign x = -1))).C × ZMod 4}
    (h : emb2 s x d = emb2 s x e) : d = e := by
  unfold emb2 at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (Subtype.ext h1) h2

theorem emb2_ne (d : (s.M.smooth x (!decide (s.sign x = -1))).C × ZMod 4) :
    (emb2 s x d).1 ≠ x := by
  have := d.1.2; simpa [emb2] using this

/-- The strand successor of the non-oriented smoothing is the first return of `sig2`. -/
theorem smooth2_next (d : (s.M.smooth x (!decide (s.sign x = -1))).C × ZMod 4) :
    ∃ n, emb2 s x ((s.M.smooth x (!decide (s.sign x = -1))).strand d) =
      (sig2 s x ^ (n + 1)) (emb2 s x d) ∧
      ∀ k < n, ((sig2 s x ^ (k + 1)) (emb2 s x d)).1 = x := by
  obtain ⟨n, hn, hk⟩ := (LinkCode.spliceα_eq_iff s.M {x}
    (fun d => (d.1, smoothConn (!decide (s.sign x = -1)) d.2)) (d.1, d.2 + 2) _).1 rfl
  have key : ∀ k ≤ n, (s.M.walk {x}
      (fun d => (d.1, smoothConn (!decide (s.sign x = -1)) d.2)) ^ (k + 1))
      (d.1.1, d.2 + 2) = (sig2 s x ^ (k + 1)) (emb2 s x d) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [zero_add, pow_one, pow_one, LinkCode.walk_apply,
        LinkCode.effConn_of_not_mem _ _ _ _ d.1.2, sig2_ne s x _ (emb2_ne s x d)]
      rfl
    | succ k ih =>
      intro hkn
      have hm := hk k (by omega)
      rw [ih (by omega)] at hm
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), LinkCode.walk_apply,
        LinkCode.effConn_of_mem _ _ _ (LinkCode.connOK_smooth _ _ _) _ hm,
        pow_succ' (sig2 s x) (k + 1), Equiv.Perm.mul_apply]
      rw [Finset.mem_singleton] at hm
      change _ = s.M.α ((tau2F s x _).1, (tau2F s x _).2 + 2)
      rw [tau2F, if_pos hm]
      simp only [hm, smoothConn_not]
      rfl
  refine ⟨n, ?_, fun k hk' => ?_⟩
  · rw [← key n le_rfl]
    exact hn.symm
  · have := hk k hk'
    rw [key k (by omega)] at this
    simpa using this

/-- Strand cycles of the non-oriented smoothing are the cycles of `sig2` away from `x`. -/
theorem sameCycle_smooth2 (d e : (s.M.smooth x (!decide (s.sign x = -1))).C × ZMod 4) :
    (s.M.smooth x (!decide (s.sign x = -1))).strand.SameCycle d e ↔
      (sig2 s x).SameCycle (emb2 s x d) (emb2 s x e) := by
  constructor
  · intro h
    suffices H : ∀ n : ℕ, (sig2 s x).SameCycle (emb2 s x d)
        (emb2 s x (((s.M.smooth x (!decide (s.sign x = -1))).strand ^ n) d)) by
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      exact H n
    intro n
    induction n with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨m, hm, _⟩ :=
        smooth2_next s x (((s.M.smooth x (!decide (s.sign x = -1))).strand ^ n) d)
      rw [hm]
      exact ih.trans (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    induction n using Nat.strong_induction_on generalizing d with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [pow_zero, Equiv.Perm.one_apply] at hn
        rw [emb2_inj s x hn]
      · obtain ⟨m, hm, hk⟩ := smooth2_next s x d
        have hle : m + 1 ≤ n := by
          by_contra hlt
          have := hk (n - 1) (by omega)
          rw [Nat.sub_add_cancel hpos, hn] at this
          exact emb2_ne s x e this
        have h2 : (sig2 s x ^ (n - (m + 1)))
            (emb2 s x ((s.M.smooth x (!decide (s.sign x = -1))).strand d)) = emb2 s x e := by
          rw [hm, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hn]
        have h1 : (s.M.smooth x (!decide (s.sign x = -1))).strand.SameCycle d
            ((s.M.smooth x (!decide (s.sign x = -1))).strand d) := ⟨1, by simp⟩
        exact Equiv.Perm.SameCycle.trans h1
          (ih _ (by omega) _ ⟨((n - (m + 1) : ℕ) : ℤ), by rw [zpow_natCast]; exact h2⟩ h2)

/-- An incoming leg, reversed when it lies on the half through the over pass of `x`. -/
def lg (e : s.Leg) : s.Leg := if onB s x e then Params.P5C.opp e else e

variable {s x} (hx : s.Self x)
include hx

omit hx in
theorem sig2_u : sig2 s x (s.underIn x) =
    Params.P5C.opp (Params.P5C.w s x (Params.P5C.per s x - 1)) := by
  have ht := (Params.P5C.tau_local s x).1
  have hu : (s.underIn x).1 = x := Params.P5C.underIn_fst s x
  rw [Params.P5C.tau_apply, Params.P5C.tauF, if_pos hu] at ht
  have h2 : tau2F s x (s.underIn x) = Params.P5C.opp (s.overIn x) := by
    rw [tau2F, if_pos hu, ← ht]
    simp only [Params.P5C.opp, add_two_two]
  have hp := Params.P5C.per_pos s x
  have hw : s.overIn x = s.next (Params.P5C.w s x (Params.P5C.per s x - 1)) := by
    rw [Params.P5C.w_succ, Nat.sub_add_cancel hp, Params.P5C.w_per]
  change s.next (tau2F s x _) = _
  rw [h2, hw, Params.P5C.next_opp_next]

theorem sig2_back {j : ℕ} (hj : Params.P5C.rr s x < j) (hj' : j + 1 < Params.P5C.per s x) :
    sig2 s x (Params.P5C.opp (Params.P5C.w s x (j + 1))) = Params.P5C.opp (Params.P5C.w s x j) := by
  rw [sig2_ne s x (Params.P5C.opp _) (Params.P5C.w_ne_x hx (by omega) hj' (by omega)),
    ← Params.P5C.w_succ,
    Params.P5C.next_opp_next]

theorem sig2_fwd {j : ℕ} (hj : 1 ≤ j) (hj' : j < Params.P5C.rr s x) :
    sig2 s x (Params.P5C.w s x j) = Params.P5C.w s x (j + 1) := by
  have := Params.P5C.rr_lt hx
  rw [sig2_ne s x _ (Params.P5C.w_ne_x hx (by omega) (by omega) (by omega)), Params.P5C.w_succ]

theorem reach_fwd (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ Params.P5C.rr s x) :
    (sig2 s x).SameCycle (Params.P5C.w s x 1) (Params.P5C.w s x i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact (ih hi (by omega)).trans ⟨1, by rw [zpow_one, sig2_fwd hx hi (by omega)]⟩

theorem reach_back (m : ℕ) (i : ℕ) (hi : Params.P5C.rr s x < i)
    (hm : i + 1 + m = Params.P5C.per s x) :
    (sig2 s x).SameCycle (Params.P5C.w s x 1) (Params.P5C.opp (Params.P5C.w s x i)) := by
  induction m generalizing i with
  | zero =>
    have hr := Params.P5C.rr_pos hx
    have e : i = Params.P5C.per s x - 1 := by omega
    subst e
    refine (reach_fwd hx _ hr le_rfl).trans ⟨1, ?_⟩
    rw [zpow_one, Params.P5C.w_rr hx, sig2_u]
  | succ m ih =>
    exact (ih (i + 1) (by omega) (by omega)).trans ⟨1, by rw [zpow_one, sig2_back hx hi (by omega)]⟩

theorem lg_on {a : s.Leg} (ha : s.Inc a) (hax : a.1 ≠ x)
    (hC : s.next.SameCycle (s.overIn x) a) :
    (sig2 s x).SameCycle (Params.P5C.w s x 1) (lg s x a) := by
  obtain ⟨i, hi, rfl⟩ := Params.P5C.w_of_sameCycle s x hC
  have hi0 : i ≠ 0 := fun h => hax (by rw [h, Params.P5C.w_zero, Params.P5C.overIn_fst])
  have hir : i ≠ Params.P5C.rr s x := fun h => hax (by rw [h, Params.P5C.w_rr hx,
    Params.P5C.underIn_fst])
  have hh := (Params.P5C.half_w hx hi).2
  unfold lg
  rw [onB_inc s x _ ha]
  by_cases hlt : i < Params.P5C.rr s x
  · rw [if_neg (by rw [decide_eq_true_iff, hh, not_not]; exact ⟨by omega, by omega⟩)]
    exact reach_fwd hx i (by omega) hlt.le
  · rw [if_pos (by rw [decide_eq_true_iff, hh]; exact fun h => by omega)]
    exact reach_back hx (Params.P5C.per s x - 1 - i) i (by omega) (by omega)

theorem off_sig2 {a : s.Leg} (ha : s.Inc a) (hc : ¬ s.next.SameCycle (s.overIn x) a) (k : ℕ) :
    (sig2 s x ^ k) a = (s.next ^ k) a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih,
      sig2_ne s x _ (Params.P5C.off_cycle hx ha hc k).1, ← Equiv.Perm.mul_apply, ← pow_succ']

theorem lg_off {a : s.Leg} (ha : s.Inc a) (hc : ¬ s.next.SameCycle (s.overIn x) a) :
    lg s x a = a := by
  unfold lg
  rw [onB_inc s x _ ha, if_neg]
  simp only [decide_eq_true_eq]
  intro h
  obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
  exact hc (hk ▸ (Params.P5C.sig_orbit hx (Params.P5C.overIn_inc s x) k).2)

theorem not_off_sig2 {a : s.Leg} (ha : s.Inc a) (hc : ¬ s.next.SameCycle (s.overIn x) a)
    (h : (sig2 s x).SameCycle a (Params.P5C.w s x 1)) : False := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [off_sig2 hx ha hc k] at hk
  apply hc
  have h1 : s.next.SameCycle (s.overIn x) (Params.P5C.w s x 1) := ⟨1, by simp [Params.P5C.w]⟩
  have h2 : s.next.SameCycle a (Params.P5C.w s x 1) := ⟨k, by rw [zpow_natCast]; exact hk⟩
  exact h1.trans h2.symm

theorem sameCycle_lg {a a' : s.Leg} (ha : s.Inc a) (ha' : s.Inc a') (hax : a.1 ≠ x)
    (hax' : a'.1 ≠ x) :
    (sig2 s x).SameCycle (lg s x a) (lg s x a') ↔ s.next.SameCycle a a' := by
  by_cases hc : s.next.SameCycle (s.overIn x) a <;>
    by_cases hc' : s.next.SameCycle (s.overIn x) a'
  · exact ⟨fun _ => hc.symm.trans hc',
      fun _ => (lg_on hx ha hax hc).symm.trans (lg_on hx ha' hax' hc')⟩
  · rw [lg_off hx ha' hc']
    exact ⟨fun h => absurd ((lg_on hx ha hax hc).trans h).symm (not_off_sig2 hx ha' hc'),
      fun h => absurd (hc.trans h) hc'⟩
  · rw [lg_off hx ha hc]
    exact ⟨fun h => absurd (h.trans (lg_on hx ha' hax' hc').symm) (not_off_sig2 hx ha hc),
      fun h => absurd (hc'.trans h.symm) hc⟩
  · rw [lg_off hx ha hc, lg_off hx ha' hc']
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [off_sig2 hx ha hc k] at hk
      exact ⟨k, by rw [zpow_natCast]; exact hk⟩
    · intro h
      obtain ⟨k, hk⟩ := (Params.P5C.sameCycle_iff_pow a a').1 h
      exact ⟨k, by rw [zpow_natCast, off_sig2 hx ha hc k, hk]⟩

theorem emb2_underIn (c : (s.M.smooth x (!decide (s.sign x = -1))).C) :
    emb2 s x ((⟨_, oOther s x hx⟩ : OCode).underIn c) = lg s x (s.underIn c.1) := by
  have hc : c.1 ≠ x := by simpa using c.2
  have e2 : onB s x (c.1, 2) = onB s x (c.1, 0) := onB_opp s x c.1 0 hc
  have h22 : (2 : ZMod 4) + 2 = 0 := by decide
  have hout : ∀ i, (oOther s x hx).out (c, i) = fB s x (c.1, i) := fun i => rfl
  simp only [OCode.underIn, hout, emb2, lg, fB, Params.P5C.opp]
  by_cases h0 : s.o.out (c.1, 0) <;> by_cases hb : onB s x (c.1, 0) <;>
    simp [h0, hb, e2, h22]

theorem emb2_overIn (c : (s.M.smooth x (!decide (s.sign x = -1))).C) :
    emb2 s x ((⟨_, oOther s x hx⟩ : OCode).overIn c) = lg s x (s.overIn c.1) := by
  have hc : c.1 ≠ x := by simpa using c.2
  have e3 : onB s x (c.1, 1 + 2) = onB s x (c.1, 1) := onB_opp s x c.1 1 hc
  have h3 : (1 : ZMod 4) + 2 = 3 := by decide
  have h32 : (3 : ZMod 4) + 2 = 1 := by decide
  rw [h3] at e3
  have hout : ∀ i, (oOther s x hx).out (c, i) = fB s x (c.1, i) := fun i => rfl
  simp only [OCode.overIn, hout, emb2, lg, fB, Params.P5C.opp]
  by_cases h0 : s.o.out (c.1, 1) <;> by_cases hb : onB s x (c.1, 1) <;>
    simp [h0, hb, e3, h3, h32]

theorem self_oOther (c : (s.M.smooth x (!decide (s.sign x = -1))).C) :
    (⟨_, oOther s x hx⟩ : OCode).Self c ↔ s.Self c.1 := by
  have hc : c.1 ≠ x := by simpa using c.2
  unfold OCode.Self
  change (s.M.smooth x _).strand.SameCycle _ _ ↔ _
  rw [sameCycle_smooth2, emb2_underIn hx, emb2_overIn hx]
  exact sameCycle_lg hx (Params.P5C.underIn_inc s _) (Params.P5C.overIn_inc s _)
    (by rwa [Params.P5C.underIn_fst]) (by rwa [Params.P5C.overIn_fst])

end other

/-- The normalised value is invariant under isomorphism below the level. -/
theorem norm_iso_lt {n : ℕ} (ih : P.IH n) (M M' : LinkCode) (hM : M.card < n)
    (hMP : M.Planar) (hM'P : M'.Planar) (e : Iso M M') : P.norm M = P.norm M' := by
  obtain ⟨o⟩ := orientation_nonempty M
  have hsw : M'.swU = M.swU := by
    rw [← sw_eq_swU M o, ← sw_eq_swU M' (ArcRepl.orient e o)]
    exact Params.P2.sw_oiso (ArcRepl.oisoOrient e o)
  unfold norm
  rw [hsw, P.value_iso_lt ih M M' hM hMP hM'P e]

/-- A code with a descending base normalises to the unlink value. -/
theorem norm_desc {n : ℕ} (ih : P.IH n) (t : OCode) (ht : t.card < n) (hP : t.M.Planar)
    (b : t.Starts) (hb : t.Valid b) (hd : t.Desc b) : P.norm t.M = P.δ ^ (t.ncomp - 1) := by
  have e := ih.indep t.M ht hP t.o b hb
  rw [P.valueAt_desc t b hd] at e
  unfold norm
  rw [← e, stacked, ← sw_eq_swU t.M t.o, ← mul_assoc, ← Units.val_mul, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, one_mul]

/-- A top arc can be erased, up to the normalisation. -/
theorem norm_erase_topU {n : ℕ} (ih : P.IH n) (N : OCode) (hN : N.card < n) (A : N.Arc)
    (hA : A.IsTop) (hP : N.M.Planar) (he : (N.erase A.cross).M.Planar) :
    P.norm N.M = P.norm (N.M.erase A.cross) := by
  cases hm : A.mark with
  | none =>
    obtain ⟨U, hU, hC, hUc⟩ := Params.U1.closed_of_mark_none N A hA hm
    have := ih.ctop N hN hP U hU hC
    rwa [hUc] at this
  | some d =>
    have hN' : (N.erase A.cross).card < n := by
      show Fintype.card (N.M.erase A.cross).C < _
      rw [LinkCode.card_erase]; exact lt_of_le_of_lt (Nat.sub_le _ _) hN
    let A' : (N.erase A.cross).Arc := ⟨d, 0⟩
    have hA'c : ∀ c, c ∉ A'.cross := fun c hc => by
      obtain ⟨j, hj, _⟩ := (Params.U1.mem_cross _ A' c).1 hc
      exact absurd hj (Nat.not_lt_zero _)
    refine ih.top N (N.erase A.cross) hN hN' hP he A A' hA
      ⟨⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, fun c hc => absurd hc (hA'c c)⟩
      ⟨(Params.U1.eraseNil _ A'.cross hA'c).toIso, ?_⟩
    · obtain ⟨j, hj⟩ := Params.U1.mark_some N A d hm
      show N.o.out (d.1.1, d.2) = false
      rw [hj]; exact (Params.U1.inc_pow N A.start j).2 hA.1.1
    · rw [hm, Params.U1.mark_len_zero _ A' rfl (hA'c _)]
      simp only [Params.U1.eraseNil, OIso.ofLegEquiv, Iso.ofLegEquiv, A']
      exact congrArg some (Prod.ext rfl (add_zero d.2))

/-- Erasing a closed top component off `x` commutes with smoothing `x`, on normalised values. -/
theorem norm_other_erase {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card ≤ n)
    (hP : s.M.Planar) (U : s.Arc) (hU : U.IsTop) (hC : U.Closed) (hpos : 0 < U.len)
    (x : s.M.C) (hx : x ∉ U.cross) (y : Bool) :
    P.norm (s.M.smooth x y) = P.norm ((s.M.erase U.cross).smooth ⟨x, hx⟩ y) := by
  have hsm : (s.M.smooth x y).card < n := lt_of_lt_of_le (ArcRepl.card_smooth_lt s.M x y) hs
  have hPs : (s.M.smooth x y).Planar := Params.P3.planar_smooth_code _ _ _ hP
  have hE : (s.erase U.cross).M.Planar := Params.P3.planar_erase_closed U hP hC
  obtain ⟨o', V, -, hVC, htop, -, hmem, -⟩ := ClosedComp.lift_closed s U hU.1 hC hpos x hx y
  have h1 : P.norm (s.M.smooth x y) = P.norm ((s.M.smooth x y).erase V.cross) :=
    ih.ctop ⟨_, o'⟩ hsm hPs V (htop hU) hVC
  obtain ⟨ι⟩ := ClosedComp.iso_smooth_erase s.M x y U.cross hx V.cross hmem
  have hle : ((s.M.smooth x y).erase V.cross).card < n :=
    lt_of_le_of_lt (Params.P4A.card_erase_le ⟨_, o'⟩ V.cross) hsm
  rw [h1]
  exact norm_iso_lt P ih _ _ hle (Params.P3.planar_erase_closed V hPs hVC)
    (Params.P3.planar_smooth_code _ _ _ hE) ι

/-- Erasing crossings from a code with a descending base keeps a descending base. -/
theorem desc_erase (s : OCode) (S : Finset s.M.C) (b : s.Starts) (hb : s.Valid b)
    (hd : s.Desc b) :
    (s.erase S).Valid (b.filterMap (Params.U4X.fr s S)) ∧
      (s.erase S).Desc (b.filterMap (Params.U4X.fr s S)) :=
  ⟨Params.U4X.valid_erase s S b hb, fun c h =>
    hd c.1 ((Params.U4X.bad_erase s S b hb.2.2 c.1 c.2).1 h)⟩

/-- A kept start stays a start of the erased base. -/
theorem overIn_mem_erase (s : OCode) (S : Finset s.M.C) (b : s.Starts) (x : s.M.C)
    (hx : x ∉ S) (h : s.overIn x ∈ b) :
    (s.erase S).overIn ⟨x, hx⟩ ∈ b.filterMap (Params.U4X.fr s S) := by
  refine List.mem_filterMap.2 ⟨s.overIn x, h, ?_⟩
  rw [← Params.U4X.ι_overIn s S x hx, Params.U4X.fr_ι]

/-- The first component of a descending base is a closed top arc off every self-crossing
of a later component. -/
theorem first_top (s : OCode) (d : s.Leg) (l : s.Starts) (hb : s.Valid (d :: l))
    (hd : s.Desc (d :: l)) (x : s.M.C) (hx : s.Self x) (hxl : s.overIn x ∈ l) :
    (⟨d, Function.minimalPeriod s.next d⟩ : s.Arc).IsTop ∧
      (⟨d, Function.minimalPeriod s.next d⟩ : s.Arc).Closed ∧
      0 < Function.minimalPeriod s.next d ∧
      x ∉ (⟨d, Function.minimalPeriod s.next d⟩ : s.Arc).cross := by
  refine ⟨Params.U2.top_of_first s d l hb _ le_rfl fun c _ => hd c,
    Params.U1.pow_period s d, Params.U1.period_pos s d, fun hxU => ?_⟩
  obtain ⟨k, -, hk⟩ := (Params.U1.mem_cross s _ x).1 hxU
  have hinc : s.o.out ((s.next ^ k) d) = false :=
    (Params.U1.inc_pow s d k).2 (hb.1 d (List.mem_cons_self ..))
  have h0 : s.next.SameCycle d ((s.next ^ k) d) :=
    Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
  have hsc : s.next.SameCycle d (s.overIn x) := by
    have hk' : ((s.next ^ k) d).1 = x := hk
    rcases ClosedComp.inc_cases s _ hinc with h | h <;> rw [hk'] at h
    · rw [h] at h0; exact h0.trans hx
    · rwa [h] at h0
  exact (List.rel_of_pairwise_cons hb.2.1 hxl) hsc

section kink

/-- Walks conjugate by a permutation preserving `S` close the same number of loops. -/
theorem loopOrbits_of_conj (M : LinkCode) (S : Finset M.C)
    (conn₁ conn₂ : M.C × ZMod 4 → M.C × ZMod 4) (σ : Equiv.Perm (M.C × ZMod 4))
    (hσ : ∀ z, (σ z).1 ∈ S ↔ z.1 ∈ S) (h : M.walk S conn₁ = σ * M.walk S conn₂ * σ⁻¹) :
    M.loopOrbits S conn₁ = M.loopOrbits S conn₂ := by
  have hsc : ∀ a b, (M.walk S conn₁).SameCycle (σ a) (σ b) ↔
      (M.walk S conn₂).SameCycle a b := by
    intro a b
    rw [h, Equiv.Perm.sameCycle_conj]
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  unfold loopOrbits
  have hF : (Finset.univ.filter fun d => ∀ e, (M.walk S conn₁).SameCycle d e → e.1 ∈ S) =
      (Finset.univ.filter fun d => ∀ e, (M.walk S conn₂).SameCycle d e → e.1 ∈ S).map
        σ.toEmbedding := by
    ext z
    obtain ⟨d, rfl⟩ := σ.surjective z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
    constructor
    · intro h' e he
      rw [← hσ]; exact h' _ ((hsc d e).2 he)
    · intro h' e he
      obtain ⟨e, rfl⟩ := σ.surjective e
      rw [hσ]; exact h' e ((hsc d e).1 he)
  have horb : ∀ d, (Finset.univ.filter fun e => (M.walk S conn₁).SameCycle (σ d) e) =
      (Finset.univ.filter fun e => (M.walk S conn₂).SameCycle d e).map σ.toEmbedding := by
    intro d
    ext z
    obtain ⟨e, rfl⟩ := σ.surjective z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply, hsc]
  rw [hF, Finset.map_eq_image, Finset.image_image]
  have e1 : ((fun d => Finset.univ.filter fun e => (M.walk S conn₁).SameCycle d e) ∘ σ) =
      (fun t => t.map σ.toEmbedding) ∘
        (fun d => Finset.univ.filter fun e => (M.walk S conn₂).SameCycle d e) := by
    funext d; exact horb d
  rw [show (fun d => Finset.univ.filter fun e => (M.walk S conn₁).SameCycle d e) ∘
      ⇑σ.toEmbedding = _ from e1, ← Finset.image_image,
    Finset.card_image_of_injective _ (Finset.map_injective σ.toEmbedding)]

theorem smoothConn_add_two : ∀ (b : Bool) (i : ZMod 4), smoothConn b (i + 2) = smoothConn b i + 2 :=
  by decide

theorem smoothConn_invol : ∀ (b : Bool) (i : ZMod 4), smoothConn b (smoothConn b i) = i := by
  decide

theorem smoothConn_legs : ∀ (b : Bool) (p i : ZMod 4),
    i = p ∨ i = p + 2 ∨ i = smoothConn b p ∨ i = smoothConn b p + 2 := by decide

theorem smoothConn_ne : ∀ (b : Bool) (p : ZMod 4),
    smoothConn b p ≠ p ∧ smoothConn b p ≠ p + 2 ∧ smoothConn b p + 2 ≠ p ∧
      smoothConn b p + 2 ≠ p + 2 ∧ smoothConn b p ≠ smoothConn b p + 2 ∧ p ≠ p + 2 := by
  decide

variable (M : LinkCode) (c : M.C) (p : ZMod 4) (y : Bool)
  (hk : M.α (c, p + 2) = (c, smoothConn y p))
include hk

/-- At a kink from leg `p + 2` to leg `q = smoothConn y p`, the walk of the smoothing `y` is
that of the erasure conjugated by the swap of `q` and `p + 2`. -/
theorem walk_kink :
    M.walk {c} (fun d => (d.1, smoothConn y d.2)) =
      Equiv.swap (c, smoothConn y p) (c, p + 2) * M.walk {c} (fun d => (d.1, d.2 + 2)) *
        (Equiv.swap (c, smoothConn y p) (c, p + 2))⁻¹ := by
  set q := smoothConn y p with hq
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := smoothConn_ne y p
  rw [← hq] at n1 n2 n3 n4 n5
  have hq' : M.α (c, q) = (c, p + 2) := by rw [← hk, M.α_α]
  have hne : ∀ i j : ZMod 4, i ≠ j → ((c, i) : M.C × ZMod 4) ≠ (c, j) := fun i j h e =>
    h (congrArg Prod.snd e)
  have e1 : smoothConn y q = p := smoothConn_invol y p
  have e2 : smoothConn y (p + 2) = q + 2 := smoothConn_add_two y p
  have e3 : smoothConn y (q + 2) = p + 2 := by rw [smoothConn_add_two, e1]
  have h22 : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  have hw1 : ∀ d : M.C × ZMod 4, d.1 = c →
      M.walk {c} (fun d => (d.1, smoothConn y d.2)) d = M.α (d.1, smoothConn y d.2) := by
    intro d hd
    rw [walk_apply, effConn_of_mem _ _ _ (M.connOK_smooth c y) _ (by simp [hd])]
  have hw2 : ∀ d : M.C × ZMod 4, d.1 = c →
      M.walk {c} (fun d => (d.1, d.2 + 2)) d = M.α (d.1, d.2 + 2) := by
    intro d hd
    rw [walk_apply, effConn_of_mem _ _ _ (M.connOK_erase {c}) _ (by simp [hd])]
  have hw1' : ∀ d : M.C × ZMod 4, d.1 ≠ c →
      M.walk {c} (fun d => (d.1, smoothConn y d.2)) d = M.α d := by
    intro d hd
    rw [walk_apply, effConn_of_not_mem _ _ _ _ (by simpa using hd)]
  have hw2' : ∀ d : M.C × ZMod 4, d.1 ≠ c →
      M.walk {c} (fun d => (d.1, d.2 + 2)) d = M.α d := by
    intro d hd
    rw [walk_apply, effConn_of_not_mem _ _ _ _ (by simpa using hd)]
  have hfix : ∀ z : M.C × ZMod 4, z ≠ (c, q) → z ≠ (c, p + 2) →
      Equiv.swap (c, q) (c, p + 2) z = z := fun z h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  have hαq : ∀ z, M.α z = (c, q) → z = (c, p + 2) := fun z h => by
    rw [← h, M.α_α] at hq'; exact hq'
  have hαp : ∀ z, M.α z = (c, p + 2) → z = (c, q) := fun z h => by
    rw [← M.α_α z, h, hk]
  ext1 z
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_inv]
  by_cases hz : z.1 = c
  · obtain ⟨zc, i⟩ := z
    simp only at hz
    subst zc
    rcases smoothConn_legs y p i with h | h | h | h <;> rw [h]
    · rw [hfix _ (hne _ _ (Ne.symm n1)) (hne _ _ n6), hw1 _ rfl, hw2 _ rfl]
      show M.α (c, q) = Equiv.swap (c, q) (c, p + 2) (M.α (c, p + 2))
      rw [hk, hq', Equiv.swap_apply_left]
    · rw [Equiv.swap_apply_right, hw1 _ rfl, hw2 _ rfl]
      show M.α (c, smoothConn y (p + 2)) = Equiv.swap (c, q) (c, p + 2) (M.α (c, q + 2))
      rw [e2]
      refine (hfix _ (fun h' => ?_) (fun h' => ?_)).symm
      · exact n4 (congrArg Prod.snd (hαq _ h'))
      · exact n5 (congrArg Prod.snd (hαp _ h')).symm
    · rw [Equiv.swap_apply_left, hw1 _ rfl, hw2 _ rfl]
      show M.α (c, smoothConn y q) = Equiv.swap (c, q) (c, p + 2) (M.α (c, p + 2 + 2))
      rw [e1, h22]
      refine (hfix _ (fun h' => ?_) (fun h' => ?_)).symm
      · exact n6 (congrArg Prod.snd (hαq _ h'))
      · exact n1 (congrArg Prod.snd (hαp _ h')).symm
    · rw [hfix _ (hne _ _ n5.symm) (hne _ _ n4), hw1 _ rfl, hw2 _ rfl]
      show M.α (c, smoothConn y (q + 2)) = Equiv.swap (c, q) (c, p + 2) (M.α (c, q + 2 + 2))
      rw [e3, h22, hk, hq', Equiv.swap_apply_right]
  · have h1 : z ≠ (c, q) := fun h => hz (by rw [h])
    have h2 : z ≠ (c, p + 2) := fun h => hz (by rw [h])
    rw [hfix z h1 h2, hw1' z hz, hw2' z hz]
    exact (hfix _ (fun h => h2 (hαq z h)) (fun h => h1 (hαp z h))).symm

/-- The smoothing `y` at a kink from leg `p + 2` to leg `smoothConn y p` is the erasure. -/
theorem iso_kink : Nonempty (Iso (M.smooth c y) (M.erase {c})) := by
  set σ := Equiv.swap (c, smoothConn y p) (c, p + 2) with hσdef
  have hW := walk_kink M c p y hk
  have hσS : ∀ z : M.C × ZMod 4, (σ z).1 ∈ ({c} : Finset M.C) ↔ z.1 ∈ ({c} : Finset M.C) := by
    intro z
    simp only [Finset.mem_singleton]
    by_cases h1 : z = (c, smoothConn y p)
    · rw [h1, hσdef, Equiv.swap_apply_left]
    · by_cases h2 : z = (c, p + 2)
      · rw [h2, hσdef, Equiv.swap_apply_right]
      · rw [hσdef, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hσk : ∀ z : M.C × ZMod 4, z.1 ≠ c → σ z = z := fun z hz =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hz (by rw [h])) (fun h => hz (by rw [h]))
  have hpow : ∀ k : ℕ, ∀ z, (M.walk {c} (fun d => (d.1, smoothConn y d.2)) ^ k) z =
      σ ((M.walk {c} (fun d => (d.1, d.2 + 2)) ^ k) (σ⁻¹ z)) := by
    intro k z
    rw [hW, conj_pow]; rfl
  refine ⟨Iso.ofLegEquiv (Equiv.refl _) (fun d => ?_) (fun _ _ => rfl) (fun _ => Or.inl rfl)
    ?_⟩
  · show M.spliceα {c} _ d = M.spliceα {c} _ d
    obtain ⟨n, hn, hkn⟩ := (M.spliceα_eq_iff {c} (fun d => (d.1, d.2 + 2)) d _).1 rfl
    symm
    refine (M.spliceα_eq_iff {c} _ d _).2 ⟨n, ?_, fun k hk' => ?_⟩
    · have hd : σ⁻¹ (d.1.1, d.2) = (d.1.1, d.2) := by
        rw [Equiv.Perm.inv_eq_iff_eq, hσk _ (by simpa using d.1.2)]
      rw [hpow, hd, hn, hσk _ (by simpa using (M.spliceα {c} _ d).1.2)]
    · have hd : σ⁻¹ (d.1.1, d.2) = (d.1.1, d.2) := by
        rw [Equiv.Perm.inv_eq_iff_eq, hσk _ (by simpa using d.1.2)]
      rw [hpow, hd, hσS]
      exact hkn k hk'
  · show M.free + M.loopOrbits {c} _ / 2 = M.free + M.loopOrbits {c} _ / 2
    rw [loopOrbits_of_conj M {c} _ _ σ hσS hW]

end kink

/-- Erasing in two stages is erasing once. -/
theorem iso_erase_erase (M : LinkCode) (c : M.C) (S : Finset M.C) (hcS : c ∉ S) :
    Nonempty (Iso ((M.erase S).erase {⟨c, hcS⟩}) (M.erase (insert c S))) := by
  have B := M.spliceSplice S (fun d => (d.1, d.2 + 2)) {⟨c, hcS⟩} (fun d => (d.1, d.2 + 2))
  have hT : ∀ y, y ∈ M.joinSet S (fun d => (d.1, d.2 + 2)) {⟨c, hcS⟩} ↔ y ∈ S ∨ y = c :=
    fun y => mem_joinSet_singleton _ _ _ _ y
  refine ⟨B.trans (ArcCarry.spliceCongr (fun y => ?_) (fun d => ?_))⟩
  · rw [Finset.mem_insert, hT, or_comm]
  · refine (effConn_erase M (insert c S) d).trans (Eq.trans ?_
      ((joinConn_local _ _ (fun i => i + 2) (M.connOK_erase S) _ (fun i => i + 2)
        ((M.erase S).connOK_erase _) d).symm.trans (effConn_join _ _ _ _ _ d).symm))
    by_cases h1 : d.1 ∈ S
    · rw [if_pos (Finset.mem_insert_of_mem h1), if_pos h1]
    · by_cases h2 : d.1 = c
      · rw [if_pos (Finset.mem_insert.2 (Or.inl h2)), if_neg h1, if_pos ((hT _).2 (Or.inr h2))]
      · rw [if_neg (fun h => (Finset.mem_insert.1 h).elim h2 h1), if_neg h1,
          if_neg (fun h => ((hT _).1 h).elim h1 h2)]

section liftOpen
variable {N : OCode} (c : N.M.C) (x : Bool) (U : N.Arc)
  (hav : ∀ j < U.len, (U.pass j).1 ≠ c) (hpos : 0 < U.len)

/-- The start of the arc, as a leg of the smoothing. -/
def oStart : (N.M.smooth c x).C × ZMod 4 :=
  (⟨U.start.1, fun h => hav 0 hpos (Finset.mem_singleton.1 h)⟩, U.start.2)

/-- The arc lifted to the smoothing with orientation `o'`. -/
def oArc (o' : (N.M.smooth c x).Orientation) : (⟨_, o'⟩ : OCode).Arc :=
  ⟨oStart c x U hav hpos, U.len⟩

variable (o' : (N.M.smooth c x).Orientation)

theorem oκ_pass (j : ℕ) (hj : j < U.len) :
    ClosedComp.κ c x ((oArc c x U hav hpos o').pass j) = U.pass j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold Arc.pass at ih ⊢
    rw [pow_succ', Equiv.Perm.mul_apply, ClosedComp.κ_next, ih (by omega), ← Equiv.Perm.mul_apply,
      ← pow_succ']
    rw [ih (by omega), ← Equiv.Perm.mul_apply, ← pow_succ']
    exact hav (j + 1) hj

theorem mem_oArc (y : (N.M.smooth c x).C) :
    y ∈ (oArc c x U hav hpos o').cross ↔ y.1 ∈ U.cross := by
  simp only [Arc.cross, Arc.passes, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, (congrArg Prod.fst (oκ_pass c x U hav hpos o' j hj)).symm⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, hx⟩
    refine ⟨_, ⟨j, hj, rfl⟩, Subtype.ext ?_⟩
    exact (congrArg Prod.fst (oκ_pass c x U hav hpos o' j hj)).trans hx

variable (hOK : U.OK) (hout : o'.out (oStart c x U hav hpos) = false)
include hOK hout

theorem oagree (y : (N.M.smooth c x).C) (k : ZMod 4) (j : ℕ) (hj : j < U.len)
    (h : U.pass j = (y.1, k) ∨ U.pass j = (y.1, k + 2)) : o'.out (y, k) = N.o.out (y.1, k) := by
  have hV := ClosedComp.out_pass (oArc c x U hav hpos o') hout j
  have hU := ClosedComp.out_pass U hOK.1 j
  rcases h with h | h
  · have e : (y, k) = (oArc c x U hav hpos o').pass j := ClosedComp.κ_inj c x (by
      rw [oκ_pass c x U hav hpos o' j hj, h]; rfl)
    rw [e, hV, ← h, hU]
  · have e : (y, k + 2) = (oArc c x U hav hpos o').pass j := ClosedComp.κ_inj c x (by
      rw [oκ_pass c x U hav hpos o' j hj, h]; rfl)
    have h1 := o'.opp y k
    have h2 := N.o.opp y.1 k
    rw [e, hV] at h1
    rw [← h, hU] at h2
    have a1 : o'.out (y, k) = true := by
      cases hh : o'.out (y, k)
      · rw [hh] at h1; exact absurd h1 (by decide)
      · rfl
    have a2 : N.o.out (y.1, k) = true := by
      cases hh : N.o.out (y.1, k)
      · rw [hh] at h2; exact absurd h2 (by decide)
      · rfl
    rw [a1, a2]

theorem oκ_underIn (y : (N.M.smooth c x).C) (j : ℕ) (hj : j < U.len)
    (h : U.pass j = ClosedComp.κ c x ((⟨_, o'⟩ : OCode).underIn y)) :
    ClosedComp.κ c x ((⟨_, o'⟩ : OCode).underIn y) = N.underIn y.1 := by
  have ha : o'.out (y, 0) = N.o.out (y.1, 0) := by
    refine oagree c x U hav hpos o' hOK hout y 0 j hj ?_
    rcases ArcCarry.underIn_cases ⟨_, o'⟩ y with e | e <;> rw [e] at h <;> [left; right] <;>
      exact h
  unfold OCode.underIn
  rw [ha]
  split_ifs <;> rfl

theorem oκ_overIn' (y : (N.M.smooth c x).C) (j : ℕ) (hj : j < U.len) (h : U.pass j = N.overIn y.1) :
    ClosedComp.κ c x ((⟨_, o'⟩ : OCode).overIn y) = N.overIn y.1 := by
  have ha : o'.out (y, 1) = N.o.out (y.1, 1) := by
    refine oagree c x U hav hpos o' hOK hout y 1 j hj ?_
    rcases ArcCarry.overIn_cases N y.1 with e | e <;> rw [e] at h <;> [left; right] <;> exact h
  unfold OCode.overIn
  rw [ha]
  split_ifs <;> rfl

theorem oArc_top (hU : U.IsTop) : (oArc c x U hav hpos o').IsTop := by
  refine ⟨⟨hout, fun i hi j hj h => hOK.2 i hi j hj ?_⟩, fun y hy => ?_⟩
  · rw [← oκ_pass c x U hav hpos o' i hi, ← oκ_pass c x U hav hpos o' j hj, h]
  obtain ⟨i, hi, h1, h2⟩ := hU.2 y.1 ((mem_oArc c x U hav hpos o' y).1 hy)
  refine ⟨i, hi, ClosedComp.κ_inj c x ?_, fun j hj h => h2 j hj ?_⟩
  · rw [oκ_pass c x U hav hpos o' i hi, oκ_overIn' c x U hav hpos o' hOK hout y i hi h1]
    exact h1
  · have e := oκ_pass c x U hav hpos o' j hj
    rw [h] at e
    rw [← oκ_underIn c x U hav hpos o' hOK hout y j hj e.symm, e]

end liftOpen

/-- A top arc whose passes avoid `c` lifts to a top arc of either smoothing at `c`, for some
orientation, with the same crossings. -/
theorem lift_open (N : OCode) (U : N.Arc) (hU : U.IsTop) (hpos : 0 < U.len) (c : N.M.C)
    (hav : ∀ j < U.len, (U.pass j).1 ≠ c) (x : Bool) :
    ∃ (o' : (N.M.smooth c x).Orientation) (V : (⟨_, o'⟩ : OCode).Arc), V.IsTop ∧
      ∀ y, y ∈ V.cross ↔ y.1 ∈ U.cross := by
  obtain ⟨o', hout⟩ := ClosedComp.exists_out_false (N.M.smooth c x) (oStart c x U hav hpos)
  exact ⟨o', oArc c x U hav hpos o', oArc_top c x U hav hpos o' hU.1 hout hU,
    mem_oArc c x U hav hpos o'⟩

/-- The lobe of `x`: its over pass and the half up to its under pass. -/
noncomputable def lobe (s : OCode) (x : s.M.C) : s.Arc := ⟨s.overIn x, Params.P5C.rr s x⟩

/-- The half strictly between the over and the under pass of `x`. -/
noncomputable def arcA (s : OCode) (x : s.M.C) : s.Arc :=
  ⟨s.next (s.overIn x), Params.P5C.rr s x - 1⟩

theorem lobe_pass (s : OCode) (x : s.M.C) (i : ℕ) :
    (lobe s x).pass i = Params.P5C.w s x i := rfl

theorem arcA_pass (s : OCode) (x : s.M.C) (i : ℕ) :
    (arcA s x).pass i = Params.P5C.w s x (i + 1) := by
  show (s.next ^ i) (s.next (s.overIn x)) = (s.next ^ (i + 1)) (s.overIn x)
  rw [pow_succ, Equiv.Perm.mul_apply]

section lobe
variable {s : OCode} {x : s.M.C} (hx : s.Self x)
include hx

theorem arcA_ne (j : ℕ) (hj : j < (arcA s x).len) : ((arcA s x).pass j).1 ≠ x := by
  have := Params.P5C.rr_lt hx
  change j < Params.P5C.rr s x - 1 at hj
  rw [arcA_pass]
  exact Params.P5C.w_ne_x hx (by omega) (by omega) (by omega)

theorem x_not_mem_arcA : x ∉ (arcA s x).cross := by
  intro h
  obtain ⟨k, hk, hkx⟩ := (Params.U1.mem_cross s _ x).1 h
  exact arcA_ne hx k hk hkx

theorem lobe_cross : (lobe s x).cross = insert x (arcA s x).cross := by
  have hr := Params.P5C.rr_pos hx
  ext z
  rw [Finset.mem_insert, Params.U1.mem_cross, Params.U1.mem_cross]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases k with _ | k
    · left; exact Params.P5C.overIn_fst s x
    · right
      refine ⟨k, (show k < Params.P5C.rr s x - 1 by
        change k + 1 < Params.P5C.rr s x at hk; omega), ?_⟩
      show ((arcA s x).pass k).1 = _
      rw [arcA_pass]; rfl
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨0, hr, Params.P5C.overIn_fst s _⟩
    · refine ⟨k + 1, (show k + 1 < Params.P5C.rr s x by change k < _ - 1 at hk; omega), ?_⟩
      show _ = ((arcA s x).pass k).1
      rw [arcA_pass]; rfl

theorem lobe_top (l : s.Starts) (hb : s.Valid (s.overIn x :: l))
    (hd : s.Desc (s.overIn x :: l)) : (lobe s x).IsTop :=
  Params.U2.top_of_first s (s.overIn x) l hb _ (Params.P5C.rr_lt hx).le fun c _ => hd c

theorem arcA_top (l : s.Starts) (hb : s.Valid (s.overIn x :: l))
    (hd : s.Desc (s.overIn x :: l)) : (arcA s x).IsTop := by
  obtain ⟨⟨hinc, hinj⟩, htop⟩ := lobe_top hx l hb hd
  refine ⟨⟨(Params.U1.inc_next s _).2 hinc, fun i hi j hj h => ?_⟩, fun c hc => ?_⟩
  · change i < Params.P5C.rr s x - 1 at hi
    change j < Params.P5C.rr s x - 1 at hj
    have := hinj (i + 1) (show i + 1 < Params.P5C.rr s x by omega) (j + 1)
      (show j + 1 < Params.P5C.rr s x by omega)
      (by rw [lobe_pass, lobe_pass, ← arcA_pass, ← arcA_pass, h])
    omega
  have hcx : c ≠ x := fun h => x_not_mem_arcA hx (h ▸ hc)
  have hcL : c ∈ (lobe s x).cross := by rw [lobe_cross hx]; exact Finset.mem_insert_of_mem hc
  obtain ⟨i, hi, h1, h2⟩ := htop c hcL
  have hi0 : i ≠ 0 := by
    rintro rfl
    apply hcx
    rw [← Params.P5C.overIn_fst s c, ← h1]
    exact Params.P5C.overIn_fst s x
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  refine ⟨i', (show i' < Params.P5C.rr s x - 1 by
    change i' + 1 < Params.P5C.rr s x at hi; omega),
    by rw [arcA_pass]; exact h1, fun j hj hju => ?_⟩
  have := h2 (j + 1) (show j + 1 < Params.P5C.rr s x by change j < _ - 1 at hj; omega)
    (by rw [lobe_pass, ← arcA_pass]; exact hju)
  omega

/-- After erasing the half `α`, the over pass of `x` runs straight into its under pass. -/
theorem kink_arcA :
    (s.M.erase (arcA s x).cross).α (⟨x, x_not_mem_arcA hx⟩, (s.overIn x).2 + 2) =
      (⟨x, x_not_mem_arcA hx⟩, (s.underIn x).2) := by
  have hr := Params.P5C.rr_pos hx
  have hmem : ∀ k < Params.P5C.rr s x - 1,
      (Params.P5C.w s x (k + 1)).1 ∈ (arcA s x).cross := fun k hk =>
    (Params.U1.mem_cross s _ _).2 ⟨k, hk, by rw [← arcA_pass]⟩
  have hwalk : ∀ k < Params.P5C.rr s x, (s.M.walk (arcA s x).cross
      (fun d => (d.1, d.2 + 2)) ^ (k + 1)) (x, (s.overIn x).2 + 2) = Params.P5C.w s x (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [zero_add, pow_one, walk_apply,
        effConn_of_not_mem s.M (arcA s x).cross _ (x, (s.overIn x).2 + 2) (x_not_mem_arcA hx)]
      show _ = s.M.α ((s.overIn x).1, (s.overIn x).2 + 2)
      rw [Params.P5C.overIn_fst]
    | succ k ih =>
      intro hk
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), walk_apply,
        effConn_of_mem _ _ _ (s.M.connOK_erase _) _ (hmem k (by omega))]
      exact Params.P5C.w_succ s x (k + 1)
  show s.M.spliceα _ _ _ = _
  refine (s.M.spliceα_eq_iff _ _ _ _).2 ⟨Params.P5C.rr s x - 1, ?_, fun k hk => ?_⟩
  · rw [hwalk _ (by omega), Nat.sub_add_cancel hr, Params.P5C.w_rr hx]
    exact Prod.ext (Params.P5C.underIn_fst s x) rfl
  · rw [hwalk _ (by omega)]
    exact hmem k hk

omit hx in
/-- The smoothing that does not follow the orientation joins the two incoming passes. -/
theorem conn_other : smoothConn (!decide (s.sign x = -1)) (s.overIn x).2 = (s.underIn x).2 := by
  have h3 := s.o.opp x 1
  rw [show (1 + 2 : ZMod 4) = 3 by decide] at h3
  unfold OCode.sign LinkCode.sign OCode.underIn OCode.overIn
  cases hu : s.o.out (x, 0) <;> cases hv : s.o.out (x, 1) <;> simp [hv, h3] <;> decide

end lobe

section Head

/-- The non-oriented smoothing at a self-crossing whose over pass starts the first component
of a descending base normalises to the unlink value. -/
theorem norm_other_head {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card ≤ n)
    (hP : s.M.Planar) (x : s.M.C) (hx : s.Self x) (l : s.Starts)
    (hb : s.Valid (s.overIn x :: l)) (hd : s.Desc (s.overIn x :: l)) :
    P.norm (s.M.smooth x (!decide (s.sign x = -1))) = P.δ ^ (s.ncomp - 1) := by
  set y := !decide (s.sign x = -1)
  have hxA := x_not_mem_arcA hx
  have hL := lobe_top hx l hb hd
  have hr := Params.P5C.rr_pos hx
  have hLP : (s.erase (lobe s x).cross).M.Planar := by
    refine Params.P5B.planar_erase_lobe s hP (lobe s x) hL.1 ?_ ?_
    · show (Params.P5C.w s x (Params.P5C.rr s x)).1 = (s.overIn x).1
      rw [Params.P5C.w_rr hx, Params.P5C.underIn_fst, Params.P5C.overIn_fst]
    · show Params.P5C.w s x (Params.P5C.rr s x) ≠ s.overIn x
      rw [Params.P5C.w_rr hx]
      exact Params.P5C.underIn_ne_overIn s x
  have hLc : (s.erase (lobe s x).cross).card < n := by
    have h1 : (s.erase (lobe s x).cross).card = s.card - (lobe s x).cross.card :=
      LinkCode.card_erase _ _
    have h2 : 0 < (lobe s x).cross.card :=
      Finset.card_pos.2 ⟨x, by rw [lobe_cross hx]; exact Finset.mem_insert_self _ _⟩
    have h3 : (lobe s x).cross.card ≤ s.card := Finset.card_le_univ _
    omega
  have h7a : P.norm (s.M.erase (lobe s x).cross) = P.δ ^ (s.ncomp - 1) := by
    obtain ⟨hv, hd'⟩ := desc_erase s (lobe s x).cross _ hb hd
    have := norm_desc P ih (s.erase (lobe s x).cross) hLc hLP _ hv hd'
    rwa [Params.O1.ncomp_erase] at this
  let S' : Finset (s.M.smooth x y).C := Finset.univ.filter fun z => z.1 ∈ (arcA s x).cross
  have hS' : ∀ z, z ∈ S' ↔ z.1 ∈ (arcA s x).cross := fun z => by simp [S']
  obtain ⟨i1⟩ := ClosedComp.iso_smooth_erase s.M x y (arcA s x).cross hxA S' hS'
  have hk : (s.M.erase (arcA s x).cross).α (⟨x, hxA⟩, (s.overIn x).2 + 2) =
      (⟨x, hxA⟩, smoothConn y (s.overIn x).2) := by
    rw [conn_other]; exact kink_arcA hx
  obtain ⟨i2⟩ := iso_kink (s.M.erase (arcA s x).cross) ⟨x, hxA⟩ (s.overIn x).2 y hk
  obtain ⟨i3⟩ := iso_erase_erase s.M x (arcA s x).cross hxA
  have e : Iso ((s.M.smooth x y).erase S') (s.M.erase (lobe s x).cross) := by
    rw [lobe_cross hx]; exact i1.trans (i2.trans i3)
  have hEP : ((s.M.smooth x y).erase S').Planar := e.symm.planar hLP
  have hsm : (s.M.smooth x y).card < n := lt_of_lt_of_le (ArcRepl.card_smooth_lt s.M x y) hs
  have hPs : (s.M.smooth x y).Planar := Params.P3.planar_smooth_code _ _ _ hP
  have hEc : ((s.M.smooth x y).erase S').card < n := by
    have h1 : ((s.M.smooth x y).erase S').card = (s.M.smooth x y).card - S'.card :=
      LinkCode.card_erase _ _
    omega
  have h7b : P.norm (s.M.smooth x y) = P.norm ((s.M.smooth x y).erase S') := by
    rcases Nat.eq_zero_or_pos (arcA s x).len with h0 | hpos
    · have hS0 : ∀ z, z ∉ S' := fun z hz =>
        Params.O2.cross_nil (arcA s x) h0 z.1 ((hS' z).1 hz)
      obtain ⟨o⟩ := orientation_nonempty (s.M.smooth x y)
      exact norm_iso_lt P ih _ _ hsm hPs hEP (Params.U1.eraseNil ⟨_, o⟩ S' hS0).toIso
    · obtain ⟨o', V, hV, hVmem⟩ :=
        lift_open s (arcA s x) (arcA_top hx l hb hd) hpos x (arcA_ne hx) y
      have hVS : V.cross = S' := Finset.ext fun z => (hVmem z).trans (hS' z).symm
      have := norm_erase_topU P ih ⟨_, o'⟩ hsm V hV hPs (by rw [hVS]; exact hEP)
      rwa [hVS] at this
  rw [h7b, norm_iso_lt P ih _ _ hEc hEP hLP e]
  exact h7a

end Head

/-- The head case extends to any start of a descending base, erasing first components. -/
theorem norm_other_mem {n : ℕ} (ih : P.IH n) : ∀ (m : ℕ) (s : OCode), s.card = m → m ≤ n →
    s.M.Planar → ∀ b : s.Starts, s.Valid b → s.Desc b → ∀ x, s.Self x → s.overIn x ∈ b →
    P.norm (s.M.smooth x (!decide (s.sign x = -1))) = P.δ ^ (s.ncomp - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro s hs hmn hP b hb hd x hx hxb
  obtain ⟨d, l, rfl⟩ : ∃ d l, b = d :: l := by
    cases b with
    | nil => exact absurd hxb List.not_mem_nil
    | cons d l => exact ⟨d, l, rfl⟩
  by_cases hdx : d = s.overIn x
  · subst hdx
    exact norm_other_head P ih s (hs ▸ hmn) hP x hx l hb hd
  have hxl : s.overIn x ∈ l := (List.mem_cons.1 hxb).resolve_left (Ne.symm hdx)
  obtain ⟨hU, hC, hpos, hxU⟩ := first_top s d l hb hd x hx hxl
  set U : s.Arc := ⟨d, Function.minimalPeriod s.next d⟩ with hUdef
  rw [norm_other_erase P ih s (hs ▸ hmn) hP U hU hC hpos x hxU]
  have hlt : (s.erase U.cross).card < m := by
    have h1 : (s.erase U.cross).card = s.card - U.cross.card := LinkCode.card_erase _ _
    have h2 : 0 < U.cross.card :=
      Finset.card_pos.2 ⟨d.1, (Params.U1.mem_cross s U _).2 ⟨0, hpos, rfl⟩⟩
    have h3 : U.cross.card ≤ s.card := Finset.card_le_univ _
    omega
  obtain ⟨hv, hd'⟩ := desc_erase s U.cross _ hb hd
  have e := IH _ hlt (s.erase U.cross) rfl (by omega)
    (Params.P3.planar_erase_closed U hP hC) _ hv hd' ⟨x, hxU⟩
    ((Params.U1.self_erase s U.cross ⟨x, hxU⟩).2 hx)
    (overIn_mem_erase s U.cross _ x hxU hxb)
  rw [Params.O1.ncomp_erase] at e
  exact e

/-- The non-oriented smoothing at the over pass of a self-crossing starting a descending base
normalises to the unlink value. -/
theorem norm_smooth_other {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n)
    (hP : s.M.Planar) (b : s.Starts) (hb : s.Valid b) (hd : s.Desc b) (j : ℕ)
    (hj : j < b.length) (x : s.M.C) (hx : s.Self x) (ho : b[j] = s.overIn x) :
    P.norm (s.M.smooth x (!decide (s.sign x = -1))) = P.δ ^ (s.ncomp - 1) :=
  norm_other_mem P ih s.card s rfl hs.le hP b hb hd x hx (ho ▸ List.getElem_mem hj)

/-- The contribution of a crossing other than `x` to the self-writhe of the non-oriented
smoothing. -/
theorem term_oOther (s : OCode) (x : s.M.C) (hx : s.Self x) (c : s.M.C) (hc : c ≠ x) :
    (if s.Self c then
      ((if onB s x (s.underIn c) = onB s x (s.overIn c) then s.sign c else -s.sign c : ℤˣ) : ℤ)
      else 0) =
      (if D0 s x c then (s.sign c : ℤ) else 0) - (if Dx s x c then (s.sign c : ℤ) else 0) := by
  have hn := Params.P5C.not_sameCycle_uv hx
  have hs := Params.P5C.self_split hx c
  rw [onB_inc s x _ (Params.P5C.underIn_inc s c), onB_inc s x _ (Params.P5C.overIn_inc s c)]
  have hA0 : D0 s x c ↔ (Params.P5C.sig s x).SameCycle (s.underIn c) (s.overIn c) :=
    and_iff_right hc
  have hB0 : Dx s x c ↔ _ := and_iff_right hc
  by_cases hA : D0 s x c <;> by_cases hB : Dx s x c
  · exfalso
    rcases hB0.1 hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hn (h2.trans ((hA0.1 hA).symm.trans h1.symm))
    · exact hn (h1.trans ((hA0.1 hA).trans h2.symm))
  · have hUO := hA0.1 hA
    rw [if_pos (hs.2 (Or.inl hUO)), if_pos hA, if_neg hB, sub_zero,
      if_pos (decide_eq_decide.2 ⟨fun h => h.trans hUO, fun h => h.trans hUO.symm⟩)]
  · rw [if_pos (hs.2 (Or.inr (hB0.1 hB))), if_neg hA, if_pos hB, zero_sub]
    rcases hB0.1 hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : ¬ (Params.P5C.sig s x).SameCycle (s.overIn x) (s.overIn c) := fun h =>
        hn (h2.trans h.symm)
      rw [if_neg (by simp [h1, h3]), Units.val_neg]
    · have h3 : ¬ (Params.P5C.sig s x).SameCycle (s.overIn x) (s.underIn c) := fun h =>
        hn (h1.trans h.symm)
      rw [if_neg (by simp [h2, h3]), Units.val_neg]
  · rw [if_neg (fun h => (hs.1 h).elim (fun h' => hA (hA0.2 h')) fun h' => hB (hB0.2 h')),
      if_neg hA, if_neg hB, sub_zero]

/-- The non-oriented smoothing at a self-crossing `x`, oriented by `oOther`: one-cycle crossings
keep their signs, crossings between the halves change sign. -/
theorem sw_smooth_other (s : OCode) (x : s.M.C) (hx : s.Self x) :
    ∃ o : (s.M.smooth x (!decide (s.sign x = -1))).Orientation, (⟨_, o⟩ : OCode).sw =
      ∑ c ∈ Finset.univ.filter (D0 s x), (s.sign c : ℤ) -
        ∑ c ∈ Finset.univ.filter (Dx s x), (s.sign c : ℤ) := by
  refine ⟨oOther s x hx, ?_⟩
  let g : s.M.C → ℤ := fun c => if s.Self c then
    ((if onB s x (s.underIn c) = onB s x (s.overIn c) then s.sign c else -s.sign c : ℤˣ) : ℤ)
    else 0
  have e1 : (⟨_, oOther s x hx⟩ : OCode).sw =
      ∑ c : (s.M.smooth x (!decide (s.sign x = -1))).C, g c.1 := by
    unfold OCode.sw
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : s.Self c.1
    · rw [if_pos ((self_oOther hx c).2 h)]
      simp only [g, if_pos h]
      exact congrArg Units.val (sign_oOther s x hx c)
    · rw [if_neg (fun h' => h ((self_oOther hx c).1 h'))]
      simp only [g, if_neg h]
  have e2 : ∑ c : (s.M.smooth x (!decide (s.sign x = -1))).C, g c.1 =
      ∑ c ∈ Finset.univ.filter (fun c => c ∉ ({x} : Finset s.M.C)), g c := by
    rw [Finset.sum_subtype (p := fun c => c ∉ ({x} : Finset s.M.C)) _ (fun c => by simp)]
    rfl
  rw [e1, e2, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c = x
  · subst hc; simp [D0, Dx]
  · rw [if_pos (by simpa using hc)]
    exact term_oOther s x hx c hc

/-- The other smoothing at the over pass of a self-crossing starting a descending base has
self-writhe `sw - ε`. -/
theorem swU_smooth_other (s : OCode) (hP : s.M.Planar) (b : s.Starts) (hb : s.Valid b)
    (hd : s.Desc b) (j : ℕ) (hj : j < b.length) (x : s.M.C) (hx : s.Self x)
    (ho : b[j] = s.overIn x) :
    (s.M.smooth x (!decide (s.sign x = -1))).swU = s.sw - (s.sign x : ℤ) := by
  obtain ⟨o, ho'⟩ := sw_smooth_other s x hx
  rw [← sw_eq_swU _ o, ho', sw_split s x hx, sum_Dx_zero s hP b hb hd j hj x hx ho]
  ring

/-- The other smoothing at the over pass of a self-crossing starting a descending base. -/
theorem value_smooth_other {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n)
    (hP : s.M.Planar) (b : s.Starts) (hb : s.Valid b) (hd : s.Desc b) (j : ℕ)
    (hj : j < b.length) (x : s.M.C) (hx : s.Self x) (ho : b[j] = s.overIn x) :
    P.value (s.M.smooth x (!decide (s.sign x = -1))) =
      ((P.a ^ (s.sw - (s.sign x : ℤ)) : Rˣ) : R) * P.δ ^ (s.ncomp - 1) := by
  rw [value_eq_norm, swU_smooth_other s hP b hb hd j hj x hx ho,
    norm_smooth_other P ih s hs hP b hb hd j hj x hx ho]

/-- The base move on a descending base. -/
theorem move_desc {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card = n) (hP : s.M.Planar)
    (b : s.Starts) (hb : s.Valid b) (hd : s.Desc b) (j : ℕ) (hj : j < b.length) :
    P.valueAt s b = P.valueAt s (b.set j (s.next b[j])) := by
  have hb' := Params.P5A.valid_move s b hb j hj
  rw [P.valueAt_desc s b hd]
  rcases Params.P5A.desc_move hb hj hd with hd' | ⟨hx, ho, hu⟩
  · rw [P.valueAt_desc s _ hd']
  · set x := b[j].1 with hxdef
    have hbx : s.Bad (b.set j (s.next b[j])) x := (hu x).2 rfl
    rw [P.valueAt_bad s _ hb' x (Params.P5A.firstBad_of_unique s _ x hu),
      P.valueAt_desc _ _ (Params.P5A.desc_switch s _ x hbx fun c hc => (hu c).1 hc),
      stacked_switch P s x hx, terms, stacked]
    have hN := Params.P5A.ncomp_pos s b[j] (hb.1 _ (List.getElem_mem _))
    have h₁ := value_smooth_ori P ih s hs hP b hb hd j hj x hx ho
    rw [show s.ncomp = (s.ncomp - 1) + 1 by omega] at h₁
    exact step_eq P s.sw (s.ncomp - 1) (s.sign x) (fun c => P.value (s.M.smooth x c)) h₁
      (value_smooth_other P ih s hs hP b hb hd j hj x hx ho)

end BaseMove

/-- Moving a start past a pass does not change the value. -/
theorem move_step {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (s : OCode) (hs : s.card = n) : P.MoveAt s := by
  suffices H : ∀ k, ∀ s : OCode, s.card = n → s.M.Planar → ∀ b, s.Valid b →
      (Finset.univ.filter (s.Bad b)).card = k → ∀ j (h : j < b.length),
      P.valueAt s b = P.valueAt s (b.set j (s.next b[j])) from
    fun hP b hb j h => H _ s hs hP b hb rfl j h
  intro k
  induction k with
  | zero =>
    intro s hs hP b hb hk j hj
    have hd : s.Desc b := fun c hc => by
      rw [Finset.card_eq_zero] at hk
      have : c ∈ Finset.univ.filter (s.Bad b) := by simpa using hc
      rw [hk] at this
      simp at this
    exact BaseMove.move_desc P ih s hs hP b hb hd j hj
  | succ k IH =>
    intro s hs hP b hb hk j hj
    obtain ⟨c, hc⟩ : ∃ c, s.Bad b c := by
      obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter (s.Bad b)).card)
      exact ⟨c, by simpa using hc⟩
    have hb' := Params.P5A.valid_move s b hb j hj
    rw [hsw s hs hP b hb c, hsw s hs hP _ hb' c, Params.P5A.bswitch_move s b c j hj]
    congr 2
    exact IH (s.switch c) hs (LinkCode.planar_switch s.M c hP) _
      (Params.valid_bswitch s b c hb)
      (by have := Params.P5A.nbad_switch s b c hc; omega) j
      (by rw [Params.P5A.length_bswitch]; exact hj)

end KParams

end Khovanov.Code
