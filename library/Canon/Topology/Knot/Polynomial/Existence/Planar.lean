import Canon.Topology.Knot.Polynomial.Existence.Traversal

namespace Khovanov.Code.Params
open LinkCode

namespace P3

theorem sum_zmod4 (g : ZMod 4 → ℝ) : ∑ i, g i = g 0 + g 1 + g 2 + g 3 :=
  Fin.sum_univ_four g

/-- The per-crossing count: `p`, `q` vanish on outgoing legs. -/
theorem cross_sum (o : ZMod 4 → Bool) (ho : ∀ i, o (i + 2) = !o i) (p q : ZMod 4 → ℝ)
    (hp : ∀ i, o i = true → p i = 0) (hq : ∀ i, o i = true → q i = 0) :
    ∑ i, p i * (q (i + 1) - q (i - 1)) =
      (p (if o 1 then 3 else 1) * q (if o 0 then 2 else 0) -
        q (if o 1 then 3 else 1) * p (if o 0 then 2 else 0)) *
        (if o (if o 0 then 3 else 1) then 1 else -1) := by
  have h2 := ho 0
  have h3 := ho 1
  simp only [zero_add] at h2
  rw [show (1 : ZMod 4) + 2 = 3 by decide] at h3
  rw [sum_zmod4]
  simp only [show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) - 1 = 3 by decide,
    show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) - 1 = 0 by decide,
    show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) - 1 = 1 by decide,
    show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) - 1 = 2 by decide]
  have e0 := hp 0; have e1 := hp 1; have e2 := hp 2; have e3 := hp 3
  have f0 := hq 0; have f1 := hq 1; have f2 := hq 2; have f3 := hq 3
  cases h0 : o 0 <;> cases h1 : o 1 <;>
    simp only [h0, h1, Bool.not_true, Bool.not_false] at h2 h3 <;> simp_all <;> ring

theorem ite_and_mul (A B : Prop) [Decidable A] [Decidable B] (x : ℝ) :
    (if A ∧ B then x else 0) = (if A then 1 else 0) * (if B then 1 else 0) * x := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

section
variable (s : OCode)

theorem next_apply (u : s.Leg) : s.next u = s.M.α (u.1, u.2 + 2) := rfl

theorem out_next (u : s.Leg) : s.o.out (s.next u) = s.o.out u := by
  rw [next_apply, s.o.edge, s.o.opp, Bool.not_not]

theorem out_pow (k : ℕ) (u : s.Leg) : s.o.out ((s.next ^ k) u) = s.o.out u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, out_next, ih]

theorem out_of_sameCycle {d u : s.Leg} (h : s.next.SameCycle d u) :
    s.o.out u = s.o.out d := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact out_pow s k d

theorem overIn_eq (c : s.M.C) : s.overIn c = (c, if s.o.out (c, 1) then 3 else 1) := by
  unfold OCode.overIn; split_ifs <;> rfl

theorem underIn_eq (c : s.M.C) : s.underIn c = (c, if s.o.out (c, 0) then 2 else 0) := by
  unfold OCode.underIn; split_ifs <;> rfl

theorem inc_overIn (c : s.M.C) : s.Inc (s.overIn c) := by
  rw [overIn_eq]; unfold OCode.Inc
  split_ifs with h
  · rw [show (3 : ZMod 4) = 1 + 2 by decide, s.o.opp, h]; rfl
  · simpa using h

theorem inc_underIn (c : s.M.C) : s.Inc (s.underIn c) := by
  rw [underIn_eq]; unfold OCode.Inc
  split_ifs with h
  · rw [show (2 : ZMod 4) = 0 + 2 by decide, s.o.opp, h]; rfl
  · simpa using h

/-- The flow of the strand cycle through `d`: `-1` on its legs, `1` on the opposite legs. -/
noncomputable def flow (d u : s.Leg) : ℝ :=
  (if s.next.SameCycle d (u.1, u.2 + 2) then 1 else 0) - (if s.next.SameCycle d u then 1 else 0)

theorem flow_cycle (d : s.Leg) : s.M.IsCycle (flow s d) := by
  constructor
  · intro u
    have h1 : s.next ((s.M.α u).1, (s.M.α u).2 + 2) = u := by
      rw [next_apply]
      simp only [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero, Prod.mk.eta,
        s.M.α_α]
    have h2 : s.next (u.1, u.2 + 2) = s.M.α u := by
      rw [next_apply]
      simp only [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero, Prod.mk.eta]
    have k1 : s.next.SameCycle d ((s.M.α u).1, (s.M.α u).2 + 2) ↔ s.next.SameCycle d u := by
      rw [← Equiv.Perm.sameCycle_apply_right, h1]
    have k2 : s.next.SameCycle d (s.M.α u) ↔ s.next.SameCycle d (u.1, u.2 + 2) := by
      rw [← h2, Equiv.Perm.sameCycle_apply_right]
    simp only [flow, k1, k2]; ring
  · intro c
    simp only [flow, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight (2 : ZMod 4)) _ _ (fun i => rfl)

theorem jump (f : s.Leg → ℝ) (hf : s.M.IsCycle f) (W : s.Leg → ℝ)
    (hW1 : ∀ c k, W (c, k) - W (c, k - 1) = f (c, k))
    (hW2 : ∀ c k, W (c, k) = W ((s.M.α (c, k)).1, (s.M.α (c, k)).2 - 1)) (u : s.Leg) :
    W ((s.next u).1, (s.next u).2 - 1) - W (u.1, u.2 - 1) = - f (u.1, u.2 - 1) := by
  obtain ⟨c, i⟩ := u
  have a := hW2 c (i + 2)
  rw [next_apply]; simp only; rw [← a]
  have b1 := hW1 c (i + 2)
  have b2 := hW1 c (i + 1)
  have b3 := hW1 c i
  rw [show i + 2 - 1 = i + 1 by ring] at b1
  rw [add_sub_cancel_right] at b2
  have hs := hf.2 c
  rw [← Equiv.sum_comp (Equiv.addRight (i - 1)), sum_zmod4] at hs
  simp only [Equiv.coe_addRight] at hs
  rw [show (0 : ZMod 4) + (i - 1) = i - 1 by ring, show (1 : ZMod 4) + (i - 1) = i by ring,
    show (2 : ZMod 4) + (i - 1) = i + 1 by ring, show (3 : ZMod 4) + (i - 1) = i + 2 by ring]
    at hs
  linarith

theorem sum_cycle (e : s.Leg) (Ψ : s.Leg → ℝ) :
    ∑ u ∈ Finset.univ.filter (fun u => s.next.SameCycle e u), (Ψ (s.next u) - Ψ u) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Finset.sum_nbij' s.next s.next.symm
    (by simp [Equiv.Perm.sameCycle_apply_right])
    (by intro a ha; simpa [Equiv.Perm.sameCycle_apply_right] using ha)
    (by simp) (by simp) (by simp)

theorem inc_of_sameCycle {d u : s.Leg} (h : s.next.SameCycle d u) (hu : s.Inc u) : s.Inc d := by
  unfold OCode.Inc at *; rw [← out_of_sameCycle s h]; exact hu

theorem sign_real (c : s.M.C) : (((s.sign c : ℤˣ) : ℤ) : ℝ) =
    if s.o.out (c, if s.o.out (c, 0) then 3 else 1) then 1 else -1 := by
  unfold OCode.sign LinkCode.sign; split_ifs <;> simp

/-- The jumps of the potential of `d` along `e` at one crossing. -/
theorem cross_key (d e : s.Leg) (he : s.Inc e) (hd : s.Inc d) (c : s.M.C) :
    ∑ i : ZMod 4, (if s.next.SameCycle e (c, i) then -flow s d (c, i - 1) else 0) =
      (if s.next.SameCycle d (s.overIn c) ∧ s.next.SameCycle e (s.underIn c) then
        (((s.sign c : ℤˣ) : ℤ) : ℝ) else 0) -
      (if s.next.SameCycle e (s.overIn c) ∧ s.next.SameCycle d (s.underIn c) then
        (((s.sign c : ℤˣ) : ℤ) : ℝ) else 0) := by
  set p : ZMod 4 → ℝ := fun i => if s.next.SameCycle e (c, i) then 1 else 0 with hpdef
  set q : ZMod 4 → ℝ := fun i => if s.next.SameCycle d (c, i) then 1 else 0 with hqdef
  have hz : ∀ x : s.Leg, s.Inc x → ∀ i, s.o.out (c, i) = true →
      (if s.next.SameCycle x (c, i) then (1 : ℝ) else 0) = 0 := by
    intro x hx i hi
    refine if_neg fun h => ?_
    have h1 := out_of_sameCycle s h
    unfold OCode.Inc at hx
    rw [h1, hx] at hi
    exact absurd hi (by decide)
  have hx := cross_sum (fun i => s.o.out (c, i)) (fun i => s.o.opp c i) p q (hz e he) (hz d hd)
  have lhs : ∑ i : ZMod 4, (if s.next.SameCycle e (c, i) then -flow s d (c, i - 1) else 0) =
      -∑ i, p i * (q (i + 1) - q (i - 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [flow, p, q]
    rw [show i - 1 + 2 = i + 1 by ring]
    split_ifs <;> ring
  rw [lhs, hx, overIn_eq, underIn_eq, ite_and_mul, ite_and_mul, sign_real]
  simp only [p, q]
  ring

theorem sums_zero_of_not_inc (d e : s.Leg) (hd : ¬ s.Inc d) :
    (∑ c ∈ Finset.univ.filter (fun c => s.next.SameCycle d (s.overIn c) ∧
        s.next.SameCycle e (s.underIn c)), (s.sign c : ℤ)) = 0 ∧
      ∑ c ∈ Finset.univ.filter (fun c => s.next.SameCycle e (s.overIn c) ∧
        s.next.SameCycle d (s.underIn c)), (s.sign c : ℤ) = 0 := by
  constructor <;> refine Finset.sum_eq_zero fun c hc => ?_ <;> rw [Finset.mem_filter] at hc
  · exact absurd (inc_of_sameCycle s hc.2.1 (inc_overIn s c)) hd
  · exact absurd (inc_of_sameCycle s hc.2.2 (inc_underIn s c)) hd

theorem sums_zero_of_not_inc' (d e : s.Leg) (he : ¬ s.Inc e) :
    (∑ c ∈ Finset.univ.filter (fun c => s.next.SameCycle d (s.overIn c) ∧
        s.next.SameCycle e (s.underIn c)), (s.sign c : ℤ)) = 0 ∧
      ∑ c ∈ Finset.univ.filter (fun c => s.next.SameCycle e (s.overIn c) ∧
        s.next.SameCycle d (s.underIn c)), (s.sign c : ℤ) = 0 := by
  constructor <;> refine Finset.sum_eq_zero fun c hc => ?_ <;> rw [Finset.mem_filter] at hc
  · exact absurd (inc_of_sameCycle s hc.2.2 (inc_underIn s c)) he
  · exact absurd (inc_of_sameCycle s hc.2.1 (inc_overIn s c)) he

end

section splice
variable (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)

/-- The walk of the splice. -/
def wk : Equiv.Perm (M.C × ZMod 4) := M.walk S conn

/-- The connection of the splice on `S`, straight elsewhere. -/
def tau (u : M.C × ZMod 4) : M.C × ZMod 4 := M.effConn S conn u

theorem wk_apply (u : M.C × ZMod 4) : wk M S conn u = M.α (tau M S conn u) := rfl

theorem tau_of_not_mem (u : M.C × ZMod 4) (hu : u.1 ∉ S) : tau M S conn u = u :=
  M.effConn_of_not_mem _ _ u hu

theorem tau_tau (u : M.C × ZMod 4) : tau M S conn (tau M S conn u) = u :=
  M.effConn_effConn _ _ u

theorem tau_mem (u : M.C × ZMod 4) : (tau M S conn u).1 ∈ S ↔ u.1 ∈ S :=
  M.effConn_mem S conn u

theorem wk_pow_succ' (n : ℕ) (u : M.C × ZMod 4) :
    (wk M S conn ^ (n + 1 + 1)) u = (wk M S conn ^ (n + 1)) (wk M S conn u) := by
  rw [pow_succ _ (n + 1), Equiv.Perm.mul_apply]

open Classical in
/-- The value of `g` at the first leg off `S` after `u` along the walk (`0` if none). -/
noncomputable def ext (g : M.C × ZMod 4 → ℝ) (u : M.C × ZMod 4) : ℝ :=
  if h : ∃ n, ((wk M S conn ^ (n + 1)) u).1 ∉ S then g ((wk M S conn ^ (Nat.find h + 1)) u)
  else 0

/-- A function on the legs of the splice, extended by zero to the legs at `S`. -/
noncomputable def gext (f' : (M.splice S conn).C × ZMod 4 → ℝ) (u : M.C × ZMod 4) : ℝ :=
  if h : u.1 ∉ S then f' (⟨u.1, h⟩, u.2) else 0

/-- The extension of a cycle of the splice: zero on `L`, through `S` along the connection. -/
noncomputable def fext (L : M.C × ZMod 4 → Prop) [DecidablePred L] (g : M.C × ZMod 4 → ℝ)
    (u : M.C × ZMod 4) : ℝ :=
  if u.1 ∈ S then (if L u then 0 else - ext M S conn g (tau M S conn u)) else g u

variable {M S conn}

theorem ext_eq (g : M.C × ZMod 4 → ℝ) (u : M.C × ZMod 4) (k : ℕ)
    (hk : ((wk M S conn ^ (k + 1)) u).1 ∉ S)
    (hmin : ∀ j < k, ((wk M S conn ^ (j + 1)) u).1 ∈ S) :
    ext M S conn g u = g ((wk M S conn ^ (k + 1)) u) := by
  have h : ∃ n, ((wk M S conn ^ (n + 1)) u).1 ∉ S := ⟨k, hk⟩
  rw [ext, dif_pos h]
  congr 3
  rw [Nat.add_right_cancel_iff]
  exact (Nat.find_eq_iff h).2 ⟨hk, fun j hj => not_not.2 (hmin j hj)⟩

theorem ext_none (g : M.C × ZMod 4 → ℝ) (u : M.C × ZMod 4)
    (h : ∀ n, ((wk M S conn ^ (n + 1)) u).1 ∈ S) : ext M S conn g u = 0 := by
  rw [ext, dif_neg]; push Not; exact h

theorem ext_step (g : M.C × ZMod 4 → ℝ) (u : M.C × ZMod 4) (hu : (wk M S conn u).1 ∈ S) :
    ext M S conn g u = ext M S conn g (wk M S conn u) := by
  by_cases h : ∃ n, ((wk M S conn ^ (n + 1)) (wk M S conn u)).1 ∉ S
  · rw [ext_eq g (wk M S conn u) (Nat.find h) (Nat.find_spec h)
      (fun j hj => not_not.1 (Nat.find_min h hj))]
    rw [ext_eq g u (Nat.find h + 1) (by rw [wk_pow_succ']; exact Nat.find_spec h)
      (fun j hj => ?_), wk_pow_succ']
    rcases j with _ | j
    · simpa using hu
    · rw [wk_pow_succ']; exact not_not.1 (Nat.find_min h (by omega))
  · push Not at h
    rw [ext_none g _ h, ext_none g u]
    intro n
    rcases n with _ | n
    · simpa using hu
    · rw [wk_pow_succ']; exact h n

theorem ext_iter (g : M.C × ZMod 4 → ℝ) (y : M.C × ZMod 4) (N : ℕ)
    (hall : ∀ j, 1 ≤ j → j ≤ N → ((wk M S conn ^ j) y).1 ∈ S) :
    ext M S conn g y = ext M S conn g ((wk M S conn ^ N) y) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [ih (fun j h1 h2 => hall j h1 (by omega)), ext_step g _ (by
      rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hall (N + 1) (by omega) le_rfl),
      ← Equiv.Perm.mul_apply, ← pow_succ']

theorem gext_leg (f' : (M.splice S conn).C × ZMod 4 → ℝ) (d : (M.splice S conn).C × ZMod 4) :
    gext M S conn f' (d.1.1, d.2) = f' d := by
  rw [gext, dif_pos d.1.2]
  rfl

theorem ext_gext (f' : (M.splice S conn).C × ZMod 4 → ℝ) (hf : (M.splice S conn).IsCycle f')
    (y : M.C × ZMod 4) (hy : y.1 ∉ S) :
    ext M S conn (gext M S conn f') y = - gext M S conn f' y := by
  set d : (M.splice S conn).C × ZMod 4 := (⟨y.1, hy⟩, y.2)
  obtain ⟨n, hn, hk⟩ := (M.spliceα_eq_iff S conn d _).1 rfl
  have hn' : (wk M S conn ^ (n + 1)) y =
      ((((M.splice S conn).α d).1.1, ((M.splice S conn).α d).2)) := hn
  have hne : ((wk M S conn ^ (n + 1)) y).1 ∉ S := by
    rw [hn']; exact ((M.splice S conn).α d).1.2
  rw [ext_eq _ y n hne hk, hn', gext_leg, hf.1 d]
  exact congrArg Neg.neg (gext_leg f' d).symm

theorem ext_core (g : M.C × ZMod 4 → ℝ)
    (hA : ∀ y : M.C × ZMod 4, y.1 ∉ S → ext M S conn g y = - g y)
    (u : M.C × ZMod 4) (hu : u.1 ∈ S)
    (h : ∃ n, ((wk M S conn ^ (n + 1)) (tau M S conn u)).1 ∉ S) :
    ext M S conn g u = - ext M S conn g (tau M S conn u) := by
  set n := Nat.find h
  set y := (wk M S conn ^ (n + 1)) (tau M S conn u)
  have hy : y.1 ∉ S := Nat.find_spec h
  have hmin : ∀ j < n, ((wk M S conn ^ (j + 1)) (tau M S conn u)).1 ∈ S :=
    fun j hj => not_not.1 (Nat.find_min h hj)
  have e1 : ext M S conn g (tau M S conn u) = g y := ext_eq g _ n hy hmin
  have hmir : ∀ j ≤ n + 1, (wk M S conn ^ j) y =
      tau M S conn ((wk M S conn ^ (n + 1 - j)) (tau M S conn u)) :=
    fun j hj => M.walk_mirror S conn (tau M S conn u) hj hy
  have e2 : ext M S conn g y = ext M S conn g ((wk M S conn ^ (n + 1)) y) :=
    ext_iter g y (n + 1) (fun j h1 h2 => by
      rw [hmir j h2, tau_mem]
      rcases Nat.lt_or_ge j (n + 1) with hj | hj
      · obtain ⟨k, hk⟩ : ∃ k, n + 1 - j = k + 1 := ⟨n - j, by omega⟩
        rw [hk]; exact hmin k (by omega)
      · rw [show n + 1 - j = 0 by omega, pow_zero, Equiv.Perm.one_apply, tau_mem]; exact hu)
  rw [hmir (n + 1) le_rfl, Nat.sub_self, pow_zero, Equiv.Perm.one_apply, tau_tau] at e2
  rw [e1, ← e2, hA y hy]

theorem ext_core' (g : M.C × ZMod 4 → ℝ)
    (hA : ∀ y : M.C × ZMod 4, y.1 ∉ S → ext M S conn g y = - g y)
    (u : M.C × ZMod 4) (hu : u.1 ∈ S) :
    ext M S conn g u = - ext M S conn g (tau M S conn u) := by
  by_cases h : ∃ n, ((wk M S conn ^ (n + 1)) (tau M S conn u)).1 ∉ S
  · exact ext_core g hA u hu h
  by_cases h' : ∃ n, ((wk M S conn ^ (n + 1)) u).1 ∉ S
  · have := ext_core g hA (tau M S conn u) ((tau_mem M S conn u).2 hu) (by rwa [tau_tau])
    rw [tau_tau] at this; linarith
  · push Not at h h'
    rw [ext_none g _ h, ext_none g _ h']; simp

variable (L : M.C × ZMod 4 → Prop) [DecidablePred L]

theorem fext_alpha_aux (g : M.C × ZMod 4 → ℝ)
    (hA : ∀ y : M.C × ZMod 4, y.1 ∉ S → ext M S conn g y = - g y)
    (u : M.C × ZMod 4) (hu : u.1 ∉ S) (hau : (M.α u).1 ∈ S) (hL : ¬ L (M.α u)) :
    fext M S conn L g (M.α u) = - fext M S conn L g u := by
  have hw : wk M S conn u = M.α u := by rw [wk_apply, tau_of_not_mem M S conn u hu]
  have s1 : ext M S conn g u = ext M S conn g (wk M S conn u) :=
    ext_step g u (by rw [hw]; exact hau)
  rw [hw] at s1
  have s2 := hA u hu
  have s3 := ext_core' g hA (M.α u) hau
  simp only [fext, if_pos hau, if_neg hu, if_neg hL]
  linarith

theorem fext_alpha (g : M.C × ZMod 4 → ℝ)
    (hA : ∀ y : M.C × ZMod 4, y.1 ∉ S → ext M S conn g y = - g y)
    (hg : ∀ u : M.C × ZMod 4, u.1 ∉ S → (M.α u).1 ∉ S → g (M.α u) = - g u)
    (hLS : ∀ u, L u → u.1 ∈ S) (hLα : ∀ u, L (M.α u) ↔ L u)
    (u : M.C × ZMod 4) : fext M S conn L g (M.α u) = - fext M S conn L g u := by
  by_cases hL : L u
  · have hL' : L (M.α u) := (hLα u).2 hL
    simp [fext, hLS _ hL, hLS _ hL', hL, hL']
  have hL' : ¬ L (M.α u) := fun h => hL ((hLα u).1 h)
  by_cases hu : u.1 ∈ S <;> by_cases hau : (M.α u).1 ∈ S
  · have e1 : ext M S conn g (tau M S conn u) = ext M S conn g (M.α u) := by
      rw [ext_step g _ (by rw [wk_apply, tau_tau]; exact hau), wk_apply, tau_tau]
    have e2 := ext_core' g hA (M.α u) hau
    simp only [fext, if_pos hau, if_pos hu, if_neg hL, if_neg hL']
    linarith
  · have := fext_alpha_aux L g hA (M.α u) hau (by rw [M.α_α]; exact hu) (by rwa [M.α_α])
    rw [M.α_α] at this; linarith
  · exact fext_alpha_aux L g hA u hu hau hL'
  · simp only [fext, if_neg hau, if_neg hu]
    exact hg u hu hau

theorem fext_pair (g : M.C × ZMod 4 → ℝ)
    (hA : ∀ y : M.C × ZMod 4, y.1 ∉ S → ext M S conn g y = - g y)
    (hLτ : ∀ u, u.1 ∈ S → (L (tau M S conn u) ↔ L u))
    (u : M.C × ZMod 4) (hu : u.1 ∈ S) :
    fext M S conn L g (tau M S conn u) = - fext M S conn L g u := by
  have hu' := (tau_mem M S conn u).2 hu
  by_cases hL : L u
  · simp [fext, hu, hu', hL, (hLτ u hu).2 hL]
  · have hL' : ¬ L (tau M S conn u) := fun h => hL ((hLτ u hu).1 h)
    have := ext_core' g hA u hu
    simp only [fext, if_pos hu, if_pos hu', if_neg hL, if_neg hL', tau_tau]
    linarith

theorem sum_local (h : ZMod 4 → ℝ) (σ : ZMod 4 ≃ ZMod 4)
    (hp : ∀ i, h (σ i) = - h i) : ∑ i, h i = 0 := by
  have e : ∑ i, h (σ i) = ∑ i, h i := Equiv.sum_comp σ h
  simp only [hp, Finset.sum_neg_distrib] at e
  linarith

/-- Corner condition at `u ∈ S` off `L`, from the local shape of the connection. -/
theorem corner (f W : M.C × ZMod 4 → ℝ) (hW1 : ∀ c k, W (c, k) - W (c, k - 1) = f (c, k))
    (u : M.C × ZMod 4) (hpair : f (tau M S conn u) = - f u)
    (hshape : tau M S conn u = (u.1, u.2 - 1) ∨ tau M S conn u = (u.1, u.2 + 1) ∨
      (tau M S conn u = (u.1, u.2 + 2) ∧ f (u.1, u.2 + 1) = 0)) :
    W (tau M S conn u) = W (u.1, u.2 - 1) := by
  obtain ⟨x, i⟩ := u
  rcases hshape with h | h | ⟨h, h0⟩
  · rw [h]
  · rw [h] at hpair ⊢
    have h1 := hW1 x (i + 1)
    have h2 := hW1 x i
    rw [add_sub_cancel_right] at h1
    simp only at hpair h1 h2 ⊢
    linarith
  · rw [h] at hpair ⊢
    have h1 := hW1 x (i + 2)
    have h2 := hW1 x (i + 1)
    have h3 := hW1 x i
    rw [show i + 2 - 1 = i + 1 by ring] at h1
    rw [add_sub_cancel_right] at h2
    simp only at hpair h0 h1 h2 h3 ⊢
    linarith

theorem walk_W (W : M.C × ZMod 4 → ℝ)
    (hW2 : ∀ c' k, W (c', k) = W ((M.α (c', k)).1, (M.α (c', k)).2 - 1))
    (P : M.C × ZMod 4 → Prop) (hP : ∀ u, P u → P (wk M S conn u))
    (hcorner : ∀ u, u.1 ∈ S → P u → W (tau M S conn u) = W (u.1, u.2 - 1))
    (x : M.C × ZMod 4) (hx : x.1 ∉ S) (hPx : P x)
    (n : ℕ) (hk : ∀ k < n, ((wk M S conn ^ (k + 1)) x).1 ∈ S) :
    ∀ j ≤ n, W x = W (((wk M S conn ^ (j + 1)) x).1, ((wk M S conn ^ (j + 1)) x).2 - 1) := by
  have hPj : ∀ j : ℕ, P ((wk M S conn ^ j) x) := by
    intro j
    induction j with
    | zero => exact hPx
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hP _ ih
  intro j
  induction j with
  | zero =>
    intro _
    rw [zero_add, pow_one, wk_apply, tau_of_not_mem M S conn x hx]
    exact hW2 x.1 x.2
  | succ j ih =>
    intro hj
    rw [ih (by omega), pow_succ' _ (j + 1), Equiv.Perm.mul_apply, wk_apply,
      ← hcorner _ (hk j (by omega)) (hPj _)]
    exact hW2 _ _

end splice

/-- Planarity passes to a splice with a local connection, when the legs at `S` not joined to
a neighbour run straight between two legs of a closed set `L` of legs at `S`. -/
theorem planar_splice (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
    (hok : M.ConnOK S conn) (hloc : ∀ d, (conn d).1 = d.1)
    (L : M.C × ZMod 4 → Prop) [DecidablePred L] (hLS : ∀ u, L u → u.1 ∈ S)
    (hLα : ∀ u, L (M.α u) ↔ L u) (hLc : ∀ u, u.1 ∈ S → (L (conn u) ↔ L u))
    (hshape : ∀ u, u.1 ∈ S → ¬ L u →
      conn u = (u.1, u.2 - 1) ∨ conn u = (u.1, u.2 + 1) ∨
        (conn u = (u.1, u.2 + 2) ∧ L (u.1, u.2 + 1)))
    (h : M.Planar) : (M.splice S conn).Planar := by
  intro f' hf
  have htau : ∀ u, u.1 ∈ S → tau M S conn u = conn u := M.effConn_of_mem S conn hok
  have hA := ext_gext f' hf
  have hg : ∀ u : M.C × ZMod 4, u.1 ∉ S → (M.α u).1 ∉ S →
      gext M S conn f' (M.α u) = - gext M S conn f' u := by
    intro u hu hau
    have e := M.splice_α_one S conn (⟨u.1, hu⟩, u.2) hau
    have e2 := hf.1 (⟨u.1, hu⟩, u.2)
    rw [gext, dif_pos hau, gext, dif_pos hu]
    exact (congrArg f' e).symm.trans e2
  have hLτ : ∀ u, u.1 ∈ S → (L (tau M S conn u) ↔ L u) := fun u hu => by
    rw [htau u hu]; exact hLc u hu
  have hpair := fext_pair L (gext M S conn f') hA hLτ
  obtain ⟨W, hW1, hW2⟩ := h (fext M S conn L (gext M S conn f'))
    ⟨fext_alpha L _ hA hg hLS hLα, fun x => by
      by_cases hx : x ∈ S
      · have hc : ∀ i, conn (x, i) = (x, (conn (x, i)).2) := fun i => Prod.ext (hloc _) rfl
        have hcc : ∀ i, (conn (x, (conn (x, i)).2)).2 = i := fun i => by
          rw [← hc, (hok (x, i) hx).2.1]
        refine sum_local _ ⟨fun i => (conn (x, i)).2, fun i => (conn (x, i)).2, hcc, hcc⟩
          fun i => ?_
        have := hpair (x, i) hx
        rw [htau _ hx] at this
        rw [← this, hc i]
        rfl
      · rw [← hf.2 ⟨x, hx⟩]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [fext, if_neg hx, gext, dif_pos hx]⟩
  refine ⟨fun d => W (d.1.1, d.2), fun c' k => ?_, fun c' k => ?_⟩
  · show W (c'.1, k) - W (c'.1, k - 1) = f' (c', k)
    rw [hW1, fext, if_neg c'.2]
    exact gext_leg f' (c', k)
  · obtain ⟨n, hn, hk⟩ := (M.spliceα_eq_iff S conn (c', k) _).1 rfl
    have hn' : (wk M S conn ^ (n + 1)) (c'.1, k) =
        ((((M.splice S conn).α (c', k)).1.1, ((M.splice S conn).α (c', k)).2)) := hn
    have hP : ∀ u, ¬ L u → ¬ L (wk M S conn u) := by
      intro u hu
      rw [wk_apply, hLα]
      by_cases huS : u.1 ∈ S
      · rwa [hLτ u huS]
      · rwa [tau_of_not_mem M S conn u huS]
    have hcorner : ∀ u, u.1 ∈ S → ¬ L u →
        W (tau M S conn u) = W (u.1, u.2 - 1) := by
      intro u hu hLu
      refine corner _ W hW1 u (hpair u hu) ?_
      rw [htau u hu]
      rcases hshape u hu hLu with e | e | ⟨e, e'⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · refine Or.inr (Or.inr ⟨e, ?_⟩)
        simp [fext, hu, e']
    have := walk_W W hW2 (fun u => ¬ L u) hP hcorner (c'.1, k) c'.2
      (fun hL => c'.2 (hLS _ hL)) n hk n le_rfl
    rw [hn'] at this
    exact this

theorem sc_cases (b : Bool) (i : ZMod 4) : smoothConn b i = i + 1 ∨ smoothConn b i = i - 1 := by
  revert i; cases b <;> decide

/-- Planarity passes to both smoothings of a link code. -/
theorem planar_smooth_code (M : LinkCode) (c : M.C) (b : Bool) (h : M.Planar) :
    (M.smooth c b).Planar :=
  planar_splice M {c} _ (M.connOK_smooth c b) (fun _ => rfl) (fun _ => False) (by simp)
    (by simp) (by simp) (fun u _ _ => by
      rcases sc_cases b u.2 with e | e
      · exact Or.inr (Or.inl (by rw [e]))
      · exact Or.inl (by rw [e])) h

/-- Planarity passes to the erasure of the crossings of a closed set `L` of legs, closed under
the edges and under the opposite leg, with two opposite legs at every erased crossing. -/
theorem planar_erase_code (M : LinkCode) (S : Finset M.C)
    (L : M.C × ZMod 4 → Prop) [DecidablePred L] (hLS : ∀ u, L u → u.1 ∈ S)
    (hLα : ∀ u, L (M.α u) ↔ L u) (hL2 : ∀ u, L (u.1, u.2 + 2) ↔ L u)
    (hnb : ∀ u, u.1 ∈ S → ¬ L u → L (u.1, u.2 + 1)) (h : M.Planar) : (M.erase S).Planar :=
  planar_splice M S _ (M.connOK_erase S) (fun _ => rfl) L hLS hLα (fun u _ => hL2 u)
    (fun u hu hLu => Or.inr (Or.inr ⟨rfl, hnb u hu hLu⟩)) h

section arc
variable {t : OCode} (U : t.Arc)

theorem mem_passes (u : t.Leg) : u ∈ U.passes ↔ ∃ j < U.len, (t.next ^ j) U.start = u := by
  simp [OCode.Arc.passes, OCode.Arc.pass]

theorem next_mem_passes (hU : U.Closed) (u : t.Leg) :
    t.next u ∈ U.passes ↔ u ∈ U.passes := by
  have hcl : (t.next ^ U.len) U.start = U.start := hU
  rw [mem_passes, mem_passes]
  constructor
  · rintro ⟨j, hj, hju⟩
    rcases j with _ | j
    · refine ⟨U.len - 1, by omega, t.next.injective ?_⟩
      rw [← hju, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
        Nat.sub_add_cancel (by omega), hcl]
    · refine ⟨j, by omega, t.next.injective ?_⟩
      rw [← hju, pow_succ', Equiv.Perm.mul_apply]
  · rintro ⟨j, hj, rfl⟩
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    rcases Nat.lt_or_ge (j + 1) U.len with h | h
    · exact ⟨j + 1, h, rfl⟩
    · refine ⟨0, by omega, ?_⟩
      rw [show j + 1 = U.len by omega, hcl, pow_zero, Equiv.Perm.one_apply]

/-- The legs of a closed arc: its passes and the opposite legs. -/
def legs (u : t.Leg) : Prop := u ∈ U.passes ∨ (u.1, u.2 + 2) ∈ U.passes

instance : DecidablePred (legs U) := fun _ => by unfold legs; infer_instance

theorem zmod4_nb : ∀ i j : ZMod 4, i ≠ j → i + 2 ≠ j → i + 1 = j ∨ i + 1 + 2 = j := by
  decide

/-- Planarity passes to the erasure of a closed arc. -/
theorem planar_erase_closed (h : t.M.Planar) (hU : U.Closed) : (t.erase U.cross).M.Planar := by
  have h4 : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  refine planar_erase_code t.M U.cross (legs U) (fun u hu => ?_) (fun u => ?_) (fun u => ?_)
    (fun u hu hL => ?_) h
  · rcases hu with hu | hu
    · exact Finset.mem_image.2 ⟨_, hu, rfl⟩
    · exact Finset.mem_image.2 ⟨_, hu, rfl⟩
  · have e1 : t.M.α u = t.next (u.1, u.2 + 2) := by
      rw [P3.next_apply]; simp only [h4, Prod.mk.eta]
    have e2 : t.next ((t.M.α u).1, (t.M.α u).2 + 2) = u := by
      rw [P3.next_apply]; simp only [h4, Prod.mk.eta, t.M.α_α]
    unfold legs
    rw [e1, next_mem_passes U hU, ← e1, ← next_mem_passes U hU ((t.M.α u).1, _), e2]
    exact or_comm
  · unfold legs; simp only [h4, Prod.mk.eta]; exact or_comm
  · obtain ⟨p, hp, hpu⟩ := Finset.mem_image.1 hu
    have hp' : (u.1, p.2) ∈ U.passes := by rw [← hpu]; exact hp
    unfold legs at hL ⊢
    push Not at hL
    have hne : u.2 ≠ p.2 := fun e => hL.1 (by rw [← e] at hp'; exact hp')
    have hne2 : u.2 + 2 ≠ p.2 := fun e => hL.2 (by rw [← e] at hp'; exact hp')
    rcases zmod4_nb _ _ hne hne2 with e | e
    · left; rw [e]; exact hp'
    · right; rw [e]; exact hp'

end arc

end P3

/-- Planarity passes to crossing changes. -/
theorem planar_switch (s : OCode) (c : s.M.C) (h : s.M.Planar) : (s.switch c).M.Planar :=
  LinkCode.planar_switch s.M c h

/-- Planarity passes to oriented smoothings. -/
theorem planar_smooth (s : OCode) (c : s.M.C) (h : s.M.Planar) : (s.smooth c).M.Planar :=
  P3.planar_smooth_code s.M c _ h

/-- Two distinct strand cycles of a planar code have intersection number zero: the signs where
the first is over sum to the signs where it is under. -/
theorem intersection_zero (s : OCode) (h : s.M.Planar) (d e : s.Leg)
    (hde : ¬ s.next.SameCycle d e) :
    ∑ c ∈ Finset.univ.filter (fun c => s.next.SameCycle d (s.overIn c) ∧
        s.next.SameCycle e (s.underIn c)), (s.sign c : ℤ) =
      ∑ c ∈ Finset.univ.filter (fun c => s.next.SameCycle e (s.overIn c) ∧
        s.next.SameCycle d (s.underIn c)), (s.sign c : ℤ) := by
  by_cases hd : s.Inc d
  swap
  · obtain ⟨h1, h2⟩ := P3.sums_zero_of_not_inc s d e hd; rw [h1, h2]
  by_cases he : s.Inc e
  swap
  · obtain ⟨h1, h2⟩ := P3.sums_zero_of_not_inc' s d e he; rw [h1, h2]
  obtain ⟨W, hW1, hW2⟩ := h (P3.flow s d) (P3.flow_cycle s d)
  have htel := P3.sum_cycle s e (fun u => W (u.1, u.2 - 1))
  rw [Finset.sum_congr rfl (fun u _ => P3.jump s _ (P3.flow_cycle s d) W hW1 hW2 u),
    Finset.sum_filter, Fintype.sum_prod_type] at htel
  simp only [P3.cross_key s d e he hd, Finset.sum_sub_distrib, sub_eq_zero] at htel
  have : (((∑ c ∈ Finset.univ.filter (fun c => s.next.SameCycle d (s.overIn c) ∧
        s.next.SameCycle e (s.underIn c)), (s.sign c : ℤ)) : ℤ) : ℝ) =
      (((∑ c ∈ Finset.univ.filter (fun c => s.next.SameCycle e (s.overIn c) ∧
        s.next.SameCycle d (s.underIn c)), (s.sign c : ℤ)) : ℤ) : ℝ) := by
    push_cast
    rw [Finset.sum_filter, Finset.sum_filter]
    exact htel
  exact_mod_cast this

/-- After an oriented smoothing, erasing a loop (a closed arc) keeps planarity. -/
theorem planar_smooth_erase (s : OCode) (c : s.M.C) (h : s.M.Planar) (U : (s.smooth c).Arc)
    (hU : U.Closed) : ((s.smooth c).erase U.cross).M.Planar :=
  P3.planar_erase_closed U (planar_smooth s c h) hU

end Khovanov.Code.Params
