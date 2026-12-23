import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic

namespace Khovanov.Code

/-- A diagram code: crossings, the edge involution on legs, and crossing-free circles. The code
need not be planar; planarity is the separate predicate `LinkCode.Planar`. -/
structure LinkCode where
  C : Type
  [fin : Fintype C]
  [dec : DecidableEq C]
  /-- the other end of the edge leaving this leg -/
  α : C × ZMod 4 → C × ZMod 4
  α_α : ∀ d, α (α d) = d
  α_ne : ∀ d, α d ≠ d
  /-- crossing-free circles -/
  free : ℕ

attribute [instance] LinkCode.fin LinkCode.dec

namespace LinkCode

/-- An orientation: `out d` says the link leaves the crossing along leg `d`. -/
structure Orientation (M : LinkCode) where
  out : M.C × ZMod 4 → Bool
  opp : ∀ c i, out (c, i + 2) = !out (c, i)
  edge : ∀ d, out (M.α d) = !out d

/-- The sign of a crossing: with `i` the even leg where the under strand enters, `+1` iff the
over strand leaves along `i + 1`. -/
def sign (M : LinkCode) (o : M.Orientation) (c : M.C) : ℤˣ :=
  if o.out (c, if o.out (c, 0) then 3 else 1) then 1 else -1

/-- Turn the legs at `c` by `k`. -/
def turn (M : LinkCode) (c : M.C) (k : ZMod 4) (d : M.C × ZMod 4) : M.C × ZMod 4 :=
  if d.1 = c then (d.1, d.2 + k) else d

theorem turn_turn (M : LinkCode) (c : M.C) (k l : ZMod 4) (d : M.C × ZMod 4) :
    M.turn c k (M.turn c l d) = M.turn c (l + k) d := by
  unfold turn; split_ifs <;> simp_all [add_assoc]

theorem turn_zero (M : LinkCode) (c : M.C) (d : M.C × ZMod 4) : M.turn c 0 d = d := by
  unfold turn; split_ifs <;> simp

theorem turn_neg_turn (M : LinkCode) (c : M.C) (k : ZMod 4) (d : M.C × ZMod 4) :
    M.turn c (-k) (M.turn c k d) = d := by
  rw [turn_turn, add_neg_cancel, turn_zero]

theorem turn_turn_neg (M : LinkCode) (c : M.C) (k : ZMod 4) (d : M.C × ZMod 4) :
    M.turn c k (M.turn c (-k) d) = d := by
  rw [turn_turn, neg_add_cancel, turn_zero]

/-- Crossing change at `c`: old leg `(c, i)` becomes leg `(c, i + 1)`. -/
def switch (M : LinkCode) (c : M.C) : LinkCode where
  C := M.C
  α d := M.turn c 1 (M.α (M.turn c (-1) d))
  α_α d := by simp [turn_neg_turn, M.α_α, turn_turn_neg]
  α_ne d h := M.α_ne (M.turn c (-1) d) (by
    have := congrArg (M.turn c (-1)) h
    rwa [turn_neg_turn] at this)
  free := M.free

/-- The orientation carried along a crossing change. -/
def Orientation.switch {M : LinkCode} (o : M.Orientation) (c : M.C) :
    (M.switch c).Orientation where
  out d := o.out (M.turn c (-1) d)
  opp c' i := by
    have (c' : M.C) : M.turn c (-1) (c', i + 2) =
        ((M.turn c (-1) (c', i)).1, (M.turn c (-1) (c', i)).2 + 2) := by
      unfold turn; split_ifs <;> simp [add_right_comm]
    exact (congrArg o.out (this c')).trans (o.opp _ _)
  edge d := by
    change o.out (M.turn c (-1) (M.turn c 1 _)) = _
    rw [turn_neg_turn, o.edge]

/-- `conn` is a fixed-point-free involution on the legs of `S`. -/
def ConnOK (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4) : Prop :=
  ∀ d : M.C × ZMod 4, d.1 ∈ S → (conn d).1 ∈ S ∧ conn (conn d) = d ∧ conn d ≠ d

instance (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4) :
    Decidable (M.ConnOK S conn) := by
  unfold ConnOK; infer_instance

/-- The connection used by `splice`: `conn` on the legs of `S` if it is admissible (otherwise
straight through), the identity elsewhere. -/
def effConn (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
    (d : M.C × ZMod 4) : M.C × ZMod 4 :=
  if d.1 ∈ S then (if M.ConnOK S conn then conn d else (d.1, d.2 + 2)) else d

theorem effConn_mem (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
    (d : M.C × ZMod 4) : (M.effConn S conn d).1 ∈ S ↔ d.1 ∈ S := by
  unfold effConn
  by_cases hd : d.1 ∈ S
  · by_cases hc : M.ConnOK S conn
    · simp [hd, hc, (hc d hd).1]
    · simp [hd, hc]
  · simp [hd]

theorem effConn_effConn (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
    (d : M.C × ZMod 4) : M.effConn S conn (M.effConn S conn d) = d := by
  unfold effConn
  by_cases hd : d.1 ∈ S
  · by_cases hc : M.ConnOK S conn
    · simp [hd, hc, (hc d hd).1, (hc d hd).2.1]
    · simp only [hd, hc, if_true, if_false]
      ext <;> simp [add_assoc]; rfl
  · simp [hd]

theorem effConn_ne (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
    (d : M.C × ZMod 4) (hd : d.1 ∈ S) : M.effConn S conn d ≠ d := by
  unfold effConn
  by_cases hc : M.ConnOK S conn
  · simp [hd, hc, (hc d hd).2.2]
  · simp only [hd, hc, if_true, if_false]
    intro h
    have := congrArg Prod.snd h
    simp at this
    exact absurd this (by decide)

/-- `α` as a permutation of the legs. -/
def αPerm (M : LinkCode) : Equiv.Perm (M.C × ZMod 4) :=
  ⟨M.α, M.α, M.α_α, M.α_α⟩

/-- The connection of `splice` as a permutation of the legs. -/
def connPerm (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4) :
    Equiv.Perm (M.C × ZMod 4) :=
  ⟨M.effConn S conn, M.effConn S conn, M.effConn_effConn S conn, M.effConn_effConn S conn⟩

/-- One step of the walk of `splice`: `α ∘ conn`. -/
def walk (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4) :
    Equiv.Perm (M.C × ZMod 4) :=
  M.αPerm * M.connPerm S conn

theorem walk_exists (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
    (d : M.C × ZMod 4) (hd : d.1 ∉ S) : ∃ n, ((M.walk S conn ^ (n + 1)) d).1 ∉ S :=
  ⟨orderOf (M.walk S conn) - 1, by
    rw [Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one]; exact hd⟩

/-- The new edge involution of `splice`: the first return of the walk outside `S`. -/
def spliceα (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
    (d : {c // c ∉ S} × ZMod 4) : {c // c ∉ S} × ZMod 4 :=
  let h := M.walk_exists S conn (d.1.1, d.2) d.1.2
  (⟨((M.walk S conn ^ (Nat.find h + 1)) (d.1.1, d.2)).1, Nat.find_spec h⟩,
    ((M.walk S conn ^ (Nat.find h + 1)) (d.1.1, d.2)).2)

/-- Twice the number of closed loops made only of legs of `S` (walk orbits inside `S`). -/
def loopOrbits (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4) : ℕ :=
  ((Finset.univ.filter fun d : M.C × ZMod 4 => ∀ e, (M.walk S conn).SameCycle d e → e.1 ∈ S).image
    fun d => Finset.univ.filter fun e => (M.walk S conn).SameCycle d e).card

section walk

variable (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)

theorem walk_apply (e : M.C × ZMod 4) : M.walk S conn e = M.α (M.effConn S conn e) := rfl

theorem effConn_of_not_mem (e : M.C × ZMod 4) (he : e.1 ∉ S) : M.effConn S conn e = e := by
  simp [effConn, he]

theorem effConn_of_mem (h : M.ConnOK S conn) (e : M.C × ZMod 4) (he : e.1 ∈ S) :
    M.effConn S conn e = conn e := by
  simp [effConn, he, h]

theorem connPerm_mul_self : M.connPerm S conn * M.connPerm S conn = 1 :=
  Equiv.ext fun e => M.effConn_effConn S conn e

theorem αPerm_mul_self : M.αPerm * M.αPerm = 1 :=
  Equiv.ext fun e => M.α_α e

theorem walk_reverse (x : M.C × ZMod 4) (hx : x.1 ∉ S) (j : ℕ) :
    (M.walk S conn ^ j) x = M.effConn S conn (((M.walk S conn ^ j)⁻¹) x) := by
  have h1 := M.connPerm_mul_self S conn
  have h2 := M.αPerm_mul_self
  have hσi : (M.connPerm S conn)⁻¹ = M.connPerm S conn :=
    (eq_inv_of_mul_eq_one_left h1).symm
  have hαi : (M.αPerm)⁻¹ = M.αPerm := (eq_inv_of_mul_eq_one_left h2).symm
  have hσ : M.connPerm S conn * M.walk S conn * M.connPerm S conn = (M.walk S conn)⁻¹ := by
    rw [walk, mul_inv_rev, hσi, hαi, mul_assoc, mul_assoc, h1, mul_one]
  have hj : M.connPerm S conn * M.walk S conn ^ j * M.connPerm S conn =
      (M.walk S conn ^ j)⁻¹ := by
    have := conj_pow (a := M.connPerm S conn) (b := M.walk S conn) (i := j)
    rw [hσi] at this
    rw [← this, hσ, inv_pow]
  have hx' : M.connPerm S conn x = x := M.effConn_of_not_mem S conn x hx
  rw [← hj]
  change _ = M.connPerm S conn ((M.connPerm S conn * M.walk S conn ^ j * M.connPerm S conn) x)
  simp only [Equiv.Perm.mul_apply, hx']
  exact (M.effConn_effConn S conn _).symm

theorem walk_pow_sub (x : M.C × ZMod 4) {j n : ℕ} (h : j ≤ n) :
    ((M.walk S conn ^ j)⁻¹) ((M.walk S conn ^ n) x) = (M.walk S conn ^ (n - j)) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, Nat.add_sub_cancel_left, ← Equiv.Perm.mul_apply, ← mul_assoc, inv_mul_cancel,
    one_mul]

theorem walk_mirror (x : M.C × ZMod 4) {j n : ℕ} (h : j ≤ n)
    (hn : ((M.walk S conn ^ n) x).1 ∉ S) :
    (M.walk S conn ^ j) ((M.walk S conn ^ n) x) =
      M.effConn S conn ((M.walk S conn ^ (n - j)) x) := by
  rw [M.walk_reverse S conn _ hn, walk_pow_sub _ _ _ _ h]

end walk

/-- Characterisation of the new edge involution by the walk `α ∘ conn`. -/
theorem spliceα_eq_iff (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
    (d d' : {c // c ∉ S} × ZMod 4) :
    M.spliceα S conn d = d' ↔ ∃ n, (M.walk S conn ^ (n + 1)) (d.1.1, d.2) = (d'.1.1, d'.2) ∧
      ∀ k < n, ((M.walk S conn ^ (k + 1)) (d.1.1, d.2)).1 ∈ S := by
  constructor
  · rintro rfl
    refine ⟨_, rfl, fun k hk => ?_⟩
    have := Nat.find_min (M.walk_exists S conn (d.1.1, d.2) d.1.2) hk
    simpa using this
  · rintro ⟨n, hn, hk⟩
    have hfind : Nat.find (M.walk_exists S conn (d.1.1, d.2) d.1.2) = n := by
      rw [Nat.find_eq_iff]
      refine ⟨by rw [hn]; exact d'.1.2, fun k hk' => by simpa using hk k hk'⟩
    unfold spliceα
    simp only [hfind, hn]

theorem spliceα_spliceα (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
    (d : {c // c ∉ S} × ZMod 4) : M.spliceα S conn (M.spliceα S conn d) = d := by
  obtain ⟨n, hn, hk⟩ := (M.spliceα_eq_iff S conn d _).1 rfl
  rw [spliceα_eq_iff]
  set d' := M.spliceα S conn d
  have hd' : d'.1.1 ∉ S := d'.1.2
  have hd : (d.1.1, d.2).1 ∉ S := d.1.2
  have hn' : ((M.walk S conn ^ (n + 1)) (d.1.1, d.2)).1 ∉ S := by rw [hn]; exact hd'
  refine ⟨n, ?_, fun k hkn => ?_⟩
  · rw [← hn, M.walk_mirror S conn _ le_rfl hn', Nat.sub_self, pow_zero,
      Equiv.Perm.one_apply, M.effConn_of_not_mem S conn _ hd]
  · rw [← hn, M.walk_mirror S conn _ (by omega) hn', M.effConn_mem]
    have := hk (n - k - 1) (by omega)
    rwa [show n - k - 1 + 1 = n + 1 - (k + 1) by omega] at this

theorem spliceα_ne (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)
    (d : {c // c ∉ S} × ZMod 4) : M.spliceα S conn d ≠ d := by
  intro h
  obtain ⟨n, hn, hk⟩ := (M.spliceα_eq_iff S conn d d).1 h
  have hn' : ((M.walk S conn ^ (n + 1)) (d.1.1, d.2)).1 ∉ S := by rw [hn]; exact d.1.2
  have key : ∀ j ≤ n + 1, (M.walk S conn ^ j) (d.1.1, d.2) =
      M.effConn S conn ((M.walk S conn ^ (n + 1 - j)) (d.1.1, d.2)) := by
    intro j hj
    have := M.walk_mirror S conn _ hj hn'
    rwa [hn] at this
  obtain ⟨k, hk2 | hk2⟩ := Nat.even_or_odd' (n + 1)
  · have hk0 : k ≠ 0 := by omega
    have h1 := key k (by omega)
    rw [show n + 1 - k = k by omega] at h1
    have hmem := hk (k - 1) (by omega)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at hmem
    exact M.effConn_ne S conn _ hmem h1.symm
  · have h1 := key (k + 1) (by omega)
    rw [show n + 1 - (k + 1) = k by omega, pow_succ', Equiv.Perm.mul_apply, walk_apply] at h1
    exact M.α_ne _ h1

/-- Delete the crossings of `S` and re-trace the edges through `conn`; closed loops made only of
legs of `S` become crossing-free circles. -/
def splice (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4) : LinkCode where
  C := {c // c ∉ S}
  α := M.spliceα S conn
  α_α := M.spliceα_spliceα S conn
  α_ne := M.spliceα_ne S conn
  free := M.free + M.loopOrbits S conn / 2

/-- The orientation induced on a splice whose connection reverses `out`. -/
def Orientation.splice {M : LinkCode} (o : M.Orientation) (S : Finset M.C)
    (conn : M.C × ZMod 4 → M.C × ZMod 4) (h : ∀ d, d.1 ∈ S → o.out (conn d) = !o.out d) :
    (M.splice S conn).Orientation where
  out d := o.out (d.1.1, d.2)
  opp c i := o.opp c.1 i
  edge d := by
    obtain ⟨n, hn, hk⟩ := (M.spliceα_eq_iff S conn d _).1 rfl
    change o.out ((M.spliceα S conn d).1.1, (M.spliceα S conn d).2) = _
    have hc : ∀ e : M.C × ZMod 4, e.1 ∈ S → o.out (M.effConn S conn e) = !o.out e := by
      intro e he
      unfold effConn
      by_cases hok : M.ConnOK S conn
      · simp only [he, hok, if_true]; exact h e he
      · simp only [he, hok, if_true, if_false]; exact o.opp e.1 e.2
    have step : ∀ k ≤ n, o.out ((M.walk S conn ^ (k + 1)) (d.1.1, d.2)) = !o.out (d.1.1, d.2) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [zero_add, pow_one, walk_apply, M.effConn_of_not_mem S conn _ d.1.2, o.edge]
      | succ k ih =>
        intro hkn
        rw [pow_succ', Equiv.Perm.mul_apply, walk_apply, o.edge, hc _ (hk k (by omega)),
          Bool.not_not, ih (by omega)]
    rw [← step n le_rfl, hn]

/-- The values of an orientation at the four legs of a crossing, from those at legs 0 and 1. -/
def crossF (u v : Bool) (j : ZMod 4) : Bool :=
  if j = 0 then u else if j = 1 then v else if j = 2 then !u else !v

/-- Smoothing connection at a crossing: `false` (A) joins legs 0~1, 2~3; `true` (B) 1~2, 3~0. -/
def smoothConn : Bool → ZMod 4 → ZMod 4
  | false, i => if i.val % 2 = 0 then i + 1 else i - 1
  | true, i => if i.val % 2 = 0 then i - 1 else i + 1

/-- The smoothing of `c`: `b = false` is the A- (0-)resolution, `b = true` the B-resolution. -/
def smooth (M : LinkCode) (c : M.C) (b : Bool) : LinkCode :=
  M.splice {c} fun d => (d.1, smoothConn b d.2)

/-- Delete the crossings of `S`, every strand running straight through them. -/
def erase (M : LinkCode) (S : Finset M.C) : LinkCode :=
  M.splice S fun d => (d.1, d.2 + 2)

/-- The orientation induced on an erasure. -/
def Orientation.erase {M : LinkCode} (o : M.Orientation) (S : Finset M.C) :
    (M.erase S).Orientation :=
  o.splice S _ fun d _ => o.opp d.1 d.2

/-- The oriented smoothing: A at a positive crossing, B at a negative one. -/
def Orientation.smooth {M : LinkCode} (o : M.Orientation) (c : M.C) :
    (M.smooth c (decide (M.sign o c = -1))).Orientation :=
  o.splice {c} _ (by
    rintro ⟨c', i⟩ hc
    rw [Finset.mem_singleton] at hc
    subst hc
    have h2 : o.out (c', 2) = !o.out (c', 0) := o.opp c' 0
    have h3 : o.out (c', 3) = !o.out (c', 1) := o.opp c' 1
    set u := o.out (c', 0) with hu
    set v := o.out (c', 1) with hv
    have hF : ∀ j, o.out (c', j) = crossF u v j := by
      intro j; fin_cases j
      · exact hu.symm
      · exact hv.symm
      · exact h2
      · exact h3
    simp only [sign, hF]
    have key : ∀ (u v : Bool) (i : ZMod 4), crossF u v (smoothConn (decide
        ((if crossF u v (if crossF u v 0 = true then 3 else 1) = true then 1 else -1 : ℤˣ) = -1))
        i) = !crossF u v i := by decide
    exact key u v i)

/-- Isomorphism: relabel crossings, and turn each crossing by 0 or 2 (over stays over). -/
structure Iso (M M' : LinkCode) where
  e : M.C ≃ M'.C
  r : M.C → ZMod 4
  r_even : ∀ c, r c = 0 ∨ r c = 2
  comm : ∀ c i, M'.α (e c, i + r c) = let d := M.α (c, i); (e d.1, d.2 + r d.1)
  free_eq : M.free = M'.free

/-- Oriented isomorphism: an isomorphism carrying `out`. -/
structure OIso {M M' : LinkCode} (o : M.Orientation) (o' : M'.Orientation) extends Iso M M' where
  out_eq : ∀ c i, o'.out (e c, i + r c) = o.out (c, i)

/-- Integer-type 1-cycles: antisymmetric on edges, summing to zero at each crossing. -/
def IsCycle (M : LinkCode) (f : M.C × ZMod 4 → ℝ) : Prop :=
  (∀ d, f (M.α d) = - f d) ∧ ∀ c, ∑ i, f (c, i) = 0

/-- Every 1-cycle is the boundary of a corner potential; corner `(c, k)` lies between legs
`k` and `k + 1`. -/
def Planar (M : LinkCode) : Prop :=
  ∀ f, M.IsCycle f → ∃ W : M.C × ZMod 4 → ℝ,
    (∀ c k, W (c, k) - W (c, k - 1) = f (c, k)) ∧
    (∀ c k, W (c, k) = W ((M.α (c, k)).1, (M.α (c, k)).2 - 1))

/-- A triangular face with corners `(x, p)`, `(y, q - 1)`, `(z, r - 1)`. -/
structure Triangle (M : LinkCode) where
  x : M.C
  y : M.C
  z : M.C
  p : ZMod 4
  q : ZMod 4
  r : ZMod 4
  hxy : x ≠ y
  hyz : y ≠ z
  hzx : z ≠ x
  hp : M.α (x, p) = (y, q)
  hq : M.α (y, q - 1) = (z, r)
  hr : M.α (z, r - 1) = (x, p + 1)

namespace Triangle

variable {M : LinkCode} (t : M.Triangle)

/-- The over relation on the three strands (odd legs are over) has no cycle. -/
def Layered : Prop :=
  ¬ ((t.q.val % 2 = 1 ∧ t.r.val % 2 = 1 ∧ t.p.val % 2 = 0) ∨
     (t.q.val % 2 = 0 ∧ t.r.val % 2 = 0 ∧ t.p.val % 2 = 1))

/-- Local coordinates `(i, k)`: leg `k` past the base leg at crossing `x`, `y`, `z` (`i = 0, 1, 2`);
the base legs are `p`, `q`, `r`. -/
def loc (a : Fin 3 × ZMod 4) : M.C × ZMod 4 :=
  if a.1 = 0 then (t.x, t.p + a.2) else if a.1 = 1 then (t.y, t.q + a.2) else (t.z, t.r + a.2)

/-- The local coordinates of a leg at `x`, `y` or `z`. -/
def unloc (d : M.C × ZMod 4) : Option (Fin 3 × ZMod 4) :=
  if d.1 = t.x then some (0, d.2 - t.p) else if d.1 = t.y then some (1, d.2 - t.q)
  else if d.1 = t.z then some (2, d.2 - t.r) else none

/-- A map of local coordinates acting on legs (the identity away from `x`, `y`, `z`). -/
def lift (f : Fin 3 × ZMod 4 → Fin 3 × ZMod 4) (d : M.C × ZMod 4) : M.C × ZMod 4 :=
  match t.unloc d with
  | some a => t.loc (f a)
  | none => d

/-- Slots in local coordinates. -/
def slotF (a : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  if a = (0, 2) then (1, 0) else if a = (1, 0) then (0, 2) else
  if a = (1, 2) then (0, 0) else if a = (0, 0) then (1, 2) else
  if a = (1, 1) then (2, 0) else if a = (2, 0) then (1, 1) else
  if a = (2, 2) then (1, 3) else if a = (1, 3) then (2, 2) else
  if a = (2, 1) then (0, 1) else if a = (0, 1) then (2, 1) else
  if a = (0, 3) then (2, 3) else if a = (2, 3) then (0, 3) else a

/-- New inner edges in local coordinates. -/
def innerF (a : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  if a = (1, 2) then (0, 2) else if a = (0, 2) then (1, 2) else
  if a = (2, 2) then (1, 1) else if a = (1, 1) then (2, 2) else
  if a = (0, 3) then (2, 1) else if a = (2, 1) then (0, 3) else a

/-- Outer legs in local coordinates. -/
def srcF (a : Fin 3 × ZMod 4) : Bool :=
  a = (0, 2) || a = (1, 2) || a = (1, 1) || a = (2, 2) || a = (2, 1) || a = (0, 3)

/-- The edges of the triangle in local coordinates. -/
def αF (a : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  if a = (0, 0) then (1, 0) else if a = (1, 0) then (0, 0) else
  if a = (1, 3) then (2, 0) else if a = (2, 0) then (1, 3) else
  if a = (2, 3) then (0, 1) else if a = (0, 1) then (2, 3) else a

/-- The outer legs of the triangle (slot sources). -/
def IsSrc (d : M.C × ZMod 4) : Prop := (t.unloc d).map srcF = some true

instance (d : M.C × ZMod 4) : Decidable (t.IsSrc d) := by unfold IsSrc; infer_instance

/-- The inner legs of the triangle (slot targets). -/
def IsTgt (d : M.C × ZMod 4) : Prop := (t.unloc d).map srcF = some false

/-- Slots: each outer leg is exchanged with the inner leg it moves to. -/
def slot (d : M.C × ZMod 4) : M.C × ZMod 4 := t.lift slotF d

/-- The new inner edges among the outer legs. -/
def inner (d : M.C × ZMod 4) : M.C × ZMod 4 := t.lift innerF d

/-- The edge involution after the third Reidemeister move. -/
def r3α (d : M.C × ZMod 4) : M.C × ZMod 4 :=
  if t.IsSrc d then t.inner d else t.slot (M.α (t.slot d))

theorem unloc_loc (a : Fin 3 × ZMod 4) : t.unloc (t.loc a) = some a := by
  obtain ⟨i, k⟩ := a
  have h1 := t.hxy
  have h2 := t.hyz
  have h3 := t.hzx
  have h1' := h1.symm
  have h2' := h2.symm
  have h3' := h3.symm
  fin_cases i <;> simp_all [loc, unloc]

theorem loc_of_unloc {d : M.C × ZMod 4} {a : Fin 3 × ZMod 4} (h : t.unloc d = some a) :
    t.loc a = d := by
  obtain ⟨c, k⟩ := d
  unfold unloc at h
  split_ifs at h with h1 h2 h3 <;> cases h <;> simp_all [loc]

theorem unloc_lift (f : Fin 3 × ZMod 4 → Fin 3 × ZMod 4) (d : M.C × ZMod 4) :
    t.unloc (t.lift f d) = (t.unloc d).map f := by
  unfold lift
  cases h : t.unloc d with
  | none => simp [h]
  | some a => simp [unloc_loc]

theorem lift_lift (f g : Fin 3 × ZMod 4 → Fin 3 × ZMod 4) (d : M.C × ZMod 4) :
    t.lift f (t.lift g d) = t.lift (f ∘ g) d := by
  cases h : t.unloc d with
  | none => simp [lift, h]
  | some a => simp [lift, h, unloc_loc]

theorem lift_id (f : Fin 3 × ZMod 4 → Fin 3 × ZMod 4) (hf : ∀ a, f a = a) (d : M.C × ZMod 4) :
    t.lift f d = d := by
  unfold lift
  cases h : t.unloc d with
  | none => rfl
  | some a => show t.loc (f a) = d; rw [hf, t.loc_of_unloc h]

theorem slot_slot (d : M.C × ZMod 4) : t.slot (t.slot d) = d := by
  unfold slot
  rw [lift_lift, lift_id]
  intro a; revert a; decide

theorem isSrc_slot (d : M.C × ZMod 4) : t.IsSrc (t.slot d) ↔ t.IsTgt d := by
  unfold IsSrc IsTgt slot
  rw [unloc_lift]
  cases t.unloc d with
  | none => simp
  | some a =>
    simp only [Option.map_some, Option.some.injEq]
    revert a; decide

theorem α_loc (a : Fin 3 × ZMod 4) (ha : srcF a = false) : M.α (t.loc a) = t.loc (αF a) := by
  have e3 : t.q + 3 = t.q - 1 := by rw [sub_eq_add_neg]; rfl
  have e3' : t.r + 3 = t.r - 1 := by rw [sub_eq_add_neg]; rfl
  have hp := t.hp
  have hq := t.hq
  have hr := t.hr
  have : a = (0, 0) ∨ a = (1, 0) ∨ a = (1, 3) ∨ a = (2, 0) ∨ a = (2, 3) ∨ a = (0, 1) := by
    revert ha; revert a; decide
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [loc, αF, e3, e3']
  · exact hp
  · rw [← hp, M.α_α]
  · exact hq
  · rw [← hq, M.α_α]
  · exact hr
  · rw [← hr, M.α_α]

theorem isTgt_α_of_isTgt {d : M.C × ZMod 4} (h : t.IsTgt d) : t.IsTgt (M.α d) := by
  unfold IsTgt at h ⊢
  cases hd : t.unloc d with
  | none => simp [hd] at h
  | some a =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    rw [← t.loc_of_unloc hd, α_loc _ _ h, unloc_loc, Option.map_some]
    have key : ∀ a, srcF a = false → srcF (αF a) = false := by decide
    rw [key a h]

theorem isTgt_α (d : M.C × ZMod 4) : t.IsTgt (M.α d) ↔ t.IsTgt d :=
  ⟨fun h => M.α_α d ▸ t.isTgt_α_of_isTgt h, t.isTgt_α_of_isTgt⟩

theorem inner_of_isSrc {d : M.C × ZMod 4} (h : t.IsSrc d) :
    t.IsSrc (t.inner d) ∧ t.inner (t.inner d) = d ∧ t.inner d ≠ d := by
  unfold IsSrc at h
  cases hd : t.unloc d with
  | none => simp [hd] at h
  | some a =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    refine ⟨?_, ?_, ?_⟩
    · unfold IsSrc inner
      rw [unloc_lift, hd, Option.map_some, Option.map_some]
      have key : ∀ a, srcF a = true → srcF (innerF a) = true := by decide
      rw [key a h]
    · unfold inner
      rw [lift_lift, lift_id]
      intro a; revert a; decide
    · intro he
      have := congrArg t.unloc he
      unfold inner at this
      rw [unloc_lift, hd, Option.map_some, Option.some.injEq] at this
      have key : ∀ a, srcF a = true → innerF a ≠ a := by decide
      exact key a h this

theorem r3α_r3α (d : M.C × ZMod 4) : t.r3α (t.r3α d) = d := by
  unfold r3α
  by_cases h : t.IsSrc d
  · obtain ⟨h1, h2, _⟩ := t.inner_of_isSrc h
    rw [if_pos h, if_pos h1, h2]
  · have h' : ¬ t.IsSrc (t.slot (M.α (t.slot d))) := by
      rw [isSrc_slot, isTgt_α, ← isSrc_slot, slot_slot]; exact h
    rw [if_neg h, if_neg h', slot_slot, M.α_α, slot_slot]

theorem r3α_ne (d : M.C × ZMod 4) : t.r3α d ≠ d := by
  unfold r3α
  by_cases h : t.IsSrc d
  · rw [if_pos h]; exact (t.inner_of_isSrc h).2.2
  · rw [if_neg h]
    intro he
    have := congrArg t.slot he
    rw [slot_slot] at this
    exact M.α_ne _ this

end Triangle

/-- The third Reidemeister move on a triangular face: each strand exchanges its two crossings. -/
def r3 {M : LinkCode} (t : M.Triangle) : LinkCode where
  C := M.C
  α := t.r3α
  α_α := t.r3α_r3α
  α_ne := t.r3α_ne
  free := M.free

theorem Triangle.out_slot {M : LinkCode} (o : M.Orientation) (t : M.Triangle)
    (d : M.C × ZMod 4) : o.out (t.slot d) = o.out d ∧
      (t.IsSrc d → o.out (t.inner d) = !o.out d) := by
  have A : ∀ i k, o.out (t.loc (i, k + 2)) = !o.out (t.loc (i, k)) := by
    intro i k
    have : t.loc (i, k + 2) = ((t.loc (i, k)).1, (t.loc (i, k)).2 + 2) := by
      unfold Triangle.loc; split_ifs <;> simp [add_assoc]
    rw [this]; exact o.opp _ _
  have B : ∀ a, Triangle.srcF a = false →
      o.out (t.loc (Triangle.αF a)) = !o.out (t.loc a) := by
    intro a ha; rw [← t.α_loc a ha, o.edge]
  have f02 : o.out (t.loc (0, 2)) = !o.out (t.loc (0, 0)) := A 0 0
  have f10 : o.out (t.loc (1, 0)) = !o.out (t.loc (0, 0)) := B (0, 0) rfl
  have f12 : o.out (t.loc (1, 2)) = o.out (t.loc (0, 0)) := 
    (A 1 0).trans (by rw [f10, Bool.not_not])
  have f11 : o.out (t.loc (1, 1)) = !o.out (t.loc (1, 3)) := A 1 3
  have f20 : o.out (t.loc (2, 0)) = !o.out (t.loc (1, 3)) := B (1, 3) rfl
  have f22 : o.out (t.loc (2, 2)) = o.out (t.loc (1, 3)) := 
    (A 2 0).trans (by rw [f20, Bool.not_not])
  have f21 : o.out (t.loc (2, 1)) = !o.out (t.loc (2, 3)) := A 2 3
  have f01 : o.out (t.loc (0, 1)) = !o.out (t.loc (2, 3)) := B (2, 3) rfl
  have f03 : o.out (t.loc (0, 3)) = o.out (t.loc (2, 3)) := 
    (A 0 1).trans (by rw [f01, Bool.not_not])
  have all : ∀ a : Fin 3 × ZMod 4, a = (0, 0) ∨ a = (0, 1) ∨ a = (0, 2) ∨ a = (0, 3) ∨
      a = (1, 0) ∨ a = (1, 1) ∨ a = (1, 2) ∨ a = (1, 3) ∨
      a = (2, 0) ∨ a = (2, 1) ∨ a = (2, 2) ∨ a = (2, 3) := by decide
  unfold Triangle.slot Triangle.inner Triangle.IsSrc Triangle.lift
  cases h : t.unloc d with
  | none => simp
  | some a =>
    rw [← t.loc_of_unloc h]
    simp only [Option.map_some, Option.some.injEq]
    rcases all a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [Triangle.slotF, Triangle.innerF] <;>
      simp [f02, f10, f12, f11, f20, f22, f21, f01, f03]

/-- The orientation after the third Reidemeister move (`out` is unchanged). -/
def Orientation.r3 {M : LinkCode} (o : M.Orientation) (t : M.Triangle) :
    (LinkCode.r3 t).Orientation where
  out := o.out
  opp := o.opp
  edge d := by
    change o.out (t.r3α d) = _
    unfold Triangle.r3α
    split_ifs with h
    · exact (t.out_slot o d).2 h
    · rw [(t.out_slot o _).1, o.edge, (t.out_slot o d).1]

section spliceWalk

variable (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4)

/-- The edges of a splice, characterised by walks. -/
theorem splice_α_eq_iff (d d' : (M.splice S conn).C × ZMod 4) :
    (M.splice S conn).α d = d' ↔
      ∃ n, (M.walk S conn ^ (n + 1)) (d.1.1, d.2) = (d'.1.1, d'.2) ∧
        ∀ k < n, ((M.walk S conn ^ (k + 1)) (d.1.1, d.2)).1 ∈ S :=
  M.spliceα_eq_iff S conn d d'

/-- An edge avoiding `S` survives the splice. -/
theorem splice_α_one (d : (M.splice S conn).C × ZMod 4) (h : (M.α (d.1.1, d.2)).1 ∉ S) :
    (M.splice S conn).α d = (⟨(M.α (d.1.1, d.2)).1, h⟩, (M.α (d.1.1, d.2)).2) := by
  rw [splice_α_eq_iff]
  refine ⟨0, ?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  rw [zero_add, pow_one, walk_apply, M.effConn_of_not_mem S conn _ d.1.2]

/-- An edge passing once through `S`. -/
theorem splice_α_two (hok : M.ConnOK S conn) (d : (M.splice S conn).C × ZMod 4)
    (h1 : (M.α (d.1.1, d.2)).1 ∈ S) (h2 : (M.α (conn (M.α (d.1.1, d.2)))).1 ∉ S) :
    (M.splice S conn).α d =
      (⟨(M.α (conn (M.α (d.1.1, d.2)))).1, h2⟩, (M.α (conn (M.α (d.1.1, d.2)))).2) := by
  have e1 : M.walk S conn (d.1.1, d.2) = M.α (d.1.1, d.2) := by
    rw [walk_apply, M.effConn_of_not_mem S conn _ d.1.2]
  rw [splice_α_eq_iff]
  refine ⟨1, ?_, fun k hk => ?_⟩
  · rw [pow_succ', Equiv.Perm.mul_apply, pow_one, e1, walk_apply, M.effConn_of_mem S conn hok _ h1]
  · obtain rfl : k = 0 := by omega
    rw [zero_add, pow_one, e1]; exact h1

/-- An edge passing twice through `S`. -/
theorem splice_α_three (hok : M.ConnOK S conn) (d : (M.splice S conn).C × ZMod 4)
    (h1 : (M.α (d.1.1, d.2)).1 ∈ S) (h2 : (M.α (conn (M.α (d.1.1, d.2)))).1 ∈ S)
    (h3 : (M.α (conn (M.α (conn (M.α (d.1.1, d.2)))))).1 ∉ S) :
    (M.splice S conn).α d = (⟨(M.α (conn (M.α (conn (M.α (d.1.1, d.2)))))).1, h3⟩,
      (M.α (conn (M.α (conn (M.α (d.1.1, d.2)))))).2) := by
  have e1 : M.walk S conn (d.1.1, d.2) = M.α (d.1.1, d.2) := by
    rw [walk_apply, M.effConn_of_not_mem S conn _ d.1.2]
  have e2 : (M.walk S conn ^ 2) (d.1.1, d.2) = M.α (conn (M.α (d.1.1, d.2))) := by
    rw [pow_succ', Equiv.Perm.mul_apply, pow_one, e1, walk_apply,
      M.effConn_of_mem S conn hok _ h1]
  rw [splice_α_eq_iff]
  refine ⟨2, ?_, fun k hk => ?_⟩
  · rw [pow_succ', Equiv.Perm.mul_apply, e2, walk_apply, M.effConn_of_mem S conn hok _ h2]
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [zero_add, pow_one, e1]; exact h1
    · rw [e2]; exact h2

end spliceWalk

theorem connOK_erase (M : LinkCode) (S : Finset M.C) :
    M.ConnOK S fun d => (d.1, d.2 + 2) := by
  intro d hd
  refine ⟨hd, ?_, ?_⟩
  · ext
    · rfl
    · simp only [add_assoc]; exact add_eq_left.2 (by decide)
  · intro h
    have := congrArg Prod.snd h
    simp only [add_eq_left] at this
    exact absurd this (by decide)

theorem connOK_smooth (M : LinkCode) (c : M.C) (b : Bool) :
    M.ConnOK {c} fun d => (d.1, smoothConn b d.2) := by
  intro d hd
  have key : ∀ b i, smoothConn b (smoothConn b i) = i ∧ smoothConn b i ≠ i := by decide
  refine ⟨hd, ?_, ?_⟩
  · ext
    · rfl
    · exact (key b d.2).1
  · intro h
    exact (key b d.2).2 (congrArg Prod.snd h)

theorem card_switch (M : LinkCode) (c : M.C) :
    Fintype.card (M.switch c).C = Fintype.card M.C := rfl

theorem card_splice (M : LinkCode) (S : Finset M.C) (conn : M.C × ZMod 4 → M.C × ZMod 4) :
    Fintype.card (M.splice S conn).C = Fintype.card M.C - S.card := by
  change Fintype.card {c // c ∉ S} = _
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

theorem card_smooth (M : LinkCode) (c : M.C) (b : Bool) :
    Fintype.card (M.smooth c b).C = Fintype.card M.C - 1 := by
  rw [smooth, card_splice, Finset.card_singleton]

theorem card_erase (M : LinkCode) (S : Finset M.C) :
    Fintype.card (M.erase S).C = Fintype.card M.C - S.card :=
  card_splice _ _ _

theorem card_r3 {M : LinkCode} (t : M.Triangle) :
    Fintype.card (LinkCode.r3 t).C = Fintype.card M.C := rfl

namespace Iso

variable {M M' M'' : LinkCode}

theorem r_add_r (φ : Iso M M') (c : M.C) : φ.r c + φ.r c = 0 := by
  rcases φ.r_even c with h | h <;> rw [h] <;> decide

/-- The map on legs. -/
def leg (φ : Iso M M') (d : M.C × ZMod 4) : M'.C × ZMod 4 := (φ.e d.1, d.2 + φ.r d.1)

theorem α_leg (φ : Iso M M') (d : M.C × ZMod 4) : M'.α (φ.leg d) = φ.leg (M.α d) :=
  φ.comm d.1 d.2

/-- The identity isomorphism. -/
def refl (M : LinkCode) : Iso M M where
  e := Equiv.refl _
  r _ := 0
  r_even _ := Or.inl rfl
  comm c i := by simp
  free_eq := rfl

/-- The inverse isomorphism. -/
def symm (φ : Iso M M') : Iso M' M where
  e := φ.e.symm
  r c := φ.r (φ.e.symm c)
  r_even c := φ.r_even _
  comm c i := by
    have h := φ.comm (φ.e.symm c) (i + φ.r (φ.e.symm c))
    simp only [Equiv.apply_symm_apply, add_assoc, φ.r_add_r, add_zero] at h
    simp only [h, Equiv.symm_apply_apply, add_assoc, φ.r_add_r, add_zero]
  free_eq := φ.free_eq.symm

/-- Composition of isomorphisms. -/
def trans (φ : Iso M M') (ψ : Iso M' M'') : Iso M M'' where
  e := φ.e.trans ψ.e
  r c := φ.r c + ψ.r (φ.e c)
  r_even c := by
    rcases φ.r_even c with h | h <;> rcases ψ.r_even (φ.e c) with h' | h' <;> rw [h, h'] <;>
      decide
  comm c i := by
    have h1 := φ.comm c i
    have h2 := ψ.comm (φ.e c) (i + φ.r c)
    simp only [Equiv.trans_apply, ← add_assoc] at h1 h2 ⊢
    rw [h2, h1]
  free_eq := φ.free_eq.trans ψ.free_eq

/-- An isomorphism from an equivalence of legs commuting with `α` and with `i ↦ i + 1`, turning
each crossing by 0 or 2. -/
def ofLegEquiv (φ : M.C × ZMod 4 ≃ M'.C × ZMod 4) (hα : ∀ d, M'.α (φ d) = φ (M.α d))
    (hrot : ∀ c i, φ (c, i + 1) = ((φ (c, i)).1, (φ (c, i)).2 + 1))
    (heven : ∀ c, (φ (c, 0)).2 = 0 ∨ (φ (c, 0)).2 = 2) (hfree : M.free = M'.free) :
    Iso M M' :=
  have key : ∀ c i, φ (c, i) = ((φ (c, 0)).1, i + (φ (c, 0)).2) := by
    intro c i
    have hn : ∀ n : ℕ, φ (c, (n : ZMod 4)) = ((φ (c, 0)).1, (n : ZMod 4) + (φ (c, 0)).2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, hrot, ih, add_right_comm]
    have := hn i.val
    rwa [ZMod.natCast_zmod_val] at this
  { e :=
      { toFun := fun c => (φ (c, 0)).1
        invFun := fun c => (φ.symm (c, 0)).1
        left_inv := fun c => by
          have h := key c (-(φ (c, 0)).2)
          rw [neg_add_cancel] at h
          simp only [← h, Equiv.symm_apply_apply]
        right_inv := fun c => by
          have h := key (φ.symm (c, 0)).1 (φ.symm (c, 0)).2
          simp only [Prod.mk.eta, Equiv.apply_symm_apply] at h
          exact (congrArg Prod.fst h).symm }
    r := fun c => (φ (c, 0)).2
    r_even := heven
    comm := fun c i => by
      simp only [Equiv.coe_fn_mk]
      rw [← key, hα, key (M.α (c, i)).1]
    free_eq := hfree }

end Iso

namespace OIso

variable {M M' M'' : LinkCode} {o : M.Orientation} {o' : M'.Orientation} {o'' : M''.Orientation}

/-- The identity oriented isomorphism. -/
def refl (o : M.Orientation) : OIso o o where
  toIso := Iso.refl M
  out_eq c i := by simp [Iso.refl]

/-- The inverse oriented isomorphism. -/
def symm (φ : OIso o o') : OIso o' o where
  toIso := φ.toIso.symm
  out_eq c i := by
    have h := φ.out_eq (φ.e.symm c) (i + φ.r (φ.e.symm c))
    simp only [Equiv.apply_symm_apply, add_assoc, φ.toIso.r_add_r, add_zero] at h
    simp only [Iso.symm, h]

/-- Composition of oriented isomorphisms. -/
def trans (φ : OIso o o') (ψ : OIso o' o'') : OIso o o'' where
  toIso := φ.toIso.trans ψ.toIso
  out_eq c i := by
    have h1 := φ.out_eq c i
    have h2 := ψ.out_eq (φ.e c) (i + φ.r c)
    simp only [Iso.trans, Equiv.trans_apply, ← add_assoc]
    rw [h2, h1]

/-- An oriented isomorphism from an equivalence of legs commuting with `α`, with `i ↦ i + 1`
and with `out`. -/
def ofLegEquiv (φ : M.C × ZMod 4 ≃ M'.C × ZMod 4) (hα : ∀ d, M'.α (φ d) = φ (M.α d))
    (hrot : ∀ c i, φ (c, i + 1) = ((φ (c, i)).1, (φ (c, i)).2 + 1))
    (heven : ∀ c, (φ (c, 0)).2 = 0 ∨ (φ (c, 0)).2 = 2) (hfree : M.free = M'.free)
    (hout : ∀ d, o'.out (φ d) = o.out d) : OIso o o' where
  toIso := Iso.ofLegEquiv φ hα hrot heven hfree
  out_eq c i := by
    have hn : ∀ n : ℕ, φ (c, (n : ZMod 4)) = ((φ (c, 0)).1, (n : ZMod 4) + (φ (c, 0)).2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, hrot, ih, add_right_comm]
    have := hn i.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← hout (c, i), this]
    rfl

/-- Oriented isomorphisms preserve signs. -/
theorem sign_eq (φ : OIso o o') (c : M.C) : M'.sign o' (φ.e c) = M.sign o c := by
  have hj : ∀ j, o'.out (φ.e c, j) = o.out (c, j - φ.r c) := fun j => by
    have := φ.out_eq c (j - φ.r c)
    rwa [sub_add_cancel] at this
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.opp c 0
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.opp c 1
  set u := o.out (c, 0) with hu
  set v := o.out (c, 1) with hv
  have hF : ∀ j, o.out (c, j) = crossF u v j := by
    intro j; fin_cases j
    · exact hu.symm
    · exact hv.symm
    · exact h2
    · exact h3
  unfold sign
  simp only [hj, hF]
  have key : ∀ (u v : Bool) (r : ZMod 4), (r = 0 ∨ r = 2) →
      (if crossF u v ((if crossF u v (0 - r) = true then 3 else 1) - r) = true then 1 else -1
        : ℤˣ) = if crossF u v (if crossF u v 0 = true then 3 else 1) = true then 1 else -1 := by
    decide
  exact key u v _ (φ.r_even c)

end OIso

theorem turn_eq (M : LinkCode) (c : M.C) (k : ZMod 4) (d : M.C × ZMod 4) :
    M.turn c k d = (d.1, d.2 + if d.1 = c then k else 0) := by
  unfold turn; split_ifs <;> simp

theorem switch_switch_α (M : LinkCode) (c : M.C) (d : M.C × ZMod 4) :
    ((M.switch c).switch c).α d = M.turn c 2 (M.α (M.turn c 2 d)) := by
  show M.turn c 1 (M.turn c 1 (M.α (M.turn c (-1) (M.turn c (-1) d)))) = _
  rw [turn_turn M c, turn_turn M c]
  rfl

/-- Changing a crossing twice turns it by 2. -/
def switchSwitch (M : LinkCode) (c : M.C) : Iso M ((M.switch c).switch c) where
  e := Equiv.refl _
  r c' := if c' = c then 2 else 0
  r_even c' := by split_ifs <;> simp
  comm c' i := by
    refine (switch_switch_α M c _).trans ?_
    change M.turn c 2 (M.α (M.turn c 2 (c', i + if c' = c then (2 : ZMod 4) else 0))) =
      ((M.α (c', i)).1, (M.α (c', i)).2 + if (M.α (c', i)).1 = c then (2 : ZMod 4) else 0)
    rw [← turn_eq M c 2 (c', i), turn_turn,
      show (2 + 2 : ZMod 4) = 0 by decide, turn_zero]
    exact turn_eq M c 2 _
  free_eq := rfl

section transport

variable {M M' : LinkCode} (e : M.C ≃ M'.C) (L : M.C × ZMod 4 ≃ M'.C × ZMod 4)
  (hL : ∀ d, (L d).1 = e d.1) (hα : ∀ d, M'.α (L d) = L (M.α d))
  {S : Finset M.C} {S' : Finset M'.C} (hS : ∀ c, e c ∈ S' ↔ c ∈ S)
  {conn : M.C × ZMod 4 → M.C × ZMod 4} {conn' : M'.C × ZMod 4 → M'.C × ZMod 4}
  (hconn : ∀ d, M'.effConn S' conn' (L d) = L (M.effConn S conn d))

include hα hconn in
theorem walk_conj : M'.walk S' conn' = L.permCongr (M.walk S conn) := by
  ext1 x
  obtain ⟨d, rfl⟩ := L.surjective x
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, walk_apply, walk_apply, hconn, hα]

include hα hconn in
theorem walk_zpow_conj (n : ℤ) (d : M.C × ZMod 4) :
    (M'.walk S' conn' ^ n) (L d) = L ((M.walk S conn ^ n) d) := by
  rw [walk_conj L hα hconn, ← Equiv.permCongrHom_coe, ← map_zpow, Equiv.permCongrHom_coe,
    Equiv.permCongr_apply, Equiv.symm_apply_apply]

include hα hconn in
theorem walk_pow_conj (n : ℕ) (d : M.C × ZMod 4) :
    (M'.walk S' conn' ^ n) (L d) = L ((M.walk S conn ^ n) d) := by
  have := walk_zpow_conj L hα hconn n d
  simpa using this

include hL hS in
theorem mem_conj (d : M.C × ZMod 4) : (L d).1 ∈ S' ↔ d.1 ∈ S := by
  rw [hL, hS]

include hL hS in
theorem mem_conj_symm (d' : M'.C × ZMod 4) : (L.symm d').1 ∉ S ↔ d'.1 ∉ S' := by
  rw [← mem_conj e L hL hS, Equiv.apply_symm_apply]

variable (conn conn') in
/-- The equivalence of legs induced on the splices. -/
def spliceLeg : (M.splice S conn).C × ZMod 4 ≃ (M'.splice S' conn').C × ZMod 4 where
  toFun d := (⟨(L (d.1.1, d.2)).1, (not_congr (mem_conj e L hL hS _)).2 d.1.2⟩,
    (L (d.1.1, d.2)).2)
  invFun d := (⟨(L.symm (d.1.1, d.2)).1, (mem_conj_symm e L hL hS _).2 d.1.2⟩,
    (L.symm (d.1.1, d.2)).2)
  left_inv d := Prod.ext (Subtype.ext (by simp)) (by simp)
  right_inv d := Prod.ext (Subtype.ext (by simp)) (by simp)

theorem spliceLeg_apply (d : (M.splice S conn).C × ZMod 4) :
    ((spliceLeg e L hL hS conn conn' d).1.1, (spliceLeg e L hL hS conn conn' d).2) =
      L (d.1.1, d.2) := rfl

include hα hconn in
theorem splice_α_conj (d : (M.splice S conn).C × ZMod 4) :
    (M'.splice S' conn').α (spliceLeg e L hL hS conn conn' d) =
      spliceLeg e L hL hS conn conn' ((M.splice S conn).α d) := by
  obtain ⟨n, hn, hk⟩ := (M.splice_α_eq_iff S conn d _).1 rfl
  rw [splice_α_eq_iff]
  refine ⟨n, ?_, fun k hkn => ?_⟩
  · rw [spliceLeg_apply, spliceLeg_apply, walk_pow_conj L hα hconn, hn]
  · rw [spliceLeg_apply, walk_pow_conj L hα hconn, mem_conj e L hL hS]
    exact hk k hkn

include hα hconn in
theorem sameCycle_conj (x y : M.C × ZMod 4) :
    (M'.walk S' conn').SameCycle (L x) (L y) ↔ (M.walk S conn).SameCycle x y := by
  unfold Equiv.Perm.SameCycle
  simp only [walk_zpow_conj L hα hconn, L.apply_eq_iff_eq]

include hL hα hS hconn in
theorem loopOrbits_conj : M'.loopOrbits S' conn' = M.loopOrbits S conn := by
  unfold loopOrbits
  have hP : (Finset.univ.filter fun d : M'.C × ZMod 4 =>
      ∀ x, (M'.walk S' conn').SameCycle d x → x.1 ∈ S') =
      (Finset.univ.filter fun d : M.C × ZMod 4 =>
        ∀ x, (M.walk S conn).SameCycle d x → x.1 ∈ S).map L.toEmbedding := by
    ext x
    obtain ⟨d, rfl⟩ := L.surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
    constructor
    · intro h y hy
      rw [← mem_conj e L hL hS]
      exact h _ ((sameCycle_conj L hα hconn d y).2 hy)
    · intro h y hy
      obtain ⟨z, rfl⟩ := L.surjective y
      rw [mem_conj e L hL hS]
      exact h _ ((sameCycle_conj L hα hconn d z).1 hy)
  have hf : ∀ d, (Finset.univ.filter fun x => (M'.walk S' conn').SameCycle (L d) x) =
      (Finset.univ.filter fun x => (M.walk S conn).SameCycle d x).map L.toEmbedding := by
    intro d
    ext x
    obtain ⟨z, rfl⟩ := L.surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply, sameCycle_conj L hα hconn]
  rw [hP, Finset.map_eq_image, Finset.image_image]
  simp only [Function.comp_def, Equiv.coe_toEmbedding, hf]
  rw [← Finset.card_image_of_injective _ (Finset.map_injective L.toEmbedding),
    Finset.image_image]
  rfl

end transport

/-- An isomorphism of splices induced by an equivalence of legs. -/
def Iso.ofSplice {M M' : LinkCode} (e : M.C ≃ M'.C) (L : M.C × ZMod 4 ≃ M'.C × ZMod 4)
    (hL : ∀ d, (L d).1 = e d.1) (hα : ∀ d, M'.α (L d) = L (M.α d))
    {S : Finset M.C} {S' : Finset M'.C} (hS : ∀ c, e c ∈ S' ↔ c ∈ S)
    {conn : M.C × ZMod 4 → M.C × ZMod 4} {conn' : M'.C × ZMod 4 → M'.C × ZMod 4}
    (hconn : ∀ d, M'.effConn S' conn' (L d) = L (M.effConn S conn d))
    (hrot : ∀ c i, L (c, i + 1) = ((L (c, i)).1, (L (c, i)).2 + 1))
    (heven : ∀ c ∉ S, (L (c, 0)).2 = 0 ∨ (L (c, 0)).2 = 2) (hfree : M.free = M'.free) :
    Iso (M.splice S conn) (M'.splice S' conn') :=
  Iso.ofLegEquiv (spliceLeg e L hL hS conn conn') (splice_α_conj e L hL hα hS hconn)
    (fun c i => Prod.ext (Subtype.ext (by simp [spliceLeg, hrot])) (by simp [spliceLeg, hrot]))
    (fun c => heven c.1 c.2)
    (by simp only [splice]; rw [hfree, loopOrbits_conj e L hL hα hS hconn])

namespace Iso

variable {M M' : LinkCode}

/-- The map on legs as an equivalence. -/
def legEquiv (φ : Iso M M') : M.C × ZMod 4 ≃ M'.C × ZMod 4 where
  toFun := φ.leg
  invFun d := (φ.e.symm d.1, d.2 - φ.r (φ.e.symm d.1))
  left_inv d := by simp [leg]
  right_inv d := by simp [leg]

theorem legEquiv_apply (φ : Iso M M') (d : M.C × ZMod 4) : φ.legEquiv d = φ.leg d := rfl

theorem leg_rot (φ : Iso M M') (c : M.C) (i : ZMod 4) :
    φ.legEquiv (c, i + 1) = ((φ.legEquiv (c, i)).1, (φ.legEquiv (c, i)).2 + 1) := by
  simp [legEquiv_apply, leg, add_right_comm]

theorem leg_even (φ : Iso M M') (c : M.C) :
    (φ.legEquiv (c, 0)).2 = 0 ∨ (φ.legEquiv (c, 0)).2 = 2 := by
  simpa [legEquiv_apply, leg] using φ.r_even c

theorem leg_add_two (φ : Iso M M') (d : M.C × ZMod 4) :
    φ.leg (d.1, d.2 + 2) = ((φ.leg d).1, (φ.leg d).2 + 2) := by
  simp [leg, add_right_comm]

theorem connOK_iff (φ : Iso M M') {S : Finset M.C} {S' : Finset M'.C}
    (hS : ∀ c, φ.e c ∈ S' ↔ c ∈ S) {conn : M.C × ZMod 4 → M.C × ZMod 4}
    {conn' : M'.C × ZMod 4 → M'.C × ZMod 4}
    (hc : ∀ d, d.1 ∈ S → conn' (φ.leg d) = φ.leg (conn d)) :
    M'.ConnOK S' conn' ↔ M.ConnOK S conn := by
  have hm : ∀ d, (φ.leg d).1 ∈ S' ↔ d.1 ∈ S := fun d => hS d.1
  constructor
  · intro h d hd
    obtain ⟨h1, h2, h3⟩ := h (φ.leg d) ((hm d).2 hd)
    rw [hc d hd, hm] at h1
    refine ⟨h1, ?_, ?_⟩
    · apply φ.legEquiv.injective
      rw [legEquiv_apply, legEquiv_apply, ← hc _ h1, ← hc d hd, h2]
    · intro he; apply h3; rw [hc d hd, he]
  · intro h d' hd'
    obtain ⟨d, rfl⟩ := φ.legEquiv.surjective d'
    rw [legEquiv_apply] at hd' ⊢
    have hd := (hm d).1 hd'
    obtain ⟨h1, h2, h3⟩ := h d hd
    rw [hc d hd]
    refine ⟨(hm _).2 h1, ?_, ?_⟩
    · rw [hc _ h1, h2]
    · intro he; exact h3 (φ.legEquiv.injective he)

theorem effConn_leg (φ : Iso M M') {S : Finset M.C} {S' : Finset M'.C}
    (hS : ∀ c, φ.e c ∈ S' ↔ c ∈ S) {conn : M.C × ZMod 4 → M.C × ZMod 4}
    {conn' : M'.C × ZMod 4 → M'.C × ZMod 4}
    (hc : ∀ d, d.1 ∈ S → conn' (φ.leg d) = φ.leg (conn d)) (d : M.C × ZMod 4) :
    M'.effConn S' conn' (φ.legEquiv d) = φ.legEquiv (M.effConn S conn d) := by
  have hok := φ.connOK_iff hS hc
  have hm : (φ.leg d).1 ∈ S' ↔ d.1 ∈ S := hS d.1
  rw [legEquiv_apply, legEquiv_apply]
  unfold effConn
  by_cases hd : d.1 ∈ S
  · by_cases h : M.ConnOK S conn
    · simp only [hm.2 hd, hd, hok.2 h, h, if_true]; exact hc d hd
    · simp only [hm.2 hd, hd, h, if_true, if_false, mt hok.1 h]; exact (φ.leg_add_two d).symm
  · simp only [hd, if_false, mt hm.1 hd]

/-- Isomorphisms transport splices. -/
def splice (φ : Iso M M') {S : Finset M.C} {S' : Finset M'.C}
    (hS : ∀ c, φ.e c ∈ S' ↔ c ∈ S) {conn : M.C × ZMod 4 → M.C × ZMod 4}
    {conn' : M'.C × ZMod 4 → M'.C × ZMod 4}
    (hc : ∀ d, d.1 ∈ S → conn' (φ.leg d) = φ.leg (conn d)) :
    Iso (M.splice S conn) (M'.splice S' conn') :=
  Iso.ofSplice φ.e φ.legEquiv (fun _ => rfl) φ.α_leg hS (φ.effConn_leg hS hc) φ.leg_rot
    (fun c _ => φ.leg_even c) φ.free_eq

/-- Isomorphisms transport erasures. -/
def erase (φ : Iso M M') (S : Finset M.C) :
    Iso (M.erase S) (M'.erase (S.map φ.e.toEmbedding)) :=
  φ.splice (fun c => by simp) fun d _ => (φ.leg_add_two d).symm

/-- Isomorphisms transport smoothings. -/
def smooth (φ : Iso M M') (c : M.C) (b : Bool) : Iso (M.smooth c b) (M'.smooth (φ.e c) b) :=
  φ.splice (fun c' => by simp) fun d _ => by
    have key : ∀ b (i r : ZMod 4), (r = 0 ∨ r = 2) →
        smoothConn b (i + r) = smoothConn b i + r := by decide
    simp only [leg, key b d.2 _ (φ.r_even d.1)]

end Iso

theorem legKey {M M' : LinkCode} (L : M.C × ZMod 4 ≃ M'.C × ZMod 4)
    (hrot : ∀ c i, L (c, i + 1) = ((L (c, i)).1, (L (c, i)).2 + 1)) (c : M.C) (i : ZMod 4) :
    L (c, i) = ((L (c, 0)).1, i + (L (c, 0)).2) := by
  have hn : ∀ n : ℕ, L (c, (n : ZMod 4)) = ((L (c, 0)).1, (n : ZMod 4) + (L (c, 0)).2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hrot, ih, add_right_comm]
  have := hn i.val
  rwa [ZMod.natCast_zmod_val] at this

/-- Planarity is carried by an equivalence of legs commuting with `α` and `i ↦ i + 1`. -/
theorem planar_of_legEquiv {M M' : LinkCode} (L : M.C × ZMod 4 ≃ M'.C × ZMod 4)
    (hα : ∀ d, M'.α (L d) = L (M.α d))
    (hrot : ∀ c i, L (c, i + 1) = ((L (c, i)).1, (L (c, i)).2 + 1)) (h : M.Planar) :
    M'.Planar := by
  intro f hf
  have hsub : ∀ d : M.C × ZMod 4, L (d.1, d.2 - 1) = ((L d).1, (L d).2 - 1) := by
    intro d
    have := hrot d.1 (d.2 - 1)
    rw [sub_add_cancel] at this
    rw [this]; simp
  obtain ⟨W, hW1, hW2⟩ := h (fun d => f (L d))
    ⟨fun d => by simp only; rw [← hα, hf.1], fun c => by
      rw [← hf.2 (L (c, 0)).1]
      exact Fintype.sum_equiv (Equiv.addRight (L (c, 0)).2) _ _
        (fun i => by
          show f (L (c, i)) = f ((L (c, 0)).1, i + (L (c, 0)).2)
          rw [legKey L hrot c i])⟩
  refine ⟨fun d' => W (L.symm d'), fun c' k => ?_, fun c' k => ?_⟩
  · obtain ⟨d, hd⟩ := L.surjective (c', k)
    have h1 : ((c', k - 1) : M'.C × ZMod 4) = L (d.1, d.2 - 1) := by rw [hsub, hd]
    simp only
    rw [← hd, h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hW1 d.1 d.2
  · obtain ⟨d, hd⟩ := L.surjective (c', k)
    simp only
    rw [← hd, Equiv.symm_apply_apply, hα, ← hsub, Equiv.symm_apply_apply]
    exact hW2 d.1 d.2

/-- Isomorphisms preserve planarity. -/
theorem Iso.planar {M M' : LinkCode} (φ : Iso M M') (h : M.Planar) : M'.Planar :=
  planar_of_legEquiv φ.legEquiv φ.α_leg φ.leg_rot h

/-- Turning the legs at `c` by `k`, as an equivalence. -/
def turnEquiv (M : LinkCode) (c : M.C) (k : ZMod 4) : M.C × ZMod 4 ≃ M.C × ZMod 4 where
  toFun := M.turn c k
  invFun := M.turn c (-k)
  left_inv := M.turn_neg_turn c k
  right_inv := M.turn_turn_neg c k

theorem turn_fst (M : LinkCode) (c : M.C) (k : ZMod 4) (d : M.C × ZMod 4) :
    (M.turn c k d).1 = d.1 := by
  unfold turn; split_ifs <;> rfl

theorem turn_rot (M : LinkCode) (c : M.C) (k : ZMod 4) (c' : M.C) (i : ZMod 4) :
    M.turn c k (c', i + 1) = ((M.turn c k (c', i)).1, (M.turn c k (c', i)).2 + 1) := by
  simp [turn_eq, add_right_comm]

theorem switch_α_turn (M : LinkCode) (c : M.C) (d : M.C × ZMod 4) :
    (M.switch c).α (M.turn c 1 d) = M.turn c 1 (M.α d) := by
  show M.turn c 1 (M.α (M.turn c (-1) (M.turn c 1 d))) = _
  rw [turn_neg_turn]

/-- A crossing change keeps planarity. -/
theorem planar_switch (M : LinkCode) (c : M.C) (h : M.Planar) : (M.switch c).Planar :=
  planar_of_legEquiv (M := M) (M' := M.switch c) (M.turnEquiv c 1) (M.switch_α_turn c)
    (M.turn_rot c 1) h

theorem Iso.leg_turn {M M' : LinkCode} (φ : Iso M M') (c : M.C) (k : ZMod 4)
    (d : M.C × ZMod 4) : φ.leg (M.turn c k d) = M'.turn (φ.e c) k (φ.leg d) := by
  simp only [leg, turn_eq, φ.e.apply_eq_iff_eq]
  split_ifs <;> simp [add_right_comm]

/-- Isomorphisms transport crossing changes. -/
def Iso.switch {M M' : LinkCode} (φ : Iso M M') (c : M.C) :
    Iso (M.switch c) (M'.switch (φ.e c)) where
  e := φ.e
  r := φ.r
  r_even := φ.r_even
  comm c' i := by
    change M'.turn (φ.e c) 1 (M'.α (M'.turn (φ.e c) (-1) (φ.leg (c', i)))) =
      φ.leg (M.turn c 1 (M.α (M.turn c (-1) (c', i))))
    rw [← φ.leg_turn, φ.α_leg, φ.leg_turn]
  free_eq := φ.free_eq

theorem effConn_smooth_turn (M : LinkCode) (c : M.C) (b : Bool) (d : M.C × ZMod 4) :
    M.effConn {c} (fun d => (d.1, smoothConn b d.2)) (M.turn c 1 d) =
      M.turn c 1 (M.effConn {c} (fun d => (d.1, smoothConn (!b) d.2)) d) := by
  have key : ∀ b (i : ZMod 4), smoothConn b (i + 1) = smoothConn (!b) i + 1 := by decide
  obtain ⟨c', i⟩ := d
  by_cases hd : c' = c
  · subst hd
    have hm : (M.turn c' 1 (c', i)).1 ∈ ({c'} : Finset M.C) := by simp [turn_fst]
    rw [effConn_of_mem _ _ _ (M.connOK_smooth c' b) _ hm,
      effConn_of_mem _ _ _ (M.connOK_smooth c' (!b)) _ (Finset.mem_singleton_self _)]
    simp [turn_eq, key]
  · rw [effConn_of_not_mem _ _ _ _ (by simp [turn_fst, hd]),
      effConn_of_not_mem _ _ _ _ (by simpa using hd)]

/-- Smoothing after a crossing change exchanges the two smoothings. -/
def smoothSwitch (M : LinkCode) (c : M.C) (b : Bool) :
    Iso (M.smooth c (!b)) ((M.switch c).smooth c b) :=
  Iso.ofSplice (M := M) (M' := M.switch c) (Equiv.refl _) (M.turnEquiv c 1)
    (M.turn_fst c 1) (M.switch_α_turn c) (fun _ => Iff.rfl)
    (fun d => by
      exact M.effConn_smooth_turn c b d)
    (M.turn_rot c 1)
    (fun c' hc' => by
      left
      show (M.turn c 1 (c', 0)).2 = 0
      rw [turn_eq, if_neg (fun h => hc' (Finset.mem_singleton.2 h))]
      simp)
    rfl

end LinkCode

end Khovanov.Code
