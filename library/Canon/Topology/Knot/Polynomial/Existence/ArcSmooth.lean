import Canon.Topology.Knot.Polynomial.Existence.ArcSwitch

namespace Khovanov.Code
open LinkCode

namespace Params
variable {R : Type*} [CommRing R] (P : Params R)

namespace O3
open OCode

/-- The walk of the oriented smoothing at `g`. -/
def sWalk (E : OCode) (g : E.M.C) : Equiv.Perm E.Leg :=
  E.M.walk {g} fun d => (d.1, smoothConn (decide (E.M.sign E.o g = -1)) d.2)

open Classical in
/-- Where the strand entering along `m` continues after smoothing `g`: `m` itself off `g`, else
the first leg off `g` reached by the smoothing walk (`none`: a free circle). -/
noncomputable def smark (E : OCode) (g : E.M.C) : Option E.Leg → Option (E.smooth g).Leg
  | none => none
  | some m =>
    if h : m.1 = g then
      if hx : ∃ n, ((sWalk E g ^ (n + 1)) m).1 ≠ g then
        some (⟨((sWalk E g ^ (Nat.find hx + 1)) m).1, by
          simpa using Nat.find_spec hx⟩, ((sWalk E g ^ (Nat.find hx + 1)) m).2)
      else none
    else some (⟨m.1, by simpa using h⟩, m.2)

theorem leg_trans {s t u : OCode} (φ : OIso s.o t.o) (ψ : OIso t.o u.o) (d : s.Leg) :
    (φ.trans ψ).leg d = ψ.leg (φ.leg d) :=
  Prod.ext rfl (add_assoc _ _ _).symm

theorem leg_symm' {s t : OCode} (φ : OIso s.o t.o) (d : s.Leg) : φ.symm.leg (φ.leg d) = d := by
  refine Prod.ext (φ.e.symm_apply_apply d.1) ?_
  change d.2 + φ.r d.1 + φ.r (φ.e.symm (φ.e d.1)) = d.2
  rw [φ.e.symm_apply_apply, add_assoc, φ.toIso.r_add_r, add_zero]

theorem leg_symm {s t : OCode} (φ : OIso s.o t.o) (d : t.Leg) : φ.leg (φ.symm.leg d) = d := by
  refine Prod.ext (φ.e.apply_symm_apply d.1) ?_
  change d.2 + φ.r (φ.e.symm d.1) + φ.r (φ.e.symm d.1) = d.2
  rw [add_assoc, φ.toIso.r_add_r, add_zero]

/-- Oriented isomorphism of splices from an equivalence of legs. -/
def oisoSplice {M M' : LinkCode} {o : M.Orientation} {o' : M'.Orientation} (e : M.C ≃ M'.C)
    (L : M.C × ZMod 4 ≃ M'.C × ZMod 4)
    (hL : ∀ d, (L d).1 = e d.1) (hα : ∀ d, M'.α (L d) = L (M.α d))
    {S : Finset M.C} {S' : Finset M'.C} (hS : ∀ c, e c ∈ S' ↔ c ∈ S)
    {conn : M.C × ZMod 4 → M.C × ZMod 4} {conn' : M'.C × ZMod 4 → M'.C × ZMod 4}
    (hconn : ∀ d, M'.effConn S' conn' (L d) = L (M.effConn S conn d))
    (hrot : ∀ c i, L (c, i + 1) = ((L (c, i)).1, (L (c, i)).2 + 1))
    (heven : ∀ c ∉ S, (L (c, 0)).2 = 0 ∨ (L (c, 0)).2 = 2) (hfree : M.free = M'.free)
    {h : ∀ d, d.1 ∈ S → o.out (conn d) = !o.out d}
    {h' : ∀ d, d.1 ∈ S' → o'.out (conn' d) = !o'.out d}
    (hout : ∀ d, o'.out (L d) = o.out d) : OIso (o.splice S conn h) (o'.splice S' conn' h') :=
  OIso.ofLegEquiv (spliceLeg e L hL hS conn conn') (splice_α_conj e L hL hα hS hconn)
    (fun c i => Prod.ext (Subtype.ext (by simp [spliceLeg, hrot])) (by simp [spliceLeg, hrot]))
    (fun c => heven c.1 c.2)
    (by simp only [splice]; rw [hfree, loopOrbits_conj e L hL hα hS hconn])
    (fun d => hout (d.1.1, d.2))

theorem smoothConn_add (b : Bool) (i r : ZMod 4) (hr : r = 0 ∨ r = 2) :
    smoothConn b (i + r) = smoothConn b i + r := by
  revert b i r; decide

theorem smooth_hS {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) :
    ∀ c', φ.e c' ∈ ({φ.e c} : Finset t.M.C) ↔ c' ∈ ({c} : Finset s.M.C) := by simp

theorem smooth_hc {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) (b : Bool) :
    ∀ d : s.Leg, d.1 ∈ ({c} : Finset s.M.C) →
      (fun d : t.Leg => (d.1, smoothConn b d.2)) (φ.leg d) =
        φ.leg ((fun d : s.Leg => (d.1, smoothConn b d.2)) d) := fun d _ => by
  simp only [Iso.leg, smoothConn_add b d.2 _ (φ.r_even d.1)]

/-- Oriented isomorphisms carry splices at one crossing with equal connections. -/
def smoothIsoB {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) (b b' : Bool) (hb : b = b')
    (h : ∀ d : s.Leg, d.1 ∈ ({c} : Finset s.M.C) → s.o.out (d.1, smoothConn b d.2) = !s.o.out d)
    (h' : ∀ d : t.Leg, d.1 ∈ ({φ.e c} : Finset t.M.C) →
      t.o.out (d.1, smoothConn b' d.2) = !t.o.out d) :
    OIso (s.o.splice {c} (fun d => (d.1, smoothConn b d.2)) h)
      (t.o.splice {φ.e c} (fun d => (d.1, smoothConn b' d.2)) h') := by
  subst hb
  exact oisoSplice φ.e φ.toIso.legEquiv (fun _ => rfl) φ.toIso.α_leg (smooth_hS φ c)
    (φ.toIso.effConn_leg (smooth_hS φ c) (smooth_hc φ c b))
    φ.toIso.leg_rot (fun c _ => φ.toIso.leg_even c) φ.free_eq (fun d => φ.out_eq d.1 d.2)

theorem smoothIsoB_leg {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) (b b' : Bool) (hb : b = b')
    (h : ∀ d : s.Leg, d.1 ∈ ({c} : Finset s.M.C) → s.o.out (d.1, smoothConn b d.2) = !s.o.out d)
    (h' : ∀ d : t.Leg, d.1 ∈ ({φ.e c} : Finset t.M.C) →
      t.o.out (d.1, smoothConn b' d.2) = !t.o.out d)
    (d : {x // x ∉ ({c} : Finset s.M.C)} × ZMod 4) :
    ((smoothIsoB φ c b b' hb h h').e d.1).1 = φ.e d.1.1 ∧
      (smoothIsoB φ c b b' hb h h').r d.1 = φ.r d.1.1 := by
  subst hb
  exact ⟨rfl, by simp [smoothIsoB, oisoSplice, OIso.ofLegEquiv, Iso.ofLegEquiv, spliceLeg,
    Iso.legEquiv, Iso.leg]⟩

theorem smooth_out_ok (M : LinkCode) (o : M.Orientation) (c : M.C) (d : M.C × ZMod 4)
    (hc : d.1 ∈ ({c} : Finset M.C)) :
    o.out (d.1, smoothConn (decide (M.sign o c = -1)) d.2) = !o.out d := by
  obtain ⟨c', i⟩ := d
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
  simp only [LinkCode.sign, hF]
  have key : ∀ (u v : Bool) (i : ZMod 4), crossF u v (smoothConn (decide
      ((if crossF u v (if crossF u v 0 = true then 3 else 1) = true then 1 else -1 : ℤˣ) = -1))
      i) = !crossF u v i := by decide
  exact key u v i

/-- Oriented isomorphisms carry oriented smoothings. -/
def smoothIso {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) (c' : t.M.C) (h : φ.e c = c') :
    OIso (s.smooth c).o (t.smooth c').o := by
  subst h
  exact smoothIsoB φ c _ _ (by rw [OIso.sign_eq φ c]) (smooth_out_ok s.M s.o c)
    (smooth_out_ok t.M t.o (φ.e c))

theorem smoothIso_leg {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) (c' : t.M.C)
    (h : φ.e c = c') (d : (s.smooth c).Leg) :
    ((smoothIso φ c c' h).leg d).1.1 = φ.e d.1.1 ∧
      ((smoothIso φ c c' h).leg d).2 = d.2 + φ.r d.1.1 := by
  subst h
  have := smoothIsoB_leg φ c _ _ (by rw [OIso.sign_eq φ c]) (smooth_out_ok s.M s.o c)
    (smooth_out_ok t.M t.o (φ.e c)) d
  exact ⟨this.1, by rw [← this.2]; rfl⟩

theorem sWalk_pow {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) (c' : t.M.C) (h : φ.e c = c')
    (n : ℕ) (d : s.Leg) : (sWalk t c' ^ n) (φ.leg d) = φ.leg ((sWalk s c ^ n) d) := by
  subst h
  have hb : decide (t.M.sign t.o (φ.e c) = -1) = decide (s.M.sign s.o c = -1) := by
    rw [OIso.sign_eq φ c]
  unfold sWalk
  rw [hb]
  exact walk_pow_conj φ.toIso.legEquiv φ.toIso.α_leg
    (φ.toIso.effConn_leg (smooth_hS φ c) (smooth_hc φ c _)) n d

theorem smark_oiso {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) (c' : t.M.C) (h : φ.e c = c')
    (m : Option s.Leg) :
    (smark s c m).map (smoothIso φ c c' h).leg = smark t c' (m.map φ.leg) := by
  have hfst : ∀ d : s.Leg, (φ.leg d).1 = c' ↔ d.1 = c := fun d => by
    rw [← h]; exact φ.e.apply_eq_iff_eq
  cases m with
  | none => rfl
  | some m =>
    simp only [Option.map_some, smark]
    by_cases hm : m.1 = c
    · have hm' : (φ.leg m).1 = c' := (hfst m).2 hm
      rw [dif_pos hm, dif_pos hm']
      have key : ∀ n, ((sWalk t c' ^ (n + 1)) (φ.leg m)).1 ≠ c' ↔
          ((sWalk s c ^ (n + 1)) m).1 ≠ c := fun n => by
        rw [sWalk_pow φ c c' h]; exact not_congr (hfst _)
      by_cases hx : ∃ n, ((sWalk s c ^ (n + 1)) m).1 ≠ c
      · have hx' : ∃ n, ((sWalk t c' ^ (n + 1)) (φ.leg m)).1 ≠ c' :=
          hx.imp fun n hn => (key n).2 hn
        rw [dif_pos hx, dif_pos hx']
        have hf : Nat.find hx' = Nat.find hx := Nat.find_congr' (fun {n} => key n)
        simp only [Option.map_some, Option.some.injEq]
        have hl := smoothIso_leg φ c c' h
          (⟨((sWalk s c ^ (Nat.find hx + 1)) m).1, by simpa using Nat.find_spec hx⟩,
            ((sWalk s c ^ (Nat.find hx + 1)) m).2)
        refine Prod.ext (Subtype.ext ?_) ?_
        · refine hl.1.trans ?_
          dsimp only
          rw [hf, sWalk_pow φ c c' h]; rfl
        · refine hl.2.trans ?_
          dsimp only
          rw [hf, sWalk_pow φ c c' h]; rfl
      · have hx' : ¬ ∃ n, ((sWalk t c' ^ (n + 1)) (φ.leg m)).1 ≠ c' :=
          fun ⟨n, hn⟩ => hx ⟨n, (key n).1 hn⟩
        rw [dif_neg hx, dif_neg hx']
        rfl
    · have hm' : ¬ (φ.leg m).1 = c' := mt (hfst m).1 hm
      rw [dif_neg hm, dif_neg hm']
      have hl := smoothIso_leg φ c c' h (⟨m.1, by simpa using hm⟩, m.2)
      simp only [Option.map_some, Option.some.injEq]
      exact Prod.ext (Subtype.ext hl.1) hl.2

end O3

namespace O3
open OCode

theorem mem_cross (s : OCode) (A : s.Arc) (c : s.M.C) :
    c ∈ A.cross ↔ ∃ j < A.len, (A.pass j).1 = c := by
  simp [OCode.Arc.cross, OCode.Arc.passes]

theorem loopOrbits_nil (M : LinkCode) (S : Finset M.C) (hS : ∀ c, c ∉ S)
    (conn : M.C × ZMod 4 → M.C × ZMod 4) : M.loopOrbits S conn = 0 := by
  unfold LinkCode.loopOrbits
  rw [Finset.filter_false_of_mem (fun d _ h => hS d.1 (h d (Equiv.Perm.SameCycle.refl _ _)))]
  simp

/-- Erasing no crossing is an oriented isomorphism. -/
def eraseNil (t : OCode) (S : Finset t.M.C) (hS : ∀ c, c ∉ S) : OIso t.o (t.erase S).o :=
  OIso.ofLegEquiv
    { toFun := fun d => (⟨d.1, hS d.1⟩, d.2)
      invFun := fun d => (d.1.1, d.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun d => LinkCode.splice_α_one _ _ _ (⟨d.1, hS d.1⟩, d.2) (hS _))
    (fun _ _ => rfl) (fun _ => Or.inl rfl)
    (by
      show t.M.free = t.M.free + t.M.loopOrbits S _ / 2
      rw [loopOrbits_nil _ _ hS]; rfl)
    (fun _ => rfl)

theorem mark_len_zero (t : OCode) (A : t.Arc) (h0 : A.len = 0) (h : A.start.1 ∉ A.cross) :
    A.mark = some (⟨A.start.1, h⟩, A.start.2) := by
  unfold OCode.Arc.mark
  rw [List.range_succ_eq_map, List.find?_cons_of_pos]
  · simp [OCode.Arc.pass, h]
  · simpa [h0, OCode.Arc.pass] using h

theorem mark_some (t : OCode) (A : t.Arc) (d : (t.erase A.cross).Leg) (h : A.mark = some d) :
    ∃ j, (d.1.1, d.2) = A.pass j := by
  unfold OCode.Arc.mark at h
  split at h
  · cases h
  · rename_i j _
    split_ifs at h
    cases h
    exact ⟨j, rfl⟩

theorem mark_none (t : OCode) (A : t.Arc) (h : A.mark = none) (j : ℕ) (hj : j ≤ 4 * t.card)
    (hl : A.len ≤ j) : (A.pass j).1 ∈ A.cross := by
  unfold OCode.Arc.mark at h
  split at h
  · rename_i hf
    have := List.find?_eq_none.1 hf j (List.mem_range.2 (by omega))
    simpa [hl] using this
  · rename_i j' hf
    split_ifs at h with hm
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    exact absurd hm this.2

theorem isPeriodicPt (s : OCode) (d : s.Leg) :
    Function.IsPeriodicPt s.next (orderOf s.next) d := by
  show (⇑s.next)^[orderOf s.next] d = d
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl

theorem period_pos (s : OCode) (d : s.Leg) : 0 < Function.minimalPeriod s.next d :=
  (isPeriodicPt s d).minimalPeriod_pos (orderOf_pos _)

theorem pow_period (s : OCode) (d : s.Leg) :
    (s.next ^ Function.minimalPeriod s.next d) d = d := by
  rw [← Equiv.Perm.iterate_eq_pow]; exact Function.iterate_minimalPeriod

theorem pow_inj (s : OCode) (d : s.Leg) {i j : ℕ} (hi : i < Function.minimalPeriod s.next d)
    (hj : j < Function.minimalPeriod s.next d) (h : (s.next ^ i) d = (s.next ^ j) d) :
    i = j := by
  rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow] at h
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 h

theorem period_le (s : OCode) (d : s.Leg) : Function.minimalPeriod s.next d ≤ 4 * s.card := by
  have := Fintype.card_le_of_injective (fun i : Fin (Function.minimalPeriod s.next d) =>
    (s.next ^ i.1) d) (fun i j h => Fin.ext (pow_inj s d i.2 j.2 h))
  simpa [Fintype.card_prod, ZMod.card, OCode.card, mul_comm] using this

theorem len_le_period (s : OCode) (A : s.Arc) (hA : A.OK) :
    A.len ≤ Function.minimalPeriod s.next A.start := by
  by_contra hlt
  have := hA.2 (Function.minimalPeriod s.next A.start) (by omega) 0 (by omega) (by
    show (s.next ^ Function.minimalPeriod s.next A.start) A.start = (s.next ^ 0) A.start
    rw [pow_period, pow_zero]; rfl)
  exact absurd this (period_pos s A.start).ne'

theorem pass_add_period (s : OCode) (A : s.Arc) (j : ℕ) :
    A.pass (j + Function.minimalPeriod s.next A.start) = A.pass j := by
  show (s.next ^ (j + _)) A.start = (s.next ^ j) A.start
  rw [pow_add, Equiv.Perm.mul_apply, pow_period]

/-- A top or bottom arc with no mark closes up to a closed arc of the same kind with the same
crossings. -/
theorem closed_ext (X : OCode) (B : X.Arc) (hB : B.OK) (h : B.mark = none) :
    (B.IsTop → ∃ U : X.Arc, U.IsTop ∧ U.Closed ∧ U.cross = B.cross) ∧
    (B.IsBottom → ∃ U : X.Arc, U.IsBottom ∧ U.Closed ∧ U.cross = B.cross) := by
  set m := Function.minimalPeriod X.next B.start with hm
  have hlen := len_le_period X B hB
  have hmp := period_pos X B.start
  have hml := period_le X B.start
  have hper := pass_add_period X B
  have hin : ∀ j, j < B.len + m → (B.pass j).1 ∈ B.cross := by
    intro j hj
    by_cases hjl : j < B.len
    · exact (mem_cross X B _).2 ⟨j, hjl, rfl⟩
    by_cases hjm : j < m
    · exact mark_none X B h j (by omega) (by omega)
    · have := hper (j - m)
      rw [Nat.sub_add_cancel (by omega)] at this
      rw [this]; exact (mem_cross X B _).2 ⟨j - m, by omega, rfl⟩
  refine ⟨fun hT => ?_, fun hBo => ?_⟩
  · have hcross : (⟨B.start, m⟩ : X.Arc).cross = B.cross := by
      ext c
      rw [mem_cross, mem_cross]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact (mem_cross X B _).1 (hin j (by simp at hj; omega))
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, by simp; omega, rfl⟩
    refine ⟨⟨B.start, m⟩, ⟨⟨hB.1, fun i hi j hj hij => pow_inj X B.start hi hj hij⟩,
      fun c hc => ?_⟩, pow_period X B.start, hcross⟩
    rw [hcross] at hc
    obtain ⟨i, hi, hpi, hlt⟩ := hT.2 c hc
    refine ⟨i, by simp; omega, hpi, fun j hj hpj => ?_⟩
    by_cases hjl : j < B.len
    · exact hlt j hjl hpj
    · omega
  ·
    let U : X.Arc := ⟨B.pass B.len, m⟩
    have hU : ∀ j, U.pass j = B.pass (B.len + j) := fun j => by
      show (X.next ^ j) ((X.next ^ B.len) B.start) = (X.next ^ (B.len + j)) B.start
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm]
    have hback : ∀ i, i < B.len → U.pass (m - B.len + i) = B.pass i := fun i hi => by
      rw [hU, show B.len + (m - B.len + i) = i + m by omega, hper]
    have hcross : U.cross = B.cross := by
      ext c
      rw [mem_cross, mem_cross]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [hU]
        exact (mem_cross X B _).1 (hin _ (by simp [U] at hj; omega))
      · rintro ⟨j, hj, rfl⟩
        exact ⟨m - B.len + j, by simp [U]; omega, by rw [hback j hj]⟩
    have hUok : U.OK := by
      refine ⟨(P4B.inc_pow X B.start B.len).2 hB.1, fun i hi j hj hij => ?_⟩
      rw [hU, hU] at hij
      have h2 : (X.next ^ (B.len + i)) B.start = (X.next ^ (B.len + j)) B.start := hij
      rw [pow_add, pow_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h2
      exact pow_inj X B.start hi hj ((X.next ^ B.len).injective h2)
    refine ⟨U, ⟨hUok, fun c hc => ?_⟩, ?_, hcross⟩
    · rw [hcross] at hc
      obtain ⟨j, hj, hpj, hlt⟩ := hBo.2 c hc
      refine ⟨m - B.len + j, by simp [U]; omega, by rw [hback j hj]; exact hpj,
        fun i hi hpi => ?_⟩
      rw [hU] at hpi
      by_cases hl : B.len + i < m
      · omega
      · have := hper (B.len + i - m)
        rw [Nat.sub_add_cancel (by omega)] at this
        rw [this] at hpi
        have := hlt _ (by simp [U] at hi; omega) hpi
        omega
    · show (X.next ^ m) (B.pass B.len) = B.pass B.len
      show (X.next ^ m) ((X.next ^ B.len) B.start) = (X.next ^ B.len) B.start
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply,
        pow_period]

end O3

namespace O3
open OCode

/-- An arc not starting at `c`, as an arc of the smoothing at `c`. -/
def trArc (N : OCode) (A : N.Arc) (c : N.M.C) (h : A.start.1 ≠ c) : (N.smooth c).Arc :=
  ⟨(⟨A.start.1, by simpa using h⟩, A.start.2), A.len⟩

/-- The leg of the code under a leg of a smoothing. -/
def up {N : OCode} {c : N.M.C} (d : (N.smooth c).Leg) : N.Leg := (d.1.1, d.2)

theorem up_inj {N : OCode} {c : N.M.C} {d e : (N.smooth c).Leg} (h : up d = up e) : d = e := by
  obtain ⟨⟨x, hx⟩, i⟩ := d
  obtain ⟨⟨y, hy⟩, j⟩ := e
  simp only [up, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem next_up (N : OCode) (c : N.M.C) (d : (N.smooth c).Leg) (h : (N.next (up d)).1 ≠ c) :
    up ((N.smooth c).next d) = N.next (up d) := by
  have h' : (N.M.α (d.1.1, d.2 + 2)).1 ∉ ({c} : Finset N.M.C) := by
    rw [Finset.mem_singleton]; exact h
  have := LinkCode.splice_α_one N.M {c}
    (fun d => (d.1, smoothConn (decide (N.M.sign N.o c = -1)) d.2)) (d.1, d.2 + 2) h'
  change up ((N.M.splice {c} _).α (d.1, d.2 + 2)) = _
  rw [this]; rfl

theorem underIn_up (N : OCode) (c : N.M.C) (x : (N.smooth c).M.C) :
    up ((N.smooth c).underIn x) = N.underIn x.1 := by
  simp only [OCode.underIn, up]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

theorem overIn_up (N : OCode) (c : N.M.C) (x : (N.smooth c).M.C) :
    up ((N.smooth c).overIn x) = N.overIn x.1 := by
  simp only [OCode.overIn, up]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

section tr
variable (N : OCode) (A : N.Arc) (c : N.M.C) (hc : c ∉ A.cross) (h : A.start.1 ≠ c)

include hc in
theorem tr_pass (j : ℕ) (hj : j < A.len ∨ j = 0) : up ((trArc N A c h).pass j) = A.pass j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j + 1 < A.len := by omega
    have ih' := ih (Or.inl (by omega))
    have hn : (N.next (up ((trArc N A c h).pass j))).1 ≠ c := by
      rw [ih']
      intro he
      apply hc
      rw [← he]
      exact (mem_cross N A _).2 ⟨j + 1, hj', by
        show ((N.next ^ (j + 1)) A.start).1 = _
        rw [pow_succ', Equiv.Perm.mul_apply]; rfl⟩
    show up (((N.smooth c).next ^ (j + 1)) _) = (N.next ^ (j + 1)) A.start
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
    exact (next_up N c _ hn).trans (congrArg N.next ih')

include hc in
theorem tr_cross (x : (N.smooth c).M.C) : x ∈ (trArc N A c h).cross ↔ x.1 ∈ A.cross := by
  rw [mem_cross, mem_cross]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by rw [← tr_pass N A c hc h j (Or.inl hj)]; rfl⟩
  · rintro ⟨j, hj, hx⟩
    exact ⟨j, hj, Subtype.ext (by
      rw [← hx, ← tr_pass N A c hc h j (Or.inl hj)]; rfl)⟩

include hc in
theorem tr_ok (hA : A.OK) : (trArc N A c h).OK := by
  refine ⟨hA.1, fun i hi j hj hij => hA.2 i hi j hj ?_⟩
  rw [← tr_pass N A c hc h i (Or.inl hi), ← tr_pass N A c hc h j (Or.inl hj), hij]

include hc in
theorem tr_top (hA : A.IsTop) : (trArc N A c h).IsTop := by
  refine ⟨tr_ok N A c hc h hA.1, fun x hx => ?_⟩
  obtain ⟨i, hi, hpi, hlt⟩ := hA.2 x.1 ((tr_cross N A c hc h x).1 hx)
  refine ⟨i, hi, up_inj ?_, fun j hj hpj => hlt j hj ?_⟩
  · rw [tr_pass N A c hc h i (Or.inl hi), overIn_up, hpi]
  · rw [← tr_pass N A c hc h j (Or.inl hj), hpj, underIn_up]

include hc in
theorem tr_bottom (hA : A.IsBottom) : (trArc N A c h).IsBottom := by
  refine ⟨tr_ok N A c hc h hA.1, fun x hx => ?_⟩
  obtain ⟨j, hj, hpj, hlt⟩ := hA.2 x.1 ((tr_cross N A c hc h x).1 hx)
  refine ⟨j, hj, up_inj ?_, fun i hi hpi => hlt i hi ?_⟩
  · rw [tr_pass N A c hc h j (Or.inl hj), underIn_up, hpj]
  · rw [← tr_pass N A c hc h i (Or.inl hi), hpi, overIn_up]

end tr

theorem sWalk_out (E : OCode) (g : E.M.C) (d : E.Leg) (hd : d.1 = g) :
    E.o.out (sWalk E g d) = E.o.out d := by
  have hm : d.1 ∈ ({g} : Finset E.M.C) := by simp [hd]
  change E.o.out (E.M.α (E.M.effConn {g} _ d)) = _
  rw [E.o.edge, LinkCode.effConn_of_mem _ _ _ (LinkCode.connOK_smooth _ _ _) _ hm,
    smooth_out_ok E.M E.o g d hm, Bool.not_not]

theorem smark_out (E : OCode) (g : E.M.C) (m : E.Leg) (x : (E.smooth g).Leg)
    (h : smark E g (some m) = some x) : E.o.out (x.1.1, x.2) = E.o.out m := by
  simp only [smark] at h
  split_ifs at h with h1 h2
  · cases h
    obtain ⟨hx, hmin⟩ := (Nat.find_eq_iff h2).1 rfl
    have key : ∀ k ≤ Nat.find h2 + 1, E.o.out ((sWalk E g ^ k) m) = E.o.out m := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hk' : ((sWalk E g ^ k) m).1 = g := by
          rcases k with _ | k
          · exact h1
          · by_contra hne; exact hmin k (by omega) hne
        rw [pow_succ', Equiv.Perm.mul_apply, sWalk_out E g _ hk', ih (by omega)]
    exact key _ le_rfl
  · cases h; rfl

end O3

namespace O3
open OCode

section reach
variable {α : Type*} (f : Equiv.Perm α)

/-- `b` is reached from `a` by iterating `f`, every intermediate point satisfying `P`. -/
def Reach (P : α → Prop) (a b : α) : Prop :=
  ∃ n, (f ^ (n + 1)) a = b ∧ ∀ k < n, P ((f ^ (k + 1)) a)

/-- `b` is the first point after `a` outside `P`. -/
def Hit (P : α → Prop) (a b : α) : Prop := Reach f P a b ∧ ¬ P b

variable {f}

theorem reach_mono {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) {a b : α} (h : Reach f P a b) :
    Reach f Q a b := by
  obtain ⟨n, hn, hk⟩ := h
  exact ⟨n, hn, fun k hk' => hPQ _ (hk k hk')⟩

theorem reach_trans {P : α → Prop} {a b c : α} (h1 : Reach f P a b) (hb : P b)
    (h2 : Reach f P b c) : Reach f P a c := by
  obtain ⟨n, hn, hk⟩ := h1
  obtain ⟨m, hm, hl⟩ := h2
  refine ⟨n + 1 + m, ?_, fun k hk' => ?_⟩
  · rw [← hm, ← hn, ← Equiv.Perm.mul_apply, ← pow_add,
      show m + 1 + (n + 1) = n + 1 + m + 1 by omega]
  · rcases lt_trichotomy k n with h | rfl | h
    · exact hk k h
    · rwa [hn]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
      have := hl j (by omega)
      rwa [← hn, ← Equiv.Perm.mul_apply, ← pow_add,
        show j + 1 + (n + 1) = n + j + 1 + 1 by omega] at this

theorem hit_unique {P : α → Prop} {a b b' : α} (h : Hit f P a b) (h' : Hit f P a b') :
    b = b' := by
  obtain ⟨⟨n, hn, hk⟩, hb⟩ := h
  obtain ⟨⟨n', hn', hk'⟩, hb'⟩ := h'
  rcases lt_trichotomy n n' with hl | rfl | hl
  · exact absurd (hn ▸ hk' n hl) hb
  · exact hn.symm.trans hn'
  · exact absurd (hn' ▸ hk n' hl) hb'

theorem pow_succ_apply' (g : Equiv.Perm α) (n : ℕ) (x : α) : (g ^ (n + 1)) x = (g ^ n) (g x) := by
  rw [pow_succ, Equiv.Perm.mul_apply]

theorem hit_or_comm {P Q : α → Prop} {a b : α} :
    Hit f (fun x => P x ∨ Q x) a b ↔ Hit f (fun x => Q x ∨ P x) a b := by
  simp only [Hit, Reach, or_comm]

/-- A run splits at its first exit from `P`. -/
theorem hit_split {P Q : α → Prop} {a y : α} (h : Reach f (fun x => P x ∨ Q x) a y)
    (hy : ¬ P y) : ∃ b, Hit f P a b ∧ (b = y ∨ (Q b ∧ Reach f (fun x => P x ∨ Q x) b y)) := by
  obtain ⟨n, hn, hk⟩ := h
  have hex : ∃ j, ¬ P ((f ^ (j + 1)) a) := ⟨n, by rwa [hn]⟩
  classical
  set j := Nat.find hex
  have hjn : j ≤ n := Nat.find_min' hex (by rwa [hn])
  refine ⟨(f ^ (j + 1)) a, ⟨⟨j, rfl, fun k hk' => ?_⟩, Nat.find_spec hex⟩, ?_⟩
  · by_contra hc; exact Nat.find_min hex hk' hc
  rcases hjn.lt_or_eq with hlt | heq
  · right
    refine ⟨(hk j hlt).resolve_left (Nat.find_spec hex), n - j - 1, ?_, fun k hk' => ?_⟩
    · rw [← hn, ← Equiv.Perm.mul_apply, ← pow_add, show n - j - 1 + 1 + (j + 1) = n + 1 by omega]
    · have := hk (k + j + 1) (by omega)
      rwa [← Equiv.Perm.mul_apply, ← pow_add, show k + 1 + (j + 1) = k + j + 1 + 1 by omega]
  · left; rw [heq, hn]

/-- Composition of first returns. -/
theorem hit_comp {P Q : α → Prop} {a b y : α} (hab : Hit f P a b) (hb : Q b) :
    Hit f (fun x => P x ∨ Q x) a y ↔ Hit f (fun x => P x ∨ Q x) b y := by
  constructor
  · rintro ⟨hr, hy⟩
    obtain ⟨b', hb', h | ⟨-, h⟩⟩ := hit_split hr (fun h => hy (Or.inl h))
    · rw [hit_unique hb' hab] at h
      exact absurd (Or.inr (h ▸ hb)) hy
    · rw [hit_unique hb' hab] at h
      exact ⟨h, hy⟩
  · rintro ⟨hr, hy⟩
    exact ⟨reach_trans (reach_mono (fun _ h => Or.inl h) hab.1) (Or.inr hb) hr, hy⟩

/-- Runs agree for permutations agreeing on the points where the run continues. -/
theorem reach_congr {f' : Equiv.Perm α} {P T : α → Prop} (hPT : ∀ x, P x → T x)
    (hff : ∀ x, T x → f' x = f x) {a b : α} (ha : T a) (h : Reach f P a b) : Reach f' P a b := by
  obtain ⟨n, hn, hk⟩ := h
  have key : ∀ k ≤ n, (f' ^ (k + 1)) a = (f ^ (k + 1)) a := by
    intro k
    induction k with
    | zero => intro _; simpa using hff a ha
    | succ k ih =>
      intro hkn
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hff _ (hPT _ (hk k (by omega))),
        ← Equiv.Perm.mul_apply, ← pow_succ']
  exact ⟨n, (key n le_rfl).trans hn, fun k hkn => by rw [key k hkn.le]; exact hk k hkn⟩

section lift
variable {β : Type*} {g : Equiv.Perm β} {ι : β → α} {Pa R : α → Prop} {P' S : β → Prop}
  (hstep : ∀ x, S x → Hit f Pa (ι x) (ι (g x))) (hS : ∀ x, P' x → S x)
  (hR : ∀ x, R (ι x) ↔ P' x)

include hstep hS hR in
/-- A first return of a first-return map is a first return of the permutation. -/
theorem hit_lift (x₀ y : β) (h0 : S x₀) (h : Hit g P' x₀ y) :
    Hit f (fun a => Pa a ∨ R a) (ι x₀) (ι y) := by
  obtain ⟨⟨n, hn, hk⟩, hy⟩ := h
  induction n generalizing x₀ with
  | zero =>
    rw [zero_add, pow_one] at hn
    subst hn
    obtain ⟨hr, hp⟩ := hstep x₀ h0
    exact ⟨reach_mono (fun _ h => Or.inl h) hr, fun h => h.elim hp fun h => hy ((hR _).1 h)⟩
  | succ n ih =>
    have h1 : P' (g x₀) := by simpa using hk 0 (by omega)
    have := ih (g x₀) (hS _ h1) ((pow_succ_apply' g (n + 1) x₀).symm.trans hn) (fun k hk' => by
      have := hk (k + 1) (by omega)
      rwa [pow_succ_apply'] at this)
    exact ⟨reach_trans (reach_mono (fun _ h => Or.inl h) (hstep x₀ h0).1) (Or.inr ((hR _).2 h1))
      this.1, this.2⟩

include hstep hS hR in
/-- A first return of the permutation comes from a first return of the first-return map. -/
theorem hit_proj (n : ℕ) : ∀ (x₀ : β) (z : α), S x₀ →
    (f ^ (n + 1)) (ι x₀) = z → (∀ k < n, Pa ((f ^ (k + 1)) (ι x₀)) ∨ R ((f ^ (k + 1)) (ι x₀))) →
    ¬ (Pa z ∨ R z) → ∃ y, Hit g P' x₀ y ∧ ι y = z := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x₀ z h0 hn hk hz
    obtain ⟨⟨m, hm, hl⟩, hp⟩ := hstep x₀ h0
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · have hR1 : R (ι (g x₀)) := by
        have := hk m hmn
        rw [hm] at this
        exact this.resolve_left hp
      obtain ⟨y, ⟨⟨j, hj, hjk⟩, hy⟩, hyz⟩ := ih (n - m - 1) (by omega) (g x₀) z
        (hS _ ((hR _).1 hR1))
        (by rw [← hm, ← Equiv.Perm.mul_apply, ← pow_add,
          show n - m - 1 + 1 + (m + 1) = n + 1 by omega, hn])
        (fun k hk' => by
          have := hk (k + m + 1) (by omega)
          rwa [← hm, ← Equiv.Perm.mul_apply, ← pow_add,
            show k + 1 + (m + 1) = k + m + 1 + 1 by omega])
        hz
      refine ⟨y, ⟨⟨j + 1, ?_, fun k hk' => ?_⟩, hy⟩, hyz⟩
      · rw [pow_succ_apply', hj]
      · rcases k with _ | k
        · simpa using (hR _).1 hR1
        · have := hjk k (by omega)
          rwa [pow_succ_apply']
    · refine ⟨g x₀, ⟨⟨0, by simp, fun k hk => absurd hk (Nat.not_lt_zero _)⟩, fun h => ?_⟩, ?_⟩
      · rw [← hR, hm.symm.trans hn] at h; exact hz (Or.inr h)
      · exact hm.symm.trans hn
    · have := hl n hmn
      rw [hn] at this
      exact absurd (Or.inl this) hz

end lift

end reach

end O3

namespace O3
open OCode

section G
variable (N : OCode) (c : N.M.C)

/-- The connection of the smoothed strand: the smoothing at `c`, straight through elsewhere. -/
def κ (e : N.Leg) : N.Leg :=
  if e.1 = c then (e.1, smoothConn (decide (N.M.sign N.o c = -1)) e.2) else (e.1, e.2 + 2)

theorem κ_κ (e : N.Leg) : κ N c (κ N c e) = e := by
  have key : ∀ b i, smoothConn b (smoothConn b i) = i := by decide
  unfold κ
  by_cases h : e.1 = c
  · simp only [h, if_true, key]
    exact Prod.ext h.symm rfl
  · simp only [h, if_false]
    refine Prod.ext rfl ?_
    show e.2 + 2 + 2 = e.2
    rw [add_assoc, show (2 + 2 : ZMod 4) = 0 by decide, add_zero]

/-- The strand successor of the smoothing at `c`, before skipping the legs at `c`. -/
def G : Equiv.Perm N.Leg := N.M.αPerm * Function.Involutive.toPerm (κ N c) (κ_κ N c)

theorem G_apply (e : N.Leg) : G N c e = N.M.α (κ N c e) := rfl

theorem G_off (e : N.Leg) (h : e.1 ≠ c) : G N c e = N.next e := by
  rw [G_apply, κ, if_neg h]; rfl

theorem G_on (e : N.Leg) (h : e.1 = c) :
    G N c e = N.M.α (e.1, smoothConn (decide (N.M.sign N.o c = -1)) e.2) := by
  rw [G_apply, κ, if_pos h]

/-- The strand successor of the smoothing is the first return of `G` off `c`. -/
theorem xnext_hit (d : (N.smooth c).Leg) :
    Hit (G N c) (fun x => x.1 = c) (up d) (up ((N.smooth c).next d)) := by
  obtain ⟨n, hn, hk⟩ := (N.M.spliceα_eq_iff {c}
    (fun d => (d.1, smoothConn (decide (N.M.sign N.o c = -1)) d.2)) (d.1, d.2 + 2)
    ((N.smooth c).next d)).1 rfl
  have key : ∀ k ≤ n, (N.M.walk {c} (fun d => (d.1, smoothConn (decide (N.M.sign N.o c = -1))
      d.2)) ^ (k + 1)) (d.1.1, d.2 + 2) = (G N c ^ (k + 1)) (up d) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hd : d.1.1 ≠ c := by simpa using d.1.2
      rw [zero_add, pow_one, pow_one, LinkCode.walk_apply,
        LinkCode.effConn_of_not_mem _ _ _ _ (by simpa using hd), G_off N c _ hd]
      rfl
    | succ k ih =>
      intro hkn
      have hm := hk k (by omega)
      rw [ih (by omega)] at hm
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), LinkCode.walk_apply,
        LinkCode.effConn_of_mem _ _ _ (LinkCode.connOK_smooth _ _ _) _ hm,
        pow_succ' (G N c) (k + 1), Equiv.Perm.mul_apply, G_on N c _ (by simpa using hm)]
  refine ⟨⟨n, (key n le_rfl).symm.trans hn, fun k hk' => ?_⟩, ?_⟩
  · have := hk k hk'
    rw [key k hk'.le] at this
    simpa using this
  · have := ((N.smooth c).next d).1.2
    simpa [up] using this

/-- A leg of an erasure as a leg of the code. -/
def dn {N : OCode} {S : Finset N.M.C} (d : (N.erase S).Leg) : N.Leg := (d.1.1, d.2)

/-- The smoothing walk of the erasure, from a leg at `c`, is the first return of `G` off the
erased crossings. -/
theorem swalk_hit (A : N.Arc) (hc : c ∉ A.cross) (m : (N.erase A.cross).Leg)
    (hm : m.1 = ⟨c, hc⟩) :
    Hit (G N c) (fun x => x.1 ∈ A.cross) (dn m) (dn (sWalk (N.erase A.cross) ⟨c, hc⟩ m)) := by
  obtain ⟨⟨mc, hmc⟩, mi⟩ := m
  have hm' : mc = c := congrArg Subtype.val hm
  subst hm'
  set x : (N.erase A.cross).Leg := (⟨mc, hmc⟩, smoothConn (decide (N.M.sign N.o mc = -1)) mi)
  have hsw : sWalk (N.erase A.cross) ⟨mc, hc⟩ (⟨mc, hmc⟩, mi) = (N.erase A.cross).M.α x := by
    unfold sWalk
    rw [LinkCode.walk_apply]
    congr 1
    exact LinkCode.effConn_of_mem _ _ _ (LinkCode.connOK_smooth _ _ _) _
      (Finset.mem_singleton.2 (Subtype.ext rfl))
  rw [hsw]
  obtain ⟨n, hn, hk⟩ := (N.M.spliceα_eq_iff A.cross (fun d => (d.1, d.2 + 2)) x
    ((N.erase A.cross).M.α x)).1 rfl
  have key : ∀ k ≤ n, (N.M.walk A.cross (fun d => (d.1, d.2 + 2)) ^ (k + 1)) (x.1.1, x.2) =
      (G N mc ^ (k + 1)) (dn (⟨⟨mc, hmc⟩, mi⟩ : (N.erase A.cross).Leg)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [zero_add, pow_one, pow_one, LinkCode.walk_apply,
        LinkCode.effConn_of_not_mem _ _ _ _ hmc, G_on N mc _ rfl]
      rfl
    | succ k ih =>
      intro hkn
      have hm := hk k (by omega)
      rw [ih (by omega)] at hm
      have hne : ((G N mc ^ (k + 1)) (dn (⟨⟨mc, hmc⟩, mi⟩ : (N.erase A.cross).Leg))).1 ≠ mc :=
        fun h => hmc (h ▸ hm)
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), LinkCode.walk_apply,
        LinkCode.effConn_of_mem _ _ _ (LinkCode.connOK_erase _ _) _ hm,
        pow_succ' (G N mc) (k + 1), Equiv.Perm.mul_apply, G_off N mc _ hne]
      rfl
  refine ⟨⟨n, (key n le_rfl).symm.trans hn, fun k hk' => ?_⟩, ?_⟩
  · have := hk k hk'
    rwa [key k hk'.le] at this
  · exact ((N.erase A.cross).M.α x).1.2

end G

/-- The continued mark as a first return of the smoothing walk. -/
theorem smark_eq (E : OCode) (g : E.M.C) (m : E.Leg) (hm : m.1 = g) (x : (E.smooth g).Leg) :
    smark E g (some m) = some x ↔ Hit (sWalk E g) (fun d => d.1 = g) m (x.1.1, x.2) := by
  classical
  simp only [smark, dif_pos hm]
  split_ifs with hx
  · have hH : Hit (sWalk E g) (fun d => d.1 = g) m ((sWalk E g ^ (Nat.find hx + 1)) m) :=
      ⟨⟨Nat.find hx, rfl, fun k hk => by
        by_contra hc; exact Nat.find_min hx hk hc⟩, Nat.find_spec hx⟩
    constructor
    · rintro hxe
      cases hxe
      exact hH
    · intro h
      have := hit_unique hH h
      obtain ⟨⟨x1, hx1⟩, x2⟩ := x
      congr 1
      have h1 := congrArg Prod.fst this
      have h2 := congrArg Prod.snd this
      exact Prod.ext (Subtype.ext h1) h2
  · simp only [false_iff]
    rintro ⟨⟨n, hn, -⟩, hne⟩
    exact hx ⟨n, by rw [hn]; exact hne⟩

end O3

namespace O3
open OCode

/-- Two incoming legs at one crossing with the same parity are equal. -/
theorem inc_inj (s : OCode) (d d' : s.Leg) (hd : s.Inc d) (hd' : s.Inc d') (h1 : d.1 = d'.1)
    (h2 : d.2.val % 2 = d'.2.val % 2) : d = d' := by
  obtain ⟨c, i⟩ := d
  obtain ⟨c', j⟩ := d'
  simp only at h1 h2
  subst h1
  have key : ∀ i j : ZMod 4, i.val % 2 = j.val % 2 → j = i ∨ j = i + 2 := by decide
  rcases key i j h2 with rfl | rfl
  · rfl
  · have h := s.o.opp c i
    unfold OCode.Inc at hd hd'
    rw [hd'] at h
    rw [hd] at h
    exact absurd h (by decide)

/-- A strand cycle has at most two passes per crossing. -/
theorem period_le_two (s : OCode) (d : s.Leg) (hd : s.Inc d) :
    Function.minimalPeriod s.next d ≤ 2 * s.card := by
  have hinc : ∀ i : ℕ, s.Inc ((s.next ^ i) d) := fun i => (P4B.inc_pow s d i).2 hd
  have := Fintype.card_le_of_injective (fun i : Fin (Function.minimalPeriod s.next d) =>
    (((s.next ^ i.1) d).1, (⟨((s.next ^ i.1) d).2.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)))
    (fun i j h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Fin.ext (pow_inj s d i.2 j.2 (inc_inj s _ _ (hinc _) (hinc _) h.1 h.2)))
  simpa [Fintype.card_prod, OCode.card, mul_comm] using this

theorem pass_last (s : OCode) (A : s.Arc) (hl : 0 < A.len) (k : ℕ) :
    (s.next ^ (k + 1)) (A.pass (A.len - 1)) = A.pass (A.len + k) := by
  show (s.next ^ (k + 1)) ((s.next ^ (A.len - 1)) A.start) = (s.next ^ (A.len + k)) A.start
  rw [← Equiv.Perm.mul_apply, ← pow_add, show k + 1 + (A.len - 1) = A.len + k by omega]

/-- The mark of an arc of positive length is the first return of the strand successor off the
arc's crossings, from its last pass. -/
theorem mark_eq (s : OCode) (A : s.Arc) (hA : A.OK) (hl : 0 < A.len) (y : s.Leg) :
    A.mark.map dn = some y ↔ Hit s.next (fun x => x.1 ∈ A.cross) (A.pass (A.len - 1)) y := by
  constructor
  · intro hm
    cases hmk : A.mark with
    | none => rw [hmk] at hm; simp at hm
    | some d =>
      rw [hmk] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      subst hm
      unfold OCode.Arc.mark at hmk
      split at hmk
      · cases hmk
      · rename_i j hf
        split_ifs at hmk with hj
        cases hmk
        obtain ⟨hq, -, hmin⟩ := List.find?_range_eq_some.1 hf
        simp only [decide_eq_true_eq] at hq
        refine ⟨⟨j - A.len, ?_, fun k hk => ?_⟩, hj⟩
        · rw [pass_last s A hl, show A.len + (j - A.len) = j by omega]; rfl
        · rw [pass_last s A hl]
          have := hmin (A.len + k) (by omega)
          simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_and,
            not_not] at this
          exact this (by omega)
  · rintro ⟨⟨n, hn, hk⟩, hy⟩
    rw [pass_last s A hl] at hn
    have hk' : ∀ k < n, (A.pass (A.len + k)).1 ∈ A.cross := fun k hk'' => by
      have := hk k hk''
      rwa [pass_last s A hl] at this
    set m := Function.minimalPeriod s.next A.start
    have hnm : n < m := by
      by_contra hge
      have h1 := pass_add_period s A (A.len + (n - m))
      rw [show A.len + (n - m) + m = A.len + n by omega, hn] at h1
      exact hy (h1 ▸ hk' (n - m) (by have := period_pos s A.start; omega))
    have hlm := len_le_period s A hA
    have hm2 := period_le_two s A.start hA.1
    have hfind : (List.range (4 * s.card + 1)).find?
        (fun j => decide (A.len ≤ j ∧ (A.pass j).1 ∉ A.cross)) = some (A.len + n) := by
      rw [List.find?_range_eq_some]
      refine ⟨by simp [hn, hy], List.mem_range.2 (by omega), fun j hj => ?_⟩
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_and,
        not_not]
      intro hj'
      have := hk' (j - A.len) (by omega)
      rwa [show A.len + (j - A.len) = j by omega] at this
    unfold OCode.Arc.mark
    rw [hfind]
    simp only [hn, dif_neg hy, Option.map_some]
    rfl

end O3

namespace O3
open OCode

theorem map_eq_some {α β : Type*} (o : Option α) (f : α → β) (y : β) :
    o.map f = some y ↔ ∃ x, o = some x ∧ f x = y := by
  cases o <;> simp

/-- Marks after a smoothing off an arc not starting at the smoothed crossing: the mark of the
carried arc lies over the leg where the strand of the old mark continues after smoothing. -/
theorem mark_smooth (N : OCode) (A : N.Arc) (hA : A.OK) (c : N.M.C) (hc : c ∉ A.cross)
    (h : A.start.1 ≠ c) :
    (trArc N A c h).mark.map (fun d => (d.1.1.1, d.2)) =
      (smark (N.erase A.cross) ⟨c, hc⟩ A.mark).map (fun d => (d.1.1.1, d.2)) := by
  set B := trArc N A c h with hBdef
  rcases Nat.eq_zero_or_pos A.len with h0 | hl
  · have hB0 : B.start.1 ∉ B.cross := fun hx => by
      obtain ⟨j, hj, -⟩ := (mem_cross _ B _).1 hx
      exact absurd hj (by simp [B, trArc, h0])
    have hA0 : A.start.1 ∉ A.cross := fun hx => by
      obtain ⟨j, hj, -⟩ := (mem_cross _ A _).1 hx; omega
    rw [mark_len_zero _ B (by simp [B, trArc, h0]) hB0, mark_len_zero _ A h0 hA0]
    simp only [Option.map_some, smark]
    split_ifs with h' <;> first | exact absurd (congrArg Subtype.val h') h | rfl
  have hp : up (B.pass (A.len - 1)) = A.pass (A.len - 1) :=
    tr_pass N A c hc h _ (Or.inl (by omega))
  have hpc : (A.pass (A.len - 1)).1 ≠ c := fun he =>
    hc (he ▸ (mem_cross N A _).2 ⟨A.len - 1, by omega, rfl⟩)
  have hR : ∀ x : (N.smooth c).Leg, (up x).1 ∈ A.cross ↔ x.1 ∈ B.cross := fun x =>
    (tr_cross N A c hc h x.1).symm
  have hL : ∀ y, (B.mark.map fun d => (d.1.1.1, d.2)) = some y ↔
      Hit (G N c) (fun x => x.1 = c ∨ x.1 ∈ A.cross) (A.pass (A.len - 1)) y := by
    intro y
    have e1 : (B.mark.map fun d => (d.1.1.1, d.2)) = (B.mark.map dn).map up := by
      rw [Option.map_map]; rfl
    rw [e1, map_eq_some]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' := (mark_eq _ B (tr_ok N A c hc h hA) hl z).1 hz
      rw [← hp]
      exact hit_lift (f := G N c) (g := (N.smooth c).next) (ι := up)
        (Pa := fun x => x.1 = c) (R := fun x => x.1 ∈ A.cross)
        (P' := fun x => x.1 ∈ B.cross) (S := fun _ => True)
        (fun x _ => xnext_hit N c x) (fun _ _ => trivial) hR _ _ trivial hz'
    · rintro ⟨⟨n, hn, hk⟩, hy⟩
      obtain ⟨z, hz, rfl⟩ := hit_proj (f := G N c) (g := (N.smooth c).next) (ι := up)
        (Pa := fun x => x.1 = c) (R := fun x => x.1 ∈ A.cross)
        (P' := fun x => x.1 ∈ B.cross) (S := fun _ => True)
        (fun x _ => xnext_hit N c x) (fun _ _ => trivial) hR n _ y trivial
        (by rw [hp]; exact hn) (fun k hk' => by rw [hp]; exact hk k hk') hy
      exact ⟨z, (mark_eq _ B (tr_ok N A c hc h hA) hl z).2 hz, rfl⟩
  apply Option.ext
  intro y
  rw [hL y]
  have hGN : ∀ b, Hit N.next (fun x => x.1 ∈ A.cross) (A.pass (A.len - 1)) b ↔
      Hit (G N c) (fun x => x.1 ∈ A.cross) (A.pass (A.len - 1)) b := by
    intro b
    have hPT : ∀ x : N.Leg, x.1 ∈ A.cross → x.1 ≠ c := fun x hx he => hc (he ▸ hx)
    exact ⟨fun H => ⟨reach_congr (T := fun x => x.1 ≠ c) hPT
        (fun x hx => G_off N c x hx) hpc H.1, H.2⟩,
      fun H => ⟨reach_congr (T := fun x => x.1 ≠ c) hPT
        (fun x hx => (G_off N c x hx).symm) hpc H.1, H.2⟩⟩
  cases hm : A.mark with
  | none =>
    simp only [smark, Option.map_none, reduceCtorEq, iff_false]
    intro H
    rw [hit_or_comm] at H
    obtain ⟨b, hb, -⟩ := hit_split H.1 (fun hy => H.2 (Or.inl hy))
    have := (mark_eq N A hA hl b).2 ((hGN b).2 hb)
    rw [hm] at this
    exact absurd this (by simp)
  | some d0 =>
    have hG0 : Hit (G N c) (fun x => x.1 ∈ A.cross) (A.pass (A.len - 1)) (dn d0) :=
      (hGN _).1 ((mark_eq N A hA hl _).1 (by rw [hm]; rfl))
    by_cases hd : d0.1 = ⟨c, hc⟩
    · have hc0 : (dn d0).1 = c := congrArg Subtype.val hd
      rw [hit_or_comm, hit_comp hG0 hc0, map_eq_some]
      have hR' : ∀ x : (N.erase A.cross).Leg, (dn x).1 = c ↔ x.1 = ⟨c, hc⟩ := fun x =>
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      constructor
      · intro H
        obtain ⟨⟨n, hn, hk⟩, hy⟩ := H
        obtain ⟨z, hz, rfl⟩ := hit_proj (f := G N c) (g := sWalk (N.erase A.cross) ⟨c, hc⟩)
          (ι := dn) (Pa := fun x => x.1 ∈ A.cross) (R := fun x => x.1 = c)
          (P' := fun x => x.1 = ⟨c, hc⟩) (S := fun x => x.1 = ⟨c, hc⟩)
          (fun x hx => swalk_hit N c A hc x hx) (fun _ h => h) hR' n d0 _ hd hn hk hy
        refine ⟨(⟨z.1, Finset.notMem_singleton.2 hz.2⟩, z.2), (smark_eq _ _ d0 hd _).2 hz, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact hit_lift (f := G N c) (g := sWalk (N.erase A.cross) ⟨c, hc⟩)
          (ι := dn) (Pa := fun x => x.1 ∈ A.cross) (R := fun x => x.1 = c)
          (P' := fun x => x.1 = ⟨c, hc⟩) (S := fun x => x.1 = ⟨c, hc⟩)
          (fun x hx => swalk_hit N c A hc x hx) (fun _ h => h) hR' d0 (x.1.1, x.2) hd
          ((smark_eq _ _ d0 hd _).1 hx)
    · have hs : smark (N.erase A.cross) ⟨c, hc⟩ (some d0) =
          some (⟨d0.1, Finset.notMem_singleton.2 hd⟩, d0.2) := by
        simp only [smark, dif_neg hd]
      rw [hs, Option.map_some, Option.some.injEq]
      have hoff : ¬ ((dn d0).1 = c ∨ (dn d0).1 ∈ A.cross) := fun hh =>
        hh.elim (fun he => hd (Subtype.ext he)) hG0.2
      have hH : Hit (G N c) (fun x => x.1 = c ∨ x.1 ∈ A.cross) (A.pass (A.len - 1)) (dn d0) :=
        ⟨reach_mono (fun _ h => Or.inr h) hG0.1, hoff⟩
      exact ⟨fun H => hit_unique hH H, fun he => he ▸ hH⟩

end O3

namespace O3
open OCode

/-- The oriented isomorphism of `OCode.oiso_smooth_erase`, kept explicit. -/
def smoothEraseIso (s : OCode) (c : s.M.C) (S' : Finset (s.smooth c).M.C) :
    OIso ((s.smooth c).erase S').o
      ((s.erase (S'.map (Function.Embedding.subtype _))).smooth ⟨c, fun h => by
        obtain ⟨x, -, hx⟩ := Finset.mem_map.1 h
        exact x.2 (Finset.mem_singleton.2 hx)⟩).o :=
  have hcU : c ∉ S'.map (Function.Embedding.subtype fun x => x ∉ ({c} : Finset s.M.C)) :=
    fun h => by
      obtain ⟨x, -, hx⟩ := Finset.mem_map.1 h
      exact x.2 (Finset.mem_singleton.2 hx)
  have hT1 : ∀ x, x ∈ s.M.joinSet {c} (fun d => (d.1, smoothConn
      (decide (s.M.sign s.o c = -1)) d.2)) S' ↔
        x = c ∨ x ∈ S'.map (Function.Embedding.subtype _) := fun x => by
    change x ∈ _ ∪ _ ↔ _
    rw [Finset.mem_union, Finset.mem_singleton]
  have hT2 : ∀ x, x ∈ s.M.joinSet (S'.map (Function.Embedding.subtype _))
      (fun d => (d.1, d.2 + 2)) {⟨c, hcU⟩} ↔
        x ∈ S'.map (Function.Embedding.subtype _) ∨ x = c :=
    fun x => mem_joinSet_singleton _ _ _ _ x
  have hconn : ∀ d, s.M.effConn (s.M.joinSet (S'.map (Function.Embedding.subtype _))
        (fun d => (d.1, d.2 + 2)) {⟨c, hcU⟩})
        (s.M.joinConn (S'.map (Function.Embedding.subtype _)) (fun d => (d.1, d.2 + 2))
          {⟨c, hcU⟩} fun d => (d.1, smoothConn (decide ((s.erase
            (S'.map (Function.Embedding.subtype _))).sign ⟨c, hcU⟩ = -1)) d.2)) d =
      s.M.effConn (s.M.joinSet {c} (fun d => (d.1, smoothConn
      (decide (s.M.sign s.o c = -1)) d.2)) S') (s.M.joinConn {c} (fun d => (d.1, smoothConn
      (decide (s.M.sign s.o c = -1)) d.2)) S' fun d => (d.1, d.2 + 2)) d := by
    intro d
    set U := S'.map (Function.Embedding.subtype fun x => x ∉ ({c} : Finset s.M.C))
    refine (effConn_join _ _ _ _ _ d).trans ((joinConn_local _ _ (fun i => i + 2)
      (s.M.connOK_erase U) _ (smoothConn (decide ((s.erase U).sign ⟨c, hcU⟩ = -1)))
      ((s.erase U).M.connOK_smooth ⟨c, hcU⟩ _) d).trans (Eq.trans ?_
      ((joinConn_local _ _ (smoothConn (decide (s.sign c = -1))) (s.M.connOK_smooth c _) _
        (fun i => i + 2) ((s.smooth c).M.connOK_erase S')
        d).symm.trans (effConn_join _ _ _ _ _ d).symm)))
    by_cases h1 : d.1 = c
    · have h2 : d.1 ∉ U := h1 ▸ hcU
      exact ((if_neg h2).trans (if_pos ((hT2 _).2 (Or.inr h1)))).trans
        (if_pos (Finset.mem_singleton.2 h1)).symm
    · have hc1 : d.1 ∉ ({c} : Finset s.M.C) := fun h => h1 (Finset.mem_singleton.1 h)
      by_cases h2 : d.1 ∈ U
      · exact (if_pos h2).trans ((if_neg hc1).trans (if_pos ((hT1 _).2 (Or.inr h2)))).symm
      · exact ((if_neg h2).trans (if_neg fun h => ((hT2 _).1 h).elim h2 h1)).trans
          ((if_neg hc1).trans (if_neg fun h => ((hT1 _).1 h).elim h1 h2)).symm
  (spliceSpliceO s.o (S' := S') (conn' := fun d => (d.1, d.2 + 2))
    (out_smoothConn s.M s.o c) (fun d _ => (s.smooth c).o.opp d.1 d.2)).trans
  ((spliceCongrO s.o (fun x => (hT2 x).trans (or_comm.trans (hT1 x).symm)) hconn _ _).trans
    (spliceSpliceO s.o (S := S'.map (Function.Embedding.subtype _))
      (conn := fun d => (d.1, d.2 + 2))
      (fun d _ => s.o.opp d.1 d.2)
      (out_smoothConn (s.erase _).M (s.erase _).o ⟨c, hcU⟩)).symm)

theorem smoothEraseIso_e (s : OCode) (c : s.M.C) (S' : Finset (s.smooth c).M.C)
    (x : ((s.smooth c).erase S').M.C) :
    ((smoothEraseIso s c S').e x).1.1 = x.1.1 ∧ (smoothEraseIso s c S').r x = 0 :=
  ⟨rfl, rfl⟩

/-- Smoothing at `g ∉ S` and erasing `S` commute, up to an oriented isomorphism that keeps every
crossing and every leg number. -/
theorem smooth_erase_comm (N : OCode) (S : Finset N.M.C) (g : N.M.C) (hg : g ∉ S)
    (S' : Finset (N.smooth g).M.C) (hS' : ∀ x, x ∈ S' ↔ x.1 ∈ S) :
    ∃ φ : OIso ((N.smooth g).erase S').o ((N.erase S).smooth ⟨g, hg⟩).o,
      ∀ x, (φ.e x).1.1 = x.1.1 ∧ φ.r x = 0 := by
  have hSeq : S'.map (Function.Embedding.subtype _) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      exact (hS' y).1 hy
    · intro hx
      exact Finset.mem_map.2 ⟨⟨x, fun h => hg (by rwa [Finset.mem_singleton.1 h] at hx)⟩,
        (hS' _).2 hx, rfl⟩
  subst hSeq
  exact ⟨smoothEraseIso N g S', smoothEraseIso_e N g S'⟩

end O3

namespace O3
open OCode

/-- The data left by a smoothing on one side: a carried arc whose erasure is the smoothing of
the old erasure, matching the marks; or a free circle at the smoothed crossing. -/
def SData (N : OCode) (A : N.Arc) (c : N.M.C) (hc : c ∉ A.cross) : Prop :=
  (∃ B : (N.smooth c).Arc, B.OK ∧ (A.IsTop → B.IsTop) ∧ (A.IsBottom → B.IsBottom) ∧
    ∃ φ : OIso ((N.smooth c).erase B.cross).o ((N.erase A.cross).smooth ⟨c, hc⟩).o,
      B.mark.map φ.leg = smark (N.erase A.cross) ⟨c, hc⟩ A.mark) ∨
  (smark (N.erase A.cross) ⟨c, hc⟩ A.mark = none ∧
    Nonempty (OIso (N.smooth c).o ((N.erase A.cross).smooth ⟨c, hc⟩).o))

theorem sdata (N : OCode) (A : N.Arc) (hA : A.OK) (c : N.M.C) (hc : c ∉ A.cross) :
    SData N A c hc := by
  by_cases h0 : A.len = 0 ∧ A.start.1 = c
  ·
    have hS : ∀ x, x ∉ A.cross := fun x hx => by
      obtain ⟨j, hj, -⟩ := (mem_cross N A x).1 hx; omega
    let ψ0 : OIso (N.smooth c).o ((N.erase A.cross).smooth ⟨c, hc⟩).o :=
      smoothIso (eraseNil N A.cross hS) c ⟨c, hc⟩ rfl
    cases hsm : smark (N.erase A.cross) ⟨c, hc⟩ A.mark with
    | none => exact Or.inr ⟨hsm, ⟨ψ0⟩⟩
    | some x =>
      left
      rw [mark_len_zero N A h0.1 (hS _)] at hsm
      have hx : (N.smooth c).Inc (ψ0.symm.leg x) := by
        have h1 := ψ0.symm.out_eq x.1 x.2
        exact h1.trans ((smark_out _ _ _ x hsm).trans hA.1)
      let B : (N.smooth c).Arc := ⟨ψ0.symm.leg x, 0⟩
      have hB0 : ∀ y, y ∉ B.cross := fun y hy => by
        obtain ⟨j, hj, -⟩ := (mem_cross _ B y).1 hy; exact absurd hj (Nat.not_lt_zero _)
      have hBok : B.OK := ⟨hx, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      refine ⟨B, hBok, fun _ => ⟨hBok, fun y hy => absurd hy (hB0 y)⟩,
        fun _ => ⟨hBok, fun y hy => absurd hy (hB0 y)⟩,
        (eraseNil _ B.cross hB0).symm.trans ψ0, ?_⟩
      rw [mark_len_zero _ B rfl (hB0 _), Option.map_some, leg_trans,
        mark_len_zero N A h0.1 (hS _), hsm]
      have e1 : ((⟨B.start.1, hB0 _⟩, B.start.2) : ((N.smooth c).erase B.cross).Leg) =
          (eraseNil _ B.cross hB0).leg B.start := Prod.ext rfl (add_zero _).symm
      rw [e1, leg_symm', leg_symm]
  · have h : A.start.1 ≠ c := by
      intro hs
      by_cases hl : A.len = 0
      · exact h0 ⟨hl, hs⟩
      · exact hc (hs ▸ (mem_cross N A _).2 ⟨0, by omega, rfl⟩)
    left
    obtain ⟨φ, hφ⟩ := smooth_erase_comm N A.cross c hc (trArc N A c h).cross
      (tr_cross N A c hc h)
    refine ⟨trArc N A c h, tr_ok N A c hc h hA, tr_top N A c hc h, tr_bottom N A c hc h, φ, ?_⟩
    have hinj : Function.Injective
        (fun d : ((N.erase A.cross).smooth ⟨c, hc⟩).Leg => (d.1.1.1, d.2)) := by
      rintro ⟨⟨⟨x, hx⟩, hx'⟩, i⟩ ⟨⟨⟨y, hy⟩, hy'⟩, j⟩ hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      rfl
    apply Option.map_injective hinj
    rw [← mark_smooth N A hA c hc h, Option.map_map]
    congr 1
    funext d
    simp only [Function.comp, Iso.leg, (hφ d.1).1, (hφ d.1).2, add_zero]

end O3

namespace O3
open OCode

theorem map_map3 {α β γ δ : Type*} (x : Option α) (f : α → β) (g : β → γ) (k : γ → δ) :
    ((x.map f).map g).map k = x.map fun d => k (g (f d)) := by
  cases x <;> rfl

theorem map_leg_none {s t : OCode} (φ : OIso s.o t.o) (m : Option s.Leg)
    (h : m.map φ.leg = none) : m = none := by
  cases m
  · rfl
  · simp at h

/-- The common lemma: smoothings at corresponding crossings off the arcs of arc replacement
data carry related arcs; or one side carries an arc with no mark whose erasure is the other
smoothing; or the smoothings are oriented-isomorphic. -/
theorem common (N N' : OCode) (A : N.Arc) (A' : N'.Arc) (hA : A.OK) (hA' : A'.OK)
    (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark)
    (c : N.M.C) (hc : c ∉ A.cross) :
    (∃ (B : (N.smooth c).Arc) (B' : (N'.smooth (i.e ⟨c, hc⟩).1).Arc),
      (A.IsTop → B.IsTop) ∧ (A.IsBottom → B.IsBottom) ∧
      (A'.IsTop → B'.IsTop) ∧ (A'.IsBottom → B'.IsBottom) ∧
      (N.smooth c).ArcRel (N'.smooth (i.e ⟨c, hc⟩).1) B B') ∨
    (∃ B' : (N'.smooth (i.e ⟨c, hc⟩).1).Arc, B'.OK ∧ B'.mark = none ∧
      (A'.IsTop → B'.IsTop) ∧ (A'.IsBottom → B'.IsBottom) ∧
      Nonempty (OIso ((N'.smooth (i.e ⟨c, hc⟩).1).erase B'.cross).o (N.smooth c).o)) ∨
    (∃ B : (N.smooth c).Arc, B.OK ∧ B.mark = none ∧
      (A.IsTop → B.IsTop) ∧ (A.IsBottom → B.IsBottom) ∧
      Nonempty (OIso ((N.smooth c).erase B.cross).o (N'.smooth (i.e ⟨c, hc⟩).1).o)) ∨
    Nonempty (OIso (N.smooth c).o (N'.smooth (i.e ⟨c, hc⟩).1).o) := by
  set ψ := smoothIso i ⟨c, hc⟩ ⟨(i.e ⟨c, hc⟩).1, (i.e ⟨c, hc⟩).2⟩ rfl
  have hs : (smark (N.erase A.cross) ⟨c, hc⟩ A.mark).map ψ.leg =
      smark (N'.erase A'.cross) ⟨(i.e ⟨c, hc⟩).1, (i.e ⟨c, hc⟩).2⟩ A'.mark :=
    (smark_oiso i _ _ rfl A.mark).trans (congrArg _ hi)
  rcases sdata N A hA c hc with ⟨B, hB, hBt, hBb, φ, hφ⟩ | ⟨hn, ⟨φ⟩⟩ <;>
    rcases sdata N' A' hA' (i.e ⟨c, hc⟩).1 (i.e ⟨c, hc⟩).2 with
      ⟨B', hB', hBt', hBb', φ', hφ'⟩ | ⟨hn', ⟨φ'⟩⟩
  · refine Or.inl ⟨B, B', hBt, hBb, hBt', hBb', φ.trans (ψ.trans φ'.symm), ?_⟩
    change B.mark.map (φ.trans (ψ.trans φ'.symm)).leg = B'.mark
    have e1 := map_map3 B.mark φ.leg ψ.leg φ'.symm.leg
    rw [hφ, hs, ← hφ', Option.map_map] at e1
    refine Eq.trans (congrArg (Option.map · B.mark) (funext fun d => ?_)) (e1.symm.trans ?_)
    · exact (leg_trans φ _ d).trans (leg_trans ψ _ _)
    cases B'.mark <;> simp [leg_symm']
  · refine Or.inr (Or.inr (Or.inl ⟨B, hB, ?_, hBt, hBb, ⟨φ.trans (ψ.trans φ'.symm)⟩⟩))
    refine map_leg_none φ _ ?_
    rw [hφ]
    refine map_leg_none ψ _ ?_
    rw [hs]; exact hn'
  · refine Or.inr (Or.inl ⟨B', hB', ?_, hBt', hBb', ⟨φ'.trans (ψ.symm.trans φ.symm)⟩⟩)
    refine map_leg_none φ' _ ?_
    rw [hφ', ← hs, hn]; rfl
  · exact Or.inr (Or.inr (Or.inr ⟨φ.trans (ψ.trans φ'.symm)⟩))

end O3

namespace O3

/-- Smoothings off the arcs form a top pair, or one side is the other with a closed top
component added, or they are isomorphic. -/
theorem arc_smooth (N N' : OCode) (A : N.Arc) (A' : N'.Arc) (hA : A.IsTop) (hA' : A'.IsTop)
    (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark)
    (c : N.M.C) (hc : c ∉ A.cross) :
    (∃ (B : (N.smooth c).Arc) (B' : (N'.smooth (i.e ⟨c, hc⟩).1).Arc), B.IsTop ∧ B'.IsTop ∧
      (N.smooth c).ArcRel (N'.smooth (i.e ⟨c, hc⟩).1) B B') ∨
    (∃ U : (N'.smooth (i.e ⟨c, hc⟩).1).Arc, U.IsTop ∧ U.Closed ∧
      Nonempty (OIso ((N'.smooth (i.e ⟨c, hc⟩).1).erase U.cross).o (N.smooth c).o)) ∨
    (∃ U : (N.smooth c).Arc, U.IsTop ∧ U.Closed ∧
      Nonempty (OIso ((N.smooth c).erase U.cross).o (N'.smooth (i.e ⟨c, hc⟩).1).o)) ∨
    Nonempty (OIso (N.smooth c).o (N'.smooth (i.e ⟨c, hc⟩).1).o) := by
  rcases common N N' A A' hA.1 hA'.1 i hi c hc with ⟨B, B', h1, -, h2, -, hr⟩ |
    ⟨B', hok, hm, h1, -, ⟨j⟩⟩ | ⟨B, hok, hm, h1, -, ⟨j⟩⟩ | h
  · exact Or.inl ⟨B, B', h1 hA, h2 hA', hr⟩
  · obtain ⟨U, hU, hC, hUc⟩ := (closed_ext _ B' hok hm).1 (h1 hA')
    exact Or.inr (Or.inl ⟨U, hU, hC, by rw [hUc]; exact ⟨j⟩⟩)
  · obtain ⟨U, hU, hC, hUc⟩ := (closed_ext _ B hok hm).1 (h1 hA)
    exact Or.inr (Or.inr (Or.inl ⟨U, hU, hC, by rw [hUc]; exact ⟨j⟩⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Smoothing a crossing off a bottom arc, in parallel on both sides of arc replacement data:
the smoothings carry related bottom arcs; or one arc is empty at the smoothed crossing and the
strand of the other becomes a closed bottom component whose erasure is the other smoothing; or
both arcs are empty there and the smoothings are oriented-isomorphic. -/
theorem bot_smooth (N N' : OCode) (A : N.Arc) (A' : N'.Arc) (hA : A.IsBottom)
    (hA' : A'.IsBottom) (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark)
    (g : N.M.C) (hg : g ∉ A.cross) (g' : N'.M.C)
    (hg' : g' = (i.e (⟨g, hg⟩ : {c // c ∉ A.cross})).1) :
    (∃ (B : (N.smooth g).Arc) (B' : (N'.smooth g').Arc), B.IsBottom ∧ B'.IsBottom ∧
      (N.smooth g).ArcRel (N'.smooth g') B B') ∨
    (∃ B : (N.smooth g).Arc, B.IsBottom ∧ B.Closed ∧
      Nonempty (OIso ((N.smooth g).erase B.cross).o (N'.smooth g').o)) ∨
    (∃ B' : (N'.smooth g').Arc, B'.IsBottom ∧ B'.Closed ∧
      Nonempty (OIso ((N'.smooth g').erase B'.cross).o (N.smooth g).o)) ∨
    Nonempty (OIso (N.smooth g).o (N'.smooth g').o) := by
  subst hg'
  rcases common N N' A A' hA.1 hA'.1 i hi g hg with ⟨B, B', -, h1, -, h2, hr⟩ |
    ⟨B', hok, hm, -, h1, ⟨j⟩⟩ | ⟨B, hok, hm, -, h1, ⟨j⟩⟩ | h
  · exact Or.inl ⟨B, B', h1 hA, h2 hA', hr⟩
  · obtain ⟨U, hU, hC, hUc⟩ := (closed_ext _ B' hok hm).2 (h1 hA')
    exact Or.inr (Or.inr (Or.inl ⟨U, hU, hC, by rw [hUc]; exact ⟨j⟩⟩))
  · obtain ⟨U, hU, hC, hUc⟩ := (closed_ext _ B hok hm).2 (h1 hA)
    exact Or.inr (Or.inl ⟨U, hU, hC, by rw [hUc]; exact ⟨j⟩⟩)
  · exact Or.inr (Or.inr (Or.inr h))

end O3

end Params

end Khovanov.Code
