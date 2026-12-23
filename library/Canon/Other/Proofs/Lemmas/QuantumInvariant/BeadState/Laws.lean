import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Value

/-!
# Laws of the operations on states of beads

Beads on a point multiply and beads on different points commute; a bead at an end of a new arc
changes the bead of the arc, and one at an end of a joined pair changes the bead of the maximum;
a minimum next to a maximum only renames a point; operations on different points commute on the
points of the line.
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon.BeadCalculus

open SlicedTangle

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

namespace BeadState

/-- Two states agree on the points of a line. -/
abbrev AgreesOn (L : NamedLine) (st st' : BeadState k H) : Prop := Agrees id L L st st'

omit [CommRing k] [Ring H] [HopfAlgebra k H] in
lemma agreesOn_iff {L : NamedLine} {st st' : BeadState k H} :
    AgreesOn L st st' ↔ st'.scalar = st.scalar ∧
      (∀ p ∈ L, st'.partner p.1 = st.partner p.1) ∧
      ∀ p ∈ L, p.2 = false → st'.word p.1 = st.word p.1 :=
  ⟨fun h => ⟨h.scalar, h.partner, h.word⟩,
    fun h => ⟨by simp, fun _ _ _ _ e => e, h.1, h.2.1, h.2.2⟩⟩

/-- A leg put on a point: the antipode acts on an upward strand. -/
def put (p : ℕ × Bool) (h : H) (st : BeadState k H) : BeadState k H :=
  st.bead p (leg (k := k) p.2 h)

variable {st : BeadState k H} {L : NamedLine}

lemma IsWellFormed.put (h : IsWellFormed L st) (p : ℕ × Bool) (c : H) :
    IsWellFormed L (st.put p c) :=
  h.bead _ _

omit [CommRing k] [HopfAlgebra k H] in
lemma bead_one (p : ℕ × Bool) : st.bead p 1 = st := by
  cases st
  cases p.2 <;> simp [bead, setWord]

omit [CommRing k] [HopfAlgebra k H] in
lemma bead_bead (p : ℕ × Bool) (g h : H) :
    (st.bead p g).bead p h = st.bead p (if p.2 then h * g else g * h) := by
  have hs : (st.bead p g).start p = st.start p := rfl
  simp only [bead] at hs ⊢
  simp only [hs]
  cases p.2 <;> simp [setWord, mul_assoc]

lemma put_one (p : ℕ × Bool) : st.put p 1 = st := by
  unfold put
  cases p.2 <;> simp [bead_one]

/-- Legs put one after the other on a point multiply in that order. -/
lemma put_put (p : ℕ × Bool) (g h : H) : (st.put p g).put p h = st.put p (g * h) := by
  rcases p with ⟨x, _ | _⟩ <;> simp [put, bead_bead, HopfAlgebra.antipode_mul_antidistrib]

/-- Beads on different points commute. -/
lemma bead_comm (hw : IsWellFormed L st) {p q : ℕ × Bool} (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q)
    (g h : H) : (st.bead p g).bead q h = (st.bead q h).bead p g := by
  have hs : (st.bead p g).start q = st.start q := rfl
  have hs' : (st.bead q h).start p = st.start p := rfl
  simp only [bead] at hs hs' ⊢
  simp only [hs, hs']
  by_cases e : st.start p = st.start q
  · have hd : p.2 = !q.2 := by
      by_contra hd
      have hd' : p.2 = q.2 := by cases h₁ : p.2 <;> cases h₂ : q.2 <;> simp [h₁, h₂] at hd ⊢
      refine hne (hw.eq_of_fst hp hq ?_)
      rcases p with ⟨x, _ | _⟩ <;> rcases q with ⟨y, _ | _⟩ <;> simp [start] at e hd' ⊢
      · exact e
      · exact (hw.partner_partner _ hp).symm.trans
          ((congrArg st.partner e).trans (hw.partner_partner _ hq))
    rcases p with ⟨x, _ | _⟩ <;> rcases q with ⟨y, _ | _⟩ <;> simp at hd <;>
      simp [setWord, e, mul_assoc]
  · simp [setWord, Function.update_comm e, Function.update_of_ne e,
      Function.update_of_ne (Ne.symm e)]

lemma put_comm (hw : IsWellFormed L st) {p q : ℕ × Bool} (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q)
    (g h : H) : (st.put p g).put q h = (st.put q h).put p g :=
  bead_comm hw hp hq hne _ _

omit [CommRing k] [HopfAlgebra k H] in
/-- A bead at the end of a new arc is written in front of its bead. -/
lemma bead_cup_end (x y : ℕ) (c h : H) :
    (st.cup x y c).bead (x, true) h = st.cup x y (h * c) := by
  by_cases e : y = x
  · subst e; simp [cup, bead, start, setWord]
  · simp [cup, bead, start, setWord, Function.update_of_ne (Ne.symm e)]

omit [CommRing k] [HopfAlgebra k H] in
/-- A bead at the start of a new arc is written behind its bead. -/
lemma bead_cup_start (x y : ℕ) (c h : H) :
    (st.cup x y c).bead (y, false) h = st.cup x y (c * h) := by
  simp [cup, bead, start, setWord]

/-- A bead on another point commutes with a minimum. -/
lemma bead_cup (hw : IsWellFormed L st) {x y : ℕ} (hx : x ∉ L.map Prod.fst)
    (hy : y ∉ L.map Prod.fst) {p : ℕ × Bool} (hp : p ∈ L) (c h : H) :
    (st.cup x y c).bead p h = (st.bead p h).cup x y c := by
  have hpx : p.1 ≠ x := fun e => hx (e ▸ fst_mem (b := p.2) hp)
  have hpy : p.1 ≠ y := fun e => hy (e ▸ fst_mem (b := p.2) hp)
  have hs : (st.cup x y c).start p = st.start p := by
    rcases p with ⟨z, _ | _⟩
    · rfl
    · simp [cup, start, Function.update_of_ne hpx, Function.update_of_ne hpy]
  have hz : st.start p ≠ y := fun e => hy (e ▸ fst_mem (hw.start_mem hp))
  simp only [bead] at hs ⊢
  simp only [hs]
  simp [cup, setWord, Function.update_comm hz, Function.update_of_ne hz]

omit [CommRing k] [Ring H] [HopfAlgebra k H] in
/-- Minima with different new points commute. -/
lemma cup_comm {x y x' y' : ℕ} (h₁ : x ≠ x') (h₂ : x ≠ y') (h₃ : y ≠ x') (h₄ : y ≠ y') (c c' : H) :
    (st.cup x y c).cup x' y' c' = (st.cup x' y' c').cup x y c := by
  simp only [cup, BeadState.mk.injEq, Function.update_comm h₄, and_true]
  funext z
  simp only [Function.update_apply]
  split_ifs <;> simp_all

variable (μ : H →ₗ[k] k)

lemma join_closed {x y : ℕ} (e : st.partner x = y) (c : H) :
    st.join μ x y c = { st with scalar := st.scalar * μ (st.word y * c) } := if_pos e

lemma join_open {x y : ℕ} (e : st.partner x ≠ y) (c : H) :
    st.join μ x y c =
      { partner := update (update st.partner (st.partner x) (st.partner y)) (st.partner y)
          (st.partner x)
        word := update st.word (st.partner x) (st.word y * c * st.word (st.partner x))
        scalar := st.scalar } := if_neg e

/-- A bead at the start of a joined arc goes into the bead of the maximum. -/
lemma agreesOn_join_bead_start {x y : ℕ}
    (hw : IsWellFormed ((x, true) :: (y, false) :: L) st) (c g : H) :
    AgreesOn L (st.join μ x y (g * c)) ((st.bead (y, false) g).join μ x y c) := by
  rw [agreesOn_iff]
  have hn := hw.nodup
  rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hn
  have hne : ∀ p ∈ L, p.1 ≠ y := fun p hp e => hn.2.1 (e ▸ fst_mem (b := p.2) hp)
  by_cases e : st.partner x = y
  · simp [join, bead, start, setWord, e, mul_assoc]
    intro a ha
    simp [Function.update_of_ne (hne _ ha)]
  · simp [join, bead, start, setWord, e, mul_assoc]
    intro a ha
    simp [Function.update_apply, hne _ ha]

/-- A bead at the end of a joined arc goes into the bead of the maximum, `μ` being cyclic. -/
lemma agreesOn_join_bead_end (hμ : ∀ a b : H, μ (a * b) = μ (b * a)) {x y : ℕ}
    (hw : IsWellFormed ((x, true) :: (y, false) :: L) st) (c h : H) :
    AgreesOn L (st.join μ x y (c * h)) ((st.bead (x, true) h).join μ x y c) := by
  rw [agreesOn_iff]
  have hn := hw.nodup
  rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hn
  have hne : ∀ p ∈ L, p.1 ≠ y := fun p hp e => hn.2.1 (e ▸ fst_mem (b := p.2) hp)
  by_cases e : st.partner x = y
  · refine ⟨?_, fun p _ => by simp [join, bead, start, setWord, e], fun p hp _ => ?_⟩
    · simp only [join, bead, start, setWord, e, if_true, Function.update_self]
      rw [mul_assoc h, hμ h, mul_assoc]
    · simp [join, bead, start, setWord, e, Function.update_of_ne (hne p hp)]
  · simp [join, bead, start, setWord, e, Ne.symm e, mul_assoc]

/-- A bead on another point commutes with a maximum. -/
lemma agreesOn_join_bead {x y : ℕ} (hw : IsWellFormed ((x, true) :: (y, false) :: L) st)
    {p : ℕ × Bool} (hp : p ∈ L) (c h : H) :
    AgreesOn L ((st.join μ x y c).bead p h) ((st.bead p h).join μ x y c) := by
  have hn := hw.nodup
  rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hn
  have hne : ∀ q ∈ L, q.1 ≠ x ∧ q.1 ≠ y := fun q hq =>
    ⟨fun e => hn.1 (List.mem_cons_of_mem _ (e ▸ fst_mem (b := q.2) hq)),
      fun e => hn.2.1 (e ▸ fst_mem (b := q.2) hq)⟩
  have hp' : p ∈ (x, true) :: (y, false) :: L := by simp [hp]
  have pA : st.partner (st.partner x) = x := hw.partner_partner (x, true) (by simp)
  have pB : st.partner (st.partner y) = y := hw.partner_partner (y, false) (by simp)
  rw [agreesOn_iff]
  have hpart : (st.bead p h).partner = st.partner := rfl
  by_cases e : st.partner x = y
  · rw [join_closed μ e, join_closed μ (st := st.bead p h) e]
    have hsy : st.start p ≠ y := by
      rcases p with ⟨z, _ | _⟩
      · exact (hne _ hp).2
      · intro e'
        refine (hne _ hp).1 ?_
        calc z = st.partner (st.partner z) := (hw.partner_partner _ hp').symm
          _ = x := by rw [show st.partner z = y from e', ← e, pA]
    refine ⟨?_, fun _ _ => rfl, fun q _ _ => rfl⟩
    simp [bead, setWord, Function.update_of_ne (Ne.symm hsy)]
  · rw [join_open μ e, join_open μ (st := st.bead p h) e]
    refine ⟨rfl, fun _ _ => rfl, fun q hq _ => ?_⟩
    obtain ⟨z, up⟩ := p
    obtain ⟨hzx, hzy⟩ := hne _ hp
    cases up
    · by_cases u : q.1 = st.partner x
      · by_cases hz : z = st.partner x
        · simp [bead, setWord, start, u, hz, Ne.symm e, mul_assoc]
        · simp [bead, setWord, start, u, Ne.symm hz, Ne.symm hzy]
      · by_cases hz : q.1 = z
        · simp [bead, setWord, start, hz]
          simp [← hz, u]
        · simp [bead, setWord, start, u, hz]
    · by_cases hy : st.partner z = y
      · have hzb : z = st.partner y := (hw.partner_partner _ hp').symm.trans
            (congrArg st.partner hy)
        by_cases u : q.1 = st.partner x
        · simp [bead, setWord, start, hzb, u, pB, Function.update_of_ne e, mul_assoc]
        · simp [bead, setWord, start, hzb, u, pB, (hne q hq).2]
      · have hzb : z ≠ st.partner y := fun e' => hy ((congrArg st.partner e').trans pB)
        have hza : z ≠ st.partner x := fun e' => by
          have := hw.eq_of_fst hp' (hw.mem (x, true) (by simp)) e'
          simp at this
        have hax : st.partner x ≠ st.partner z := fun e' => hzx <|
          ((hw.partner_partner _ hp').symm.trans (congrArg st.partner e'.symm)).trans pA
        by_cases u : q.1 = st.partner x
        · simp [bead, setWord, start, hzb, hza, u, hax, Ne.symm hy]
        · by_cases hz : q.1 = st.partner z
          · simp [bead, setWord, start, hzb, hza, hz, hax.symm]
          · simp [bead, setWord, start, hzb, hza, u, hz]

/-- A minimum and a maximum on different points commute. -/
lemma agreesOn_join_cup {x y x' y' : ℕ}
    (hw : IsWellFormed ((x, true) :: (y, false) :: L) st)
    (hx' : x' ∉ ((x, true) :: (y, false) :: L).map Prod.fst)
    (hy' : y' ∉ ((x, true) :: (y, false) :: L).map Prod.fst) (c c' : H)
    (M : NamedLine) :
    AgreesOn M ((st.join μ x y c).cup x' y' c') ((st.cup x' y' c').join μ x y c) := by
  rw [agreesOn_iff]
  have hmem : ∀ q ∈ (x, true) :: (y, false) :: L, q.1 ≠ x' ∧ q.1 ≠ y' := fun q hq =>
    ⟨fun e => hx' (e ▸ fst_mem (b := q.2) hq), fun e => hy' (e ▸ fst_mem (b := q.2) hq)⟩
  obtain ⟨n₁, n₂⟩ := hmem (x, true) (by simp)
  obtain ⟨n₃, n₄⟩ := hmem (y, false) (by simp)
  obtain ⟨a₁, a₂⟩ := hmem _ (hw.mem (x, true) (by simp))
  obtain ⟨b₁, b₂⟩ := hmem _ (hw.mem (y, false) (by simp))
  simp only at n₁ n₂ n₃ n₄ a₁ a₂ b₁ b₂
  by_cases e : st.partner x = y
  · simp [join, cup, e, n₁, n₂, n₄, Function.update_of_ne]
  · simp only [join, cup, ne_eq, n₁, n₂, n₃, n₄, a₂, not_false_eq_true, Function.update_of_ne,
      e, if_false, true_and]
    refine ⟨fun q _ => ?_, fun q _ _ => ?_⟩
    · simp only [Function.update_apply]
      split_ifs <;> simp_all
    · simp [Function.update_comm a₂]

/-- Maxima on different points commute. -/
lemma agreesOn_join_join (hμ : ∀ a b : H, μ (a * b) = μ (b * a)) {x y x' y' : ℕ}
    (hw : IsWellFormed ((x, true) :: (y, false) :: (x', true) :: (y', false) :: L) st)
    (c c' : H) :
    AgreesOn L ((st.join μ x y c).join μ x' y' c') ((st.join μ x' y' c').join μ x y c) := by
  rw [agreesOn_iff]
  have hn := hw.nodup
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.nodup_cons,
    List.nodup_cons, List.nodup_cons, List.nodup_cons] at hn
  simp only [List.mem_cons, not_or] at hn
  obtain ⟨⟨dxy, dxx', dxy', hxL⟩, ⟨dyx', dyy', hyL⟩, ⟨dx'y', hx'L⟩, hy'L, -⟩ := hn
  replace dxx' : x ≠ x' := dxx'
  replace dxy : x ≠ y := dxy
  replace dyy' : y ≠ y' := dyy'
  replace dyx' : y ≠ x' := dyx'
  replace dxy' : x ≠ y' := dxy'
  replace dx'y' : x' ≠ y' := dx'y'
  have pA := hw.partner_partner (x, true) (by simp)
  have pB := hw.partner_partner (y, false) (by simp)
  have pA' := hw.partner_partner (x', true) (by simp)
  have pB' := hw.partner_partner (y', false) (by simp)
  have mA := hw.mem (x, true) (by simp)
  have mB := hw.mem (y, false) (by simp)
  have mA' := hw.mem (x', true) (by simp)
  have mB' := hw.mem (y', false) (by simp)
  simp only at pA pB pA' pB'
  simp only [List.mem_cons, Prod.mk.injEq, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    and_false, and_true, false_or] at mA mB mA' mB'
  have hne : ∀ q ∈ L, q.1 ≠ x ∧ q.1 ≠ y ∧ q.1 ≠ x' ∧ q.1 ≠ y' := fun q hq =>
    have hm := fst_mem (b := q.2) hq
    ⟨fun e => hxL (e ▸ hm), fun e => hyL (e ▸ hm), fun e => hx'L (e ▸ hm),
      fun e => hy'L (e ▸ hm)⟩
  -- no end of a pair is the end of another arc at the same side
  have n₁ : st.partner x ≠ x' := fun e => by
    have := congrArg Prod.snd (hw.eq_of_fst (hw.mem (x, true) (by simp))
      (q := (x', true)) (by simp) e)
    simp at this
  have n₂ : st.partner x' ≠ x := fun e => by
    have := congrArg Prod.snd (hw.eq_of_fst (hw.mem (x', true) (by simp))
      (q := (x, true)) (by simp) e)
    simp at this
  have n₃ : st.partner y ≠ y' := fun e => by
    have := congrArg Prod.snd (hw.eq_of_fst (hw.mem (y, false) (by simp))
      (q := (y', false)) (by simp) e)
    simp at this
  have n₄ : st.partner y' ≠ y := fun e => by
    have := congrArg Prod.snd (hw.eq_of_fst (hw.mem (y', false) (by simp))
      (q := (y, false)) (by simp) e)
    simp at this
  have inj : ∀ {a b : ℕ}, st.partner (st.partner a) = a → st.partner (st.partner b) = b →
      st.partner a = st.partner b → a = b := fun ha hb e => by rw [← ha, e, hb]
  have d₁ : st.partner x ≠ st.partner x' := fun e => dxx' (inj pA pA' e)
  have d₂ : st.partner x ≠ st.partner y := fun e => dxy (inj pA pB e)
  have d₃ : st.partner x ≠ st.partner y' := fun e => dxy' (inj pA pB' e)
  have d₄ : st.partner y ≠ st.partner x' := fun e => dyx' (inj pB pA' e)
  have d₅ : st.partner y ≠ st.partner y' := fun e => dyy' (inj pB pB' e)
  have d₆ : st.partner x' ≠ st.partner y' := fun e => dx'y' (inj pA' pB' e)
  by_cases e₁ : st.partner x = y <;> by_cases e₂ : st.partner x' = y'
  · simp [join, e₁, e₂]
    ring
  · rw [join_closed μ e₁, join_closed μ (st := st.join μ x' y' c') ?_, join_open μ e₂,
      join_open μ (x := x') (y := y') (by simpa using e₂)]
    · have : st.partner x' ≠ y := fun e => dxx' (inj pA pA' (e₁.trans e.symm))
      simp [Function.update_of_ne this.symm]
    · rw [join_open μ e₂]
      simp [Function.update_of_ne (Ne.symm n₂),
        Function.update_of_ne (show x ≠ st.partner y' from fun e => dyy' (by rw [← e₁, e, pB'])),
        e₁]
  · rw [join_closed μ e₂, join_closed μ (st := st.join μ x y c) ?_, join_open μ e₁,
      join_open μ (x := x) (y := y) (by simpa using e₁)]
    · have : st.partner x ≠ y' := fun e => dxx' (inj pA pA' (e.trans e₂.symm))
      simp [Function.update_of_ne this.symm]
    · rw [join_open μ e₁]
      simp [Function.update_of_ne (Ne.symm n₁),
        Function.update_of_ne (show x' ≠ st.partner y from
          fun e => dyy' (by rw [← e₂, e, pB])), e₂]
  · by_cases e₃ : st.partner x = y' <;> by_cases e₄ : st.partner x' = y
    · -- one circle
      have hy' : st.partner y' = x := by rw [← e₃, pA]
      have hy : st.partner y = x' := by rw [← e₄, pA']
      rw [join_open μ e₁, join_open μ e₂, join_closed μ (x := x'), join_closed μ (x := x)]
      · refine ⟨?_, fun q hq => ?_, fun q hq _ => ?_⟩
        · simp only [e₃, e₄, Function.update_self]
          congr 1
          rw [mul_assoc (st.word y' * c') (st.word y) c, mul_assoc (st.word y * c) (st.word y') c',
            hμ]
        · obtain ⟨h₁, h₂, h₃, h₄⟩ := hne q hq
          simp [e₃, e₄, hy, hy', h₁, h₂, h₃, h₄]
        · obtain ⟨h₁, h₂, h₃, h₄⟩ := hne q hq
          simp [e₃, e₄, h₂, h₄]
      · simp [e₄, hy']
      · simp [e₃, hy]
    · have hy' : st.partner y' = x := by rw [← e₃, pA]
      have hb : x' ≠ st.partner y := fun e => e₄ (by rw [e, pB])
      have hb₂ : y' ≠ st.partner y := Ne.symm n₃
      have ha' : x ≠ st.partner x' := Ne.symm n₂
      have c₁ : (st.join μ x y c).partner x' = st.partner x' := by
        simp only [join_open μ e₁]
        rw [Function.update_of_ne hb, Function.update_of_ne (Ne.symm n₁)]
      have c₁' : (st.join μ x y c).partner y' = st.partner y := by
        simp only [join_open μ e₁]
        rw [Function.update_of_ne hb₂, e₃, Function.update_self]
      have c₂ : (st.join μ x' y' c').partner x = st.partner x' := by
        simp only [join_open μ e₂, hy', Function.update_self]
      have c₂' : (st.join μ x' y' c').partner y = st.partner y := by
        simp only [join_open μ e₂, hy']
        rw [Function.update_of_ne (Ne.symm dxy), Function.update_of_ne (Ne.symm e₄)]
      rw [join_open μ (st := st.join μ x y c) (x := x') (y := y') (by rw [c₁]; exact e₂),
        join_open μ (st := st.join μ x' y' c') (x := x) (y := y) (by rw [c₂]; exact e₄),
            c₁, c₁', c₂, c₂',
        join_open μ e₁, join_open μ e₂]
      refine ⟨rfl, fun q hq => ?_, fun q hq _ => ?_⟩
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := hne q hq
        by_cases u₁ : q.1 = st.partner y
        · simp [u₁, e₃]
        · by_cases u₂ : q.1 = st.partner x'
          · simp [u₂, d₄.symm, e₃, hy']
          · simp [u₁, u₂, e₃, hy', h₁, h₄]
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := hne q hq
        by_cases u₂ : q.1 = st.partner x'
        · simp [u₂, e₃, Ne.symm e₄, e₂, mul_assoc]
        · simp [u₂, e₃, h₄]
    · have hy : st.partner y = x' := by rw [← e₄, pA']
      have hb : x ≠ st.partner y' := fun e => e₃ (by rw [e, pB'])
      have c₁ : (st.join μ x y c).partner x' = st.partner x := by
        simp only [join_open μ e₁, hy, Function.update_self]
      have c₁' : (st.join μ x y c).partner y' = st.partner y' := by
        simp only [join_open μ e₁, hy]
        rw [Function.update_of_ne (Ne.symm dx'y'), Function.update_of_ne (Ne.symm e₃)]
      have c₂ : (st.join μ x' y' c').partner x = st.partner x := by
        simp only [join_open μ e₂]
        rw [Function.update_of_ne hb, Function.update_of_ne (Ne.symm n₂)]
      have c₂' : (st.join μ x' y' c').partner y = st.partner y' := by
        simp only [join_open μ e₂]
        rw [Function.update_of_ne (Ne.symm n₄), e₄, Function.update_self]
      rw [join_open μ (st := st.join μ x y c) (x := x') (y := y') (by rw [c₁]; exact e₃),
        join_open μ (st := st.join μ x' y' c') (x := x) (y := y) (by rw [c₂]; exact e₁),
            c₁, c₁', c₂, c₂',
        join_open μ e₁, join_open μ e₂]
      refine ⟨rfl, fun q hq => ?_, fun q hq _ => ?_⟩
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := hne q hq
        by_cases u₁ : q.1 = st.partner y'
        · simp [u₁, e₄]
        · by_cases u₂ : q.1 = st.partner x
          · simp [u₂, e₄, hy, d₃]
          · simp [u₁, u₂, e₄, hy, h₂, h₃]
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := hne q hq
        by_cases u₂ : q.1 = st.partner x
        · simp [u₂, e₄, Ne.symm e₃, e₁, mul_assoc]
        · simp [u₂, e₄, h₂]
    · have hb : x' ≠ st.partner y := fun e => e₄ (by rw [e, pB])
      have hb' : x ≠ st.partner y' := fun e => e₃ (by rw [e, pB'])
      have c₁ : (st.join μ x y c).partner x' = st.partner x' := by
        simp only [join_open μ e₁]
        rw [Function.update_of_ne hb, Function.update_of_ne (Ne.symm n₁)]
      have c₁' : (st.join μ x y c).partner y' = st.partner y' := by
        simp only [join_open μ e₁]
        rw [Function.update_of_ne (Ne.symm n₃), Function.update_of_ne (Ne.symm e₃)]
      have c₂ : (st.join μ x' y' c').partner x = st.partner x := by
        simp only [join_open μ e₂]
        rw [Function.update_of_ne hb', Function.update_of_ne (Ne.symm n₂)]
      have c₂' : (st.join μ x' y' c').partner y = st.partner y := by
        simp only [join_open μ e₂]
        rw [Function.update_of_ne (Ne.symm n₄), Function.update_of_ne (Ne.symm e₄)]
      rw [join_open μ (st := st.join μ x y c) (x := x') (y := y') (by rw [c₁]; exact e₂),
        join_open μ (st := st.join μ x' y' c') (x := x) (y := y) (by rw [c₂]; exact e₁),
            c₁, c₁', c₂, c₂',
        join_open μ e₁, join_open μ e₂]
      refine ⟨rfl, fun q hq => ?_, fun q hq _ => ?_⟩
      · by_cases u₁ : q.1 = st.partner y
        · simp [u₁, d₄, d₅]
        · by_cases u₂ : q.1 = st.partner x
          · simp [u₂, d₂, d₁, d₃]
          · simp [u₁, u₂, Function.update_apply]
      · by_cases u₂ : q.1 = st.partner x
        · simp [u₂, d₁, Ne.symm e₃, Ne.symm e₄]
        · simp [u₂, Ne.symm e₃, Ne.symm e₄, d₁.symm, Function.update_apply]

end BeadState

end Canon.BeadCalculus

end
