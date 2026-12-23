import Canon.Other.Proofs.QuantumInvariant.Hennings.BeadCalculus
import Canon.Other.Proofs.Lemmas.HopfAlgebra.AdInvariant

/-!
# States of the bead calculus below a line

Below a line of a closed sliced diagram every piece of strand is an arc between two points of the
line or a finished circle. A state names the points, records for each point the other end of its
arc and for each arc the product of its beads at the point where the arc starts, and multiplies
the values of the finished circles under a functional `μ`. `BeadState.value` carries a state to
the top of the diagram.

Two states that agree on the points of the line, up to their names, have the same value, and the
value is linear in the product on each arc.
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon.BeadCalculus

open SlicedTangle

universe u

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

variable (k H) in
/-- A state below a line whose points have natural numbers as names. -/
structure BeadState where
  /-- The other end of the arc at a point. -/
  partner : ℕ → ℕ
  /-- The product of the beads of the arc that starts at a point. -/
  word : ℕ → H
  /-- The product of the values of the finished circles. -/
  scalar : k

/-- A line of named points with their directions, `true` being upwards. -/
abbrev NamedLine : Type := List (ℕ × Bool)

namespace BeadState

/-- The element a leg of a crossing leaves on a strand: the antipode acts on upward strands. -/
def leg (up : Bool) : H →ₗ[k] H := if up then HopfAlgebra.antipode k else LinearMap.id

@[simp] lemma leg_true : leg (k := k) (H := H) true = HopfAlgebra.antipode k := rfl

@[simp] lemma leg_false : leg (k := k) (H := H) false = LinearMap.id := rfl

/-- The state with the product of the arc starting at `z` replaced. -/
def setWord (st : BeadState k H) (z : ℕ) (u : H) : BeadState k H :=
  { st with word := update st.word z u }

/-- The point at which the arc through a point starts: itself if it points down. -/
def start (st : BeadState k H) (p : ℕ × Bool) : ℕ := if p.2 then st.partner p.1 else p.1

/-- A bead put at a point: at the end of an arc it is written first, at its start last. -/
def bead (p : ℕ × Bool) (h : H) (st : BeadState k H) : BeadState k H :=
  st.setWord (st.start p) (if p.2 then h * st.word (st.start p) else st.word (st.start p) * h)

/-- A new arc with the product `c`, from the point `y` to the point `x`. -/
def cup (x y : ℕ) (c : H) (st : BeadState k H) : BeadState k H :=
  { partner := update (update st.partner x y) y x
    word := update st.word y c
    scalar := st.scalar }

/-- The end `x` of an arc joined through the bead `c` to the start `y` of an arc. -/
def join (μ : H →ₗ[k] k) (x y : ℕ) (c : H) (st : BeadState k H) : BeadState k H :=
  if st.partner x = y then { st with scalar := st.scalar * μ (st.word y * c) }
  else
    { partner := update (update st.partner (st.partner x) (st.partner y)) (st.partner y)
        (st.partner x)
      word := update st.word (st.partner x) (st.word y * c * st.word (st.partner x))
      scalar := st.scalar }

/-- The points of the line are distinct and are paired by the arcs, each of which has one end
pointing up and the other down. -/
structure IsWellFormed (L : NamedLine) (st : BeadState k H) : Prop where
  nodup : (L.map Prod.fst).Nodup
  mem : ∀ p ∈ L, (st.partner p.1, !p.2) ∈ L
  partner_partner : ∀ p ∈ L, st.partner (st.partner p.1) = p.1

/-- Two states agree on the lines up to the names given by `ρ`. -/
structure Agrees (ρ : ℕ → ℕ) (L L' : NamedLine) (st st' : BeadState k H) : Prop where
  line : L' = L.map fun p => (ρ p.1, p.2)
  injOn : Set.InjOn ρ {x | x ∈ L.map Prod.fst}
  scalar : st'.scalar = st.scalar
  partner : ∀ p ∈ L, st'.partner (ρ p.1) = ρ (st.partner p.1)
  word : ∀ p ∈ L, p.2 = false → st'.word (ρ p.1) = st.word p.1

end BeadState

open BeadState

variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v)

/-- Pairs of legs whose tensors add up to the element at a crossing. -/
def crossingLegs (o : Bool) : Finset (H × H) :=
  (TensorProduct.exists_finset (crossingElement hv o)).choose

lemma crossingElement_eq_sum (o : Bool) :
    crossingElement hv o = ∑ e ∈ crossingLegs hv o, e.1 ⊗ₜ[k] e.2 :=
  (TensorProduct.exists_finset (crossingElement hv o)).choose_spec

/-- The antipode on both legs keeps the element at a crossing. -/
lemma map_antipode_crossingElement (o : Bool) :
    TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) (crossingElement hv o) =
      crossingElement hv o := by
  cases o with
  | true => exact hv.isUniversalRMatrix.map_antipode_antipode
  | false =>
    have hR := hv.isUniversalRMatrix
    have h : crossingElement hv false = (HopfAlgebra.antipode k).rTensor H R := by
      simp only [crossingElement, Bool.false_eq_true, if_false]
      exact Units.inv_eq_of_mul_eq_one_right
        (by rw [IsUnit.unit_spec]; exact hR.mul_antipode_rTensor)
    conv_rhs => rw [h, ← hR.map_antipode_antipode]
    rw [h, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.map_comp_rTensor,
      LinearMap.rTensor_comp_map]

/-- The bead of a minimum whose left end points up when `up` holds. -/
def cupValue (up : Bool) : H := if up then 1 else balancedElement hv

/-- The bead of a maximum whose left end points up when `up` holds. -/
def capValue (up : Bool) : H := if up then HopfAlgebra.antipode k (balancedElement hv) else 1

/-- A name that no point of the line has. -/
def freshName (L : NamedLine) : ℕ := (L.map Prod.fst).sum + 1

lemma lt_freshName {L : NamedLine} {p : ℕ × Bool} (hp : p ∈ L) : p.1 < freshName L :=
  Nat.lt_succ_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hp))

/-- The state after the two legs of a crossing have been put on the points `x` and `y`. -/
def crossState (o : Bool) (x y : ℕ × Bool) (e : H × H) (st : BeadState k H) : BeadState k H :=
  if o then bead y (leg (k := k) y.2 e.1) (bead x (leg (k := k) x.2 e.2) st)
  else bead x (leg (k := k) x.2 e.1) (bead y (leg (k := k) y.2 e.2) st)

/-- The state after a minimum with the named points `p` on the left and `q` on the right. -/
def cupState (up : Bool) (p q : ℕ) (st : BeadState k H) : BeadState k H :=
  if up then cup p q (cupValue hv up) st else cup q p (cupValue hv up) st

/-- The state after a maximum on the points `x` and `y`. -/
def capState (μ : H →ₗ[k] k) (x y : ℕ × Bool) (st : BeadState k H) : BeadState k H :=
  if x.2 then join μ x.1 y.1 (capValue hv x.2) st else join μ y.1 x.1 (capValue hv x.2) st

variable (μ : H →ₗ[k] k) {κ : Type u}

/-- The value of a state carried up through a word of slices to the empty line. -/
def value : List (Slice κ (NoCoupon κ)) → NamedLine → BeadState k H → k
  | [], _, st => st.scalar
  | ⟨l, .crossing _ _ o, _⟩ :: w, L, st =>
    match L.drop l.length with
    | x :: y :: B => ∑ e ∈ crossingLegs hv o,
        value w (L.take l.length ++ y :: x :: B) (crossState o x y e st)
    | _ => 0
  | ⟨l, .cup a, _⟩ :: w, L, st =>
    value w (L.take l.length ++ (freshName L, a.2) :: (freshName L + 1, !a.2) :: L.drop l.length)
      (cupState hv a.2 (freshName L) (freshName L + 1) st)
  | ⟨l, .cap _, _⟩ :: w, L, st =>
    match L.drop l.length with
    | x :: y :: B =>
      if y.2 = !x.2 then value w (L.take l.length ++ B) (capState hv μ x y st) else 0
    | _ => 0
  | ⟨_, .coupon box, _⟩ :: _, _, _ => nomatch box

namespace BeadState

variable {μ}

lemma fst_mem {L : NamedLine} {x : ℕ} {b : Bool} (h : (x, b) ∈ L) : x ∈ L.map Prod.fst :=
  List.mem_map_of_mem (f := Prod.fst) h

omit [CommRing k] [Ring H] [HopfAlgebra k H] in
lemma IsWellFormed.of_perm {L L' : NamedLine} {st : BeadState k H} (h : IsWellFormed L st)
    (e : L.Perm L') : IsWellFormed L' st :=
  ⟨(e.map _).nodup_iff.1 h.nodup, fun p hp => e.mem_iff.1 (h.mem p (e.mem_iff.2 hp)),
    fun p hp => h.partner_partner p (e.mem_iff.2 hp)⟩

omit [CommRing k] [Ring H] [HopfAlgebra k H] in
lemma IsWellFormed.eq_of_fst {L : NamedLine} {st : BeadState k H} (h : IsWellFormed L st)
    {p q : ℕ × Bool} (hp : p ∈ L) (hq : q ∈ L) (e : p.1 = q.1) : p = q :=
  List.inj_on_of_nodup_map h.nodup hp hq e

lemma IsWellFormed.partner_ne {L : NamedLine} {st : BeadState k H} (h : IsWellFormed L st)
    {p : ℕ × Bool} (hp : p ∈ L) : st.partner p.1 ≠ p.1 := fun e => by
  have := congrArg Prod.snd (h.eq_of_fst (h.mem p hp) hp e)
  simp at this

omit [CommRing k] [Ring H] [HopfAlgebra k H] in
lemma IsWellFormed.start_mem {L : NamedLine} {st : BeadState k H} (h : IsWellFormed L st)
    {p : ℕ × Bool} (hp : p ∈ L) : (st.start p, false) ∈ L := by
  rcases p with ⟨x, _ | _⟩
  · exact hp
  · simpa [start] using h.mem _ hp

omit [CommRing k] [Ring H] [HopfAlgebra k H] in
lemma IsWellFormed.setWord {L : NamedLine} {st : BeadState k H} (h : IsWellFormed L st) (z : ℕ)
    (u : H) : IsWellFormed L (st.setWord z u) :=
  ⟨h.nodup, h.mem, h.partner_partner⟩

lemma IsWellFormed.bead {L : NamedLine} {st : BeadState k H} (h : IsWellFormed L st)
    (p : ℕ × Bool) (c : H) : IsWellFormed L (st.bead p c) :=
  h.setWord _ _

lemma IsWellFormed.crossState {L : NamedLine} {st : BeadState k H} (h : IsWellFormed L st)
    (o : Bool) (x y : ℕ × Bool) (e : H × H) : IsWellFormed L (crossState o x y e st) := by
  unfold BeadCalculus.crossState
  cases o <;> exact (h.bead _ _).bead _ _

omit [CommRing k] [Ring H] [HopfAlgebra k H] in
lemma IsWellFormed.cup {L : NamedLine} {st : BeadState k H} (h : IsWellFormed L st) {x y : ℕ}
    (hx : x ∉ L.map Prod.fst) (hy : y ∉ L.map Prod.fst) (hxy : x ≠ y) (c : H) :
    IsWellFormed ((x, true) :: (y, false) :: L) (st.cup x y c) := by
  have hne : ∀ p ∈ L, p.1 ≠ x ∧ p.1 ≠ y := fun p hp =>
    ⟨fun e => hx (e ▸ List.mem_map_of_mem hp), fun e => hy (e ▸ List.mem_map_of_mem hp)⟩
  refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
  · simp [List.nodup_cons, h.nodup]
    exact ⟨⟨hxy, by simpa using hx⟩, by simpa using hy⟩
  all_goals
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
  · simp [BeadState.cup, hxy, Function.update_of_ne]
  · simp [BeadState.cup]
  · have h' := h.mem p hp
    obtain ⟨n₁, n₂⟩ := hne p hp
    simp [BeadState.cup, Function.update_of_ne, n₁, n₂, h']
  · simp [BeadState.cup, hxy, Function.update_of_ne]
  · simp [BeadState.cup, hxy, Function.update_of_ne]
  · obtain ⟨n₁, n₂⟩ := hne p hp
    obtain ⟨m₁, m₂⟩ := hne _ (h.mem p hp)
    simp only at m₁ m₂
    simp [BeadState.cup, Function.update_of_ne, n₁, n₂, m₁, m₂, h.partner_partner p hp]

lemma IsWellFormed.join {L : NamedLine} {st : BeadState k H} {x y : ℕ}
    (h : IsWellFormed ((x, true) :: (y, false) :: L) st) (c : H) :
    IsWellFormed L (st.join μ x y c) := by
  have hn := h.nodup
  rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hn
  obtain ⟨hxL, hyL, hnL⟩ := hn
  have hxy : x ≠ y := fun e => hxL (e ▸ List.mem_cons_self)
  have hne : ∀ p ∈ L, p.1 ≠ x ∧ p.1 ≠ y := fun p hp =>
    ⟨fun e => hxL (List.mem_cons_of_mem _ (e ▸ fst_mem (b := p.2) hp)),
      fun e => hyL (e ▸ fst_mem (b := p.2) hp)⟩
  have hxm := h.mem (x, true) (by simp)
  have hym := h.mem (y, false) (by simp)
  have hxx : st.partner (st.partner x) = x := h.partner_partner (x, true) (by simp)
  have hyy : st.partner (st.partner y) = y := h.partner_partner (y, false) (by simp)
  unfold BeadState.join
  split_ifs with he
  · refine ⟨hnL, fun p hp => ?_, fun p hp => h.partner_partner p (by simp [hp])⟩
    have hq := h.mem p (by simp [hp])
    simp only [List.mem_cons, Prod.mk.injEq] at hq
    rcases hq with ⟨e, -⟩ | ⟨e, -⟩ | hq
    · exact absurd (by rw [← h.partner_partner p (by simp [hp]), e, he]) (hne p hp).2
    · exact absurd (by rw [← h.partner_partner p (by simp [hp]), e, ← he, hxx]) (hne p hp).1
    · exact hq
  · have hyx : st.partner y ≠ x := fun e => he (by rw [← e, hyy])
    have ha : (st.partner x, false) ∈ L := by
      simp only [List.mem_cons, Prod.mk.injEq] at hxm
      rcases hxm with ⟨e, e'⟩ | ⟨e, -⟩ | hq
      · simp at e'
      · exact absurd e he
      · exact hq
    have hb : (st.partner y, true) ∈ L := by
      simp only [List.mem_cons, Prod.mk.injEq] at hym
      rcases hym with ⟨e, -⟩ | ⟨e, e'⟩ | hq
      · exact absurd e hyx
      · simp at e'
      · exact hq
    have hab : st.partner x ≠ st.partner y := fun e => hxy (by rw [← hxx, e, hyy])
    refine ⟨hnL, fun p hp => ?_, fun p hp => ?_⟩
    all_goals
      by_cases h₁ : p.1 = st.partner y
      swap
      by_cases h₂ : p.1 = st.partner x
    · have : p = (st.partner x, false) := List.inj_on_of_nodup_map hnL hp ha h₂
      subst this
      simpa [Function.update_of_ne hab] using hb
    · have hq := h.mem p (by simp [hp])
      simp only [List.mem_cons, Prod.mk.injEq] at hq
      rcases hq with ⟨e, -⟩ | ⟨e, -⟩ | hq
      · exact absurd (by rw [← h.partner_partner p (by simp [hp]), e]) h₂
      · exact absurd (by rw [← h.partner_partner p (by simp [hp]), e]) h₁
      · simpa [Function.update_of_ne h₁, Function.update_of_ne h₂] using hq
    · have : p = (st.partner y, true) := List.inj_on_of_nodup_map hnL hp hb h₁
      subst this
      simpa using ha
    · simp [h₂, Function.update_of_ne hab]
    · have e₁ : st.partner p.1 ≠ st.partner y := fun e => (hne p hp).2 (by
        rw [← h.partner_partner p (by simp [hp]), e, hyy])
      have e₂ : st.partner p.1 ≠ st.partner x := fun e => (hne p hp).1 (by
        rw [← h.partner_partner p (by simp [hp]), e, hxx])
      simp [Function.update_of_ne h₁, Function.update_of_ne h₂, Function.update_of_ne e₁,
        Function.update_of_ne e₂, h.partner_partner p (by simp [hp])]
    · simp [h₁, Function.update_of_ne hab]

lemma IsWellFormed.cupState {A B : NamedLine} {st : BeadState k H}
    (h : IsWellFormed (A ++ B) st) {p q : ℕ} (hp : p ∉ (A ++ B).map Prod.fst)
    (hq : q ∉ (A ++ B).map Prod.fst) (hpq : p ≠ q) (up : Bool) :
    IsWellFormed (A ++ (p, up) :: (q, !up) :: B) (cupState hv up p q st) := by
  unfold BeadCalculus.cupState
  cases up
  · refine (h.cup hq hp hpq.symm _).of_perm ?_
    exact (List.Perm.swap _ _ _).trans (((List.perm_middle (a := (p, false))).trans
      ((List.perm_middle (a := (q, true))).cons _)).symm.trans (by simp))
  · refine (h.cup hp hq hpq _).of_perm ?_
    exact ((List.perm_middle (a := (p, true))).trans
      ((List.perm_middle (a := (q, false))).cons _)).symm.trans (by simp)

lemma IsWellFormed.capState {A B : NamedLine} {x y : ℕ × Bool} {st : BeadState k H}
    (h : IsWellFormed (A ++ x :: y :: B) st) (hxy : y.2 = !x.2) :
    IsWellFormed (A ++ B) (capState hv μ x y st) := by
  have e : (A ++ x :: y :: B).Perm (x :: y :: (A ++ B)) :=
    List.perm_middle.trans (List.perm_middle.cons _)
  unfold BeadCalculus.capState
  rcases x with ⟨x, _ | _⟩ <;> rcases y with ⟨y, _ | _⟩ <;> simp at hxy ⊢
  · exact (h.of_perm (e.trans (List.Perm.swap _ _ _))).join _
  · exact (h.of_perm e).join _

/-! ### States that agree -/

omit [CommRing k] [Ring H] [HopfAlgebra k H] in
lemma Agrees.refl {L : NamedLine} (st : BeadState k H) : Agrees id L L st st :=
  ⟨by simp, fun _ _ _ _ e => e, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

omit [CommRing k] [Ring H] [HopfAlgebra k H] in
lemma Agrees.of_perm {ρ : ℕ → ℕ} {L L' M : NamedLine} {st st' : BeadState k H}
    (h : Agrees ρ L L' st st') (e : L.Perm M) :
    Agrees ρ M (M.map fun p => (ρ p.1, p.2)) st st' :=
  ⟨rfl, h.injOn.mono fun _ hx => (e.map _).mem_iff.2 hx, h.scalar,
    fun p hp => h.partner p (e.mem_iff.2 hp), fun p hp => h.word p (e.mem_iff.2 hp)⟩

lemma Agrees.bead {ρ : ℕ → ℕ} {L L' : NamedLine} {st st' : BeadState k H}
    (h : Agrees ρ L L' st st') (hw : IsWellFormed L st) {p : ℕ × Bool} (hp : p ∈ L) (c : H) :
    Agrees ρ L L' (st.bead p c) (st'.bead (ρ p.1, p.2) c) := by
  have hs : st'.start (ρ p.1, p.2) = ρ (st.start p) := by
    rcases p with ⟨x, _ | _⟩
    · rfl
    · exact h.partner _ hp
  have hm := hw.start_mem hp
  refine ⟨h.line, h.injOn, h.scalar, h.partner, fun q hq hq' => ?_⟩
  simp only [BeadState.bead, BeadState.setWord, hs]
  by_cases e : q.1 = st.start p
  · simp [e, h.word _ hm rfl]
  · have : ρ q.1 ≠ ρ (st.start p) := fun e' =>
      e (h.injOn (fst_mem hq) (fst_mem hm) e')
    simp [Function.update_of_ne this, Function.update_of_ne e, h.word q hq hq']

omit [CommRing k] [Ring H] [HopfAlgebra k H] in
lemma Agrees.cup {ρ : ℕ → ℕ} {L L' : NamedLine} {st st' : BeadState k H}
    (h : Agrees ρ L L' st st') (hw : IsWellFormed L st) {x y x' y' : ℕ}
    (hx : x ∉ L.map Prod.fst) (hy : y ∉ L.map Prod.fst) (hxy : x ≠ y)
    (hx' : x' ∉ L'.map Prod.fst) (hy' : y' ∉ L'.map Prod.fst) (hxy' : x' ≠ y') (c : H) :
    Agrees (update (update ρ x x') y y') ((x, true) :: (y, false) :: L)
      ((x', true) :: (y', false) :: L') (st.cup x y c) (st'.cup x' y' c) := by
  have hne : ∀ z ∈ L.map Prod.fst, z ≠ x ∧ z ≠ y := fun z hz =>
    ⟨fun e => hx (e ▸ hz), fun e => hy (e ▸ hz)⟩
  have hρ : ∀ z ∈ L.map Prod.fst, update (update ρ x x') y y' z = ρ z := fun z hz => by
    simp [Function.update_of_ne (hne z hz).1, Function.update_of_ne (hne z hz).2]
  have hne' : ∀ z ∈ L.map Prod.fst, ρ z ≠ x' ∧ ρ z ≠ y' := fun z hz => by
    have : ρ z ∈ L'.map Prod.fst := by
      rw [h.line, List.map_map]
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      exact List.mem_map_of_mem (f := fun p => ρ p.1) hp
    exact ⟨fun e => hx' (e ▸ this), fun e => hy' (e ▸ this)⟩
  refine ⟨?_, ?_, h.scalar, fun p hp => ?_, fun p hp hp' => ?_⟩
  · simp only [List.map_cons, Function.update_self, Function.update_of_ne hxy]
    rw [h.line]
    refine congrArg (fun M => _ :: _ :: M) (List.map_congr_left fun p hp => ?_)
    rw [hρ _ (List.mem_map_of_mem hp)]
  · intro a ha b hb e
    simp only [List.map_cons, List.mem_cons, Set.mem_ofPred_eq] at ha hb
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb <;>
      first
        | rfl
        | (simp [Function.update_of_ne, *] at e)
    all_goals first
      | exact h.injOn ha hb e
      | exact absurd e.symm (hne' _ hb).1 | exact absurd e.symm (hne' _ hb).2
      | exact absurd e (hne' _ ha).1 | exact absurd e (hne' _ ha).2
      | exact absurd e hxy' | exact absurd e.symm hxy'
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · simp [BeadState.cup, hxy, hxy', Function.update_of_ne]
    · simp [BeadState.cup, hxy, Function.update_of_ne]
    · have hz := List.mem_map_of_mem (f := Prod.fst) hp
      have hz' := List.mem_map_of_mem (f := Prod.fst) (hw.mem p hp)
      simp [BeadState.cup, hρ _ hz', Function.update_of_ne, hne _ hz, hne' _ hz,
        h.partner p hp]
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · simp at hp'
    · simp [BeadState.cup]
    · have hz := List.mem_map_of_mem (f := Prod.fst) hp
      simp [BeadState.cup, Function.update_of_ne, hne _ hz, hne' _ hz, h.word p hp hp']

lemma Agrees.join {ρ : ℕ → ℕ} {L L' : NamedLine} {st st' : BeadState k H} {x y : ℕ}
    (h : Agrees ρ ((x, true) :: (y, false) :: L) L' st st')
    (hw : IsWellFormed ((x, true) :: (y, false) :: L) st) (c : H) :
    Agrees ρ L (L.map fun p => (ρ p.1, p.2)) (st.join μ x y c) (st'.join μ (ρ x) (ρ y) c) := by
  have hx := h.partner (x, true) (by simp)
  have hy := h.partner (y, false) (by simp)
  simp only at hx hy
  have inj : ∀ {a b : ℕ}, (∃ u, (a, u) ∈ (x, true) :: (y, false) :: L) →
      (∃ u, (b, u) ∈ (x, true) :: (y, false) :: L) → ρ a = ρ b → a = b :=
    fun ⟨_, ha⟩ ⟨_, hb⟩ e => h.injOn (fst_mem ha) (fst_mem hb) e
  have hxm : ∃ u, (st.partner x, u) ∈ (x, true) :: (y, false) :: L :=
    ⟨_, hw.mem (x, true) (by simp)⟩
  have hym : ∃ u, (st.partner y, u) ∈ (x, true) :: (y, false) :: L :=
    ⟨_, hw.mem (y, false) (by simp)⟩
  have hc : st'.partner (ρ x) = ρ y ↔ st.partner x = y := by
    rw [hx]
    exact ⟨inj hxm ⟨false, by simp⟩, congrArg ρ⟩
  have hmono : Set.InjOn ρ {z | z ∈ L.map Prod.fst} := h.injOn.mono fun z hz => by
    simp only [List.map_cons, List.mem_cons, Set.mem_ofPred_eq] at hz ⊢
    exact Or.inr (Or.inr hz)
  have hwy : st'.word (ρ y) = st.word y := h.word (y, false) (by simp) rfl
  unfold BeadState.join
  by_cases e : st.partner x = y
  · rw [if_pos e, if_pos (hc.2 e)]
    exact ⟨rfl, hmono, by simp [h.scalar, hwy], fun p hp => h.partner p (by simp [hp]),
      fun p hp => h.word p (by simp [hp])⟩
  · rw [if_neg e, if_neg fun e' => e (hc.1 e')]
    refine ⟨rfl, hmono, h.scalar, fun p hp => ?_, fun p hp hp' => ?_⟩
    · have hpm : ∃ u, (p.1, u) ∈ (x, true) :: (y, false) :: L := ⟨p.2, by simp [hp]⟩
      simp only [hx, hy]
      by_cases h₁ : p.1 = st.partner y
      · simp [h₁]
      · rw [Function.update_of_ne fun e' => h₁ (inj hpm hym e'), Function.update_of_ne h₁]
        by_cases h₂ : p.1 = st.partner x
        · simp [h₂]
        · rw [Function.update_of_ne fun e' => h₂ (inj hpm hxm e'), Function.update_of_ne h₂]
          exact h.partner p (by simp [hp])
    · simp only [hx, hwy]
      by_cases h₂ : p.1 = st.partner x
      · have hm : (st.partner x, false) ∈ (x, true) :: (y, false) :: L :=
          hw.mem (x, true) (by simp)
        simp [h₂, h.word _ hm rfl]
      · rw [Function.update_of_ne fun e' => h₂ (inj ⟨p.2, by simp [hp]⟩ hxm e'),
          Function.update_of_ne h₂]
        exact h.word p (by simp [hp]) hp'

end BeadState

end Canon.BeadCalculus

end
