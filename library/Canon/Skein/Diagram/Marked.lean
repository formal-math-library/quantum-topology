import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Rotate


structure LinkDiagramCode where
  X : Type
  [fintypeX : Fintype X]
  [decEqX : DecidableEq X]
  pair : X × ZMod 4 ≃ X × ZMod 4
  pair_invol : ∀ e, pair (pair e) = e
  pair_ne : ∀ e, pair e ≠ e
  loops : ℕ

attribute [instance] LinkDiagramCode.fintypeX LinkDiagramCode.decEqX

namespace LinkDiagramCode


def ofLoops (n : ℕ) : LinkDiagramCode where
  X := Fin 0
  pair := Equiv.refl _
  pair_invol := fun _ => rfl
  pair_ne := fun e => e.1.elim0
  loops := n

def empty : LinkDiagramCode := ofLoops 0

def addLoop (D : LinkDiagramCode) : LinkDiagramCode := { D with loops := D.loops + 1 }


abbrev aSmoothing : Bool := true

abbrev bSmoothing : Bool := false

def partner (a : Bool) (i : ZMod 4) : ZMod 4 := if a then 1 - i else 3 - i

theorem partner_partner : ∀ (a : Bool) (i : ZMod 4), partner a (partner a i) = i := by decide

theorem partner_ne : ∀ (a : Bool) (i : ZMod 4), partner a i ≠ i := by decide

theorem four_ends : ∀ (a : Bool) (j k l : ZMod 4), k = j ∨ k = partner a j ∨ l = j ∨
    l = partner a j ∨ l = k ∨ l = partner a k := by decide

variable (D : LinkDiagramCode)

def hop (x : D.X) (a : Bool) (b : D.X × ZMod 4) : D.X × ZMod 4 := D.pair (x, partner a b.2)

def leave (x : D.X) (a : Bool) (b : D.X × ZMod 4) : D.X × ZMod 4 :=
  if b.1 = x then (if (D.hop x a b).1 = x then D.hop x a (D.hop x a b) else D.hop x a b) else b

def smoothNext (x : D.X) (a : Bool) (e : D.X × ZMod 4) : D.X × ZMod 4 := D.leave x a (D.pair e)

theorem pair_hop (x : D.X) (a : Bool) (b : D.X × ZMod 4) :
    D.pair (D.hop x a b) = (x, partner a b.2) := D.pair_invol _

theorem hop_pair_hop (x : D.X) (a : Bool) {b : D.X × ZMod 4} (h : b.1 = x) :
    D.hop x a (D.pair (D.hop x a b)) = D.pair b := by
  have h1 : D.pair (D.hop x a b) = (x, partner a b.2) := D.pair_hop x a b
  have h2 : (x, partner a (partner a b.2)) = b := Prod.ext h.symm (partner_partner a b.2)
  calc D.hop x a (D.pair (D.hop x a b)) = D.hop x a (x, partner a b.2) := congrArg (D.hop x a) h1
    _ = D.pair (x, partner a (partner a b.2)) := rfl
    _ = D.pair b := congrArg (fun z => D.pair z) h2

theorem leave_of_ne (x : D.X) (a : Bool) {b : D.X × ZMod 4} (h : b.1 ≠ x) :
    D.leave x a b = b := by
  unfold LinkDiagramCode.leave
  exact if_neg h

theorem leave_of_hop_ne (x : D.X) (a : Bool) {b : D.X × ZMod 4} (h : b.1 = x)
    (h2 : (D.hop x a b).1 ≠ x) : D.leave x a b = D.hop x a b := by
  unfold LinkDiagramCode.leave
  rw [if_pos h, if_neg h2]

theorem leave_of_hop_eq (x : D.X) (a : Bool) {b : D.X × ZMod 4} (h : b.1 = x)
    (h2 : (D.hop x a b).1 = x) : D.leave x a b = D.hop x a (D.hop x a b) := by
  unfold LinkDiagramCode.leave
  rw [if_pos h, if_pos h2]

theorem no_third_hop (x : D.X) (a : Bool) {e : D.X × ZMod 4} (he : e.1 ≠ x) {j k l : ZMod 4}
    (hj : D.pair e = (x, j)) (hk : D.pair (x, partner a j) = (x, k))
    (hl : D.pair (x, partner a k) = (x, l)) : False := by
  have ej : D.pair (x, j) = e := by
    rw [← hj]
    exact D.pair_invol e
  have ek : D.pair (x, k) = (x, partner a j) := by
    rw [← hk]
    exact D.pair_invol _
  have el : D.pair (x, l) = (x, partner a k) := by
    rw [← hl]
    exact D.pair_invol _
  have c1 : k ≠ j := by
    intro h
    rw [h, ej] at ek
    exact he (congrArg Prod.fst ek)
  have c2 : k ≠ partner a j := by
    intro h
    rw [← h] at hk
    exact D.pair_ne _ hk
  have c3 : l ≠ j := by
    intro h
    rw [h, ej] at el
    exact he (congrArg Prod.fst el)
  have c4 : l ≠ partner a j := by
    intro h
    rw [h, hk] at el
    have hs : k = partner a k := congrArg Prod.snd el
    exact partner_ne a k hs.symm
  have c5 : l ≠ k := by
    intro h
    rw [h, ek] at el
    have hs : partner a j = partner a k := congrArg Prod.snd el
    have ht : partner a (partner a j) = partner a (partner a k) := congrArg (partner a) hs
    rw [partner_partner, partner_partner] at ht
    exact c1 ht.symm
  have c6 : l ≠ partner a k := by
    intro h
    rw [← h] at hl
    exact D.pair_ne _ hl
  rcases four_ends a j k l with h | h | h | h | h | h
  · exact c1 h
  · exact c2 h
  · exact c3 h
  · exact c4 h
  · exact c5 h
  · exact c6 h

theorem smoothNext_fst_ne (x : D.X) (a : Bool) (e : D.X × ZMod 4) (he : e.1 ≠ x) :
    (D.smoothNext x a e).1 ≠ x := by
  by_cases h1 : (D.pair e).1 = x
  · by_cases h2 : (D.hop x a (D.pair e)).1 = x
    · have s1 : D.smoothNext x a e = D.hop x a (D.hop x a (D.pair e)) :=
        D.leave_of_hop_eq x a h1 h2
      rw [s1]
      intro h3
      have hj : D.pair e = (x, (D.pair e).2) := Prod.ext h1 rfl
      have hk : D.pair (x, partner a (D.pair e).2) = (x, (D.hop x a (D.pair e)).2) :=
        Prod.ext h2 rfl
      have hl : D.pair (x, partner a (D.hop x a (D.pair e)).2) =
          (x, (D.hop x a (D.hop x a (D.pair e))).2) := Prod.ext h3 rfl
      exact D.no_third_hop x a he hj hk hl
    · have s1 : D.smoothNext x a e = D.hop x a (D.pair e) := D.leave_of_hop_ne x a h1 h2
      rw [s1]
      exact h2
  · have s1 : D.smoothNext x a e = D.pair e := D.leave_of_ne x a h1
    rw [s1]
    exact h1

theorem smoothNext_smoothNext (x : D.X) (a : Bool) (e : D.X × ZMod 4) (he : e.1 ≠ x) :
    D.smoothNext x a (D.smoothNext x a e) = e := by
  have hpe : D.pair (D.pair e) = e := D.pair_invol e
  by_cases h1 : (D.pair e).1 = x
  · have k1 : D.hop x a (D.pair (D.hop x a (D.pair e))) = e :=
      (D.hop_pair_hop x a h1).trans hpe
    have g1 : (D.pair (D.hop x a (D.pair e))).1 = x :=
      congrArg Prod.fst (D.pair_hop x a (D.pair e))
    by_cases h2 : (D.hop x a (D.pair e)).1 = x
    · have k2 : D.hop x a (D.pair (D.hop x a (D.hop x a (D.pair e)))) =
          D.pair (D.hop x a (D.pair e)) := D.hop_pair_hop x a h2
      have g2 : (D.pair (D.hop x a (D.hop x a (D.pair e)))).1 = x :=
        congrArg Prod.fst (D.pair_hop x a (D.hop x a (D.pair e)))
      have g3 : (D.hop x a (D.pair (D.hop x a (D.hop x a (D.pair e))))).1 = x := by
        rw [k2]
        exact g1
      have s1 : D.smoothNext x a e = D.hop x a (D.hop x a (D.pair e)) :=
        D.leave_of_hop_eq x a h1 h2
      have s2 : D.smoothNext x a (D.hop x a (D.hop x a (D.pair e))) =
          D.hop x a (D.hop x a (D.pair (D.hop x a (D.hop x a (D.pair e))))) :=
        D.leave_of_hop_eq x a g2 g3
      rw [s1, s2, k2, k1]
    · have g3 : (D.hop x a (D.pair (D.hop x a (D.pair e)))).1 ≠ x := by
        rw [k1]
        exact he
      have s1 : D.smoothNext x a e = D.hop x a (D.pair e) := D.leave_of_hop_ne x a h1 h2
      have s2 : D.smoothNext x a (D.hop x a (D.pair e)) =
          D.hop x a (D.pair (D.hop x a (D.pair e))) := D.leave_of_hop_ne x a g1 g3
      rw [s1, s2, k1]
  · have s1 : D.smoothNext x a e = D.pair e := D.leave_of_ne x a h1
    have s2 : D.smoothNext x a (D.pair e) = e := by
      show D.leave x a (D.pair (D.pair e)) = e
      rw [hpe]
      exact D.leave_of_ne x a he
    rw [s1, s2]

theorem smoothNext_ne (x : D.X) (a : Bool) (e : D.X × ZMod 4) : D.smoothNext x a e ≠ e := by
  intro hfix
  by_cases h1 : (D.pair e).1 = x
  · by_cases h2 : (D.hop x a (D.pair e)).1 = x
    · have s1 : D.smoothNext x a e = D.hop x a (D.hop x a (D.pair e)) :=
        D.leave_of_hop_eq x a h1 h2
      rw [s1] at hfix
      have t : D.pair (D.hop x a (D.hop x a (D.pair e))) =
          (x, partner a (D.hop x a (D.pair e)).2) := D.pair_hop x a (D.hop x a (D.pair e))
      rw [hfix] at t
      have u : (D.pair e).2 = partner a (D.hop x a (D.pair e)).2 := congrArg Prod.snd t
      have hc : (x, (D.hop x a (D.pair e)).2) = D.hop x a (D.pair e) := Prod.ext h2.symm rfl
      have v : D.hop x a (D.pair e) = D.pair (D.hop x a (D.pair e)) :=
        calc D.hop x a (D.pair e) = D.pair (x, partner a (D.pair e).2) := rfl
          _ = D.pair (x, partner a (partner a (D.hop x a (D.pair e)).2)) :=
            congrArg (fun i => D.pair (x, partner a i)) u
          _ = D.pair (x, (D.hop x a (D.pair e)).2) :=
            congrArg (fun i => D.pair (x, i)) (partner_partner a _)
          _ = D.pair (D.hop x a (D.pair e)) := congrArg (fun z => D.pair z) hc
      exact D.pair_ne _ v.symm
    · have s1 : D.smoothNext x a e = D.hop x a (D.pair e) := D.leave_of_hop_ne x a h1 h2
      rw [s1] at hfix
      have t : D.pair (D.hop x a (D.pair e)) = (x, partner a (D.pair e).2) :=
        D.pair_hop x a (D.pair e)
      rw [hfix] at t
      have u : (D.pair e).2 = partner a (D.pair e).2 := congrArg Prod.snd t
      exact partner_ne a _ u.symm
  · have s1 : D.smoothNext x a e = D.pair e := D.leave_of_ne x a h1
    rw [s1] at hfix
    exact D.pair_ne e hfix

def smoothPair (x : D.X) (a : Bool) (e : {y : D.X // y ≠ x} × ZMod 4) :
    {y : D.X // y ≠ x} × ZMod 4 :=
  (⟨(D.smoothNext x a (e.1.1, e.2)).1, D.smoothNext_fst_ne x a (e.1.1, e.2) e.1.2⟩,
    (D.smoothNext x a (e.1.1, e.2)).2)

theorem smoothPair_smoothPair (x : D.X) (a : Bool) (e : {y : D.X // y ≠ x} × ZMod 4) :
    D.smoothPair x a (D.smoothPair x a e) = e := by
  have h : D.smoothNext x a (D.smoothNext x a (e.1.1, e.2)) = (e.1.1, e.2) :=
    D.smoothNext_smoothNext x a (e.1.1, e.2) e.1.2
  have h1 : (D.smoothNext x a (D.smoothNext x a (e.1.1, e.2))).1 = (e.1.1, e.2).1 :=
    congrArg Prod.fst h
  have h2 : (D.smoothNext x a (D.smoothNext x a (e.1.1, e.2))).2 = (e.1.1, e.2).2 :=
    congrArg Prod.snd h
  apply Prod.ext
  · apply Subtype.ext
    exact h1
  · exact h2

theorem smoothPair_ne (x : D.X) (a : Bool) (e : {y : D.X // y ≠ x} × ZMod 4) :
    D.smoothPair x a e ≠ e := by
  intro h
  have h1 : (D.smoothPair x a e).1.1 = e.1.1 :=
    congrArg (fun f : {y : D.X // y ≠ x} × ZMod 4 => f.1.1) h
  have h2 : (D.smoothPair x a e).2 = e.2 := congrArg Prod.snd h
  refine D.smoothNext_ne x a (e.1.1, e.2) (Prod.ext ?_ ?_)
  · exact h1
  · exact h2

def closedAt (x : D.X) (a : Bool) : ℕ :=
  if D.pair (x, 0) = (x, partner a 0) then (if D.pair (x, 2) = (x, partner a 2) then 2 else 1)
  else if D.pair (x, 2) = (x, partner a 2) then 1
  else if (D.pair (x, 0)).1 = x ∧ (D.pair (x, partner a 0)).1 = x then 1 else 0

def smoothing (x : D.X) (a : Bool) : LinkDiagramCode where
  X := {y : D.X // y ≠ x}
  pair := ⟨D.smoothPair x a, D.smoothPair x a, D.smoothPair_smoothPair x a,
    D.smoothPair_smoothPair x a⟩
  pair_invol := D.smoothPair_smoothPair x a
  pair_ne := D.smoothPair_ne x a
  loops := D.loops + D.closedAt x a


def spread {α : Type*} [DecidableEq α] (fs : List (α → α)) (S : Finset α) : Finset α :=
  fs.foldl (fun T f => T ∪ S.image f) S

def classOf {α : Type*} [Fintype α] [DecidableEq α] (fs : List (α → α)) (a : α) : Finset α :=
  (spread fs)^[Fintype.card α] {a}

def classCount {α : Type*} [Fintype α] [DecidableEq α] (fs : List (α → α)) : ℕ :=
  (Finset.univ.image (classOf fs)).card

abbrev State : Type := D.X → Bool

def stateMate (s : D.X → Bool) (e : D.X × ZMod 4) : D.X × ZMod 4 := (e.1, partner (s e.1) e.2)

def stateLoops (s : D.X → Bool) : ℕ :=
  D.loops + classCount [fun e : D.X × ZMod 4 => D.pair e, D.stateMate s]

def smoothAll (s : D.X → Bool) : LinkDiagramCode := ofLoops (D.stateLoops s)


def turn (e : D.X × ZMod 4) : D.X × ZMod 4 := (e.1, e.2 + 1)

def faceStep (e : D.X × ZMod 4) : D.X × ZMod 4 := D.turn (D.pair e)

def faceCount : ℕ := classCount [D.faceStep]

def componentCount : ℕ := classCount [fun e : D.X × ZMod 4 => D.pair e, D.turn]

def IsPlanar : Prop := D.faceCount = Fintype.card D.X + 2 * D.componentCount

instance : Decidable D.IsPlanar := by
  unfold LinkDiagramCode.IsPlanar
  infer_instance


def halfTurn (t : Bool) : ZMod 4 := if t then 2 else 0

def SameDiagram (D D' : LinkDiagramCode) : Prop :=
  D.loops = D'.loops ∧ ∃ (φ : D.X ≃ D'.X) (t : D.X → Bool), ∀ e : D.X × ZMod 4,
    D'.pair (φ e.1, e.2 + halfTurn (t e.1)) =
      (φ (D.pair e).1, (D.pair e).2 + halfTurn (t (D.pair e).1))

instance (D D' : LinkDiagramCode) : Decidable (D.SameDiagram D') := by
  unfold LinkDiagramCode.SameDiagram
  infer_instance


def gaussEnd (positive : Bool) (b : Bool × Bool) : ZMod 4 :=
  if b.1 then (if b.2 then 0 else 2) else (if b.2 = positive then 3 else 1)

def gaussPassage (positive : Bool) (k : ZMod 4) : Bool × Bool :=
  (decide (k = 0 ∨ k = 2),
    decide (k = 0 ∨ (k = 3 ∧ positive = true) ∨ (k = 1 ∧ positive = false)))

theorem gaussPassage_gaussEnd : ∀ (positive : Bool) (b : Bool × Bool),
    gaussPassage positive (gaussEnd positive b) = b := by decide

theorem gaussEnd_gaussPassage : ∀ (positive : Bool) (k : ZMod 4),
    gaussEnd positive (gaussPassage positive k) = k := by decide

def gaussEndEquiv (positive : Bool) : Bool × Bool ≃ ZMod 4 :=
  ⟨gaussEnd positive, gaussPassage positive, gaussPassage_gaussEnd positive,
    gaussEnd_gaussPassage positive⟩

def gaussSide {n : ℕ} (pos : Fin n × Bool ≃ Fin (2 * n)) (sign : Fin n → ℤˣ) :
    Fin n × ZMod 4 ≃ Fin (2 * n) × Bool where
  toFun e := (pos (e.1, ((gaussEndEquiv (decide (sign e.1 = 1))).symm e.2).1),
    ((gaussEndEquiv (decide (sign e.1 = 1))).symm e.2).2)
  invFun q := ((pos.symm q.1).1,
    gaussEndEquiv (decide (sign (pos.symm q.1).1 = 1)) ((pos.symm q.1).2, q.2))
  left_inv e := by simp
  right_inv q := by simp

def gaussStep (m : ℕ) (q : Fin m × Bool) : Fin m × Bool :=
  if q.2 then (finRotate m q.1, false) else ((finRotate m).symm q.1, true)

theorem gaussStep_gaussStep (m : ℕ) (q : Fin m × Bool) : gaussStep m (gaussStep m q) = q := by
  obtain ⟨q, o⟩ := q
  cases o with
  | false => exact congrArg (fun z => (z, false)) ((finRotate m).apply_symm_apply q)
  | true => exact congrArg (fun z => (z, true)) ((finRotate m).symm_apply_apply q)

theorem gaussStep_ne (m : ℕ) (q : Fin m × Bool) : gaussStep m q ≠ q := by
  obtain ⟨q, o⟩ := q
  cases o <;> simp [gaussStep]

def gaussPair {n : ℕ} (pos : Fin n × Bool ≃ Fin (2 * n)) (sign : Fin n → ℤˣ)
    (e : Fin n × ZMod 4) : Fin n × ZMod 4 :=
  (gaussSide pos sign).symm (gaussStep (2 * n) (gaussSide pos sign e))

theorem gaussPair_gaussPair {n : ℕ} (pos : Fin n × Bool ≃ Fin (2 * n)) (sign : Fin n → ℤˣ)
    (e : Fin n × ZMod 4) : gaussPair pos sign (gaussPair pos sign e) = e := by
  unfold LinkDiagramCode.gaussPair
  rw [Equiv.apply_symm_apply, gaussStep_gaussStep, Equiv.symm_apply_apply]

theorem gaussPair_ne {n : ℕ} (pos : Fin n × Bool ≃ Fin (2 * n)) (sign : Fin n → ℤˣ)
    (e : Fin n × ZMod 4) : gaussPair pos sign e ≠ e := by
  intro h
  have h2 : gaussSide pos sign (gaussPair pos sign e) = gaussSide pos sign e :=
    congrArg (fun z => gaussSide pos sign z) h
  unfold LinkDiagramCode.gaussPair at h2
  rw [Equiv.apply_symm_apply] at h2
  exact gaussStep_ne _ _ h2

def ofGauss {n : ℕ} (pos : Fin n × Bool ≃ Fin (2 * n)) (sign : Fin n → ℤˣ) : LinkDiagramCode where
  X := Fin n
  pair := ⟨gaussPair pos sign, gaussPair pos sign, gaussPair_gaussPair pos sign,
    gaussPair_gaussPair pos sign⟩
  pair_invol := gaussPair_gaussPair pos sign
  pair_ne := gaussPair_ne pos sign
  loops := if n = 0 then 1 else 0

end LinkDiagramCode
