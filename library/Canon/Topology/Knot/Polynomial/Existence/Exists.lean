import Canon.Topology.Knot.Polynomial.Existence.Moves

/-!
# The skein polynomial of planar codes exists

By induction on the number of crossings, the value computed from a base is the same for all valid
bases. Consequently the value obeys the skein relation, and a Reidemeister move changes it at most
by the framing factor. At the end we give the parameters which specialise it to the Conway and
HOMFLY polynomials.
-/

namespace Khovanov.Code
open LinkCode

namespace Params
variable {A : Type*} [CommRing A]
  (Q : Params A)

/-- The base chosen as standard for a code is valid. -/
theorem stdBase_valid (K : OCode) : K.Valid K.stdBase := by
  have someBase := valid_exists K
  exact Classical.epsilon_spec someBase

/-- If the value survives both moving a base point and exchanging two of them, then it is the same
for every valid base. -/
theorem indep_of (K : OCode) (move : Q.MoveAt K) (swap : Q.SwapAt K) : Q.IndepAt K := by
  intro planar b valid
  have toStd := starts_connected K (Q.valueAt K) (move planar) (swap planar) b K.stdBase valid
    (stdBase_valid K)
  exact toStd.trans (Q.value_eq_std K).symm

/-- The inductive statement is vacuous in degree zero. -/
theorem ih_zero : Q.IH 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega

/-- Passing from `k` to `k + 1`: we treat crossing switches, then changes of the base points, and
finally the moves in the plane. -/
theorem ih_succ {k : ℕ} (prev : Q.IH k) :
    Q.IH (k + 1) := by
  have switches : ∀ K : OCode, K.card = k → Q.SwitchAt K := Q.switch_step prev
  have moves : ∀ K : OCode, K.card = k → Q.MoveAt K := Q.move_step prev switches
  have indeps : ∀ K : OCode, K.card = k → Q.IndepAt K := by
    intro K size
    exact Q.indep_of K (moves K size) (Q.swap_step prev switches moves K size)
  have le : ∀ {j : ℕ}, j < k + 1 → j ≤ k := fun lt => Nat.le_of_lt_succ lt
  refine
    { indep := ?_
      switch := ?_
      top := fun N N' lt lt' => Q.top_step prev switches indeps N N' (le lt) (le lt')
      bot := fun N N' lt lt' => Q.bot_step prev switches indeps N N' (le lt) (le lt')
      ctop := fun N lt => Q.ctop_step prev switches indeps N (le lt)
      cbot := fun N lt => Q.cbot_step prev switches indeps N (le lt) }
  · intro K size
    rcases Nat.lt_or_eq_of_le (le size) with smaller | same
    · exact prev.indep K smaller
    · exact indeps K same
  · intro K size
    rcases Nat.lt_or_eq_of_le (le size) with smaller | same
    · exact prev.switch K smaller
    · exact switches K same

/-- The inductive statement is true in every degree. -/
theorem ih_all (k : ℕ) :
    Q.IH k := by
  induction k with
  | zero => exact ih_zero Q
  | succ j prev => exact ih_succ Q prev

/-- A code has as many crossings after a switch as before. -/
theorem card_switch (K : OCode) (x : K.M.C) :
    (K.switch x).card = K.card := by
  rfl

/-- The value of a planar code satisfies the skein relation at each of its crossings. -/
theorem value_skein (K : OCode) (planar : K.M.Planar) (x : K.M.C) :
    Q.value K =
      Q.value (K.switch x) + (K.sign x : ℤ) * Q.z * Q.value (K.smooth x) := by
  have all := Q.ih_all (K.card + 1)
  have lt : K.card < K.card + 1 := Nat.lt_succ_self _
  have base := stdBase_valid K
  have switched : Q.valueAt (K.switch x) (K.bswitch K.stdBase x) = Q.value (K.switch x) :=
    all.indep (K.switch x) ((card_switch K x).trans_lt lt) (planar_switch K x planar) _
      (valid_bswitch K _ x base)
  rw [← switched]
  exact (Q.value_eq_std K).trans (all.switch K lt planar _ base x)

/-- For a code with no crossings, the value is the power of `δ` whose exponent is one less than the
number of free circles. -/
theorem value_of_card_zero (K : OCode) (bare : IsEmpty K.M.C) :
    Q.value K = Q.δ ^ (K.M.free - 1) := by
  have noCrossing : K.card = 0 := Fintype.card_eq_zero
  obtain ⟨noSwitch, noCycle⟩ : K.sw = 0 ∧ K.ncycles = 0 := by
    constructor <;> simp [OCode.sw, OCode.ncycles]
  simp [value, valN, stacked, OCode.ncomp, noCrossing, noSwitch, noCycle]

/-- Planar codes carry a value that depends only on the isomorphism class, obeys the skein
relation, behaves as required under the three moves, and equals one both on the unknot and on the
empty code. -/
theorem exists_value : ∃ v : OCode → A,
    (∀ K L : OCode, K.M.Planar → L.M.Planar → Nonempty (OIso K.o L.o) → v K = v L) ∧
    (∀ K : OCode, K.M.Planar → ∀ x,
      v K = v (K.switch x) + (K.sign x : ℤ) * Q.z * v (K.smooth x)) ∧
    (∀ (K : OCode) (x : K.M.C) (i : ZMod 4), K.M.Planar → (K.erase {x}).M.Planar →
      K.M.α (x, i) = (x, i + 1) → v K = ((Q.a ^ (K.sign x : ℤ) : Aˣ) : A) * v (K.erase {x})) ∧
    (∀ (K : OCode) (x y : K.M.C) (i j : ZMod 4), K.M.Planar → (K.erase {x, y}).M.Planar →
      x ≠ y → K.M.α (x, i) = (y, j) → K.M.α (x, i + 1) = (y, j - 1) → (i - j).val % 2 = 0 →
      v K = v (K.erase {x, y})) ∧
    (∀ (K : OCode) (T : K.M.Triangle),
      T.Layered → K.M.Planar → (LinkCode.r3 T).Planar →
      v K = v ⟨LinkCode.r3 T, K.o.r3 T⟩) ∧
    (∀ K : OCode, IsEmpty K.M.C → K.M.free = 1 → v K = 1) ∧
    (∀ K : OCode, IsEmpty K.M.C → K.M.free = 0 → v K = 1) := by
  have all := Q.ih_all
  refine ⟨Q.value, ?iso, Q.value_skein, Q.value_curl all, Q.value_bigon all,
    Q.value_r3 all, ?unknot, ?empty⟩
  case iso =>
    intro K L planarK planarL same
    obtain ⟨e⟩ := same
    exact Q.value_oiso all K L planarK planarL e
  case unknot =>
    intro K bare circles
    rw [Q.value_of_card_zero K bare, circles, Nat.sub_self, pow_zero]
  case empty =>
    intro K bare circles
    rw [Q.value_of_card_zero K bare, circles, Nat.zero_sub, pow_zero]

end Params

/-- Parameters for the Conway polynomial: the framing factor is trivial and split unions have
value zero. -/
def conwayParams (A : Type*) [CommRing A] (w : A) :
    Params A where
  a := 1
  z := w
  δ := 0
  rel := by simp

/-- Parameters for the HOMFLY polynomial, with variables `p` and `q`. -/
def homflyParams (A : Type*) [Field A] (p q : Aˣ) :
    Params A where
  a := p⁻¹
  z := q
  δ := (((p⁻¹ : Aˣ) : A) - p) * ((q⁻¹ : Aˣ) : A)
  rel := by
    have nonzero : (q : A) ≠ 0 := q.ne_zero
    push_cast
    field_simp

end Khovanov.Code
