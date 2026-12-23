import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Switch
import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Arc
import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Swap
import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Moves

namespace Khovanov.Code
open LinkCode

namespace KParams
variable {S : Type*} [CommRing S]
variable (Q : KParams S)

/-- Suppose that at `L` the value respects moves of the base point, swaps of components and
flips of a component. Then neither the base nor the orientation matters. -/
theorem indep_of (L : LinkCode)
    (moves : ∀ q, Q.MoveAt ⟨L, q⟩)
    (swaps : ∀ q, Q.SwapAt ⟨L, q⟩)
    (flips : Q.FlipAt L) :
    Q.IndepAt L := by
  intro hL q b hb
  -- With the orientation held fixed, each valid base can be replaced by the standard one.
  have normalize : ∀ (r : L.Orientation) (s : OCode.Starts ⟨L, r⟩),
      (⟨L, r⟩ : OCode).Valid s →
        Q.valueAt ⟨L, r⟩ s = Q.valueAt ⟨L, r⟩ (OCode.stdBase _) :=
    fun r s hs =>
      Params.starts_connected _ (Q.valueAt ⟨L, r⟩) (moves r hL) (swaps r hL) s _ hs
        (stdBase_valid _)
  have inhabited : Nonempty L.Orientation := ⟨q⟩
  refine (normalize q b hb).trans (Eq.trans ?_ (Q.value_eq_std L inhabited).symm)
  -- Flipping components one at a time leads from `q` to the chosen orientation.
  refine orientations_connected L (fun r => Q.valueAt ⟨L, r⟩ (OCode.stdBase _)) ?_ q
    inhabited.some
  intro r r' d hd
  obtain ⟨t, ht, same⟩ := flips hL r r' d hd _ (stdBase_valid _)
  exact same.trans (normalize r' t ht)

/-- The induction starts with nothing to prove: a crossing number is never below `0`. -/
theorem ih_zero : Q.IH 0 :=
  ⟨fun _ lt => absurd lt (Nat.not_lt_zero _),
    fun _ lt => absurd lt (Nat.not_lt_zero _),
    fun _ _ lt => absurd lt (Nat.not_lt_zero _),
    fun _ _ lt => absurd lt (Nat.not_lt_zero _),
    fun _ lt => absurd lt (Nat.not_lt_zero _),
    fun _ lt => absurd lt (Nat.not_lt_zero _)⟩

/-- The induction step: the bound on the number of crossings may be raised by one. -/
theorem ih_succ {m : ℕ} (prev : Q.IH m) :
    Q.IH (m + 1) := by
  have switches : ∀ D : OCode, D.card = m → Q.SwitchAt D :=
    fun D hD => Q.switch_step prev D hD
  have moves : ∀ D : OCode, D.card = m → Q.MoveAt D :=
    fun D hD => Q.move_step prev switches D hD
  have flips : ∀ L : LinkCode, L.card = m → Q.FlipAt L :=
    fun L hL => Q.flip_step prev switches moves L hL
  have indeps : ∀ L : LinkCode, L.card = m → Q.IndepAt L := by
    intro L hL
    have swaps : ∀ q, Q.SwapAt ⟨L, q⟩ :=
      fun q => Q.swap_step prev switches moves flips ⟨L, q⟩ hL
    exact Q.indep_of L (fun q => moves ⟨L, q⟩ hL) swaps (flips L hL)
  refine ⟨fun L hL => ?_, fun D hD => ?_,
    fun K L hK hL => Q.top_step prev switches indeps K L
      (Nat.le_of_lt_succ hK) (Nat.le_of_lt_succ hL),
    fun K L hK hL => Q.bot_step prev switches indeps K L
      (Nat.le_of_lt_succ hK) (Nat.le_of_lt_succ hL),
    fun L hL => Q.ctop_step prev switches indeps L (Nat.le_of_lt_succ hL),
    fun L hL => Q.cbot_step prev switches indeps L (Nat.le_of_lt_succ hL)⟩
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hL) with below | top
    · exact prev.indep L below
    · exact indeps L top
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hD) with below | top
    · exact prev.switch D below
    · exact switches D top

/-- Whatever the bound on the number of crossings, the induction hypothesis holds. -/
theorem ih_all : ∀ m, Q.IH m := by
  intro m
  induction m with
  | zero => exact Q.ih_zero
  | succ j prev => exact Q.ih_succ prev

/-- At every crossing of a planar code the value obeys the unoriented skein relation. -/
theorem value_skein (L : LinkCode) (hL : L.Planar) (x : L.C) : Q.value L =
    Q.κ * Q.value (L.switch x) + Q.terms Q.value L x := by
  rcases orientation_nonempty L with ⟨q⟩
  have hyp := Q.ih_all (L.card + 1)
  have valid := stdBase_valid (⟨L, q⟩ : OCode)
  have atBase := hyp.indep L (Nat.lt_succ_self _) hL q _ valid
  have skein := hyp.switch ⟨L, q⟩ (Nat.lt_succ_self _) hL _ valid x
  refine atBase.symm.trans (skein.trans ?_)
  exact congrArg (fun w => Q.κ * w + Q.terms Q.value L x)
    (hyp.indep (L.switch x) (Nat.lt_succ_self _)
      (LinkCode.planar_switch L x hL) (q.switch x) _
      (Params.valid_bswitch ⟨L, q⟩ _ x valid))

/-- A code without crossings has an orientation, and nothing has to be chosen for it. -/
def orientationOfEmpty (L : LinkCode) (noX : IsEmpty L.C) :
    L.Orientation where
  out d := isEmptyElim d.1
  opp p := (noX.false p).elim
  edge d := (noX.false d.1).elim

/-- If there are no crossings, the value is `δ ^ (free - 1)`. -/
theorem value_of_card_zero (L : LinkCode) (noX : IsEmpty L.C) : Q.value L =
    Q.δ ^ (L.free - 1) := by
  have inhabited : Nonempty L.Orientation := ⟨orientationOfEmpty L noX⟩
  have size : L.card = 0 := Fintype.card_eq_zero
  have noCycles : (⟨L, inhabited.some⟩ : OCode).ncycles = 0 := by
    simp [Finset.univ_eq_empty, OCode.ncycles]
  have noSw : (⟨L, inhabited.some⟩ : OCode).sw = 0 := by
    simp [Finset.univ_eq_empty, OCode.sw]
  simp [value, size, valN, valStd, inhabited, valueAtN, stacked, noSw, OCode.ncomp, noCycles]

/-- An unoriented skein value exists. Taking `κ = -1` gives Kauffman's version, and `κ = 1`
gives the Dubrovnik one. -/
theorem exists_kvalue :
    ∃ f : LinkCode → S,
      (∀ K L : LinkCode, K.Planar → L.Planar →
        Nonempty (Iso K L) → f K = f L) ∧
      (∀ L : LinkCode, L.Planar → ∀ x, f L =
        Q.κ * f (L.switch x) +
          Q.z * (f (L.smooth x false) - Q.κ * f (L.smooth x true))) ∧
      (∀ (L : LinkCode) (q : L.Orientation) (p : L.C) (i : ZMod 4),
        L.Planar → (L.erase {p}).Planar →
        L.α (p, i) = (p, i + 1) →
        f L = ((Q.a ^ (L.sign q p : ℤ) : Sˣ) : S) * f (L.erase {p})) ∧
      (∀ (L : LinkCode) (p r : L.C) (i j : ZMod 4),
        L.Planar → (L.erase {p, r}).Planar → p ≠ r →
        L.α (p, i) = (r, j) → L.α (p, i + 1) = (r, j - 1) →
        (i - j).val % 2 = 0 → f L = f (L.erase {p, r})) ∧
      (∀ (L : LinkCode) (T : L.Triangle), T.Layered →
        L.Planar → (LinkCode.r3 T).Planar → f L = f (LinkCode.r3 T)) ∧
      (∀ L : LinkCode, IsEmpty L.C → L.free = 1 → f L = 1) ∧
      (∀ L : LinkCode, IsEmpty L.C → L.free = 0 → f L = 1) ∧
      (∀ L : LinkCode, L.Planar → L.IsNonempty →
        f L.addFree = Q.δ * f L) := by
  have hyp := Q.ih_all
  refine ⟨Q.value, ?_, fun L hL x => Q.value_skein L hL x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K L hK hL isos
    rcases isos with ⟨φ⟩
    exact Q.value_iso hyp K L hK hL φ
  · intro L q p i hL hErase loop
    exact Q.value_curl hyp L q p i hL hErase loop
  · intro L p r i j hL hErase distinct side₁ side₂ parity
    exact Q.value_bigon hyp L p r i j hL hErase distinct side₁ side₂ parity
  · intro L T layered hL hT
    exact Q.value_r3 hyp L T layered hL hT
  · intro L noX one
    exact (Q.value_of_card_zero L noX).trans (by rw [one, pow_zero])
  · intro L noX zero
    exact (Q.value_of_card_zero L noX).trans (by rw [zero, pow_zero])
  · intro L hL some
    exact Q.value_addFree hyp L hL some

end KParams

/-- Parameters that give Kauffman's polynomial: here `κ = -1`, and the relation reads
`a + a⁻¹ = z (δ + 1)`. -/
def kauffmanParams (S : Type*) [CommRing S] (u : Sˣ) (s d : S)
    (hrel : (u : S) + ((u⁻¹ : Sˣ) : S) = s * (d + 1)) :
    KParams S where
  a := u
  z := s
  δ := d
  κ := -1
  κκ := by ring
  rel := by
    rw [sub_neg_eq_add]
    simpa using hrel

/-- Parameters that give the Dubrovnik polynomial: here `κ = 1`, and the relation reads
`a - a⁻¹ = z (δ - 1)`. -/
def dubrovnikParams (S : Type*) [CommRing S] (u : Sˣ) (s d : S)
    (hrel : (u : S) - ((u⁻¹ : Sˣ) : S) = s * (d - 1)) :
    KParams S where
  a := u
  z := s
  δ := d
  κ := 1
  κκ := by ring
  rel := by simpa using hrel

end Khovanov.Code
