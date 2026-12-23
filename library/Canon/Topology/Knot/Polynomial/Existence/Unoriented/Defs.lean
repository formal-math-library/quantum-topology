import Canon.Topology.Knot.Polynomial.Existence.Exists

namespace Khovanov.Code
open LinkCode

namespace LinkCode
variable (M : LinkCode)

/-- Number of crossings. -/
def card : ℕ := Fintype.card M.C

/-- Strand successor on legs: leave through the opposite leg, follow the edge. -/
def strand : Equiv.Perm (M.C × ZMod 4) :=
  M.αPerm * Equiv.prodCongrRight fun _ => Equiv.addRight 2

theorem next_eq_strand (o : M.Orientation) : (⟨M, o⟩ : OCode).next = M.strand := rfl

/-- Two legs on the same component (in either direction of travel). -/
def OnComp (d e : M.C × ZMod 4) : Prop :=
  M.strand.SameCycle d e ∨ M.strand.SameCycle (d.1, d.2 + 2) e

instance (d e : M.C × ZMod 4) : Decidable (M.OnComp d e) := by unfold OnComp; infer_instance

/-- `o'` is `o` reversed on the component of the leg `d`. -/
def Reversed (o o' : M.Orientation) (d : M.C × ZMod 4) : Prop :=
  ∀ e, o'.out e = xor (o.out e) (decide (M.OnComp d e))

/-- One more crossing-free circle. -/
def addFree : LinkCode := { M with free := M.free + 1 }

/-- A code with a crossing or a free circle. -/
def IsNonempty : Prop := Nonempty M.C ∨ 0 < M.free

open Classical in
/-- Self-writhe, read off any orientation (`0` if there is none). -/
noncomputable def swU : ℤ :=
  if h : Nonempty M.Orientation then (⟨M, h.some⟩ : OCode).sw else 0

end LinkCode

namespace OCode
variable (s : OCode)

/-- Unoriented arc replacement data: the erasures are isomorphic, matching the marks. -/
def UArcRel (N N' : OCode) (A : N.Arc) (A' : N'.Arc) : Prop :=
  ∃ i : Iso (N.M.erase A.cross) (N'.M.erase A'.cross), A.mark.map i.leg = A'.mark

end OCode

/-- Unoriented skein parameters: `κ * κ = 1` and `a - κ a⁻¹ = z (δ - κ)`. -/
structure KParams (R : Type*) [CommRing R] where
  a : Rˣ
  z : R
  δ : R
  κ : R
  κκ : κ * κ = 1
  rel : (a : R) - κ * ((a⁻¹ : Rˣ) : R) = z * (δ - κ)

namespace KParams
variable {R : Type*} [CommRing R] (P : KParams R)

/-- The descending value `a ^ sw * δ ^ (ncomp - 1)`. -/
def stacked (s : OCode) : R := ((P.a ^ s.sw : Rˣ) : R) * P.δ ^ (s.ncomp - 1)

/-- The skein terms of a crossing, smoothings evaluated by `L`. -/
def terms (L : LinkCode → R) (M : LinkCode) (c : M.C) : R :=
  P.z * (L (M.smooth c false) - P.κ * L (M.smooth c true))

/-- The value along a base with `k` switch steps, smoothings evaluated by `L`. -/
noncomputable def valueAtN (L : LinkCode → R) : (s : OCode) → s.Starts → ℕ → R
  | s, _, 0 => P.stacked s
  | s, b, k + 1 =>
    match s.firstBad b with
    | none => P.stacked s
    | some g => P.κ * valueAtN L (s.switch g) (s.bswitch b g) k + P.terms L s.M g

open Classical in
/-- The value along a chosen orientation and its fixed base (`0` without orientation). -/
noncomputable def valStd (L : LinkCode → R) (M : LinkCode) : R :=
  if h : Nonempty M.Orientation then
    P.valueAtN L ⟨M, h.some⟩ (OCode.stdBase _) M.card
  else 0

/-- The value at level `n`. -/
noncomputable def valN : ℕ → LinkCode → R
  | 0, M => P.valStd (fun _ => 0) M
  | n + 1, M => P.valStd (valN n) M

/-- The value. -/
noncomputable def value (M : LinkCode) : R := P.valN M.card M

/-- The value along a base. -/
noncomputable def valueAt (s : OCode) (b : s.Starts) : R := P.valueAtN P.value s b s.card

/-- The value normalised by the self-writhe. -/
noncomputable def norm (M : LinkCode) : R := ((P.a ^ (-M.swU) : Rˣ) : R) * P.value M

/-- Independence of the base and of the orientation. -/
def IndepAt (M : LinkCode) : Prop := M.Planar → ∀ (o : M.Orientation) (b : OCode.Starts ⟨M, o⟩),
  (⟨M, o⟩ : OCode).Valid b → P.valueAt ⟨M, o⟩ b = P.value M

/-- Switch rule at every crossing. -/
def SwitchAt (s : OCode) : Prop := s.M.Planar → ∀ b, s.Valid b → ∀ c,
  P.valueAt s b = P.κ * P.valueAt (s.switch c) (s.bswitch b c) + P.terms P.value s.M c

/-- Base move: a start moves one pass forward. -/
def MoveAt (s : OCode) : Prop := s.M.Planar → ∀ b, s.Valid b → ∀ j (h : j < b.length),
  P.valueAt s b = P.valueAt s (b.set j (s.next b[j]))

/-- Reversal of one component: some base of the reversed orientation gives the same value. -/
def FlipAt (M : LinkCode) : Prop := M.Planar → ∀ (o o' : M.Orientation) d, M.Reversed o o' d →
  ∀ b, (⟨M, o⟩ : OCode).Valid b →
    ∃ b', (⟨M, o'⟩ : OCode).Valid b' ∧ P.valueAt ⟨M, o⟩ b = P.valueAt ⟨M, o'⟩ b'

/-- Swap of two adjacent components. -/
def SwapAt (s : OCode) : Prop := s.M.Planar → ∀ l₁ d e l₂, s.Valid (l₁ ++ d :: e :: l₂) →
  P.valueAt s (l₁ ++ d :: e :: l₂) = P.valueAt s (l₁ ++ e :: d :: l₂)

/-- Top arc replacement, each side with any orientation. -/
def TopPair (N N' : OCode) : Prop := N.M.Planar → N'.M.Planar → ∀ (A : N.Arc) (A' : N'.Arc),
  A.IsTop → A'.IsTop → N.UArcRel N' A A' → P.norm N.M = P.norm N'.M

/-- Bottom arc replacement, each side with any orientation. -/
def BotPair (N N' : OCode) : Prop := N.M.Planar → N'.M.Planar → ∀ (A : N.Arc) (A' : N'.Arc),
  A.IsBottom → A'.IsBottom → N.UArcRel N' A A' → P.norm N.M = P.norm N'.M

/-- A closed descending component over everything can be erased. -/
def ClosedTopAt (N : OCode) : Prop := N.M.Planar → ∀ U : N.Arc, U.IsTop → U.Closed →
  P.norm N.M = P.norm (N.M.erase U.cross)

/-- A closed descending component under everything can be erased. -/
def ClosedBotAt (N : OCode) : Prop := N.M.Planar → ∀ U : N.Arc, U.IsBottom → U.Closed →
  P.norm N.M = P.norm (N.M.erase U.cross)

/-- Induction hypothesis: everything holds below `n` crossings. -/
structure IH (n : ℕ) : Prop where
  indep : ∀ M : LinkCode, M.card < n → P.IndepAt M
  switch : ∀ s : OCode, s.card < n → P.SwitchAt s
  top : ∀ N N' : OCode, N.card < n → N'.card < n → P.TopPair N N'
  bot : ∀ N N' : OCode, N.card < n → N'.card < n → P.BotPair N N'
  ctop : ∀ N : OCode, N.card < n → P.ClosedTopAt N
  cbot : ∀ N : OCode, N.card < n → P.ClosedBotAt N

/-- With fuel `k` at least the number of bad crossings, fuel `k + 1` gives the same value. -/
theorem valueAtN_succ (L : LinkCode → R) :
    ∀ (k : ℕ) (t : OCode) (b : t.Starts), Params.P1.nbad t b ≤ k →
      P.valueAtN L t b (k + 1) = P.valueAtN L t b k := by
  intro k
  induction k with
  | zero =>
    intro t b h
    rw [valueAtN.eq_2, Params.P1.firstBad_desc t b (Params.P1.nbad_zero t b (by omega))]
    rfl
  | succ k ih =>
    intro t b h
    rw [valueAtN.eq_2, valueAtN.eq_2]
    cases hg : t.firstBad b with
    | none => rfl
    | some g =>
      simp only
      rw [ih _ _ (by
        have := Params.P1.nbad_switch_lt t g b (Params.P1.firstBad_bad t b g hg); omega)]

/-- With fuel `k` at least the number of bad crossings, every fuel `m ≥ k` gives the same
value. -/
theorem valueAtN_stable (L : LinkCode → R) (t : OCode) (b : t.Starts) (k : ℕ)
    (h : Params.P1.nbad t b ≤ k) : ∀ m, k ≤ m → P.valueAtN L t b m = P.valueAtN L t b k := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [valueAtN_succ P L m t b (by omega), ih]

/-- On a code with `n + 1` crossings, the value along a base depends on `L` only at codes with
`n` crossings. -/
theorem valueAtN_congr (L L' : LinkCode → R) (n : ℕ)
    (hL : ∀ u : LinkCode, u.card = n → L u = L' u) :
    ∀ (k : ℕ) (t : OCode) (b : t.Starts), t.card = n + 1 →
      P.valueAtN L t b k = P.valueAtN L' t b k := by
  intro k
  induction k with
  | zero => intro t b _; rfl
  | succ k ih =>
    intro t b ht
    rw [valueAtN.eq_2, valueAtN.eq_2]
    cases hg : t.firstBad b with
    | none => rfl
    | some g =>
      simp only
      have hc : ∀ x, (t.M.smooth g x).card = n := fun x => by
        show Fintype.card (t.M.smooth g x).C = n
        rw [card_smooth]
        exact (Nat.sub_eq_of_eq_add ht)
      rw [ih (t.switch g) _ ht, terms, terms, hL _ (hc false), hL _ (hc true)]

end KParams

end Khovanov.Code
