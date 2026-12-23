import Canon.Topology.Knot.Polynomial.Existence.Code

namespace Khovanov.Code
open LinkCode

/-- An oriented link code. -/
structure OCode where
  M : LinkCode
  o : M.Orientation

namespace OCode
variable (s : OCode)

/-- Legs of the code. -/
abbrev Leg := s.M.C × ZMod 4

/-- Number of crossings. -/
def card : ℕ := Fintype.card s.M.C

/-- Crossing change with the orientation carried along. -/
def switch (c : s.M.C) : OCode := ⟨s.M.switch c, s.o.switch c⟩

/-- The sign of a crossing. -/
def sign (c : s.M.C) : ℤˣ := s.M.sign s.o c

/-- The oriented smoothing. -/
def smooth (c : s.M.C) : OCode := ⟨_, s.o.smooth c⟩

/-- Erasure with the orientation carried along. -/
def erase (S : Finset s.M.C) : OCode := ⟨s.M.erase S, s.o.erase S⟩

/-- One more crossing-free circle. -/
def addFree : OCode :=
  ⟨{ s.M with free := s.M.free + 1 }, ⟨s.o.out, s.o.opp, s.o.edge⟩⟩

/-- Shift of every leg by two: the opposite leg at the same crossing. -/
def shift2 : Equiv.Perm s.Leg := Equiv.prodCongrRight fun _ => Equiv.addRight 2

/-- Strand successor on legs: leave through the opposite leg, follow the edge. -/
def next : Equiv.Perm s.Leg := s.M.αPerm * s.shift2

/-- A leg where the link enters its crossing (a pass). -/
def Inc (d : s.Leg) : Prop := s.o.out d = false

instance (d : s.Leg) : Decidable (s.Inc d) := by unfold Inc; infer_instance

/-- The pass of the under strand at `c`. -/
def underIn (c : s.M.C) : s.Leg := if s.o.out (c, 0) then (c, 2) else (c, 0)

/-- The pass of the over strand at `c`. -/
def overIn (c : s.M.C) : s.Leg := if s.o.out (c, 1) then (c, 3) else (c, 1)

/-- Number of strand cycles. -/
def ncycles : ℕ :=
  ((Finset.univ.filter s.Inc).image fun d =>
    Finset.univ.filter fun e => s.next.SameCycle d e).card

/-- Number of components: strand cycles and free circles. -/
def ncomp : ℕ := s.ncycles + s.M.free

/-- A self-crossing: both passes on one component. -/
def Self (c : s.M.C) : Prop := s.next.SameCycle (s.underIn c) (s.overIn c)

instance (c : s.M.C) : Decidable (s.Self c) := by unfold Self; infer_instance

/-- Self-writhe: the sum of the signs of self-crossings. -/
def sw : ℤ := ∑ c ∈ Finset.univ.filter s.Self, (s.sign c : ℤ)

/-- A base: the start legs of the strand cycles, in order. -/
abbrev Starts := List s.Leg

/-- A valid base: incoming start legs, one on each strand cycle. -/
def Valid (b : s.Starts) : Prop :=
  (∀ d ∈ b, s.Inc d) ∧ b.Pairwise (fun d e => ¬ s.next.SameCycle d e) ∧
    ∀ d, s.Inc d → ∃ e ∈ b, s.next.SameCycle e d

/-- Position of a pass in the traversal given by the base. -/
def rank (b : s.Starts) (d : s.Leg) : ℕ :=
  let i := b.findIdx fun e => decide (s.next.SameCycle e d)
  let e := b.getD i d
  i * (4 * s.card + 1) + (List.range (4 * s.card + 1)).findIdx fun k => (s.next ^ k) e = d

/-- A bad crossing: first visited as under. -/
def Bad (b : s.Starts) (c : s.M.C) : Prop := s.rank b (s.underIn c) < s.rank b (s.overIn c)

instance (b : s.Starts) (c : s.M.C) : Decidable (s.Bad b c) := by unfold Bad; infer_instance

/-- Descending: no bad crossing. -/
def Desc (b : s.Starts) : Prop := ∀ c, ¬ s.Bad b c

/-- The first bad crossing, if any. -/
noncomputable def firstBad (b : s.Starts) : Option s.M.C :=
  if h : (Finset.univ.filter (s.Bad b)).Nonempty then
    some (Classical.choose (Finset.exists_min_image _ (fun c => s.rank b (s.underIn c)) h))
  else none

/-- The base carried along a crossing change. -/
def bswitch (b : s.Starts) (c : s.M.C) : (s.switch c).Starts := b.map (s.M.turn c 1)

/-- A fixed valid base (any list if none exists). -/
noncomputable def stdBase : s.Starts := Classical.epsilon s.Valid

/-- A stretch of a strand: `len` passes from the incoming leg `start`. -/
structure Arc (s : OCode) where
  start : s.Leg
  len : ℕ

namespace Arc
variable {s} (A : s.Arc)

/-- The `j`-th pass of the arc. -/
def pass (j : ℕ) : s.Leg := (s.next ^ j) A.start

/-- The passes of the arc. -/
def passes : Finset s.Leg := (Finset.range A.len).image A.pass

/-- The crossings the arc passes through. -/
def cross : Finset s.M.C := A.passes.image Prod.fst

/-- The arc closes up: it is a whole strand cycle. -/
def Closed : Prop := A.pass A.len = A.start

/-- Well formed: incoming start, no pass repeated. -/
def OK : Prop := s.Inc A.start ∧ ∀ i < A.len, ∀ j < A.len, A.pass i = A.pass j → i = j

/-- Top arc: over at every crossing with the rest, descending on itself. -/
def IsTop : Prop := A.OK ∧ ∀ c ∈ A.cross, ∃ i < A.len, A.pass i = s.overIn c ∧
  ∀ j < A.len, A.pass j = s.underIn c → i < j

/-- Bottom arc: under at every crossing with the rest, descending on itself. -/
def IsBottom : Prop := A.OK ∧ ∀ c ∈ A.cross, ∃ j < A.len, A.pass j = s.underIn c ∧
  ∀ i < A.len, A.pass i = s.overIn c → i < j

/-- The first pass after the arc at a kept crossing, as a leg of the erased code (`none`: the
strand of the arc becomes a free circle). -/
def mark : Option (s.erase A.cross).Leg :=
  match (List.range (4 * s.card + 1)).find? fun j => A.len ≤ j ∧ (A.pass j).1 ∉ A.cross with
  | none => none
  | some j => if h : (A.pass j).1 ∈ A.cross then none else some (⟨(A.pass j).1, h⟩, (A.pass j).2)

end Arc

/-- Arc replacement data: the erasures are oriented-isomorphic, matching the marks. -/
def ArcRel (N N' : OCode) (A : N.Arc) (A' : N'.Arc) : Prop :=
  ∃ i : OIso (N.erase A.cross).o (N'.erase A'.cross).o,
    A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark

end OCode

/-- Skein parameters for the oriented case: `a - a⁻¹ = z δ`. -/
structure Params (R : Type*) [CommRing R] where
  a : Rˣ
  z : R
  δ : R
  rel : (a : R) - ((a⁻¹ : Rˣ) : R) = z * δ

namespace Params
variable {R : Type*} [CommRing R] (P : Params R)

/-- The descending value `a ^ sw * δ ^ (ncomp - 1)`. -/
def stacked (s : OCode) : R := ((P.a ^ s.sw : Rˣ) : R) * P.δ ^ (s.ncomp - 1)

/-- The value along a base with `k` switch steps, smoothings evaluated by `L`. -/
noncomputable def valueAtN (L : OCode → R) : (s : OCode) → s.Starts → ℕ → R
  | s, _, 0 => P.stacked s
  | s, b, k + 1 =>
    match s.firstBad b with
    | none => P.stacked s
    | some g =>
      valueAtN L (s.switch g) (s.bswitch b g) k + (s.sign g : ℤ) * P.z * L (s.smooth g)

/-- The value at level `n`. -/
noncomputable def valN : ℕ → OCode → R
  | 0, s => P.stacked s
  | n + 1, s => P.valueAtN (valN n) s s.stdBase s.card

/-- The value. -/
noncomputable def value (s : OCode) : R := P.valN s.card s

/-- The value along a base. -/
noncomputable def valueAt (s : OCode) (b : s.Starts) : R := P.valueAtN P.value s b s.card

/-- The value normalised by the self-writhe. -/
noncomputable def norm (s : OCode) : R := ((P.a ^ (-s.sw) : Rˣ) : R) * P.value s

/-- Independence of the base. -/
def IndepAt (s : OCode) : Prop := s.M.Planar → ∀ b, s.Valid b → P.valueAt s b = P.value s

/-- Switch rule at every crossing. -/
def SwitchAt (s : OCode) : Prop := s.M.Planar → ∀ b, s.Valid b → ∀ c,
  P.valueAt s b =
    P.valueAt (s.switch c) (s.bswitch b c) + (s.sign c : ℤ) * P.z * P.value (s.smooth c)

/-- Base move: a start moves one pass forward. -/
def MoveAt (s : OCode) : Prop := s.M.Planar → ∀ b, s.Valid b → ∀ j (h : j < b.length),
  P.valueAt s b = P.valueAt s (b.set j (s.next b[j]))

/-- Swap of two adjacent components. -/
def SwapAt (s : OCode) : Prop := s.M.Planar → ∀ l₁ d e l₂, s.Valid (l₁ ++ d :: e :: l₂) →
  P.valueAt s (l₁ ++ d :: e :: l₂) = P.valueAt s (l₁ ++ e :: d :: l₂)

/-- Top arc replacement. -/
def TopPair (N N' : OCode) : Prop := N.M.Planar → N'.M.Planar → ∀ (A : N.Arc) (A' : N'.Arc),
  A.IsTop → A'.IsTop → N.ArcRel N' A A' → P.norm N = P.norm N'

/-- Bottom arc replacement. -/
def BotPair (N N' : OCode) : Prop := N.M.Planar → N'.M.Planar → ∀ (A : N.Arc) (A' : N'.Arc),
  A.IsBottom → A'.IsBottom → N.ArcRel N' A A' → P.norm N = P.norm N'

/-- A closed descending component over everything can be erased. -/
def ClosedTopAt (N : OCode) : Prop := N.M.Planar → ∀ U : N.Arc, U.IsTop → U.Closed →
  P.norm N = P.norm (N.erase U.cross)

/-- A closed descending component under everything can be erased. -/
def ClosedBotAt (N : OCode) : Prop := N.M.Planar → ∀ U : N.Arc, U.IsBottom → U.Closed →
  P.norm N = P.norm (N.erase U.cross)

/-- Induction hypothesis: everything holds below `n` crossings. -/
structure IH (n : ℕ) : Prop where
  indep : ∀ s : OCode, s.card < n → P.IndepAt s
  switch : ∀ s : OCode, s.card < n → P.SwitchAt s
  top : ∀ N N' : OCode, N.card < n → N'.card < n → P.TopPair N N'
  bot : ∀ N N' : OCode, N.card < n → N'.card < n → P.BotPair N N'
  ctop : ∀ N : OCode, N.card < n → P.ClosedTopAt N
  cbot : ∀ N : OCode, N.card < n → P.ClosedBotAt N

end Params

end Khovanov.Code
