import Canon.Skein.Diagram.Marked
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.VecNotation

namespace LinkDiagramCodeSanity

open LinkDiagramCode

/-- The code with crossings `Fin n` whose edges are given by an involution without fixed
points of the ends. -/
def ofInvolution (n : ℕ) (f : Fin n × ZMod 4 → Fin n × ZMod 4) (h1 : ∀ e, f (f e) = e)
    (h2 : ∀ e, f e ≠ e) (loops : ℕ) : LinkDiagramCode where
  X := Fin n
  pair := ⟨f, f, h1, h1⟩
  pair_invol := h1
  pair_ne := h2
  loops := loops

/-- The edges of the kink: the ends `0`–`1` and `2`–`3` of its crossing are joined. -/
def kinkFun (e : Fin 1 × ZMod 4) : Fin 1 × ZMod 4 := (e.1, 1 - e.2)

/-- An edge of the kink has two ends. -/
theorem kinkFun_kinkFun : ∀ e, kinkFun (kinkFun e) = e := by decide

/-- The ends of an edge of the kink are different. -/
theorem kinkFun_ne : ∀ e, kinkFun e ≠ e := by decide

/-- The one-crossing diagram of the unknot (the kink) whose A-smoothing is two loops. -/
def kink : LinkDiagramCode := ofInvolution 1 kinkFun kinkFun_kinkFun kinkFun_ne 0

/-- The edges of the mirror kink: the ends `1`–`2` and `3`–`0` are joined. -/
def kinkMirrorFun (e : Fin 1 × ZMod 4) : Fin 1 × ZMod 4 := (e.1, 3 - e.2)

/-- An edge of the mirror kink has two ends. -/
theorem kinkMirrorFun_kinkMirrorFun : ∀ e, kinkMirrorFun (kinkMirrorFun e) = e := by decide

/-- The ends of an edge of the mirror kink are different. -/
theorem kinkMirrorFun_ne : ∀ e, kinkMirrorFun e ≠ e := by decide

/-- The mirror of the kink: the same curve with the other strand over. -/
def kinkMirror : LinkDiagramCode :=
  ofInvolution 1 kinkMirrorFun kinkMirrorFun_kinkMirrorFun kinkMirrorFun_ne 0

/-- The edges of the code that is not planar: opposite ends of the one crossing are joined. -/
def acrossFun (e : Fin 1 × ZMod 4) : Fin 1 × ZMod 4 := (e.1, e.2 + 2)

/-- An edge of that code has two ends. -/
theorem acrossFun_acrossFun : ∀ e, acrossFun (acrossFun e) = e := by decide

/-- The ends of an edge of that code are different. -/
theorem acrossFun_ne : ∀ e, acrossFun e ≠ e := by decide

/-- The one-crossing code whose opposite ends are joined: a curve on the torus, not in the
plane. -/
def across : LinkDiagramCode := ofInvolution 1 acrossFun acrossFun_acrossFun acrossFun_ne 0

/-- The edges of the standard diagram of the Hopf link: the end `i` of one crossing is joined to
the end `3 - i` of the other. -/
def hopfFun (e : Fin 2 × ZMod 4) : Fin 2 × ZMod 4 := (e.1 + 1, 3 - e.2)

/-- An edge of the Hopf diagram has two ends. -/
theorem hopfFun_hopfFun : ∀ e, hopfFun (hopfFun e) = e := by decide

/-- The ends of an edge of the Hopf diagram are different. -/
theorem hopfFun_ne : ∀ e, hopfFun e ≠ e := by decide

/-- The standard diagram of the Hopf link: two round circles meeting in two crossings, each
circle over at one of them. -/
def hopf : LinkDiagramCode := ofInvolution 2 hopfFun hopfFun_hopfFun hopfFun_ne 0

/-- The edges of the three-crossing diagram of the left trefoil: the ends `0`, `1` of the crossing
`c` are joined to the ends `3`, `2` of the crossing `c + 1`. -/
def trefoilFun (e : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  if e.2 = 0 ∨ e.2 = 1 then (e.1 + 1, 3 - e.2) else (e.1 - 1, 3 - e.2)

/-- An edge of the trefoil diagram has two ends. -/
theorem trefoilFun_trefoilFun : ∀ e, trefoilFun (trefoilFun e) = e := by decide

/-- The ends of an edge of the trefoil diagram are different. -/
theorem trefoilFun_ne : ∀ e, trefoilFun e ≠ e := by decide

/-- The three-crossing diagram of the left trefoil (all three crossings negative). -/
def trefoil : LinkDiagramCode := ofInvolution 3 trefoilFun trefoilFun_trefoilFun trefoilFun_ne 0

/-- The empty diagram has no loop. -/
theorem empty_loops : LinkDiagramCode.empty.loops = 0 := rfl

/-- The empty diagram has no crossing. -/
theorem empty_card : Fintype.card LinkDiagramCode.empty.X = 0 := by decide

/-- The empty diagram is planar. -/
theorem empty_isPlanar : LinkDiagramCode.empty.IsPlanar := by decide

/-- The only state of the empty diagram leaves no loop. -/
theorem empty_stateLoops (s : LinkDiagramCode.empty.X → Bool) :
    LinkDiagramCode.empty.stateLoops s = 0 := by
  revert s
  decide

/-- The diagram of one loop: the empty diagram with a loop added has one loop. -/
theorem empty_addLoop_loops : LinkDiagramCode.empty.addLoop.loops = 1 := rfl

/-- The empty diagram with a loop added is the diagram of one loop. -/
theorem empty_addLoop_same : LinkDiagramCode.empty.addLoop.SameDiagram (ofLoops 1) := by decide

/-- REFUSAL. The empty diagram is not the diagram of one loop. -/
theorem empty_not_same_loop : ¬ LinkDiagramCode.empty.SameDiagram (ofLoops 1) := by decide

/-- Adding a loop adds one loop to every state. -/
theorem stateLoops_addLoop (D : LinkDiagramCode) (s : D.X → Bool) :
    D.addLoop.stateLoops s = D.stateLoops s + 1 := by
  show D.loops + 1 + classCount [fun e : D.X × ZMod 4 => D.pair e, D.stateMate s] =
    D.loops + classCount [fun e : D.X × ZMod 4 => D.pair e, D.stateMate s] + 1
  omega

/-- REFUSAL of a ⸤crossing⸥ with fewer than four ends: every crossing has exactly four ends. -/
theorem card_ends (D : LinkDiagramCode) :
    Fintype.card (D.X × ZMod 4) = 4 * Fintype.card D.X := by
  rw [Fintype.card_prod, ZMod.card, Nat.mul_comm]

/-- REFUSAL of an end that is joined to nothing: every end is joined to another end. -/
theorem pair_ne_self (D : LinkDiagramCode) (e : D.X × ZMod 4) : D.pair e ≠ e := D.pair_ne e

/-- Every code is a code of its own diagram. -/
theorem sameDiagram_refl (D : LinkDiagramCode) : D.SameDiagram D := by
  unfold LinkDiagramCode.SameDiagram
  refine ⟨rfl, Equiv.refl _, fun _ => false, fun e => ?_⟩
  simp [halfTurn]

/-- The kink is planar. -/
theorem kink_isPlanar : kink.IsPlanar := by decide

/-- The mirror kink is planar. -/
theorem kinkMirror_isPlanar : kinkMirror.IsPlanar := by decide

/-- The A-smoothing of the kink has two loops. -/
theorem kink_smoothing_a_loops : (kink.smoothing (0 : Fin 1) aSmoothing).loops = 2 := by decide

/-- The B-smoothing of the kink has one loop. -/
theorem kink_smoothing_b_loops : (kink.smoothing (0 : Fin 1) bSmoothing).loops = 1 := by decide

/-- A smoothing of the kink has no crossing: one crossing fewer. -/
theorem kink_smoothing_card (a : Bool) : Fintype.card (kink.smoothing (0 : Fin 1) a).X = 0 := by
  revert a
  decide

/-- The A-smoothing of the mirror kink has one loop: the loop through all four ends. -/
theorem kinkMirror_smoothing_a_loops : (kinkMirror.smoothing (0 : Fin 1) aSmoothing).loops = 1 := by
  decide

/-- The B-smoothing of the mirror kink has two loops. -/
theorem kinkMirror_smoothing_b_loops : (kinkMirror.smoothing (0 : Fin 1) bSmoothing).loops = 2 := by
  decide

/-- REFUSAL. The two smoothings of the kink are different diagrams. -/
theorem kink_smoothings_not_same :
    ¬ (kink.smoothing (0 : Fin 1) aSmoothing).SameDiagram
      (kink.smoothing (0 : Fin 1) bSmoothing) := by
  unfold LinkDiagramCode.SameDiagram
  intro h
  exact absurd h.1 (by decide)

/-- The state `A` of the kink has two loops (the kink whose bracket is `-A³` times a loop). -/
theorem kink_stateLoops_a : kink.stateLoops (fun _ => aSmoothing) = 2 := by decide

/-- The state `B` of the kink has one loop. -/
theorem kink_stateLoops_b : kink.stateLoops (fun _ => bSmoothing) = 1 := by decide

/-- The state `A` of the mirror kink has one loop. -/
theorem kinkMirror_stateLoops_a : kinkMirror.stateLoops (fun _ => aSmoothing) = 1 := by decide

/-- The state `B` of the mirror kink has two loops. -/
theorem kinkMirror_stateLoops_b : kinkMirror.stateLoops (fun _ => bSmoothing) = 2 := by decide

/-- REFUSAL. The kink and its mirror have different loop counts at the same state: the strand
that is over is felt by the count. -/
theorem kink_mirror_stateLoops_ne :
    kink.stateLoops (fun _ => aSmoothing) ≠ kinkMirror.stateLoops (fun _ => aSmoothing) := by
  decide

/-- REFUSAL. The kink and its mirror (the other strand over) are different diagrams. -/
theorem kink_not_same_mirror : ¬ kink.SameDiagram kinkMirror := by decide

/-- REFUSAL. The kink and the code with the same ends joined in another cyclic position are
different diagrams. -/
theorem kink_not_same_across : ¬ kink.SameDiagram across := by decide

/-- Smoothing the one crossing of the kink is smoothing all its crossings. -/
theorem kink_smoothAll_same (a : Bool) :
    (kink.smoothAll (fun _ => a)).SameDiagram (kink.smoothing (0 : Fin 1) a) := by
  revert a
  decide

/-- A smoothing closes at most two loops. -/
theorem closedAt_le_two (D : LinkDiagramCode) (x : D.X) (a : Bool) : D.closedAt x a ≤ 2 := by
  unfold LinkDiagramCode.closedAt
  split_ifs <;> omega

/-- A smoothing has one crossing fewer. -/
theorem smoothing_card (D : LinkDiagramCode) (x : D.X) (a : Bool) :
    Fintype.card (D.smoothing x a).X = Fintype.card D.X - 1 := by
  show Fintype.card {y : D.X // ¬ y = x} = Fintype.card D.X - 1
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- The Hopf diagram has two crossings. -/
theorem hopf_card : Fintype.card hopf.X = 2 := by decide

/-- The Hopf diagram is planar. -/
theorem hopf_isPlanar : hopf.IsPlanar := by
  decide +kernel

/-- The Hopf diagram is connected. -/
theorem hopf_componentCount : hopf.componentCount = 1 := by
  decide +kernel

/-- The four states of the Hopf diagram: two loops when both crossings are smoothed alike, one
loop otherwise (the bracket `-A⁴ - A⁻⁴`). -/
theorem hopf_stateLoops : hopf.stateLoops (![aSmoothing, aSmoothing] : Fin 2 → Bool) = 2 ∧
    hopf.stateLoops (![aSmoothing, bSmoothing] : Fin 2 → Bool) = 1 ∧
    hopf.stateLoops (![bSmoothing, aSmoothing] : Fin 2 → Bool) = 1 ∧
    hopf.stateLoops (![bSmoothing, bSmoothing] : Fin 2 → Bool) = 2 := by
  decide +kernel

/-- A smoothing of the Hopf diagram has one crossing. -/
theorem hopf_smoothing_card :
    Fintype.card (hopf.smoothing (0 : Fin 2) aSmoothing).X = 1 := by decide

/-- On the Hopf diagram: the loop count of a state of the A-smoothing at the crossing `0` is the
loop count of the state of the diagram. -/
theorem hopf_smoothing_stateLoops (b : Bool) :
    (hopf.smoothing (0 : Fin 2) aSmoothing).stateLoops (fun _ => b) =
      hopf.stateLoops (![aSmoothing, b] : Fin 2 → Bool) := by
  revert b
  decide +kernel

/-- The trefoil diagram is planar. -/
theorem trefoil_isPlanar : trefoil.IsPlanar := by
  decide +kernel

/-- The state `B, B, B` of the left trefoil has two loops (p. 406: `|s| = 2`, `p(s) = -3`). -/
theorem trefoil_stateLoops_bbb :
    trefoil.stateLoops (![bSmoothing, bSmoothing, bSmoothing] : Fin 3 → Bool) = 2 := by
  decide +kernel

/-- The state `A, B, B` of the left trefoil has one loop (p. 406: `|s| = 1`, `p(s) = -1`). -/
theorem trefoil_stateLoops_abb :
    trefoil.stateLoops (![aSmoothing, bSmoothing, bSmoothing] : Fin 3 → Bool) = 1 := by
  decide +kernel

/-- The state `B, A, B` of the left trefoil has one loop (p. 406: `|s| = 1`, `p(s) = -1`). -/
theorem trefoil_stateLoops_bab :
    trefoil.stateLoops (![bSmoothing, aSmoothing, bSmoothing] : Fin 3 → Bool) = 1 := by
  decide +kernel

/-- The state `B, B, A` of the left trefoil has one loop (p. 406: `|s| = 1`, `p(s) = -1`). -/
theorem trefoil_stateLoops_bba :
    trefoil.stateLoops (![bSmoothing, bSmoothing, aSmoothing] : Fin 3 → Bool) = 1 := by
  decide +kernel

/-- The state `A, A, B` of the left trefoil has two loops. -/
theorem trefoil_stateLoops_aab :
    trefoil.stateLoops (![aSmoothing, aSmoothing, bSmoothing] : Fin 3 → Bool) = 2 := by
  decide +kernel

/-- The state `A, B, A` of the left trefoil has two loops. -/
theorem trefoil_stateLoops_aba :
    trefoil.stateLoops (![aSmoothing, bSmoothing, aSmoothing] : Fin 3 → Bool) = 2 := by
  decide +kernel

/-- The state `B, A, A` of the left trefoil has two loops. -/
theorem trefoil_stateLoops_baa :
    trefoil.stateLoops (![bSmoothing, aSmoothing, aSmoothing] : Fin 3 → Bool) = 2 := by
  decide +kernel

/-- The state `A, A, A` of the left trefoil has three loops. -/
theorem trefoil_stateLoops_aaa :
    trefoil.stateLoops (![aSmoothing, aSmoothing, aSmoothing] : Fin 3 → Bool) = 3 := by
  decide +kernel

/-- On the trefoil: the loop count of the state `B, B` of the B-smoothing at the crossing `0` is
the loop count of the state `B, B, B`. -/
theorem trefoil_smoothing_stateLoops :
    (trefoil.smoothing (0 : Fin 3) bSmoothing).stateLoops (fun _ => bSmoothing) =
      trefoil.stateLoops (![bSmoothing, bSmoothing, bSmoothing] : Fin 3 → Bool) := by
  decide +kernel

/-- REFUSAL. The one-crossing code whose opposite ends are joined is not planar. -/
theorem across_not_isPlanar : ¬ across.IsPlanar := by decide

/-- The A-smoothing of that code has one loop, through all four ends. -/
theorem across_smoothing_a_loops : (across.smoothing (0 : Fin 1) aSmoothing).loops = 1 := by decide

/-- The place of an end of the one arrow of the Gauss diagram of a kink: tail first. -/
def kinkPosFun (p : Fin 1 × Bool) : Fin (2 * 1) :=
  ⟨(if p.2 then 1 else 0) % 2, Nat.mod_lt _ (by decide)⟩

/-- The end of the arrow at a place. -/
def kinkPosInv (q : Fin (2 * 1)) : Fin 1 × Bool := (0, decide (q.val = 1))

/-- `kinkPosInv` undoes `kinkPosFun`. -/
theorem kinkPosInv_kinkPosFun : ∀ p, kinkPosInv (kinkPosFun p) = p := by decide

/-- `kinkPosFun` undoes `kinkPosInv`. -/
theorem kinkPosFun_kinkPosInv : ∀ q, kinkPosFun (kinkPosInv q) = q := by decide

/-- The Gauss diagram with one arrow: its tail, then its head, along the circle. -/
def kinkPos : Fin 1 × Bool ≃ Fin (2 * 1) :=
  ⟨kinkPosFun, kinkPosInv, kinkPosInv_kinkPosFun, kinkPosFun_kinkPosInv⟩

/-- BRIDGE. The Gauss diagram with one positive arrow goes to the kink. -/
theorem ofGauss_kink : (ofGauss kinkPos (fun _ => 1)).SameDiagram kink := by
  unfold LinkDiagramCode.SameDiagram
  exact ⟨by decide, Equiv.refl _, fun _ => false, by decide⟩

/-- BRIDGE. The Gauss diagram with one negative arrow goes to the mirror kink. -/
theorem ofGauss_kinkMirror : (ofGauss kinkPos (fun _ => -1)).SameDiagram kinkMirror := by
  unfold LinkDiagramCode.SameDiagram
  exact ⟨by decide, Equiv.refl _, fun _ => false, by decide⟩

/-- The places of the ends of the arrows of the Gauss diagram of the trefoil: along the
circle, tail of arrow `0`, head of `1`, tail of `2`, head of `0`, tail of `1`, head of `2`. -/
def trefoilPosFun (p : Fin 3 × Bool) : Fin (2 * 3) :=
  ⟨(4 * p.1.val + (if p.2 then 3 else 0)) % 6, Nat.mod_lt _ (by decide)⟩

/-- The end of an arrow at a place. -/
def trefoilPosInv (q : Fin (2 * 3)) : Fin 3 × Bool :=
  (⟨q.val % 3, Nat.mod_lt _ (by decide)⟩, decide (q.val % 2 = 1))

/-- `trefoilPosInv` undoes `trefoilPosFun`. -/
theorem trefoilPosInv_trefoilPosFun : ∀ p, trefoilPosInv (trefoilPosFun p) = p := by decide

/-- `trefoilPosFun` undoes `trefoilPosInv`. -/
theorem trefoilPosFun_trefoilPosInv : ∀ q, trefoilPosFun (trefoilPosInv q) = q := by decide

/-- The places of the Gauss diagram of the left trefoil (p. 406): the arrows `1, 2, 3` are met in
the order `1, 2, 3, 1, 2, 3`, over and under alternately. -/
def trefoilPos : Fin 3 × Bool ≃ Fin (2 * 3) :=
  ⟨trefoilPosFun, trefoilPosInv, trefoilPosInv_trefoilPosFun, trefoilPosFun_trefoilPosInv⟩

/-- The signs of the Gauss diagram of the left trefoil (p. 406: `w(G) = -3`). -/
def trefoilSign : Fin 3 → ℤˣ := fun _ => -1

/-- BRIDGE. The Gauss diagram of the left trefoil goes to the trefoil diagram. -/
theorem ofGauss_trefoil : (ofGauss trefoilPos trefoilSign).SameDiagram trefoil := by
  unfold LinkDiagramCode.SameDiagram
  exact ⟨by decide, Equiv.refl _, fun _ => false, by decide +kernel⟩

/-- The places of the ends of the two arrows of the Gauss diagram that is not realizable
(p. 34): the two tails, then the two heads. -/
def crossedPosFun (p : Fin 2 × Bool) : Fin (2 * 2) :=
  ⟨(p.1.val + (if p.2 then 2 else 0)) % 4, Nat.mod_lt _ (by decide)⟩

/-- The end of an arrow at a place. -/
def crossedPosInv (q : Fin (2 * 2)) : Fin 2 × Bool :=
  (⟨q.val % 2, Nat.mod_lt _ (by decide)⟩, decide (2 ≤ q.val))

/-- `crossedPosInv` undoes `crossedPosFun`. -/
theorem crossedPosInv_crossedPosFun : ∀ p, crossedPosInv (crossedPosFun p) = p := by decide

/-- `crossedPosFun` undoes `crossedPosInv`. -/
theorem crossedPosFun_crossedPosInv : ∀ q, crossedPosFun (crossedPosInv q) = q := by decide

/-- The Gauss diagram of two arrows that cross (p. 34, ⸤the simplest example⸥). -/
def crossedPos : Fin 2 × Bool ≃ Fin (2 * 2) :=
  ⟨crossedPosFun, crossedPosInv, crossedPosInv_crossedPosFun, crossedPosFun_crossedPosInv⟩

/-- REFUSAL. The code of the Gauss diagram of two crossing arrows, both positive, is not planar
(the page prints no signs). -/
theorem crossed_not_isPlanar : ¬ (ofGauss crossedPos (fun _ => 1)).IsPlanar := by
  decide +kernel

/-- REFUSAL. The same with one positive and one negative arrow. -/
theorem crossed_not_isPlanar' :
    ¬ (ofGauss crossedPos (fun i => if i = 0 then 1 else -1)).IsPlanar := by
  decide +kernel

/-- The Gauss diagram without arrows (the round circle) goes to the diagram of one loop. -/
theorem ofGauss_noArrow (pos : Fin 0 × Bool ≃ Fin (2 * 0)) (sign : Fin 0 → ℤˣ) :
    (ofGauss pos sign).loops = 1 := rfl

/-- The elements of one step of the closure. -/
theorem mem_spread {α : Type} [DecidableEq α] (fs : List (α → α)) (S : Finset α) (b : α) :
    b ∈ spread fs S ↔ b ∈ S ∨ ∃ f ∈ fs, ∃ a ∈ S, f a = b := by
  have gen : ∀ (l : List (α → α)) (T : Finset α),
      b ∈ l.foldl (fun T f => T ∪ S.image f) T ↔ b ∈ T ∨ ∃ f ∈ l, ∃ a ∈ S, f a = b := by
    intro l
    induction l with
    | nil =>
      intro T
      simp
    | cons g l ih =>
      intro T
      rw [List.foldl_cons, ih]
      constructor
      · rintro (h | ⟨f, hf, a, ha, hfa⟩)
        · rcases Finset.mem_union.1 h with h | h
          · exact Or.inl h
          · obtain ⟨a, ha, hga⟩ := Finset.mem_image.1 h
            exact Or.inr ⟨g, List.mem_cons.2 (Or.inl rfl), a, ha, hga⟩
        · exact Or.inr ⟨f, List.mem_cons.2 (Or.inr hf), a, ha, hfa⟩
      · rintro (h | ⟨f, hf, a, ha, hfa⟩)
        · exact Or.inl (Finset.mem_union.2 (Or.inl h))
        · rcases List.mem_cons.1 hf with hfg | hfl
          · rw [hfg] at hfa
            exact Or.inl (Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨a, ha, hfa⟩)))
          · exact Or.inr ⟨f, hfl, a, ha, hfa⟩
  exact gen fs S

/-- A set lies in its closure step. -/
theorem subset_spread {α : Type} [DecidableEq α] (fs : List (α → α)) (S : Finset α) :
    S ⊆ spread fs S := fun b hb => (mem_spread fs S b).2 (Or.inl hb)

/-- A map of finite sets that only adds elements, iterated `n` times, has added at least
`n` elements or has stopped. -/
theorem iterate_card_or_fixed {α : Type} (g : Finset α → Finset α) (hg : ∀ S, S ⊆ g S)
    (S : Finset α) (n : ℕ) : n + S.card ≤ (g^[n] S).card ∨ g (g^[n] S) = g^[n] S := by
  induction n with
  | zero =>
    left
    show 0 + S.card ≤ S.card
    omega
  | succ n ih =>
    have hs : g^[n + 1] S = g (g^[n] S) := Function.iterate_succ_apply' g n S
    rw [hs]
    rcases ih with ih | ih
    · by_cases hfix : g (g^[n] S) = g^[n] S
      · right
        rw [hfix, hfix]
      · left
        have hlt : (g^[n] S).card < (g (g^[n] S)).card :=
          Finset.card_lt_card ((hg _).ssubset_of_ne (fun h => hfix h.symm))
        omega
    · right
      rw [ih, ih]

/-- A set lies in its iterated closure. -/
theorem subset_iterate {α : Type} (g : Finset α → Finset α) (hg : ∀ S, S ⊆ g S) (S : Finset α)
    (n : ℕ) : S ⊆ g^[n] S := by
  induction n with
  | zero => exact Finset.Subset.refl S
  | succ n ih =>
    have hs : g^[n + 1] S = g (g^[n] S) := Function.iterate_succ_apply' g n S
    rw [hs]
    exact ih.trans (hg _)

/-- The computed class is closed under one more step. -/
theorem spread_classOf {α : Type} [Fintype α] [DecidableEq α] (fs : List (α → α)) (a : α) :
    spread fs (classOf fs a) = classOf fs a := by
  rcases iterate_card_or_fixed (spread fs) (subset_spread fs) {a} (Fintype.card α) with h | h
  · exfalso
    have h2 : ((spread fs)^[Fintype.card α] {a}).card ≤ Fintype.card α := Finset.card_le_univ _
    have h3 : ({a} : Finset α).card = 1 := Finset.card_singleton a
    omega
  · exact h

/-- What the iterated closure holds is reached from `a` by the maps. -/
theorem reach_of_mem_iterate {α : Type} [DecidableEq α] (fs : List (α → α)) (a : α) (n : ℕ) :
    ∀ b : α, b ∈ (spread fs)^[n] {a} →
      Relation.ReflTransGen (fun c d : α => ∃ f ∈ fs, f c = d) a b := by
  induction n with
  | zero =>
    intro b hb
    have hba : b = a := Finset.mem_singleton.1 hb
    subst hba
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro b hb
    have hs : (spread fs)^[n + 1] {a} = spread fs ((spread fs)^[n] {a}) :=
      Function.iterate_succ_apply' (spread fs) n {a}
    rw [hs] at hb
    rcases (mem_spread fs _ b).1 hb with h | ⟨f, hf, c, hc, hfc⟩
    · exact ih b h
    · subst hfc
      exact Relation.ReflTransGen.tail (ih c hc) ⟨f, hf, rfl⟩

/-- The computed class of `a` is the set of the elements reached from `a` by the maps. -/
theorem mem_classOf_iff {α : Type} [Fintype α] [DecidableEq α] (fs : List (α → α)) (a b : α) :
    b ∈ classOf fs a ↔ Relation.ReflTransGen (fun c d : α => ∃ f ∈ fs, f c = d) a b := by
  constructor
  · exact reach_of_mem_iterate fs a (Fintype.card α) b
  · intro h
    induction h with
    | refl =>
      exact subset_iterate (spread fs) (subset_spread fs) {a} (Fintype.card α)
        (Finset.mem_singleton_self a)
    | tail _ hcd ih =>
      obtain ⟨f, hf, hfc⟩ := hcd
      rw [← spread_classOf fs a]
      exact (mem_spread fs _ _).2 (Or.inr ⟨f, hf, _, ih, hfc⟩)

/-- For an injective map `f` of the list, `a` is in the computed class of `f a`. -/
theorem mem_classOf_apply {α : Type} [Fintype α] [DecidableEq α] (fs : List (α → α))
    (f : α → α) (hf : f ∈ fs) (hinj : Function.Injective f) (a : α) : a ∈ classOf fs (f a) := by
  have hsub : (classOf fs (f a)).image f ⊆ classOf fs (f a) := by
    intro b hb
    obtain ⟨c, hc, hcb⟩ := Finset.mem_image.1 hb
    rw [← spread_classOf fs (f a)]
    exact (mem_spread fs _ _).2 (Or.inr ⟨f, hf, c, hc, hcb⟩)
  have hcard : (classOf fs (f a)).card ≤ ((classOf fs (f a)).image f).card :=
    le_of_eq (Finset.card_image_of_injective _ hinj).symm
  have heq : (classOf fs (f a)).image f = classOf fs (f a) :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : f a ∈ (classOf fs (f a)).image f := by
    rw [heq]
    exact (mem_classOf_iff fs (f a) (f a)).2 Relation.ReflTransGen.refl
  obtain ⟨c, hc, hca⟩ := Finset.mem_image.1 hmem
  have hca' : c = a := hinj hca
  rw [hca'] at hc
  exact hc

/-- An injective map of the list does not change the computed class. -/
theorem classOf_apply {α : Type} [Fintype α] [DecidableEq α] (fs : List (α → α))
    (f : α → α) (hf : f ∈ fs) (hinj : Function.Injective f) (a : α) :
    classOf fs (f a) = classOf fs a := by
  ext b
  constructor
  · intro h
    exact (mem_classOf_iff fs a b).2
      (Relation.ReflTransGen.head ⟨f, hf, rfl⟩ ((mem_classOf_iff fs (f a) b).1 h))
  · intro h
    exact (mem_classOf_iff fs (f a) b).2
      (Relation.ReflTransGen.trans
        ((mem_classOf_iff fs (f a) a).1 (mem_classOf_apply fs f hf hinj a))
        ((mem_classOf_iff fs a b).1 h))

/-- Elements joined by a relation have the same class in its quotient. -/
theorem quot_mk_eq_of_reach {α : Type} (r : α → α → Prop) {a b : α}
    (h : Relation.ReflTransGen r a b) : Quot.mk r a = Quot.mk r b := by
  induction h with
  | refl => rfl
  | tail _ hcd ih => exact ih.trans (Quot.sound hcd)

/-- For injective maps, an element reached from `a` has the computed class of `a`. -/
theorem classOf_eq_of_reach {α : Type} [Fintype α] [DecidableEq α] (fs : List (α → α))
    (hfs : ∀ f ∈ fs, Function.Injective f) {a b : α}
    (h : Relation.ReflTransGen (fun c d : α => ∃ f ∈ fs, f c = d) a b) :
    classOf fs a = classOf fs b := by
  induction h with
  | refl => rfl
  | tail _ hcd ih =>
    obtain ⟨f, hf, hfc⟩ := hcd
    subst hfc
    exact ih.trans (classOf_apply fs f hf (hfs f hf) _).symm

/-- For injective maps, two elements have the same computed class exactly when one is
reached from the other. -/
theorem classOf_eq_iff {α : Type} [Fintype α] [DecidableEq α] (fs : List (α → α))
    (hfs : ∀ f ∈ fs, Function.Injective f) (a b : α) :
    classOf fs a = classOf fs b ↔
      Relation.ReflTransGen (fun c d : α => ∃ f ∈ fs, f c = d) a b := by
  constructor
  · intro h
    apply (mem_classOf_iff fs a b).1
    rw [h]
    exact (mem_classOf_iff fs b b).2 Relation.ReflTransGen.refl
  · intro h
    exact classOf_eq_of_reach fs hfs h

/-- The number of elements of the subtype of a finite set. -/
theorem card_subtype_mem {β : Type} (T : Finset β) : Nat.card {s : β // s ∈ T} = T.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- A quotient has as many elements as a map has values, when the map is constant on the
relation and separates the classes. -/
theorem card_quot_eq_card_image {α β : Type} [Fintype α] [DecidableEq β] (r : α → α → Prop)
    (F : α → β) (hF : ∀ a b, r a b → F a = F b)
    (h : ∀ a b, F a = F b → Quot.mk r a = Quot.mk r b) :
    Nat.card (Quot r) = (Finset.univ.image F).card := by
  have hmem : ∀ q : Quot r, Quot.lift F hF q ∈ Finset.univ.image F := by
    intro q
    obtain ⟨a, rfl⟩ := Quot.exists_rep q
    exact Finset.mem_image_of_mem F (Finset.mem_univ a)
  have hinj : Function.Injective (fun q : Quot r =>
      (⟨Quot.lift F hF q, hmem q⟩ : {s : β // s ∈ Finset.univ.image F})) := by
    intro q q' hq
    obtain ⟨a, rfl⟩ := Quot.exists_rep q
    obtain ⟨b, rfl⟩ := Quot.exists_rep q'
    exact h a b (congrArg Subtype.val hq)
  have hsurj : Function.Surjective (fun q : Quot r =>
      (⟨Quot.lift F hF q, hmem q⟩ : {s : β // s ∈ Finset.univ.image F})) := by
    rintro ⟨t, ht⟩
    obtain ⟨a, -, hat⟩ := Finset.mem_image.1 ht
    exact ⟨Quot.mk r a, Subtype.ext hat⟩
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)).trans (card_subtype_mem _)

/-- Two maps on a finite type with the same fibres have equally many values. -/
theorem card_image_eq_of_fibres {α β γ : Type} [Fintype α] [DecidableEq β] [DecidableEq γ]
    (F : α → β) (G : α → γ) (h : ∀ a b : α, F a = F b ↔ G a = G b) :
    (Finset.univ.image F).card = (Finset.univ.image G).card :=
  (card_quot_eq_card_image (fun a b : α => F a = F b) F (fun _ _ hab => hab)
    (fun _ _ hab => Quot.sound hab)).symm.trans
  (card_quot_eq_card_image (fun a b : α => F a = F b) G (fun a b hab => (h a b).1 hab)
    (fun a b hab => Quot.sound ((h a b).2 hab)))

/-- A property kept by the maps holds at everything they reach. -/
theorem reach_invariant {α : Type} (fs : List (α → α)) (Q : α → Prop)
    (hQ : ∀ g ∈ fs, ∀ u : α, Q u → Q (g u)) {u v : α}
    (h : Relation.ReflTransGen (fun c d : α => ∃ f ∈ fs, f c = d) u v) (hu : Q u) : Q v := by
  induction h with
  | refl => exact hu
  | tail _ hcd ih =>
    obtain ⟨g, hg, hgc⟩ := hcd
    subst hgc
    exact hQ g hg _ ih

/-- The number of elements of a union of two disjoint finite sets. -/
theorem card_union_disj {γ : Type} [DecidableEq γ] (A B : Finset γ) (h : Disjoint A B) :
    (A ∪ B).card = A.card + B.card := by
  have h2 := Finset.card_union_add_card_inter A B
  rw [Finset.disjoint_iff_inter_eq_empty.1 h, Finset.card_empty] at h2
  omega

/-- A finite set whose only element is `A` has one element. -/
theorem card_eq_one_of {γ : Type} (S : Finset γ) (A : γ) (h : ∀ T, T ∈ S ↔ T = A) :
    S.card = 1 := by
  have hS : S = {A} := Finset.ext (fun T => (h T).trans Finset.mem_singleton.symm)
  rw [hS]
  exact Finset.card_singleton A

/-- A finite set without elements has no element. -/
theorem card_eq_zero_of {γ : Type} (S : Finset γ) (h : ∀ T, T ∉ S) : S.card = 0 :=
  Finset.card_eq_zero.2 (Finset.subset_empty.1 (fun T hT => absurd hT (h T)))

/-- A finite set whose elements are `A` and `B`, different, has two elements. -/
theorem card_eq_two_of {γ : Type} [DecidableEq γ] (S : Finset γ) (A B : γ)
    (h : ∀ T, T ∈ S ↔ T = A ∨ T = B) (hAB : A ≠ B) : S.card = 2 := by
  have hS : S = {A, B} := Finset.ext (fun T => (h T).trans
    (Finset.mem_insert.trans (or_congr Iff.rfl Finset.mem_singleton)).symm)
  rw [hS]
  exact Finset.card_pair hAB

/-- The count of classes of a system of injective maps that contains a copy of a second
system, when the classes that meet the copy are the classes of the second system: the count of the
second system and the number of the classes that do not meet the copy. -/
theorem classCount_split {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (fs : List (α → α)) (gs : List (β → β)) (hfs : ∀ f ∈ fs, Function.Injective f)
    (hgs : ∀ g ∈ gs, Function.Injective g) (ι : β → α) (P : α → Prop) [DecidablePred P]
    (h1 : ∀ u v : β, Relation.ReflTransGen (fun c d : β => ∃ g ∈ gs, g c = d) u v →
      Relation.ReflTransGen (fun c d : α => ∃ f ∈ fs, f c = d) (ι u) (ι v))
    (h2 : ∀ u v : β, Relation.ReflTransGen (fun c d : α => ∃ f ∈ fs, f c = d) (ι u) (ι v) →
      Relation.ReflTransGen (fun c d : β => ∃ g ∈ gs, g c = d) u v)
    (h3 : ∀ e : α, ¬ P e →
      ∃ u : β, Relation.ReflTransGen (fun c d : α => ∃ f ∈ fs, f c = d) e (ι u))
    (h4 : ∀ (e : α) (u : β), P e →
      ¬ Relation.ReflTransGen (fun c d : α => ∃ f ∈ fs, f c = d) (ι u) e) :
    classCount fs = classCount gs + ((Finset.univ.filter P).image (classOf fs)).card := by
  have hunion : Finset.univ.image (classOf fs) =
      Finset.univ.image (fun u : β => classOf fs (ι u)) ∪
        (Finset.univ.filter P).image (classOf fs) := by
    ext T
    constructor
    · intro hT
      obtain ⟨e, -, heT⟩ := Finset.mem_image.1 hT
      by_cases hP : P e
      · exact Finset.mem_union.2 (Or.inr (Finset.mem_image.2
          ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, hP⟩, heT⟩))
      · obtain ⟨u, hu⟩ := h3 e hP
        exact Finset.mem_union.2 (Or.inl (Finset.mem_image.2
          ⟨u, Finset.mem_univ u, (classOf_eq_of_reach fs hfs hu).symm.trans heT⟩))
    · intro hT
      rcases Finset.mem_union.1 hT with hT | hT
      · obtain ⟨u, -, huT⟩ := Finset.mem_image.1 hT
        exact Finset.mem_image.2 ⟨ι u, Finset.mem_univ _, huT⟩
      · obtain ⟨e, -, heT⟩ := Finset.mem_image.1 hT
        exact Finset.mem_image.2 ⟨e, Finset.mem_univ _, heT⟩
  have hdisj : Disjoint (Finset.univ.image (fun u : β => classOf fs (ι u)))
      ((Finset.univ.filter P).image (classOf fs)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨u, -, huT⟩ := Finset.mem_image.1 hT1
    obtain ⟨e, he, heT⟩ := Finset.mem_image.1 hT2
    have hP : P e := (Finset.mem_filter.1 he).2
    have huT' : classOf fs (ι u) = T := huT
    exact h4 e u hP ((classOf_eq_iff fs hfs (ι u) e).1 (huT'.trans heT.symm))
  have hker : (Finset.univ.image (fun u : β => classOf fs (ι u))).card =
      (Finset.univ.image (classOf gs)).card :=
    card_image_eq_of_fibres (fun u : β => classOf fs (ι u)) (classOf gs) (fun u v =>
      ((classOf_eq_iff fs hfs (ι u) (ι v)).trans ⟨h2 u v, h1 u v⟩).trans
        (classOf_eq_iff gs hgs u v).symm)
  have hcard := card_union_disj _ _ hdisj
  show (Finset.univ.image (classOf fs)).card =
    (Finset.univ.image (classOf gs)).card + ((Finset.univ.filter P).image (classOf fs)).card
  rw [hunion, hcard, hker]

/-- Two half turns are no turn. -/
theorem halfTurn_add_self : ∀ b : Bool, halfTurn b + halfTurn b = 0 := by decide

/-- The half turns of two flags add to the half turn of their difference. -/
theorem halfTurn_bne : ∀ b c : Bool, halfTurn (b != c) = halfTurn b + halfTurn c := by decide

/-- The two maps of the ends of a code at a state: the edges and the smoothings. It is a
helper of this file and names no notion of the module. -/
abbrev stateMaps (D : LinkDiagramCode) (s : D.X → Bool) : List (D.X × ZMod 4 → D.X × ZMod 4) :=
  [fun e : D.X × ZMod 4 => D.pair e, D.stateMate s]

/-- `b` is reached from `a` by the maps of a list. It is a helper of this file and names
no notion of the module. -/
abbrev Joined {α : Type} (fs : List (α → α)) (a b : α) : Prop :=
  Relation.ReflTransGen (fun c d : α => ∃ f ∈ fs, f c = d) a b

/-- The two maps of the ends of the smoothing `a` at `x`, at the state that a state of the
code gives at the crossings other than `x`. It is a helper of this file and names no notion of the
module. -/
abbrev smoothedMaps (D : LinkDiagramCode) (x : D.X) (a : Bool) (s : D.X → Bool) :
    List ((D.smoothing x a).X × ZMod 4 → (D.smoothing x a).X × ZMod 4) :=
  stateMaps (D.smoothing x a) (fun y : {y : D.X // y ≠ x} => s y.1)

/-- Every end of a crossing is `0`, its smoothing partner, `2` or its smoothing partner. -/
theorem end_cases : ∀ (a : Bool) (i : ZMod 4),
    i = 0 ∨ i = partner a 0 ∨ i = 2 ∨ i = partner a 2 := by decide

/-- These four ends are different. -/
theorem ends_ne : ∀ a : Bool, (0 : ZMod 4) ≠ partner a 0 ∧ (0 : ZMod 4) ≠ 2 ∧
    (0 : ZMod 4) ≠ partner a 2 ∧ partner a 0 ≠ 2 ∧ partner a 0 ≠ partner a 2 ∧
    (2 : ZMod 4) ≠ partner a 2 := by decide

/-- An end at `x` is one of the four ends at `x`. -/
theorem end_at_cases (D : LinkDiagramCode) (x : D.X) (a : Bool) (u : D.X × ZMod 4) (hu : u.1 = x) :
    u = (x, 0) ∨ u = (x, partner a 0) ∨ u = (x, 2) ∨ u = (x, partner a 2) := by
  rcases end_cases a u.2 with h | h | h | h
  · exact Or.inl (Prod.ext hu h)
  · exact Or.inr (Or.inl (Prod.ext hu h))
  · exact Or.inr (Or.inr (Or.inl (Prod.ext hu h)))
  · exact Or.inr (Or.inr (Or.inr (Prod.ext hu h)))

/-- The state joins an end at `x` to its smoothing partner. -/
theorem stateMate_at (D : LinkDiagramCode) (x : D.X) (a : Bool) (s : D.X → Bool) (hs : s x = a)
    (e : D.X × ZMod 4) (he : e.1 = x) : D.stateMate s e = (x, partner a e.2) := by
  show (e.1, partner (s e.1) e.2) = (x, partner a e.2)
  rw [he, hs]

/-- The smoothing of a state joins the ends in pairs. -/
theorem stateMate_stateMate (D : LinkDiagramCode) (s : D.X → Bool) (e : D.X × ZMod 4) :
    D.stateMate s (D.stateMate s e) = e :=
  Prod.ext rfl (partner_partner (s e.1) e.2)

/-- The edges and the smoothing of a state are injective maps of the ends. -/
theorem maps_injective (D : LinkDiagramCode) (s : D.X → Bool) :
    ∀ g ∈ (stateMaps D s), Function.Injective g := by
  intro g hg
  rcases List.mem_cons.1 hg with h1 | h2
  · subst h1
    exact D.pair.injective
  · have h3 := List.mem_singleton.1 h2
    subst h3
    intro u v huv
    have h4 := congrArg (D.stateMate s) huv
    rw [stateMate_stateMate, stateMate_stateMate] at h4
    exact h4

/-- The step through `x` from the partner of an end at `x` follows the edge at that
end. -/
theorem hop_partner (D : LinkDiagramCode) (x : D.X) (a : Bool) (e : D.X × ZMod 4) (he : e.1 = x) :
    D.hop x a (x, partner a e.2) = D.pair e := by
  have h1 : (x, partner a (partner a e.2)) = e := Prod.ext he.symm (partner_partner a e.2)
  exact congrArg (fun z => D.pair z) h1

/-- An end from which the walk through `x` does not leave is an end at `x`. -/
theorem fst_of_inside (D : LinkDiagramCode) (x : D.X) (a : Bool) (u : D.X × ZMod 4)
    (h : (D.leave x a u).1 = x) : u.1 = x := by
  by_contra hne
  rw [D.leave_of_ne x a hne] at h
  exact hne h

/-- From such an end the first step through `x` stays at `x`. -/
theorem hop_fst_of_inside (D : LinkDiagramCode) (x : D.X) (a : Bool) (u : D.X × ZMod 4)
    (hu : u.1 = x) (h : (D.leave x a u).1 = x) : (D.hop x a u).1 = x := by
  by_contra h2
  rw [D.leave_of_hop_ne x a hu h2] at h
  exact h2 h

/-- The walk through `x` does not leave from an end at `x` to which the step through `x`
returns. -/
theorem inside_of_hop_self (D : LinkDiagramCode) (x : D.X) (a : Bool) (u : D.X × ZMod 4)
    (hu : u.1 = x) (h : D.hop x a u = u) : (D.leave x a u).1 = x := by
  have h2 : (D.hop x a u).1 = x := (congrArg Prod.fst h).trans hu
  have l : D.leave x a u = D.hop x a (D.hop x a u) := D.leave_of_hop_eq x a hu h2
  rw [h, h] at l
  exact (congrArg Prod.fst l).trans hu

/-- At an end `e` at `x` whose partner is left by the walk through `x`, the walk from `e`
stops at the other end of the smoothed edge. -/
theorem leave_eq_smoothNext_leave (D : LinkDiagramCode) (x : D.X) (a : Bool) (e : D.X × ZMod 4)
    (he : e.1 = x) (ho : (D.leave x a (x, partner a e.2)).1 ≠ x) :
    D.leave x a e = D.smoothNext x a (D.leave x a (x, partner a e.2)) := by
  have hm : D.hop x a (x, partner a e.2) = D.pair e := hop_partner D x a e he
  by_cases hB : (D.pair e).1 = x
  · have h2 : (D.hop x a (x, partner a e.2)).1 = x := (congrArg Prod.fst hm).trans hB
    have l1 : D.leave x a (x, partner a e.2) = D.hop x a (D.hop x a (x, partner a e.2)) :=
      D.leave_of_hop_eq x a (b := (x, partner a e.2)) rfl h2
    rw [hm] at l1
    rw [l1] at ho
    rw [l1]
    have pg : D.pair (D.hop x a (D.pair e)) = (x, partner a (D.pair e).2) :=
      D.pair_hop x a (D.pair e)
    have hg : D.hop x a (x, partner a (D.pair e).2) = e :=
      (hop_partner D x a (D.pair e) hB).trans (D.pair_invol e)
    have hg1 : (D.hop x a (x, partner a (D.pair e).2)).1 = x := (congrArg Prod.fst hg).trans he
    have l2 : D.leave x a (x, partner a (D.pair e).2) =
        D.hop x a (D.hop x a (x, partner a (D.pair e).2)) :=
      D.leave_of_hop_eq x a (b := (x, partner a (D.pair e).2)) rfl hg1
    rw [hg] at l2
    have sn : D.smoothNext x a (D.hop x a (D.pair e)) = D.hop x a e :=
      (congrArg (fun z => D.leave x a z) pg).trans l2
    have hne : (D.hop x a e).1 ≠ x := by
      rw [← sn]
      exact D.smoothNext_fst_ne x a _ ho
    rw [sn]
    exact D.leave_of_hop_ne x a he hne
  · have h2 : (D.hop x a (x, partner a e.2)).1 ≠ x := by
      rw [hm]
      exact hB
    have l1 : D.leave x a (x, partner a e.2) = D.hop x a (x, partner a e.2) :=
      D.leave_of_hop_ne x a (b := (x, partner a e.2)) rfl h2
    rw [hm] at l1
    rw [l1]
    exact (congrArg (fun z => D.leave x a z) (D.pair_invol e)).symm

/-- A quantity that the edges of the smoothed diagram do not change and that is constant
on the ends at `x`, read where the walk through `x` stops, is the same at an end at `x` and at
its partner. -/
theorem leave_partner (D : LinkDiagramCode) (x : D.X) (a : Bool) {β : Type} (k : D.X × ZMod 4 → β)
    (k1 : ∀ u : D.X × ZMod 4, u.1 ≠ x → k (D.smoothNext x a u) = k u)
    (k2 : ∀ u v : D.X × ZMod 4, u.1 = x → v.1 = x → k u = k v)
    (e : D.X × ZMod 4) (he : e.1 = x) :
    k (D.leave x a (x, partner a e.2)) = k (D.leave x a e) := by
  by_cases ho : (D.leave x a (x, partner a e.2)).1 = x
  · have hee : (x, partner a (partner a e.2)) = e := Prod.ext he.symm (partner_partner a e.2)
    have hi : (D.leave x a e).1 = x := by
      by_contra hne
      have hne' : (D.leave x a (x, partner a (partner a e.2))).1 ≠ x := by
        rw [hee]
        exact hne
      have h3 : D.leave x a (x, partner a e.2) =
          D.smoothNext x a (D.leave x a (x, partner a (partner a e.2))) :=
        leave_eq_smoothNext_leave D x a (x, partner a e.2) rfl hne'
      have h4 : (D.smoothNext x a (D.leave x a (x, partner a (partner a e.2)))).1 ≠ x :=
        D.smoothNext_fst_ne x a _ hne'
      rw [← h3] at h4
      exact h4 ho
    exact k2 _ _ ho hi
  · exact ((congrArg k (leave_eq_smoothNext_leave D x a e he ho)).trans (k1 _ ho)).symm

/-- A quantity that the edges and the smoothings of the smoothed diagram do not change,
constant on the ends at `x` and different there from its values elsewhere, read where the walk
through `x` stops, is not changed by an edge or by a smoothing of the diagram. -/
theorem leave_invariant (D : LinkDiagramCode) (x : D.X) (a : Bool) (s : D.X → Bool)
    (hs : s x = a) {β : Type} (k : D.X × ZMod 4 → β)
    (k1 : ∀ u : D.X × ZMod 4, u.1 ≠ x → k (D.smoothNext x a u) = k u)
    (k2 : ∀ u v : D.X × ZMod 4, u.1 = x → v.1 = x → k u = k v)
    (k3 : ∀ u v : D.X × ZMod 4, u.1 = x → v.1 ≠ x → k u ≠ k v)
    (k4 : ∀ u : D.X × ZMod 4, u.1 ≠ x → k (D.stateMate s u) = k u) (e : D.X × ZMod 4) :
    k (D.leave x a (D.pair e)) = k (D.leave x a e) ∧
      k (D.leave x a (D.stateMate s e)) = k (D.leave x a e) := by
  have hv : ∀ u : D.X × ZMod 4, u.1 = x →
      k (D.leave x a (x, partner a u.2)) = k (D.leave x a u) :=
    fun u hu => leave_partner D x a k k1 k2 u hu
  constructor
  · by_cases he : e.1 = x
    · by_cases hc : (D.pair e).1 = x
      · have a1 : D.hop x a (x, partner a (D.pair e).2) = e :=
          (hop_partner D x a (D.pair e) hc).trans (D.pair_invol e)
        have a2 : D.leave x a (x, partner a (D.pair e).2) = D.hop x a e := by
          have l := D.leave_of_hop_eq x a (b := (x, partner a (D.pair e).2)) rfl
            ((congrArg Prod.fst a1).trans he)
          rw [a1] at l
          exact l
        have b1 : D.hop x a (x, partner a e.2) = D.pair e := hop_partner D x a e he
        have b2 : D.leave x a (x, partner a e.2) = D.hop x a (D.pair e) := by
          have l := D.leave_of_hop_eq x a (b := (x, partner a e.2)) rfl
            ((congrArg Prod.fst b1).trans hc)
          rw [b1] at l
          exact l
        have c1 : k (D.hop x a e) = k (D.leave x a (D.pair e)) :=
          (congrArg k a2).symm.trans (hv (D.pair e) hc)
        have c2 : k (D.hop x a (D.pair e)) = k (D.leave x a e) :=
          (congrArg k b2).symm.trans (hv e he)
        by_cases h1 : (D.hop x a e).1 = x
        · by_cases h2 : (D.hop x a (D.pair e)).1 = x
          · exact c1.symm.trans ((k2 _ _ h1 h2).trans c2)
          · have l : D.leave x a (D.pair e) = D.hop x a (D.pair e) :=
              D.leave_of_hop_ne x a hc h2
            exact absurd (c1.trans (congrArg k l)) (k3 _ _ h1 h2)
        · have l : D.leave x a e = D.hop x a e := D.leave_of_hop_ne x a he h1
          exact c1.symm.trans (congrArg k l).symm
      · have l1 : D.leave x a (D.pair e) = D.pair e := D.leave_of_ne x a hc
        have l2 : D.smoothNext x a (D.pair e) = D.leave x a e :=
          congrArg (fun z => D.leave x a z) (D.pair_invol e)
        exact (congrArg k l1).trans ((k1 _ hc).symm.trans (congrArg k l2))
    · have l1 : D.leave x a e = e := D.leave_of_ne x a he
      exact (k1 e he).trans (congrArg k l1).symm
  · by_cases he : e.1 = x
    · exact (congrArg (fun z => k (D.leave x a z)) (stateMate_at D x a s hs e he)).trans (hv e he)
    · have hm : (D.stateMate s e).1 ≠ x := he
      exact (congrArg k (D.leave_of_ne x a hm)).trans
        ((k4 e he).trans (congrArg k (D.leave_of_ne x a he)).symm)

/-- Such a quantity is the same at any two ends joined by edges and smoothings of the
diagram. -/
theorem leave_invariant_reach (D : LinkDiagramCode) (x : D.X) (a : Bool) (s : D.X → Bool)
    (hs : s x = a) {β : Type} (k : D.X × ZMod 4 → β)
    (k1 : ∀ u : D.X × ZMod 4, u.1 ≠ x → k (D.smoothNext x a u) = k u)
    (k2 : ∀ u v : D.X × ZMod 4, u.1 = x → v.1 = x → k u = k v)
    (k3 : ∀ u v : D.X × ZMod 4, u.1 = x → v.1 ≠ x → k u ≠ k v)
    (k4 : ∀ u : D.X × ZMod 4, u.1 ≠ x → k (D.stateMate s u) = k u) {e f : D.X × ZMod 4}
    (h : Joined (stateMaps D s) e f) :
    k (D.leave x a f) = k (D.leave x a e) := by
  induction h with
  | refl => rfl
  | tail _ hcd ih =>
    obtain ⟨g, hg, hgc⟩ := hcd
    subst hgc
    refine Eq.trans ?_ ih
    rcases List.mem_cons.1 hg with h1 | h2
    · subst h1
      exact (leave_invariant D x a s hs k k1 k2 k3 k4 _).1
    · have h3 := List.mem_singleton.1 h2
      subst h3
      exact (leave_invariant D x a s hs k k1 k2 k3 k4 _).2

/-- Whether the walk through `x` leaves is the same at any two ends joined by edges and
smoothings of the diagram. -/
theorem inside_iff_of_reach (D : LinkDiagramCode) (x : D.X) (a : Bool) (s : D.X → Bool)
    (hs : s x = a) {u v : D.X × ZMod 4}
    (h : Joined (stateMaps D s) u v) :
    (D.leave x a v).1 = x ↔ (D.leave x a u).1 = x := by
  have key : ((D.leave x a v).1 = x) = ((D.leave x a u).1 = x) :=
    leave_invariant_reach D x a s hs (fun w : D.X × ZMod 4 => w.1 = x)
      (fun w hw => propext
        ⟨fun h1 => absurd h1 (D.smoothNext_fst_ne x a w hw), fun h1 => absurd h1 hw⟩)
      (fun _ _ hu hv => propext ⟨fun _ => hv, fun _ => hu⟩)
      (fun _ _ hu hv heq => hv (Eq.mp heq hu))
      (fun _ _ => rfl) h
  exact Iff.of_eq key

/-- The end where the walk through `x` stops is joined to its start by edges and
smoothings of the diagram. -/
theorem reach_leave (D : LinkDiagramCode) (x : D.X) (a : Bool) (s : D.X → Bool) (hs : s x = a)
    (e : D.X × ZMod 4) :
    Joined (stateMaps D s) e (D.leave x a e) := by
  have hop_reach : ∀ u : D.X × ZMod 4, u.1 = x →
      Joined (stateMaps D s) u (D.hop x a u) := by
    intro u hu
    have st1 : ∃ g ∈ (stateMaps D s), g u = (x, partner a u.2) :=
      ⟨D.stateMate s, List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl)),
        stateMate_at D x a s hs u hu⟩
    have st2 : ∃ g ∈ (stateMaps D s), g (x, partner a u.2) = D.hop x a u :=
      ⟨fun e : D.X × ZMod 4 => D.pair e, List.mem_cons.2 (Or.inl rfl), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single st1) st2
  have key : ∀ w : D.X × ZMod 4, w = D.leave x a e →
      Joined (stateMaps D s) e w := by
    intro w hw
    by_cases he : e.1 = x
    · by_cases h2 : (D.hop x a e).1 = x
      · rw [D.leave_of_hop_eq x a he h2] at hw
        subst hw
        exact Relation.ReflTransGen.trans (hop_reach e he) (hop_reach _ h2)
      · rw [D.leave_of_hop_ne x a he h2] at hw
        subst hw
        exact hop_reach e he
    · rw [D.leave_of_ne x a he] at hw
      subst hw
      exact Relation.ReflTransGen.refl
  exact key _ rfl

/-- Ends joined by edges and smoothings of the smoothed diagram are joined by edges and
smoothings of the diagram. -/
theorem reach_of_reach_smoothing (D : LinkDiagramCode) (x : D.X) (a : Bool) (s : D.X → Bool)
    (hs : s x = a) {e f : (D.smoothing x a).X × ZMod 4}
    (h : Joined (smoothedMaps D x a s) e f) :
    Joined (stateMaps D s)
      ((e.1 : {y : D.X // y ≠ x}).1, e.2) ((f.1 : {y : D.X // y ≠ x}).1, f.2) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hcd ih =>
    obtain ⟨g, hg, hgc⟩ := hcd
    subst hgc
    refine Relation.ReflTransGen.trans ih ?_
    rcases List.mem_cons.1 hg with h1 | h2
    · subst h1
      have st : ∃ g ∈ (stateMaps D s),
          g ((b.1 : {y : D.X // y ≠ x}).1, b.2) = D.pair ((b.1 : {y : D.X // y ≠ x}).1, b.2) :=
        ⟨fun e : D.X × ZMod 4 => D.pair e, List.mem_cons.2 (Or.inl rfl), rfl⟩
      have hc : Joined (stateMaps D s) ((b.1 : {y : D.X // y ≠ x}).1, b.2)
          (D.smoothNext x a ((b.1 : {y : D.X // y ≠ x}).1, b.2)) :=
        Relation.ReflTransGen.head st (reach_leave D x a s hs _)
      exact hc
    · have h3 := List.mem_singleton.1 h2
      subst h3
      have st : ∃ g ∈ (stateMaps D s), g ((b.1 : {y : D.X // y ≠ x}).1, b.2) =
          D.stateMate s ((b.1 : {y : D.X // y ≠ x}).1, b.2) :=
        ⟨D.stateMate s, List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl)), rfl⟩
      have hc : Joined (stateMaps D s) ((b.1 : {y : D.X // y ≠ x}).1, b.2)
          (D.stateMate s ((b.1 : {y : D.X // y ≠ x}).1, b.2)) :=
        Relation.ReflTransGen.single st
      exact hc

/-- Ends away from `x` that are joined by edges and smoothings of the diagram are joined
by edges and smoothings of the smoothed diagram. -/
theorem reach_smoothing_of_reach (D : LinkDiagramCode) (x : D.X) (a : Bool) (s : D.X → Bool)
    (hs : s x = a) (u v : (D.smoothing x a).X × ZMod 4)
    (h : Joined (stateMaps D s)
      ((u.1 : {y : D.X // y ≠ x}).1, u.2) ((v.1 : {y : D.X // y ≠ x}).1, v.2)) :
    Joined (smoothedMaps D x a s) u v := by
  have hgs := maps_injective (D.smoothing x a) (fun y : {y : D.X // y ≠ x} => s y.1)
  have mem_p : (fun e : (D.smoothing x a).X × ZMod 4 => (D.smoothing x a).pair e) ∈
      (smoothedMaps D x a s) := List.mem_cons.2 (Or.inl rfl)
  have mem_m : (D.smoothing x a).stateMate (fun y : {y : D.X // y ≠ x} => s y.1) ∈
      (smoothedMaps D x a s) := List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl))
  obtain ⟨k, hk⟩ : ∃ k : D.X × ZMod 4 → Option (Finset ((D.smoothing x a).X × ZMod 4)),
      k = fun w : D.X × ZMod 4 => if hw : w.1 = x then none else
        some (classOf (smoothedMaps D x a s) ((⟨w.1, hw⟩ : {y : D.X // y ≠ x}), w.2)) := ⟨_, rfl⟩
  have hk_in : ∀ w : D.X × ZMod 4, w.1 = x → k w = none := by
    intro w hw
    rw [hk]
    exact dif_pos hw
  have hk_out : ∀ (w : D.X × ZMod 4) (hw : w.1 ≠ x), k w =
      some (classOf (smoothedMaps D x a s) ((⟨w.1, hw⟩ : {y : D.X // y ≠ x}), w.2)) := by
    intro w hw
    rw [hk]
    exact dif_neg hw
  have k1 : ∀ w : D.X × ZMod 4, w.1 ≠ x → k (D.smoothNext x a w) = k w := by
    intro w hw
    rw [hk_out w hw, hk_out (D.smoothNext x a w) (D.smoothNext_fst_ne x a w hw)]
    exact congrArg some (classOf_apply (smoothedMaps D x a s)
      (fun e : (D.smoothing x a).X × ZMod 4 => (D.smoothing x a).pair e) mem_p (hgs _ mem_p)
      ((⟨w.1, hw⟩ : {y : D.X // y ≠ x}), w.2))
  have k2 : ∀ w z : D.X × ZMod 4, w.1 = x → z.1 = x → k w = k z :=
    fun w z hw hz => (hk_in w hw).trans (hk_in z hz).symm
  have k3 : ∀ w z : D.X × ZMod 4, w.1 = x → z.1 ≠ x → k w ≠ k z := by
    intro w z hw hz heq
    rw [hk_in w hw, hk_out z hz] at heq
    exact Option.some_ne_none _ heq.symm
  have k4 : ∀ w : D.X × ZMod 4, w.1 ≠ x → k (D.stateMate s w) = k w := by
    intro w hw
    have hw' : (D.stateMate s w).1 ≠ x := hw
    rw [hk_out w hw, hk_out (D.stateMate s w) hw']
    exact congrArg some (classOf_apply (smoothedMaps D x a s)
      ((D.smoothing x a).stateMate (fun y : {y : D.X // y ≠ x} => s y.1)) mem_m (hgs _ mem_m)
      ((⟨w.1, hw⟩ : {y : D.X // y ≠ x}), w.2))
  have key := leave_invariant_reach D x a s hs k k1 k2 k3 k4 h
  have hu : (((u.1 : {y : D.X // y ≠ x}).1, u.2) : D.X × ZMod 4).1 ≠ x :=
    (u.1 : {y : D.X // y ≠ x}).2
  have hv : (((v.1 : {y : D.X // y ≠ x}).1, v.2) : D.X × ZMod 4).1 ≠ x :=
    (v.1 : {y : D.X // y ≠ x}).2
  rw [D.leave_of_ne x a hu, D.leave_of_ne x a hv, hk_out _ hu, hk_out _ hv] at key
  have hC : classOf (smoothedMaps D x a s) v = classOf (smoothedMaps D x a s) u :=
    Option.some.inj key
  exact (classOf_eq_iff (smoothedMaps D x a s) hgs u v).1 hC.symm

/-- An end from which the walk through `x` does not leave is not joined to an end away
from `x`. -/
theorem not_reach_inside (D : LinkDiagramCode) (x : D.X) (a : Bool) (s : D.X → Bool)
    (hs : s x = a) (e : D.X × ZMod 4) (u : (D.smoothing x a).X × ZMod 4)
    (hP : (D.leave x a e).1 = x)
    (h : Joined (stateMaps D s) ((u.1 : {y : D.X // y ≠ x}).1, u.2) e) : False := by
  have h1 : (D.leave x a ((u.1 : {y : D.X // y ≠ x}).1, u.2)).1 = x :=
    (inside_iff_of_reach D x a s hs h).1 hP
  have hu : (((u.1 : {y : D.X // y ≠ x}).1, u.2) : D.X × ZMod 4).1 ≠ x :=
    (u.1 : {y : D.X // y ≠ x}).2
  rw [D.leave_of_ne x a hu] at h1
  exact hu h1

/-- The classes of ends from which the walk through `x` does not leave are as many as
the loops that the smoothing closes. -/
theorem inside_count (D : LinkDiagramCode) (x : D.X) (a : Bool) (s : D.X → Bool) (hs : s x = a) :
    ((Finset.univ.filter (fun e : D.X × ZMod 4 => (D.leave x a e).1 = x)).image
      (classOf (stateMaps D s))).card = D.closedAt x a := by
  obtain ⟨n1, n2, n3, n4, _, _⟩ := ends_ne a
  have hinj := maps_injective D s
  have mem_m : D.stateMate s ∈ (stateMaps D s) :=
    List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl))
  have stp : ∀ u : D.X × ZMod 4, Joined (stateMaps D s) u (D.pair u) := fun u =>
    Relation.ReflTransGen.single
      ⟨fun e : D.X × ZMod 4 => D.pair e, List.mem_cons.2 (Or.inl rfl), rfl⟩
  have stm : ∀ u : D.X × ZMod 4, Joined (stateMaps D s) u (D.stateMate s u) := fun u =>
    Relation.ReflTransGen.single ⟨D.stateMate s, mem_m, rfl⟩
  have inv : ∀ u v : D.X × ZMod 4, D.pair u = v → D.pair v = u := by
    intro u v h
    rw [← h]
    exact D.pair_invol u
  have m0 : D.stateMate s (x, 0) = (x, partner a 0) := stateMate_at D x a s hs (x, 0) rfl
  have m2 : D.stateMate s (x, 2) = (x, partner a 2) := stateMate_at D x a s hs (x, 2) rfl
  have c0 : classOf (stateMaps D s) (x, partner a 0) = classOf (stateMaps D s) (x, 0) :=
    (congrArg (classOf (stateMaps D s)) m0).symm.trans
      (classOf_apply (stateMaps D s) (D.stateMate s) mem_m (hinj _ mem_m) (x, 0))
  have c2 : classOf (stateMaps D s) (x, partner a 2) = classOf (stateMaps D s) (x, 2) :=
    (congrArg (classOf (stateMaps D s)) m2).symm.trans
      (classOf_apply (stateMaps D s) (D.stateMate s) mem_m (hinj _ mem_m) (x, 2))
  have p0 : (D.leave x a (x, partner a 0)).1 = x ↔ (D.leave x a (x, 0)).1 = x := by
    rw [← m0]
    exact inside_iff_of_reach D x a s hs (stm (x, 0))
  have p2 : (D.leave x a (x, partner a 2)).1 = x ↔ (D.leave x a (x, 2)).1 = x := by
    rw [← m2]
    exact inside_iff_of_reach D x a s hs (stm (x, 2))
  have hopF0 : D.hop x a (x, partner a 0) = D.pair (x, 0) := hop_partner D x a (x, 0) rfl
  have hopF2 : D.hop x a (x, partner a 2) = D.pair (x, 2) := hop_partner D x a (x, 2) rfl
  have fA0 : D.pair (x, 0) = (x, partner a 0) → (D.leave x a (x, 0)).1 = x := fun A0 =>
    inside_of_hop_self D x a (x, 0) rfl (inv _ _ A0)
  have fA2 : D.pair (x, 2) = (x, partner a 2) → (D.leave x a (x, 2)).1 = x := fun A2 =>
    inside_of_hop_self D x a (x, 2) rfl (inv _ _ A2)
  have pe0 : (D.leave x a (x, 0)).1 = x → (D.pair (x, 0)).1 = x := by
    intro hP
    have h := hop_fst_of_inside D x a (x, partner a 0) rfl (p0.2 hP)
    rw [hopF0] at h
    exact h
  have pe2 : (D.leave x a (x, 2)).1 = x → (D.pair (x, 2)).1 = x := by
    intro hP
    have h := hop_fst_of_inside D x a (x, partner a 2) rfl (p2.2 hP)
    rw [hopF2] at h
    exact h
  have pf0 : (D.leave x a (x, 0)).1 = x → (D.pair (x, partner a 0)).1 = x := fun hP =>
    hop_fst_of_inside D x a (x, 0) rfl hP
  have fne : D.pair (x, 0) = (x, partner a 0) →
      classOf (stateMaps D s) (x, 0) ≠ classOf (stateMaps D s) (x, 2) := by
    intro A0 hC
    have hr := (classOf_eq_iff (stateMaps D s) hinj (x, 0) (x, 2)).1 hC
    have mf0 : D.stateMate s (x, partner a 0) = (x, 0) :=
      (stateMate_at D x a s hs (x, partner a 0) rfl).trans
        (congrArg (fun i : ZMod 4 => ((x, i) : D.X × ZMod 4)) (partner_partner a 0))
    have hQ : ((x, 2) : D.X × ZMod 4) = (x, 0) ∨ ((x, 2) : D.X × ZMod 4) = (x, partner a 0) := by
      refine reach_invariant (stateMaps D s)
        (fun u : D.X × ZMod 4 => u = (x, 0) ∨ u = (x, partner a 0)) ?_ hr (Or.inl rfl)
      intro g hg u hu
      rcases List.mem_cons.1 hg with h1 | h2
      · subst h1
        rcases hu with h | h
        · subst h
          exact Or.inr A0
        · subst h
          exact Or.inl (inv _ _ A0)
      · have h3 := List.mem_singleton.1 h2
        subst h3
        rcases hu with h | h
        · subst h
          exact Or.inr m0
        · subst h
          exact Or.inl mf0
    rcases hQ with h | h
    · exact n2 (congrArg Prod.snd h).symm
    · exact n4 (congrArg Prod.snd h).symm
  have f4 : D.pair (x, 0) = (x, partner a 0) → D.pair (x, 2) ≠ (x, partner a 2) →
      ¬ (D.leave x a (x, 2)).1 = x := by
    intro A0 nA2 hP2
    rcases end_at_cases D x a (D.pair (x, 2)) (pe2 hP2) with h | h | h | h
    · exact n4 (congrArg Prod.snd ((inv _ _ h).symm.trans A0)).symm
    · exact n2 (congrArg Prod.snd ((inv _ _ h).symm.trans (inv _ _ A0))).symm
    · exact D.pair_ne _ h
    · exact nA2 h
  have f5 : D.pair (x, 0) ≠ (x, partner a 0) → D.pair (x, 2) = (x, partner a 2) →
      ¬ (D.leave x a (x, 0)).1 = x := by
    intro nA0 A2 hP0
    rcases end_at_cases D x a (D.pair (x, 0)) (pe0 hP0) with h | h | h | h
    · exact D.pair_ne _ h
    · exact nA0 h
    · exact n3 (congrArg Prod.snd ((inv _ _ h).symm.trans A2))
    · exact n2 (congrArg Prod.snd ((inv _ _ h).symm.trans (inv _ _ A2)))
  have f6 : D.pair (x, 0) ≠ (x, partner a 0) → (D.pair (x, 0)).1 = x →
      (D.pair (x, partner a 0)).1 = x →
      (D.leave x a (x, 0)).1 = x ∧
        classOf (stateMaps D s) (x, 2) = classOf (stateMaps D s) (x, 0) := by
    intro nA0 j1 j2
    have hl : ∀ w : D.X × ZMod 4, D.pair (x, partner a 0) = w → D.hop x a w = (x, 0) →
        (D.leave x a (x, 0)).1 = x := by
      intro w k hw
      have k1 : D.hop x a (x, 0) = w := k
      have l : D.leave x a (x, 0) = D.hop x a (D.hop x a (x, 0)) :=
        D.leave_of_hop_eq x a (b := (x, 0)) rfl j2
      rw [k1, hw] at l
      exact congrArg Prod.fst l
    rcases end_at_cases D x a (D.pair (x, 0)) j1 with h | h | h | h
    · exact absurd h (D.pair_ne _)
    · exact absurd h nA0
    · rcases end_at_cases D x a (D.pair (x, partner a 0)) j2 with k | k | k | k
      · exact absurd (inv _ _ k) nA0
      · exact absurd k (D.pair_ne _)
      · exact absurd (congrArg Prod.snd (D.pair.injective (k.trans h.symm)))
          (fun q => n1 q.symm)
      · refine ⟨hl _ k (hopF2.trans (inv _ _ h)), ?_⟩
        have r02 : Joined (stateMaps D s) (x, 0) (x, 2) := by
          rw [← h]
          exact stp (x, 0)
        exact (classOf_eq_of_reach (stateMaps D s) hinj r02).symm
    · rcases end_at_cases D x a (D.pair (x, partner a 0)) j2 with k | k | k | k
      · exact absurd (inv _ _ k) nA0
      · exact absurd k (D.pair_ne _)
      · refine ⟨hl _ k (inv _ _ h), ?_⟩
        have r0f : Joined (stateMaps D s) (x, 0) (x, partner a 2) := by
          rw [← h]
          exact stp (x, 0)
        exact c2.symm.trans (classOf_eq_of_reach (stateMaps D s) hinj r0f).symm
      · exact absurd (congrArg Prod.snd (D.pair.injective (k.trans h.symm)))
          (fun q => n1 q.symm)
  have f7 : ¬ ((D.pair (x, 0)).1 = x ∧ (D.pair (x, partner a 0)).1 = x) →
      D.pair (x, 2) ≠ (x, partner a 2) →
      ¬ (D.leave x a (x, 0)).1 = x ∧ ¬ (D.leave x a (x, 2)).1 = x := by
    intro nJ nA2
    have hn0 : ¬ (D.leave x a (x, 0)).1 = x := fun hP => nJ ⟨pe0 hP, pf0 hP⟩
    refine ⟨hn0, fun hP2 => ?_⟩
    have hPp : (D.leave x a (D.pair (x, 2))).1 = x :=
      (inside_iff_of_reach D x a s hs (stp (x, 2))).2 hP2
    rcases end_at_cases D x a (D.pair (x, 2)) (pe2 hP2) with h | h | h | h
    · rw [h] at hPp
      exact hn0 hPp
    · rw [h] at hPp
      exact hn0 (p0.1 hPp)
    · exact D.pair_ne _ h
    · exact nA2 h
  have memS : ∀ T : Finset (D.X × ZMod 4),
      T ∈ (Finset.univ.filter (fun e : D.X × ZMod 4 => (D.leave x a e).1 = x)).image
        (classOf (stateMaps D s)) ↔
      ((D.leave x a (x, 0)).1 = x ∧ T = classOf (stateMaps D s) (x, 0)) ∨
        ((D.leave x a (x, 2)).1 = x ∧ T = classOf (stateMaps D s) (x, 2)) := by
    intro T
    constructor
    · intro hT
      obtain ⟨u, hu, huT⟩ := Finset.mem_image.1 hT
      have hPu : (D.leave x a u).1 = x := (Finset.mem_filter.1 hu).2
      rcases end_at_cases D x a u (fst_of_inside D x a u hPu) with h | h | h | h
      · subst h
        exact Or.inl ⟨hPu, huT.symm⟩
      · subst h
        exact Or.inl ⟨p0.1 hPu, huT.symm.trans c0⟩
      · subst h
        exact Or.inr ⟨hPu, huT.symm⟩
      · subst h
        exact Or.inr ⟨p2.1 hPu, huT.symm.trans c2⟩
    · rintro (⟨hP, hT⟩ | ⟨hP, hT⟩)
      · exact Finset.mem_image.2
          ⟨(x, 0), Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩, hT.symm⟩
      · exact Finset.mem_image.2
          ⟨(x, 2), Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩, hT.symm⟩
  unfold LinkDiagramCode.closedAt
  by_cases A0 : D.pair (x, 0) = (x, partner a 0)
  · rw [if_pos A0]
    by_cases A2 : D.pair (x, 2) = (x, partner a 2)
    · rw [if_pos A2]
      exact card_eq_two_of _ (classOf (stateMaps D s) (x, 0)) (classOf (stateMaps D s) (x, 2))
        (fun T => (memS T).trans
          ⟨fun h => h.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2),
            fun h => h.elim (fun h => Or.inl ⟨fA0 A0, h⟩) (fun h => Or.inr ⟨fA2 A2, h⟩)⟩)
        (fne A0)
    · rw [if_neg A2]
      exact card_eq_one_of _ (classOf (stateMaps D s) (x, 0)) (fun T => (memS T).trans
        ⟨fun h => h.elim (fun h => h.2) (fun h => absurd h.1 (f4 A0 A2)),
          fun h => Or.inl ⟨fA0 A0, h⟩⟩)
  · rw [if_neg A0]
    by_cases A2 : D.pair (x, 2) = (x, partner a 2)
    · rw [if_pos A2]
      exact card_eq_one_of _ (classOf (stateMaps D s) (x, 2)) (fun T => (memS T).trans
        ⟨fun h => h.elim (fun h => absurd h.1 (f5 A0 A2)) (fun h => h.2),
          fun h => Or.inr ⟨fA2 A2, h⟩⟩)
    · rw [if_neg A2]
      by_cases J : (D.pair (x, 0)).1 = x ∧ (D.pair (x, partner a 0)).1 = x
      · rw [if_pos J]
        have h6 := f6 A0 J.1 J.2
        exact card_eq_one_of _ (classOf (stateMaps D s) (x, 0)) (fun T => (memS T).trans
          ⟨fun h => h.elim (fun h => h.2) (fun h => h.2.trans h6.2),
            fun h => Or.inl ⟨h6.1, h⟩⟩)
      · rw [if_neg J]
        have h7 := f7 J A2
        exact card_eq_zero_of _ (fun T hT =>
          ((memS T).1 hT).elim (fun h => h7.1 h.1) (fun h => h7.2 h.1))

/-- The loop count of a state of the smoothing `a` at a crossing is the loop count of the
state of the code that chooses the smoothing `a` there. -/
theorem stateLoops_smoothing_of (D : LinkDiagramCode) (x : D.X) (a : Bool) (s : D.X → Bool)
    (hs : s x = a) :
    (D.smoothing x a).stateLoops (fun y : {y : D.X // y ≠ x} => s y.1) = D.stateLoops s := by
  have hsplit := classCount_split (stateMaps D s)
    (smoothedMaps D x a s)
    (maps_injective D s)
    (maps_injective (D.smoothing x a) (fun y : {y : D.X // y ≠ x} => s y.1))
    (fun u : (D.smoothing x a).X × ZMod 4 => (((u.1 : {y : D.X // y ≠ x}).1, u.2) : D.X × ZMod 4))
    (fun e : D.X × ZMod 4 => (D.leave x a e).1 = x)
    (fun _ _ h => reach_of_reach_smoothing D x a s hs h)
    (fun u v h => reach_smoothing_of_reach D x a s hs u v h)
    (fun e he => ⟨((⟨(D.leave x a e).1, he⟩ : {y : D.X // y ≠ x}), (D.leave x a e).2),
      show Joined (stateMaps D s) e ((D.leave x a e).1, (D.leave x a e).2) from
        reach_leave D x a s hs e⟩)
    (fun e u hP h => not_reach_inside D x a s hs e u hP h)
  have key : classCount (stateMaps D s) =
      classCount (smoothedMaps D x a s) + D.closedAt x a :=
    hsplit.trans
      (congrArg (fun n : ℕ => classCount (smoothedMaps D x a s) + n) (inside_count D x a s hs))
  show D.loops + D.closedAt x a + classCount (smoothedMaps D x a s) =
    D.loops + classCount (stateMaps D s)
  rw [key]
  omega

/-- The loop count of a state of the A-smoothing at a crossing is the loop count of the state of
the code that chooses the A-smoothing there. -/
theorem stateLoops_smoothing_a (D : LinkDiagramCode) (x : D.X) (s : D.X → Bool)
    (hs : s x = aSmoothing) :
    (D.smoothing x aSmoothing).stateLoops (fun y : {y : D.X // y ≠ x} => s y.1) =
      D.stateLoops s := by
  exact stateLoops_smoothing_of D x aSmoothing s hs

/-- The loop count of a state of the B-smoothing at a crossing is the loop count of the state of
the code that chooses the B-smoothing there. -/
theorem stateLoops_smoothing_b (D : LinkDiagramCode) (x : D.X) (s : D.X → Bool)
    (hs : s x = bSmoothing) :
    (D.smoothing x bSmoothing).stateLoops (fun y : {y : D.X // y ≠ x} => s y.1) =
      D.stateLoops s := by
  exact stateLoops_smoothing_of D x bSmoothing s hs

/-- For bijections of a finite type, the count of classes is the number of classes of the
equivalence relation generated by `a ∼ f a`, `f` in the list. -/
theorem classCount_eq_card_quot {α : Type} [Fintype α] [DecidableEq α] (fs : List (α → α))
    (hfs : ∀ f ∈ fs, Function.Bijective f) :
    classCount fs = Nat.card (Quot fun a b : α => ∃ f ∈ fs, f a = b) := by
  have hinj : ∀ f ∈ fs, Function.Injective f := fun f hf => (hfs f hf).1
  have hF : ∀ a b : α, (∃ f ∈ fs, f a = b) → classOf fs a = classOf fs b := by
    rintro a b ⟨f, hf, hfa⟩
    subst hfa
    exact (classOf_apply fs f hf (hinj f hf) a).symm
  have h : ∀ a b : α, classOf fs a = classOf fs b →
      Quot.mk (fun a b : α => ∃ f ∈ fs, f a = b) a =
        Quot.mk (fun a b : α => ∃ f ∈ fs, f a = b) b :=
    fun a b hab => quot_mk_eq_of_reach _ ((classOf_eq_iff fs hinj a b).1 hab)
  exact (card_quot_eq_card_image (fun a b : α => ∃ f ∈ fs, f a = b) (classOf fs) hF h).symm

/-- ⸤The same diagram⸥ is symmetric. -/
theorem sameDiagram_symm (D D' : LinkDiagramCode) (h : D.SameDiagram D') : D'.SameDiagram D := by
  unfold LinkDiagramCode.SameDiagram at h ⊢
  obtain ⟨hl, φ, t, h⟩ := h
  refine ⟨hl.symm, φ.symm, fun y => t (φ.symm y), fun e' => ?_⟩
  obtain ⟨e, he⟩ : ∃ e : D.X × ZMod 4,
      e = (φ.symm e'.1, e'.2 + halfTurn (t (φ.symm e'.1))) := ⟨_, rfl⟩
  have h1 : (φ e.1, e.2 + halfTurn (t e.1)) = e' := by
    rw [he]
    refine Prod.ext (φ.apply_symm_apply e'.1) ?_
    show e'.2 + halfTurn (t (φ.symm e'.1)) + halfTurn (t (φ.symm e'.1)) = e'.2
    rw [add_assoc, halfTurn_add_self, add_zero]
  have key := h e
  rw [h1] at key
  show D.pair (φ.symm e'.1, e'.2 + halfTurn (t (φ.symm e'.1))) =
    (φ.symm (D'.pair e').1, (D'.pair e').2 + halfTurn (t (φ.symm (D'.pair e').1)))
  rw [← he, key]
  refine Prod.ext (φ.symm_apply_apply _).symm ?_
  show (D.pair e).2 = (D.pair e).2 + halfTurn (t (D.pair e).1) +
    halfTurn (t (φ.symm (φ (D.pair e).1)))
  rw [φ.symm_apply_apply, add_assoc, halfTurn_add_self, add_zero]

/-- ⸤The same diagram⸥ is transitive. -/
theorem sameDiagram_trans (D D' D'' : LinkDiagramCode) (h : D.SameDiagram D')
    (h' : D'.SameDiagram D'') : D.SameDiagram D'' := by
  unfold LinkDiagramCode.SameDiagram at h h' ⊢
  obtain ⟨hl, φ, t, h⟩ := h
  obtain ⟨hl', φ', t', h'⟩ := h'
  refine ⟨hl.trans hl', φ.trans φ', fun y => t y != t' (φ y), fun e => ?_⟩
  have k1 := h e
  have k2 := h' (φ e.1, e.2 + halfTurn (t e.1))
  rw [k1] at k2
  show D''.pair (φ' (φ e.1), e.2 + halfTurn (t e.1 != t' (φ e.1))) =
    (φ' (φ (D.pair e).1),
      (D.pair e).2 + halfTurn (t (D.pair e).1 != t' (φ (D.pair e).1)))
  rw [halfTurn_bne, halfTurn_bne, ← add_assoc, ← add_assoc]
  exact k2

end LinkDiagramCodeSanity
