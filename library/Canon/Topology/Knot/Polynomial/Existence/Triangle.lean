import Canon.Topology.Knot.Polynomial.Existence.Disc
import Canon.Topology.Knot.Polynomial.Existence.Moves
import Canon.Topology.Knot.Polynomial.Existence.TriangleArcs

/-!
# Triangle moves on oriented codes

A triangle move changes the oriented code by the third Reidemeister move on a layered triangle
(`code_triangle`).

Each arc meets the two others in opposite orders before and after the move, and the isotopy keeps
everything else. So there are two bijections from the passes of `D` to those of `D'`. The first
keeps crossings: it sends the slot `(k, l)` to the slot `(k, l)`, with the same sign because the
ends of the arcs are the same. The second keeps successors: it differs from the first by exchanging
the two slots on each arc. On legs this exchange is the slot map of the combinatorial move, for
an order of the arcs in which the inner legs bound a triangular face; that order is read off from
the rule relating signs and orders of three arcs in a disc.
-/

open Set Function

namespace Khovanov.PlaneDiagram

open Code LinkCode
open Code.Params.P6 (r3α_eq slot_loc slot_of_none loc_add_two)

variable {D D' : PlaneDiagram}
variable {K : Set (ℝ × ℝ)}

/-- A bijection of passes with lifts of the new times in the order of the old ones keeps
successors. -/
lemma map_succ_of_lifts (g : Pass D ≃ Pass D') (σ : Fin D.n ≃ Fin D'.n) (θ : Pass D → ℝ)
    (hc : ∀ p, (g p).comp = σ p.comp) (hθ : ∀ p, Int.fract (θ p) = (g p).t)
    (hlt : ∀ (p q : Pass D) (n : ℤ), q.comp = p.comp → p.t < q.t + n → θ p < θ q + n)
    (p : Pass D) : g (succ D p) = succ D' (g p) := by
  have hgap : ∀ q, q.comp = p.comp →
      ∃ k : ℤ, q.t + k = p.t + gap p q ∧ θ q + k = θ p + gap (g p) (g q) := by
    intro q hq
    obtain ⟨k, hk⟩ := gap_sub_int p q
    refine ⟨k, by linarith, ?_⟩
    have h₁ : θ p < θ q + k := hlt p q k hq (by linarith [gap_pos p q])
    have h₂ : θ q + k ≤ θ p + 1 := by
      rcases (gap_le_one p q).lt_or_eq with h | h
      · have := hlt q p (1 - k) hq.symm (by push_cast; linarith)
        push_cast at this
        linarith
      · obtain rfl : q = p := eq_of_gap_eq hq (h.trans (gap_self p).symm)
        linarith
    have := gap_of_lifts (hθ p)
      (show Int.fract (θ q + k) = (g q).t by rw [Int.fract_add_intCast, hθ])
      (sub_pos.2 h₁) (by linarith)
    linarith
  refine eq_succ_iff_min.2 ⟨by rw [hc, hc, succ_comp], fun r hr => ?_⟩
  obtain ⟨q, rfl⟩ := g.surjective r
  have hq : q.comp = p.comp := σ.injective (by rw [← hc, ← hc, hr])
  rcases ((eq_succ_iff_min.1 rfl).2 q hq).lt_or_eq with h | h
  · obtain ⟨k, hk, hk'⟩ := hgap _ (succ_comp p)
    obtain ⟨l, hl, hl'⟩ := hgap q hq
    have := hlt (succ D p) q (l - k) (by rw [hq, succ_comp]) (by push_cast; linarith)
    push_cast at this
    linarith
  · rw [eq_of_gap_eq (by rw [succ_comp, hq]) h]

/-- The slot exchange on the arcs. -/
def Slot.otherEquiv : Equiv.Perm Slot := Function.Involutive.toPerm _ Slot.other_other

/-- The slots after relabelling the arcs. -/
def Slot.relabel (π : Equiv.Perm (Fin 3)) : Equiv.Perm Slot :=
  (π.prodCongr π).subtypeEquiv fun _ => π.injective.ne_iff.symm

/-- Relabelling commutes with the exchange on the arcs. -/
lemma Slot.relabel_other (π : Equiv.Perm (Fin 3)) (s : Slot) :
    Slot.relabel π s.other = (Slot.relabel π s).other :=
  (Slot.eq_or_eq_other (s := Slot.relabel π s) (s' := Slot.relabel π s.other) rfl).resolve_left
    fun h => (by decide : ∀ s : Slot, s.other ≠ s) s ((Slot.relabel π).injective h)

/-- The slot of a leg at a triangle in local coordinates, for the arcs in their own order. -/
def Slot.corner (a : Fin 3 × ZMod 4) : Slot :=
  let s : Slot := ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(2, 1), by decide⟩] a.1
  if a.2.val % 2 = 0 then s else s.swap

namespace TriangleArcs

variable (Y : TriangleArcs K D)

open scoped Classical in
/-- The passes are the six slots and the passes off `K`. -/
noncomputable def split : Slot ⊕ {p : Pass D // p.pt.1 ∉ K} ≃ Pass D :=
  (Equiv.sumCongr Y.inPasses (Equiv.refl _)).trans (Equiv.sumCompl fun p : Pass D => p.pt.1 ∈ K)

/-- A slot stands for its pass. -/
@[simp] lemma split_inl (s : Slot) : Y.split (Sum.inl s) = Y.pass s := rfl

/-- A pass off `K` stands for itself. -/
@[simp] lemma split_inr (p : {p : Pass D // p.pt.1 ∉ K}) : Y.split (Sum.inr p) = p.1 := rfl

/-- The time of a slot. -/
lemma t_pass (s : Slot) :
    (Y.pass s).t = Y.meet s.1.1 s.1.2 - ⌊Y.meet s.1.1 s.1.2⌋ := rfl

/-- The two slots of one crossing. -/
lemma cross_pass_swap (s : Slot) : (Y.pass s.swap).cross = (Y.pass s).cross := by
  rw [← partner_pass, cross_partner]

/-- Only the two slots of a crossing have it. -/
lemma eq_or_eq_swap {s s' : Slot} (h : (Y.pass s').cross = (Y.pass s).cross) :
    s' = s ∨ s' = s.swap :=
  (em (s' = s)).imp id fun hne => Y.pass_injective
    ((eq_partner_of_cross_eq h (Y.pass_injective.ne hne)).trans (Y.partner_pass s))

/-- A point over the same point of the rim as a point of an arc is that point. -/
lemma toFun_eq_of_fst_eq (hK : IsClosed K) {i : Fin D.n} {t : ℝ} {k : Fin 3} {s : ℝ}
    (hs : s ∈ Icc (Y.a k) (Y.b k)) (hf : (D.toFun (Y.c k) s).1 ∈ frontier K)
    (h : (D.toFun i t).1 = (D.toFun (Y.c k) s).1) : D.toFun i t = D.toFun (Y.c k) s := by
  obtain ⟨l, u, hu, he⟩ := Y.cover i t (h ▸ hK.frontier_subset hf)
  have hfst : (D.toFun (Y.c l) u).1 = (D.toFun (Y.c k) s).1 := by rw [he, h]
  obtain ⟨e, h₁⟩ := exists_arcEnd_eq (Y.arc k) hs hf
  obtain ⟨e', h₂⟩ := exists_arcEnd_eq (Y.arc l) hu (hfst.symm ▸ hf)
  obtain rfl : l = k := congrArg Prod.fst (Y.ends (h₂.trans (hfst.trans h₁.symm)))
  rw [← he, (Y.arc l).2.2.2.2.2 hu hs hfst]

/-- The exchange of the two passes on each arc. -/
noncomputable def exchange : Equiv.Perm (Pass D) :=
  Y.split.symm.trans ((Slot.otherEquiv.sumCongr (Equiv.refl _)).trans Y.split)

/-- The exchange on a slot. -/
lemma exchange_pass (s : Slot) : Y.exchange (Y.pass s) = Y.pass s.other := by
  rw [← split_inl, exchange, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The exchange fixes the passes off `K`. -/
lemma exchange_of_not_mem {p : Pass D} (hp : p.pt.1 ∉ K) : Y.exchange p = p := by
  show Y.exchange (Y.split (Sum.inr ⟨p, hp⟩)) = p
  rw [exchange, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The exchange is an involution. -/
lemma exchange_exchange (p : Pass D) : Y.exchange (Y.exchange p) = p := by
  obtain ⟨s | q, rfl⟩ := Y.split.surjective p
  · rw [split_inl, exchange_pass, exchange_pass, Slot.other_other]
  · rw [split_inr, Y.exchange_of_not_mem q.2, Y.exchange_of_not_mem q.2]

/-- The leg at a slot along which its arc goes on to the other slot. -/
noncomputable def innerLeg (s : Slot) : ZMod 4 := (legOf (Y.pass s, Y.first s)).2

/-- The edge from such a leg ends at the one of the other slot. -/
lemma α_innerLeg (s : Slot) :
    (code D).α (((Y.pass s).cross, Y.innerLeg s) : (code D).C × ZMod 4) =
      ((Y.pass s.other).cross, Y.innerLeg s.other) := by
  refine (congrArg (fun g => (legEquiv D).symm (germα g))
    ((legEquiv D).apply_symm_apply (Y.pass s, Y.first s))).trans
    (congrArg legOf ?_ : _ = legOf (Y.pass s.other, Y.first s.other))
  rw [first_other]
  cases hs : Y.first s
  · have hso : Y.first s.other = true := by rw [first_other, hs]; rfl
    have := Y.succ_pass hso
    rw [Slot.other_other] at this
    simp [germα, ← this]
  · simp [germα, Y.succ_pass hs]

/-- The inner legs at over passes are the odd ones. -/
lemma innerLeg_mod_two (s : Slot) : (Y.innerLeg s).val % 2 = 1 ↔ s.1.2 < s.1.1 := by
  simp only [innerLeg, legOf, over_pass, decide_eq_true_eq]
  split_ifs with h <;> simp [h] <;> rfl

/-- Relabelled by `π`, the arcs go round the triangle: at each crossing the two inner legs differ
as their local coordinates do. -/
def IsRound (π : Equiv.Perm (Fin 3)) : Prop :=
  ∀ i k, Triangle.srcF (i, k) = false → Y.innerLeg (Slot.relabel π (Slot.corner (i, k))) =
    Y.innerLeg (Slot.relabel π (Slot.corner (i, 0))) + k

/-- The arcs go round the triangle in their own order or with the lowest two exchanged. -/
lemma exists_isRound (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) : ∃ π, Y.IsRound π := by
  let e : Slot → Bool := fun s => decide (ε (Y.pass s).cross = 1)
  have hσ : ∀ s s' : Slot, s.1.1 < s.1.2 → s'.1.1 < s'.1.2 →
      (Y.three.σ s.1.1 s.1.2 = Y.three.σ s'.1.1 s'.1.2 ↔ e s = e s') := by
    intro s s' h h'
    rw [← neg_inj, ← Y.ε_pass h, ← Y.ε_pass h', Units.val_inj]
    rcases Int.units_eq_one_or (ε (Y.pass s).cross) with a | a <;>
      rcases Int.units_eq_one_or (ε (Y.pass s').cross) with b | b <;> simp [e, a, b]
  let s₀₁ : Slot := ⟨(0, 1), by decide⟩
  let s₁₀ : Slot := ⟨(1, 0), by decide⟩
  let s₀₂ : Slot := ⟨(0, 2), by decide⟩
  let s₂₀ : Slot := ⟨(2, 0), by decide⟩
  let s₁₂ : Slot := ⟨(1, 2), by decide⟩
  let s₂₁ : Slot := ⟨(2, 1), by decide⟩
  have hord : ∀ s : Slot, Y.meet s.1.1 s.1.2 < Y.meet s.other.1.1 s.other.1.2 ↔
      Y.first s = true := fun s => decide_eq_true_iff.symm
  obtain ⟨h₀, h₁⟩ := A3.three_arcs hK Y.three
  rw [show Y.three.order 0 ↔ Y.first s₀₁ = true from hord s₀₁,
    show Y.three.order 1 ↔ Y.first s₁₀ = true from hord s₁₀,
    hσ s₀₂ s₁₂ (by decide) (by decide)] at h₀
  rw [show Y.three.order 1 ↔ Y.first s₁₀ = true from hord s₁₀,
    show Y.three.order 2 ↔ Y.first s₂₀ = true from hord s₂₀,
    hσ s₀₁ s₀₂ (by decide) (by decide)] at h₁
  have f₀₂ : Y.first s₀₂ = !Y.first s₀₁ := Y.first_other s₀₁
  have f₁₂ : Y.first s₁₂ = !Y.first s₁₀ := Y.first_other s₁₀
  have f₂₁ : Y.first s₂₁ = !Y.first s₂₀ := Y.first_other s₂₀
  have hover : ∀ s : Slot, s.1.2 < s.1.1 →
      Y.innerLeg s = bif Y.first s == e s.swap then 1 else 3 := by
    intro s h
    simp only [innerLeg, legOf, over_pass, h, decide_true, if_true, e, cross_pass_swap]
    cases Y.first s <;> cases decide (ε (Y.pass s).cross = 1) <;> rfl
  have hunder : ∀ s : Slot, s.1.1 < s.1.2 → Y.innerLeg s = bif Y.first s then 2 else 0 := by
    intro s h
    simp only [innerLeg, legOf, over_pass, h.not_gt, decide_false]
    cases Y.first s <;> rfl
  -- the six inner legs, for the two orders
  have hfit :
      (Y.innerLeg s₁₀ = Y.innerLeg s₀₁ + 1 ∧ Y.innerLeg s₂₀ = Y.innerLeg s₀₂ + 3 ∧
        Y.innerLeg s₁₂ = Y.innerLeg s₂₁ + 3) ∨
      (Y.innerLeg s₀₁ = Y.innerLeg s₁₀ + 1 ∧ Y.innerLeg s₂₁ = Y.innerLeg s₁₂ + 3 ∧
        Y.innerLeg s₀₂ = Y.innerLeg s₂₀ + 3) := by
    rw [hunder s₀₁ (by decide), hunder s₀₂ (by decide), hunder s₁₂ (by decide),
      hover s₁₀ (by decide), hover s₂₀ (by decide), hover s₂₁ (by decide), f₀₂, f₁₂, f₂₁,
      show s₁₀.swap = s₀₁ from rfl, show s₂₀.swap = s₀₂ from rfl, show s₂₁.swap = s₁₂ from rfl]
    revert h₀ h₁
    generalize Y.first s₀₁ = o₀, Y.first s₁₀ = o₁, Y.first s₂₀ = o₂, e s₀₁ = e₀₁,
      e s₀₂ = e₀₂, e s₁₂ = e₁₂
    revert o₀ o₁ o₂ e₀₁ e₀₂ e₁₂
    decide
  have hround : ∀ π, Y.innerLeg (Slot.relabel π s₁₀) = Y.innerLeg (Slot.relabel π s₀₁) + 1 →
      Y.innerLeg (Slot.relabel π s₂₀) = Y.innerLeg (Slot.relabel π s₀₂) + 3 →
      Y.innerLeg (Slot.relabel π s₁₂) = Y.innerLeg (Slot.relabel π s₂₁) + 3 → Y.IsRound π := by
    intro π hx hy hz i k hk
    rcases (by decide : ∀ i k, Triangle.srcF (i, k) = false → k = 0 ∨ (i = 0 ∧ k = 1) ∨
      (i = 1 ∧ k = 3) ∨ (i = 2 ∧ k = 3)) i k hk with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [add_zero]
    exacts [hx, hy, hz]
  rcases hfit with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  exacts [⟨1, hround _ hx hy hz⟩, ⟨Equiv.swap 0 1, hround _ hx hy hz⟩]

variable {π : Equiv.Perm (Fin 3)}

/-- The crossing of a leg at the triangle depends only on its first coordinate. -/
lemma cross_corner (i : Fin 3) (k : ZMod 4) :
    (Y.pass (Slot.relabel π (Slot.corner (i, k)))).cross =
      (Y.pass (Slot.relabel π (Slot.corner (i, 0)))).cross := by
  by_cases h : k.val % 2 = 0
  · simp [Slot.corner, h]
  · simp only [Slot.corner, if_neg h, ZMod.val_zero, Nat.zero_mod, if_true]
    exact Y.cross_pass_swap (Slot.relabel π _)

/-- The triangular face of three arcs going round. -/
noncomputable def triangle (hπ : Y.IsRound π) : (code D).Triangle where
  x := (Y.pass (Slot.relabel π (Slot.corner (0, 0)))).cross
  y := (Y.pass (Slot.relabel π (Slot.corner (1, 0)))).cross
  z := (Y.pass (Slot.relabel π (Slot.corner (2, 0)))).cross
  p := Y.innerLeg (Slot.relabel π (Slot.corner (0, 0)))
  q := Y.innerLeg (Slot.relabel π (Slot.corner (1, 0)))
  r := Y.innerLeg (Slot.relabel π (Slot.corner (2, 0)))
  hxy h := (Y.eq_or_eq_swap h).elim
    (fun e => absurd ((Slot.relabel π).injective e) (by decide))
    fun e => absurd ((Slot.relabel π).injective
      (e.trans (rfl : _ = Slot.relabel π (Slot.corner (1, 0)).swap))) (by decide)
  hyz h := (Y.eq_or_eq_swap h).elim
    (fun e => absurd ((Slot.relabel π).injective e) (by decide))
    fun e => absurd ((Slot.relabel π).injective
      (e.trans (rfl : _ = Slot.relabel π (Slot.corner (2, 0)).swap))) (by decide)
  hzx h := (Y.eq_or_eq_swap h).elim
    (fun e => absurd ((Slot.relabel π).injective e) (by decide))
    fun e => absurd ((Slot.relabel π).injective
      (e.trans (rfl : _ = Slot.relabel π (Slot.corner (0, 0)).swap))) (by decide)
  hp := by
    rw [α_innerLeg, ← Slot.relabel_other]
    rfl
  hq := by
    rw [show Y.innerLeg (Slot.relabel π (Slot.corner (1, 0))) - 1 =
        Y.innerLeg (Slot.relabel π (Slot.corner (1, 3))) by
      rw [hπ 1 3 rfl, sub_eq_add_neg]; rfl, ← Y.cross_corner 1 3, α_innerLeg,
      ← Slot.relabel_other]
    rfl
  hr := by
    rw [show Y.innerLeg (Slot.relabel π (Slot.corner (2, 0))) - 1 =
        Y.innerLeg (Slot.relabel π (Slot.corner (2, 3))) by
      rw [hπ 2 3 rfl, sub_eq_add_neg]; rfl, ← Y.cross_corner 2 3, α_innerLeg,
      ← Slot.relabel_other, ← hπ 0 1 rfl, ← Y.cross_corner 0 1]
    rfl

variable (hπ : Y.IsRound π)

/-- The triangle is layered, as the over relation follows the indices of the arcs. -/
lemma triangle_layered : (Y.triangle hπ).Layered := by
  simp only [Triangle.Layered, triangle, ← Nat.mod_two_ne_one, ne_eq, innerLeg_mod_two]
  change ¬((π 2 < π 0 ∧ π 1 < π 2 ∧ ¬ π 1 < π 0) ∨ (¬ π 2 < π 0 ∧ ¬ π 1 < π 2 ∧ π 1 < π 0))
  omega

/-- The crossing of a leg in local coordinates. -/
lemma fst_loc (a : Fin 3 × ZMod 4) :
    ((Y.triangle hπ).loc a).1 = (Y.pass (Slot.relabel π (Slot.corner a))).cross := by
  obtain ⟨i, k⟩ := a
  rw [cross_corner]
  fin_cases i <;> rfl

/-- The pass and direction of a leg in local coordinates. -/
lemma legEquiv_loc (a : Fin 3 × ZMod 4) :
    legEquiv D ((Y.triangle hπ).loc a) = (Y.pass (Slot.relabel π (Slot.corner a)),
      xor (Triangle.srcF a) (Y.first (Slot.relabel π (Slot.corner a)))) := by
  have hin : ∀ i k, Triangle.srcF (i, k) = false → legEquiv D ((Y.triangle hπ).loc (i, k)) =
      (Y.pass (Slot.relabel π (Slot.corner (i, k))),
        Y.first (Slot.relabel π (Slot.corner (i, k)))) := by
    intro i k hk
    refine (legEquiv D).eq_symm_apply.1 (Prod.ext (Y.fst_loc hπ (i, k)) ?_)
    refine Eq.trans ?_ (hπ i k hk).symm
    fin_cases i <;> rfl
  obtain ⟨i, k⟩ := a
  cases hk : Triangle.srcF (i, k)
  · simpa using hin i k hk
  obtain ⟨hk', hc⟩ := (by decide : ∀ i k, Triangle.srcF (i, k) = true →
    Triangle.srcF (i, k + 2) = false ∧ Slot.corner (i, k + 2) = Slot.corner (i, k)) i k hk
  have h := hin i (k + 2) hk'
  rw [hc, loc_add_two _ (i, k)] at h
  have h' := Prod.ext_iff.1 ((leg_add_two ((Y.triangle hπ).loc (i, k)).1
    ((Y.triangle hπ).loc (i, k)).2).symm.trans h)
  refine Prod.ext h'.1 ?_
  rw [Bool.true_xor]
  exact (Bool.not_not _).symm.trans (congrArg Bool.not h'.2)

/-- On passes the slot map of the triangle is the exchange. -/
lemma legEquiv_slot (d : (code D).C × ZMod 4) :
    legEquiv D ((Y.triangle hπ).slot d) = Prod.map Y.exchange id (legEquiv D d) := by
  cases hd : (Y.triangle hπ).unloc d with
  | some a =>
    rw [← Triangle.loc_of_unloc _ hd, slot_loc, legEquiv_loc, legEquiv_loc]
    obtain ⟨hc, hs⟩ := (by decide : ∀ a, Slot.corner (Triangle.slotF a) = (Slot.corner a).other ∧
      Triangle.srcF (Triangle.slotF a) = !Triangle.srcF a) a
    simp [hc, hs, Slot.relabel_other, exchange_pass, first_other]
  | none =>
    rw [slot_of_none _ d hd]
    refine Prod.ext (Y.exchange_of_not_mem fun hK => ?_).symm rfl
    obtain ⟨s, hs⟩ := Y.exists_pass_eq hK
    obtain ⟨a, ha⟩ := (by decide : ∀ s, ∃ a, Slot.corner a = s) ((Slot.relabel π).symm s)
    have h : d.1 = ((Y.triangle hπ).loc a).1 := by
      rw [fst_loc, ha, Equiv.apply_symm_apply, hs, fst_eq_cross]
    unfold Triangle.loc at h
    unfold Triangle.unloc at hd
    split_ifs at h hd with h₁ h₂

end TriangleArcs

/-- An agreement outside `K` of two diagrams with three arcs there that match end to end and are
met in opposite orders. -/
structure MatchedArcs (Y : TriangleArcs K D) (Y' : TriangleArcs K D') extends
    Agreement K D D' where
  comp_eq : ∀ k, σ (Y.c k) = Y'.c k
  /-- The whole turns by which each arc is moved. -/
  turns : Fin 3 → ℤ
  first_eq : ∀ k, φ (Y.c k) (Y.a k) = Y'.a k + turns k
  last_eq : ∀ k, φ (Y.c k) (Y.b k) = Y'.b k + turns k
  reversed : ∀ s, Y'.first s = !Y.first s

/-- A triangle move matches the arcs and reverses the orders on them. -/
lemma IsTriangleMove.nonempty_matchedArcs (h : D.IsTriangleMove K D') :
    ∃ Y Y', Nonempty (MatchedArcs (K := K) (D := D) (D' := D') Y Y') := by
  obtain ⟨hdisc, hiso, hT, hT', c, a, b, c', a', b', hL, hL', hmatch⟩ := h
  obtain ⟨m⟩ : Nonempty (Agreement K D D') := hiso.elim (·.nonempty_agreement)
    fun h => h.nonempty_agreement.map Agreement.symm
  have hK : IsClosed K := TangencyArcs.isClosed_of_disc hdisc
  obtain ⟨Y, rfl, rfl, rfl⟩ := exists_triangleArcs hK hT hL
  obtain ⟨Y', rfl, rfl, rfl⟩ := exists_triangleArcs hK hT' hL'
  have hend : ∀ k s s', s' ∈ Icc (Y'.a k) (Y'.b k) → (D.toFun (Y.c k) s).1 ∈ frontier K →
      (D.toFun (Y.c k) s).1 = (D'.toFun (Y'.c k) s').1 →
      m.σ (Y.c k) = Y'.c k ∧ ∃ n : ℤ, m.φ (Y.c k) s = s' + n := by
    intro k s s' hs' hf he
    obtain ⟨hc, n, hn⟩ := D'.eq _ _ _ _ (Y'.toFun_eq_of_fst_eq hK hs' (he ▸ hf)
      ((congrArg Prod.fst (m.outside _ _ hf.2)).trans he))
    exact ⟨hc, -n, by push_cast; linarith⟩
  choose hc n hn using fun k => hend k _ _ (left_mem_Icc.2 (Y'.arc k).1.le)
    (Y.arc k).2.2.1 (hmatch k).1
  choose _ n' hn' using fun k => hend k _ _ (right_mem_Icc.2 (Y'.arc k).1.le)
    (Y.arc k).2.2.2.1 (hmatch k).2.1
  have hturns : ∀ k, n' k = n k := by
    intro k
    have h₁ := (m.mono (Y.c k)) (Y.arc k).1
    have h₂ := (m.mono (Y.c k)) (Y.arc k).2.1
    rw [m.shift, hn, hn'] at h₂
    rw [hn, hn'] at h₁
    have h₃ : (n' k : ℝ) < n k + 1 := by linarith [(Y'.arc k).1]
    have h₄ : (n k : ℝ) < n' k + 1 := by linarith [(Y'.arc k).2.1]
    have : n' k < n k + 1 := by exact_mod_cast h₃
    have : n k < n' k + 1 := by exact_mod_cast h₄
    omega
  refine ⟨Y, Y', ⟨⟨m, hc, n, hn, fun k => hturns k ▸ hn' k, fun s => ?_⟩⟩⟩
  have hmem : ∀ {E : PlaneDiagram} (Z : TriangleArcs K E) {k l : Fin 3}, k ≠ l →
      Z.meet k l ∈ Icc (Z.a k) (Z.b k) ∧ (E.toFun (Z.c k) (Z.meet k l)).1 ∈
        (fun t => (E.toFun (Z.c l) t).1) '' Icc (Z.a l) (Z.b l) := fun {E} Z {k l} hkl =>
    ⟨Ioo_subset_Icc_self (Z.meet_mem k l hkl), _,
      Ioo_subset_Icc_self (Z.meet_mem l k hkl.symm), (Z.meet_eq k l hkl).symm⟩
  have h := (hmatch s.1.1).2.2 s.other.1.2 s.1.2 s.other.2 s.2
    ((by decide : ∀ s : Slot, s.other.1.2 ≠ s.1.2) s) _ (hmem Y s.other.2).1 _ (hmem Y s.2).1
    _ (hmem Y' s.other.2).1 _ (hmem Y' s.2).1 (hmem Y s.other.2).2 (hmem Y s.2).2
    (hmem Y' s.other.2).2 (hmem Y' s.2).2
  rw [← Y.first_other, TriangleArcs.first, TriangleArcs.first, Slot.other_other]
  exact decide_eq_decide.2 h.symm

namespace MatchedArcs

variable {Y : TriangleArcs K D} {Y' : TriangleArcs K D'} (m : MatchedArcs Y Y')

/-- The bijection of passes that keeps crossings. -/
noncomputable def passEquiv : Pass D ≃ Pass D' :=
  Y.split.symm.trans (((Equiv.refl Slot).sumCongr m.outPasses).trans Y'.split)

/-- A slot corresponds to the same slot. -/
lemma passEquiv_pass (s : Slot) : m.passEquiv (Y.pass s) = Y'.pass s := by
  rw [← TriangleArcs.split_inl, passEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- A pass off `K` corresponds to its image. -/
lemma passEquiv_of_not_mem {p : Pass D} (hp : p.pt.1 ∉ K) : m.passEquiv p = m.image p hp := by
  show m.passEquiv (Y.split (Sum.inr ⟨p, hp⟩)) = m.image p hp
  rw [passEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The components correspond. -/
lemma comp_passEquiv (p : Pass D) : (m.passEquiv p).comp = m.σ p.comp := by
  obtain ⟨s | q, rfl⟩ := Y.split.surjective p
  · rw [TriangleArcs.split_inl, passEquiv_pass]
    exact (m.comp_eq s.1.1).symm
  · rw [TriangleArcs.split_inr, m.passEquiv_of_not_mem q.2]
    rfl

/-- Over passes correspond to over passes. -/
lemma over_passEquiv (p : Pass D) : (m.passEquiv p).over = p.over := by
  obtain ⟨s | q, rfl⟩ := Y.split.surjective p
  · rw [TriangleArcs.split_inl, passEquiv_pass, Y.over_pass, Y'.over_pass]
  · rw [TriangleArcs.split_inr, m.passEquiv_of_not_mem q.2, m.over_image]

/-- Partners correspond to partners. -/
lemma passEquiv_partner (p : Pass D) : m.passEquiv (partner D p) = partner D' (m.passEquiv p) := by
  obtain ⟨s | q, rfl⟩ := Y.split.surjective p
  · rw [TriangleArcs.split_inl, Y.partner_pass, passEquiv_pass, passEquiv_pass, Y'.partner_pass]
  · rw [TriangleArcs.split_inr, m.passEquiv_of_not_mem q.2,
      m.passEquiv_of_not_mem (Agreement.partner_not_mem q.2), m.image_partner q.2]

include m in
/-- Matched arcs have the same ends, in the same direction. -/
lemma sameEnds (k : Fin 3) : (Y.three.A k).SameEnds (Y'.three.A k) := by
  have h : ∀ t t', m.φ (Y.c k) t = t' + m.turns k → (D.toFun (Y.c k) t).1 ∈ frontier K →
      (D.toFun (Y.c k) t).1 = (D'.toFun (Y'.c k) t').1 := fun t t' he hf => by
    rw [← toFun_add_turns (Y'.c k) t' (m.turns k), ← he, ← m.comp_eq, m.outside _ _ hf.2]
  exact ⟨h _ _ (m.first_eq k) (Y.arc k).2.2.1, h _ _ (m.last_eq k) (Y.arc k).2.2.2.1⟩

include m in
/-- The crossings in `K` keep their signs. -/
lemma ε_pass_eq (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) (s : Slot) :
    ε (Y'.pass s).cross = ε (Y.pass s).cross := by
  wlog h : s.1.1 < s.1.2 generalizing s
  · rw [← Y.cross_pass_swap, ← Y'.cross_pass_swap]
    exact this s.swap (lt_of_le_of_ne (not_lt.1 h) s.2.symm)
  refine Units.ext ?_
  rw [Y.ε_pass h, Y'.ε_pass h, neg_inj]
  exact (A3.sgn_single_eq hK (Y.three.transverse _ _ s.2) (Y'.three.transverse _ _ s.2)
    (Y.three.apart _ _ s.2) (m.sameEnds _) (m.sameEnds _) (Y.three.single _ _ h)
    (Y'.three.single _ _ h)).symm

/-- Corresponding crossings have one sign. -/
lemma ε_passEquiv (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) (p : Pass D) :
    ε (m.passEquiv p).cross = ε p.cross := by
  obtain ⟨s | q, rfl⟩ := Y.split.surjective p
  · rw [TriangleArcs.split_inl, passEquiv_pass, m.ε_pass_eq hK]
  rw [TriangleArcs.split_inr]
  have ho : (overPass q.1.cross).pt.1 ∉ K := by
    rw [← Pass.cross_val, cross_overPass]
    exact q.2
  have hc : (m.passEquiv q.1).cross = (m.passEquiv (overPass q.1.cross)).cross := by
    cases h : q.1.over
    · rw [eq_underPass h, underPass, passEquiv_partner, cross_partner, ← underPass,
        cross_underPass]
    · rw [← eq_overPass h]
  rw [hc, m.passEquiv_of_not_mem ho, m.ε_image (TangencyArcs.isClosed_of_disc hK) ho]

/-- The reparametrisation commutes with whole turns. -/
lemma φ_add_int (i : Fin D.n) (t : ℝ) (n : ℤ) : m.φ i (t + n) = m.φ i t + n :=
  phi_add_int (fun i => (m.φ i).toEquiv) m.shift i t n

/-- The lift of the time of the image of a pass under the bijection keeping successors. -/
noncomputable def lift : Slot ⊕ {p : Pass D // p.pt.1 ∉ K} → ℝ
  | .inl s => Y'.meet s.1.1 s.other.1.2 + m.turns s.1.1 - ⌊Y.meet s.1.1 s.1.2⌋
  | .inr q => m.φ q.1.comp q.1.t

/-- Lifted times on a translate of an arc stay on the translate of its image. -/
lemma lift_inl_mem (s : Slot) (n : ℤ) :
    m.lift (Sum.inl s) + n ∈ Ioo
      (m.φ (Y.c s.1.1) (Y.a s.1.1 + (n - ⌊Y.meet s.1.1 s.1.2⌋ : ℤ)))
      (m.φ (Y.c s.1.1) (Y.b s.1.1 + (n - ⌊Y.meet s.1.1 s.1.2⌋ : ℤ))) := by
  rw [φ_add_int, φ_add_int, m.first_eq, m.last_eq]
  have h : Y'.meet s.1.1 s.other.1.2 ∈ Ioo (Y'.a s.1.1) (Y'.b s.1.1) :=
    Y'.meet_mem _ _ s.other.2
  simp only [lift]
  push_cast
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The lifted times are in the order of the old ones. -/
lemma lift_lt_lift (hK : IsClosed K) (x y : Slot ⊕ {p : Pass D // p.pt.1 ∉ K}) (n : ℤ)
    (hc : (Y.split y).comp = (Y.split x).comp) (h : (Y.split x).t < (Y.split y).t + n) :
    m.lift x < m.lift y + n := by
  -- a slot lies on a translate of its arc, and a pass off `K` on none
  have hslot : ∀ (s : Slot) (j : ℤ), (Y.pass s).t + j ∈ Ioo
      (Y.a s.1.1 + (j - ⌊Y.meet s.1.1 s.1.2⌋ : ℤ))
      (Y.b s.1.1 + (j - ⌊Y.meet s.1.1 s.1.2⌋ : ℤ)) := fun s j => by
    have := Y.meet_mem _ _ s.2
    rw [Y.t_pass]
    push_cast
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hout : ∀ (q : {p : Pass D // p.pt.1 ∉ K}) (j : ℤ) k (i : ℤ), q.1.comp = Y.c k →
      q.1.t + j ∉ Icc (Y.a k + i) (Y.b k + i) := fun q j k i hq hmem => by
    have := Y.toFun_mem hK hmem
    rw [← hq, toFun_add_turns] at this
    exact q.2 this
  rcases x with s | p <;> rcases y with s' | q
  · have hx := hslot s 0
    have hy := hslot s' n
    have hθ := m.lift_inl_mem s 0
    have hθ' := m.lift_inl_mem s' n
    simp only [Int.cast_zero, add_zero, TriangleArcs.split_inl] at hx hθ h
    have hc' : Y.c s'.1.1 = Y.c s.1.1 := hc
    by_cases hb : Y.b s.1.1 + (0 - ⌊Y.meet s.1.1 s.1.2⌋ : ℤ) <
        Y.a s'.1.1 + (n - ⌊Y.meet s'.1.1 s'.1.2⌋ : ℤ)
    · rw [hc'] at hθ'
      linarith [hθ.2, hθ'.1, m.mono (Y.c s.1.1) hb]
    obtain ⟨hk, hj⟩ := Y.eq_of_common hc'.symm
      (v := max (Y.a s.1.1 + (0 - ⌊Y.meet s.1.1 s.1.2⌋ : ℤ))
        (Y.a s'.1.1 + (n - ⌊Y.meet s'.1.1 s'.1.2⌋ : ℤ)))
      ⟨le_max_left _ _, max_le (by linarith [hx.1, hx.2]) (not_lt.1 hb)⟩
      ⟨le_max_right _ _, max_le (by linarith [hx.1, hy.2]) (by linarith [hy.1, hy.2])⟩
    have hj' : (0 : ℝ) - ⌊Y.meet s.1.1 s.1.2⌋ = n - ⌊Y.meet s'.1.1 s'.1.2⌋ := by
      exact_mod_cast hj
    rw [Y.t_pass, Y.t_pass] at h
    rcases Slot.eq_or_eq_other hk with rfl | rfl
    · linarith
    have hfirst : Y.first s = true := decide_eq_true (by linarith)
    have hrev : Y'.first s = false := by rw [m.reversed, hfirst]; rfl
    have hlt := lt_of_le_of_ne (not_lt.1 (of_decide_eq_false hrev))
      (Y'.meet_ne s.other.2 s.2 ((by decide : ∀ s : Slot, s.other.1.2 ≠ s.1.2) s))
    simp only [lift, Slot.other_other]
    change Y'.meet s.1.1 s.other.1.2 + m.turns s.1.1 - _ <
      Y'.meet s.1.1 s.1.2 + m.turns s.1.1 - _ + _
    change Y'.meet s.1.1 s.other.1.2 < Y'.meet s.1.1 s.1.2 at hlt
    linarith
  · have hx := hslot s 0
    have hθ := m.lift_inl_mem s 0
    simp only [Int.cast_zero, add_zero, TriangleArcs.split_inl, TriangleArcs.split_inr] at hx hθ h
    have hc' : q.1.comp = Y.c s.1.1 := hc
    have hb : Y.b s.1.1 + (0 - ⌊Y.meet s.1.1 s.1.2⌋ : ℤ) < q.1.t + n :=
      not_le.1 fun hle => hout q n _ _ hc' ⟨by linarith [hx.1], hle⟩
    simp only [lift] at hθ ⊢
    rw [hc', ← φ_add_int]
    linarith [hθ.2, m.mono (Y.c s.1.1) hb]
  · have hy := hslot s' n
    have hθ' := m.lift_inl_mem s' n
    simp only [TriangleArcs.split_inl, TriangleArcs.split_inr] at h
    have hc' : p.1.comp = Y.c s'.1.1 := hc.symm
    have ha : p.1.t < Y.a s'.1.1 + (n - ⌊Y.meet s'.1.1 s'.1.2⌋ : ℤ) :=
      not_le.1 fun hle => hout p 0 s'.1.1 (n - ⌊Y.meet s'.1.1 s'.1.2⌋) hc'
        (by rw [Int.cast_zero, add_zero]; exact ⟨hle, by linarith [hy.2]⟩)
    simp only [lift] at hθ' ⊢
    rw [hc']
    linarith [hθ'.1, m.mono (Y.c s'.1.1) ha]
  · simp only [TriangleArcs.split_inr] at hc h
    simp only [lift]
    rw [hc, ← φ_add_int]
    exact m.mono _ h

/-- The bijection that exchanges the slots keeps successors. -/
lemma exchange_passEquiv_succ (hK : IsClosed K) (p : Pass D) :
    (Y.exchange.trans m.passEquiv) (succ D p) =
      succ D' ((Y.exchange.trans m.passEquiv) p) := by
  refine map_succ_of_lifts _ m.σ (fun r => m.lift (Y.split.symm r)) (fun r => ?_) (fun r => ?_)
    (fun r r' j hc h => ?_) p
  · rw [Equiv.trans_apply, comp_passEquiv]
    obtain ⟨s | q, rfl⟩ := Y.split.surjective r
    · rw [TriangleArcs.split_inl, Y.exchange_pass]
      rfl
    · rw [TriangleArcs.split_inr, Y.exchange_of_not_mem q.2]
  · obtain ⟨s | q, rfl⟩ := Y.split.surjective r
    · rw [Equiv.symm_apply_apply, TriangleArcs.split_inl, Equiv.trans_apply, Y.exchange_pass,
        m.passEquiv_pass]
      simp only [lift, add_sub_assoc, ← Int.cast_sub, Int.fract_add_intCast]
      rfl
    · rw [Equiv.symm_apply_apply, TriangleArcs.split_inr, Equiv.trans_apply,
        Y.exchange_of_not_mem q.2, m.passEquiv_of_not_mem q.2]
      rfl
  · exact m.lift_lt_lift hK _ _ j (by simpa using hc) (by simpa using h)

include m in
/-- The code after the move is that of the third Reidemeister move on the triangle. -/
lemma nonempty_oIso_r3 (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) {π : Equiv.Perm (Fin 3)}
    (hπ : Y.IsRound π) :
    Nonempty (OIso (orient D') ((orient D).r3 (Y.triangle hπ))) := by
  have hsucc := m.exchange_passEquiv_succ (TangencyArcs.isClosed_of_disc hK)
  have hkey : ∀ x, germα (Prod.map m.passEquiv id x) =
      Prod.map m.passEquiv id (Prod.map Y.exchange id (germα (Prod.map Y.exchange id x))) := by
    rintro ⟨p, b⟩
    have h := germα_map (Y.exchange.trans m.passEquiv) hsucc (Y.exchange p, b)
    simp only [Prod.map, id_eq, Equiv.trans_apply, Y.exchange_exchange] at h ⊢
    exact h
  let φ : (code D).C × ZMod 4 ≃ (code D').C × ZMod 4 :=
    (transferCross m.passEquiv m.over_passEquiv).prodCongr (Equiv.refl _)
  have hφ : ∀ d, legEquiv D' (φ d) = Prod.map m.passEquiv id (legEquiv D d) := fun d =>
    leg_transferCross m.passEquiv m.over_passEquiv m.passEquiv_partner (m.ε_passEquiv hK) d.1 d.2
  have hα : ∀ d, (code D').α (φ d) = φ ((Y.triangle hπ).r3α d) := by
    intro d
    have hr : (Y.triangle hπ).r3α d =
        (Y.triangle hπ).slot ((code D).α ((Y.triangle hπ).slot d)) := r3α_eq _ d
    apply (legEquiv D').injective
    rw [hr, legEquiv_α, hφ, hφ, hkey, Y.legEquiv_slot hπ, legEquiv_α, Y.legEquiv_slot hπ]
  exact ⟨OIso.symm (OIso.ofLegEquiv (o := (orient D).r3 (Y.triangle hπ)) (o' := orient D') φ hα
    (fun _ _ => rfl) (fun _ => Or.inl rfl)
    (freeCount_eq_of_equiv m.σ m.passEquiv m.comp_passEquiv)
    fun d => congrArg Prod.snd (hφ d))⟩

end MatchedArcs

/-- A triangle move leaves the oriented code or changes it by a third Reidemeister move on a
layered triangle. -/
theorem code_triangle (h : D.IsTriangleMove K D') :
    Nonempty (OIso (orient D) (orient D')) ∨ ∃ T : (code D).Triangle,
      T.Layered ∧ Nonempty (OIso (orient D') ((orient D).r3 T)) := by
  obtain ⟨Y, Y', ⟨m⟩⟩ := h.nonempty_matchedArcs
  obtain ⟨π, hπ⟩ := Y.exists_isRound h.1
  exact .inr ⟨Y.triangle hπ, Y.triangle_layered hπ, m.nonempty_oIso_r3 h.1 hπ⟩

end Khovanov.PlaneDiagram
