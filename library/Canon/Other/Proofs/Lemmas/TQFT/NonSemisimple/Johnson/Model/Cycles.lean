import Canon.Other.Proofs.Lemmas.Manifold.Graph.EdgeCycle
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Graph

/-!
# The cycles of the model graph

The spine and its mirror have a cycle round each hole, and the legs through two points make one
with the two lower coupons. A cycle gives a class on the complement of the graph in the sphere
whose value on the meridians of an arc is the number of times the cycle runs along the path of
the arc, read in the direction of the arc. Each circle gives the class linking it.

## Main definitions

* `Canon.JohnsonModel.dirSign`, `Canon.JohnsonModel.holeFlow`: directions and flows of arcs.

## Main results

* `Canon.JohnsonModel.exists_hom_holeCycle`, `Canon.JohnsonModel.exists_hom_pointCycle`,
  `Canon.JohnsonModel.exists_hom_ringCycle`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Fin.CommRing

namespace Canon.JohnsonModel

universe u v

variable {l : Layout} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (C : Colouring l κ) (B : Boxes C Coupon)

/-- Whether an arc runs along or against its path. -/
def dirSign (x : Arc l) : ℤ := if (arcEnd C x).2 then 1 else -1

/-- The flow along the paths of the cycle round a hole in the spine or in the mirror, which goes
up on the left. -/
def holeFlow (i : Fin l.genus) (m : Bool) : Arc l → ℤ
  | .inl (i', m') => if i'.1 = i ∧ m' = m then 1 else 0
  | .inr (.inl (s, m')) => if i.1 = l.pair ∧ m' = m then (if s then -1 else 1) else 0
  | .inr (.inr _) => 0

/-- Two points of coupons at one height and depth are on one coupon. -/
lemma coupon_eq_of_place {c c' : Fin 4} {p p' : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (hp' : p' ∈ Icc (0 : ℝ × ℝ) 1) {m : Bool} {X X' h : ℝ}
    (e : couponSquare l c p = place l m X h) (e' : couponSquare l c' p' = place l m X' h) :
    c = c' := by
  have hd := Layout.depth_pos
  have hc := Layout.three_le_holeAbscissa l.pair
  have hb := fun b => (l.upperBottom_mem b).1
  have ht := fun b => (Layout.lowerTop_mem b).2
  have e1 : couponSquare l c p 1 = couponSquare l c' p' 1 := by
    rw [e, e']; cases m <;> simp [place]
  have e2 : couponSquare l c p 2 = couponSquare l c' p' 2 := by
    rw [e, e', place_two, place_two]
  rcases couponSquare_mem (l := l) c hp with ⟨rfl, ⟨a, b⟩, z⟩ | ⟨rfl, ⟨a, b⟩, z⟩ |
    ⟨rfl, ⟨a, b⟩, z⟩ | ⟨rfl, ⟨a, b⟩, z⟩ <;>
  rcases couponSquare_mem (l := l) c' hp' with ⟨rfl, ⟨a', b'⟩, z'⟩ | ⟨rfl, ⟨a', b'⟩, z'⟩ |
    ⟨rfl, ⟨a', b'⟩, z'⟩ | ⟨rfl, ⟨a', b'⟩, z'⟩ <;>
  first
    | rfl
    | linarith [hb false, hb true, ht false, ht true]

/-- A circle gives the class that is one on its meridians and zero on those of all other
strands. -/
theorem exists_hom_ringCycle (i : Fin l.genus) :
    ∃ χ : singularHomology 1 ↥(toSphereThree '' (graph C B).1.image)ᶜ →+ ℤ,
      ∀ (e : (graph C B).1.Strand) (γ : C(Circle, ↥(toSphereThree '' (graph C B).1.image)ᶜ)),
        IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' (graph C B).1.image)
          (fun t => toSphereThree ((graph C B).1.curve e t)) ((graph C B).1.domain e) γ →
        χ (loopHomologyClass γ) = if e = .inl i then 1 else 0 :=
  (EmbeddedRibbonGraph.exists_hom_loopCycle (graph C B).1 i).imp fun _ h => h.2

/-- A cycle of distinct arcs, each with a direction along its path and joined to the next at one
height and depth, gives a class with its flow on the meridians. -/
theorem exists_hom_arcCycle {n : ℕ} [NeZero n] (arc : Fin n → Arc l) (along : Fin n → Bool)
    (hinj : Injective arc)
    (hjoin : ∀ k : Fin n, ∃ (m : Bool) (X X' h : ℝ),
      arcPath l (arc k) (runEnd (along k)) = place l m X h ∧
        arcPath l (arc (k + 1)) (runEnd (!along (k + 1))) = place l m X' h) :
    ∃ χ : singularHomology 1 ↥(toSphereThree '' (graph C B).1.image)ᶜ →+ ℤ,
      ∀ (e : (graph C B).1.Strand) (γ : C(Circle, ↥(toSphereThree '' (graph C B).1.image)ᶜ)),
        IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' (graph C B).1.image)
          (fun t => toSphereThree ((graph C B).1.curve e t)) ((graph C B).1.domain e) γ →
        χ (loopHomologyClass γ) = Sum.elim (fun _ => 0) (fun k => dirSign C (arcOf C B k) *
          ∑ q, if arc q = arcOf C B k then (if along q then 1 else -1) else 0) e := by
  classical
  let edge : Fin n → Fin (graph C B).1.numEdges := fun q => Fintype.equivFin (Arc l) (arc q)
  let fwd : Fin n → Bool := fun q => along q == (arcEnd C (arc q)).2
  have hof : ∀ q, arcOf C B (edge q) = arc q := fun q => Equiv.symm_apply_apply _ _
  have hval : ∀ q (τ : Bool), (graph C B).1.curve (.inr (edge q))
      (bif τ == (arcEnd C (arc q)).2 then 1 else 0) = arcPath l (arc q) (runEnd τ) := fun q τ => by
    show arcCore C (arcOf C B (edge q)) _ = _
    rw [hof, arcCore]
    cases (arcEnd C (arc q)).2 <;> cases τ <;> simp [runEnd]
  obtain ⟨α, χ, -, -, -, -, hχ, -⟩ := EmbeddedRibbonGraph.exists_hom_edgeCycle (graph C B).1 edge
    fwd ((Fintype.equivFin (Arc l)).injective.comp hinj) fun q => by
    obtain ⟨m, X, X', h, h₁, h₂⟩ := hjoin q
    obtain ⟨x, hx⟩ := exists_port_eq C B (arc q) (along q)
    obtain ⟨x', hx'⟩ := exists_port_eq C B (arc (q + 1)) (!along (q + 1))
    have hp := ((pieces C B).label x.1).portPoint_mem x.2
    have hp' := ((pieces C B).label x'.1).portPoint_mem x'.2
    have hc : x.1 = x'.1 :=
      coupon_eq_of_place hp hp' (hx.symm.trans h₁) (hx'.symm.trans h₂)
    refine ⟨x.1, _, hp, _, hp', hx.symm.trans ?_, ?_⟩
    · rw [← hval]
      exact congrArg _ (by
        cases ha : along q <;> cases hd : (arcEnd C (arc q)).2 <;> simp [fwd, ha, hd])
    · rw [hc]
      refine hx'.symm.trans ?_
      rw [← hval]
      exact congrArg _ (by
        cases ha : along (q + 1) <;> cases hd : (arcEnd C (arc (q + 1))).2 <;> simp [fwd, ha, hd])
  refine ⟨χ, fun e γ hγ => ?_⟩
  obtain ⟨h1, h0⟩ := hχ e γ hγ
  rcases e with i | k
  · exact h0 fun q => Sum.inl_ne_inr
  show _ = dirSign C (arcOf C B k) * _
  by_cases hk : ∃ q, edge q = k
  · obtain ⟨q, rfl⟩ := hk
    rw [h1 q rfl, hof, Finset.sum_eq_single q (fun b _ hb => if_neg fun e => hb (hinj e))
      (fun h => absurd (Finset.mem_univ q) h), if_pos rfl, dirSign]
    cases ha : along q <;> cases hd : (arcEnd C (arc q)).2 <;> simp [fwd, ha, hd]
  · rw [h0 fun q e => hk ⟨q, (Sum.inr.inj e).symm⟩]
    refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ => if_neg fun e => hk ⟨q, ?_⟩)).symm
    exact (congrArg (Fintype.equivFin (Arc l)) e).trans (Equiv.apply_symm_apply _ k)

/-- The cycle round a hole in the spine or in the mirror gives the class of its flow. -/
theorem exists_hom_holeCycle (i : Fin l.genus) (m : Bool) :
    ∃ χ : singularHomology 1 ↥(toSphereThree '' (graph C B).1.image)ᶜ →+ ℤ,
      ∀ (e : (graph C B).1.Strand) (γ : C(Circle, ↥(toSphereThree '' (graph C B).1.image)ᶜ)),
        IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' (graph C B).1.image)
          (fun t => toSphereThree ((graph C B).1.curve e t)) ((graph C B).1.domain e) γ →
        χ (loopHomologyClass γ) = Sum.elim (fun _ => 0)
          (fun k => dirSign C (arcOf C B k) * holeFlow i m (arcOf C B k)) e := by
  classical
  rcases eq_or_ne i.1 l.pair with hi | hi
  · obtain ⟨χ, hχ⟩ := exists_hom_arcCycle C B ![.inr (.inl (false, m)), .inr (.inl (true, m))]
      ![true, false] (by intro a b; fin_cases a <;> fin_cases b <;> simp) fun k => by
      fin_cases k
      · exact ⟨m, _, _, _, (isPortOf_rise C false m true).1, (isPortOf_rise C true m true).1⟩
      · exact ⟨m, _, _, _, (isPortOf_rise C true m false).1, (isPortOf_rise C false m false).1⟩
    refine ⟨χ, fun e γ hγ => (hχ e γ hγ).trans ?_⟩
    rcases e with j | k
    · rfl
    refine congrArg (dirSign C (arcOf C B k) * ·) ?_
    rw [Fin.sum_univ_two]
    rcases arcOf C B k with ⟨⟨i', hi'⟩, m'⟩ | ⟨s, m'⟩ | j <;> simp [holeFlow, hi]
    · exact fun h => absurd (h ▸ hi) hi'
    · cases s <;> simp [eq_comm]
  · obtain ⟨χ, hχ⟩ := exists_hom_arcCycle C B (fun _ : Fin 1 => .inl (⟨i, hi⟩, m))
      (fun _ => true) (fun a b _ => Subsingleton.elim a b) fun k =>
        ⟨m, _, _, _, (isPortOf_loop C hi m true).1, (isPortOf_loop C hi m false).1⟩
    refine ⟨χ, fun e γ hγ => (hχ e γ hγ).trans ?_⟩
    rcases e with j | k
    · rfl
    refine congrArg (dirSign C (arcOf C B k) * ·) ?_
    rcases arcOf C B k with ⟨⟨i', hi'⟩, m'⟩ | ⟨s, m'⟩ | j <;> simp [holeFlow, hi, eq_comm]

/-- The legs through two points make a cycle: up the first and down the second. For one point
taken twice the class is zero. -/
theorem exists_hom_pointCycle (j j' : Fin l.points) :
    ∃ χ : singularHomology 1 ↥(toSphereThree '' (graph C B).1.image)ᶜ →+ ℤ,
      ∀ (e : (graph C B).1.Strand) (γ : C(Circle, ↥(toSphereThree '' (graph C B).1.image)ᶜ)),
        IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' (graph C B).1.image)
          (fun t => toSphereThree ((graph C B).1.curve e t)) ((graph C B).1.domain e) γ →
        χ (loopHomologyClass γ) = Sum.elim (fun _ => 0) (fun k => dirSign C (arcOf C B k) *
          ((if arcOf C B k = .inr (.inr j) then 1 else 0) -
            if arcOf C B k = .inr (.inr j') then 1 else 0)) e := by
  classical
  rcases eq_or_ne j j' with rfl | hjj
  · exact ⟨0, fun e γ _ => by rcases e with i | k <;> simp⟩
  obtain ⟨χ, hχ⟩ := exists_hom_arcCycle C B ![.inr (.inr j), .inr (.inr j')] ![true, false]
    (by intro a b; fin_cases a <;> fin_cases b <;> simp [hjj, hjj.symm]) fun k => by
    fin_cases k
    · exact ⟨true, _, _, _, (isPortOf_point C j true).1, (isPortOf_point C j' true).1⟩
    · exact ⟨false, _, _, _, (isPortOf_point C j' false).1, (isPortOf_point C j false).1⟩
  refine ⟨χ, fun e γ hγ => (hχ e γ hγ).trans ?_⟩
  rcases e with i | k
  · rfl
  refine congrArg (dirSign C (arcOf C B k) * ·) ?_
  rw [Fin.sum_univ_two]
  rcases eq_or_ne (arcOf C B k) (.inr (.inr j)) with h | h
  · simp [h, hjj, hjj.symm]
  rcases eq_or_ne (arcOf C B k) (.inr (.inr j')) with h' | h'
  · simp [h', hjj, hjj.symm]
  · simp [h, h', h.symm, h'.symm]

end Canon.JohnsonModel

end
