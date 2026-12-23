import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.Consecutive
import Canon.Other.Proofs.Lemmas.Skein.Stated.Lift

/-!
# Removing the ends on one boundary edge

Stack above a tangle an arc that has one end on a boundary edge and take this end and the highest
end of the tangle there: the boundary relation gives a combination of the products of the arc with
the tangle in the two states at the end as a tangle with one end fewer on the edge. So two algebra
maps into a ring without zero divisors that agree on the tangles without ends on the edge and on
the arc, with values on the arc triangular in its two signs, are equal.

## Main results

* `Canon.Skein.StatedTangle.exists_mk_swap_stack`: one end fewer.
* `Canon.Skein.StatedSkeinAlgebra.algHom_ext_of_endsOn`: equality of algebra maps.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

lemma endPoint_stack_left (P T : StatedTangle F) (i : Fin P.numArcs) (b : Bool) :
    (P.stack T).endPoint (Fin.castAdd T.numArcs i, b) =
      heightMap (1 / 2) (1 / 2) (P.endPoint (i, b)) :=
  congrFun (Fin.append_left (fun i t => heightMap (1 / 2) (1 / 2) (P.arc i t))
    (fun i t => heightMap (1 / 2) 0 (T.arc i t)) i) _

lemma endPoint_stack_right (P T : StatedTangle F) (i : Fin T.numArcs) (b : Bool) :
    (P.stack T).endPoint (Fin.natAdd P.numArcs i, b) =
      heightMap (1 / 2) 0 (T.endPoint (i, b)) :=
  congrFun (Fin.append_right (fun i t => heightMap (1 / 2) (1 / 2) (P.arc i t))
    (fun i t => heightMap (1 / 2) 0 (T.arc i t)) i) _

lemma state_stack_left (P T : StatedTangle F) (i : Fin P.numArcs) (b : Bool) :
    (P.stack T).state (Fin.castAdd T.numArcs i, b) = P.state (i, b) :=
  congrFun (Fin.append_left (fun i b => P.state (i, b)) (fun i b => T.state (i, b)) i) b

lemma state_stack_right (P T : StatedTangle F) (i : Fin T.numArcs) (b : Bool) :
    (P.stack T).state (Fin.natAdd P.numArcs i, b) = T.state (i, b) :=
  congrFun (Fin.append_right (fun i b => P.state (i, b)) (fun i b => T.state (i, b)) i) b

variable [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F) {R : Type*} [CommRing R] (u : Rˣ)

/-- If the only end of the upper tangle on an edge is `-` and the top end of the lower one there is
`+`, exchanging the two signs in the stack costs a tangle with one end fewer on that edge than the
lower tangle. -/
theorem exists_mk_swap_stack (P T : StatedTangle F) {p : P.End} {q : T.End}
    (hpq : SameBoundaryEdge (T.endPoint q).proj.1 (P.endPoint p).proj.1)
    (honly : ∀ r, SameBoundaryEdge (T.endPoint q).proj.1 (P.endPoint r).proj.1 → r = p)
    (htop : ∀ r, SameBoundaryEdge (T.endPoint q).proj.1 (T.endPoint r).proj.1 →
      (T.endPoint r).height ≤ (T.endPoint q).height)
    (hp : P.state p = -1) (hq : T.state q = 1) :
    ∃ β : StatedTangle F,
      β.endsOn (T.endPoint q).proj.1 < T.endsOn (T.endPoint q).proj.1 ∧
      StatedSkeinAlgebra.mk o u (P.stack T) = (u : R) ^ 4 • StatedSkeinAlgebra.mk o u
          ((⟨P.toTangle, update P.state p 1⟩ : StatedTangle F).stack
            ⟨T.toTangle, update T.state q (-1)⟩) +
        (↑u⁻¹ : R) • StatedSkeinAlgebra.mk o u β := by
  obtain ⟨i₀, b₀⟩ := p
  obtain ⟨j₀, c₀⟩ := q
  have trans : ∀ {x y z : F}, SameBoundaryEdge x y → SameBoundaryEdge y z →
      SameBoundaryEdge x z := fun {x y z} h h' => by
    unfold SameBoundaryEdge at h h' ⊢
    rw [connectedComponentIn_eq h]
    exact h'
  set e := (T.endPoint (j₀, c₀)).proj.1
  have hcases : ∀ w : (P.stack T).End, SameBoundaryEdge e ((P.stack T).endPoint w).proj.1 →
      w = (Fin.castAdd T.numArcs i₀, b₀) ∨ ∃ j c, w = (Fin.natAdd P.numArcs j, c) ∧
        SameBoundaryEdge e (T.endPoint (j, c)).proj.1 := by
    rintro ⟨k, c⟩ h
    induction k using Fin.addCases with
    | left k =>
      rw [endPoint_stack_left] at h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (honly (k, c) h)
      exact .inl rfl
    | right k =>
      rw [endPoint_stack_right] at h
      exact .inr ⟨k, c, rfl, h⟩
  have hab : (P.stack T).toTangle.IsAbove (Fin.natAdd P.numArcs j₀, c₀)
      (Fin.castAdd T.numArcs i₀, b₀) := by
    rw [Tangle.IsAbove, endPoint_stack_left, endPoint_stack_right]
    refine ⟨hpq, ?_⟩
    have h0 : 0 < (P.endPoint (i₀, b₀)).height :=
      (P.isTangleBand.arc_height i₀ (endTime b₀) (by cases b₀ <;> simp [endTime])).1
    have h1 : (T.endPoint (j₀, c₀)).height < 1 :=
      (T.isTangleBand.arc_height j₀ (endTime c₀) (by cases c₀ <;> simp [endTime])).2
    show 1 / 2 * (T.endPoint (j₀, c₀)).height + 0 < 1 / 2 * (P.endPoint (i₀, b₀)).height + 1 / 2
    linarith
  have hgap : ∀ r, (P.stack T).toTangle.IsAbove (Fin.natAdd P.numArcs j₀, c₀) r →
      ¬(P.stack T).toTangle.IsAbove r (Fin.castAdd T.numArcs i₀, b₀) := by
    intro r h₁ h₂
    have h₁' := h₁.1
    rw [endPoint_stack_right] at h₁'
    rcases hcases r h₁' with rfl | ⟨j, c, rfl, hjc⟩
    · exact lt_irrefl _ h₂.2
    · have h := h₁.2
      rw [endPoint_stack_right, endPoint_stack_right] at h
      have h' : 1 / 2 * (T.endPoint (j₀, c₀)).height + 0 <
          1 / 2 * (T.endPoint (j, c)).height + 0 := h
      linarith [htop (j, c) hjc]
  obtain ⟨β, g, hg, hgz, -, hmk⟩ := StatedSkeinAlgebra.exists_mk_swap_of_consecutive o u
    (P.stack T) _ _ hab ((state_stack_right P T j₀ c₀).trans hq)
    ((state_stack_left P T i₀ b₀).trans hp) hgap
  have hswap : (⟨(P.stack T).toTangle, (P.stack T).state ∘ Equiv.swap
      (Fin.natAdd P.numArcs j₀, c₀) (Fin.castAdd T.numArcs i₀, b₀)⟩ : StatedTangle F) =
      (⟨P.toTangle, update P.state (i₀, b₀) 1⟩ : StatedTangle F).stack
        ⟨T.toTangle, update T.state (j₀, c₀) (-1)⟩ := by
    refine congrArg (StatedTangle.mk (P.stack T).toTangle) (funext ?_)
    rintro ⟨k, c⟩
    induction k using Fin.addCases with
    | left k =>
      refine Eq.trans ?_ (state_stack_left (⟨P.toTangle, update P.state (i₀, b₀) 1⟩ :
        StatedTangle F) ⟨T.toTangle, update T.state (j₀, c₀) (-1)⟩ k c).symm
      show (P.stack T).state (Equiv.swap _ _ _) = update P.state (i₀, b₀) 1 (k, c)
      by_cases h : (k, c) = (i₀, b₀)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        rw [Equiv.swap_apply_right, state_stack_right, update_self, hq]
      · rw [Equiv.swap_apply_of_ne_of_ne, state_stack_left, update_of_ne h]
        · intro h'
          have := congrArg (fun w : (P.stack T).End => (w.1 : ℕ)) h'
          simp at this
          omega
        · intro h'
          obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
          exact h (Prod.ext (Fin.castAdd_injective _ _ h₁) h₂)
    | right k =>
      refine Eq.trans ?_ (state_stack_right (⟨P.toTangle, update P.state (i₀, b₀) 1⟩ :
        StatedTangle F) ⟨T.toTangle, update T.state (j₀, c₀) (-1)⟩ k c).symm
      show (P.stack T).state (Equiv.swap _ _ _) = update T.state (j₀, c₀) (-1) (k, c)
      by_cases h : (k, c) = (j₀, c₀)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        rw [Equiv.swap_apply_left, state_stack_left, update_self, hp]
      · rw [Equiv.swap_apply_of_ne_of_ne, state_stack_right, update_of_ne h]
        · intro h'
          obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
          exact h (Prod.ext (Fin.natAdd_injective _ _ h₁) h₂)
        · intro h'
          have := congrArg (fun w : (P.stack T).End => (w.1 : ℕ)) h'
          simp at this
          omega
  refine ⟨β, ?_, hswap ▸ hmk⟩
  have hz : ∀ z : {z : β.End // SameBoundaryEdge e (β.endPoint z).proj.1},
      ∃ r : {r : T.End // SameBoundaryEdge e (T.endPoint r).proj.1},
        g z.1 = (Fin.natAdd P.numArcs r.1.1, r.1.2) ∧ r.1 ≠ (j₀, c₀) := fun z => by
    have h := (hgz z.1).2.2.1
    have h' : SameBoundaryEdge e ((P.stack T).endPoint (g z.1)).proj.1 := by
      refine trans z.2 ?_
      unfold SameBoundaryEdge at h ⊢
      rw [← connectedComponentIn_eq h]
      exact (P.stack T).toTangle.sameBoundaryEdge_endPoint _
    rcases hcases _ h' with e' | ⟨j, c, e', hjc⟩
    · exact absurd e' (hgz z.1).2.1
    · exact ⟨⟨(j, c), hjc⟩, e', fun h₀ => (hgz z.1).1 (e'.trans
        (congrArg (fun r : T.End => ((Fin.natAdd P.numArcs r.1, r.2) : (P.stack T).End)) h₀))⟩
  choose f hf hfq using hz
  classical
  simp only [Tangle.endsOn, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem f (fun z z' h => Subtype.ext (hg ?_))
    (b := ⟨(j₀, c₀), T.toTangle.sameBoundaryEdge_endPoint _⟩) ?_
  · rw [hf z, hf z', h]
  · rintro ⟨z, hz⟩
    exact hfq z (congrArg Subtype.val hz)

end StatedTangle

namespace StatedSkeinAlgebra

variable [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F} {R : Type*} [CommRing R] {u : Rˣ}

/-- Two algebra maps into a ring without zero divisors are equal if they agree on the tangles
without ends on one edge and on an arc from that edge, with non-zero values on the arc for equal
signs and a zero value for one pair of different signs. -/
theorem algHom_ext_of_endsOn {K : Type*} [Ring K] [NoZeroDivisors K] [Algebra R K]
    {f g : StatedSkeinAlgebra o u →ₐ[R] K} {y : F}
    (hbase : ∀ α : StatedTangle F, α.endsOn y = 0 → f (mk o u α) = g (mk o u α))
    (c : Tangle F) (a b : c.End) (hab : ∀ z, z = a ∨ z = b) (hne : a ≠ b)
    (ha : SameBoundaryEdge y (c.endPoint a).proj.1)
    (hb : ¬SameBoundaryEdge y (c.endPoint b).proj.1)
    (hc : ∀ s, f (mk o u ⟨c, s⟩) = g (mk o u ⟨c, s⟩))
    (hdiag : ∀ s : c.End → ℤˣ, s a = s b → f (mk o u ⟨c, s⟩) ≠ 0)
    (hzero : ∃ ε : ℤˣ, ∀ s : c.End → ℤˣ, s a = ε → s b = -ε → f (mk o u ⟨c, s⟩) = 0) :
    f = g := by
  classical
  refine algHom_ext fun α => ?_
  induction hn : α.endsOn y using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact hbase α hn
    have : Nonempty {p : α.End // SameBoundaryEdge y (α.endPoint p).proj.1} :=
      (Nat.card_pos_iff.1 (hn.symm ▸ hpos : 0 < α.endsOn y)).1
    obtain ⟨⟨e, he⟩, hmax⟩ := Finite.exists_max
      fun p : {p : α.End // SameBoundaryEdge y (α.endPoint p).proj.1} => (α.endPoint p.1).height
    let D : ℤˣ → K := fun σ => f (mk o u ⟨α.toTangle, update α.state e σ⟩) -
      g (mk o u ⟨α.toTangle, update α.state e σ⟩)
    let C : ℤˣ → ℤˣ → K := fun σ τ => f (mk o u ⟨c, fun z => if z = a then σ else τ⟩)
    have key : ∀ τ, C (-1) τ * D 1 = (u : R) ^ 4 • (C 1 τ * D (-1)) := fun τ => by
      obtain ⟨β, hβ, hmk⟩ := StatedTangle.exists_mk_swap_stack o u
        ⟨c, fun z => if z = a then -1 else τ⟩ ⟨α.toTangle, update α.state e 1⟩ (p := a) (q := e)
        (he.symm.trans ha)
        (fun z hz => (hab z).resolve_right fun h => hb (h ▸ he.trans hz))
        (fun w hw => hmax ⟨w, he.trans hw⟩) (if_pos rfl) (update_self e 1 α.state)
      rw [← mk_mul_mk, ← mk_mul_mk] at hmk
      have hβ' : f (mk o u β) = g (mk o u β) :=
        ih _ (by
          rw [← Tangle.endsOn_eq_of_sameBoundaryEdge _ he, ← Tangle.endsOn_eq_of_sameBoundaryEdge _
              he,
            hn] at hβ
          exact hβ) β rfl
      have hs : update (fun z => if z = a then (-1 : ℤˣ) else τ) a 1 =
          fun z => if z = a then 1 else τ := funext fun z => by
        by_cases h : z = a <;> simp [h]
      simp only [update_idem, hs] at hmk
      have e₁ := congrArg f hmk
      have e₂ := congrArg g hmk
      simp only [map_mul, map_add, map_smul, ← hc, ← hβ'] at e₁ e₂
      simp only [C, D, mul_sub, smul_sub, e₁, e₂]
      abel
    have hd : ∀ σ, C σ σ ≠ 0 := fun σ => hdiag _ (by simp [hne.symm])
    have hu : ∀ x : K, (u : R) ^ 4 • x = 0 → x = 0 := fun x hx =>
      ((u.isUnit.pow 4).smul_eq_zero).1 hx
    obtain ⟨ε, hε⟩ := hzero
    have hεz : C ε (-ε) = 0 := hε _ (by simp) (by simp [hne.symm])
    have hD : D 1 = 0 ∧ D (-1) = 0 := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · have h1 : D 1 = 0 := by
          have h := key (-1)
          rw [hεz, zero_mul, smul_zero] at h
          exact (mul_eq_zero.1 h).resolve_left (hd _)
        exact ⟨h1, (mul_eq_zero.1 (hu _ ((key 1).symm.trans (by rw [h1, mul_zero])))).resolve_left
          (hd _)⟩
      · rw [neg_neg] at hεz
        have h2 : D (-1) = 0 := by
          have h := key 1
          rw [hεz, zero_mul] at h
          exact (mul_eq_zero.1 (hu _ h.symm)).resolve_left (hd _)
        exact ⟨(mul_eq_zero.1 ((key (-1)).trans (by rw [h2, mul_zero, smul_zero]))).resolve_left
          (hd _), h2⟩
    refine sub_eq_zero.1 ?_
    rw [show α = ⟨α.toTangle, update α.state e (α.state e)⟩ by rw [update_eq_self]]
    rcases Int.units_eq_one_or (α.state e) with h | h <;> rw [h]
    exacts [hD.1, hD.2]

end StatedSkeinAlgebra

end Canon.Skein
