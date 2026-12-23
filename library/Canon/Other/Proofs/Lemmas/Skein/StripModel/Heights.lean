import Canon.Other.Proofs.Lemmas.Skein.StripModel.Band
import Canon.Other.Proofs.Skein.Stated.Stack
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Changes of height in coordinates

An affine change of height acts on coordinates componentwise. Components whose heights are changed
by different maps and stay apart still form a tangle, and some of the components of a tangle form
one.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein.StripModel

open Bigon (Spot dom uniqueDiffOn_dom)

variable {b : Bool} {n m : ℕ}

/-- The change of height `h ↦ a * h + β` on coordinates of framed points. -/
def heightCoord (a β : ℝ) (c : Spot × Spot) : Spot × Spot :=
  ((c.1.1, c.1.2.1, a * c.1.2.2 + β), (c.2.1, c.2.2.1, a * c.2.2.2))

/-- The coordinates commute with a change of height. -/
lemma frameOf_heightCoord {c : Spot × Spot} (hc : c.1 ∈ stripSet b) (a β : ℝ) :
    frameOf b (heightCoord a β c) = Skein.heightMap a β (frameOf b c) := by
  let L : Spot →L[ℝ] Spot := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (a • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  let H : Spot → Spot := fun p => (p.1, p.2.1, a * p.2.2 + β)
  have hH : MapsTo H (stripSet b) (stripSet b) := fun p hp => ⟨hp.1, hp.2.1, hp.2.2⟩
  have hL : HasFDerivAt H L c.1 := by
    refine ((L.hasFDerivAt.add_const ((0 : ℝ), (0 : ℝ), β)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => ?_))
    simp [H, L]
  have h₁ := (hasMFDerivWithinAt_pointAt (hH hc)).comp c.1
    hL.hasFDerivWithinAt.hasMFDerivWithinAt hH
  have h₂ := (hasMFDerivAt_heightChange a β (pointAt b c.1)).comp_hasMFDerivWithinAt c.1
    (hasMFDerivWithinAt_pointAt hc)
  have e := (uniqueMDiffOn_stripSet b c.1 hc).eq h₁ h₂
  refine Skein.framedPoint_ext rfl ?_
  refine Eq.trans ?_ (DFunLike.congr_fun e c.2)
  rfl

namespace IsBand

variable {c : Fin n ⊕ Fin m → ℝ → Spot × Spot}

/-- The velocity after a change of height. -/
lemma derivWithin_heightCoord (h : IsBand b c) (a β : ℝ) (k : Fin n ⊕ Fin m) {t : ℝ}
    (ht : t ∈ dom k) :
    derivWithin (fun u => (heightCoord a β (c k u)).1) (dom k) t =
      ((derivWithin (fun u => (c k u).1) (dom k) t).1,
        (derivWithin (fun u => (c k u).1) (dom k) t).2.1,
        a * (derivWithin (fun u => (c k u).1) (dom k) t).2.2) := by
  have hp := h.hasDerivWithinAt_pos k ht
  have hx := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hp
  have hy := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hp
  have hh := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hp
  exact (HasDerivWithinAt.prodMk hx
    (HasDerivWithinAt.prodMk hy ((hh.const_mul a).add_const β))).derivWithin
      (uniqueDiffOn_dom k t ht)

/-- Changes of height of the components that keep those changed differently apart. -/
lemma heightChange (h : IsBand b c) {a β : Fin n ⊕ Fin m → ℝ}
    (ha : ∀ k, 0 < a k ∧ 0 ≤ β k ∧ a k + β k ≤ 1)
    (hsep : ∀ k l, (a k, β k) ≠ (a l, β l) → ∀ s ∈ dom k, ∀ t ∈ dom l,
      a k * (c k s).1.2.2 + β k ≠ a l * (c l t).1.2.2 + β l) :
    IsBand b fun k t => heightCoord (a k) (β k) (c k t) where
  smooth k :=
    ((h.smooth k).fst.fst.prodMk ((h.smooth k).fst.snd.fst.prodMk
      ((contDiffOn_const.mul (h.smooth k).fst.snd.snd).add contDiffOn_const))).prodMk
      ((h.smooth k).snd.fst.prodMk ((h.smooth k).snd.snd.fst.prodMk
        (contDiffOn_const.mul (h.smooth k).snd.snd.snd)))
  periodic i t := congrArg (heightCoord _ _) (h.periodic i t)
  mem k t ht := h.mem k t ht
  height k t ht := by
    obtain ⟨h0, h1⟩ := h.height k t ht
    obtain ⟨ha₀, hβ, hab⟩ := ha k
    exact ⟨show 0 < a k * _ + β k by nlinarith [mul_pos ha₀ h0],
      show a k * _ + β k < 1 by nlinarith [mul_pos ha₀ (sub_pos.2 h1)]⟩
  loop_interior := h.loop_interior
  arc_interior := h.arc_interior
  ends := h.ends
  injective k l s hs t ht e := by
    simp only [heightCoord, Prod.mk.injEq] at e
    by_cases hkl : (a k, β k) = (a l, β l)
    · simp only [Prod.mk.injEq] at hkl
      refine h.injective k l s hs t ht (Prod.ext e.1 (Prod.ext e.2.1 ?_))
      have := e.2.2
      rw [hkl.1, hkl.2] at this
      exact mul_left_cancel₀ (ha l).1.ne' (add_right_cancel this)
    · exact absurd e.2.2 (hsep k l hkl s hs t ht)
  independent k t ht := by
    rw [h.derivWithin_heightCoord (a k) (β k) k ht]
    refine LinearIndependent.pair_iff.2 fun r r' er =>
      LinearIndependent.pair_iff.1 (h.independent k t ht) r r' ?_
    simp only [heightCoord, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero] at er
    have e₃ := (mul_eq_zero.1 (show a k * (r * (derivWithin (fun u => (c k u).1) (dom k) t).2.2 +
      r' * (c k t).2.2.2) = 0 by linear_combination er.2.2)).resolve_left (ha k).1.ne'
    exact Prod.ext (by simpa using er.1) (Prod.ext (by simpa using er.2.1) (by simpa using e₃))
  transverse i e := by
    show (derivWithin (fun u => (heightCoord (a (.inr i)) (β (.inr i)) (c (.inr i) u)).1)
      (dom (n := n) (.inr i)) (endTime e)).1 ≠ 0
    rw [h.derivWithin_heightCoord _ _ (.inr i) (endTime_mem_dom i e)]
    exact h.transverse i e
  vertical i e := by
    obtain ⟨r, hr, e'⟩ := h.vertical i e
    exact ⟨a (.inr i) * r, mul_pos (ha _).1 hr, by simp [heightCoord, e']⟩
  ends_ne p q hpq he hh := by
    by_cases hkl : (a (.inr p.1), β (.inr p.1)) = (a (.inr q.1), β (.inr q.1))
    · simp only [Prod.mk.injEq] at hkl
      refine h.ends_ne p q hpq he ?_
      simp only [heightCoord, hkl.1, hkl.2] at hh
      exact mul_left_cancel₀ (ha _).1.ne' (add_right_cancel hh)
    · exact hsep _ _ hkl _ (endTime_mem p.2) _ (endTime_mem q.2) hh

/-- Some of the components of a tangle form a tangle. -/
lemma comp_map (h : IsBand b c) {n' m' : ℕ} {e : Fin n' → Fin n} {f : Fin m' → Fin m}
    (he : Function.Injective e) (hf : Function.Injective f) :
    IsBand b fun k => c (Sum.map e f k) where
  smooth := Sum.rec (fun i => h.smooth (.inl (e i))) fun i => h.smooth (.inr (f i))
  periodic i := h.periodic (e i)
  mem := Sum.rec (fun i => h.mem (.inl (e i))) fun i => h.mem (.inr (f i))
  height := Sum.rec (fun i => h.height (.inl (e i))) fun i => h.height (.inr (f i))
  loop_interior i := h.loop_interior (e i)
  arc_interior i := h.arc_interior (f i)
  ends i := h.ends (f i)
  injective := by
    rintro (i | i) (j | j) s hs t ht e' <;>
      obtain ⟨e₁, e₂⟩ := h.injective _ _ s hs t ht e'
    · exact ⟨congrArg _ (he (Sum.inl_injective e₁)), e₂.imp id fun h' => ⟨⟨i, rfl⟩, h'.2⟩⟩
    · simp at e₁
    · simp at e₁
    · exact ⟨congrArg _ (hf (Sum.inr_injective e₁)),
        e₂.imp id fun h' => absurd h'.1 (by simp)⟩
  independent := Sum.rec (fun i => h.independent (.inl (e i))) fun i => h.independent (.inr (f i))
  transverse i := h.transverse (f i)
  vertical i := h.vertical (f i)
  ends_ne p q hpq := h.ends_ne (f p.1, p.2) (f q.1, q.2) fun e' => hpq <| by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e'
    exact Prod.ext (hf e₁) e₂

end IsBand

end Canon.Skein.StripModel
