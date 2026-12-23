import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.CoordBand
import Canon.Other.Proofs.Lemmas.Skein.Bigon.CanonicalBasis
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pointwise motions of tangles of the bigon

A smooth family of maps of coordinates, with a smooth family of maps of vectors, moves a tangle by
an isotopy, provided that at every time the images of its jets satisfy the conditions on a tangle.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Bigon

open Real (smoothTransition)

variable {n m : ℕ}

namespace IsCoordBand

variable {c : Fin n ⊕ Fin m → ℝ → Spot × Spot}

/-- The stated tangle of a band in coordinates and signs at the ends of its arcs. -/
def stated (h : IsCoordBand c) (σ : Fin m × Bool → ℤˣ) : StatedTangle bigon.punctured :=
  ⟨h.tangle, σ⟩

lemma jetAt_mem (c : Fin n ⊕ Fin m → ℝ → Spot × Spot) {k : Fin n ⊕ Fin m} {t : ℝ} (ht : t ∈ dom k) :
    jetAt c k t ∈ jetSet c :=
  mem_iUnion.2 ⟨k, t, ht, rfl⟩

lemma isEnd_of_mem (h : IsCoordBand c) {j : Spot × Spot × Spot} (hj : j ∈ jetSet c)
    (hx : j.1.1 = 0 ∨ j.1.1 = 1) : ∃ i b, j = jetAt c (.inr i) (endTime b) := by
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hj
  rcases k with i | i
  · have := h.loop_interior i t
    rcases hx with e | e <;> simp only [jetAt] at e <;> rw [e] at this <;> simp at this
  · rcases eq_or_lt_of_le ht.1 with e | h0
    · exact ⟨i, false, by simp [endTime, ← e]⟩
    rcases eq_or_lt_of_le ht.2 with e | h1
    · exact ⟨i, true, by simp [endTime, e]⟩
    have := h.arc_interior i t ⟨h0, h1⟩
    rcases hx with e | e <;> simp only [jetAt] at e <;> rw [e] at this <;> simp at this

end IsCoordBand

/-- A smooth family of maps of positions and of vectors that starts at the identity. -/
structure Motion where
  /-- The map of positions at a time. -/
  pos : ℝ → Spot → Spot
  /-- The map of vectors at a time, depending on the position. -/
  vec : ℝ → Spot × Spot → Spot
  pos_smooth : ContDiff ℝ ∞ fun q : ℝ × Spot => pos q.1 q.2
  vec_smooth : ContDiff ℝ ∞ fun q : ℝ × Spot × Spot => vec q.1 q.2
  pos_zero : ∀ p, pos 0 p = p
  vec_zero : ∀ q, vec 0 q = q.2

namespace Motion

variable (M : Motion)

/-- The moved curves. -/
def apply (s : ℝ) (c : Fin n ⊕ Fin m → ℝ → Spot × Spot) (k : Fin n ⊕ Fin m) (t : ℝ) : Spot × Spot :=
  (M.pos s (c k t).1, M.vec s (c k t))

lemma contDiff_pos (s : ℝ) : ContDiff ℝ ∞ (M.pos s) :=
  M.pos_smooth.comp (contDiff_const.prodMk contDiff_id)

lemma contDiff_vec (s : ℝ) : ContDiff ℝ ∞ (M.vec s) :=
  M.vec_smooth.comp (contDiff_const.prodMk contDiff_id)

/-- At every time the images of the jets satisfy the conditions on a tangle. -/
structure IsAdmissible (J : Set (Spot × Spot × Spot)) : Prop where
  injOn : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (M.pos s) (Prod.fst '' J)
  height : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∈ J, (M.pos s j.1).2.2 ∈ Ioo (0 : ℝ) 1
  left : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∈ J, j.1.1 = 0 → (M.pos s j.1).1 = 0
  right : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∈ J, j.1.1 = 1 → (M.pos s j.1).1 = 1
  inner : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∈ J, j.1.1 ∈ Ioo (0 : ℝ) 1 → (M.pos s j.1).1 ∈ Ioo (0 : ℝ) 1
  independent : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∈ J,
    LinearIndependent ℝ ![fderiv ℝ (M.pos s) j.1 j.2.1, M.vec s (j.1, j.2.2)]
  transverse : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∈ J, (j.1.1 = 0 ∨ j.1.1 = 1) →
    (fderiv ℝ (M.pos s) j.1 j.2.1).1 ≠ 0
  vertical : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∈ J, (j.1.1 = 0 ∨ j.1.1 = 1) →
    ∃ a > (0 : ℝ), M.vec s (j.1, j.2.2) = (0, 0, a)
  ends_ne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ∈ J, ∀ j' ∈ J, (j.1.1 = 0 ∨ j.1.1 = 1) → j.1.1 = j'.1.1 →
    j.1 ≠ j'.1 → (M.pos s j.1).2.2 ≠ (M.pos s j'.1).2.2

variable {M} {c : Fin n ⊕ Fin m → ℝ → Spot × Spot}

lemma derivWithin_apply (h : IsCoordBand c) (s : ℝ) {k : Fin n ⊕ Fin m} {t : ℝ} (ht : t ∈ dom k) :
    derivWithin (fun u => (M.apply s c k u).1) (dom k) t =
      fderiv ℝ (M.pos s) (c k t).1 (derivWithin (fun u => (c k u).1) (dom k) t) :=
  (((M.contDiff_pos s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt t
    (h.hasDerivWithinAt_pos k ht)).derivWithin (uniqueDiffOn_dom k t ht)

lemma IsAdmissible.isCoordBand (hM : M.IsAdmissible (jetSet c)) (h : IsCoordBand c) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsCoordBand (M.apply s c) := by
  have mem : ∀ {k t}, t ∈ dom k → jetAt c k t ∈ jetSet c := fun ht => IsCoordBand.jetAt_mem c ht
  have hin : ∀ k, ∀ t ∈ dom k, (c k t).1.1 ∈ Ioo (0 : ℝ) 1 →
      (M.apply s c k t).1.1 ∈ Ioo (0 : ℝ) 1 := fun k t ht => hM.inner s hs _ (mem ht)
  have hslab : ∀ k, ∀ t ∈ dom k, (M.apply s c k t).1 ∈ slab := fun k t ht => by
    obtain ⟨h0, h1⟩ := h.mem_slab k t ht
    rcases eq_or_lt_of_le h0 with e | h0
    · exact mem_slab_of_ends (.inl (hM.left s hs _ (mem ht) e.symm))
    rcases eq_or_lt_of_le h1 with e | h1
    · exact mem_slab_of_ends (.inr (hM.right s hs _ (mem ht) e))
    exact Ioo_subset_Icc_self (hin k t ht ⟨h0, h1⟩)
  exact
  { smooth := fun k => ((M.contDiff_pos s).comp_contDiffOn (h.smooth k).fst).prodMk
      ((M.contDiff_vec s).comp_contDiffOn (h.smooth k))
    periodic := fun i t => by
      show (M.pos s (c (.inl i) (t + 1)).1, M.vec s (c (.inl i) (t + 1))) = _
      rw [h.periodic i t]
      rfl
    mem_slab := hslab
    height := fun k t ht => hM.height s hs _ (mem ht)
    loop_interior := fun i t => hin (.inl i) t (mem_univ t) (h.loop_interior i t)
    arc_interior := fun i t ht => hin (.inr i) t (Ioo_subset_Icc_self ht) (h.arc_interior i t ht)
    ends := fun i b => (h.ends i b).imp (hM.left s hs _ (mem (endTime_mem_dom i b)))
      (hM.right s hs _ (mem (endTime_mem_dom i b)))
    injective := fun k l a ha t ht (e : M.pos s (c k a).1 = M.pos s (c l t).1) =>
      h.injective k l a ha t ht (hM.injOn s hs ⟨jetAt c k a, mem ha, rfl⟩ ⟨jetAt c l t, mem ht,
        rfl⟩ e)
    independent := fun k t ht => by
      rw [derivWithin_apply h s ht]
      show LinearIndependent ℝ ![fderiv ℝ (M.pos s) (jetAt c k t).1 (jetAt c k t).2.1,
        M.vec s ((jetAt c k t).1, (jetAt c k t).2.2)]
      exact hM.independent s hs _ (mem ht)
    transverse := fun i b => by
      have e : derivWithin (fun u => (M.apply s c (.inr i) u).1) (Icc 0 1) (endTime b) = _ :=
        derivWithin_apply h s (endTime_mem_dom i b)
      rw [e]
      exact hM.transverse s hs _ (mem (endTime_mem_dom i b)) (h.ends i b)
    vertical := fun i b => hM.vertical s hs _ (mem (endTime_mem_dom i b)) (h.ends i b)
    ends_ne := fun p q hpq (e : (M.pos s (c (.inr p.1) (endTime p.2)).1).1 =
        (M.pos s (c (.inr q.1) (endTime q.2)).1).1) => by
      have mp := mem (endTime_mem_dom (n := n) p.1 p.2)
      have mq := mem (endTime_mem_dom (n := n) q.1 q.2)
      have hx : (c (.inr p.1) (endTime p.2)).1.1 = (c (.inr q.1) (endTime q.2)).1.1 := by
        rcases h.ends p.1 p.2 with e₁ | e₁ <;> rcases h.ends q.1 q.2 with e₂ | e₂ <;> rw [e₁, e₂]
        · exact absurd (((hM.left s hs _ mp e₁).symm.trans e).trans (hM.right s hs _ mq e₂))
            zero_ne_one
        · exact absurd (((hM.right s hs _ mp e₁).symm.trans e).trans (hM.left s hs _ mq e₂))
            one_ne_zero
      exact hM.ends_ne s hs _ mp _ mq (h.ends p.1 p.2) hx
        fun e' => h.ends_ne p q hpq hx (congrArg (fun z : Spot => z.2.2) e') }

/-- A motion moves a tangle by an isotopy. -/
theorem IsAdmissible.isIsotopic (hM : M.IsAdmissible (jetSet c)) (h : IsCoordBand c)
    (σ : Fin m × Bool → ℤˣ) :
    (h.stated σ).IsIsotopic ((hM.isCoordBand h (right_mem_Icc.2 zero_le_one)).stated σ) := by
  have hS : ∀ s, IsCoordBand (M.apply (smoothTransition s) c) := fun s =>
    hM.isCoordBand h ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hfam : ∀ k, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => M.apply (smoothTransition q.1) c k q.2)
      (univ ×ˢ dom k) := fun k => by
    have ht : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => smoothTransition q.1) (univ ×ˢ dom k) :=
      (smoothTransition.contDiff.comp contDiff_fst).contDiffOn
    have hc : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => c k q.2) (univ ×ˢ dom k) :=
      (h.smooth k).comp contDiff_snd.contDiffOn fun q hq => hq.2
    exact (M.pos_smooth.comp_contDiffOn (ht.prodMk hc.fst)).prodMk
      (M.vec_smooth.comp_contDiffOn (ht.prodMk hc))
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false,
    fun i q => frameOf (M.apply (smoothTransition q.1) c (.inl i) q.2),
    fun i q => frameOf (M.apply (smoothTransition q.1) c (.inr i) q.2), fun i => ?_,
    fun i => contMDiffOn_frameOf_comp (hfam (.inr i)) fun q hq =>
      (hS q.1).mem_slab (.inr i) q.2 hq.2,
    fun s => (hS s).isTangleBand, fun i t => ?_, fun i t _ => ?_, fun i t => ?_,
    fun i t _ => ?_⟩, fun i b => ?_⟩
  · have := contMDiffOn_frameOf_comp (hfam (.inl i)) fun q hq => (hS q.1).mem_slab (.inl i) q.2 hq.2
    exact contMDiffOn_univ.1 (this.mono fun q _ => ⟨mem_univ _, mem_univ _⟩)
  all_goals simp [IsCoordBand.stated, IsCoordBand.tangle, apply, M.pos_zero, M.vec_zero] <;> rfl

end Motion

end Canon.Skein.Bigon

end
