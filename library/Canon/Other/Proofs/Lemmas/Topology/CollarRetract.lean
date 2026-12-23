import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.UnitInterval

/-!
# Retraction along half-open collars

A space made of a closed set and finitely many closed collars `Y × (0, 1]`, attached at their
ends `1`, is homotopy equivalent to the closed set by a retraction.

## Main results

* `Canon.exists_homotopyEquiv_of_halfCollars`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

variable {X Y κ : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite κ]

/-- A space is homotopy equivalent to a closed subset with finitely many closed half-open collars
outside it, by a map onto the subset. -/
theorem exists_homotopyEquiv_of_halfCollars {A : Set X} (hA : IsClosed A)
    (j : κ → Y × Ioc (0 : ℝ) 1 → X) (hj : ∀ i, IsClosedEmbedding (j i))
    (hj1 : ∀ i p, j i p ∈ A ↔ (p.2 : ℝ) = 1)
    (hd : ∀ i k p q, i ≠ k → j i p = j k q → j i p ∈ A)
    (hcov : ∀ x, x ∈ A ∨ ∃ i, x ∈ range (j i)) :
    ∃ e : ContinuousMap.HomotopyEquiv A X, Surjective e.invFun := by
  classical
  have hm : ∀ (s : I) (t : Ioc (0 : ℝ) 1), (t : ℝ) + s * (1 - t) ∈ Ioc (0 : ℝ) 1 := fun s t =>
    ⟨by nlinarith [t.2.1, t.2.2, s.2.1], by nlinarith [t.2.2, s.2.2]⟩
  let mv : I → Y × Ioc (0 : ℝ) 1 → Y × Ioc (0 : ℝ) 1 := fun s p => (p.1, ⟨_, hm s p.2⟩)
  -- the motion towards the closed set
  let g : I × X → X := fun q => if h : ∃ i, q.2 ∈ range (j i) \ A then
    j h.choose (mv q.1 h.choose_spec.1.choose) else q.2
  have hgA : ∀ s, ∀ x ∈ A, g (s, x) = x := fun s x hx =>
    dif_neg fun ⟨i, hi⟩ => hi.2 hx
  have hgj : ∀ s i p, g (s, j i p) = j i (mv s p) := by
    intro s i p
    by_cases hp : j i p ∈ A
    · rw [hgA s _ hp]
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      show (p.2 : ℝ) = p.2 + s * (1 - p.2)
      rw [(hj1 i p).1 hp]; ring
    · have h : ∃ k, j i p ∈ range (j k) \ A := ⟨i, mem_range_self p, hp⟩
      have hk : h.choose = i := by_contra fun hne =>
        hp (hd i _ p _ (Ne.symm hne) h.choose_spec.1.choose_spec.symm)
      show dite _ _ _ = _
      rw [dif_pos h]
      have := h.choose_spec.1.choose_spec
      generalize h.choose_spec.1.choose = q at this ⊢
      generalize h.choose = k at hk this ⊢
      subst hk
      rw [(hj k).injective this]
  have hg : Continuous g := by
    let S : Option κ → Set (I × X) := fun o => Prod.snd ⁻¹' o.elim A (fun i => range (j i))
    refine (locallyFinite_of_finite S).continuous (eq_univ_of_forall fun q => mem_iUnion.2 ?_)
      (fun o => IsClosed.preimage continuous_snd ?_) fun o => ?_
    · exact (hcov q.2).elim (fun h => ⟨none, h⟩) fun ⟨i, h⟩ => ⟨some i, h⟩
    · cases o
      exacts [hA, (hj _).isClosed_range]
    cases o with
    | none => exact continuous_snd.continuousOn.congr fun q hq => hgA q.1 q.2 hq
    | some i =>
      rw [continuousOn_iff_continuous_domRestrict]
      let u : S (some i) → Y × Ioc (0 : ℝ) 1 := fun q =>
        (hj i).isEmbedding.toHomeomorph.symm ⟨q.1.2, q.2⟩
      have hu : Continuous u := (hj i).isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      refine (Continuous.congr ((hj i).continuous.comp (hu.fst.prodMk
        (Continuous.subtype_mk (f := fun q => ((u q).2 : ℝ) + (q.1.1 : ℝ) * (1 - (u q).2))
          (by fun_prop) fun q => hm q.1.1 (u q).2))) fun q => ?_)
      have hq : j i (u q) = q.1.2 := congrArg Subtype.val
        ((hj i).isEmbedding.toHomeomorph.apply_symm_apply ⟨q.1.2, q.2⟩)
      show _ = g (q.1.1, q.1.2)
      rw [← hq, hgj]
      rfl
  have hg1 : ∀ x, g (1, x) ∈ A := fun x => by
    rcases hcov x with hx | ⟨i, p, rfl⟩
    · rwa [hgA 1 x hx]
    · rw [hgj, hj1]
      simp [mv]
  have hg0 : ∀ x, g (0, x) = x := fun x => by
    rcases hcov x with hx | ⟨i, p, rfl⟩
    · exact hgA 0 x hx
    · rw [hgj]
      congr 1
      exact Prod.ext rfl (Subtype.ext (by simp [mv]))
  refine ⟨{
    toFun := ⟨Subtype.val, continuous_subtype_val⟩
    invFun := ⟨fun x => ⟨g (1, x), hg1 x⟩, by fun_prop⟩
    left_inv := ?_
    right_inv := ⟨{
      toFun := fun p => g (σ p.1, p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp [hg0] }⟩ },
    fun a => ⟨a, Subtype.ext (hgA 1 a a.2)⟩⟩
  exact ⟨ContinuousMap.Homotopy.cast (.refl (ContinuousMap.id _))
    (ContinuousMap.ext fun a => Subtype.ext (hgA 1 a a.2).symm) rfl⟩

end Canon

end
