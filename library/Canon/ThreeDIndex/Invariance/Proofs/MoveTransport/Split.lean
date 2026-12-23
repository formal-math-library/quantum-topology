/-
Two new tetrahedra filling two cut faces split the common edge.
-/
import Canon.Lemmas.ThreeDIndex.EdgeEnds
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Edges

/-!
# The common edge of a 0–2 move is split

Triangulations with torus cusps have as many edges as tetrahedra. If the two halves of the common
edge of two cut faces were one edge, the triangulation with two more tetrahedra would have at most
one more edge. So they are two, as the definition of a 0–2 move asks.

## Main results

* `SpineCalculus.MoveTransport.edge_pillow_ne`
-/

noncomputable section

open Equiv Function TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveTransport

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- **The two halves of the common edge of two cut faces differ**, given torus cusps before and
after and the gluings of a 0–2 move. -/
theorem edge_pillow_ne (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped) {pillow : Fin 2 → T'.Tet}
    (hpillow : Injective pillow) (keep : T.Tet ≃ {t : T'.Tet // t ∉ Set.range pillow})
    {label : Fin 2 → Perm (Fin 4)} {outerSide : Fin 2 → T.Tet × Fin 4}
    {outerMap : Fin 2 → Perm (Fin 4)}
    (outerMap_apex : ∀ i, outerMap i (cavityApex i) = (outerSide i).2)
    (inner : ∀ o : Fin 4, o = 0 ∨ o = 1 →
      T'.neighbourSide (pillow 0) (label 0 o) = (pillow 1, label 1 o) ∧
        T'.gluingPerm (pillow 0) (label 0 o) = label 1 * (label 0)⁻¹)
    (first : ∀ i, T'.neighbourSide (keep (outerSide i).1).1 (outerSide i).2 =
        (pillow 0, label 0 (cavityApex i)) ∧
      T'.gluingPerm (keep (outerSide i).1).1 (outerSide i).2 = label 0 * (outerMap i)⁻¹)
    (second : ∀ i, T'.neighbourSide (keep (T.neighbourSide (outerSide i).1 (outerSide i).2).1).1
          (T.neighbourSide (outerSide i).1 (outerSide i).2).2 =
        (pillow 1, label 1 (cavityApex i)) ∧
      T'.gluingPerm (keep (T.neighbourSide (outerSide i).1 (outerSide i).2).1).1
          (T.neighbourSide (outerSide i).1 (outerSide i).2).2 =
        label 1 * (outerMap i)⁻¹ * (T.gluingPerm (outerSide i).1 (outerSide i).2)⁻¹)
    (others : ∀ t a, (∀ i, (t, a) ≠ outerSide i ∧
        (t, a) ≠ T.neighbourSide (outerSide i).1 (outerSide i).2) →
      T'.neighbourSide (keep t).1 a =
          ((keep (T.neighbourSide t a).1).1, (T.neighbourSide t a).2) ∧
        T'.gluingPerm (keep t).1 a = T.gluingPerm t a) :
    T'.edge (pillow 0) (leadingEdge (label 0)) ≠ T'.edge (pillow 1) (leadingEdge (label 1)) := by
  intro heq
  simp only [edge_leadingEdge] at heq
  -- the two new tetrahedra have the same edges at all named vertices
  have hsame : ∀ v w : Fin 4, v ≠ w →
      T'.joinEdge (pillow 0) (label 0 v) (label 0 w) =
        T'.joinEdge (pillow 1) (label 1 v) (label 1 w) := by
    intro v w h
    have key : ∀ v w : Fin 4, v ≠ w → ((v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0)) ∨
        ∃ o, (o = 0 ∨ o = 1) ∧ v ≠ o ∧ w ≠ o := by decide
    obtain (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨o, ho, hv, hw⟩ := key v w h
    · exact heq
    · simpa only [T'.joinEdge_comm _ (label _ 1)] using heq
    · obtain ⟨hn, hg⟩ := inner o ho
      rw [← T'.joinEdge_neighbourSide ((label 0).injective.ne h) ((label 0).injective.ne hv)
        ((label 0).injective.ne hw), hn, hg]
      simp
  -- at an outer face the edges of the new tetrahedra are those of the old ones
  have houter : ∀ i, ∀ v w : Fin 4, v ≠ w → v ≠ cavityApex i → w ≠ cavityApex i →
      T'.joinEdge (keep (outerSide i).1).1 (outerMap i v) (outerMap i w) =
          T'.joinEdge (pillow 0) (label 0 v) (label 0 w) ∧
        T'.joinEdge (keep (T.neighbourSide (outerSide i).1 (outerSide i).2).1).1
            (T.gluingPerm (outerSide i).1 (outerSide i).2 (outerMap i v))
            (T.gluingPerm (outerSide i).1 (outerSide i).2 (outerMap i w)) =
          T'.joinEdge (pillow 1) (label 1 v) (label 1 w) := by
    intro i v w h hv hw
    have hb : ∀ x, x ≠ cavityApex i → outerMap i x ≠ (outerSide i).2 := fun x hx =>
      outerMap_apex i ▸ (outerMap i).injective.ne hx
    have hb' : ∀ x, x ≠ cavityApex i → T.gluingPerm (outerSide i).1 (outerSide i).2 (outerMap i x) ≠
        (T.neighbourSide (outerSide i).1 (outerSide i).2).2 := fun x hx => by
      rw [← T.gluingPerm_apply_self]
      exact (Equiv.injective _).ne (hb x hx)
    obtain ⟨h1, h2⟩ := first i
    obtain ⟨h3, h4⟩ := second i
    constructor
    · rw [← T'.joinEdge_neighbourSide ((outerMap i).injective.ne h) (hb v hv) (hb w hw), h1, h2]
      simp
    · rw [← T'.joinEdge_neighbourSide ((Equiv.injective _).ne ((outerMap i).injective.ne h))
        (hb' v hv) (hb' w hw), h3, h4]
      simp
  -- every gluing before holds after
  obtain ⟨ψ, hψ⟩ := T.exists_edgeLift (fun t a c => T'.joinEdge (keep t).1 a c)
    (fun t a c _ => T'.joinEdge_comm _ _ _) fun f a c hac ha hc => by
      show T'.joinEdge (keep _).1 _ _ = T'.joinEdge (keep _).1 _ _
      set t := (T.side (f, false)).1
      set b := (T.side (f, false)).2
      suffices e : T'.joinEdge (keep (T.neighbourSide t b).1).1 (T.gluingPerm t b a)
          (T.gluingPerm t b c) = T'.joinEdge (keep t).1 a c by
        rwa [neighbourSide_side_false, gluingPerm_side_false] at e
      by_cases hcut : ∀ i, (t, b) ≠ outerSide i ∧
          (t, b) ≠ T.neighbourSide (outerSide i).1 (outerSide i).2
      · obtain ⟨h1, h2⟩ := others t b hcut
        rw [← T'.joinEdge_neighbourSide (t := (keep t).1) hac ha hc, h1, h2]
      push Not at hcut
      obtain ⟨i, hi⟩ := hcut
      have hface : ∀ x, x ≠ (outerSide i).2 → ∃ v, v ≠ cavityApex i ∧ outerMap i v = x :=
        fun x hx => ⟨(outerMap i).symm x, fun e => hx (by rw [← outerMap_apex i, ← e]; simp),
          by simp⟩
      by_cases h0 : (t, b) = outerSide i
      · have ht : (outerSide i).1 = t := (congrArg Prod.fst h0).symm
        have hb : (outerSide i).2 = b := (congrArg Prod.snd h0).symm
        obtain ⟨v, hv, rfl⟩ := hface a (hb ▸ ha)
        obtain ⟨w, hw, rfl⟩ := hface c (hb ▸ hc)
        obtain ⟨e0, e1⟩ := houter i v w (fun e => hac (congrArg _ e)) hv hw
        rw [ht, hb] at e1
        rw [ht] at e0
        rw [e0, e1, hsame v w fun e => hac (congrArg _ e)]
      · obtain ⟨ht, hb⟩ : (T.neighbourSide (outerSide i).1 (outerSide i).2).1 = t ∧
            (T.neighbourSide (outerSide i).1 (outerSide i).2).2 = b := by
          rw [← hi h0]
          exact ⟨rfl, rfl⟩
        obtain ⟨a₀, rfl⟩ := (T.gluingPerm (outerSide i).1 (outerSide i).2).surjective a
        obtain ⟨c₀, rfl⟩ := (T.gluingPerm (outerSide i).1 (outerSide i).2).surjective c
        obtain ⟨v, hv, rfl⟩ := hface a₀ fun e => ha (by rw [e, T.gluingPerm_apply_self, hb])
        obtain ⟨w, hw, rfl⟩ := hface c₀ fun e => hc (by rw [e, T.gluingPerm_apply_self, hb])
        have hvw : v ≠ w := fun e => hac (by rw [e])
        obtain ⟨e0, e1⟩ := houter i v w hvw hv hw
        rw [ht] at e1
        have hn : T.neighbourSide t b = outerSide i := by
          rw [← ht, ← hb, T.neighbourSide_neighbourSide]
        have hg : ∀ x, T.gluingPerm t b (T.gluingPerm (outerSide i).1 (outerSide i).2 x) = x :=
          fun x => by rw [← ht, ← hb, T.gluingPerm_neighbourSide, Equiv.symm_apply_apply]
        rw [hn, hg, hg, e0, e1, hsame v w hvw]
  -- so there are too few edges after
  let E : Option T.Edge → T'.Edge :=
    fun x => x.elim (T'.joinEdge (pillow 0) (label 0 2) (label 0 3)) ψ
  have hsurj : Surjective E := by
    intro e'
    obtain ⟨t', a, c, hac, rfl⟩ := T'.exists_joinEdge e'
    by_cases hp : t' ∈ Set.range pillow
    · obtain ⟨p, rfl⟩ := hp
      obtain ⟨v, rfl⟩ := (label p).surjective a
      obtain ⟨w, rfl⟩ := (label p).surjective c
      have hvw : v ≠ w := fun e => hac (congrArg _ e)
      have e0 : T'.joinEdge (pillow p) (label p v) (label p w) =
          T'.joinEdge (pillow 0) (label 0 v) (label 0 w) := by
        obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
        exacts [rfl, (hsame v w hvw).symm]
      have key : ∀ v w : Fin 4, v ≠ w → ((v = 2 ∧ w = 3) ∨ (v = 3 ∧ w = 2)) ∨
          ∃ i : Fin 2, v ≠ cavityApex i ∧ w ≠ cavityApex i := by decide
      rw [e0]
      obtain (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨i, hv, hw⟩ := key v w hvw
      · exact ⟨none, rfl⟩
      · exact ⟨none, T'.joinEdge_comm _ _ _⟩
      · exact ⟨some (T.joinEdge (outerSide i).1 (outerMap i v) (outerMap i w)),
          (hψ _ _ _ ((outerMap i).injective.ne hvw)).trans (houter i v w hvw hv hw).1⟩
    · refine ⟨some (T.joinEdge (keep.symm ⟨t', hp⟩) a c), (hψ _ _ _ hac).trans ?_⟩
      rw [keep.apply_symm_apply]
  classical
  have h1 := Fintype.card_le_of_surjective E hsurj
  have h2 : Fintype.card T'.Tet = Fintype.card T.Tet + 2 := by
    rw [← Fintype.card_congr ((Equiv.sumCongr keep (Equiv.ofInjective pillow hpillow)).trans
        ((Equiv.sumComm _ _).trans (Equiv.sumCompl fun t => t ∈ Set.range pillow))),
      Fintype.card_sum, Fintype.card_fin]
  rw [Fintype.card_option, hT.card_edge_eq_card_tet, hT'.card_edge_eq_card_tet] at h1
  omega

end SpineCalculus.MoveTransport

end
