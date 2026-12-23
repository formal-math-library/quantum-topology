/-
Holonomy and index across a 0–2 move.
-/
import Canon.Lemmas.ThreeDIndex.Homology.Turning
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Invariance
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Straight
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Sides

/-!
# Holonomy and index across a 0–2 move

When the developments agree on the old tetrahedra and the deck transformations into the pillow
compose to that of the cut face, corresponding classes have equal holonomy.  Corresponding classes
have equal indices, so every cycle on either side has one on the other with the same holonomy and
the same index.

## Main results

* `SpineCalculus.MoveTransport.exists_isPeripheralIndex_zeroTwo`
* `SpineCalculus.MoveTransport.range_holonomy_zeroTwo`
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveTransport

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} {G P A : Type*} [Group G] [MulAction G P] [AddCommGroup A]

/-- The developments `D` and `D'` agree across a 0–2 move: the old tetrahedra keep their vertices
and the sides that are not cut their deck transformations, the deck transformations between the new
tetrahedra are trivial and those across them compose to those of the cut faces. -/
structure AgreesZeroTwo (m : ZeroTwoMove T T') (D : Development T G P)
    (D' : Development T' G P) : Prop where
  vertex : ∀ t, D'.vertex (m.keep t).1 = D.vertex t
  deck_inner : ∀ o : Fin 4, o = 0 ∨ o = 1 → D'.deck (m.pillow 0) (m.label 0 o) = 1
  deck_second : ∀ i, D'.deck (m.keep (T.neighbourSide (m.outerSide i).1 (m.outerSide i).2).1).1
      (T.neighbourSide (m.outerSide i).1 (m.outerSide i).2).2 =
    (D.deck (m.outerSide i).1 (m.outerSide i).2)⁻¹ *
      D'.deck (m.keep (m.outerSide i).1).1 (m.outerSide i).2
  deck_keep : ∀ t a, (∀ i, (t, a) ≠ m.outerSide i ∧
      (t, a) ≠ T.neighbourSide (m.outerSide i).1 (m.outerSide i).2) →
    D'.deck (m.keep t).1 a = D.deck t a

variable {m : ZeroTwoMove T T'} {D : Development T G P} {D' : Development T' G P}

/-- Cycles that agree on the old tetrahedra have equal holonomy. -/
theorem AgreesZeroTwo.holonomy_eq (h : AgreesZeroTwo m D D') (ξ : Shift G P A)
    [IsAddTorsionFree A] {φ : T.peripheralCycles} {φ' : T'.peripheralCycles}
    (hφ : ∀ t a b, φ'.1 (m.keep t).1 a b = φ.1 t a b) :
    D'.holonomy ξ φ' = D.holonomy ξ φ := by
  classical
  set K : T.Tet × Fin 4 → A := fun x => sideShift D' ξ φ'.1 ((m.keep x.1).1, x.2) with hK
  set S : T.Tet × Fin 4 → A := sideShift D ξ φ.1 with hS
  have hout : ∀ p i, sideShift D' ξ φ'.1 (m.pillow p, m.label p (cavityApex i)) =
      K (m.cutSide p i) := fun p i => by
    rw [← (m.glue_cutSide p i).1]
    exact sideShift_neighbour D' ξ φ' ((m.keep (m.cutSide p i).1).1, (m.cutSide p i).2)
  have hin : ∀ p o, o = 0 ∨ o = 1 → sideShift D' ξ φ'.1 (m.pillow p, m.label p o) = 0 := by
    intro p o ho
    refine sum_eq_zero fun a _ => ?_
    rw [crossing_eq_zero, zsmul_zero]
    fin_cases p
    · exact h.deck_inner o ho
    · have hd := D'.deck_neighbour (m.pillow 0) (m.label 0 o)
      rw [(m.glue_inner o ho).1, h.deck_inner o ho, inv_one] at hd
      exact hd
  have hrest : ∀ x, (∀ p i, x ≠ m.cutSide p i) → K x = S x := by
    intro x hx
    refine sum_congr rfl fun a ha => ?_
    have ha := (mem_filter.1 ha).2
    rw [hφ, crossing_eq D' ξ _ ha, crossing_eq D ξ _ ha, h.vertex,
      h.deck_keep _ _ fun i => ⟨by simpa [ZeroTwoMove.cutSide] using hx 0 i,
        by simpa [ZeroTwoMove.cutSide] using hx 1 i⟩]
  have hcut : ∀ i, K (m.cutSide 0 i) + K (m.cutSide 1 i) = S (m.cutSide 0 i) := by
    intro i
    set t := (m.outerSide i).1 with ht
    set b := (m.outerSide i).2 with hb
    have e : K (m.cutSide 1 i) = ∑ a with a ≠ b, φ'.1 (m.keep (T.neighbourSide t b).1).1
        (T.gluingPerm t b a) (T.neighbourSide t b).2 •
          D'.crossing ξ (m.keep (T.neighbourSide t b).1).1 (T.gluingPerm t b a)
            (T.neighbourSide t b).2 := by
      symm
      refine sum_equiv (T.gluingPerm t b) (fun a => ?_) fun a _ => rfl
      simp [ZeroTwoMove.cutSide, ← T.gluingPerm_apply_self, t, b]
    rw [e]
    simp only [hK, hS, sideShift, ZeroTwoMove.cutSide, if_true]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    have ha := (mem_filter.1 ha).2
    have ha' : T.gluingPerm t b a ≠ (T.neighbourSide t b).2 := by
      rw [← T.gluingPerm_apply_self]
      exact (T.gluingPerm t b).injective.ne ha
    rw [hφ, hφ, flux_neighbourSide φ.2 t ha, neg_zsmul, ← zsmul_neg, ← smul_add,
      crossing_eq D ξ t ha, crossing_eq D' ξ _ ha, crossing_eq D' ξ _ ha', h.vertex, h.vertex,
      h.deck_second i]
    congr 1
    simp only [← ht, ← hb]
    set d := D.deck t b
    set g := D'.deck (m.keep t).1 b
    rw [← D.vertex_neighbour t b a ha]
    set y := D.vertex (T.neighbourSide t b).1 (T.gluingPerm t b a)
    rw [mul_inv_rev, inv_inv, mul_smul, ξ.shift_mul, inv_smul_smul d, smul_inv_smul g,
      ξ.shift_inv]
    abel
  have htot : ∑ x', sideShift D' ξ φ'.1 x' =
      ∑ x, K x + ∑ q : Fin 2 × Fin 2, K (m.cutSide q.1 q.2) := by
    rw [Fintype.sum_prod_type, ← m.newTetEquiv.sum_comp, Fintype.sum_sum_type]
    congr 1
    · rw [Fintype.sum_prod_type]
      rfl
    · rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun p _ => ?_
      change ∑ b, sideShift D' ξ φ'.1 (m.pillow p, b) = _
      rw [← Equiv.sum_comp (m.label p), Fin.sum_univ_four, hin p 0 (Or.inl rfl),
        hin p 1 (Or.inr rfl), Fin.sum_univ_two]
      have e0 := hout p 0
      have e1 := hout p 1
      simp only [show cavityApex 0 = 3 from rfl, show cavityApex 1 = 2 from rfl] at e0 e1
      rw [e0, e1]
      abel
  have hdiff : ∑ x, (K x - S x) = ∑ q : Fin 2 × Fin 2, (K (m.cutSide q.1 q.2) -
      S (m.cutSide q.1 q.2)) := by
    rw [← sum_image (f := fun x => K x - S x) (g := fun q : Fin 2 × Fin 2 => m.cutSide q.1 q.2)
      fun p _ q _ e => Prod.ext (m.cutSide_injective e).1 (m.cutSide_injective e).2]
    refine (sum_subset (subset_univ _) fun x _ hx =>
      sub_eq_zero.2 (hrest x fun p i e => hx ?_)).symm
    exact mem_image.2 ⟨(p, i), mem_univ _, e.symm⟩
  have key : ∑ x', sideShift D' ξ φ'.1 x' = ∑ x, S x := by
    rw [sum_sub_distrib, sub_eq_iff_eq_add] at hdiff
    rw [htot, hdiff, add_comm (∑ q : Fin 2 × Fin 2, _) (∑ x, S x), add_assoc, add_eq_left,
      ← sum_add_distrib, Fintype.sum_prod_type, Fin.sum_univ_two, ← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    have hs : S (m.cutSide 1 i) = S (m.cutSide 0 i) := by
      rw [show m.cutSide 1 i = T.neighbourSide (m.cutSide 0 i).1 (m.cutSide 0 i).2 from
        (m.neighbourSide_cutSide 0 i).symm]
      exact sideShift_neighbour D ξ φ _
    rw [hs, ← hcut i]
    abel
  rw [sum_sideShift, hS, sum_sideShift, ← two_nsmul, ← two_nsmul] at key
  exact nsmul_right_injective two_ne_zero key

variable (hfree : ∀ (g : G) (p q : P), p ≠ q → g • p = p → g • q = q → g = 1)
  (hinj : ∀ t, Function.Injective (D.vertex t)) (hinj' : ∀ t, Function.Injective (D'.vertex t))
include hfree hinj hinj'

/-- Corresponding classes have equal holonomy. -/
theorem AgreesZeroTwo.holonomy_eq_of_identifies (h : AgreesZeroTwo m D D') (ξ : Shift G P A)
    [IsAddTorsionFree A] (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal)
    {φ : T.peripheralCycles} {φ' : T'.peripheralCycles} (hid : m.Identifies φ φ') :
    D'.holonomy ξ φ' = D.holonomy ξ φ := by
  obtain ⟨ψ, ψ', hψ, hψ', hagree⟩ := hid
  rw [← holonomy_eq_of_homologyClass_eq D' ξ hT' hfree hinj' hψ', h.holonomy_eq ξ hagree]
  exact holonomy_eq_of_homologyClass_eq D ξ hT hfree hinj hψ

omit hfree hinj hinj' in
/-- An index at both of two corresponding classes. -/
theorem exists_isPeripheralIndex_of_identifies (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped)
    (hE : T.IsOneEfficient) (hE' : T'.IsOneEfficient) {x : T.PeripheralHomology}
    {x' : T'.PeripheralHomology} (hid : m.Identifies x x') :
    ∃ I, T.IsPeripheralIndex x I ∧ T'.IsPeripheralIndex x' I := by
  obtain ⟨γ, hγ, hx⟩ := exists_essential_homologyClass hT.1 x
  obtain ⟨γ', hγ', hid', hkeep, hfirst, hexch⟩ := m.exists_straight hT.1 hT'.1 γ hγ
  obtain ⟨I, hI, hI'⟩ := m.exists_isIndexSum hT hT' hE hE' hkeep hfirst hexch
  have hx' : γ'.homologyClass = x' := by
    rw [hx] at hid'
    exact ((m.existsUnique_identifies hT.1 hT'.1).1 x).unique hid' hid
  exact ⟨I, ⟨⟨γ, hγ, hx⟩, fun δ hδ hδx =>
      hT.isIndexSum_of_homologyClass_eq hγ hδ (hx.trans hδx.symm) hI⟩, ⟨γ', hγ', hx'⟩,
    fun δ hδ hδx => hT'.isIndexSum_of_homologyClass_eq hγ' hδ (hx'.trans hδx.symm) hI'⟩

/-- **Holonomy and index are carried across a 0–2 move.** -/
theorem exists_isPeripheralIndex_zeroTwo (h : AgreesZeroTwo m D D') (ξ : Shift G P A)
    [IsAddTorsionFree A] (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped) (hE : T.IsOneEfficient)
    (hE' : T'.IsOneEfficient) (φ : T.peripheralCycles) :
    ∃ φ' : T'.peripheralCycles, D'.holonomy ξ φ' = D.holonomy ξ φ ∧
      ∃ I, T.IsPeripheralIndex φ I ∧ T'.IsPeripheralIndex φ' I := by
  obtain ⟨x', hid⟩ := ((m.existsUnique_identifies hT.1 hT'.1).1 φ).exists
  obtain ⟨φ', rfl⟩ := QuotientAddGroup.mk_surjective x'
  exact ⟨φ', h.holonomy_eq_of_identifies hfree hinj hinj' ξ hT.1 hT'.1 hid,
    exists_isPeripheralIndex_of_identifies hT hT' hE hE' hid⟩

/-- **A 0–2 move keeps the range of the holonomy.** -/
theorem range_holonomy_zeroTwo (h : AgreesZeroTwo m D D') (ξ : Shift G P A) [IsAddTorsionFree A]
    (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal) :
    (D'.holonomy ξ).range = (D.holonomy ξ).range := by
  refine le_antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨φ', rfl⟩ := hz
    obtain ⟨x, hid⟩ := ((m.existsUnique_identifies hT hT').2 φ').exists
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨φ, (h.holonomy_eq_of_identifies hfree hinj hinj' ξ hT hT' hid).symm⟩
  · obtain ⟨φ, rfl⟩ := hz
    obtain ⟨x', hid⟩ := ((m.existsUnique_identifies hT hT').1 φ).exists
    obtain ⟨φ', rfl⟩ := QuotientAddGroup.mk_surjective x'
    exact ⟨φ', h.holonomy_eq_of_identifies hfree hinj hinj' ξ hT hT' hid⟩

end SpineCalculus.MoveTransport

end
