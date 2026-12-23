/-
Combinatorial flattenings of one-cusped ideal triangulations.
-/
import Canon.Lemmas.SpineCalculus.Flattening.Exists
import Canon.Lemmas.SpineCalculus.NeumannZagier.EdgeRowRank
import Canon.SpineCalculus.NeumannZagier.Proofs.OneCusp
import Canon.SpineCalculus.NeumannZagier.Statements

/-!
# Existence of combinatorial flattenings

A normal loop gives integer corner weights whose flux is that of the loop up to sign, and natural
corner weights, the numbers of steps at the corners, which count the crossings through each side.
So the general existence theorem applies to two loops whose classes form a basis.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

open scoped Manifold

namespace SpineCalculus

section Loops

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- The number of steps of a loop that cut off a corner. -/
def stepCount (L : T.CuspLoop) (t : T.Tet) (a c : Fin 4) : ℤ :=
  ∑ i, if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 1 = c then 1 else 0

/-- The corner weights of a loop are congruent modulo two to the numbers of steps. -/
theorem two_dvd_loopWeight_sub_stepCount (L : T.CuspLoop) (t : T.Tet) (a c : Fin 4) :
    (2 : ℤ) ∣ loopWeight L t a c - stepCount L t a c := by
  classical
  rw [loopWeight, stepCount, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  split_ifs
  · rcases Int.units_eq_one_or (Perm.sign (L.step i).2) with h | h <;> simp [h]
  · simp

open Classical in
/-- The steps at the two ends of a side are those that enter or leave through it. -/
theorem stepCount_add (L : T.CuspLoop) (t : T.Tet) (π : Perm (Fin 4)) :
    stepCount L t (π 0) (π 2) + stepCount L t (π 0) (π 3) =
      (∑ i, if entrySide L i = (t, π 0, π 1) then (1 : ℤ) else 0) +
        ∑ i, if exitSide L i = (t, π 0, π 1) then (1 : ℤ) else 0 := by
  simp only [stepCount, entrySide, exitSide, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨s, σ, hx⟩ : ∃ s σ, L.step i = (s, σ) := ⟨_, _, rfl⟩
  simp only [hx]
  clear hx
  by_cases h : s = t
  · subst h
    simp only [Prod.mk.injEq, true_and]
    revert σ π
    decide +kernel
  · simp [h]

/-- Glued sides have the same number of steps at their ends. -/
theorem stepCount_glue (L : T.CuspLoop) (f : T.Face) (π : Perm (Fin 4))
    (hb : π 1 = (T.side (f, false)).2) :
    stepCount L (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 2)) +
        stepCount L (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 3)) =
      stepCount L (T.side (f, false)).1 (π 0) (π 2) +
        stepCount L (T.side (f, false)).1 (π 0) (π 3) := by
  classical
  have key : ∀ y, (∑ i, if entrySide L i = gluedTriangleSide T y then (1 : ℤ) else 0) =
      ∑ i, if exitSide L i = y then (1 : ℤ) else 0 := fun y => by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1)))]
    refine sum_congr rfl fun i _ => ?_
    simp only [Equiv.coe_addRight, entrySide_succ, gluedTriangleSide_involutive.injective.eq_iff]
  have hy : gluedTriangleSide T ((T.side (f, false)).1, π 0, π 1) =
      ((T.side (f, true)).1, T.perm f (π 0), T.perm f (π 1)) := by
    rw [hb, gluedTriangleSide, neighbourSide_side_false, gluingPerm_side_false, T.perm_apex]
  rw [stepCount_add L (T.side (f, false)).1 π, ← key, hy,
    show T.perm f (π 0) = (T.perm f * π) 0 from rfl,
    show T.perm f (π 2) = (T.perm f * π) 2 from rfl,
    show T.perm f (π 3) = (T.perm f * π) 3 from rfl,
    stepCount_add L (T.side (f, true)).1 (T.perm f * π), ← key ((T.side (f, true)).1, _, _)]
  simp only [Perm.mul_apply, ← hy, gluedTriangleSide_involutive _]
  exact add_comm _ _

end Loops

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **Combinatorial flattenings with vanishing peripheral values exist.**

Route: Neumann's integrality and parity lemmas are replaced by duality with `ℚ/ℤ`
(`exists_flattening_of_basis`): a basis of the peripheral classes makes the peripheral
coefficients twice integral (`two_nsmul_eq_zero_of_oppositeSum_eq`), one cusp makes the edge
coefficients a constant plus halves (`exists_two_nsmul_eq`), and counting side sums over the faces
gives the parity (`even_sum_of_oppositeSum`). -/
theorem exists_combinatorialFlattening_proved (T : GluedTetrahedra M)
    (hM : Nonempty (Manifold3.BoundaryTori M 1)) (hT : T.IsOrientedIdeal)
    (L L' : T.CuspLoop) (_hL : IsSimpleLoop L) (_hL' : IsSimpleLoop L')
    (hbasis : Function.Bijective fun c : ℤ × ℤ => c.1 • loopClass L + c.2 • loopClass L') :
    Fintype.card T.Edge = Fintype.card T.Tet ∧
      ∃ f, T.IsCombinatorialFlattening L f ∧ T.IsCombinatorialFlattening L' f := by
  have hC := isOneCusped_of_boundaryTori hT hM
  have hcusp := exists_eqvGen_of_isOneCusped hC
  have hcard := card_edge_of_isOneCusped hC
  have hclass : ∀ (φ : T.peripheralCycles) (c : ℤ × ℤ),
      (QuotientAddGroup.mk φ : T.PeripheralHomology) = c.1 • loopClass L + c.2 • loopClass L' ↔
        (φ : T.Tet → Fin 4 → Fin 4 → ℤ) - (c.1 • loopFlux L + c.2 • loopFlux L') ∈
          T.peripheralBoundaries := by
    intro φ c
    rw [loopClass, loopClass, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul,
      ← QuotientAddGroup.mk_add, eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroupClass.coe_zsmul]
    rw [neg_add_eq_sub]
  obtain ⟨f, h1, h2, h3⟩ := exists_flattening_of_basis (ι := Fin 2) hT hcusp hcard
    (fun i => loopWeight (![L, L'] i)) (fun i => stepCount (![L, L'] i))
    (fun i => NeumannZagier.sideFlux_loopWeight_mem _)
    (fun z hz => by
      obtain ⟨c, hc⟩ := hbasis.2 (QuotientAddGroup.mk ⟨z, hz⟩)
      refine ⟨![-c.1, -c.2], ?_⟩
      have := (hclass ⟨z, hz⟩ c).1 hc.symm
      simpa only [Fin.sum_univ_two, NeumannZagier.sideFlux_loopWeight_eq_neg, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_smul, smul_neg, neg_neg] using this)
    (fun c hc => by
      have h0 := (hclass 0 (c 0, c 1)).2 (by
        simpa [Fin.sum_univ_two, NeumannZagier.sideFlux_loopWeight_eq_neg] using hc)
      have := hbasis.1 (a₁ := (c 0, c 1)) (a₂ := 0) (by
        simpa [QuotientAddGroup.mk_zero] using h0.symm)
      funext i
      fin_cases i
      · exact congrArg Prod.fst this
      · exact congrArg Prod.snd this)
    (fun i => two_dvd_loopWeight_sub_stepCount _) (fun i => stepCount_glue _)
  refine ⟨hcard, f, isCombinatorialFlattening_of_sums hT h1 h2 ?_,
    isCombinatorialFlattening_of_sums hT h1 h2 ?_⟩
  · have := h3 0
    rwa [show ![L, L'] 0 = L from rfl, turningRow_loopWeight] at this
  · have := h3 1
    rwa [show ![L, L'] 1 = L' from rfl, turningRow_loopWeight] at this

end SpineCalculus

end
