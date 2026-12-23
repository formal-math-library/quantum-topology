import Canon.Other.Proofs.Lemmas.QuantumInvariant.Kuperberg
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.CurveContraction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Moves.Integral
import Mathlib.Data.List.Rotate

/-!
# Moves on crossing lists that keep the contraction

The contraction does not depend on the basis, on the numbering of crossings and circles, on the
point at which a circle starts or on its direction; exchanging the two families replaces the Hopf
algebra by its dual; a circle without crossings multiplies by the dimension.
-/

open Module Coalgebra

namespace Canon.Kuperberg

noncomputable section

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H]
  {ι : Type*} [Fintype ι] (b : Basis ι k H) {g g' n : ℕ}
  {upper : Fin g → List (Fin n)} {lower : Fin g' → List (Fin n)} {s : Fin n → Bool}

/-- The contraction as a sum of two multilinear forms at dual bases. -/
theorem circleContraction_eq_circleTensor (hu : ∀ i, (upper i).Nodup)
    (hu' : ∀ p, ∃! i, p ∈ upper i) (hl : ∀ j, (lower j).Nodup) (hl' : ∀ p, ∃! j, p ∈ lower j) :
    circleContraction k H b upper lower s = ∑ f : Fin n → ι,
      (circleTensor upper hu hu' (regularTrace k H)).compLinearMap
          (fun p => signedElement k H (s p)) (fun p => b (f p)) *
        circleTensor lower hl hl' (regularTrace k (DualHopf k H))
          (fun p => DualHopf.toDual.symm (b.coord (f p))) := by
  simp only [MultilinearMap.compLinearMap_apply, circleTensor_apply]
  rfl

/-- The contraction does not depend on the basis. -/
theorem circleContraction_basis {κ : Type*} [Fintype κ] (c : Basis κ k H)
    (hu : ∀ i, (upper i).Nodup) (hu' : ∀ p, ∃! i, p ∈ upper i) (hl : ∀ j, (lower j).Nodup)
    (hl' : ∀ p, ∃! j, p ∈ lower j) :
    circleContraction k H b upper lower s = circleContraction k H c upper lower s := by
  rw [circleContraction_eq_circleTensor b hu hu' hl hl',
    circleContraction_eq_circleTensor c hu hu' hl hl']
  exact sum_contraction_eq (P := Fin n) DualHopf.toDual.symm b c _ _

/-- Renumbering crossings and circles does not change the contraction. -/
theorem circleContraction_equiv {g₁ g₁' n₁ : ℕ} {upper₁ : Fin g₁ → List (Fin n₁)}
    {lower₁ : Fin g₁' → List (Fin n₁)} {s₁ : Fin n₁ → Bool} (e : Fin n ≃ Fin n₁)
    (σ : Fin g ≃ Fin g₁) (τ : Fin g' ≃ Fin g₁') (hu : ∀ i, upper₁ (σ i) = (upper i).map e)
    (hl : ∀ j, lower₁ (τ j) = (lower j).map e) (hs : ∀ p, s₁ (e p) = s p) :
    circleContraction k H b upper₁ lower₁ s₁ = circleContraction k H b upper lower s := by
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl ι)).symm _ _ fun f => ?_
  rw [← σ.prod_comp, ← τ.prod_comp]
  simp only [hu, hl, List.map_map, Function.comp_def, hs]
  simp [Equiv.arrowCongr, Function.comp_def]

/-- The value of the regular trace at an ordered product only depends on the cyclic order. -/
theorem regularTrace_prod_eq_of_isRotated {B : Type*} [Ring B] [Algebra k B] {l l' : List B}
    (h : l ~r l') : regularTrace k B l'.prod = regularTrace k B l.prod := by
  obtain ⟨m, rfl⟩ := h
  conv_rhs => rw [← List.take_append_drop (m % l.length) l, List.prod_append]
  rw [List.rotate_eq_drop_append_take_mod, List.prod_append, regularTrace_comm]

/-- The starting points of the circles do not matter. -/
theorem circleContraction_isRotated {upper₁ : Fin g → List (Fin n)}
    {lower₁ : Fin g' → List (Fin n)} (hu : ∀ i, upper i ~r upper₁ i)
    (hl : ∀ j, lower j ~r lower₁ j) :
    circleContraction k H b upper₁ lower₁ s = circleContraction k H b upper lower s := by
  refine Fintype.sum_congr _ _ fun f => ?_
  exact congrArg₂ (· * ·)
    (Fintype.prod_congr _ _ fun i => regularTrace_prod_eq_of_isRotated ((hu i).map _))
    (Fintype.prod_congr _ _ fun j => regularTrace_prod_eq_of_isRotated ((hl j).map _))

variable [Module.Finite k H]

/-- Exchanging the two families and replacing the Hopf algebra by its dual does not change the
contraction. -/
theorem circleContraction_dual {κ : Type*} [Fintype κ] (b' : Basis κ k (DualHopf k H))
    (hu : ∀ i, (upper i).Nodup) (hu' : ∀ p, ∃! i, p ∈ upper i) (hl : ∀ j, (lower j).Nodup)
    (hl' : ∀ p, ∃! j, p ∈ lower j) :
    circleContraction k (DualHopf k H) b' lower upper s =
      circleContraction k H b upper lower s := by
  classical
  let c := Module.finBasis k H
  let c' : Basis _ k (DualHopf k H) := c.dualBasis.map DualHopf.toDual.symm
  rw [circleContraction_basis b' c' hl hl' hu hu', circleContraction_basis b c hu hu' hl hl']
  have hb' : ∀ i, c' i = DualHopf.toDual.symm (c.coord i) := fun i => by simp [c']
  have hcoord : ∀ i, DualHopf.toDual.symm (c'.coord i) = bidualAlgEquiv (c i) := by
    intro i
    refine DualHopf.toDual.injective (c'.ext fun j => ?_)
    simp only [LinearEquiv.apply_symm_apply, Basis.coord_apply, Basis.repr_self, bidualAlgEquiv,
      AlgEquiv.ofLinearEquiv_apply, toDual_bidual, Finsupp.single_apply]
    rw [hb', LinearEquiv.apply_symm_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [circleContraction_eq_circleTensor c hu hu' hl hl']
  refine Eq.trans ?_ (kuperbergValue_swap_dual.contraction_slide c s
    (circleTensor upper hu hu' (regularTrace k H))
    (circleTensor lower hl hl' (regularTrace k (DualHopf k H))))
  refine Fintype.sum_congr _ _ fun f => ?_
  rw [mul_comm]
  simp only [hb', hcoord, MultilinearMap.compLinearMap_apply, circleTensor_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (regularTrace_algEquiv (bidualAlgEquiv (k := k) (H := H))
    ((upper i).map fun p => c (f p)).prod)
  congr 1
  rw [map_list_prod]
  exact congrArg List.prod List.map_map.symm

/-- A lower circle without crossings multiplies the contraction by the dimension. -/
theorem circleContraction_cons_nil_lower :
    circleContraction k H b upper (Fin.cons [] lower) s =
      (finrank k H : k) * circleContraction k H b upper lower s := by
  rw [circleContraction, circleContraction, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun f => ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.map_nil, List.prod_nil]
  rw [regularTrace_apply, map_one, LinearMap.trace_one, DualHopf.toDual.finrank_eq,
    Subspace.dual_finrank_eq]
  ring

section Reverse

/-- The signs after reversing one circle: those of its crossings change. -/
def reverseSigns (s : Fin n → Bool) (l : List (Fin n)) : Fin n → Bool :=
  fun p => bif decide (p ∈ l) then !s p else s p

variable [IsInvolutoryHopf k H] [NeZero (finrank k H : k)]

omit [Module.Finite k H] [NeZero (finrank k H : k)] in
/-- The antipode turns a product of signed elements round and flips their signs. -/
theorem antipode_prod_signedElement (l : List (Fin n)) (s : Fin n → Bool) (x : Fin n → H) :
    HopfAlgebra.antipode k (l.map fun p => signedElement k H (s p) (x p)).prod =
      (l.reverse.map fun p => signedElement k H (!s p) (x p)).prod := by
  induction l with
  | nil => simp [HopfAlgebra.antipode_one]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, HopfAlgebra.antipode_mul_antidistrib, ih,
      List.reverse_cons, List.map_append, List.prod_append]
    congr 1
    cases h : s p <;> simp [signedElement, h, IsInvolutoryHopf.antipode_antipode]

/-- Reversing an upper circle and changing the signs of its crossings keeps the contraction. -/
theorem circleContraction_reverse_upper (hu' : ∀ p, ∃! i, p ∈ upper i) (i : Fin g) :
    circleContraction k H b (Function.update upper i (upper i).reverse) lower
        (reverseSigns s (upper i)) =
      circleContraction k H b upper lower s := by
  refine Fintype.sum_congr _ _ fun f => congrArg (· * _) (Fintype.prod_congr _ _ fun j => ?_)
  rcases eq_or_ne j i with rfl | h
  · rw [Function.update_self, ← regularTrace_antipode, antipode_prod_signedElement,
      List.reverse_reverse]
    congr 2
    refine List.map_congr_left fun p hp => ?_
    simp [reverseSigns, hp]
  · rw [Function.update_of_ne h]
    congr 2
    refine List.map_congr_left fun p hp => ?_
    have : p ∉ upper i := fun hi => h ((hu' p).unique hp hi)
    simp [reverseSigns, this]

/-- Reversing a lower circle and changing the signs of its crossings keeps the contraction. -/
theorem circleContraction_reverse_lower (hu : ∀ i, (upper i).Nodup)
    (hu' : ∀ p, ∃! i, p ∈ upper i) (hl : ∀ j, (lower j).Nodup) (hl' : ∀ p, ∃! j, p ∈ lower j)
    (j : Fin g') :
    circleContraction k H b upper (Function.update lower j (lower j).reverse)
        (reverseSigns s (lower j)) =
      circleContraction k H b upper lower s := by
  have hmem : ∀ p j₁, p ∈ Function.update lower j (lower j).reverse j₁ ↔ p ∈ lower j₁ :=
    fun p j₁ => by rcases eq_or_ne j₁ j with rfl | h <;> simp [*]
  have hl₁ : ∀ j₁, (Function.update lower j (lower j).reverse j₁).Nodup := fun j₁ => by
    rcases eq_or_ne j₁ j with rfl | h <;> simp [*]
  rw [← circleContraction_dual b (Module.finBasis k (DualHopf k H)) hu hu' hl₁
      (fun p => by simpa only [hmem] using hl' p),
    ← circleContraction_dual b (Module.finBasis k (DualHopf k H)) hu hu' hl hl',
    circleContraction_reverse_upper _ hl']

end Reverse

end

end Canon.Kuperberg
