/-
Tests for trisection data, the bracket and admissibility.
-/
import Canon.FurtherTheory.TwoSidedIntegral
import Canon.Hopf.Triplet.Sanity
import Canon.Lemmas.FurtherTheory.TrisectionCoproductTensor
import Canon.Lemmas.HandleCalculus.CCC.BracketBasis
import Canon.Lemmas.HandleCalculus.CCC.BracketReversal
import Canon.Lemmas.HandleCalculus.CCC.PlainPairings
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Basic
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingCode
import Canon.Lemmas.HandleCalculus.TripletBracket.Cotraces
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Lemmas.Trisection.StateSum
import Canon.Lemmas.Trisection.TorusCurves
import Canon.Trisection.Code
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for trisection data

* Values: data without crossings, with one crossing of either sign, with two crossings on one
  curve, and the standard stabilising data; the cotrace of a group algebra.
* Examples: the products of counits of group algebras over `ℚ` are admissible; the cyclic
  triplet of `ℤ/N`, whose brackets of the stabilising datum and of the datum of the torus
  diagram are `N⁶` and `N ∑ ω^(-a²)`, and which is admissible.
* The source's notions: lists in which every intersection occurs twice, in two colours, are a
  datum; for involutory algebras the bracket can be calculated from any cointegrals.
* The source's table: for its cyclic triplet the four small data give the entries of p.58; for
  algebras of finite groups the bracket of any datum is a sum over labellings of the curves.
* Procedure: the bracket is the sum over one index for each place of
  coproduct tensors without input and pairings; for a group algebra and its dual a commutator
  datum gives the number of commuting pairs, up to powers of the dimensions.
* Link: the stabilising datum is the datum of a standard stabilising diagram.
* Laws: the bracket depends only on the cyclic order on each curve, not on the direction in
  which a curve is run for doublets of involutory algebras, and is multiplicative for
  the sum of two data, so that stabilisation multiplies it by that of the stabilising datum.
* Choices: the sum does not see the bases, the numbering or a cyclic shift of the colours.
* Non-examples: no datum of genus zero has a crossing; a triplet over `ℚ` with bracket `16` is
  not admissible; the same pairings for the group of order
  two over the field with two elements are not admissible; three plain Hopf pairings with the
  identity that pairs the first legs give a state sum that a slide changes, so they are not a
  triplet, while for doublets the same slide keeps it.
-/

namespace Trisection.CodeSanity

open Coalgebra WithConv TensorProduct

noncomputable section

universe u

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]

/-- Non-example. There is no datum of genus zero with a crossing. -/
theorem num_eq_zero_of_genus_zero (D : Code 0) : D.numAB = 0 ∧ D.numBC = 0 ∧ D.numCA = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> by_contra h
  · simpa using D.curveA_once.2 (Sum.inl ⟨0, Nat.pos_of_ne_zero h⟩)
  · simpa using D.curveC_once.2 (Sum.inl ⟨0, Nat.pos_of_ne_zero h⟩)
  · simpa using D.curveA_once.2 (Sum.inr ⟨0, Nat.pos_of_ne_zero h⟩)

/-- Law. Each crossing lies once on the curves of each of its colours. -/
theorem length_curves {g : ℕ} (D : Code g) :
    (List.ofFn D.curveA).flatten.length = D.numAB + D.numCA ∧
      (List.ofFn D.curveB).flatten.length = D.numAB + D.numBC ∧
      (List.ofFn D.curveC).flatten.length = D.numBC + D.numCA := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← List.toFinset_card_of_nodup D.curveA_once.1,
      Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (D.curveA_once.2 x)]
    simp
  · rw [← List.toFinset_card_of_nodup D.curveB_once.1,
      Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (D.curveB_once.2 x)]
    simp
  · rw [← List.toFinset_card_of_nodup D.curveC_once.1,
      Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (D.curveC_once.2 x)]
    simp

/-- The datum of genus `g` without crossings. -/
def unlinked (g : ℕ) : Code g where
  numAB := 0
  numBC := 0
  numCA := 0
  curveA := fun _ => []
  curveB := fun _ => []
  curveC := fun _ => []
  signAB := Fin.elim0
  signBC := Fin.elim0
  signCA := Fin.elim0
  curveA_once := ⟨by simp, by rintro (x | x) <;> exact x.elim0⟩
  curveB_once := ⟨by simp, by rintro (x | x) <;> exact x.elim0⟩
  curveC_once := ⟨by simp, by rintro (x | x) <;> exact x.elim0⟩

/-- The datum of genus one with one crossing, of sign `ε`, between the `α`- and the `β`-curve. -/
def oneCrossing (ε : ℤˣ) : Code 1 where
  numAB := 1
  numBC := 0
  numCA := 0
  curveA := fun _ => [Sum.inl 0]
  curveB := fun _ => [Sum.inl 0]
  curveC := fun _ => []
  signAB := fun _ => ε
  signBC := Fin.elim0
  signCA := Fin.elim0
  curveA_once := ⟨by simp, by
    rintro (x | x)
    · simp [Subsingleton.elim x 0]
    · exact x.elim0⟩
  curveB_once := ⟨by simp, by
    rintro (x | x)
    · simp [Subsingleton.elim x 0]
    · exact x.elim0⟩
  curveC_once := ⟨by simp, by rintro (x | x) <;> exact x.elim0⟩

/-- The datum of genus one with one crossing, of sign `1`, between the `β`- and the `κ`-curve. -/
def crossingBC : Code 1 where
  numAB := 0
  numBC := 1
  numCA := 0
  curveA := fun _ => []
  curveB := fun _ => [Sum.inr 0]
  curveC := fun _ => [Sum.inl 0]
  signAB := Fin.elim0
  signBC := fun _ => 1
  signCA := Fin.elim0
  curveA_once := ⟨by simp, by rintro (x | x) <;> exact x.elim0⟩
  curveB_once := ⟨by simp, by
    rintro (x | x)
    · exact x.elim0
    · simp [Subsingleton.elim x 0]⟩
  curveC_once := ⟨by simp, by
    rintro (x | x)
    · simp [Subsingleton.elim x 0]
    · exact x.elim0⟩

/-- The datum of genus one whose `α`-curve crosses first the `β`- and then the `κ`-curve. -/
def twoCrossings : Code 1 where
  numAB := 1
  numBC := 0
  numCA := 1
  curveA := fun _ => [Sum.inl 0, Sum.inr 0]
  curveB := fun _ => [Sum.inl 0]
  curveC := fun _ => [Sum.inr 0]
  signAB := fun _ => 1
  signBC := Fin.elim0
  signCA := fun _ => 1
  curveA_once := ⟨by simp, by rintro (x | x) <;> simp [Subsingleton.elim x 0]⟩
  curveB_once := ⟨by simp, by
    rintro (x | x)
    · simp [Subsingleton.elim x 0]
    · exact x.elim0⟩
  curveC_once := ⟨by simp, by
    rintro (x | x)
    · exact x.elim0
    · simp [Subsingleton.elim x 0]⟩

/-- The datum of genus two whose first `α`-curve crosses first the two `β`-curves, with the signs
`1` and `-1`, and then the first `κ`-curve. -/
def threeCrossings : Code 2 where
  numAB := 2
  numBC := 0
  numCA := 1
  curveA := ![[Sum.inl 0, Sum.inl 1, Sum.inr 0], []]
  curveB := ![[Sum.inl 0], [Sum.inl 1]]
  curveC := ![[Sum.inr 0], []]
  signAB := ![1, -1]
  signBC := Fin.elim0
  signCA := ![1]
  curveA_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩
  curveB_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩
  curveC_once := ⟨by decide, by rintro (x | x) <;> fin_cases x; simp [List.ofFn_succ]⟩

/-- The convolution product at an element. -/
theorem convMul_eq {M : Type*} [Ring M] [HopfAlgebra k M] (f h : WithConv (M →ₗ[k] k)) (x : M) :
    (f * h) x = LinearMap.mul' k k (TensorProduct.map f.ofConv h.ofConv (comul (R := k) x)) :=
  rfl

/-- The coordinates sum to the identity. -/
theorem sum_coord_mul {M ι : Type*} [AddCommGroup M] [Module k M] [Fintype ι]
    (b : Module.Basis ι k M) (F : M →ₗ[k] k) (x : M) :
    ∑ a, b.coord a x * F (b a) = F x := by
  conv_rhs => rw [← b.sum_repr x]
  rw [map_sum]
  simp [Module.Basis.coord_apply]

/-- The coordinates sum to the identity in the first factor of a convolution product. -/
theorem sum_conv_left {M N ι : Type*} [Ring M] [HopfAlgebra k M] [Fintype ι]
    [AddCommGroup N] [Module k N] (b : Module.Basis ι k M) (F : M →ₗ[k] k)
    (h : WithConv (M →ₗ[k] k)) (x : M) :
    ∑ a, (toConv (b.coord a) * h) x * F (b a) = (toConv F * h) x := by
  simp only [convMul_eq]
  induction comul (R := k) x with
  | zero => simp
  | tmul u v =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
    rw [← sum_coord_mul b F u, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  | add u v hu hv => simp only [map_add, add_mul, Finset.sum_add_distrib, hu, hv]

/-- The coordinates sum to the identity in the second factor of a convolution product. -/
theorem sum_conv_right {M ι : Type*} [Ring M] [HopfAlgebra k M] [Fintype ι]
    (b : Module.Basis ι k M) (F : M →ₗ[k] k) (h : WithConv (M →ₗ[k] k)) (x : M) :
    ∑ a, (h * toConv (b.coord a)) x * F (b a) = (h * toConv F) x := by
  simp only [convMul_eq]
  induction comul (R := k) x with
  | zero => simp
  | tmul u v =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
    rw [← sum_coord_mul b F v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  | add u v hu hv => simp only [map_add, add_mul, Finset.sum_add_distrib, hu, hv]

variable (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

/-- Value. Without crossings each curve gives the counit of its element. -/
theorem stateSum_unlinked (g : ℕ) :
    (unlinked g).stateSum P Q R ΛA ΛB ΛC =
      (counit (R := k) ΛA * counit (R := k) ΛB * counit (R := k) ΛC) ^ g := by
  simp only [Code.stateSum, unlinked, List.map_nil, List.prod_nil]
  change ∑ _a : Fin 0 → Fin _, ∑ _b : Fin 0 → Fin _, ∑ _c : Fin 0 → Fin _, _ = _
  simp [Finset.prod_const, mul_pow]

/-- Value. One crossing pairs the two elements, the antipode being applied to the first one for
the sign `-1`, and the curve without crossings gives the counit. -/
theorem stateSum_oneCrossing :
    (oneCrossing 1).stateSum P Q R ΛA ΛB ΛC = P ΛA ΛB * counit (R := k) ΛC ∧
      (oneCrossing (-1)).stateSum P Q R ΛA ΛB ΛC =
        P (HopfAlgebra.antipode k ΛA) ΛB * counit (R := k) ΛC := by
  have key : ∀ ε : ℤˣ, (oneCrossing ε).stateSum P Q R ΛA ΛB ΛC =
      P (Code.signMap k ε ΛA) ΛB * counit (R := k) ΛC := by
    intro ε
    simp only [Code.stateSum, oneCrossing, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Sum.elim_inl, Fin.prod_univ_one]
    change ∑ a : Fin 1 → Fin _, ∑ _b : Fin 0 → Fin _, ∑ _c : Fin 0 → Fin _, _ = _
    rw [← (Equiv.funUnique (Fin 1) (Fin (Module.finrank k A))).symm.sum_comp]
    simp only [Fintype.sum_unique, Equiv.funUnique_symm_apply, uniqueElim_const]
    rw [← Finset.sum_mul]
    have h := sum_coord_mul (Module.finBasis k A) (P.flip ΛB ∘ₗ Code.signMap k ε) ΛA
    simp only [LinearMap.comp_apply, LinearMap.flip_apply] at h
    rw [← h]
    simp
  exact ⟨by simp [key, Code.signMap], by simp [key, Code.signMap]⟩

/-- Value. One crossing between the curves of the second and the third colour pairs their
elements. -/
theorem stateSum_crossingBC :
    crossingBC.stateSum P Q R ΛA ΛB ΛC = counit (R := k) ΛA * Q ΛB ΛC := by
  simp only [Code.stateSum, crossingBC, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_one, Code.signMap,
    if_true, LinearMap.id_coe, id_eq]
  change ∑ _a : Fin 0 → Fin _, ∑ b : Fin 1 → Fin _, ∑ _c : Fin 0 → Fin _, _ = _
  simp only [← (Equiv.funUnique (Fin 1) (Fin (Module.finrank k B))).symm.sum_comp,
    Fintype.sum_unique, Equiv.funUnique_symm_apply, uniqueElim_const, mul_assoc,
    ← Finset.mul_sum]
  have h := sum_coord_mul (Module.finBasis k B) (Q.flip ΛC) ΛB
  simp only [LinearMap.flip_apply] at h
  rw [← h]
  simp

/-- Value. Two crossings on one curve use the coproduct, in the order along the curve. -/
theorem stateSum_twoCrossings :
    twoCrossings.stateSum P Q R ΛA ΛB ΛC =
      LinearMap.mul' k k (TensorProduct.map (P.flip ΛB) (R ΛC) (comul (R := k) ΛA)) := by
  simp only [Code.stateSum, twoCrossings, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_one,
    Code.signMap, if_true, LinearMap.id_coe, id_eq]
  change ∑ a : Fin 1 → Fin _, ∑ _b : Fin 0 → Fin _, ∑ c : Fin 1 → Fin _, _ = _
  rw [← (Equiv.funUnique (Fin 1) (Fin (Module.finrank k A))).symm.sum_comp]
  simp only [Fintype.sum_unique,
    ← (Equiv.funUnique (Fin 1) (Fin (Module.finrank k C))).symm.sum_comp,
    Equiv.funUnique_symm_apply, uniqueElim_const]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  have h : ∀ c, ∑ a, (toConv ((Module.finBasis k A).coord a) *
      toConv (R (Module.finBasis k C c))) ΛA * P (Module.finBasis k A a) ΛB =
      (toConv (P.flip ΛB) * toConv (R (Module.finBasis k C c))) ΛA :=
    fun c => sum_conv_left (N := k) _ (P.flip ΛB) _ ΛA
  simp only [h]
  simp only [convMul_eq]
  induction comul (R := k) ΛA with
  | zero => simp
  | tmul u v =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
    have h2 := sum_coord_mul (Module.finBasis k C) (R.flip v) ΛC
    simp only [LinearMap.flip_apply] at h2 ⊢
    rw [← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  | add u v hu hv => simp only [map_add, add_mul, Finset.sum_add_distrib, hu, hv]

/-- A form is the combination of the coordinates with its values at the basis. -/
theorem sum_smul_toConv_coord {M ι : Type*} [AddCommGroup M] [Module k M] [Fintype ι]
    (b : Module.Basis ι k M) (F : M →ₗ[k] k) :
    ∑ a, F (b a) • toConv (b.coord a) = toConv F := by
  classical
  simp only [← toConv_smul, ← toConv_sum]
  refine congrArg toConv (b.ext fun i => ?_)
  simp

/-- Value. On one curve the crossings are read in the order of its list, and the antipode goes to
the factor of the first colour at the crossing of sign `-1`; the curves without crossings give the
counit. -/
theorem stateSum_threeCrossings :
    threeCrossings.stateSum P Q R ΛA ΛB ΛC =
      (toConv (P.flip ΛB) * (toConv (P.flip ΛB ∘ₗ HopfAlgebra.antipode k) * toConv (R ΛC))) ΛA *
        counit (R := k) ΛA * counit (R := k) ΛC := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hR : toConv (R ΛC) = ∑ c, (Module.finBasis k C).coord c ΛC •
      toConv (R (Module.finBasis k C c)) := by
    conv_lhs => rw [← (Module.finBasis k C).sum_repr ΛC]
    simp only [map_sum, map_smul, toConv_sum, toConv_smul, Module.Basis.coord_apply]
  rw [hR, ← sum_smul_toConv_coord (Module.finBasis k A) (P.flip ΛB),
    ← sum_smul_toConv_coord (Module.finBasis k A) (P.flip ΛB ∘ₗ HopfAlgebra.antipode k)]
  simp only [Code.stateSum, threeCrossings, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Sum.elim_inl, Sum.elim_inr, Code.signMap, if_true, hne, if_false, LinearMap.id_coe, id_eq,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  change ∑ a : Fin 2 → Fin _, ∑ _b : Fin 0 → Fin _, ∑ c : Fin 1 → Fin _, _ = _
  simp only [← (piFinTwoEquiv fun _ => Fin (Module.finrank k A)).symm.sum_comp,
    ← (Equiv.funUnique (Fin 1) (Fin (Module.finrank k C))).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_unique, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one,
    Equiv.funUnique_symm_apply, uniqueElim_const]
  simp only [ofConv_sum, ofConv_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
    Finset.smul_sum, smul_eq_mul]
  conv_rhs => rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  change _ * counit (R := k) ΛA * (P _ ΛB * P _ ΛB) * (_ * counit (R := k) ΛC) =
    _ * (P _ ΛB * (P _ ΛB * _)) * _ * _
  ring

/-- A sum over the indices of three blocks is the product of the three sums. -/
theorem sum_three_blocks {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → γ → k)
    (g : α → β → k) (h : β → γ → k) :
    ∑ a : Fin 2 → α, ∑ b : Fin 2 → β, ∑ c : Fin 2 → γ, f (a 0) (c 0) * g (a 1) (b 0) *
      h (b 1) (c 1) = (∑ a, ∑ c, f a c) * (∑ a, ∑ b, g a b) * ∑ b, ∑ c, h b c := by
  have ea : ∀ F : (Fin 2 → α) → k,
      ∑ a, F a = ∑ x, ∑ y, F ((piFinTwoEquiv fun _ => α).symm (x, y)) := fun F => by
    rw [← (piFinTwoEquiv fun _ => α).symm.sum_comp, Fintype.sum_prod_type]
  have eb : ∀ F : (Fin 2 → β) → k,
      ∑ a, F a = ∑ x, ∑ y, F ((piFinTwoEquiv fun _ => β).symm (x, y)) := fun F => by
    rw [← (piFinTwoEquiv fun _ => β).symm.sum_comp, Fintype.sum_prod_type]
  have ec : ∀ F : (Fin 2 → γ) → k,
      ∑ a, F a = ∑ x, ∑ y, F ((piFinTwoEquiv fun _ => γ).symm (x, y)) := fun F => by
    rw [← (piFinTwoEquiv fun _ => γ).symm.sum_comp, Fintype.sum_prod_type]
  rw [ea]
  simp only [eb, ec, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun p : α × α × β × β × γ × γ =>
        (p.2.2.2.1, p.2.2.2.2.2, p.2.1, p.2.2.1, p.1, p.2.2.2.2.1)
      invFun := fun q : β × γ × α × β × α × γ =>
        (q.2.2.2.2.1, q.2.2.1, q.2.2.2.1, q.1, q.2.2.2.2.2, q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Value. In each block of the standard stabilising datum the two crossings, as intersections of
the crossing curve with the two parallel curves, have the same sign. -/
theorem sign_stabilising :
    Code.stabilising.signAB (0 : Fin 2) = -Code.stabilising.signCA (0 : Fin 2) ∧
      Code.stabilising.signBC (0 : Fin 2) = -Code.stabilising.signAB (1 : Fin 2) ∧
      Code.stabilising.signCA (1 : Fin 2) = -Code.stabilising.signBC (1 : Fin 2) := by
  decide

/-- Value. In the standard stabilising datum each block pairs the crossing curve with the two
parallel ones, with the antipode at one of the two crossings. -/
theorem stateSum_stabilising :
    Code.stabilising.stateSum P Q R ΛA ΛB ΛC =
      LinearMap.mul' k k (TensorProduct.map (P.flip ΛB) (R (HopfAlgebra.antipode k ΛC))
        (comul (R := k) ΛA)) *
      LinearMap.mul' k k (TensorProduct.map (P (HopfAlgebra.antipode k ΛA)) (Q.flip ΛC)
        (comul (R := k) ΛB)) *
      LinearMap.mul' k k (TensorProduct.map (Q (HopfAlgebra.antipode k ΛB)) (R.flip ΛA)
        (comul (R := k) ΛC)) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [Code.stateSum, Code.stabilising, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, Sum.elim_inl, Sum.elim_inr,
    Code.signMap, if_true, hne, if_false, LinearMap.id_coe, id_eq]
  change ∑ a : Fin 2 → Fin _, ∑ b : Fin 2 → Fin _, ∑ c : Fin 2 → Fin _, _ = _
  let eA := Module.finBasis k A
  let eB := Module.finBasis k B
  let eC := Module.finBasis k C
  let f := fun a c => (toConv (eA.coord a) * toConv (R (HopfAlgebra.antipode k (eC c)))) ΛA *
    P (eA a) ΛB * eC.coord c ΛC
  let g := fun a b => (toConv (P (HopfAlgebra.antipode k (eA a))) * toConv (eB.coord b)) ΛB *
    eA.coord a ΛA * Q (eB b) ΛC
  let h := fun b c => (toConv (Q (HopfAlgebra.antipode k (eB b))) * toConv (eC.coord c)) ΛC *
    R (eC c) ΛA * eB.coord b ΛB
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl
    fun c _ => show _ = f (a 0) (c 0) * g (a 1) (b 0) * h (b 1) (c 1) by
      simp only [f, g, h, eA, eB, eC]; ring).trans ?_
  rw [sum_three_blocks f g h]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    simp only [f, ← Finset.sum_mul]
    have hf : ∀ c,
        ∑ a, (toConv (eA.coord a) * toConv (R (HopfAlgebra.antipode k (eC c)))) ΛA * P (eA a) ΛB =
        (toConv (P.flip ΛB) * toConv (R (HopfAlgebra.antipode k (eC c)))) ΛA :=
      fun c => sum_conv_left (N := k) _ (P.flip ΛB) _ ΛA
    simp only [hf]
    simp only [convMul_eq]
    induction comul (R := k) ΛA with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
      have h2 := sum_coord_mul eC (R.flip v ∘ₗ HopfAlgebra.antipode k) ΛC
      simp only [LinearMap.comp_apply, LinearMap.flip_apply] at h2 ⊢
      rw [← h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    | add u v hu hv => simp only [map_add, add_mul, Finset.sum_add_distrib, hu, hv]
  · have hg : ∀ a,
        ∑ b, (toConv (P (HopfAlgebra.antipode k (eA a))) * toConv (eB.coord b)) ΛB * Q (eB b) ΛC =
        (toConv (P (HopfAlgebra.antipode k (eA a))) * toConv (Q.flip ΛC)) ΛB :=
      fun a => sum_conv_right _ (Q.flip ΛC) _ ΛB
    simp only [g, mul_right_comm _ (eA.coord _ ΛA), ← Finset.sum_mul, hg]
    simp only [convMul_eq]
    induction comul (R := k) ΛB with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
      have h2 := sum_coord_mul eA (P.flip u ∘ₗ HopfAlgebra.antipode k) ΛA
      simp only [LinearMap.comp_apply, LinearMap.flip_apply] at h2 ⊢
      rw [← h2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    | add u v hu hv => simp only [map_add, add_mul, Finset.sum_add_distrib, hu, hv]
  · have hh : ∀ b,
        ∑ c, (toConv (Q (HopfAlgebra.antipode k (eB b))) * toConv (eC.coord c)) ΛC * R (eC c) ΛA =
        (toConv (Q (HopfAlgebra.antipode k (eB b))) * toConv (R.flip ΛA)) ΛC :=
      fun b => sum_conv_right _ (R.flip ΛA) _ ΛC
    simp only [h, ← Finset.sum_mul, hh]
    simp only [convMul_eq]
    induction comul (R := k) ΛC with
    | zero => simp
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
      have h2 := sum_coord_mul eB (Q.flip u ∘ₗ HopfAlgebra.antipode k) ΛB
      simp only [LinearMap.comp_apply, LinearMap.flip_apply] at h2 ⊢
      rw [← h2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    | add u v hu hv => simp only [map_add, add_mul, Finset.sum_add_distrib, hu, hv]

/-- Value. The bracket without crossings is a power of the product of the dimensions. -/
theorem bracket_unlinked (g : ℕ) :
    (unlinked g).bracket P Q R = ((Module.finrank k A : k) * Module.finrank k B *
      Module.finrank k C) ^ g := by
  simp only [Code.bracket_eq_stateSum, stateSum_unlinked, Hopf.apply_regularElement,
    Hopf.evalLeft_counit, LinearMap.trace_id]

/-- Value. On one curve the cotrace is comultiplied to the crossings in the order of the list, and
the antipode goes to the factor of the first colour at the crossing of sign `-1`. -/
theorem bracket_threeCrossings :
    threeCrossings.bracket P Q R =
      (toConv (P.flip (Hopf.regularElement k B)) *
        (toConv (P.flip (Hopf.regularElement k B) ∘ₗ HopfAlgebra.antipode k) *
          toConv (R (Hopf.regularElement k C)))) (Hopf.regularElement k A) *
        Module.finrank k A * Module.finrank k C := by
  simp only [Code.bracket_eq_stateSum, stateSum_threeCrossings, Hopf.apply_regularElement counit,
    Hopf.evalLeft_counit, LinearMap.trace_id]

/-- Value. The cotrace of a group algebra is the sum of the elements of the group. -/
theorem regularElement_monoidAlgebra (G : Type*) [Group G] [Fintype G] :
    Hopf.regularElement k (MonoidAlgebra k G) = ∑ g : G, MonoidAlgebra.single g (1 : k) := by
  classical
  refine Hopf.eq_of_forall_dual_apply_eq (k := k) fun φ => ?_
  rw [Hopf.apply_regularElement, LinearMap.trace_eq_matrix_trace k (MonoidAlgebra.basis G k),
    map_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply, Hopf.evalLeft_apply,
    MonoidAlgebra.comul_single]
  simp [← MonoidAlgebra.basis_apply]

/-- Value. The bracket of one crossing between the curves of two groups sums the pairing over
the elements of both, inverted in the first group for the sign `-1`. -/
theorem bracket_oneCrossing {G G' G'' : Type*} [Group G] [Fintype G] [Group G'] [Fintype G']
    [Group G''] [Fintype G''] (P : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G' →ₗ[k] k)
    (Q : MonoidAlgebra k G' →ₗ[k] MonoidAlgebra k G'' →ₗ[k] k)
    (R : MonoidAlgebra k G'' →ₗ[k] MonoidAlgebra k G →ₗ[k] k) :
    (oneCrossing 1).bracket P Q R = (∑ g : G, ∑ g' : G', P (MonoidAlgebra.single g 1)
        (MonoidAlgebra.single g' 1)) * Fintype.card G'' ∧
      (oneCrossing (-1)).bracket P Q R = (∑ g : G, ∑ g' : G', P (MonoidAlgebra.single g⁻¹ 1)
        (MonoidAlgebra.single g' 1)) * Fintype.card G'' := by
  simp only [Code.bracket_eq_stateSum, (stateSum_oneCrossing P Q R _ _ _).1,
    (stateSum_oneCrossing P Q R _ _ _).2, regularElement_monoidAlgebra, map_sum,
    LinearMap.coe_sum, Finset.sum_apply]
  constructor <;> rw [Finset.sum_comm] <;> simp

/-- Value. For the products of the counits the bracket of the standard stabilising datum is the
cube of the product of the dimensions. -/
theorem bracket_stabilising_counit {A B C : Type u} [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
    [HopfAlgebra k C] [FiniteDimensional k C] :
    Code.stabilising.bracket
      ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := A)) (counit (R := k) (A := B)))
      ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := B)) (counit (R := k) (A := C)))
      ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := C)) (counit (R := k) (A := A))) =
      ((Module.finrank k A : k) * Module.finrank k B * Module.finrank k C) ^ 3 := by
  have key : ∀ {M : Type u} [Ring M] [HopfAlgebra k M] (s t : k) (x : M),
      LinearMap.mul' k k (TensorProduct.map (s • counit (R := k) (A := M))
        (t • counit (R := k) (A := M)) (comul (R := k) x)) = s * t * counit x := by
    intro M _ _ s t x
    rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right]
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    have e : LinearMap.mul' k k (TensorProduct.map (counit (R := k) (A := M))
        (counit (R := k) (A := M)) (comul (R := k) x)) = counit x := by
      have h := congrArg (fun f : WithConv (M →ₗ[k] k) => f x)
        (one_mul (1 : WithConv (M →ₗ[k] k)))
      simpa [convMul_eq, LinearMap.convOne_def] using h
    rw [e]
    ring
  have hl : ∀ {M N : Type u} [Ring M] [HopfAlgebra k M] [Ring N] [HopfAlgebra k N] (x : M),
      (LinearMap.mul k k).compl₁₂ (counit (R := k) (A := M)) (counit (R := k) (A := N)) x =
        counit (R := k) x • counit (R := k) (A := N) := fun _ => rfl
  have hr : ∀ {M N : Type u} [Ring M] [HopfAlgebra k M] [Ring N] [HopfAlgebra k N] (y : N),
      ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := M))
        (counit (R := k) (A := N))).flip y = counit (R := k) y • counit (R := k) (A := M) :=
    fun _ => LinearMap.ext fun _ => mul_comm _ _
  rw [Code.bracket_eq_stateSum, stateSum_stabilising]
  simp only [hl, hr, key, HopfAlgebra.counit_antipode, Hopf.apply_regularElement,
    Hopf.evalLeft_counit, LinearMap.trace_id]
  ring

/-- Example. For groups of orders two, one and one the products of the counits are admissible
over `ℚ`. -/
theorem isAdmissible_counit :
    IsAdmissible
      ((LinearMap.mul ℚ ℚ).compl₁₂
        (counit (R := ℚ) (A := MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
        (counit (R := ℚ) (A := ℚ)))
      ((LinearMap.mul ℚ ℚ).compl₁₂ (counit (R := ℚ) (A := ℚ)) (counit (R := ℚ) (A := ℚ)))
      ((LinearMap.mul ℚ ℚ).compl₁₂ (counit (R := ℚ) (A := ℚ))
        (counit (R := ℚ) (A := MonoidAlgebra ℚ (Multiplicative (ZMod 2))))) := by
  refine ⟨Units.mk0 2 two_ne_zero, ?_⟩
  rw [bracket_stabilising_counit,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ)]
  simp

/-- Non-example. Over a field of characteristic two the products of the counits of the group of
order two are not admissible. -/
theorem not_isAdmissible_counit (F : Type*) [Field F] [CharP F 2] :
    ¬ IsAdmissible
      ((LinearMap.mul F F).compl₁₂
        (counit (R := F) (A := MonoidAlgebra F (Multiplicative (ZMod 2))))
        (counit (R := F) (A := F)))
      ((LinearMap.mul F F).compl₁₂ (counit (R := F) (A := F)) (counit (R := F) (A := F)))
      ((LinearMap.mul F F).compl₁₂ (counit (R := F) (A := F))
        (counit (R := F) (A := MonoidAlgebra F (Multiplicative (ZMod 2))))) := by
  rintro ⟨ξ, hξ⟩
  rw [bracket_stabilising_counit,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) F)] at hξ
  have h2 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  simp [h2] at hξ

/-- Link. Over an algebraically closed field admissible means that the bracket of the standard
stabilising datum is not zero. -/
theorem isAdmissible_iff_ne_zero [IsAlgClosed k] :
    IsAdmissible P Q R ↔ Code.stabilising.bracket P Q R ≠ 0 := by
  refine ⟨fun ⟨ξ, h⟩ => h ▸ pow_ne_zero 3 ξ.ne_zero, fun h => ?_⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (Code.stabilising.bracket P Q R)
    (n := 3) (by norm_num)
  exact ⟨Units.mk0 x fun h0 => h (by rw [← hx, h0, zero_pow (by norm_num)]), hx⟩

/-- Value. For the one-dimensional algebras and the product the brackets of two small data
are `1`. -/
theorem bracket_scalar :
    crossingBC.bracket (LinearMap.mul k k) (LinearMap.mul k k) (LinearMap.mul k k) = 1 ∧
      twoCrossings.bracket (LinearMap.mul k k) (LinearMap.mul k k) (LinearMap.mul k k) = 1 := by
  have h : Hopf.regularElement k k = 1 := by
    have h := Hopf.apply_regularElement (k := k) (H := k) LinearMap.id
    have e : Hopf.evalLeft (LinearMap.id : k →ₗ[k] k) = LinearMap.id :=
      Hopf.evalLeft_counit (k := k) (H := k)
    rw [e, LinearMap.trace_id] at h
    simpa using h
  rw [Code.bracket_eq_stateSum, Code.bracket_eq_stateSum, stateSum_crossingBC,
    stateSum_twoCrossings, h]
  simp


section Datum

/-- The source's datum. Lists of `N` intersections for the curves of three colours, each
intersection occurring once in each of two colours and in no more places, are the lists of a
datum with the same signs. -/
theorem exists_code_of_lists {g N : ℕ} (σ : Fin N → ℤˣ) (I : Fin 3 → Fin g → List (Fin N))
    (h : ∀ x, ∃ c : Fin 3, (List.ofFn (I c)).flatten.count x = 1 ∧
      (List.ofFn (I (c + 1))).flatten.count x = 1 ∧
      (List.ofFn (I (c + 2))).flatten.count x = 0) :
    ∃ (D : Code g) (e : Fin D.numAB ⊕ Fin D.numBC ⊕ Fin D.numCA ≃ Fin N),
      (∀ i, I 0 i = (D.curveA i).map (e ∘ Sum.map id Sum.inr)) ∧
      (∀ i, I 1 i = (D.curveB i).map (e ∘ Sum.map id Sum.inl)) ∧
      (∀ i, I 2 i = (D.curveC i).map (e ∘ Sum.inr)) ∧
      σ ∘ e = Sum.elim D.signAB (Sum.elim D.signBC D.signCA) := by
  classical
  choose c h1 h2 h0 using h
  have hcount : ∀ d x, (List.ofFn (I d)).flatten.count x = if d = c x + 2 then 0 else 1 := by
    intro d x
    obtain ⟨j, rfl⟩ : ∃ j, d = c x + j := ⟨d - c x, by abel⟩
    fin_cases j <;> simp [h1 x, h2 x, h0 x]
  have hnd : ∀ d, (List.ofFn (I d)).flatten.Nodup := fun d =>
    List.nodup_iff_count_le_one.2 fun x => by rw [hcount]; split <;> omega
  have hmem : ∀ d x, x ∈ (List.ofFn (I d)).flatten ↔ d ≠ c x + 2 := fun d x => by
    rw [← List.count_pos_iff, hcount]
    split <;> simp_all
  have hmem' : ∀ d i x, x ∈ I d i → d ≠ c x + 2 := fun d i x hx =>
    (hmem d x).1 (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hx⟩)
  let T : Fin 3 → Type := fun d => {x : Fin N // c x = d}
  let el : ∀ d, T d ≃ Fin (Fintype.card (T d)) := fun d => Fintype.equivFin _
  let e' : Fin N ≃ Fin (Fintype.card (T 0)) ⊕ Fin (Fintype.card (T 1)) ⊕ Fin (Fintype.card (T 2)) :=
    { toFun := fun x =>
        if hx : c x = 0 then .inl (el 0 ⟨x, hx⟩)
        else if hx' : c x = 1 then .inr (.inl (el 1 ⟨x, hx'⟩))
        else .inr (.inr (el 2 ⟨x, by omega⟩))
      invFun := Sum.elim (fun y => ((el 0).symm y).1)
        (Sum.elim (fun y => ((el 1).symm y).1) fun y => ((el 2).symm y).1)
      left_inv := fun x => by
        by_cases hx : c x = 0
        · simp [hx]
        · by_cases hx' : c x = 1 <;> simp [hx, hx']
      right_inv := by
        rintro (y | y | y)
        · have := ((el 0).symm y).2
          simp [this]
        · have := ((el 1).symm y).2
          simp [this]
        · have := ((el 2).symm y).2
          simp [this] }
  have hA : ∀ i, ∀ x ∈ I 0 i, ∃ y, e'.symm (Sum.map id Sum.inr y) = x := fun i x hx => by
    have := hmem' 0 i x hx
    rcases eq_or_ne (c x) 0 with hx0 | hx0
    · exact ⟨.inl (el 0 ⟨x, hx0⟩), by simp [e']⟩
    · exact ⟨.inr (el 2 ⟨x, by omega⟩), by simp [e']⟩
  have hB : ∀ i, ∀ x ∈ I 1 i, ∃ y, e'.symm (Sum.map id Sum.inl y) = x := fun i x hx => by
    have := hmem' 1 i x hx
    rcases eq_or_ne (c x) 0 with hx0 | hx0
    · exact ⟨.inl (el 0 ⟨x, hx0⟩), by simp [e']⟩
    · exact ⟨.inr (el 1 ⟨x, by omega⟩), by simp [e']⟩
  have hC : ∀ i, ∀ x ∈ I 2 i, ∃ y, e'.symm (Sum.inr y) = x := fun i x hx => by
    have := hmem' 2 i x hx
    rcases eq_or_ne (c x) 1 with hx0 | hx0
    · exact ⟨.inl (el 1 ⟨x, hx0⟩), by simp [e']⟩
    · exact ⟨.inr (el 2 ⟨x, by omega⟩), by simp [e']⟩
  have key : ∀ {Y : Type} (d : Fin 3) (f : Y → Fin N) (hf : Function.Injective f)
      (_ : ∀ y, d ≠ c (f y) + 2) (hd : ∀ i, ∀ x ∈ I d i, ∃ y, f y = x),
      ∃ L : Fin g → List Y, ((List.ofFn L).flatten.Nodup ∧ ∀ y, y ∈ (List.ofFn L).flatten) ∧
        ∀ i, I d i = (L i).map f := by
    intro Y d f hf hfd hd
    choose g₁ hg₁ using hd
    refine ⟨fun i => (I d i).attach.map fun x => g₁ i x.1 x.2, ?_, fun i => ?_⟩
    swap
    · rw [List.map_map]
      exact ((List.map_congr_left fun x _ => hg₁ i x.1 x.2).trans
        (I d i).attach_map_subtype_val).symm
    have hmap : ((List.ofFn fun i => (I d i).attach.map fun x => g₁ i x.1 x.2).flatten).map f =
        (List.ofFn (I d)).flatten := by
      rw [List.map_flatten, List.map_ofFn]
      congr 2
      funext i
      simp only [Function.comp_apply, List.map_map]
      exact (List.map_congr_left fun x _ => hg₁ i x.1 x.2).trans (I d i).attach_map_subtype_val
    refine ⟨List.Nodup.of_map f (hmap ▸ hnd d), fun y => ?_⟩
    have := (hmem d (f y)).2 (hfd y)
    rw [← hmap, List.mem_map_of_injective hf] at this
    exact this
  obtain ⟨LA, oA, eA⟩ := key 0 (fun y => e'.symm (Sum.map id Sum.inr y))
    (e'.symm.injective.comp (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩))
    (by rintro (y | y) <;> simp [e', ((el 0).symm _).2, ((el 2).symm _).2]) hA
  obtain ⟨LB, oB, eB⟩ := key 1 (fun y => e'.symm (Sum.map id Sum.inl y))
    (e'.symm.injective.comp (Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩))
    (by rintro (y | y) <;> simp [e', ((el 0).symm _).2, ((el 1).symm _).2]) hB
  obtain ⟨LC, oC, eC⟩ := key 2 (fun y => e'.symm (Sum.inr y))
    (e'.symm.injective.comp Sum.inr_injective)
    (by rintro (y | y) <;> simp [e', ((el 1).symm _).2, ((el 2).symm _).2]) hC
  exact ⟨⟨_, _, _, LA, LB, LC, fun y => σ (e'.symm (.inl y)), fun y => σ (e'.symm (.inr (.inl y))),
    fun y => σ (e'.symm (.inr (.inr y))), oA, oB, oC⟩, e'.symm, eA, eB, eC,
    funext fun y => by rcases y with y | y | y <;> rfl⟩

end Datum

section Laws

variable {k : Type u} {A B C : Type u} [Field k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
  [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)

/-- Law. Convolution products of forms at the cotrace see only the cyclic order of the
factors. -/
theorem regularElement_isRotated {M : Type u} [Ring M] [HopfAlgebra k M] [FiniteDimensional k M]
    {l l' : List (WithConv (M →ₗ[k] k))} (h : l ~r l') :
    l.prod (Hopf.regularElement k M) = l'.prod (Hopf.regularElement k M) := by
  obtain ⟨n, rfl⟩ := h
  rcases eq_or_ne l [] with rfl | hne
  · simp
  rw [← List.rotate_mod, List.rotate_eq_drop_append_take
    (Nat.mod_lt _ (List.length_pos_iff.2 hne)).le, List.prod_append]
  conv_lhs => rw [← List.take_append_drop (n % l.length) l, List.prod_append]
  exact HandleCalculus.regularElement_convMul_comm _ _

/-- Law. The bracket does not change when each list is read from another starting crossing. -/
theorem bracket_isRotated {g : ℕ} (D : Code g)
    {LA : Fin g → List (Fin D.numAB ⊕ Fin D.numCA)}
    {LB : Fin g → List (Fin D.numAB ⊕ Fin D.numBC)}
    {LC : Fin g → List (Fin D.numBC ⊕ Fin D.numCA)}
    (oA : (List.ofFn LA).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn LA).flatten)
    (oB : (List.ofFn LB).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn LB).flatten)
    (oC : (List.ofFn LC).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn LC).flatten)
    (hA : ∀ i, D.curveA i ~r LA i) (hB : ∀ i, D.curveB i ~r LB i) (hC : ∀ i, D.curveC i ~r LC i) :
    (⟨D.numAB, D.numBC, D.numCA, LA, LB, LC, D.signAB, D.signBC, D.signCA, oA, oB, oC⟩ :
      Code g).bracket P Q R = D.bracket P Q R :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ => (regularElement_isRotated ((hA i).map _)).symm)
      (Finset.prod_congr rfl fun i _ => (regularElement_isRotated ((hB i).map _)).symm))
      (Finset.prod_congr rfl fun i _ => (regularElement_isRotated ((hC i).map _)).symm)

/-- The lists of two families side by side form one family without repetition that meets every
crossing. -/
theorem once_append {g g' : ℕ} {X X' Z : Type*} {L : Fin g → List X} {L' : Fin g' → List X'}
    (f : X → Z) (f' : X' → Z) (hf : Function.Injective f) (hf' : Function.Injective f')
    (hd : ∀ x x', f x ≠ f' x') (hs : ∀ z, (∃ x, f x = z) ∨ ∃ x, f' x = z)
    (h : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten)
    (h' : (List.ofFn L').flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L').flatten) :
    (List.ofFn (Fin.append (fun i => (L i).map f) fun i => (L' i).map f')).flatten.Nodup ∧
      ∀ z, z ∈ (List.ofFn (Fin.append (fun i => (L i).map f) fun i => (L' i).map f')).flatten := by
  have e : (List.ofFn (Fin.append (fun i => (L i).map f) fun i => (L' i).map f')).flatten =
      (List.ofFn L).flatten.map f ++ (List.ofFn L').flatten.map f' := by
    rw [List.ofFn_fin_append, List.flatten_append, List.map_flatten, List.map_flatten,
      List.map_ofFn, List.map_ofFn]
    rfl
  rw [e]
  refine ⟨List.nodup_append.2 ⟨h.1.map hf, h'.1.map hf', fun a ha b hb => ?_⟩, fun z => ?_⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x', -, rfl⟩ := List.mem_map.1 hb
    exact hd x x'
  · rcases hs z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [List.mem_append_left _ (List.mem_map_of_mem (h.2 x)),
      List.mem_append_right _ (List.mem_map_of_mem (h'.2 x))]

/-- The sum of two data, as of a connected sum of diagrams: the curves and crossings of both. -/
def sumCode {g g' : ℕ} (D : Code g) (D' : Code g') : Code (g + g') where
  numAB := D.numAB + D'.numAB
  numBC := D.numBC + D'.numBC
  numCA := D.numCA + D'.numCA
  curveA := Fin.append
    (fun i => (D.curveA i).map (Sum.map (Fin.castAdd D'.numAB) (Fin.castAdd D'.numCA)))
    fun i => (D'.curveA i).map (Sum.map (Fin.natAdd D.numAB) (Fin.natAdd D.numCA))
  curveB := Fin.append
    (fun i => (D.curveB i).map (Sum.map (Fin.castAdd D'.numAB) (Fin.castAdd D'.numBC)))
    fun i => (D'.curveB i).map (Sum.map (Fin.natAdd D.numAB) (Fin.natAdd D.numBC))
  curveC := Fin.append
    (fun i => (D.curveC i).map (Sum.map (Fin.castAdd D'.numBC) (Fin.castAdd D'.numCA)))
    fun i => (D'.curveC i).map (Sum.map (Fin.natAdd D.numBC) (Fin.natAdd D.numCA))
  signAB := Fin.append D.signAB D'.signAB
  signBC := Fin.append D.signBC D'.signBC
  signCA := Fin.append D.signCA D'.signCA
  curveA_once := by
    refine once_append _ _
      (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)
      (Sum.map_injective.2 ⟨Fin.natAdd_injective _ _, Fin.natAdd_injective _ _⟩) ?_ ?_
      D.curveA_once D'.curveA_once
    · rintro (x | x) (y | y) h <;> simp [Fin.ext_iff] at h; all_goals omega
    · rintro (z | z) <;> induction z using Fin.addCases <;> simp
  curveB_once := by
    refine once_append _ _
      (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)
      (Sum.map_injective.2 ⟨Fin.natAdd_injective _ _, Fin.natAdd_injective _ _⟩) ?_ ?_
      D.curveB_once D'.curveB_once
    · rintro (x | x) (y | y) h <;> simp [Fin.ext_iff] at h; all_goals omega
    · rintro (z | z) <;> induction z using Fin.addCases <;> simp
  curveC_once := by
    refine once_append _ _
      (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)
      (Sum.map_injective.2 ⟨Fin.natAdd_injective _ _, Fin.natAdd_injective _ _⟩) ?_ ?_
      D.curveC_once D'.curveC_once
    · rintro (x | x) (y | y) h <;> simp [Fin.ext_iff] at h; all_goals omega
    · rintro (z | z) <;> induction z using Fin.addCases <;> simp

/-- A sum over three pairs factors. -/
theorem sum_pairs {α α' β β' γ γ' : Type*} [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    [Fintype γ] [Fintype γ'] (F : α → β → γ → k) (G : α' → β' → γ' → k) :
    ∑ a : α × α', ∑ b : β × β', ∑ c : γ × γ', F a.1 b.1 c.1 * G a.2 b.2 c.2 =
      (∑ a, ∑ b, ∑ c, F a b c) * ∑ a, ∑ b, ∑ c, G a b c := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Link. The stabilising datum is the datum of a standard stabilising diagram. -/
theorem isStandardStabilising_isCode_stabilising :
    IsStandardStabilising HandleCalculus.DiagramModels.stabilisingReversed ∧
      IsCode HandleCalculus.DiagramModels.stabilisingReversed Code.stabilising :=
  ⟨HandleCalculus.DiagramModels.isStandardStabilising_stabilisingReversed,
    HandleCalculus.DiagramModels.isCode_stabilisingReversed⟩

open Classical in
/-- Law. For a doublet of involutory algebras the bracket does not change when an `α`-curve is
run backwards: its list is reversed and the sign of each of its crossings changes. -/
theorem bracket_reverse [CharZero k] (hA : Hopf.IsInvolutory k A) (hC : Hopf.IsInvolutory k C)
    (hR : Hopf.IsDoubletPairing R) {g : ℕ} (D : Code g) (i : Fin g)
    {LA : Fin g → List (Fin D.numAB ⊕ Fin D.numCA)}
    (oA : (List.ofFn LA).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn LA).flatten)
    (hi : LA i = (D.curveA i).reverse) (hne : ∀ j, j ≠ i → LA j = D.curveA j) :
    (⟨D.numAB, D.numBC, D.numCA, LA, D.curveB, D.curveC,
      fun x => if Sum.inl x ∈ D.curveA i then -D.signAB x else D.signAB x, D.signBC,
      fun z => if Sum.inr z ∈ D.curveA i then -D.signCA z else D.signCA z,
      oA, D.curveB_once, D.curveC_once⟩ : Code g).bracket P Q R = D.bracket P Q R :=
  HandleCalculus.bracket_reverse P Q R hA hC hR D i oA hi hne

/-- Law. The bracket of the sum of two data is the product of the brackets; in particular
stabilisation multiplies it by the bracket of the stabilising datum. -/
theorem bracket_sumCode {g g' : ℕ} (D : Code g) (D' : Code g') :
    (sumCode D D').bracket P Q R = D.bracket P Q R * D'.bracket P Q R := by
  simp only [Code.bracket]
  rw [← sum_pairs]
  refine (Fintype.sum_equiv (Fin.appendEquiv D.numAB D'.numAB) _ _ fun a => ?_).symm
  refine Fintype.sum_equiv (Fin.appendEquiv D.numBC D'.numBC) _ _ fun b => ?_
  refine Fintype.sum_equiv (Fin.appendEquiv D.numCA D'.numCA) _ _ fun c => ?_
  simp only [sumCode, Fin.prod_univ_add, Fin.append_left, Fin.append_right, List.map_map,
    Function.comp_def, Sum.elim_map, Fin.appendEquiv_apply]
  ring

end Laws


section Cyclic

open Hopf.TripletSanity (cyclicPairing cyclicPairing_single)

variable {k : Type u} [Field k] {N : ℕ} [NeZero N] {ω : k}

/-- The group element `a` of the algebra of `ℤ/N`. -/
abbrev elt (k : Type u) [Field k] {N : ℕ} (a : ZMod N) :
    MonoidAlgebra k (Multiplicative (ZMod N)) :=
  MonoidAlgebra.single (Multiplicative.ofAdd a) 1

/-- The cotrace of the algebra of `ℤ/N` is the sum of the group elements. -/
theorem regularElement_cyclic :
    Hopf.regularElement k (MonoidAlgebra k (Multiplicative (ZMod N))) = ∑ a : ZMod N, elt k a := by
  rw [regularElement_monoidAlgebra]
  exact (Fintype.sum_equiv Multiplicative.ofAdd _ _ fun _ => rfl).symm

/-- The cyclic pairing is the standard character at the product. -/
theorem cyclicPairing_elt (hω : ω ^ N = 1) (a b : ZMod N) :
    cyclicPairing ω (elt k a) (elt k b) = AddChar.zmodChar N hω (a * b) := by
  rw [cyclicPairing_single, AddChar.zmodChar_apply, ZMod.val_mul, ← pow_eq_pow_mod _ hω]
  rfl

omit [NeZero N] in
/-- The antipode inverts a group element. -/
theorem antipode_elt (a : ZMod N) : HopfAlgebra.antipode k (elt k a) = elt k (-a) := by
  simp [elt, MonoidAlgebra.antipode_single]

/-- The sum of a character over the multiples of `b`. -/
theorem sum_char (hω : IsPrimitiveRoot ω N) (b : ZMod N) :
    ∑ x, AddChar.zmodChar N hω.pow_eq_one (x * b) = if b = 0 then (N : k) else 0 := by
  rw [AddChar.sum_mulShift b (AddChar.zmodChar_primitive_of_primitive_root N hω)]
  split <;> simp

omit [NeZero N] in
/-- A convolution product of forms at a group element. -/
theorem prod_elt (l : List (WithConv (MonoidAlgebra k (Multiplicative (ZMod N)) →ₗ[k] k)))
    (a : ZMod N) : l.prod (elt k a) = (l.map fun f => f (elt k a)).prod := by
  induction l with
  | nil => simp [LinearMap.convOne_def,
      (MonoidAlgebra.isGroupLikeElem_single_one _).counit_eq_one]
  | cons f l ih =>
    simp [List.prod_cons, ← ih, LinearMap.convMul_apply,
      (MonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self]

/-- Example. For the cyclic triplet the bracket of the stabilising datum is `N⁶`. -/
theorem bracket_stabilising_cyclic (hω : IsPrimitiveRoot ω N) :
    Code.stabilising.bracket (cyclicPairing (N := N) ω) (cyclicPairing (N := N) ω)
      (cyclicPairing (N := N) ω) = (N : k) ^ 6 := by
  have h2 : ∀ (F G : MonoidAlgebra k (Multiplicative (ZMod N)) →ₗ[k] k),
      LinearMap.mul' k k (TensorProduct.map F G (comul (R := k)
        (Hopf.regularElement k (MonoidAlgebra k (Multiplicative (ZMod N)))))) =
        ∑ a : ZMod N, F (elt k a) * G (elt k a) := fun F G => by
    simp only [regularElement_cyclic, map_sum,
      (MonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self, TensorProduct.map_tmul,
      LinearMap.mul'_apply]
  simp only [Code.bracket_eq_stateSum, stateSum_stabilising, h2]
  simp only [regularElement_cyclic, map_sum, LinearMap.coe_sum, Finset.sum_apply, antipode_elt,
    LinearMap.flip_apply, cyclicPairing_elt hω.pow_eq_one]
  have hl : ∀ b : ZMod N, ∑ x, AddChar.zmodChar N hω.pow_eq_one (b * x) =
      if b = 0 then (N : k) else 0 := fun b => by
    rw [← sum_char hω b]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_comm]
  have hn : ∀ b : ZMod N, ∑ x, AddChar.zmodChar N hω.pow_eq_one (-x * b) =
      if b = 0 then (N : k) else 0 := fun b => by
    rw [← sum_char hω b]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => rfl
  simp only [hl, hn]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- A sum over six indices with the last three first, in the opposite order. -/
theorem sum_six {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → δ → δ → k) :
    ∑ a, ∑ b, ∑ c, ∑ z, ∑ y, ∑ x, F a b c z y x =
      ∑ x, ∑ y, ∑ z, ∑ a, ∑ b, ∑ c, F a b c z y x := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun p : α × β × γ × δ × δ × δ =>
        (p.2.2.2.2.2, p.2.2.2.2.1, p.2.2.2.1, p.1, p.2.1, p.2.2.1)
      invFun := fun q : δ × δ × δ × α × β × γ =>
        (q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1, q.2.1, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Example. For the cyclic triplet the bracket of the datum of the torus diagram, three curves
that cross each other once, is `N ∑ ω^(-a²)`. -/
theorem bracket_torus_cyclic (hω : IsPrimitiveRoot ω N) :
    TorusCurves.code.bracket (cyclicPairing (N := N) ω) (cyclicPairing (N := N) ω)
      (cyclicPairing (N := N) ω) =
        N * ∑ a : ZMod N, AddChar.zmodChar N hω.pow_eq_one (-(a * a)) := by
  let P := cyclicPairing (k := k) (N := N) ω
  have key : ∀ x y z : ZMod N, TorusCurves.code.stateSum P P P (elt k x) (elt k y) (elt k z) =
      P (elt k x) (elt k y) * P (elt k (-y)) (elt k z) * P (elt k (-z)) (elt k x) := by
    intro x y z
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [Code.stateSum, TorusCurves.code, Fin.prod_univ_one, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Sum.elim_inl, Sum.elim_inr,
      Code.signMap, if_true, hne, if_false, LinearMap.id_coe, id_eq]
    change ∑ a : Fin 1 → Fin _, ∑ b : Fin 1 → Fin _, ∑ c : Fin 1 → Fin _, _ = _
    simp only [← (Equiv.funUnique (Fin 1) (Fin (Module.finrank k
      (MonoidAlgebra k (Multiplicative (ZMod N)))))).symm.sum_comp,
      Equiv.funUnique_symm_apply, uniqueElim_const]
    let e := Module.finBasis k (MonoidAlgebra k (Multiplicative (ZMod N)))
    have h : ∀ (F : MonoidAlgebra k (Multiplicative (ZMod N)) →ₗ[k] k) (u : ZMod N),
        ∑ a, e.coord a (elt k u) * F (e a) = F (elt k u) := fun F u => sum_coord_mul e F _
    have hpair : ∀ (f g : WithConv (MonoidAlgebra k (Multiplicative (ZMod N)) →ₗ[k] k))
        (u : ZMod N), (f * g) (elt k u) = f (elt k u) * g (elt k u) := fun f g u => by
      simp [LinearMap.convMul_apply,
        (MonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self]
    have e1 : ∑ a, e.coord a (elt k x) * P (e a) (elt k y) = P (elt k x) (elt k y) :=
      h (P.flip (elt k y)) x
    have e2 : ∑ b, e.coord b (elt k y) * P (HopfAlgebra.antipode k (e b)) (elt k z) =
        P (elt k (-y)) (elt k z) := by
      rw [← antipode_elt]
      exact h (P.flip (elt k z) ∘ₗ HopfAlgebra.antipode k) y
    have e3 : ∑ c, e.coord c (elt k z) * P (HopfAlgebra.antipode k (e c)) (elt k x) =
        P (elt k (-z)) (elt k x) := by
      rw [← antipode_elt]
      exact h (P.flip (elt k x) ∘ₗ HopfAlgebra.antipode k) z
    rw [← e1, ← e2, ← e3]
    simp only [hpair, Finset.sum_mul, Finset.mul_sum]
    refine (Finset.sum_comm.trans ((Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans
      Finset.sum_comm)).trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    simp only [e]
    ring
  have hlin : TorusCurves.code.bracket P P P =
      ∑ x, ∑ y, ∑ z, TorusCurves.code.stateSum P P P (elt k x) (elt k y) (elt k z) := by
    simp only [Code.bracket, Code.stateSum, TorusCurves.code, Fin.prod_univ_one,
      regularElement_cyclic, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact sum_six _
  rw [hlin]
  simp only [key, P, cyclicPairing_elt hω.pow_eq_one]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  have hz : ∀ z : ZMod N, ∑ y, AddChar.zmodChar N hω.pow_eq_one (x * y) *
      AddChar.zmodChar N hω.pow_eq_one (-y * z) * AddChar.zmodChar N hω.pow_eq_one (-z * x) =
      (if x - z = 0 then (N : k) else 0) * AddChar.zmodChar N hω.pow_eq_one (-z * x) := by
    intro z
    rw [← sum_char hω (x - z), Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [hz, sub_eq_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [neg_mul]

/-- Example. The cyclic triplet is admissible when `N` is not zero in the field. -/
theorem isAdmissible_cyclic (hω : IsPrimitiveRoot ω N) (hN : (N : k) ≠ 0) :
    Hopf.IsTriplet (cyclicPairing (N := N) ω) (cyclicPairing (N := N) ω)
        (cyclicPairing (N := N) ω) ∧
      IsAdmissible (cyclicPairing (N := N) ω) (cyclicPairing (N := N) ω)
        (cyclicPairing (N := N) ω) :=
  ⟨(Hopf.TripletSanity.exists_cyclic_triplet hω.pow_eq_one).choose,
    Units.mk0 ((N : k) ^ 2) (pow_ne_zero _ hN), by
      rw [bracket_stabilising_cyclic hω, Units.val_mk0]; ring⟩

end Cyclic

section Labellings

variable {k : Type u} [Field k]

/-- A product over the lists of a family that meets every element once is a product over the
elements. -/
theorem prod_lists {g : ℕ} {X : Type*} [Fintype X] {L : Fin g → List X}
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten)
    (o : X → Fin g) (ho : ∀ i, ∀ x ∈ L i, o x = i) (h : X → Fin g → k) :
    ∏ i, ((L i).map fun x => h x i).prod = ∏ x, h x (o x) := by
  classical
  have e : ∀ i, (L i).map (fun x => h x i) = (L i).map fun x => h x (o x) := fun i =>
    List.map_congr_left fun x hx => by rw [ho i x hx]
  simp only [e]
  rw [← List.prod_ofFn]
  have : ((List.ofFn L).flatten.map fun x => h x (o x)).prod =
      (List.ofFn fun i => ((L i).map fun x => h x (o x)).prod).prod := by
    rw [List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
    rfl
  rw [← this, ← List.prod_toFinset _ hL.1,
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (hL.2 x)]

/-- A convolution product of forms at a group element is the product of their values. -/
theorem prod_single {H : Type*} [Group H] (l : List (WithConv (MonoidAlgebra k H →ₗ[k] k)))
    (a : H) : l.prod (MonoidAlgebra.single a 1) =
      (l.map fun f => f (MonoidAlgebra.single a 1)).prod := by
  induction l with
  | nil => simp [LinearMap.convOne_def,
      (MonoidAlgebra.isGroupLikeElem_single_one _).counit_eq_one]
  | cons f l ih =>
    simp [List.prod_cons, ← ih, LinearMap.convMul_apply,
      (MonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self]

/-- The sign map at a group element. -/
theorem signMap_single {H : Type*} [Group H] (ε : ℤˣ) (a : H) :
    Code.signMap k ε (MonoidAlgebra.single a (1 : k)) = MonoidAlgebra.single (a ^ (ε : ℤ)) 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [Code.signMap]
  · simp [Code.signMap, MonoidAlgebra.antipode_single]

/-- The coordinates at a group element sum to the pairing with the signed element. -/
theorem sum_coord_single {H H' : Type*} [Group H] [Fintype H] [Group H']
    (S : MonoidAlgebra k H →ₗ[k] MonoidAlgebra k H' →ₗ[k] k) (ε : ℤˣ) (a : H) (b : H') :
    ∑ i, (Module.finBasis k (MonoidAlgebra k H)).coord i (MonoidAlgebra.single a 1) *
      S (Code.signMap k ε (Module.finBasis k (MonoidAlgebra k H) i))
        (MonoidAlgebra.single b 1) =
      S (MonoidAlgebra.single (a ^ (ε : ℤ)) 1) (MonoidAlgebra.single b 1) := by
  rw [← signMap_single]
  exact sum_coord_mul (Module.finBasis k (MonoidAlgebra k H))
    (S.flip (MonoidAlgebra.single b 1) ∘ₗ Code.signMap k ε) _

/-- Law. For the algebras of three finite groups the bracket is the sum, over all labellings of
the curves by elements of the group of their colour, of the product over the crossings of the
pairing of the two labels, the first one inverted for the sign `-1`. -/
theorem bracket_eq_sum_labellings {G G' G'' : Type*} [Group G] [Fintype G] [Group G']
    [Fintype G'] [Group G''] [Fintype G''] (P : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G' →ₗ[k] k)
    (Q : MonoidAlgebra k G' →ₗ[k] MonoidAlgebra k G'' →ₗ[k] k)
    (R : MonoidAlgebra k G'' →ₗ[k] MonoidAlgebra k G →ₗ[k] k) {g : ℕ} (D : Code g)
    (oA : Fin D.numAB ⊕ Fin D.numCA → Fin g) (hA : ∀ i, ∀ x ∈ D.curveA i, oA x = i)
    (oB : Fin D.numAB ⊕ Fin D.numBC → Fin g) (hB : ∀ i, ∀ x ∈ D.curveB i, oB x = i)
    (oC : Fin D.numBC ⊕ Fin D.numCA → Fin g) (hC : ∀ i, ∀ x ∈ D.curveC i, oC x = i) :
    D.bracket P Q R = ∑ x : Fin g → G, ∑ y : Fin g → G', ∑ z : Fin g → G'',
      (∏ j, P (MonoidAlgebra.single (x (oA (Sum.inl j)) ^ (D.signAB j : ℤ)) 1)
        (MonoidAlgebra.single (y (oB (Sum.inl j))) 1)) *
      (∏ j, Q (MonoidAlgebra.single (y (oB (Sum.inr j)) ^ (D.signBC j : ℤ)) 1)
        (MonoidAlgebra.single (z (oC (Sum.inl j))) 1)) *
      ∏ j, R (MonoidAlgebra.single (z (oC (Sum.inr j)) ^ (D.signCA j : ℤ)) 1)
        (MonoidAlgebra.single (x (oA (Sum.inr j))) 1) := by
  classical
  simp only [Code.bracket, regularElement_monoidAlgebra, map_sum, prod_single, List.map_map,
    Function.comp_def, Fintype.prod_sum]
  simp only [prod_lists D.curveA_once oA hA (h := fun v i => _),
    prod_lists D.curveB_once oB hB (h := fun v i => _),
    prod_lists D.curveC_once oC hC (h := fun v i => _), Fintype.prod_sum_type, Sum.elim_inl,
    Sum.elim_inr, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ x : Fin g → G, ∑ y : Fin g → G', ∑ z : Fin g → G'',
        (∏ j, ∑ a, (Module.finBasis k (MonoidAlgebra k G)).coord a
            (MonoidAlgebra.single (x (oA (Sum.inl j))) 1) *
          P (Code.signMap k (D.signAB j) (Module.finBasis k (MonoidAlgebra k G) a))
            (MonoidAlgebra.single (y (oB (Sum.inl j))) 1)) *
        (∏ j, ∑ b, (Module.finBasis k (MonoidAlgebra k G')).coord b
            (MonoidAlgebra.single (y (oB (Sum.inr j))) 1) *
          Q (Code.signMap k (D.signBC j) (Module.finBasis k (MonoidAlgebra k G') b))
            (MonoidAlgebra.single (z (oC (Sum.inl j))) 1)) *
        ∏ j, ∑ c, (Module.finBasis k (MonoidAlgebra k G'')).coord c
            (MonoidAlgebra.single (z (oC (Sum.inr j))) 1) *
          R (Code.signMap k (D.signCA j) (Module.finBasis k (MonoidAlgebra k G'') c))
            (MonoidAlgebra.single (x (oA (Sum.inr j))) 1) := by
      simp only [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_mul, Finset.mul_sum,
        ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv
        { toFun := fun p =>
            (p.2.2.2.2.2, p.2.2.2.2.1, p.2.2.2.1, p.2.2.1, p.2.1, p.1)
          invFun := fun q =>
            (q.2.2.2.2.2, q.2.2.2.2.1, q.2.2.2.1, q.2.2.1, q.2.1, q.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun _ => by dsimp only [Equiv.coe_fn_mk]; ring
    _ = _ := by
      simp only [sum_coord_single]

/-- The datum with the crossings of the figure of p.54 for `S² × S²`: two curves of each colour,
each `β`-curve crossing the `α`- and the `κ`-curve of its own number and each `α`-curve the
`κ`-curve of the other number, all signs being `1`. -/
def crossedBlocks : Code 2 where
  numAB := 2
  numBC := 2
  numCA := 2
  curveA := ![[Sum.inl 0, Sum.inr 1], [Sum.inl 1, Sum.inr 0]]
  curveB := ![[Sum.inl 0, Sum.inr 0], [Sum.inl 1, Sum.inr 1]]
  curveC := ![[Sum.inl 0, Sum.inr 0], [Sum.inl 1, Sum.inr 1]]
  signAB := ![1, 1]
  signBC := ![1, 1]
  signCA := ![1, 1]
  curveA_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩
  curveB_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩
  curveC_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩

variable {N : ℕ} [NeZero N] {ω : k}

open Hopf.TripletSanity (cyclicPairing)

/-- Link. Pairing two characters of `ℤ/N` by the R-matrix `(1/N) ∑ ω^(ij) [i] ⊗ [j]` gives the
inverse character at the product, the third pairing of the source's cyclic triplet. -/
theorem rMatrix_pairing (hω : IsPrimitiveRoot ω N) (hN : (N : k) ≠ 0) (c a : ZMod N) :
    (N : k)⁻¹ * ∑ i : ZMod N, ∑ j : ZMod N, AddChar.zmodChar N hω.pow_eq_one (i * j) *
      (AddChar.zmodChar N hω.pow_eq_one (c * i) * AddChar.zmodChar N hω.pow_eq_one (a * j)) =
      AddChar.zmodChar N hω.pow_eq_one (-(c * a)) := by
  have h : ∀ i : ZMod N, ∑ j : ZMod N, AddChar.zmodChar N hω.pow_eq_one (i * j) *
      (AddChar.zmodChar N hω.pow_eq_one (c * i) * AddChar.zmodChar N hω.pow_eq_one (a * j)) =
      AddChar.zmodChar N hω.pow_eq_one (c * i) * if i + a = 0 then (N : k) else 0 := fun i => by
    rw [← sum_char hω (i + a), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm j, add_mul, AddChar.map_add_eq_mul]
    ring
  simp only [h, add_eq_zero_iff_eq_neg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, mul_neg]
  rw [mul_comm _ (N : k), inv_mul_cancel_left₀ hN]

/-- The `2`-torsion of `ℤ/N` has two elements for even `N` and one for odd `N`. -/
theorem card_two_torsion :
    (Finset.univ.filter fun a : ZMod N => a + a = 0).card = if Even N then 2 else 1 := by
  have key : ∀ a : ZMod N, a + a = 0 ↔ a.val = 0 ∨ 2 * a.val = N := fun a => by
    have hlt := ZMod.val_lt a
    rw [← ZMod.val_eq_zero (a + a), ZMod.val_add]
    constructor
    · intro h
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
      have : q < 2 := by nlinarith
      interval_cases q <;> omega
    · rintro (h | h)
      · simp [h]
      · rw [← two_mul, h, Nat.mod_self]
  split
  · rename_i h
    obtain ⟨m, hm⟩ := h
    have hm0 : 0 < m := by have := NeZero.pos N; omega
    have hv : (m : ZMod N).val = m := ZMod.val_natCast_of_lt (by omega)
    rw [Finset.card_eq_two]
    refine ⟨0, m, fun h0 => ?_, ?_⟩
    · rw [← h0, ZMod.val_zero] at hv
      omega
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, key, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun h => h.imp (ZMod.val_eq_zero a).1 fun h => ZMod.val_injective N ?_, ?_⟩
      · rw [hv]; omega
      · rintro (rfl | rfl)
        · simp
        · right; rw [hv]; omega
  · rename_i h
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, key, Finset.mem_singleton]
    exact ⟨fun h' => h'.elim (ZMod.val_eq_zero a).1 fun h' => absurd ⟨a.val, by omega⟩ h,
      fun h' => Or.inl (by simp [h'])⟩

/-- A sum over labellings by two elements is a double sum. -/
theorem sum_fin_two {α : Type*} [Fintype α] (F : (Fin 2 → α) → k) :
    ∑ x, F x = ∑ a, ∑ b, F ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => α).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg F ?_
  ext i
  fin_cases i <;> rfl

/-- A sum over labellings by one element is a sum. -/
theorem sum_fin_one {α : Type*} [Fintype α] (F : (Fin 1 → α) → k) :
    ∑ x, F x = ∑ a, F fun _ => a := by
  rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
  rfl

/-- For the inverse root the cyclic pairing is the inverse character at the product. -/
theorem cyclicPairing_inv_elt (hω : IsPrimitiveRoot ω N) (a b : ZMod N) :
    cyclicPairing ω⁻¹ (elt k a) (elt k b) = AddChar.zmodChar N hω.pow_eq_one (-(a * b)) := by
  rw [cyclicPairing_elt (by rw [inv_pow, hω.pow_eq_one, inv_one]), AddChar.map_neg_eq_inv,
    AddChar.zmodChar_apply, AddChar.zmodChar_apply, inv_pow]

/-- Value. For the source's cyclic triplet the datum of the figure of `S² × S²` gives `N³` times
the number of elements of order at most two. -/
theorem bracket_crossedBlocks (hω : IsPrimitiveRoot ω N) :
    crossedBlocks.bracket (cyclicPairing (N := N) ω) (cyclicPairing (N := N) ω)
      (cyclicPairing (N := N) ω⁻¹) = (N : k) ^ 3 * (if Even N then 2 else 1 : ℕ) := by
  rw [bracket_eq_sum_labellings _ _ _ crossedBlocks (Sum.elim ![0, 1] ![1, 0])
    ((by decide : ∀ i : Fin 2, ∀ x ∈
      (![[Sum.inl 0, Sum.inr 1], [Sum.inl 1, Sum.inr 0]] :
        Fin 2 → List (Fin 2 ⊕ Fin 2)) i, Sum.elim ![0, 1] ![1, 0] x = i))
    (Sum.elim ![0, 1] ![0, 1])
    ((by decide : ∀ i : Fin 2, ∀ x ∈
      (![[Sum.inl 0, Sum.inr 0], [Sum.inl 1, Sum.inr 1]] :
        Fin 2 → List (Fin 2 ⊕ Fin 2)) i, Sum.elim ![0, 1] ![0, 1] x = i))
    (Sum.elim ![0, 1] ![0, 1])
    ((by decide : ∀ i : Fin 2, ∀ x ∈
      (![[Sum.inl 0, Sum.inr 0], [Sum.inl 1, Sum.inr 1]] :
        Fin 2 → List (Fin 2 ⊕ Fin 2)) i, Sum.elim ![0, 1] ![0, 1] x = i))]
  have he : ∀ (F : (Fin 2 → Multiplicative (ZMod N)) → k),
      ∑ x, F x = ∑ a : ZMod N, ∑ b : ZMod N,
        F ![Multiplicative.ofAdd a, Multiplicative.ofAdd b] := fun F => by
    rw [sum_fin_two, ← Multiplicative.ofAdd.sum_comp]
    exact Finset.sum_congr rfl fun a _ => (Multiplicative.ofAdd.sum_comp _).symm
  have pAB : ∀ f : Fin crossedBlocks.numAB → k, ∏ j, f j = f (0 : Fin 2) * f (1 : Fin 2) :=
    Fin.prod_univ_two
  have pBC : ∀ f : Fin crossedBlocks.numBC → k, ∏ j, f j = f (0 : Fin 2) * f (1 : Fin 2) :=
    Fin.prod_univ_two
  have pCA : ∀ f : Fin crossedBlocks.numCA → k, ∏ j, f j = f (0 : Fin 2) * f (1 : Fin 2) :=
    Fin.prod_univ_two
  simp only [he, pAB, pBC, pCA]
  simp only [crossedBlocks, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, zpow_one,
    cyclicPairing_elt hω.pow_eq_one, cyclicPairing_inv_elt hω]
  simp only [← AddChar.map_add_eq_mul]
  let χ := AddChar.zmodChar N hω.pow_eq_one
  have hlin : ∀ b v : ZMod N, ∑ u, χ (u * b + v) = (if b = 0 then (N : k) else 0) * χ v :=
    fun b v => by
    rw [← sum_char hω b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => AddChar.map_add_eq_mul χ _ _
  calc
    _ = ∑ a, ∑ a', ∑ c, ∑ c', ∑ b, ∑ b',
          χ (b * (a + c) + (b' * (a' + c') + -(c * a' + c' * a))) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun b' _ => congrArg χ ?_
      ring
    _ = (N : k) ^ 3 * (Finset.univ.filter fun a : ZMod N => a + a = 0).card := by
      have hb : ∀ p q r : ZMod N, ∑ b, ∑ b', χ (b * p + (b' * q + r)) =
          (if p = 0 then (N : k) else 0) * ((if q = 0 then (N : k) else 0) * χ r) := fun p q r => by
        rw [Finset.sum_comm]
        simp only [hlin, ← Finset.mul_sum]
      simp only [hb, add_eq_zero_iff_eq_neg', ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, mul_ite, mul_zero]
      have h2 : ∀ a : ZMod N, ∑ a', χ (-(-a * a' + -a' * a)) =
          if a + a = 0 then (N : k) else 0 := fun a => by
        rw [← sum_char hω (a + a)]
        exact Finset.sum_congr rfl fun a' _ => congrArg χ (by ring)
      simp only [← Finset.mul_sum, h2, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero,
        add_zero]
      simp only [add_eq_zero_iff_eq_neg']
      ring
    _ = _ := by rw [card_two_torsion]

/-- Value. For the source's cyclic triplet the brackets of the data of `S⁴` stabilised, of
`S¹ × S³`, of `ℂP²` and of the figure of `S² × S²`, divided by the power `g` of the root `N²`, are
the four entries `1`, `N`, `N⁻¹ ∑ ω^(a²)`, `N⁻¹ (3 + (-1)^N) / 2` of the table of p.58. -/
theorem bracket_cyclic_table (hω : IsPrimitiveRoot ω N) (hN : (N : k) ≠ 0) :
    (((N : k) ^ 2) ^ 3)⁻¹ * Code.stabilising.bracket (cyclicPairing (N := N) ω)
        (cyclicPairing (N := N) ω) (cyclicPairing (N := N) ω⁻¹) = 1 ∧
      (((N : k) ^ 2) ^ 1)⁻¹ * (unlinked 1).bracket (cyclicPairing (N := N) ω)
        (cyclicPairing (N := N) ω) (cyclicPairing (N := N) ω⁻¹) = N ∧
      (((N : k) ^ 2) ^ 1)⁻¹ * TorusCurves.code.bracket (cyclicPairing (N := N) ω)
        (cyclicPairing (N := N) ω) (cyclicPairing (N := N) ω⁻¹) =
          (N : k)⁻¹ * ∑ a : ZMod N, AddChar.zmodChar N hω.pow_eq_one (a * a) ∧
      (((N : k) ^ 2) ^ 2)⁻¹ * crossedBlocks.bracket (cyclicPairing (N := N) ω)
        (cyclicPairing (N := N) ω) (cyclicPairing (N := N) ω⁻¹) =
          (N : k)⁻¹ * (if Even N then 2 else 1 : ℕ) := by
  let χ := AddChar.zmodChar N hω.pow_eq_one
  have hd : (Module.finrank k (MonoidAlgebra k (Multiplicative (ZMod N))) : k) = N := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod N)) k)]
    simp
  have hl : ∀ b : ZMod N, ∑ x, χ (b * x) = if b = 0 then (N : k) else 0 := fun b => by
    rw [← sum_char hω b]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_comm]
  have hn : ∀ b : ZMod N, ∑ x, χ (-(x * b)) = if b = 0 then (N : k) else 0 := fun b => by
    rw [← sum_char hω b]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [χ]
  have hn' : ∀ b : ZMod N, ∑ x, χ (-(b * x)) = if b = 0 then (N : k) else 0 := fun b => by
    rw [← hn b]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h2 : ∀ (F G : MonoidAlgebra k (Multiplicative (ZMod N)) →ₗ[k] k),
        LinearMap.mul' k k (TensorProduct.map F G (comul (R := k)
          (Hopf.regularElement k (MonoidAlgebra k (Multiplicative (ZMod N)))))) =
          ∑ a : ZMod N, F (elt k a) * G (elt k a) := fun F G => by
      simp only [regularElement_cyclic, map_sum,
        (MonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self, TensorProduct.map_tmul,
        LinearMap.mul'_apply]
    simp only [Code.bracket_eq_stateSum, stateSum_stabilising, h2]
    simp only [regularElement_cyclic, map_sum, LinearMap.coe_sum, Finset.sum_apply, antipode_elt,
      LinearMap.flip_apply, cyclicPairing_elt hω.pow_eq_one, cyclicPairing_inv_elt hω, neg_mul,
      neg_neg, χ] at hl hn hn' ⊢
    simp only [hl, hn, hn', sum_char hω, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    field_simp
  · rw [bracket_unlinked, hd]
    field_simp
  · rw [bracket_eq_sum_labellings _ _ _ TorusCurves.code (fun _ => 0)
      (fun i _ _ => Subsingleton.elim _ _) (fun _ => 0) (fun i _ _ => Subsingleton.elim _ _)
      (fun _ => 0) (fun i _ _ => Subsingleton.elim _ _)]
    have he : ∀ F : (Fin 1 → Multiplicative (ZMod N)) → k,
        ∑ x, F x = ∑ a : ZMod N, F fun _ => Multiplicative.ofAdd a := fun F => by
      rw [sum_fin_one, ← Multiplicative.ofAdd.sum_comp]
    have pAB : ∀ f : Fin TorusCurves.code.numAB → k, ∏ j, f j = f (0 : Fin 1) := Fin.prod_univ_one
    have pBC : ∀ f : Fin TorusCurves.code.numBC → k, ∏ j, f j = f (0 : Fin 1) := Fin.prod_univ_one
    have pCA : ∀ f : Fin TorusCurves.code.numCA → k, ∏ j, f j = f (0 : Fin 1) := Fin.prod_univ_one
    simp only [he, pAB, pBC, pCA]
    simp only [TorusCurves.code, Units.val_one, Units.val_neg,
      zpow_one, zpow_neg_one, ← ofAdd_neg, cyclicPairing_elt hω.pow_eq_one,
      cyclicPairing_inv_elt hω, neg_mul, neg_neg]
    simp only [← AddChar.map_add_eq_mul]
    have e : ∀ x z : ZMod N, ∑ y, χ (x * y + -(y * z) + z * x) =
        (if x - z = 0 then (N : k) else 0) * χ (z * x) := fun x z => by
      rw [← hl (x - z), Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
    simp only [χ] at e
    simp only [e, sub_eq_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.mul_sum]
    field_simp
  · rw [bracket_crossedBlocks hω]
    field_simp

/-- The source's table. The count of elements of order at most two is `(3 + (-1)^N) / 2`. -/
theorem two_torsion_eq_table (M : ℕ) :
    ((if Even M then 2 else 1 : ℕ) : ℚ) = (3 + (-1) ^ M) / 2 := by
  rcases Nat.even_or_odd M with h | h
  · rw [if_pos h, h.neg_one_pow]; norm_num
  · rw [if_neg (Nat.not_even_iff_odd.2 h), h.neg_one_pow]; norm_num

end Labellings

section Slide

open HandleCalculus.PlainPairings (beforeSlide afterSlide)

/-- The identity of three pairings that pairs the first legs of `a` and `b` on one side and the
second legs on the other. -/
def PairsFirstLegs {X Y Z : Type*} [Ring X] [HopfAlgebra ℂ X] [Ring Y] [HopfAlgebra ℂ Y] [Ring Z]
    [HopfAlgebra ℂ Z] (P : X →ₗ[ℂ] Y →ₗ[ℂ] ℂ) (Q : Y →ₗ[ℂ] Z →ₗ[ℂ] ℂ) (R : Z →ₗ[ℂ] X →ₗ[ℂ] ℂ) :
    Prop :=
  ∀ a b c,
    (∑ i ∈ (ℛ ℂ a).index, ∑ j ∈ (ℛ ℂ b).index, ∑ l ∈ (ℛ ℂ c).index,
      P ((ℛ ℂ a).left i) ((ℛ ℂ b).left j) * Q ((ℛ ℂ b).right j) ((ℛ ℂ c).left l) *
        R ((ℛ ℂ c).right l) ((ℛ ℂ a).right i)) =
    ∑ i ∈ (ℛ ℂ a).index, ∑ j ∈ (ℛ ℂ b).index, ∑ l ∈ (ℛ ℂ c).index,
      P ((ℛ ℂ a).right i) ((ℛ ℂ b).right j) * Q ((ℛ ℂ b).left j) ((ℛ ℂ c).right l) *
        R ((ℛ ℂ c).left l) ((ℛ ℂ a).left i)

/-- Non-example. Three plain Hopf pairings of semisimple algebras with the identity pairing the
first legs of `a` and `b` need not give an invariant: for `ℂ[S₃]` and its dual their state sum with
the normalised integrals changes under a slide of a curve, so the laws of doublets are needed.  They
form no triplet. -/
theorem exists_isHopfPairing_not_isTriplet_stateSum_ne :
    ∃ (A B C : Type) (_ : Ring A) (_ : HopfAlgebra ℂ A) (_ : FiniteDimensional ℂ A)
      (_ : Ring B) (_ : HopfAlgebra ℂ B) (_ : FiniteDimensional ℂ B)
      (_ : Ring C) (_ : HopfAlgebra ℂ C) (_ : FiniteDimensional ℂ C)
      (_ : IsSemisimpleRing A) (_ : IsSemisimpleRing B) (_ : IsSemisimpleRing C)
      (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (Q : B →ₗ[ℂ] C →ₗ[ℂ] ℂ) (R : C →ₗ[ℂ] A →ₗ[ℂ] ℂ)
      (ΛA : A) (ΛB : B) (ΛC : C),
      (HopfAlgebra.IsHopfPairing P ∧ HopfAlgebra.IsHopfPairing Q ∧ HopfAlgebra.IsHopfPairing R) ∧
      ((Hopf.IsLeftIntegral ℂ ΛA ∧ Hopf.IsRightIntegral ℂ ΛA ∧ Coalgebra.counit (R := ℂ) ΛA = 1) ∧
        (Hopf.IsLeftIntegral ℂ ΛB ∧ Hopf.IsRightIntegral ℂ ΛB ∧
          Coalgebra.counit (R := ℂ) ΛB = 1) ∧
        Hopf.IsLeftIntegral ℂ ΛC ∧ Hopf.IsRightIntegral ℂ ΛC ∧
          Coalgebra.counit (R := ℂ) ΛC = 1) ∧
      PairsFirstLegs P Q R ∧
      Code.stabilising.stateSum P Q R ΛA ΛB ΛC ≠ 0 ∧
      beforeSlide.stateSum P Q R ΛA ΛB ΛC ≠ afterSlide.stateSum P Q R ΛA ΛB ΛC ∧
      ¬ Hopf.IsTriplet P Q R := by
  obtain ⟨A, B, C, _, _, _, _, _, _, _, _, _, _, _, _, P, Q, R, ΛA, ΛB, ΛC, hp, he,
      hΛs, h0, hne⟩ :=
    HandleCalculus.PlainPairings.exists_contraction_slide_ne
  obtain ⟨hl, hr, hε⟩ := hΛs.1
  have hS := Hopf.isInvolutory_of_isSemisimpleRing ℂ A
  have hΛ : HandleCalculus.IsCotrace ℂ ΛA := by
    have e := HandleCalculus.regularElement_eq_of_isRightIntegral hS
      (e := (Module.finrank ℂ A : ℂ) • ΛA) (fun x => by rw [smul_mul_assoc, hr x, smul_comm])
      (by rw [map_smul, hε, smul_eq_mul, mul_one])
    have hc := HandleCalculus.isCotrace_regularElement (k := ℂ) (X := A) hS
    rw [← inv_smul_smul₀ (HandleCalculus.finrank_ne_zero ℂ A) ΛA, ← e]
    exact ⟨fun x => by rw [mul_smul_comm, hc.left x, smul_comm],
      fun x => by rw [smul_mul_assoc, hc.right x, smul_comm],
      fun φ ψ => by rw [map_smul, map_smul, hc.comm], by rw [map_smul, hc.antipode_eq]⟩
  exact ⟨A, B, C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, P, Q, R, ΛA, ΛB, ΛC, hp, hΛs, he, h0, hne, fun h =>
    hne (HandleCalculus.PlainPairings.contraction_afterSlide_eq P Q R ΛA ΛB ΛC
      h.isDoubletPairing_fst h.isDoubletPairing_trd hΛ).symm⟩

end Slide

section Cointegrals

variable {k : Type u} [Field k] [CharZero k] {A B C : Type u} [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
  [HopfAlgebra k C] [FiniteDimensional k C]

/-- Law. The cotrace of an involutory algebra is the multiple of any cointegral whose counit is the
dimension. -/
theorem smul_integral_eq_regularElement (hS : Hopf.IsInvolutory k A) {Λ : A}
    (h : FurtherTheory.IsTwoSidedIntegral k Λ) (h' : counit (R := k) Λ ≠ 0) :
    (Module.finrank k A / counit (R := k) Λ : k) • Λ = Hopf.regularElement k A :=
  (HandleCalculus.regularElement_eq_of_isRightIntegral hS
    (fun x => by rw [smul_mul_assoc, h.2 x, smul_comm])
    (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h'])).symm

/-- Law. For involutory algebras the bracket can be calculated from any cointegrals: with these in
the place of the cotraces the sum is the bracket up to a factor for each handle, which for
cointegrals of counit one is the product of the dimensions. -/
theorem bracket_eq_pow_mul_stateSum (hA : Hopf.IsInvolutory k A) (hB : Hopf.IsInvolutory k B)
    (hC : Hopf.IsInvolutory k C) {ΛA : A} {ΛB : B} {ΛC : C}
    (iA : FurtherTheory.IsTwoSidedIntegral k ΛA) (eA : counit (R := k) ΛA ≠ 0)
    (iB : FurtherTheory.IsTwoSidedIntegral k ΛB) (eB : counit (R := k) ΛB ≠ 0)
    (iC : FurtherTheory.IsTwoSidedIntegral k ΛC) (eC : counit (R := k) ΛC ≠ 0)
    (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k) {g : ℕ} (D : Code g) :
    D.bracket P Q R =
      (Module.finrank k A / counit (R := k) ΛA * (Module.finrank k B / counit (R := k) ΛB) *
        (Module.finrank k C / counit (R := k) ΛC)) ^ g * D.stateSum P Q R ΛA ΛB ΛC := by
  rw [Code.bracket_eq_stateSum, ← smul_integral_eq_regularElement hA iA eA,
    ← smul_integral_eq_regularElement hB iB eB, ← smul_integral_eq_regularElement hC iC eC]
  simp only [Code.stateSum, map_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum, mul_pow]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Cointegrals

section Choices

/-- Non-example. Over `ℚ` the triplet of the pairing `(-1)^(a b)` of the group of order two and
two products of counits has bracket `16`, which is not zero and is no cube. -/
theorem exists_isTriplet_bracket_eq_sixteen_not_isAdmissible :
    ∃ (P : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ]
        MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ)
      (Q : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ)
      (R : ℚ →ₗ[ℚ] MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ),
      Hopf.IsTriplet P Q R ∧ Code.stabilising.bracket P Q R = 16 ∧ ¬ IsAdmissible P Q R := by
  let P := Hopf.TripletSanity.cyclicPairing (k := ℚ) (N := 2) (-1)
  let Q := (LinearMap.mul ℚ ℚ).compl₁₂
    (counit (R := ℚ) (A := MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) (counit (R := ℚ) (A := ℚ))
  let R := (LinearMap.mul ℚ ℚ).compl₁₂ (counit (R := ℚ) (A := ℚ))
    (counit (R := ℚ) (A := MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
  have hb : Code.stabilising.bracket P Q R = 16 := by
    have h1 : Hopf.regularElement ℚ ℚ = 1 := by
      have h := Hopf.apply_regularElement (k := ℚ) (H := ℚ) LinearMap.id
      rw [show Hopf.evalLeft (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = LinearMap.id from
        Hopf.evalLeft_counit (k := ℚ) (H := ℚ), LinearMap.trace_id] at h
      simpa using h
    have hv : ∀ a b : ZMod 2, P (elt ℚ a) (elt ℚ b) = (-1) ^ (a.val * b.val) := fun a b =>
      Hopf.TripletSanity.cyclicPairing_single (-1 : ℚ) _ _
    have hc : ∀ a : ZMod 2, counit (R := ℚ) (elt ℚ a) = 1 := fun a =>
      (MonoidAlgebra.isGroupLikeElem_single_one _).counit_eq_one
    have hd : ∀ a : ZMod 2, comul (R := ℚ) (elt ℚ a) = elt ℚ a ⊗ₜ[ℚ] elt ℚ a := fun a =>
      (MonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self
    have hu : ∀ F : ZMod 2 → ℚ, ∑ a, F a = F 0 + F 1 := fun F => Fin.sum_univ_two F
    rw [Code.bracket_eq_stateSum, stateSum_stabilising, regularElement_cyclic, h1]
    simp only [map_sum, hd, antipode_elt, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.flip_apply, LinearMap.sum_apply, Q, R,
      LinearMap.compl₁₂_apply, LinearMap.mul_apply', hc, hv, hu]
    norm_num [ZMod.val_one]
  refine ⟨P, Q, R, Hopf.TripletSanity.isTriplet_of_isCocomm
      (Hopf.TripletSanity.isDoubletPairing_cyclicPairing (by norm_num))
      Hopf.TripletSanity.isDoubletPairing_counit Hopf.TripletSanity.isDoubletPairing_counit,
    hb, fun ⟨ξ, hξ⟩ => ?_⟩
  rw [hb] at hξ
  have hd : (ξ : ℚ).den = 1 := by
    have h := congrArg Rat.den hξ
    rw [Rat.den_pow] at h
    simpa using h
  have hn : (ξ : ℚ).num ^ 3 = 16 := by
    have h := congrArg Rat.num hξ
    rw [Rat.num_pow] at h
    simpa using h
  rcases le_or_gt (ξ : ℚ).num 2 with h | h
  · nlinarith [sq_nonneg ((ξ : ℚ).num + 1), sq_nonneg (ξ : ℚ).num]
  · nlinarith [sq_nonneg ((ξ : ℚ).num - 3)]

/-- Law. The sum is the same in any three bases. -/
theorem stateSum_basis_free {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
    [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
    (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k) (ΛA : A) (ΛB : B)
    (ΛC : C) {g : ℕ} (D : Code g) {ιA ιB ιC : Type*} [Fintype ιA]
    [Fintype ιB] [Fintype ιC] (bA : Module.Basis ιA k A) (bB : Module.Basis ιB k B)
    (bC : Module.Basis ιC k C) :
    D.stateSum P Q R ΛA ΛB ΛC =
      ∑ a : Fin D.numAB → ιA, ∑ b : Fin D.numBC → ιB, ∑ c : Fin D.numCA → ιC,
        (∏ i, ((D.curveA i).map (Sum.elim (fun x => toConv (bA.coord (a x)))
            (fun z => toConv (R (Code.signMap k (D.signCA z) (bC (c z))))))).prod ΛA) *
        (∏ i, ((D.curveB i).map (Sum.elim
            (fun x => toConv (P (Code.signMap k (D.signAB x) (bA (a x)))))
            (fun y => toConv (bB.coord (b y))))).prod ΛB) *
        ∏ i, ((D.curveC i).map (Sum.elim
            (fun y => toConv (Q (Code.signMap k (D.signBC y) (bB (b y)))))
            (fun z => toConv (bC.coord (c z))))).prod ΛC :=
  HandleCalculus.contraction_eq_sum_basis P Q R ΛA ΛB ΛC D bA bB bC

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C] [HopfAlgebra k C]
  [FiniteDimensional k C] (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
  (R : C →ₗ[k] A →ₗ[k] k) (ΛA : A) (ΛB : B) (ΛC : C)

open HandleCalculus in
/-- Law. The sum does not see the numbering of the crossings and of the curves. -/
theorem stateSum_renumber {g : ℕ} (D D' : Code g) (eA eB eC : Fin g ≃ Fin g)
    (eAB : Fin D.numAB ≃ Fin D'.numAB) (eBC : Fin D.numBC ≃ Fin D'.numBC)
    (eCA : Fin D.numCA ≃ Fin D'.numCA)
    (hA : ∀ i, D'.curveA (eA i) = (D.curveA i).map (Sum.map eAB eCA))
    (hB : ∀ i, D'.curveB (eB i) = (D.curveB i).map (Sum.map eAB eBC))
    (hC : ∀ i, D'.curveC (eC i) = (D.curveC i).map (Sum.map eBC eCA))
    (hAB : ∀ x, D'.signAB (eAB x) = D.signAB x) (hBC : ∀ x, D'.signBC (eBC x) = D.signBC x)
    (hCA : ∀ x, D'.signCA (eCA x) = D.signCA x) :
    D'.stateSum P Q R ΛA ΛB ΛC = D.stateSum P Q R ΛA ΛB ΛC :=
  TripleCode.value_equiv P Q R ΛA ΛB ΛC (TripleCode.ofCode D) (TripleCode.ofCode D')
    eA eB eC eAB eBC eCA hA hB hC hAB hBC hCA

/-- Law. The three colours may be shifted cyclically, with the pairings and the elements. -/
theorem stateSum_shift {g : ℕ} (D : Code g)
    (oA : (List.ofFn fun i => (D.curveB i).map Sum.swap).flatten.Nodup ∧
      ∀ x, x ∈ (List.ofFn fun i => (D.curveB i).map Sum.swap).flatten)
    (oC : (List.ofFn fun i => (D.curveA i).map Sum.swap).flatten.Nodup ∧
      ∀ x, x ∈ (List.ofFn fun i => (D.curveA i).map Sum.swap).flatten) :
    (⟨D.numBC, D.numCA, D.numAB, fun i => (D.curveB i).map Sum.swap, D.curveC,
      fun i => (D.curveA i).map Sum.swap, D.signBC, D.signCA, D.signAB, oA, D.curveC_once, oC⟩ :
      Code g).stateSum Q R P ΛB ΛC ΛA = D.stateSum P Q R ΛA ΛB ΛC :=
  HandleCalculus.TripleCode.value_rotate P Q R ΛA ΛB ΛC (HandleCalculus.TripleCode.ofCode D)

end Choices

section Procedure

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C] [HopfAlgebra k C]
  [FiniteDimensional k C]

omit [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C] in
/-- The pairings at the crossings of a datum, for an element of the algebra of its colour at each of
the two places of a crossing: the first element takes an antipode if the sign is `-1`. -/
def pairCrossings (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k) {g : ℕ}
    (D : Code g) (a : Fin D.numAB ⊕ Fin D.numCA → A) (b : Fin D.numAB ⊕ Fin D.numBC → B)
    (c : Fin D.numBC ⊕ Fin D.numCA → C) : k :=
  (∏ x, P (Code.signMap k (D.signAB x) (a (Sum.inl x))) (b (Sum.inl x))) *
    (∏ y, Q (Code.signMap k (D.signBC y) (b (Sum.inr y))) (c (Sum.inl y))) *
    ∏ z, R (Code.signMap k (D.signCA z) (c (Sum.inr z))) (a (Sum.inr z))

/-- The source's notion. The bracket is the result of the procedure for a datum: each curve gets the
coproduct tensor without input, the trace of a loop of coproduct nodes with one output for each
crossing on it, and at each crossing two outputs are paired, after an antipode if the sign is
`-1`. -/
theorem bracket_eq_procedure (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) {g : ℕ} (D : Code g) {ιA ιB ιC : Type*} [Fintype ιA] [Fintype ιB]
    [Fintype ιC] (bA : Module.Basis ιA k A) (bB : Module.Basis ιB k B)
    (bC : Module.Basis ιC k C) :
    D.bracket P Q R =
      ∑ iA : Fin D.numAB ⊕ Fin D.numCA → ιA, ∑ iB : Fin D.numAB ⊕ Fin D.numBC → ιB,
        ∑ iC : Fin D.numBC ⊕ Fin D.numCA → ιC,
          (∏ i, LinearMap.trace k A
            ((((D.curveA i).map iA).map fun a => Hopf.evalLeft (bA.coord a)).reverse.prod)) *
          (∏ i, LinearMap.trace k B
            ((((D.curveB i).map iB).map fun b => Hopf.evalLeft (bB.coord b)).reverse.prod)) *
          (∏ i, LinearMap.trace k C
            ((((D.curveC i).map iC).map fun c => Hopf.evalLeft (bC.coord c)).reverse.prod)) *
          pairCrossings P Q R D (bA ∘ iA) (bB ∘ iB) (bC ∘ iC) :=
  (FurtherTheory.TrisectionCoproduct.bracket_eq_procedure P Q R D bA bB bC).1

omit [FiniteDimensional k A] in
/-- Law. The coproduct tensor without input of a curve does not see the crossing at which its
list starts. -/
theorem coproductTensor_cyclic {ι : Type*} (b : Module.Basis ι k A) (l l' : List ι) :
    LinearMap.trace k A (((l ++ l').map fun a => Hopf.evalLeft (b.coord a)).reverse.prod) =
      LinearMap.trace k A (((l' ++ l).map fun a => Hopf.evalLeft (b.coord a)).reverse.prod) :=
  FurtherTheory.TrisectionCoproduct.coproductTensor_append_comm b l l'

open scoped Classical in
/-- Value. Two `α`-curves meet one `β`-curve in a commutator. For the algebra of a finite group,
which may be non-abelian, and its dual, which is then not cocommutative, the bracket counts
the commuting pairs, so it depends on the order along the curve. -/
theorem bracket_commutatorCode {G : Type*} [Group G] [Fintype G]
    (Q : Hopf.Dual k (MonoidAlgebra k G) →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] MonoidAlgebra k G →ₗ[k] k) :
    FurtherTheory.TrisectionCoproduct.commutatorCode.bracket
        (Hopf.Dual.linearEquiv k (MonoidAlgebra k G)).toLinearMap.flip Q R =
      (Fintype.card G : k) ^ 2 * (Module.finrank k C : k) ^ 2 *
        ((Finset.univ.filter fun p : G × G => p.1 * p.2 = p.2 * p.1).card : k) :=
  FurtherTheory.TrisectionCoproduct.bracket_commutatorCode Q R

end Procedure

end

end Trisection.CodeSanity

