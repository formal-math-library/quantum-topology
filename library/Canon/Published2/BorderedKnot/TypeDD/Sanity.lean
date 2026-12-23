import Canon.BorderedFloer.TypeDStructure
import Canon.Lemmas.Links2.BorderedKnot.CanonicalRelation
import Canon.Lemmas.Links2.BorderedKnot.Partner
import Canon.Published2.BorderedKnot.TypeDD

/-!
# Tests of type `DD` bimodules over the algebras of slices

* Type `DD` bimodules are the type `D` structures over the tensor product of the two algebras.
* Data that violate the structure equation or the linearity over the idempotents.
* The canonical type `DD` bimodule is one, and `δ¹` has the values of the source's example.
* The coefficients of pure elements: `L_i` with `R_i`, `R_i` with `L_i`, `C_i` with `U_i`, `U_i` with
  `C_i`.
-/

namespace Published2.BorderedKnot.TypeDDSanity

open _root_.BorderedKnot SliceAlgebra Terms
open scoped TensorProduct

variable {m k m₂ k₂ m₁ k₁ : ℕ} {S S₂ S₁ : Finset ℕ}

attribute [local instance] fieldAlgebra

/-! ### Type `D` structures over the tensor product -/

/-- A type `DD` bimodule is a type `D` structure over the tensor product of the two algebras. -/
theorem isDDBimodule_iff (Y : DDOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    Y.IsDDBimodule ↔ ∃ (N : BorderedFloer.TypeDStructure (tensorDGA m₂ k₂ S₂ m₁ k₁ S₁))
      (e : N.Gen ≃ Y.Gen), (∀ x, N.idem x = (Y.left (e x), Y.right (e x))) ∧
        ∀ x y, N.δ x y = Y.coefficient (e x) (e y) := by
  classical
  constructor
  · intro h
    refine ⟨{ Gen := Y.Gen
              fintype := Y.fintype
              idem := fun x => (Y.left x, Y.right x)
              δ := Matrix.of Y.coefficient
              idem_mul_δ_mul_idem := h.1
              relation := ?_ }, Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩
    ext x y
    rw [add_comm]
    exact h.2 x y
  · rintro ⟨N, e, h1, h2⟩
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · have := N.idem_mul_δ_mul_idem (e.symm x) (e.symm y)
      rw [h1, h1, h2] at this
      simp only [Equiv.apply_symm_apply] at this
      exact this
    · have := congrFun (congrFun N.relation (e.symm x)) (e.symm y)
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, add_comm,
        ← Equiv.sum_comp e.symm] at this
      simp only [h2, Equiv.apply_symm_apply] at this
      exact this

/-- One generator with `δ¹ x = x` violates the structure equation. -/
theorem not_isDDBimodule_unit (z : IdemState 0 0) :
    ¬ DDOperations.IsDDBimodule (⟨Unit, inferInstance, fun _ => z, fun _ => z,
      fun _ _ => idempotent z ⊗ₜ idempotent z⟩ : DDOperations 0 0 ∅ 0 0 ∅) := fun h => by
  have h1 := h.structure_eq () ()
  rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, differential_idempotent,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add] at h1
  have h2 := (Finset.sum_singleton _ ()).symm.trans h1
  rw [Algebra.TensorProduct.tmul_mul_tmul, idempotent_mul_idempotent, if_pos rfl] at h2
  exact tmul_ne_zero (idempotent_ne_zero z) (idempotent_ne_zero z) h2

/-- One generator with `δ¹ x = R₁ x` violates the linearity over the idempotents. -/
theorem not_isDDBimodule_shift (x y : IdemState 1 1) (z : IdemState 0 0) (hx : x.1 = {0})
    (hy : y.1 = {1}) :
    ¬ DDOperations.IsDDBimodule (⟨Unit, inferInstance, fun _ => x, fun _ => z,
      fun _ _ => (idempotent x * rightShift 1 * idempotent y) ⊗ₜ idempotent z⟩ :
        DDOperations 1 1 ∅ 0 0 ∅) := fun h => by
  have h1 := h.idempotent_mul_mul_idempotent () ()
  have hi : 1 ∈ Finset.Icc 1 1 := by decide
  have hxy : y ≠ x := fun e => by simp [e, hx] at hy
  have e : moved 1 x = y := by
    ext a
    rw [mem_moved hi, Equiv.swap_apply_def, hx, hy]
    grind
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, idempotent_mul_idempotent, if_neg hxy,
    mul_zero, TensorProduct.zero_tmul] at h1
  refine tmul_ne_zero ?_ (idempotent_ne_zero z) h1.symm
  rw [← mul_assoc, sandwich_rightShift, if_pos (by simp [hx, hy]), ← e]
  exact mono_ne_zero (possible_moved hi (by simp [CanMove, hx])) (not_vanishes_moved hi)
    (Finset.empty_subset _)

/-! ### The canonical type `DD` bimodule -/

/-- The matrix of `δ¹`. -/
theorem coefficient_eq_entry (x y : IdemState m k) :
    (canonicalDD m k S).coefficient x y = entry S x y :=
  entry_eq x y

/-- The canonical type `DD` bimodule is a type `DD` bimodule. -/
theorem canonicalDD_isDDBimodule (m k : ℕ) (S : Finset ℕ) : (canonicalDD m k S).IsDDBimodule where
  idempotent_mul_mul_idempotent := fun (x y : IdemState m k) => by
    have h : ∀ z : IdemState m k, (idempotent z ⊗ₜ idempotent (complement z) *
        idempotent z ⊗ₜ idempotent (complement z) :
          SliceAlgebra m k S ⊗[SliceField] SliceAlgebra _ _ (Finset.Icc 1 m \ S)) =
        idempotent z ⊗ₜ idempotent (complement z) := fun z => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, idempotent_mul_idempotent, idempotent_mul_idempotent,
        if_pos rfl, if_pos rfl]
    have key : ∀ e a f : SliceAlgebra m k S ⊗[SliceField]
        SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S), e * e = e → f * f = f →
          e * (e * a * f) * f = e * a * f := fun e a f he hf => by
      rw [mul_assoc e, mul_assoc _ f, hf, mul_assoc e, ← mul_assoc e, he]
    exact key _ _ _ (h x) (h y)
  structure_eq := fun (x y : IdemState m k) => by
    have := relation (S := S) x y
    simp only [← coefficient_eq_entry] at this
    exact this

/-- A pure element at a term of `A` has the second factor of this term as its coefficient. -/
theorem coefficient_of_term {t : Bool × ℕ} (ht : t.2 ∈ Finset.Icc 1 m) {p : PureElement m k S}
    (hw : p.weight = termWeight S t) (hg : p.gens = termGens S t) :
    DDBimodule.coefficient p ((canonicalDD m k S).coefficient p.left p.right) =
      factor (Finset.Icc 1 m \ S) (complement p.left) t :=
  (congrArg _ (coefficient_eq_entry p.left p.right)).trans
    ((coefficient_entry p).trans (letterMap_of_term ht hw hg).2)

/-- The terms of `L_i` and `R_i` are paired with the terms of weight one half between the
complementary states. -/
theorem coefficient_of_shift {p : PureElement m k S} {i : ℕ} (hw : p.weight = Pi.single i 1)
    (hg : p.gens = ∅) :
    DDBimodule.coefficient p ((canonicalDD m k S).coefficient p.left p.right) =
      ofOption (PureElement.ofData (complement p.left) (complement p.right) (Pi.single i 1) ∅) := by
  have hi : i ∈ Finset.Icc 1 m := by
    by_contra h
    have := p.support i (by simp only [Finset.mem_Icc] at h; omega)
    simp [hw] at this
  rw [coefficient_of_term (t := (true, i)) hi hw hg, ← (moved_left hi p hw).2,
    complement_moved hi]
  rfl

/-- The terms of `C_i` are paired with the terms of `U_i`. -/
theorem coefficient_of_gen {p : PureElement m k S} {i : ℕ} (hw : p.weight = 0)
    (hg : p.gens = {i}) :
    DDBimodule.coefficient p ((canonicalDD m k S).coefficient p.left p.right) =
      ofOption (PureElement.ofData (complement p.left) (complement p.left) (Pi.single i 2) ∅) := by
  obtain ⟨hS, hi⟩ := Finset.mem_inter.1 (p.gens_subset (hg ▸ Finset.mem_singleton_self i))
  rw [coefficient_of_term (t := (false, i)) hi (by simp [hw, termWeight, hS])
    (by simp [hg, termGens, hS])]
  simp [factor, mono, termTo, termWeight, termGens, hS]

/-- At the points that are not upward, the terms of `U_i` are paired with the terms of `C_i`. -/
theorem coefficient_of_var {p : PureElement m k S} {i : ℕ} (hS : i ∉ S)
    (hw : p.weight = Pi.single i 2) (hg : p.gens = ∅) :
    DDBimodule.coefficient p ((canonicalDD m k S).coefficient p.left p.right) =
      ofOption (PureElement.ofData (complement p.left) (complement p.left) 0 {i}) := by
  have hi : i ∈ Finset.Icc 1 m := by
    by_contra h
    have := p.support i (by simp only [Finset.mem_Icc] at h; omega)
    simp [hw] at this
  rw [coefficient_of_term (t := (false, i)) hi (by simp [hw, termWeight, hS])
    (by simp [hg, termGens, hS])]
  simp [factor, mono, termTo, termWeight, termGens, hS, Finset.mem_Icc.1 hi]

/-- The six terms of `A` in a slice with two points of which the second is upward. -/
theorem coefficient_eq_sum (x y : IdemState 2 1) : (canonicalDD 2 1 {2}).coefficient x y =
    idempotent x ⊗ₜ idempotent (complement x) *
      (leftShift 1 ⊗ₜ rightShift 1 + rightShift 1 ⊗ₜ leftShift 1 + varU 1 ⊗ₜ genC 1 +
        (leftShift 2 ⊗ₜ rightShift 2 + rightShift 2 ⊗ₜ leftShift 2 + genC 2 ⊗ₜ varU 2)) *
      idempotent y ⊗ₜ idempotent (complement y) := by
  have h : ∀ {M : Type} [AddCommMonoid M] (f : ℕ → M), ∑ i ∈ Finset.Icc 1 2, f i = f 1 + f 2 :=
    fun f => Finset.sum_pair (a := 1) (b := 2) (by decide)
  change _ * (∑ i ∈ Finset.Icc 1 2, _) * _ = _
  rw [h, if_neg (by decide), if_pos (by decide)]

/-- The example of the source: `δ¹ E = (L₂ ⊗ R₂) ⊗ F + (C₂ ⊗ U₂) ⊗ E`, where `E`, `F` and `G` are
the states of the intervals `2`, `1` and `0`. -/
theorem source_example (E F G : IdemState 2 1) (hE : E.1 = {2}) (hF : F.1 = {1}) (hG : G.1 = {0}) :
    (canonicalDD 2 1 {2}).coefficient E F = (idempotent E * leftShift 2 * idempotent F) ⊗ₜ
        (idempotent (complement E) * rightShift 2 * idempotent (complement F)) ∧
      (canonicalDD 2 1 {2}).coefficient E E = (idempotent E * genC 2 * idempotent E) ⊗ₜ
        (idempotent (complement E) * varU 2 * idempotent (complement E)) ∧
      (canonicalDD 2 1 {2}).coefficient E G = 0 := by
  obtain rfl : E = ⟨{2}, by decide⟩ := Subtype.ext hE
  obtain rfl : F = ⟨{1}, by decide⟩ := Subtype.ext hF
  obtain rfl : G = ⟨{0}, by decide⟩ := Subtype.ext hG
  refine ⟨?_, ?_, ?_⟩ <;> rw [coefficient_eq_sum] <;>
    simp [mul_add, add_mul, sandwich_leftShift, sandwich_rightShift, sandwich_varU, sandwich_genC,
      mono_of_free]

/-- Both terms of the example are not zero. -/
theorem source_example_ne_zero (E F : IdemState 2 1) (hE : E.1 = {2}) (hF : F.1 = {1}) :
    (canonicalDD 2 1 {2}).coefficient E F ≠ 0 ∧ (canonicalDD 2 1 {2}).coefficient E E ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := source_example E F ⟨{0}, by decide⟩ hE hF rfl
  have hi : 2 ∈ Finset.Icc 1 2 := by decide
  have hm : CanMove 2 E := by simp [CanMove, hE]
  have e : moved 2 E = F := by
    ext a
    rw [mem_moved hi, Equiv.swap_apply_def, hE, hF]
    grind
  rw [h1, h2]
  refine ⟨tmul_ne_zero ?_ ?_, tmul_ne_zero ?_ ?_⟩
  · rw [sandwich_leftShift, if_pos (by simp [hE, hF]), ← e]
    exact mono_ne_zero (possible_moved hi hm) (not_vanishes_moved hi) (Finset.empty_subset _)
  · rw [sandwich_rightShift, if_pos (by simp only [complement, hE, hF]; decide), ← e,
      complement_moved hi]
    exact mono_ne_zero (possible_moved hi ((canMove_complement hi).2 hm)) (not_vanishes_moved hi)
      (Finset.empty_subset _)
  · rw [sandwich_genC, if_pos rfl]
    exact mono_ne_zero (possible_zero _) (SliceState.not_vanishes_zero _ _) (by decide)
  · rw [sandwich_varU, if_pos rfl]
    exact mono_ne_zero (possible_square _ hi) (not_vanishes_square ((canMove_complement hi).2 hm))
      (Finset.empty_subset _)

end Published2.BorderedKnot.TypeDDSanity
