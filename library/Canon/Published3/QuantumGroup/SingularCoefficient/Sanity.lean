import Canon.Lemmas.Links3.QuantumGroup.SimpleWeightRep
import Canon.Lemmas.Links3.QuantumGroup.SlTwoExample
import Canon.Lemmas.Links3.QuantumGroup.VectorRepBasis
import Canon.Published3.QuantumGroup.FusionOperator
import Canon.Published3.QuantumGroup.HighestWeightSpace
import Canon.Published3.QuantumGroup.SingularCoefficient
import Canon.Published3.QuantumGroup.WeightRepAction

/-!
# The leading coefficient of a singular vector, tested

* For a module over the quantum group the singular vectors are its highest weight vectors.
* It is the coefficient `w` of the highest weight vector in `v ⊗ w + ∑ v_j ⊗ w_j`.
* A homomorphism to the tensor product sends a highest weight vector to a singular vector, whose
  leading coefficient is that of the homomorphism.
* For two vector representations of quantum `sl₂` it is bijective: every weight vector is the
  leading coefficient of just one singular vector.
* The trivial representation is too small: no singular vector has a leading coefficient of weight
  `-1` in the vector representation.
-/

namespace Published3.QuantumGroup.SingularCoefficientTest

universe u

open _root_.QuantumGroup WeightRep TensorProduct CategoryTheory

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [Field k] {q : kˣ} {M N P : WeightRep D k q}
  {x y : X} {v : M.V} {φ : Module.Dual k M.V}

/-- The leading coefficient of `v ⊗ w + ∑ v_j ⊗ w_j`, where the `v_j` have other weights than `v`,
is `w`. -/
theorem coe_singularCoefficient (hφ : M.IsHighestCoefficient x v φ) {ι : Type*} (s : Finset ι)
    (w : N.V) (a : ι → X) (m : ι → M.V) (n : ι → N.V) (ha : ∀ j ∈ s, a j ≠ x)
    (hm : ∀ j ∈ s, m j ∈ M.weight (a j)) {t : M.V ⊗[k] N.V} (ht)
    (e : t = v ⊗ₜ w + ∑ j ∈ s, m j ⊗ₜ n j) : (singularCoefficient hφ N y ⟨t, ht⟩ : N.V) = w := by
  subst e
  refine (?_ : TensorProduct.lid k N.V (φ.rTensor N.V (v ⊗ₜ w + ∑ j ∈ s, m j ⊗ₜ n j)) = w)
  rw [map_add, map_sum, LinearMap.rTensor_tmul, hφ.apply_vector, Finset.sum_eq_zero fun j hj => by
    rw [LinearMap.rTensor_tmul, hφ.apply_eq_zero _ (ha j hj) _ (hm j hj), zero_tmul], add_zero,
    TensorProduct.lid_tmul, one_smul]

/-- A homomorphism to a tensor product sends a highest weight vector to a singular vector. -/
theorem hom_apply_mem (f : P ⟶ tensorObj M N) {p : P.V} (hp : p ∈ P.weight x)
    (hE : ∀ i, P.E i p = 0) :
    f.1 p ∈ (tensorObj M N).highestWeightSpace x :=
  ⟨f.2.2.2 _ p hp, (Submodule.mem_iInf _).2 fun i => by
    have h1 := LinearMap.congr_fun (f.2.1 i) p
    rw [LinearMap.comp_apply, hE, map_zero] at h1
    exact h1.symm⟩

/-- The leading coefficient of the image of a highest weight vector `p` is that of the
homomorphism. -/
theorem singularCoefficient_hom (hφ : M.IsHighestCoefficient x v φ) (f : P ⟶ tensorObj M N)
    {p : P.V} (hp : p ∈ P.weight (x + y)) (hE : ∀ i, P.E i p = 0) :
    (singularCoefficient hφ N y ⟨f.1 p, hom_apply_mem f hp hE⟩ : N.V) =
      leadingCoefficient (N := M.V) (V := N.V) p φ f.1 :=
  rfl

/-- The singular vectors of a weight representation that comes from a module over the quantum group
are the highest weight vectors of this module. -/
theorem highestWeightSpace_ofTypeOne (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (V : Type u)
    [AddCommGroup V] [Module k V] [Module (Uq k q (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]
    (hV : IsTypeOne q (RootDatum.rootLattice C) V) (x : I → ℤ) :
    (ofTypeOne hq V hV).highestWeightSpace x =
      QuantumGroup.highestWeightSpace q (RootDatum.rootLattice C) V (C.weight x) :=
  rfl

end General

/-- The vector representation of quantum `sl₂` is simple, with the first basis vector as its highest
weight vector. -/
theorem highest_vectorRep (k : Type u) [Field k] (q : kˣ) :
    (vectorRep k q).IsHighestCoefficient 1 (vectorBasis k q 0) (firstCoord k q) where
  simple := simple_vectorRep k q
  ne_zero := (vectorBasis k q).ne_zero 0
  mem_weight := vectorBasis_zero_mem k q
  E_eq_zero i := E_vectorBasis_zero k q i
  apply_vector := vectorBasis_apply k q 0 0
  apply_eq_zero _ hy _ hw := ((mem_vectorRep_weight k q).1 hw).1 (Ne.symm hy)

/-- Every tensor is given by its four coordinates. -/
theorem exists_vectorTensor (k : Type u) [Field k] (q : kˣ)
    (t : (vectorRep k q).V ⊗[k] (vectorRep k q).V) : ∃ c, vectorTensor k q c = t :=
  ⟨_, ((vectorBasis k q).tensorProduct (vectorBasis k q)).sum_repr t⟩

/-- A tensor is zero only if its four coordinates are. -/
theorem vectorTensor_eq_zero {k : Type u} [Field k] {q : kˣ} {c : Fin 2 × Fin 2 → k}
    (h : vectorTensor k q c = 0) (p) : c p = 0 :=
  Fintype.linearIndependent_iff.1
    ((vectorBasis k q).tensorProduct (vectorBasis k q)).linearIndependent c h p

/-- The first coordinate, applied to the first factor of a tensor. -/
theorem firstCoord_vectorTensor (k : Type u) [Field k] (q : kˣ) (c : Fin 2 × Fin 2 → k) :
    TensorProduct.lid k _ ((firstCoord k q).rTensor (vectorRep k q).V (vectorTensor k q c)) =
      c (0, 0) • vectorBasis k q 0 + c (0, 1) • vectorBasis k q 1 := by
  have h0 : firstCoord k q (vectorBasis k q 0) = 1 := vectorBasis_apply k q 0 0
  have h1 : firstCoord k q (vectorBasis k q 1) = 0 := vectorBasis_apply k q 1 0
  simp only [vectorTensor, Fintype.sum_prod_type, Fin.sum_univ_two, map_add, map_smul,
    Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul, h0, h1, lid_tmul, one_smul, zero_smul,
    smul_zero, add_zero]

/-- For two vector representations of quantum `sl₂` every weight vector is the leading coefficient
of exactly one singular vector. -/
theorem bijective_vectorRep (k : Type u) [Field k] (q : kˣ) (y : ℤ) :
    Function.Bijective (singularCoefficient (highest_vectorRep k q) (vectorRep k q) y) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun ⟨t, ht⟩ h0 => ?_
    obtain ⟨c, rfl⟩ := exists_vectorTensor k q t
    have h1 : vectorTensor k q _ = 0 :=
      (tensorE_vectorTensor k q () c).symm.trans ((Submodule.mem_iInf _).1 ht.2 ())
    have h2 := vectorTensor_eq_zero h1
    have h3 : c (0, 0) • vectorBasis k q 0 + c (0, 1) • vectorBasis k q 1 = 0 :=
      (firstCoord_vectorTensor k q c).symm.trans (congrArg Subtype.val h0)
    have h4 := Fintype.linearIndependent_iff.1 (vectorBasis k q).linearIndependent
      (fun i => c (0, i)) ((Fin.sum_univ_two _).trans h3)
    have h5 : c (1, 1) = 0 := h2 (1, 0)
    have h6 : c (1, 0) = 0 := by
      have h7 : c (0, 1) + q * c (1, 0) = 0 := h2 (0, 0)
      rw [h4 1, zero_add] at h7
      exact (mul_eq_zero.1 h7).resolve_left q.ne_zero
    have h8 : c = 0 := funext fun p => by
      obtain ⟨i, j⟩ := p
      fin_cases i <;> fin_cases j
      exacts [h4 0, h4 1, h6, h5]
    subst h8
    have h9 : vectorTensor k q 0 = 0 := by simp [vectorTensor]
    exact Subtype.ext h9
  · rintro ⟨w, hw⟩
    have hw' := (mem_vectorRep_weight k q).1 hw
    let c : Fin 2 × Fin 2 → k := fun p =>
      ![![w 0, w 1], ![-(((q⁻¹ : kˣ) : k) * w 1), 0]] p.1 p.2
    refine ⟨⟨vectorTensor k q c, ?_, (Submodule.mem_iInf _).2 fun i => ?_⟩, Subtype.ext ?_⟩
    · have hc : vectorTensor k q c = w 0 • (vectorBasis k q 0 ⊗ₜ vectorBasis k q 0) +
          w 1 • (vectorBasis k q 0 ⊗ₜ vectorBasis k q 1 -
            ((q⁻¹ : kˣ) : k) • (vectorBasis k q 1 ⊗ₜ vectorBasis k q 0)) := by
        simp only [vectorTensor, Fintype.sum_prod_type, Fin.sum_univ_two,
          Module.Basis.tensorProduct_apply, c, Matrix.cons_val]
        module
      refine hc ▸ add_mem ?_ ?_
      · by_cases hy : 1 = y
        · subst hy
          exact Submodule.smul_mem _ _ (Submodule.tmul_mem_tensorGrading
            (vectorBasis_zero_mem k q) (vectorBasis_zero_mem k q))
        · rw [hw'.1 hy, zero_smul]
          exact zero_mem _
      · by_cases hy : -1 = y
        · subst hy
          have h10 := Submodule.tmul_mem_tensorGrading (vectorBasis_one_mem k q)
            (vectorBasis_zero_mem k q)
          rw [add_comm] at h10
          exact Submodule.smul_mem _ _ (sub_mem (Submodule.tmul_mem_tensorGrading
            (vectorBasis_zero_mem k q) (vectorBasis_one_mem k q)) (Submodule.smul_mem _ _ h10))
        · rw [hw'.2 hy, zero_smul]
          exact zero_mem _
    · refine (tensorE_vectorTensor k q i c).trans (Finset.sum_eq_zero fun p _ => ?_)
      obtain ⟨i, j⟩ := p
      fin_cases i <;> fin_cases j <;> simp [c]
    · exact (firstCoord_vectorTensor k q c).trans ((Fin.sum_univ_two _).symm.trans
        ((vectorBasis k q).sum_repr w))

/-- The trivial representation is simple, with the highest weight `0` and the highest weight vector
`1`. -/
theorem highest_trivial (k : Type u) [Field k] (q : kˣ) :
    (trivial slTwo_pairing k q).IsHighestCoefficient 0 (1 : k) (LinearMap.id : k →ₗ[k] k) where
  simple := simple_iff.2 ⟨inferInstanceAs (Nontrivial k), fun N =>
    eq_bot_or_eq_top (α := Submodule k k) N.toSubmodule⟩
  ne_zero := one_ne_zero (α := k)
  mem_weight := (singleDegree_self k k (0 : ℤ)).ge (Submodule.mem_top (x := (1 : k)))
  E_eq_zero _ := rfl
  apply_vector := rfl
  apply_eq_zero _ hy _ hw := eq_zero_of_mem_singleDegree k k hy hw

/-- The trivial representation is too small: the singular vectors of its tensor product with the
vector representation have no leading coefficient but `0` of the weight `-1`. -/
theorem not_surjective_trivial (k : Type u) [Field k] (q : kˣ) : ¬ Function.Surjective
    (singularCoefficient (highest_trivial k q) (vectorRep k q) (-1)) := fun h => by
  obtain ⟨⟨t, ht⟩, h1⟩ := h ⟨vectorBasis k q 1, vectorBasis_one_mem k q⟩
  have h2 : TensorProduct.lid k _ t = vectorBasis k q 1 := by
    refine Eq.trans ?_ (congrArg Subtype.val h1)
    exact congrArg (TensorProduct.lid k _) (LinearMap.congr_fun (LinearMap.rTensor_id _ _) t).symm
  have h3 : TensorProduct.lid k _ (tensorE (trivial slTwo_pairing k q) (vectorRep k q) () t) =
      (vectorRep k q).E () (TensorProduct.lid k _ t) :=
    LinearMap.congr_fun (lid_comp_tensorE (vectorRep k q) ()) t
  have h4 : tensorE (trivial slTwo_pairing k q) (vectorRep k q) () t = 0 :=
    (Submodule.mem_iInf _).1 ht.2 ()
  have h5 := h3.symm.trans ((congrArg (TensorProduct.lid k _) h4).trans
    (map_zero (TensorProduct.lid k (vectorRep k q).V)))
  rw [h2, E_vectorBasis_one] at h5
  exact (vectorBasis k q).ne_zero 0 h5

end Published3.QuantumGroup.SingularCoefficientTest
