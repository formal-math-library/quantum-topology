import Canon.Published3.QuantumGroup.ComparisonMaps
import Canon.Lemmas.Links3.QuantumGroup.LaurentImage
import Canon.Lemmas.QuantumGroup.OfUq.Injective
import Canon.Lemmas.QuantumGroup.UhBraid.Operator
import Canon.Lemmas.QuantumGroup.UhBraid.Rational
import Canon.QuantumGroup.HadicComparison

/-!
# Tests for the comparison maps between quantum groups

* the values at the generators, which determine the maps;
* change of the ground field along an identity and along a composition;
* both maps are injective for the quantum groups of semisimple Lie algebras, if `q` is no root of
  unity;
* together they give the library's map from `U_q(𝔤)` over `ℚ(q)` to `U_h(𝔤)`;
* the image of the quantum group over a smaller field is the subalgebra of the `h`-adic quantum group
  that the generators generate over this field.
-/

namespace Published3.ComparisonMapsSanity

open _root_.QuantumGroup PowerSeries TensorProduct

section GroundField

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k k' k'' : Type*} [Field k] [Field k']
  [Field k''] (σ : k →+* k') (τ : k' →+* k'') {q : kˣ} {q' : k'ˣ} {q'' : k''ˣ}
  (hσ : Units.map (σ : k →* k') q = q') (hτ : Units.map (τ : k' →* k'') q' = q'')
  (R : LatticeDatum C Λ)

/-- The values at `E_i` and `F_i`. -/
theorem changeGroundField_E_F (i : I) :
    changeGroundField σ hσ R (Uq.E k q R i) = Uq.E k' q' R i ∧
      changeGroundField σ hσ R (Uq.F k q R i) = Uq.F k' q' R i :=
  ⟨Uq.fieldChange_E hσ i, Uq.fieldChange_F hσ i⟩

/-- The value at `K_μ`. -/
theorem changeGroundField_K (μ : Λ) :
    changeGroundField σ hσ R (Uq.K k q R μ) = Uq.K k' q' R μ :=
  Uq.fieldChange_K hσ μ

/-- The map is semilinear. -/
theorem changeGroundField_smul (c : k) (x : Uq k q R) :
    changeGroundField σ hσ R (c • x) = σ c • changeGroundField σ hσ R x :=
  Uq.fieldChange_smul hσ c x

/-- **Uniqueness**: a semilinear ring homomorphism with these values at the generators is the change
of the ground field. -/
theorem eq_changeGroundField (φ : Uq k q R →+* Uq k' q' R) (hφ : ∀ c x, φ (c • x) = σ c • φ x)
    (hE : ∀ i, φ (Uq.E k q R i) = Uq.E k' q' R i) (hF : ∀ i, φ (Uq.F k q R i) = Uq.F k' q' R i)
    (hK : ∀ μ, φ (Uq.K k q R μ) = Uq.K k' q' R μ) : φ = changeGroundField σ hσ R := by
  ext x
  induction x using Uq.induction_on with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, hφ, changeGroundField_smul, map_one, map_one]
  | E i => rw [hE, (changeGroundField_E_F σ hσ R i).1]
  | F i => rw [hF, (changeGroundField_E_F σ hσ R i).2]
  | K μ => rw [hK, changeGroundField_K]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]

/-- Along the identity of the field the change of the ground field is the identity. -/
theorem changeGroundField_id (h : Units.map (RingHom.id k : k →* k) q = q) :
    changeGroundField (RingHom.id k) h R = RingHom.id (Uq k q R) :=
  (eq_changeGroundField _ _ R _ (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl).symm

/-- The change of the ground field along a composition. -/
theorem changeGroundField_comp (h : Units.map ((τ.comp σ : k →+* k'') : k →* k'') q = q'') :
    changeGroundField (τ.comp σ) h R =
      (changeGroundField τ hτ R).comp (changeGroundField σ hσ R) := by
  have h1 := fun i => changeGroundField_E_F σ hσ R i
  have h2 := fun i => changeGroundField_E_F τ hτ R i
  refine (eq_changeGroundField _ _ R _ (fun c x => ?_) (fun i => ?_) (fun i => ?_) fun μ => ?_).symm
  · rw [RingHom.comp_apply, changeGroundField_smul, changeGroundField_smul]
    rfl
  · rw [RingHom.comp_apply, (h1 i).1, (h2 i).1]
  · rw [RingHom.comp_apply, (h1 i).2, (h2 i).2]
  · rw [RingHom.comp_apply, changeGroundField_K, changeGroundField_K]

/-- For the quantum group of a semisimple Lie algebra the map is injective, if `q` is no root of
unity. -/
theorem changeGroundField_injective [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    Function.Injective (changeGroundField σ hσ (RootDatum.rootLattice C)) :=
  Uq.fieldChange_injective hσ hC hq

end GroundField

section Laurent

variable {I : Type*} (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)
  (ht : constantCoeff t ≠ 0)

/-- The values at `E_i` and `F_i`. -/
theorem laurentComparison_E_F (i : I) :
    laurentComparison k C t ht (Uq.E _ _ _ i) = 1 ⊗ₜ UhB.E k C t i ∧
      laurentComparison k C t ht (Uq.F _ _ _ i) = 1 ⊗ₜ UhB.F k C t i :=
  ⟨UhB.ofUq_E ht i, UhB.ofUq_F ht i⟩

/-- The value at `K_γ` is `e^{t h H_γ}`. -/
theorem laurentComparison_K (γ : I →₀ ℤ) :
    laurentComparison k C t ht (Uq.K _ _ _ γ) = 1 ⊗ₜ (UhB.rootK k C t γ : UhB k C t) := by
  have key : laurentComparison k C t ht (Uq.K _ _ _ γ) =
      Hadic.fracMk k (UhB k C t) (UhB.rootK k C t γ : UhB k C t) := by
    induction γ using Finsupp.induction with
    | zero => rw [Uq.K_zero, map_one, UhB.rootK_lattice_zero, Units.val_one, map_one]
    | single_add i n γ _ _ ih =>
      rw [← Uq.K_mul_K, map_mul, ih, UhB.rootK_lattice_add, UhB.rootK_lattice_single, Units.val_mul,
        map_mul]
      congr 1
      exact UhB.ofUq_K_single_int ht i n
  exact key

/-- **The quantum group is a part of the `h`-adic one**: for a semisimple Lie algebra the comparison
is injective. -/
theorem laurentComparison_injective [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) :
    Function.Injective (laurentComparison k C t ht) :=
  UhB.ofUq_injective hC ht

/-- Change of the ground field along `q ↦ e^h` and the comparison at `t = 1` give the library's map
from the quantum group over `ℚ(q)`. -/
theorem toHadic_eq : Uq.toHadic k C =
    (laurentComparison k C 1 (by rw [map_one]; exact one_ne_zero)).toRingHom.comp
      (changeGroundField (Uq.IsHadicEmbedding.fieldHom k)
        Uq.IsHadicEmbedding.map_fieldHom_genericParameter _) :=
  rfl

/-- **The quantum group as a subalgebra**: let `k₀` be a field of scalars that contains
`q = e^{t h}`, such as the field of rational functions in `q`. The image of the quantum group over
`k₀` is the subalgebra over `k₀` that `E_i`, `F_i` and `K_i^{±1}` generate in `U_h(𝔤)` with `h`
inverted. -/
theorem range_comparison {k₀ : Type*} [Field k₀] (σ : k₀ →+* FractionRing k⟦X⟧) {q₀ : k₀ˣ}
    (hσ : Units.map (σ : k₀ →* FractionRing k⟦X⟧) q₀ = UhB.qFrac k t) :
    ((laurentComparison k C t ht).toRingHom.comp
      (changeGroundField σ hσ (RootDatum.rootLattice C))).range =
        Subring.closure (Set.range (fun c => σ c ⊗ₜ[k⟦X⟧] (1 : UhB k C t)) ∪
          {x | ∃ i, x = 1 ⊗ₜ UhB.E k C t i ∨ x = 1 ⊗ₜ UhB.F k C t i ∨
            x = 1 ⊗ₜ (UhB.K k C t i : UhB k C t) ∨
            x = 1 ⊗ₜ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)}) :=
  range_laurentComparison_comp_changeGroundField ht σ hσ

end Laurent

end Published3.ComparisonMapsSanity
