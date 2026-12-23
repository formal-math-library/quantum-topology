/-
Tests for the minimal realization of a generalized Cartan matrix.
-/
import Canon.Published3.QuantumGroup.MinimalRealization
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Soergel.RootRealization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Tests for the minimal realization

* The values of the simple roots on the basis.
* An invertible Cartan matrix needs no further vectors: the coordinate space of the index set with
  the columns of the matrix as simple roots is a realization.
* The affine matrix `A₁⁽¹⁾` needs one: with `α₀ (d) = 1` and `α₁ (d) = 0` the space has dimension
  three, and the imaginary root `α₀ + α₁` vanishes on the coroots but not on `d`.  With the value
  `0` at both roots the simple roots are dependent.
* Every realization of the matrix is isomorphic to this one, whatever the sets `e s` are.
* The simple roots map it onto the realization on the dual of the root lattice.
-/

namespace Published3.MinimalRealizationSanity

open _root_.QuantumGroup Module
open scoped Matrix

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {S : Type*} [Fintype S]
  [DecidableEq S] {e : S → Set I}
  (hS : Fintype.card S + (C.cartan.map (Int.cast : ℤ → ℂ)).rank = Fintype.card I)
  (he : LinearIndependent ℂ (rootValues C e))

/-- The simple roots in coordinates. -/
theorem root_apply (j : I) (v : I ⊕ S → ℂ) :
    (minimalRealization C e hS he).root j v =
      ∑ i, v (Sum.inl i) * C.cartan i j + ∑ s, v (Sum.inr s) * (e s).indicator 1 j := by
  simp [minimalRealization, Fintype.linearCombination_apply, rootValues]

/-- A simple root takes the value `1` at those of the vectors `d s` whose set contains its index,
and `0` at the others. -/
theorem root_single (j : I) (s : S) :
    ((minimalRealization C e hS he).root j (Pi.single (Sum.inr s) 1) = 1 ↔ j ∈ e s) ∧
      ((minimalRealization C e hS he).root j (Pi.single (Sum.inr s) 1) = 0 ↔ j ∉ e s) := by
  have : (minimalRealization C e hS he).root j (Pi.single (Sum.inr s) 1) =
      (e s).indicator 1 j := by
    simp [root_apply, Pi.single_apply]
  rw [this]
  by_cases h : j ∈ e s <;> simp [h]

/-- Linearly independent linear forms take arbitrary values at some vector. -/
theorem exists_apply_eq {V : Type*} [AddCommGroup V] [Module ℂ V] {f : I → Dual ℂ V}
    (hf : LinearIndependent ℂ f) (c : I → ℂ) : ∃ v, ∀ j, f j v = c j := by
  have h : LinearMap.range (LinearMap.pi f) = ⊤ := by
    by_contra h
    obtain ⟨g, hg, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    refine hg (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)
    have h0 : ∑ j, g (Pi.single j 1) • f j = 0 := by
      ext v
      have := hle ⟨v, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ g] at this
      have hs : ∀ i : I, (fun j => if i = j then (1 : ℂ) else 0) = Pi.single i 1 := fun i =>
        funext fun j => by simp [Pi.single_apply, eq_comm]
      simpa [hs, mul_comm] using this
    simpa using Fintype.linearIndependent_iff.1 hf _ h0 j
  obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 h c
  exact ⟨v, fun j => congrFun hv j⟩

include hS in
/-- A combination of the basis vectors on which all simple roots vanish does not involve the
vectors `d s`. -/
theorem apply_inr_eq_zero {v : I ⊕ S → ℂ}
    (hv : ∀ j, (minimalRealization C e hS he).root j v = 0) (s : S) : v (Sum.inr s) = 0 := by
  set A := C.cartan.map (Int.cast : ℤ → ℂ) with hA
  set T : (I ⊕ S → ℂ) →ₗ[ℂ] I → ℂ := LinearMap.pi (minimalRealization C e hS he).root with hT
  set L : (I → ℂ) →ₗ[ℂ] I ⊕ S → ℂ :=
    (LinearEquiv.sumArrowLequivProdArrow I S ℂ ℂ).symm.toLinearMap ∘ₗ LinearMap.inl ℂ _ _ with hL
  have hLinj : Function.Injective L :=
    (LinearEquiv.sumArrowLequivProdArrow I S ℂ ℂ).symm.injective.comp LinearMap.inl_injective
  have hle : (LinearMap.ker Aᵀ.mulVecLin).map L ≤ LinearMap.ker T := by
    rintro _ ⟨x, hx, rfl⟩
    have hx : Aᵀ *ᵥ x = 0 := hx
    refine funext fun j => ?_
    have := congrFun hx j
    simpa [hT, hL, root_apply, Matrix.mulVec, dotProduct, hA, mul_comm] using this
  have hTs : Function.Surjective T := fun c => by
    obtain ⟨v, hv⟩ := exists_apply_eq (minimalRealization C e hS he).linearIndependent_root c
    exact ⟨v, funext hv⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have h2 := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  rw [LinearMap.range_eq_top.2 hTs, finrank_top] at h1
  have h3 : finrank ℂ (LinearMap.range Aᵀ.mulVecLin) = A.rank := Matrix.rank_transpose A
  have h4 : (LinearMap.ker Aᵀ.mulVecLin).map L = LinearMap.ker T := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [(Submodule.equivMapOfInjective L hLinj _).symm.finrank_eq]
    simp only [finrank_fintype_fun_eq_card, Fintype.card_sum] at h1 h2
    omega
  have hv' : v ∈ LinearMap.ker T := funext hv
  rw [← h4] at hv'
  obtain ⟨x, -, rfl⟩ := hv'
  simp [hL]

/-- **Uniqueness of the realization**: every realization of the Cartan matrix is isomorphic to the
minimal one, by a linear isomorphism that respects the simple coroots and the simple roots. -/
theorem exists_linearEquiv {V : Type*} [AddCommGroup V] [Module ℂ V] (Rz : Realization C V) :
    ∃ ψ : (I ⊕ S → ℂ) ≃ₗ[ℂ] V,
      (∀ i, ψ ((minimalRealization C e hS he).coroot i) = Rz.coroot i) ∧
        ∀ j v, Rz.root j (ψ v) = (minimalRealization C e hS he).root j v := by
  have hfin : Module.Finite ℂ V := Module.rank_lt_aleph0_iff.1 <|
    (self_le_add_right _ _).trans_lt (Rz.rank_add_rank ▸ Cardinal.natCast_lt_aleph0)
  have hdim : finrank ℂ (I ⊕ S → ℂ) = finrank ℂ V := by
    have h := Rz.rank_add_rank
    rw [← finrank_eq_rank] at h
    have h : finrank ℂ V + (C.cartan.map (Int.cast : ℤ → ℂ)).rank = 2 * Fintype.card I := by
      exact_mod_cast h
    rw [finrank_fintype_fun_eq_card, Fintype.card_sum]
    omega
  choose d hd using fun s => exists_apply_eq Rz.linearIndependent_root ((e s).indicator 1)
  set φ : (I ⊕ S → ℂ) →ₗ[ℂ] V := Fintype.linearCombination ℂ (Sum.elim Rz.coroot d) with hφ
  have hroot : ∀ j v, Rz.root j (φ v) = (minimalRealization C e hS he).root j v := by
    intro j v
    simp [hφ, root_apply, Fintype.linearCombination_apply, Rz.root_coroot, hd]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 := apply_inr_eq_zero hS he (v := v) fun j => by rw [← hroot, hv, map_zero]
    have h1 : ∑ i, v (Sum.inl i) • Rz.coroot i = 0 := by
      simpa [hφ, Fintype.linearCombination_apply, h0] using hv
    have h2 := Fintype.linearIndependent_iff.1 Rz.linearIndependent_coroot _ h1
    funext x
    rcases x with i | s
    exacts [h2 i, h0 s]
  refine ⟨LinearMap.linearEquivOfInjective φ hinj hdim, fun i => ?_, fun j v => ?_⟩
  · simp [minimalRealization, hφ]
  · simpa using hroot j v

/-- An invertible Cartan matrix has full rank and linearly independent columns, so that no further
vectors are needed. -/
theorem hypotheses_of_det_ne_zero (h : C.cartan.det ≠ 0) (e : Empty → Set I) :
    Fintype.card Empty + (C.cartan.map (Int.cast : ℤ → ℂ)).rank = Fintype.card I ∧
      LinearIndependent ℂ (rootValues C e) := by
  have hd : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    have := Int.cast_det (R := ℂ) C.cartan
    rw [← this]
    exact_mod_cast h
  refine ⟨by simpa using Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 hd.isUnit), ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : (C.cartan.map (Int.cast : ℤ → ℂ)) *ᵥ g = 0 := funext fun i => by
    simpa [rootValues, Matrix.mulVec, dotProduct, mul_comm] using congrFun hg (Sum.inl i)
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd h0)

/-- The simple roots map the minimal realization onto the realization on the dual of the root
lattice, `QuantumGroup.CartanDatum.rootRealization`, whose coordinates they are. -/
theorem exists_map_rootRealization {n : ℕ} (C : CartanDatum (Fin n)) (e : S → Set (Fin n))
    (hS : Fintype.card S + (C.cartan.map (Int.cast : ℤ → ℂ)).rank = Fintype.card (Fin n))
    (he : LinearIndependent ℂ (rootValues C e)) :
    ∃ φ : (Fin n ⊕ S → ℂ) →ₗ[ℂ] Fin n → ℂ, Function.Surjective φ ∧
      (∀ i, φ ((minimalRealization C e hS he).coroot i) = (C.rootRealization ℂ).coroot i) ∧
        ∀ j v, (C.rootRealization ℂ).root j (φ v) = (minimalRealization C e hS he).root j v := by
  refine ⟨LinearMap.pi (minimalRealization C e hS he).root, fun c => ?_, fun i => ?_,
    fun _ _ => rfl⟩
  · obtain ⟨v, hv⟩ := exists_apply_eq (minimalRealization C e hS he).linearIndependent_root c
    exact ⟨v, funext hv⟩
  · exact funext fun j => (minimalRealization C e hS he).root_coroot i j

end General

section Affine

/-- The affine Cartan matrix `A₁⁽¹⁾` has rank one, so that one further vector is needed. -/
theorem affine_rank :
    Fintype.card Unit + (CartanDatum.affineA1.cartan.map (Int.cast : ℤ → ℂ)).rank =
      Fintype.card (Fin 2) := by
  have h : CartanDatum.affineA1.cartan.map (Int.cast : ℤ → ℂ) =
      Matrix.vecMulVec ![1, -1] ![2, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [CartanDatum.affineA1, CartanDatum.ofSymm, Matrix.vecMulVec_apply]
  have h1 : (CartanDatum.affineA1.cartan.map (Int.cast : ℤ → ℂ)).rank ≤ 1 :=
    h ▸ Matrix.rank_vecMulVec_le _ _
  have h2 : (CartanDatum.affineA1.cartan.map (Int.cast : ℤ → ℂ)).rank ≠ 0 := by
    intro h0
    have h0 := Submodule.finrank_eq_zero.1 h0
    have h3 := (Submodule.eq_bot_iff _).1 h0 _ ⟨![1, 0], rfl⟩
    have := congrFun h3 0
    simp [CartanDatum.affineA1, CartanDatum.ofSymm, Matrix.mulVec, dotProduct] at this
  simp only [Fintype.card_unit, Fintype.card_fin]
  omega

/-- With `α₀ (d) = 1` and `α₁ (d) = 0` the simple roots of the affine matrix are independent. -/
theorem affine_linearIndependent :
    LinearIndependent ℂ (rootValues CartanDatum.affineA1 fun _ : Unit => {0}) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg (Sum.inr ())
  have h1 := congrFun hg (Sum.inl 0)
  simp [rootValues, CartanDatum.affineA1, CartanDatum.ofSymm] at h0 h1
  intro i
  fin_cases i
  · exact h0
  · simpa [h0] using h1

/-- The simple roots `α₀` and `α₁` of the affine matrix take the values `1` and `0` at the vector
`d`. -/
theorem affine_values
    (hS : Fintype.card Unit + (CartanDatum.affineA1.cartan.map (Int.cast : ℤ → ℂ)).rank =
      Fintype.card (Fin 2))
    (he : LinearIndependent ℂ (rootValues CartanDatum.affineA1 fun _ : Unit => {0})) :
    (minimalRealization _ _ hS he).root 0 (Pi.single (Sum.inr ()) 1) = 1 ∧
      (minimalRealization _ _ hS he).root 1 (Pi.single (Sum.inr ()) 1) = 0 :=
  ⟨((root_single _ _ 0 ()).1).2 rfl, ((root_single _ _ 1 ()).2).2 (by simp)⟩

/-- With the value `0` at both roots the simple roots of the affine matrix are dependent: their sum
vanishes. -/
theorem affine_not_linearIndependent :
    ¬ LinearIndependent ℂ (rootValues CartanDatum.affineA1 fun _ : Unit => ∅) := by
  rw [Fintype.linearIndependent_iff]
  intro h
  refine one_ne_zero (α := ℂ) (h 1 (funext fun x => ?_) 0)
  rcases x with i | s
  · fin_cases i <;> simp [rootValues, CartanDatum.affineA1, CartanDatum.ofSymm]
  · simp [rootValues]

/-- **The affine matrix `A₁⁽¹⁾`**: the minimal realization has dimension three, and the imaginary
root `α₀ + α₁` vanishes on both simple coroots but not on the vector `d`. -/
theorem affine_imaginary_root :
    finrank ℂ (Fin 2 ⊕ Unit → ℂ) = 3 ∧
      (∀ i, ((minimalRealization _ _ affine_rank affine_linearIndependent).root 0 +
        (minimalRealization _ _ affine_rank affine_linearIndependent).root 1)
          ((minimalRealization _ _ affine_rank affine_linearIndependent).coroot i) = 0) ∧
      ((minimalRealization _ _ affine_rank affine_linearIndependent).root 0 +
        (minimalRealization _ _ affine_rank affine_linearIndependent).root 1)
          (Pi.single (Sum.inr ()) 1) = 1 := by
  refine ⟨by simp, fun i => ?_, ?_⟩
  · rw [LinearMap.add_apply, Realization.root_coroot, Realization.root_coroot]
    fin_cases i <;> simp [CartanDatum.affineA1, CartanDatum.ofSymm]
  · rw [LinearMap.add_apply, (affine_values _ _).1, (affine_values _ _).2, add_zero]

end Affine

end Published3.MinimalRealizationSanity
