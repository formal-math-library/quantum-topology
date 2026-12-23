import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.LowDegree
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.LowestWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.SkewStable
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Separation of the Borel subalgebras by finite-dimensional modules

For `q` not a root of unity an element of the subalgebra of the `F i` and the `K γ` that kills the
highest weight vectors of all finite-dimensional simple modules vanishes: its components in a fixed
degree give a linear relation between distinct characters of the weights. By the exchange of the
`E i` and the `F i` the same holds for the `E i` and lowest weight vectors, and the tensor product
of the two subalgebras is separated by the tensor products of these vectors.

## Main statements

* `Canon.QuantumGroup.eq_zero_of_mem_borelNeg`, `Canon.QuantumGroup.eq_zero_of_mem_borelPos`
* `Canon.QuantumGroup.eq_zero_of_mem_borelSquare`
-/

noncomputable section

open Finsupp TensorProduct

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} (D : CartanDatum I) {k : Type*} [Field k] (q : kˣ)

/-- The subalgebra of the `F i` and the `K γ`. -/
def borelNeg : Subalgebra k (QuantumGroup D.rootLattice q) :=
  Algebra.adjoin k (Set.range F ∪ Set.range K)

/-- The subalgebra of the `E i` and the `K γ`. -/
def borelPos : Subalgebra k (QuantumGroup D.rootLattice q) :=
  Algebra.adjoin k (Set.range E ∪ Set.range K)

/-- The image of the tensor product of the subalgebra of the `E i`, `K γ` with that of the `F i`,
`K γ` in the tensor square. -/
def borelSquare : Submodule k (QuantumGroup D.rootLattice q ⊗[k] QuantumGroup D.rootLattice q) :=
  LinearMap.range (TensorProduct.map (borelPos D q).val.toLinearMap (borelNeg D q).val.toLinearMap)

variable {D q}

/-- An element of the form `negHom y` lies in the subalgebra of the `F i` and the `K γ`. -/
lemma negHom_mem_borelNeg (y : Pos D q) : negHom D q y ∈ borelNeg D q := by
  induction y using Pos.induction with
  | algebraMap c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  | theta i => rw [negHom_theta]; exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- An element of the form `posHom y` lies in the subalgebra of the `E i` and the `K γ`. -/
lemma posHom_mem_borelPos (y : Pos D q) : posHom D q y ∈ borelPos D q := by
  induction y using Pos.induction with
  | algebraMap c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  | theta i => rw [posHom_theta]; exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- Every element of the subalgebra of the `F i` and the `K γ` is a sum of products `y K γ`. -/
lemma exists_sum_of_mem_borelNeg {x : QuantumGroup D.rootLattice q} (hx : x ∈ borelNeg D q) :
    ∃ f : (I →₀ ℤ) →₀ Pos D q, (f.sum fun γ y => negHom D q y * K γ) = x := by
  let Φ : ((I →₀ ℤ) →₀ Pos D q) →ₗ[k] QuantumGroup D.rootLattice q :=
    Finsupp.lsum k fun γ => (LinearMap.mulRight k (K γ)).comp (negHom D q).toLinearMap
  have hΦ : ∀ f, Φ f = f.sum fun γ y => negHom D q y * K γ := fun f => rfl
  have hsingle : ∀ γ y, negHom D q y * K γ ∈ LinearMap.range Φ := fun γ y =>
    ⟨single γ y, by rw [hΦ, sum_single_index (by simp)]⟩
  suffices h : x ∈ LinearMap.range Φ by
    obtain ⟨f, hf⟩ := h
    exact ⟨f, (hΦ f).symm.trans hf⟩
  induction hx using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with ⟨i, rfl⟩ | ⟨γ, rfl⟩
    · simpa using hsingle 0 (theta D q i)
    · simpa using hsingle γ 1
  | algebraMap c => simpa [K_zero] using hsingle 0 (algebraMap k _ c)
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb =>
    obtain ⟨f, rfl⟩ := ha
    obtain ⟨g, rfl⟩ := hb
    rw [hΦ, hΦ, Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]
    refine sum_mem fun γ _ => sum_mem fun δ _ => ?_
    rw [mul_assoc, ← mul_assoc (K γ), K_mul_negHom, mul_assoc, K_mul_K, ← mul_assoc, ← map_mul]
    exact hsingle _ _

/-- The character `n ↦ q ^ (n, γ)` of the non-negative weights. -/
def weightCharacter (γ : I →₀ ℤ) : Multiplicative (I → ℕ) →* k where
  toFun n := ((q ^ D.weightPairing (fun i => (n.toAdd i : ℤ)) γ : kˣ) : k)
  map_one' := by
    rw [show (fun i => (((1 : Multiplicative (I → ℕ)).toAdd i : ℕ) : ℤ)) = 0 by funext i; simp,
      CartanDatum.weightPairing]
    simp [linearCombination_apply]
  map_mul' n n' := by
    rw [← Units.val_mul, ← zpow_add, ← D.weightPairing_add_left]
    congr 3

/-- For `q` not a root of unity distinct elements of the root lattice give distinct characters. -/
lemma weightCharacter_injective (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    Function.Injective (weightCharacter (D := D) (q := q)) := by
  classical
  intro γ γ' h
  have hzpow : ∀ a : ℤ, q ^ a = 1 → a = 0 := fun a ha => by
    by_contra h0
    rcases Int.natAbs_eq a with e | e <;> rw [e] at ha
    · exact hq _ (Int.natAbs_pos.2 h0) (by simpa using ha)
    · exact hq _ (Int.natAbs_pos.2 h0) (by simpa using ha)
  have hwp : ∀ (i : I) (δ : I →₀ ℤ),
      D.weightPairing (fun j => ((Pi.single i (1 : ℕ) : I → ℕ) j : ℤ)) δ =
        δ i * (D.d i : ℤ) := by
    intro i δ
    induction δ using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, add_mul]
    | single j n =>
      rw [D.weightPairing_single]
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [Pi.single_eq_of_ne hji, single_eq_of_ne' hji]
  ext i
  have e := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i 1))
  simp only [weightCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, hwp] at e
  have e' := hzpow (γ i * (D.d i : ℤ) - γ' i * (D.d i : ℤ))
    (by rw [zpow_sub, Units.ext e, mul_inv_cancel])
  exact mul_right_cancel₀ (Int.natCast_ne_zero.2 (D.d_pos i).ne') (sub_eq_zero.1 e')

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)

include hq hD

/-- An element of the subalgebra of the `F i` and the `K γ` that kills the highest weight vector
of every finite-dimensional simple module is zero. -/
theorem eq_zero_of_mem_borelNeg {x : QuantumGroup D.rootLattice q} (hx : x ∈ borelNeg D q)
    (h : ∀ l : I → ℤ, D.weightLattice.IsDominant l →
      x • (singularSubmodule D q l).mkQ (Verma.mk D q l 1) = 0) : x = 0 := by
  classical
  obtain ⟨f, rfl⟩ := exists_sum_of_mem_borelNeg hx
  have hcoef : ∀ γ η, Pos.degreeProj D q η (f γ) = 0 := by
    intro γ η
    by_cases hγ : γ ∈ f.support
    swap
    · rw [notMem_support_iff.1 hγ, map_zero]
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
    let l₀ : I → ℤ := fun i => max (η i) 0
    have hrel : ∑ δ ∈ f.support, (φ (Pos.degreeProj D q η (f δ)) *
        ((q ^ D.weightPairing l₀ δ : kˣ) : k)) • ⇑(weightCharacter (D := D) (q := q) δ) = 0 := by
      funext n
      let l : I → ℤ := l₀ + fun i => (n.toAdd i : ℤ)
      have hl0 : ∀ i, η i ≤ l i := fun i => le_add_of_le_of_nonneg (le_max_left _ _) (by simp)
      have hl : D.weightLattice.IsDominant l := fun i =>
        add_nonneg (le_max_right _ _) (by simp)
      have := finiteDimensional_dominantModule hl hq hD
      have := isSimpleModule_dominantModule hl hq hD
      obtain ⟨hg, hgE, -⟩ := generator_spec (D := D) (q := q) (l := l)
      have hv : IsHighestWeightVector D q (DominantModule D q l) l
          ((singularSubmodule D q l).mkQ (Verma.mk D q l 1)) :=
        ⟨generator_ne_zero hl hq, hg, hgE⟩
      have e := h l hl
      simp only [Finsupp.sum, Finset.sum_smul, mul_smul, K_smul_of_mem_weightSpace hg,
        smul_algebra_smul] at e
      have e2 : negHom D q (∑ δ ∈ f.support, ((q ^ D.weightPairing l δ : kˣ) : k) • f δ) •
          (singularSubmodule D q l).mkQ (Verma.mk D q l 1) = 0 := by
        simpa [Finset.sum_smul, smul_assoc] using e
      have e3 := congrArg φ (degreeProj_eq_zero_of_negHom_smul_eq_zero hq hD hv e2 hl0)
      simp only [map_sum, map_smul, map_zero, smul_eq_mul] at e3
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine (Finset.sum_congr rfl fun δ _ => ?_).trans e3
      simp only [weightCharacter, MonoidHom.coe_mk, OneHom.coe_mk, l,
        D.weightPairing_add_left, zpow_add, Units.val_mul]
      ring
    have := linearIndependent_iff'.1 ((linearIndependent_monoidHom _ k).comp _
      (weightCharacter_injective (D := D) hq)) f.support _ hrel γ hγ
    exact (mul_eq_zero.1 this).resolve_right (Units.ne_zero _)
  refine Finset.sum_eq_zero fun γ _ => ?_
  obtain ⟨T, hT⟩ := Pos.exists_sum_degreeProj (f γ)
  dsimp only
  rw [← hT, Finset.sum_eq_zero fun η _ => hcoef γ η, map_zero, zero_mul]

/-- An element of the subalgebra of the `E i` and the `K γ` that kills the lowest weight vector of
every finite-dimensional simple module is zero. -/
theorem eq_zero_of_mem_borelPos {x : QuantumGroup D.rootLattice q} (hx : x ∈ borelPos D q)
    (h : ∀ l : I → ℤ, D.weightLattice.IsDominant l →
      x • Flipped.mk D q _ ((singularSubmodule D q l).mkQ (Verma.mk D q l 1)) = 0) : x = 0 := by
  have hmem : flipHom D.rootLattice q x ∈ borelNeg D q := by
    have : x ∈ (borelNeg D q).comap (flipHom D.rootLattice q) := by
      refine Algebra.adjoin_le ?_ hx
      rintro u (⟨i, rfl⟩ | ⟨γ, rfl⟩)
      · simp only [SetLike.mem_coe, Subalgebra.mem_comap, flipHom_E]
        exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
      · simp only [SetLike.mem_coe, Subalgebra.mem_comap, flipHom_K]
        exact Algebra.subset_adjoin (Or.inr ⟨-γ, rfl⟩)
    simpa using this
  have h0 : flipHom D.rootLattice q x = 0 := eq_zero_of_mem_borelNeg hq hD hmem fun l hl => by
    have := h l hl
    rwa [Flipped.smul_mk, LinearEquiv.map_eq_zero_iff] at this
  rw [← flipHom_flipHom (R := D.rootLattice) (q := q) x, h0, map_zero]

/-- An element of the product of the two subalgebras that kills every tensor product of a vector of
a lowest weight module and a vector of a highest weight module is zero. -/
theorem eq_zero_of_mem_borelSquare
    {z : QuantumGroup D.rootLattice q ⊗[k] QuantumGroup D.rootLattice q}
    (hz : z ∈ borelSquare D q)
    (h : ∀ l l' : I → ℤ, D.weightLattice.IsDominant l → D.weightLattice.IsDominant l' →
      ∀ (v : Flipped D q (DominantModule D q l)) (w : DominantModule D q l'),
        TensorProduct.map (LinearMap.toSpanSingleton (QuantumGroup D.rootLattice q) _ v
            |>.restrictScalars k)
          (LinearMap.toSpanSingleton (QuantumGroup D.rootLattice q) _ w |>.restrictScalars k)
          z = 0) : z = 0 := by
  classical
  obtain ⟨u, rfl⟩ := hz
  let b := Module.Free.chooseBasis k (borelNeg D q)
  obtain ⟨a, rfl⟩ := TensorProduct.eq_repr_basis_right b u
  suffices ha : a = 0 by simp [ha]
  ext1 t
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun f => ?_
  -- the combination of the basis with the values of `f` kills every highest weight vector
  have hy : (a.sum fun t x => f x • b t : borelNeg D q) = 0 := by
    refine Subtype.ext (eq_zero_of_mem_borelNeg hq hD (SetLike.coe_mem _) fun l' hl' => ?_)
    set w := (singularSubmodule D q l').mkQ (Verma.mk D q l' 1)
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_
    have hx : (a.sum fun t x => ψ ((b t : QuantumGroup D.rootLattice q) • w) • x :
        borelPos D q) = 0 := by
      refine Subtype.ext (eq_zero_of_mem_borelPos hq hD (SetLike.coe_mem _) fun l hl => ?_)
      set v := Flipped.mk D q _ ((singularSubmodule D q l).mkQ (Verma.mk D q l 1))
      have e := congrArg (fun z => TensorProduct.rid k _ (ψ.lTensor _ z)) (h l l' hl hl' v w)
      simpa [Finsupp.sum, map_sum, Finset.sum_smul, smul_assoc] using e
    have e := congrArg f hx
    simp only [Finsupp.sum, map_sum, map_smul, map_zero, smul_eq_mul] at e
    simp only [Finsupp.sum, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_smul,
      smul_assoc, map_sum, map_smul, smul_eq_mul]
    exact (Finset.sum_congr rfl fun t _ => mul_comm _ _).trans e
  have := congrArg (fun y => b.repr y t) hy
  rcases eq_or_ne (a t) 0 with ht | ht
  · simp [ht]
  · simpa [Finsupp.sum, map_sum, b.repr_self, Finsupp.single_apply, ht] using this

end Canon.QuantumGroup

end
