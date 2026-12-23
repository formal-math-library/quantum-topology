/-
Tests of the weights of comodules over quantum `SL_n`.
-/
import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Published3.QuantumGroup.OqSLWeight
import Canon.QuantumGroup.OqSL.VectorComodule

/-!
# Tests for the weights of comodules over `O_q(SL_n)`

A comodule is the sum of its weight spaces, and the projections are those of this decomposition.
The weights of the vector comodule are the characters that read the diagonal entries, the first of
them is the highest, and a comodule has at most one highest weight.  The centre lies in the torus.
-/

noncomputable section

namespace Published3.OqSLWeightSanity

open Published3.OqSL QuantumGroup
open scoped TensorProduct

universe u

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- The values on the generators. -/
theorem torusRestriction_x (i j : Fin n) :
    torusRestriction q n (QuantumGroup.OqSL.x i j) =
      if i = j then AddMonoidAlgebra.single (entryWeight n i) (1 : k) else 0 :=
  QuantumGroup.OqSL.lift_x _ _ i j

/-- The simple roots are the differences of neighbouring entries. -/
theorem entryWeight_sub (i : Fin (n - 1)) :
    entryWeight n ⟨i, by omega⟩ - entryWeight n ⟨i + 1, by omega⟩ = (slDatum n).simpleRoot i := by
  funext j
  simp only [Pi.sub_apply, entryWeight, CartanDatum.simpleRoot, slDatum, CartanDatum.typeA,
    CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- The value of a linear form at `ε i`. -/
theorem sum_mul_entryWeight {R : Type*} [CommRing R] (f : ℕ → R) (i : Fin n) :
    ∑ j : Fin (n - 1), f j * ((entryWeight n i j : ℤ) : R) =
      (if (i : ℕ) < n - 1 then f i else 0) - if 0 < (i : ℕ) then f (i - 1) else 0 := by
  have h1 : ∑ j : Fin (n - 1), f j * ((entryWeight n i j : ℤ) : R) =
      ∑ j ∈ Finset.range (n - 1), f j * (if j = i then 1 else 0) -
        ∑ j ∈ Finset.range (n - 1), f j * (if j + 1 = i then 1 else 0) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [entryWeight]
      push_cast
      ring
  obtain ⟨i, hi⟩ := i
  rw [h1]
  cases i with
  | zero => simp
  | succ i =>
    have : i < n - 1 := by omega
    simp [this]

/-- The character of the centre in the character `l` of the torus. -/
def centralPart (l : Multiplicative (Fin (n - 1) → ℤ)) : Multiplicative (ZMod n) :=
  Multiplicative.ofAdd (∑ j : Fin (n - 1), (((j : ℕ) : ZMod n) + 1) * ((l.toAdd j : ℤ) : ZMod n))

/-- **The centre lies in the torus**: a character `l` of the torus takes the value
`ζ ^ (∑ j, (j + 1) l j)` at the scalar matrix `ζ`. -/
theorem centerRestriction_eq (a : (QuantumGroup.OqSL k q n).1) :
    centerRestriction q n a = AddMonoidAlgebra.lift k _ (Fin (n - 1) → ℤ)
      { toFun := fun l => MonoidAlgebra.single (centralPart n l) (1 : k)
        map_one' := by simp [centralPart, MonoidAlgebra.one_def]
        map_mul' := fun l l' => by
          simp [centralPart, MonoidAlgebra.single_mul_single, mul_add, Finset.sum_add_distrib] }
      (torusRestriction q n a) := by
  refine congrArg (fun f : (QuantumGroup.OqSL k q n).1 →ₐ[k] MonoidAlgebra k _ => f a)
    (QuantumGroup.OqSL.hom_ext (f := AlgHomClass.toAlgHom (centerRestriction q n))
      (g := (AddMonoidAlgebra.lift k _ (Fin (n - 1) → ℤ) _).comp
        (AlgHomClass.toAlgHom (torusRestriction q n))) fun i j => ?_)
  refine (QuantumGroup.OqSL.centerMap_x q n i j).trans (.trans ?_
    (congrArg (AddMonoidAlgebra.lift k _ (Fin (n - 1) → ℤ) _) (torusRestriction_x q n i j)).symm)
  split_ifs with h
  · rw [AddMonoidAlgebra.lift_single, one_smul]
    refine congrArg (fun z => MonoidAlgebra.single (Multiplicative.ofAdd z) 1) ?_
    refine .trans ?_ (sum_mul_entryWeight n (fun j => (j : ZMod n) + 1) i).symm
    obtain ⟨i, hi⟩ := i
    have h3 : (n : ZMod n) = 0 := ZMod.natCast_self n
    split_ifs with h1 h2 h2
    · rw [Nat.cast_sub h2]
      simp
    · simp [show i = 0 by simpa using h2]
    · have : i = n - 1 := by simp at h1; omega
      rw [Nat.cast_sub h2]
      simp [this, Nat.cast_sub (show 1 ≤ n by omega)]
    · have : n = 1 := by simp at h1 h2; omega
      subst this
      exact Subsingleton.elim _ _
  · simp

variable {q n}

/-- The projection is the action of a coefficient. -/
theorem weightProjection_eq (M : FDComod k (QuantumGroup.OqSL k q n).1) (μ : Fin (n - 1) → ℤ) :
    weightProjection M μ =
      FDComod.act (FDComod.weightFunctional (BialgHom.id k _) μ) (restrictTorus M) :=
  rfl

/-- **The projection has its values in the weight space.** -/
theorem weightProjection_mem (M : FDComod k (QuantumGroup.OqSL k q n).1)
    (μ : Fin (n - 1) → ℤ) (v : M) :
    weightProjection M μ v ∈ weightSpace M μ :=
  FDComod.act_weightFunctional_mem _ (restrictTorus M) μ v

/-- **On a weight space** it is the identity or zero. -/
theorem weightProjection_of_mem (M : FDComod k (QuantumGroup.OqSL k q n).1)
    {μ : Fin (n - 1) → ℤ} {v : M}
    (hv : v ∈ weightSpace M μ) (ν : Fin (n - 1) → ℤ) :
    weightProjection M ν v = if μ = ν then v else 0 :=
  FDComod.act_weightFunctional_eq _ (restrictTorus M) hv ν

open scoped Classical in
/-- A vector is the sum of its projections. -/
theorem exists_sum_act {X : Type*} [AddCommMonoid X] (N : FDComod k (AddMonoidAlgebra k X))
    (v : N) :
    ∃ s : Finset X,
      ∑ μ ∈ s, FDComod.act (FDComod.weightFunctional (BialgHom.id k _) μ) N v = v := by
  obtain ⟨f, hf, hv⟩ := FDComod.exists_finsupp_weight (BialgHom.id k _) N v
  refine ⟨f.support, (Finset.sum_congr rfl fun μ hμ => ?_).trans hv⟩
  rw [← hv, Finsupp.sum, map_sum,
    Finset.sum_congr rfl fun ν _ => FDComod.act_weightFunctional_eq _ N (hf ν) μ,
    Finset.sum_ite_eq' f.support μ, if_pos hμ]

/-- **A comodule is the sum of its weight spaces.** -/
theorem exists_sum_eq (M : FDComod k (QuantumGroup.OqSL k q n).1) (v : M) :
    ∃ s : Finset (Fin (n - 1) → ℤ), ∑ μ ∈ s, weightProjection M μ v = v :=
  exists_sum_act (restrictTorus M) v

/-- A weight is one whose projection is not zero. -/
theorem isWeight_iff (M : FDComod k (QuantumGroup.OqSL k q n).1) (μ : Fin (n - 1) → ℤ) :
    IsWeight M μ ↔ weightProjection M μ ≠ 0 := by
  rw [IsWeight, Ne, Submodule.eq_bot_iff, not_iff_not]
  refine ⟨fun h => LinearMap.ext fun v => h _ (weightProjection_mem M μ v), fun h v hv => ?_⟩
  have h1 := weightProjection_of_mem M hv μ
  rw [h, if_pos rfl] at h1
  exact h1.symm

/-- The weight vectors of a representation of a torus. -/
theorem mem_weightSpace_id {X : Type*} [AddCommMonoid X] (N : FDComod k (AddMonoidAlgebra k X))
    (μ : X)
    (v : N) : v ∈ FDComod.weightSpace (BialgHom.id k _) N μ ↔
      N.coact v = v ⊗ₜ[k] AddMonoidAlgebra.single μ 1 := by
  have h : ∀ t : N ⊗[k] AddMonoidAlgebra k X,
      (BialgHom.id k (AddMonoidAlgebra k X)).toCoalgHom.toLinearMap.lTensor N t = t :=
    fun t => LinearMap.congr_fun (LinearMap.lTensor_id N _) t
  rw [FDComod.mem_weightSpace, h]

/-- **A vector of weight `μ`** is one on which the torus acts through `μ`. -/
theorem mem_weightSpace (M : FDComod k (QuantumGroup.OqSL k q n).1) {μ : Fin (n - 1) → ℤ} {v : M} :
    v ∈ weightSpace M μ ↔ (torusRestriction q n).toCoalgHom.toLinearMap.lTensor M (M.coact v) =
      v ⊗ₜ[k] AddMonoidAlgebra.single μ 1 :=
  mem_weightSpace_id (restrictTorus M) μ v

/-- The basis vectors of the vector comodule are weight vectors. -/
theorem single_mem (i : Fin n) :
    (Pi.single i 1 : Fin n → k) ∈ weightSpace (QuantumGroup.OqSL.vectorComodule q n)
      (entryWeight n i) := by
  refine (mem_weightSpace (QuantumGroup.OqSL.vectorComodule q n)).2 ?_
  rw [QuantumGroup.OqSL.vectorComodule_coact, QuantumGroup.OqSL.vectorCoact_single, map_sum]
  refine (Finset.sum_congr rfl fun j _ => (LinearMap.lTensor_tmul _ _ _ _).trans
    (congrArg _ (torusRestriction_x q n j i))).trans ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj, TensorProduct.tmul_zero])
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]

/-- **The weights of the vector comodule** are the characters reading the entries. -/
theorem isWeight_vector (μ : Fin (n - 1) → ℤ) :
    IsWeight (QuantumGroup.OqSL.vectorComodule q n) μ ↔ ∃ i, entryWeight n i = μ := by
  rw [isWeight_iff]
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! h'
    refine h ((Pi.basisFun k (Fin n)).ext fun i => ?_)
    rw [Pi.basisFun_apply]
    exact (weightProjection_of_mem _ (single_mem i) μ).trans (if_neg (h' i))
  · rintro ⟨i, rfl⟩ h
    have h1 := weightProjection_of_mem _ (single_mem (q := q) i) (entryWeight n i)
    rw [h, if_pos rfl] at h1
    have h2 : (1 : k) = 0 := (Pi.single_eq_same (M := fun _ : Fin n => k) i 1).symm.trans
      (congrFun h1.symm i)
    exact one_ne_zero h2

/-- **The highest weight of the vector comodule** is the first of them. -/
theorem hasHighestWeight_vector (n : ℕ) (q : kˣ) :
    HasHighestWeight (QuantumGroup.OqSL.vectorComodule q (n + 1)) (entryWeight (n + 1) 0) := by
  refine ⟨(isWeight_vector _).2 ⟨0, rfl⟩, fun μ hμ => ?_⟩
  obtain ⟨⟨i, hi⟩, rfl⟩ := (isWeight_vector _).1 hμ
  induction i with
  | zero => simp
  | succ i h =>
    have h1 := AddSubmonoid.add_mem _ (h (by omega) ((isWeight_vector _).2 ⟨_, rfl⟩))
      (AddSubmonoid.subset_closure ⟨⟨i, by omega⟩, rfl⟩)
    rwa [← entryWeight_sub, sub_add_sub_cancel] at h1

/-- Twice the pairing of a weight with the half-sum of the positive coroots. -/
def height (n : ℕ) (l : Fin (n - 1) → ℤ) : ℤ :=
  ∑ j : Fin (n - 1), ((j : ℤ) + 1) * (n - 1 - j) * l j

theorem height_simpleRoot (i : Fin (n - 1)) : height n ((slDatum n).simpleRoot i) = 2 := by
  have h : ∀ i : Fin n, height n (entryWeight n i) = n - 1 - 2 * i := fun i => by
    refine (sum_mul_entryWeight n (fun j => ((j : ℤ) + 1) * (n - 1 - j)) i).trans ?_
    obtain ⟨i, hi⟩ := i
    split_ifs with h1 h2 h2
    · rw [Nat.cast_sub h2]
      push_cast
      ring
    · simp [show i = 0 by simpa using h2]
    · have : (n : ℤ) = i + 1 := by simp at h1; omega
      rw [Nat.cast_sub h2, this]
      push_cast
      ring
    · have : n = 1 ∧ i = 0 := by simp at h1 h2; omega
      simp [this]
  have hsub : ∀ x y, height n (x - y) = height n x - height n y := fun x y => by
    simp only [height, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [← entryWeight_sub, hsub, h, h]
  push_cast
  ring

/-- **A comodule has at most one highest weight.** -/
theorem hasHighestWeight_unique {M : FDComod k (QuantumGroup.OqSL k q n).1} {l l' : Fin (n - 1) → ℤ}
    (h : HasHighestWeight M l) (h' : HasHighestWeight M l') : l = l' := by
  have key : ∀ x ∈ AddSubmonoid.closure (Set.range (slDatum n).simpleRoot),
      x = 0 ∨ 0 < height n x := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Or.inr (by rw [height_simpleRoot]; exact two_pos)
    | zero => exact Or.inl rfl
    | add x y _ _ hx hy =>
      have hadd : height n (x + y) = height n x + height n y := by
        simp only [height, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · simp
      · simpa using Or.inr hy
      · simpa using Or.inr hx
      · exact Or.inr (by rw [hadd]; exact add_pos hx hy)
  have hneg : height n (l' - l) = -height n (l - l') := by
    simp only [height, Pi.sub_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rcases key _ (h.2 l' h'.1) with h1 | h1
  · exact sub_eq_zero.1 h1
  · rcases key _ (h'.2 l h.1) with h2 | h2
    · exact (sub_eq_zero.1 h2).symm
    · rw [hneg] at h2
      omega

/-- The entries of the diagonal matrices for `n = 3`. -/
theorem entryWeight_three : entryWeight 3 0 = ![1, 0] ∧ entryWeight 3 1 = ![-1, 1] ∧
    entryWeight 3 2 = ![0, -1] := by
  decide

/-- A value of the restriction to the torus. -/
theorem torusRestriction_value :
    torusRestriction (1 : ℚˣ) 3 (QuantumGroup.OqSL.x 0 0) = AddMonoidAlgebra.single ![1, 0] 1 := by
  rw [torusRestriction_x, if_pos rfl, entryWeight_three.1]

/-- A value of the restriction to the centre. -/
theorem centerRestriction_value : centerRestriction (1 : ℚˣ) 3 (QuantumGroup.OqSL.x 0 0) =
    MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 :=
  QuantumGroup.OqSL.centerMap_x 1 3 0 0

/-- The first basis vector has the weight `ω 0`. -/
theorem weightProjection_value :
    weightProjection (QuantumGroup.OqSL.vectorComodule (1 : ℚˣ) 3) ![1, 0] (Pi.single 0 1) =
      Pi.single 0 1 :=
  (weightProjection_of_mem _ (single_mem 0) _).trans (if_pos entryWeight_three.1)

/-- The highest weight of the vector comodule is the first fundamental weight. -/
theorem hasHighestWeight_value :
    HasHighestWeight (QuantumGroup.OqSL.vectorComodule (1 : ℚˣ) 3) ![1, 0] :=
  entryWeight_three.1 ▸ hasHighestWeight_vector 2 1

/-- Zero is no weight of the vector comodule. -/
theorem not_isWeight_zero : ¬ IsWeight (QuantumGroup.OqSL.vectorComodule (1 : ℚˣ) 3) ![0, 0] := by
  rw [isWeight_vector]
  decide

end Published3.OqSLWeightSanity

end
