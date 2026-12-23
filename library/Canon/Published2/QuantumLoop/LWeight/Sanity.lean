import Canon.Lemmas.QuantumAffine.DrinfeldTuple
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules
import Canon.Published2.QuantumLoop.LWeight
import Canon.QuantumGroup.QuantumAffineQCharacter
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# Tests for ℓ-weight spaces and singular vectors

* The library's ℓ-weight spaces are those of the eigenvalues that belong to a monomial.
* A finite-dimensional module with `c^{1/2} = 1` is the direct sum of its ℓ-weight spaces.
* Highest ℓ-weight vectors; the singular vectors of a simple module form a line.
-/

namespace Published2.QuantumLoop.LWeightSanity

open QuantumGroup QuantumGroup.QuantumAffine Module

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- The ℓ-weight space of a monomial is that of its eigenvalues. -/
theorem lWeightSpace_lWeightEigenvalue (m : I × ℂˣ →₀ ℤ) :
    lWeightSpace C q V (lWeightEigenvalue C q m) = QuantumAffine.lWeightSpace C q V m :=
  rfl

/-- A vector is in the ℓ-weight space when one power of all the shifted operators kills it. -/
theorem mem_lWeightSpace {γ : ℤˣ → I → ℕ → ℂ} {v : V} :
    v ∈ lWeightSpace C q V γ ↔ ∃ p : ℕ, ∀ (s : ℤˣ) (i : I) (n : ℕ),
      ((Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * n)) - γ s i n • 1) ^ p) v = 0 := by
  have hmono : Monotone fun p : ℕ => (⨅ (s : ℤˣ) (i : I) (n : ℕ), End.genEigenspace
      (Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * n))) (γ s i n) p : Submodule ℂ V) :=
    fun a b hab => iInf_mono fun s => iInf_mono fun i => iInf_mono fun n =>
      (End.genEigenspace _ _).monotone (Nat.cast_le.2 hab)
  refine (Submodule.mem_iSup_of_directed _ hmono.directed_le).trans ?_
  simp only [Submodule.mem_iInf, End.mem_genEigenspace_nat, LinearMap.mem_ker]

/-- On a finite-dimensional module the ℓ-weight space is the intersection of the generalised
eigenspaces. -/
theorem lWeightSpace_eq_iInf [FiniteDimensional ℂ V] (γ : ℤˣ → I → ℕ → ℂ) :
    lWeightSpace C q V γ = ⨅ x : ℤˣ × I × ℕ, End.maxGenEigenspace
      (Algebra.lsmul ℂ ℂ V (phi C q x.1 x.2.1 ((x.1 : ℤ) * x.2.2))) (γ x.1 x.2.1 x.2.2) := by
  refine le_antisymm (iSup_le fun p => le_iInf fun x => (iInf_le_of_le x.1 (iInf_le_of_le x.2.1
    (iInf_le _ x.2.2))).trans ((End.genEigenspace _ _).monotone le_top))
    (le_iSup_of_le (finrank ℂ V) (le_iInf fun s => le_iInf fun i => le_iInf fun n =>
      (iInf_le _ (s, i, n)).trans (End.genEigenspace_le_genEigenspace_finrank _ _ ⊤)))

/-- **A finite-dimensional module with `c^{1/2} = 1` is the direct sum of its ℓ-weight spaces.** -/
theorem isInternal_lWeightSpace [FiniteDimensional ℂ V] (hc : ∀ v : V, cHalf C q 1 • v = v) :
    iSupIndep (lWeightSpace C q V) ∧ ⨆ γ, lWeightSpace C q V γ = ⊤ := by
  let f : ℤˣ × I × ℕ → End ℂ V := fun x =>
    Algebra.lsmul ℂ ℂ V (phi C q x.1 x.2.1 ((x.1 : ℤ) * x.2.2))
  have hf : ∀ x y, Commute (f x) (f y) := fun x y => commute_lsmul_phi_phi hc _ _ _ _ _ _
  let e : (ℤˣ → I → ℕ → ℂ) ≃ (ℤˣ × I × ℕ → ℂ) :=
    (Equiv.curry _ _ _).symm.trans ((Equiv.curry _ _ _).symm.trans
      ((Equiv.prodAssoc _ _ _).arrowCongr (Equiv.refl ℂ)))
  have he : ∀ γ, lWeightSpace C q V γ = ⨅ x, (f x).maxGenEigenspace (e γ x) :=
    lWeightSpace_eq_iInf
  constructor
  · have h := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f fun x y _ =>
      End.mapsTo_maxGenEigenspace_of_comm (hf y x) _
    exact (show lWeightSpace C q V = _ from funext he) ▸ h.comp e.injective
  · have h := End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f
      (fun x y _ => End.mapsTo_maxGenEigenspace_of_comm (hf y x) _)
      fun x => End.iSup_maxGenEigenspace_eq_top (f x)
    rw [← h, ← e.iSup_comp]
    exact iSup_congr he

/-- A vector is singular when every `x^+_{i,r}` kills it. -/
theorem mem_singularVectors {v : V} :
    v ∈ singularVectors C q V ↔ ∀ (i : I) (r : ℤ), x C q 1 i r • v = 0 := by
  simp [singularVectors]

/-- The highest ℓ-weight vectors are the nonzero singular vectors that are eigenvectors of the
`φ^±_{i,n}` and fixed by `c^{1/2}`. -/
theorem isHighestLWeightVectorOf_iff (Φ : ℤˣ → I → ℤ → ℂ) (v : V) :
    IsHighestLWeightVectorOf C q V Φ v ↔ v ≠ 0 ∧ cHalf C q 1 • v = v ∧
      v ∈ singularVectors C q V ∧ ∀ s i n, phi C q s i n • v = Φ s i n • v := by
  rw [IsHighestLWeightVectorOf, mem_singularVectors]

/-- A highest ℓ-weight vector is in the ℓ-weight space of its ℓ-weight. -/
theorem mem_lWeightSpace_of_isHighestLWeightVectorOf {Φ : ℤˣ → I → ℤ → ℂ} {v : V}
    (hv : IsHighestLWeightVectorOf C q V Φ v) :
    v ∈ lWeightSpace C q V fun s i n => Φ s i ((s : ℤ) * n) :=
  mem_lWeightSpace.2 ⟨1, fun s i n => by
    simp [hv.2.2.2 s i]⟩

/-- **The singular vectors of a finite-dimensional simple module of type 1 form a line**, for finite
type and `q` no root of unity. -/
theorem finrank_singularVectors [Fintype I] [FiniteDimensional ℂ V]
    [IsSimpleModule (QuantumAffine C q) V] (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hV : IsTypeOne C q V) : finrank ℂ (singularVectors C q V) = 1 := by
  have : Nontrivial V := IsSimpleModule.nontrivial (QuantumAffine C q) V
  obtain ⟨μ, v, hv0, -, hx, hphi⟩ := exists_highest_weight_vector hC
    (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)) V hV
  choose z hz using hphi
  refine finrank_eq_one_iff'.2 ⟨⟨v, mem_singularVectors.2 hx⟩, fun h => hv0 (Subtype.ext_iff.1 h),
    fun w => ?_⟩
  obtain ⟨a, ha⟩ := exists_smul_eq_of_singular hC hq hV hv0 hx (mem_singularVectors.1 w.2)
    (p := Sum.elim (fun y => z 1 y.1 y.2) fun y => z (-1) y.1 (-(y.2 : ℤ))) (by
      rintro (⟨i, n⟩ | ⟨i, n⟩) <;> simp [loopAction, phiMode, hz])
  exact ⟨a, Subtype.ext ha.symm⟩

section Evaluation

open QuantumAffineExampleModules

variable (C : CartanDatum (Fin 1)) (q a : ℂˣ) (hv : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) ≠ 0)

/-- In the two-dimensional evaluation module the singular vectors are the multiples of the first
basis vector. -/
theorem mem_singularVectors_eval_iff (w : Fin 2 → ℂ) :
    RepModule.of (evalEnd C q a hv) w ∈ singularVectors C q (RepModule (evalEnd C q a hv)) ↔
      w 1 = 0 := by
  rw [mem_singularVectors]
  refine ⟨fun h => eval_second_eq_zero C q a hv (h 0 0), fun h i r => ?_⟩
  rw [eval_smul_of, EmbeddingLike.map_eq_zero_iff]
  funext j
  fin_cases j <;>
    simp [evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]

/-- The first basis vector has the ℓ-weight of the fundamental module: the expansions of
`(v - v⁻¹ a u) / (1 - a u)`, for `v = q_i`. -/
theorem mem_lWeightSpace_eval : RepModule.of (evalEnd C q a hv) ![1, 0] ∈
    lWeightSpace C q (RepModule (evalEnd C q a hv)) fun s _ n =>
      if n = 0 then ((qPow C q 0 ^ (s : ℤ) : ℂˣ) : ℂ) else
        ((s : ℤ) : ℂ) * ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) *
          ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ n := by
  refine mem_lWeightSpace.2 ⟨1, fun s i n => ?_⟩
  rw [Subsingleton.elim i 0, pow_one, LinearMap.sub_apply, sub_eq_zero]
  exact eval_phi C q a hv s n

end Evaluation

end Published2.QuantumLoop.LWeightSanity
