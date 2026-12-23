import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.LatticeWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix.Unique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.LatticeBraiding

/-!
# Sums of lattice representations over Laurent series

The sum of lattice representations evaluates over Laurent series to the sum of their
representations of the quantum group. On the sum of the representations of dominant weights the
root vectors of a reduced word send every highest weight vector to zero.

## Main definitions

* `Canon.FormalQuantumGroup.sumRep`: the sum of the representations over Laurent series.
* `Canon.FormalQuantumGroup.IsSimpleLattice`: the representation of a dominant weight.

## Main results

* `Canon.FormalQuantumGroup.evaluates_sum`
* `Canon.FormalQuantumGroup.sumRep_rootVectorE_mulVec`, `vecMul_sumRep_rootVectorF`.
-/

noncomputable section

open Matrix PowerSeries

namespace Canon.FormalQuantumGroup

/-- Block diagonal matrices as an algebra map. -/
def blockHom (R : Type*) [CommRing R] {J : Type*} [Fintype J] [DecidableEq J] (size : J → ℕ) :
    (∀ j, Matrix (Fin (size j)) (Fin (size j)) R) →ₐ[R]
      Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) R where
  __ := Matrix.blockDiagonal'RingHom (fun j => Fin (size j)) R
  commutes' r := by
    refine Matrix.ext fun x y => ?_
    rcases x with ⟨j, a⟩
    rcases y with ⟨l, b⟩
    show Matrix.blockDiagonal'
      (algebraMap R (∀ j, Matrix (Fin (size j)) (Fin (size j)) R) r) ⟨j, a⟩ ⟨l, b⟩ = _
    rcases eq_or_ne j l with rfl | hj
    · rw [Matrix.blockDiagonal'_apply_eq]
      simp [Pi.algebraMap_apply, Matrix.algebraMap_matrix_apply]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj]
      simp [Matrix.algebraMap_matrix_apply, hj]

@[simp] lemma blockHom_apply {R : Type*} [CommRing R] {J : Type*} [Fintype J] [DecidableEq J]
    {size : J → ℕ} (M : ∀ j, Matrix (Fin (size j)) (Fin (size j)) R) :
    blockHom R size M = Matrix.blockDiagonal' M := rfl

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ}
  {J : Type*} [Fintype J] [DecidableEq J] {size : J → ℕ}
  (Λ : ∀ j, LatticeRep D (1 : k) d (size j))

/-- The weight of a basis vector of the sum. -/
abbrev sumWeight (x : Σ j, Fin (size j)) : I → ℤ := (Λ x.1).weight x.2

/-- The sum of the representations over Laurent series. -/
def sumRep : QuantumGroup D.rootLattice (laurentParam (1 : k)) →ₐ[LaurentSeries k]
    Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) (LaurentSeries k) :=
  (blockHom (LaurentSeries k) size).comp (AlgHom.pi fun j => (Λ j).rep)

lemma sumRep_apply (x : QuantumGroup D.rootLattice (laurentParam (1 : k))) :
    sumRep Λ x = Matrix.blockDiagonal' fun j => (Λ j).rep x := rfl

lemma sumRep_K (γ : I →₀ ℤ) :
    sumRep Λ (QuantumGroup.K γ) = Matrix.diagonal fun x =>
      ((laurentParam (1 : k) ^ D.weightPairing (sumWeight Λ x) γ : (LaurentSeries k)ˣ) :
        LaurentSeries k) := by
  rw [sumRep_apply, show (fun j => (Λ j).rep (QuantumGroup.K γ)) = _ from
    funext fun j => (Λ j).rep_K γ, Matrix.blockDiagonal'_diagonal]

/-- The sum of the actions on a symbol. -/
lemma coeff_sumAction (u : Free I k) (m : ℕ) :
    coeff m (sumAction Λ u) = Matrix.blockDiagonal' fun j => coeff m ((Λ j).action u) := by
  let P : Free I k →ₐ[k] PowerSeries (∀ j, Matrix (Fin (size j)) (Fin (size j)) k) :=
    FreeAlgebra.lift k fun x => PowerSeries.mk fun m j =>
      coeff m ((Λ j).action (FreeAlgebra.ι k x))
  have h₁ : sumAction Λ = (PowerSeries.mapAlgHom (blockHom k size)).comp P :=
    FreeAlgebra.hom_ext (funext fun x => PowerSeries.ext fun m => by
      simp [sumAction, P, PowerSeries.mapAlgHom_apply])
  have h₂ : ∀ j, (PowerSeries.mapAlgHom (Pi.evalAlgHom k
      (fun j => Matrix (Fin (size j)) (Fin (size j)) k) j)).comp P = (Λ j).action := fun j =>
    FreeAlgebra.hom_ext (funext fun x => PowerSeries.ext fun m => by
      simp [P, PowerSeries.mapAlgHom_apply])
  rw [h₁, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, coeff_map, RingHom.coe_coe,
    blockHom_apply]
  refine congrArg _ (funext fun j => ?_)
  rw [← h₂ j]
  simp [PowerSeries.mapAlgHom_apply]

/-- The sum of the actions, extended to series. -/
lemma coeff_extend_sumAction (u : PowerSeries (Free I k)) (m : ℕ) :
    coeff m (HAdic.extend (sumAction Λ) u) =
      Matrix.blockDiagonal' fun j => coeff m (HAdic.extend (Λ j).action u) := by
  simp only [HAdic.coeff_extend, coeff_sumAction]
  rw [← blockHom_apply (R := k)]
  simp only [← blockHom_apply (R := k), ← map_sum]
  refine congrArg _ (funext fun j => ?_)
  simp [Finset.sum_apply]

/-- The sum of the actions kills the relators. -/
lemma extend_sumAction_rel {r : PowerSeries (Free I k)} (hr : Rel d D.a r) :
    HAdic.extend (sumAction Λ) r = 0 := PowerSeries.ext fun m => by
  rw [coeff_extend_sumAction, map_zero, show (fun j => coeff m (HAdic.extend (Λ j).action r)) = 0
    from funext fun j => by simp [(Λ j).rel r hr], Matrix.blockDiagonal'_zero]

/-- The Laurent series of the sum of the actions. -/
lemma laurentMatrix_extend_sumAction (u : PowerSeries (Free I k)) :
    laurentMatrix k (Σ j, Fin (size j)) (HAdic.extend (sumAction Λ) u) =
      Matrix.blockDiagonal' fun j => laurentMatrix k _ (HAdic.extend (Λ j).action u) := by
  refine Matrix.ext fun x y => ?_
  obtain ⟨j, a⟩ := x
  obtain ⟨l, b⟩ := y
  rw [laurentMatrix_apply]
  rcases eq_or_ne j l with rfl | hj
  · rw [Matrix.blockDiagonal'_apply_eq, laurentMatrix_apply]
    exact congrArg _ (PowerSeries.ext fun m => by
      simp [coeff_extend_sumAction, Matrix.blockDiagonal'_apply_eq])
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj, ← map_zero (HahnSeries.ofPowerSeries ℤ k)]
    exact congrArg _ (PowerSeries.ext fun m => by
      simp [coeff_extend_sumAction, Matrix.blockDiagonal'_apply_ne _ _ _ hj])

variable (hd : ∀ i, (d i : k) = D.d i)

include hd in
/-- The sum of the actions evaluates to the sum of the representations. -/
lemma evaluates_sum :
    Evaluates D d (laurentParam (1 : k)) (algebraMap (PowerSeries k) (LaurentSeries k))
      (laurentMatrix k (Σ j, Fin (size j))) (sumAction Λ) (sumRep Λ)
      fun i => Matrix.diagonal fun x => (sumWeight Λ x i : k) where
  map_scalar := laurentMatrix_scalarSeries_mul
  map_q i := congrArg Units.val (map_q_eq_laurentParam_pow (by rw [hd, one_mul]))
  symm i j := by
    have h := congrArg (fun z : ℤ => (z : k)) (D.symmetrizable i j)
    push_cast at h
    rw [half, half, hd, hd]
    linear_combination (algebraMap ℚ k (1 / 2)) * h
  action_H i := PowerSeries.ext fun m => by
    rw [coeff_sumAction]
    simp only [(Λ _).action_H, coeff_C]
    split_ifs
    · exact Matrix.blockDiagonal'_diagonal _
    · exact Matrix.blockDiagonal'_zero
  commute_H i j := by simp [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, mul_comm]
  map_E i := by
    rw [← HAdic.extend_apply_C (sumAction Λ), laurentMatrix_extend_sumAction, sumRep_apply]
    simp only [HAdic.extend_apply_C, (Λ _).rep_E]
  map_F i := by
    rw [← HAdic.extend_apply_C (sumAction Λ), laurentMatrix_extend_sumAction, sumRep_apply]
    simp only [HAdic.extend_apply_C, (Λ _).rep_F]
  map_Ki i := by
    rw [show half d i • Matrix.diagonal (fun x => (sumWeight Λ x i : k)) =
        Matrix.diagonal (fun x => (sumWeight Λ x i : k) * half d i) by
      rw [← Matrix.diagonal_smul]
      congr 1
      funext a
      simp [mul_comm],
      laurentMatrix_expSeries_diagonal, QuantumGroup.Ki_eq, sumRep_K]
    refine congrArg Matrix.diagonal (funext fun a => ?_)
    rw [QuantumGroup.formalExp_intCast_mul, show D.rootLattice.root i = Finsupp.single i 1 from rfl,
      D.weightPairing_single, one_mul, _root_.zpow_mul, zpow_natCast,
      ← map_q_eq_laurentParam_pow (c := (1 : k)) (by rw [hd, one_mul]), ← map_zpow]
    rfl

open QuantumGroup in
/-- The lattice representation of the dominant weight `l`, its highest weight vector the basis
vector `top`. -/
def IsSimpleLattice {n : ℕ} (Λ' : LatticeRep D (1 : k) d n) (l : I → ℤ) (top : Fin n) : Prop :=
  ∃ e : DominantModule D (laurentParam (1 : k)) l ≃ₗ[LaurentSeries k] Fin n → LaurentSeries k,
    (∀ (x : QuantumGroup D.rootLattice (laurentParam (1 : k))) v,
      e (x • v) = Λ'.rep x *ᵥ e v) ∧
    e ((singularSubmodule D (laurentParam (1 : k)) l).mkQ
      (Verma.mk D (laurentParam (1 : k)) l 1)) = Pi.single top 1

variable {l : I → ℤ} {n : ℕ} {Λ' : LatticeRep D (1 : k) d n} {top : Fin n}

open QuantumGroup RootDatum.TriangularModel

/-- `E i` kills the highest weight vector. -/
lemma IsSimpleLattice.rep_E_mulVec (h : IsSimpleLattice Λ' l top) (i : I) :
    Λ'.rep (QuantumGroup.E i) *ᵥ Pi.single top 1 = 0 := by
  obtain ⟨e, he, htop⟩ := h
  rw [← htop, ← he, (generator_spec (D := D) (q := laurentParam (1 : k)) (l := l)).2.1, map_zero]

/-- The highest weight vector has weight `l`, and every weight lies below it. -/
lemma IsSimpleLattice.weight_spec (h : IsSimpleLattice Λ' l top) (hD : D.IsFiniteType)
    (hl : D.weightLattice.IsDominant l) :
    Λ'.weight top = l ∧ ∀ a, ∃ η, 0 ≤ η ∧ Λ'.weight a = l - D.weightLattice.rootHom η := by
  obtain ⟨e, he, htop⟩ := h
  refine ⟨?_, fun a => Λ'.exists_weight_eq_sub e he hD one_ne_zero hl a⟩
  have hq := laurentParam_pow_ne_one (one_ne_zero (α := k))
  have hv := (generator_spec (D := D) (q := laurentParam (1 : k)) (l := l)).1
  have hne := generator_ne_zero (D := D) (q := laurentParam (1 : k)) hl hq
  have hb := Λ'.basis_mem_weightSpace e he top
  simp only [Module.Basis.coe_ofEquivFun] at hb
  rw [← htop, e.symm_apply_apply] at hb
  by_contra hn
  exact hne (Submodule.disjoint_def.1 ((iSupIndep_weightSpace hq).pairwiseDisjoint hn) _ hb hv)

/-- No `F i` reaches the highest weight. -/
lemma IsSimpleLattice.vecMul_rep_F (h : IsSimpleLattice Λ' l top) (hD : D.IsFiniteType)
    (hl : D.weightLattice.IsDominant l) (i : I) :
    Pi.single top 1 ᵥ* Λ'.rep (QuantumGroup.F i) = 0 := by
  refine funext fun b => ?_
  rw [Matrix.single_vecMul, one_smul, Pi.zero_apply]
  refine (LatticeRep.rep_E_eq_zero_of_ne Λ'.rep Λ'.weight Λ'.rep_K one_ne_zero i).2 fun e => ?_
  obtain ⟨ht, hw⟩ := h.weight_spec hD hl
  obtain ⟨η, hη, eη⟩ := hw b
  rw [ht, eη] at e
  have h0 : η + Finsupp.single i 1 = 0 := hD.rootHom_injective (by
    rw [map_add, map_zero, rootHom_single_one]
    linear_combination (norm := module) e)
  have h1 := congrArg (fun z : I →₀ ℤ => z i) h0
  have h2 := hη i
  simp at h1 h2
  omega

/-- A matrix representation kills by the positive parts what all `E i` kill. -/
lemma mulVec_posHom_eq_zero {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {q : Kˣ}
    (π : QuantumGroup D.rootLattice q →ₐ[K] Matrix ι ι K) {v : ι → K}
    (hv : ∀ i, π (QuantumGroup.E i) *ᵥ v = 0) {ν : I →₀ ℤ} (hν : ν ≠ 0)
    {y : Pos D q} (hy : y ∈ Pos.degreePart D q ν) : π (posHom D q y) *ᵥ v = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rcases List.eq_nil_or_concat u with rfl | ⟨u, i, rfl⟩
    · exact absurd hu.symm (by simpa using hν)
    · simp [map_mul, ← Matrix.mulVec_mulVec, hv]
  | zero => simp
  | add a b _ _ ha hb => simp [map_add, Matrix.add_mulVec, ha, hb]
  | smul c a _ ha => simp [map_smul, Matrix.smul_mulVec, ha]

/-- A matrix representation kills from the right by the negative parts what all `F i` kill. -/
lemma vecMul_negHom_eq_zero {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {q : Kˣ}
    (π : QuantumGroup D.rootLattice q →ₐ[K] Matrix ι ι K) {v : ι → K}
    (hv : ∀ i, v ᵥ* π (QuantumGroup.F i) = 0) {ν : I →₀ ℤ} (hν : ν ≠ 0)
    {y : Pos D q} (hy : y ∈ Pos.degreePart D q ν) : v ᵥ* π (negHom D q y) = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rcases u with _ | ⟨i, u⟩
    · exact absurd hu.symm (by simpa using hν)
    · simp [map_mul, ← Matrix.vecMul_vecMul, hv]
  | zero => simp
  | add a b _ _ ha hb => simp [map_add, Matrix.vecMul_add, ha, hb]
  | smul c a _ ha => simp [map_smul, Matrix.vecMul_smul, ha]

variable {g : J → I → ℤ} {tops : ∀ j, Fin (size j)}
  (hΛ : ∀ j, IsSimpleLattice (Λ j) (g j) (tops j)) (hD : D.IsFiniteType)
  (hg : ∀ j, D.weightLattice.IsDominant (g j)) {w : List I} (hw : D.IsReducedWord w)

include hΛ hD hw in
/-- A root vector of `E`'s kills each highest weight vector of the sum. -/
lemma sumRep_rootVectorE_mulVec (r : Fin w.length) (j : J) :
    sumRep Λ (QuantumGroup.rootVectorE D.rootLattice (laurentParam (1 : k)) w r) *ᵥ
      Pi.single (⟨j, tops j⟩ : Σ j, Fin (size j)) 1 = 0 := by
  obtain ⟨P, Q, hPQ⟩ := exists_halfRootVectors
    (laurentParam_pow_ne_one (one_ne_zero (α := k))) hD hw
  rw [← (hPQ r).2.2.1]
  refine mulVec_posHom_eq_zero _ (fun i => funext fun x => ?_)
    (CartanDatum.wordRoot_ne_zero w r) (hPQ r).1
  obtain ⟨l, a⟩ := x
  rw [Matrix.mulVec_single_one, Matrix.col_apply, sumRep_apply, Pi.zero_apply]
  rcases eq_or_ne l j with rfl | hl
  · rw [Matrix.blockDiagonal'_apply_eq]
    simpa [Matrix.mulVec_single_one] using congrFun ((hΛ l).rep_E_mulVec i) a
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ hl

include hΛ hD hg hw in
/-- No root vector of `F`'s reaches a highest weight vector of the sum. -/
lemma vecMul_sumRep_rootVectorF (r : Fin w.length) (j : J) :
    Pi.single (⟨j, tops j⟩ : Σ j, Fin (size j)) 1 ᵥ*
      sumRep Λ (QuantumGroup.rootVectorF D.rootLattice (laurentParam (1 : k)) w r) = 0 := by
  obtain ⟨P, Q, hPQ⟩ := exists_halfRootVectors
    (laurentParam_pow_ne_one (one_ne_zero (α := k))) hD hw
  rw [← (hPQ r).2.2.2]
  refine vecMul_negHom_eq_zero _ (fun i => funext fun x => ?_)
    (CartanDatum.wordRoot_ne_zero w r) (hPQ r).2.1
  obtain ⟨l, a⟩ := x
  rw [Matrix.single_vecMul, one_smul, sumRep_apply, Pi.zero_apply, Matrix.row_apply]
  rcases eq_or_ne j l with rfl | hl
  · rw [Matrix.blockDiagonal'_apply_eq]
    simpa [Matrix.single_vecMul] using congrFun ((hΛ j).vecMul_rep_F hD (hg j) i) a
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ hl

end Canon.FormalQuantumGroup

end
