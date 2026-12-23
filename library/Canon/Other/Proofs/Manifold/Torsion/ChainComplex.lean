import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Torsion of based chain complexes

A finite based chain complex is given by the matrices of its differentials. Over a field, bases
of its homology determine the torsion, a non-zero scalar, and its sign-refined version.

## Main definitions

* `BasedChainComplex`: a finite chain complex of based finite free modules.
* `BasedChainComplex.torsion`: the torsion for given bases of the homology.
* `BasedChainComplex.signRefinedTorsion`: the torsion with Turaev's sign correction.

## Main results

* `BasedChainComplex.AdaptedLifts.value_eq_torsion`: the lifts used to compute the torsion do not
  matter.
* `BasedChainComplex.torsion_ne_zero`.
-/

noncomputable section

namespace Canon

open Matrix Module

/-- A chain complex `C_m → ⋯ → C_1 → C_0` of finitely generated free modules with ordered bases,
given by the matrices of its differentials: column `j` of `differential i` holds the coordinates
of the boundary of the `j`-th basis vector of `C_{i+1}`.


-/
structure BasedChainComplex (R : Type*) [CommRing R] where
  /-- An upper bound for the degrees of the non-zero modules. -/
  length : ℕ
  /-- The number of basis vectors in each degree. -/
  rank : ℕ → ℕ
  /-- There are no basis vectors above the length. -/
  rank_eq_zero : ∀ i, length < i → rank i = 0
  /-- The matrix of the differential from degree `i + 1` to degree `i`. -/
  differential : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R
  /-- Two successive differentials compose to zero. -/
  differential_mul : ∀ i, differential i * differential (i + 1) = 0

namespace BasedChainComplex

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S] (C : BasedChainComplex R)

/-- The module of chains of degree `i`, with its standard basis. -/
abbrev Chains (i : ℕ) : Type _ := Fin (C.rank i) → R

/-- The differential from degree `i + 1` to degree `i`, as a linear map. -/
def d (i : ℕ) : C.Chains (i + 1) →ₗ[R] C.Chains i :=
  (C.differential i).mulVecLin

/-- The boundaries of degree `i`. -/
def boundaries (i : ℕ) : Submodule R (C.Chains i) :=
  LinearMap.range (C.d i)

/-- The cycles of degree `i`; every chain of degree `0` is a cycle. -/
def cycles : ∀ i, Submodule R (C.Chains i)
  | 0 => ⊤
  | i + 1 => LinearMap.ker (C.d i)

theorem boundaries_le_cycles : ∀ i, C.boundaries i ≤ C.cycles i
  | 0 => le_top
  | i + 1 => by
    rintro _ ⟨x, rfl⟩
    simp [cycles, d, mulVec_mulVec, C.differential_mul i]

/-- The homology of a based chain complex, cycles modulo boundaries.

-/
abbrev Homology (i : ℕ) : Type _ :=
  C.cycles i ⧸ (C.boundaries i).comap (C.cycles i).subtype

/-- The homology class of a cycle. -/
def homologyMk (i : ℕ) : C.cycles i →ₗ[R] C.Homology i :=
  Submodule.mkQ _

/-- A based chain complex is acyclic when all of its homology vanishes.

-/
def IsAcyclic : Prop :=
  ∀ i, Subsingleton (C.Homology i)

/-- The based chain complex obtained by applying a ring homomorphism to all matrix entries,
that is, by extension of scalars with the induced bases.

-/
def baseChange (f : R →+* S) : BasedChainComplex S where
  length := C.length
  rank := C.rank
  rank_eq_zero := C.rank_eq_zero
  differential i := (C.differential i).map f
  differential_mul i := by
    rw [← Matrix.map_mul, C.differential_mul i, Matrix.map_zero _ (map_zero f)]

end CommRing

section Field

variable {F : Type*} [Field F] (C : BasedChainComplex F)

/-- The dimension of the space of boundaries of degree `i`. -/
def boundaryRank (i : ℕ) : ℕ :=
  finrank F (C.boundaries i)

/-- The dimension of the homology of degree `i`. -/
def betti (i : ℕ) : ℕ :=
  finrank F (C.Homology i)

/-- The dimension of the boundaries one degree below, zero in degree `0`. -/
def prevRank : ℕ → ℕ
  | 0 => 0
  | i + 1 => C.boundaryRank i

theorem rank_eq (i : ℕ) :
    C.rank i = C.boundaryRank i + C.betti i + C.prevRank i := by
  have h : C.betti i + C.boundaryRank i = finrank F (C.cycles i) := by
    rw [betti, boundaryRank,
      ← (Submodule.comapSubtypeEquivOfLe (C.boundaries_le_cycles i)).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank _
  cases i with
  | zero =>
    have h0 : finrank F (C.cycles 0) = C.rank 0 := finrank_top F _ |>.trans (finrank_fin_fun F)
    simp only [prevRank]
    omega
  | succ i =>
    have h1 := (C.d i).finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at h1
    change C.boundaryRank i + finrank F (C.cycles (i + 1)) = C.rank (i + 1) at h1
    simp only [prevRank]
    omega

/-- The index of a basis vector of degree `i` as an index of an adapted basis: first the
boundaries, then the homology, then the lifts of boundaries one degree below. -/
def blockEquiv (i : ℕ) :
    Fin (C.rank i) ≃
      (Fin (C.boundaryRank i) ⊕ Fin (C.betti i)) ⊕ Fin (C.prevRank i) :=
  ((finCongr (C.rank_eq i)).trans finSumFinEquiv.symm).trans
    (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))

/-- A choice of a basis of the homology in every degree.

-/
abbrev HomologyBasis : Type _ :=
  ∀ i, Basis (Fin (C.betti i)) F (C.Homology i)

/-- The auxiliary choices in the definition of the torsion: cycles representing the given bases
of the homology, and chains whose boundaries form bases of the spaces of boundaries.

-/
structure AdaptedLifts (hb : C.HomologyBasis) where
  /-- Cycles representing the basis of the homology. -/
  cycle : ∀ i, Fin (C.betti i) → C.cycles i
  /-- The cycles represent the given classes. -/
  homologyMk_cycle : ∀ i j, C.homologyMk i (cycle i j) = hb i j
  /-- Chains of degree `i + 1`, as many as the dimension of the boundaries of degree `i`. -/
  lift : ∀ i, Fin (C.boundaryRank i) → C.Chains (i + 1)
  /-- Their boundaries span the boundaries of degree `i`. -/
  span_lift : ∀ i, Submodule.span F (Set.range fun j => C.d i (lift i j)) = C.boundaries i

variable {C} {hb : C.HomologyBasis}

/-- The chains of degree `i` among the lifts, those one degree above the boundaries of degree
`i - 1`. -/
def AdaptedLifts.prevLift (A : C.AdaptedLifts hb) : ∀ i, Fin (C.prevRank i) → C.Chains i
  | 0 => Fin.elim0
  | i + 1 => A.lift i

/-- The adapted basis of degree `i`: boundaries of lifts, then cycles, then lifts. -/
def AdaptedLifts.vec (A : C.AdaptedLifts hb) (i : ℕ) :
    (Fin (C.boundaryRank i) ⊕ Fin (C.betti i)) ⊕ Fin (C.prevRank i) → C.Chains i :=
  Sum.elim (Sum.elim (fun j => C.d i (A.lift i j)) fun j => (A.cycle i j : C.Chains i))
    (A.prevLift i)

/-- The matrix whose rows expand the adapted basis of degree `i` in the given basis. -/
def AdaptedLifts.matrix (A : C.AdaptedLifts hb) (i : ℕ) :
    Matrix (Fin (C.rank i)) (Fin (C.rank i)) F :=
  Matrix.of fun k => A.vec i (C.blockEquiv i k)

/-- The alternating product of the determinants of the adapted bases, the exponent in degree `i`
being `(-1) ^ (i + 1)`.

-/
def AdaptedLifts.value (A : C.AdaptedLifts hb) : F :=
  ∏ i ∈ Finset.range (C.length + 1), (A.matrix i).det ^ ((-1 : ℤ) ^ (i + 1))

variable (C) in
theorem nonempty_adaptedLifts (hb : C.HomologyBasis) : Nonempty (C.AdaptedLifts hb) := by
  choose z hz using fun i j => Submodule.Quotient.mk_surjective _ (hb i j)
  choose b hb' using fun i (j : Fin (C.boundaryRank i)) =>
    LinearMap.mem_range.mp ((Module.finBasis F (C.boundaries i) j).2)
  refine ⟨⟨z, hz, b, fun i => ?_⟩⟩
  calc Submodule.span F (Set.range fun j => C.d i (b i j))
      = Submodule.span F ((C.boundaries i).subtype ''
          Set.range (Module.finBasis F (C.boundaries i))) := by
        rw [← Set.range_comp]
        exact congrArg (fun v => Submodule.span F (Set.range v)) (funext fun j => hb' i j)
    _ = C.boundaries i := by
        rw [Submodule.span_image, Basis.span_eq, Submodule.map_subtype_top]

variable (C) in
/-- The torsion of a based chain complex over a field with based homology.


-/
def torsion (hb : C.HomologyBasis) : F :=
  (C.nonempty_adaptedLifts hb).some.value

namespace AdaptedLifts

variable (A A' : C.AdaptedLifts hb)

theorem mem_span_of_mem_cycles (i : ℕ) {x : C.Chains i} (hx : x ∈ C.cycles i) :
    x ∈ Submodule.span F (Set.range fun k => A.vec i (Sum.inl k)) := by
  let z := ∑ j, (hb i).repr (C.homologyMk i ⟨x, hx⟩) j • A.cycle i j
  have hz : C.homologyMk i (⟨x, hx⟩ - z) = 0 := by
    simp [z, A.homologyMk_cycle, Basis.sum_repr]
  have hb' : x - (z : C.Chains i) ∈ C.boundaries i :=
    (Submodule.Quotient.mk_eq_zero ((C.boundaries i).comap (C.cycles i).subtype)
      (x := ((⟨x, hx⟩ : C.cycles i) - z))).mp hz
  rw [← A.span_lift i] at hb'
  have h₁ : x - (z : C.Chains i) ∈
      Submodule.span F (Set.range fun k => A.vec i (Sum.inl k)) :=
    Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inl j, rfl⟩) hb'
  have h₂ : (z : C.Chains i) ∈ Submodule.span F (Set.range fun k => A.vec i (Sum.inl k)) := by
    simp only [z, Submodule.coe_sum, SetLike.val_smul]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  simpa using add_mem h₁ h₂

theorem span_vec (i : ℕ) : Submodule.span F (Set.range (A.vec i)) = ⊤ := by
  have hle : Submodule.span F (Set.range fun k => A.vec i (Sum.inl k)) ≤
      Submodule.span F (Set.range (A.vec i)) :=
    Submodule.span_mono (Set.range_subset_iff.mpr fun k => ⟨Sum.inl k, rfl⟩)
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  cases i with
  | zero => exact hle (A.mem_span_of_mem_cycles 0 (by simp [cycles]))
  | succ i =>
    have hx : C.d i x ∈ C.boundaries i := ⟨x, rfl⟩
    rw [← A.span_lift i, Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, hc⟩ := hx
    have h₁ : x - ∑ j, c j • A.lift i j ∈ C.cycles (i + 1) := by
      simp [cycles, hc]
    have h₂ : ∑ j, c j • A.lift i j ∈ Submodule.span F (Set.range (A.vec (i + 1))) :=
      Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
    simpa using add_mem (hle (A.mem_span_of_mem_cycles (i + 1) h₁)) h₂

theorem det_matrix_ne_zero (i : ℕ) : (A.matrix i).det ≠ 0 := by
  have hs : ⊤ ≤ Submodule.span F (Set.range (A.matrix i).row) := by
    rw [← A.span_vec i]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun k =>
      ⟨(C.blockEquiv i).symm k, by ext l; simp [AdaptedLifts.matrix, Matrix.row_apply]⟩)
  have hli : LinearIndependent F (A.matrix i).row :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hs (by simp)
  exact ((A.matrix i).isUnit_iff_isUnit_det.mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hli)).ne_zero

theorem value_ne_zero : A.value ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (A.det_matrix_ne_zero i)

/-- The coefficients expanding the boundaries of one choice of lifts in those of another. -/
theorem exists_transition (i : ℕ) :
    ∃ P : Matrix (Fin (C.boundaryRank i)) (Fin (C.boundaryRank i)) F,
      ∀ j, ∑ k, P j k • C.d i (A.lift i k) = C.d i (A'.lift i j) := by
  have h : ∀ j, ∃ c : Fin (C.boundaryRank i) → F,
      ∑ k, c k • C.d i (A.lift i k) = C.d i (A'.lift i j) := fun j =>
    (Submodule.mem_span_range_iff_exists_fun F).mp
      ((A.span_lift i).symm ▸ LinearMap.mem_range_self _ _)
  choose c hc using h
  exact ⟨Matrix.of c, hc⟩

theorem value_eq : A'.value = A.value := by
  choose P hP using A.exists_transition A'
  let q : ℕ → F := fun i => match i with
    | 0 => 1
    | i + 1 => (P i).det
  have hdet : ∀ i, (A'.matrix i).det = (P i).det * q i * (A.matrix i).det := by
    intro i
    have hQ : ∀ j, ∃ c : Fin (C.boundaryRank i) → F,
        ∑ k, c k • C.d i (A.lift i k)
          = (A'.cycle i j : C.Chains i) - (A.cycle i j : C.Chains i) := fun j => by
      rw [← Submodule.mem_span_range_iff_exists_fun, A.span_lift i]
      have h : C.homologyMk i (A'.cycle i j - A.cycle i j) = 0 := by
        simp [A.homologyMk_cycle, A'.homologyMk_cycle]
      exact (Submodule.Quotient.mk_eq_zero ((C.boundaries i).comap (C.cycles i).subtype)
        (x := A'.cycle i j - A.cycle i j)).mp h
    choose Q hQ using hQ
    obtain ⟨P', S, hS, hP'⟩ :
        ∃ (P' : Matrix (Fin (C.prevRank i)) (Fin (C.prevRank i)) F)
          (S : Matrix (Fin (C.prevRank i)) (Fin (C.boundaryRank i) ⊕ Fin (C.betti i)) F),
          (∀ j, ∑ k, S j k • A.vec i (Sum.inl k) + ∑ k, P' j k • A.vec i (Sum.inr k)
              = A'.vec i (Sum.inr j)) ∧ P'.det = q i := by
      cases i with
      | zero => exact ⟨1, 0, fun j => j.elim0, Matrix.det_one⟩
      | succ i =>
        have h : ∀ j, ∃ c : Fin (C.boundaryRank (i + 1)) ⊕ Fin (C.betti (i + 1)) → F,
            ∑ k, c k • A.vec (i + 1) (Sum.inl k)
              = A'.lift i j - ∑ k, P i j k • A.lift i k := fun j => by
          rw [← Submodule.mem_span_range_iff_exists_fun]
          refine A.mem_span_of_mem_cycles (i + 1) ?_
          simp [cycles, hP i j]
        choose S hS using h
        refine ⟨P i, Matrix.of S, fun j => ?_, rfl⟩
        exact (congrArg (· + _) (hS j)).trans (sub_add_cancel _ _)
    let T : Matrix ((Fin (C.boundaryRank i) ⊕ Fin (C.betti i)) ⊕ Fin (C.prevRank i))
        ((Fin (C.boundaryRank i) ⊕ Fin (C.betti i)) ⊕ Fin (C.prevRank i)) F :=
      fromBlocks (fromBlocks (P i) 0 (Matrix.of Q) 1) 0 S P'
    have hT : T * Matrix.of (A.vec i) = Matrix.of (A'.vec i) := by
      ext j l
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      rcases j with (j | j) | j
      · simp [T, AdaptedLifts.vec, ← congrFun (hP i j) l]
      · have h := congrFun (hQ j) l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h
        simp [T, AdaptedLifts.vec, Matrix.one_apply, h]
      · have h := congrFun (hS j) l
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Fintype.sum_sum_type] at h
        simpa [T] using h
    have hM : A'.matrix i
        = T.submatrix (C.blockEquiv i) (C.blockEquiv i) * A.matrix i := by
      calc A'.matrix i = (T * Matrix.of (A.vec i)).submatrix (C.blockEquiv i) id := by
            rw [hT]; rfl
        _ = _ := (Matrix.submatrix_mul_equiv T (Matrix.of (A.vec i)) (C.blockEquiv i)
            (C.blockEquiv i) id).symm
    rw [hM, Matrix.det_mul, Matrix.det_submatrix_equiv_self, det_fromBlocks_zero₁₂,
      det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, hP']
  have htel : ∀ n, ∏ i ∈ Finset.range (n + 1), ((P i).det * q i) ^ ((-1 : ℤ) ^ (i + 1))
      = (P n).det ^ ((-1 : ℤ) ^ (n + 1)) := by
    intro n
    induction n with
    | zero => simp [q]
    | succ n ih =>
      have hq : q (n + 1) ≠ 0 := by
        intro h
        exact A'.det_matrix_ne_zero (n + 1) (by simp [hdet, h])
      rw [Finset.prod_range_succ, ih, mul_zpow, pow_succ (-1 : ℤ) (n + 1), mul_neg_one,
        _root_.zpow_neg, _root_.zpow_neg]
      change (P n).det ^ _ * (_ * ((P n).det ^ _)⁻¹) = _
      rw [mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ hq), mul_one]
  have htop : (P C.length).det = 1 := by
    have : C.boundaryRank C.length = 0 := by
      have h := C.rank_eq (C.length + 1)
      rw [C.rank_eq_zero _ (Nat.lt_succ_self _)] at h
      simp only [prevRank] at h
      omega
    have : IsEmpty (Fin (C.boundaryRank C.length)) := by rw [this]; infer_instance
    exact Matrix.det_isEmpty
  calc A'.value = (∏ i ∈ Finset.range (C.length + 1),
        ((P i).det * q i) ^ ((-1 : ℤ) ^ (i + 1))) * A.value := by
        rw [value, value, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [hdet, mul_zpow]
    _ = A.value := by rw [htel, htop, _root_.one_zpow, one_mul]

/-- Every choice of adapted lifts computes the torsion. -/
theorem value_eq_torsion : A.value = C.torsion hb :=
  value_eq _ A

end AdaptedLifts

theorem torsion_ne_zero (hb : C.HomologyBasis) : C.torsion hb ≠ 0 :=
  AdaptedLifts.value_ne_zero _

variable (C) in
/-- The exponent of the sign correction, the sum over the degrees `i` of the number of basis
vectors of degree at most `i` times the dimension of the homology of degree at most `i`.


-/
def signExponent : ℕ :=
  ∑ i ∈ Finset.range (C.length + 1),
    (∑ j ∈ Finset.range (i + 1), C.rank j) * ∑ j ∈ Finset.range (i + 1), C.betti j

variable (C) in
/-- The sign-refined torsion: the torsion multiplied by `-1` to the power `signExponent`.


-/
def signRefinedTorsion (hb : C.HomologyBasis) : F :=
  (-1) ^ C.signExponent * C.torsion hb

theorem betti_eq_zero (h : C.IsAcyclic) (i : ℕ) : C.betti i = 0 :=
  have := h i
  finrank_zero_of_subsingleton

/-- The empty bases of the homology of an acyclic complex. -/
def IsAcyclic.homologyBasis (h : C.IsAcyclic) : C.HomologyBasis := fun i =>
  haveI := h i
  haveI : IsEmpty (Fin (C.betti i)) := by rw [betti_eq_zero h i]; infer_instance
  Basis.empty _

theorem IsAcyclic.homologyBasis_eq (h : C.IsAcyclic) (hb : C.HomologyBasis) :
    hb = h.homologyBasis := by
  funext i
  have : IsEmpty (Fin (C.betti i)) := by rw [betti_eq_zero h i]; infer_instance
  exact Basis.eq_of_apply_eq isEmptyElim

/-- The torsion of an acyclic based chain complex, which needs no bases in homology.

-/
def IsAcyclic.torsion (h : C.IsAcyclic) : F :=
  BasedChainComplex.torsion C h.homologyBasis

end Field

end BasedChainComplex

end Canon
