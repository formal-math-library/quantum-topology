import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Canon.Lemmas.QuantumGroup.Corep.SUqIrreducible
import Canon.Lemmas.QuantumGroup.FinitePoints
import Canon.Published.QuantumGroup.CorepresentationFamily
import Canon.QuantumGroup.Corepresentation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests of families of corepresentations

* Equivalence of corepresentations is an equivalence relation and keeps the dimension.
* Schur's lemma: a family consists of inequivalent irreducible corepresentations when the
  intertwiners are the scalars on one member and zero between two members.
* The decompositions are the families of isometric intertwiners whose range projections sum to one.
* The characters of the group with two elements, and the two corepresentations of smallest dimension
  of `SU_q(2)`, are inequivalent and irreducible.  The regular corepresentation of the group is the
  sum of the characters and no sum of trivial corepresentations.
-/

noncomputable section

universe u

namespace Published.QuantumGroup.CorepresentationFamilySanity

open CompactMatrixQuantumGroup FinitePoints Matrix
open scoped ComplexOrder

variable {A : Type u} [CStarAlgebra A]

/-! ## Unitary equivalence -/

section Equivalence

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
  [DecidableEq K]

/-- A corepresentation is equivalent to itself. -/
theorem isUnitarilyEquivalent_refl (v : Matrix I I A) : IsUnitarilyEquivalent v v :=
  ⟨1, by simp, by simp, by simp⟩

/-- Equivalence is symmetric. -/
theorem isUnitarilyEquivalent_symm {v : Matrix I I A} {w : Matrix J J A}
    (h : IsUnitarilyEquivalent v w) : IsUnitarilyEquivalent w v := by
  obtain ⟨T, h1, h2, h3⟩ := h
  have e1 : T.conjTranspose.map (algebraMap ℂ A) * T.map (algebraMap ℂ A) = 1 := by
    rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have e2 : T.map (algebraMap ℂ A) * T.conjTranspose.map (algebraMap ℂ A) = 1 := by
    rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨T.conjTranspose, by simpa using h2, by simpa using h1, ?_⟩
  calc T.conjTranspose.map (algebraMap ℂ A) * w
      = T.conjTranspose.map (algebraMap ℂ A) * (w * T.map (algebraMap ℂ A)) *
          T.conjTranspose.map (algebraMap ℂ A) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc w, e2, Matrix.mul_one]
    _ = v * T.conjTranspose.map (algebraMap ℂ A) := by
        rw [← h3, ← Matrix.mul_assoc, e1, Matrix.one_mul]

/-- Equivalence is transitive. -/
theorem isUnitarilyEquivalent_trans {u : Matrix I I A} {v : Matrix J J A} {w : Matrix K K A}
    (h : IsUnitarilyEquivalent u v) (h' : IsUnitarilyEquivalent v w) :
    IsUnitarilyEquivalent u w := by
  obtain ⟨T, h1, h2, h3⟩ := h
  obtain ⟨S, k1, k2, k3⟩ := h'
  refine ⟨S * T, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S.conjTranspose, k1,
      Matrix.one_mul, h1]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc T, h2, Matrix.one_mul, k2]
  · rw [Matrix.map_mul, Matrix.mul_assoc, h3, ← Matrix.mul_assoc, k3, Matrix.mul_assoc]

/-- Numbering the basis in another way gives an equivalent corepresentation. -/
theorem isUnitarilyEquivalent_submatrix (e : J ≃ I) (v : Matrix I I A) :
    IsUnitarilyEquivalent (v.submatrix e e) v := by
  refine ⟨(1 : Matrix I I ℂ).submatrix id e, ?_, ?_, ?_⟩
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      conjTranspose_one, Matrix.one_mul, submatrix_one_equiv]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_one, Matrix.one_mul,
      submatrix_id_id]
  · rw [← submatrix_map, Matrix.map_one _ (map_zero _) (map_one _), submatrix_mul_equiv,
      Matrix.one_mul]
    ext i j
    simp [mul_apply, one_apply]

/-- Equivalent corepresentations have the same dimension. -/
theorem card_eq_of_isUnitarilyEquivalent {v : Matrix I I A} {w : Matrix J J A}
    (h : IsUnitarilyEquivalent v w) : Fintype.card I = Fintype.card J := by
  obtain ⟨T, h1, h2, -⟩ := h
  have h := Matrix.trace_mul_comm T.conjTranspose T
  rw [h1, h2, Matrix.trace_one, Matrix.trace_one] at h
  exact_mod_cast h

end Equivalence

/-! ## Schur's lemma -/

section Schur

variable {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {m n : ℕ}

/-- The adjoint of an intertwiner of unitary matrices is an intertwiner. -/
theorem conjTranspose_intertwines {v : Matrix (Fin m) (Fin m) A} {w : Matrix (Fin n) (Fin n) A}
    (hv : v ∈ unitary (Matrix (Fin m) (Fin m) A)) (hw : w ∈ unitary (Matrix (Fin n) (Fin n) A))
    {T : Matrix (Fin n) (Fin m) ℂ}
    (h : T.map (algebraMap ℂ A) * v = w * T.map (algebraMap ℂ A)) :
    T.conjTranspose.map (algebraMap ℂ A) * w = v * T.conjTranspose.map (algebraMap ℂ A) := by
  have hT : T.conjTranspose.map (algebraMap ℂ A) = (T.map (algebraMap ℂ A)).conjTranspose :=
    Matrix.conjTranspose_map _ fun c => algebraMap_star_comm c
  have hv2 : v * v.conjTranspose = 1 := (Unitary.mem_iff.1 hv).2
  have hw1 : w.conjTranspose * w = 1 := (Unitary.mem_iff.1 hw).1
  have h' := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, ← hT] at h'
  calc T.conjTranspose.map (algebraMap ℂ A) * w
      = v * (v.conjTranspose * T.conjTranspose.map (algebraMap ℂ A)) * w := by
        rw [← Matrix.mul_assoc v, hv2, Matrix.one_mul]
    _ = v * T.conjTranspose.map (algebraMap ℂ A) := by
        rw [h', Matrix.mul_assoc, Matrix.mul_assoc, hw1, Matrix.mul_one]

/-- A nonzero intertwiner of irreducible corepresentations is a multiple of a unitary one. -/
theorem isUnitarilyEquivalent_of_ne_zero {v : Matrix (Fin m) (Fin m) A}
    {w : Matrix (Fin n) (Fin n) A} (hv : v ∈ unitary (Matrix (Fin m) (Fin m) A))
    (hw : w ∈ unitary (Matrix (Fin n) (Fin n) A)) (iv : IsIrreducibleMatrix v)
    (iw : IsIrreducibleMatrix w) {T : Matrix (Fin n) (Fin m) ℂ}
    (h : T.map (algebraMap ℂ A) * v = w * T.map (algebraMap ℂ A)) (hT : T ≠ 0) :
    IsUnitarilyEquivalent v w := by
  have h' := conjTranspose_intertwines hv hw h
  obtain ⟨c, hc⟩ := iv.2 (T.conjTranspose * T) (by
    rw [Matrix.map_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', Matrix.mul_assoc])
  obtain ⟨c', hc'⟩ := iw.2 (T * T.conjTranspose) (by
    rw [Matrix.map_mul, Matrix.mul_assoc, h', ← Matrix.mul_assoc, h, Matrix.mul_assoc])
  have hcc : c' = c := by
    have e : (c' - c) • T = 0 := by
      have e1 : T * T.conjTranspose * T = c' • T := by rw [hc', Matrix.smul_mul, Matrix.one_mul]
      have e2 : T * T.conjTranspose * T = c • T := by
        rw [Matrix.mul_assoc, hc, Matrix.mul_smul, Matrix.mul_one]
      rw [sub_smul, ← e1, ← e2, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_right hT)
  set r : ℝ := ∑ k, ‖T k ⟨0, iv.1⟩‖ ^ 2 with hr
  have hcr : c = (r : ℂ) := by
    have e := congrFun (congrFun hc ⟨0, iv.1⟩) ⟨0, iv.1⟩
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, mul_apply] at e
    rw [← e, hr, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity) fun e => hT ?_
    rw [hcr, ← e, Complex.ofReal_zero, zero_smul] at hc
    exact conjTranspose_mul_self_eq_zero.1 hc
  have hs : ((√r : ℝ) : ℂ)⁻¹ * ((√r : ℝ) : ℂ)⁻¹ * (r : ℂ) = 1 := by
    have e : ((√r : ℝ) : ℂ) * ((√r : ℝ) : ℂ) = r := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr0.le]
    rw [← mul_inv, e, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne')]
  have hstar : star ((√r : ℝ) : ℂ)⁻¹ = ((√r : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  refine ⟨((√r : ℝ) : ℂ)⁻¹ • T, ?_, ?_, ?_⟩
  · rw [conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, hc, hcr, smul_smul, smul_smul, hs,
      one_smul]
  · rw [conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, hc', hcc, hcr, smul_smul, smul_smul,
      hs, one_smul]
  · have e : (((√r : ℝ) : ℂ)⁻¹ • T).map (algebraMap ℂ A) =
        ((√r : ℝ) : ℂ)⁻¹ • T.map (algebraMap ℂ A) := by
      ext i j
      simp [Algebra.smul_def]
    rw [e, Matrix.smul_mul, Matrix.mul_smul, h]

/-- A family of unitary corepresentations consists of mutually inequivalent irreducible ones exactly
when all are nonzero, the intertwiners of a member with itself are the scalars, and those between
different members vanish. -/
theorem isInequivalentIrreducible_iff {ι : Type*} {d : ι → ℕ}
    {u : ∀ i, Matrix (Fin (d i)) (Fin (d i)) A} (hu : ∀ i, IsUnitaryCorepMatrix Δ (u i)) :
    IsInequivalentIrreducible Δ u ↔ (∀ i, 0 < d i) ∧
      (∀ (i : ι) (T : Matrix (Fin (d i)) (Fin (d i)) ℂ),
        T.map (algebraMap ℂ A) * u i = u i * T.map (algebraMap ℂ A) → ∃ c : ℂ, T = c • 1) ∧
      ∀ (i j : ι) (T : Matrix (Fin (d j)) (Fin (d i)) ℂ), i ≠ j →
        T.map (algebraMap ℂ A) * u i = u j * T.map (algebraMap ℂ A) → T = 0 := by
  constructor
  · rintro ⟨-, h, h'⟩
    refine ⟨fun i => (h i).1, fun i => (h i).2, fun i j T hij hT => ?_⟩
    by_contra hne
    exact h' hij (isUnitarilyEquivalent_of_ne_zero (hu i).mem_unitary (hu j).mem_unitary (h i) (h j)
      hT hne)
  · rintro ⟨h0, h, h'⟩
    refine ⟨hu, fun i => ⟨h0 i, h i⟩, fun i j hij ⟨T, h1, _, h3⟩ => ?_⟩
    have e := congrFun (congrFun h1 ⟨0, h0 i⟩) ⟨0, h0 i⟩
    rw [h' i j T hij h3] at e
    simp at e

end Schur

/-! ## Decompositions -/

section DirectSum

variable {ι : Type*} {d : ι → ℕ} {u : ∀ i, Matrix (Fin (d i)) (Fin (d i)) A} {m : ℕ}
  {v : Matrix (Fin m) (Fin m) A}

/-- A corepresentation is a direct sum of members of a family exactly when finitely many members
have isometric intertwiners into it whose range projections sum to one. -/
theorem isDirectSumOf_iff : IsDirectSumOf u v ↔
    ∃ (N : ℕ) (f : Fin N → ι) (S : ∀ k, Matrix (Fin m) (Fin (d (f k))) ℂ),
      (∀ k, (S k).conjTranspose * S k = 1) ∧ ∑ k, S k * (S k).conjTranspose = 1 ∧
        ∀ k, (S k).map (algebraMap ℂ A) * u (f k) = v * (S k).map (algebraMap ℂ A) := by
  constructor
  · rintro ⟨N, f, T, h1, h2, h3⟩
    refine ⟨N, f, fun k => T.submatrix id fun a => ⟨k, a⟩, fun k => ?_, ?_, fun k => ?_⟩
    · ext a b
      have h := congrFun (congrFun h1 ⟨k, a⟩) ⟨k, b⟩
      rw [mul_apply] at h ⊢
      refine h.trans ?_
      simp [one_apply]
    · ext a b
      rw [← h2, Matrix.sum_apply, mul_apply, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun k _ => mul_apply
    · ext a b
      have h := congrFun (congrFun h3 a) ⟨k, b⟩
      rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single k] at h
      · rw [mul_apply, mul_apply]
        simp only [map_apply, submatrix_apply, id]
        rw [mul_apply] at h
        simpa using h
      · intro l _ hl
        exact Finset.sum_eq_zero fun c _ => by rw [blockDiagonal'_apply_ne _ _ _ hl, mul_zero]
      · simp
  · rintro ⟨N, f, S, h1, h2, h3⟩
    have h2' : (Matrix.of fun a (p : Σ k, Fin (d (f k))) => S p.1 a p.2) *
        (Matrix.of fun a (p : Σ k, Fin (d (f k))) => S p.1 a p.2).conjTranspose = 1 := by
      ext a b
      rw [← h2, Matrix.sum_apply, mul_apply, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_apply]; rfl
    have hcard : Fintype.card (Fin m) = Fintype.card (Σ k, Fin (d (f k))) := by
      have h := congrArg Matrix.trace h2
      rw [trace_sum, trace_one] at h
      simp only [trace_mul_comm (S _), h1, trace_one] at h
      rw [Fintype.card_sigma]
      exact_mod_cast h.symm
    refine ⟨N, f, _, (mul_eq_one_comm_of_card_eq _ _ _ hcard).1 h2', h2', ?_⟩
    ext a ⟨k, b⟩
    have h := congrFun (congrFun (h3 k) a) b
    rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single k]
    · rw [mul_apply, mul_apply] at h
      rw [mul_apply]
      simpa using h
    · intro l _ hl
      exact Finset.sum_eq_zero fun c _ => by rw [blockDiagonal'_apply_ne _ _ _ hl, mul_zero]
    · simp

/-- A member of a family is a direct sum of members of the family. -/
theorem isDirectSumOf_self (i : ι) : IsDirectSumOf u (u i) :=
  isDirectSumOf_iff.2 ⟨1, fun _ => i, fun _ => 1, by simp, by simp, by simp⟩

/-- The empty sum is the zero-dimensional corepresentation and no other. -/
theorem isDirectSumOf_isEmpty [IsEmpty ι] : IsDirectSumOf u v ↔ m = 0 := by
  rw [isDirectSumOf_iff]
  constructor
  · rintro ⟨N, f, S, -, h, -⟩
    have : IsEmpty (Fin N) := f.isEmpty
    by_contra hm
    have h' := congrFun (congrFun h ⟨0, Nat.pos_of_ne_zero hm⟩) ⟨0, Nat.pos_of_ne_zero hm⟩
    simp at h'
  · rintro rfl
    exact ⟨0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, Subsingleton.elim _ _,
      fun k => k.elim0⟩

/-- A direct sum of trivial corepresentations is an identity matrix. -/
theorem isDirectSumOf_trivial_iff :
    IsDirectSumOf (d := fun _ : Unit => 1) (fun _ => (1 : Matrix (Fin 1) (Fin 1) A)) v ↔ v = 1 := by
  constructor
  · rintro ⟨N, f, T, -, h2, h3⟩
    have e : T.map (algebraMap ℂ A) * T.conjTranspose.map (algebraMap ℂ A) = 1 := by
      rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
    change T.map (algebraMap ℂ A) * blockDiagonal' 1 = _ at h3
    rw [blockDiagonal'_one, Matrix.mul_one] at h3
    rw [← Matrix.mul_one v, ← e, ← Matrix.mul_assoc, ← h3]
  · rintro rfl
    refine isDirectSumOf_iff.2 ⟨m, fun _ => (), fun k => Matrix.of fun a _ => if a = k then 1 else 0,
      fun k => ?_, ?_, fun k => by simp⟩
    · ext a b
      obtain rfl := Subsingleton.elim a b
      simp [mul_apply]
    · ext a b
      simp [Matrix.sum_apply, mul_apply, one_apply, eq_comm]

end DirectSum

/-! ## The category of corepresentations -/

section Category

open UnitaryCorep CategoryTheory

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {ι : Type*}

/-- For objects of the category of corepresentations the notion says that the objects are
irreducible and that no two of them are isomorphic. -/
theorem isInequivalentIrreducible_unitaryCorep (V : ι → UnitaryCorep G) :
    IsInequivalentIrreducible G.comul (fun i => (V i).mat) ↔
      (∀ i, (V i).IsIrreducible) ∧ Pairwise fun i j => IsEmpty (V i ≅ V j) := by
  have hV : ∀ i, IsUnitaryCorepMatrix G.comul (V i).mat := fun i =>
    ⟨(V i).mat_mem_unitary, (V i).comul_mat⟩
  have hirr : ∀ i, (V i).IsIrreducible ↔ IsIrreducibleMatrix (V i).mat := fun i =>
    ⟨fun h => ⟨Nat.pos_of_ne_zero h.1, fun T hT => by
        obtain ⟨c, hc⟩ := h.2 (homMk T hT)
        exact ⟨c, congrArg Hom.matrix hc⟩⟩,
      fun h => ⟨h.1.ne', fun f => by
        obtain ⟨c, hc⟩ := h.2 (Hom.matrix f) (Hom.comm f)
        exact ⟨c, hom_ext hc⟩⟩⟩
  constructor
  · intro h
    refine ⟨fun i => (hirr i).2 (h.isIrreducibleMatrix i), fun i j hij => ⟨fun e => ?_⟩⟩
    refine h.not_isUnitarilyEquivalent hij (isUnitarilyEquivalent_of_ne_zero (hV i).mem_unitary
      (hV j).mem_unitary (h.isIrreducibleMatrix i) (h.isIrreducibleMatrix j) (Hom.comm e.hom) ?_)
    intro h0
    have h1 := congrArg Hom.matrix e.hom_inv_id
    rw [matrix_comp, h0, Matrix.mul_zero, matrix_id] at h1
    have h2 := congrFun (congrFun h1 ⟨0, (h.isIrreducibleMatrix i).1⟩)
      ⟨0, (h.isIrreducibleMatrix i).1⟩
    simp at h2
  · rintro ⟨h, h'⟩
    refine ⟨hV, fun i => (hirr i).1 (h i), fun i j hij ⟨T, h1, h2, h3⟩ => (h' hij).false
      ⟨homMk T h3, homMk T.conjTranspose
        (conjTranspose_intertwines (hV i).mem_unitary (hV j).mem_unitary h3), ?_, ?_⟩⟩
    · exact hom_ext h1
    · exact hom_ext h2

/-- Equivalence of corepresentations is unitary isomorphism in their category. -/
theorem isUnitarilyEquivalent_unitaryCorep (V W : UnitaryCorep G) :
    IsUnitarilyEquivalent V.mat W.mat ↔ ∃ T : V ⟶ W,
      T ≫ TensorCat.DaggerCategory.dagger T = 𝟙 V ∧
        TensorCat.DaggerCategory.dagger T ≫ T = 𝟙 W :=
  ⟨fun ⟨T, h1, h2, h3⟩ => ⟨homMk T h3, hom_ext h1, hom_ext h2⟩,
    fun ⟨T, h1, h2⟩ => ⟨Hom.matrix T, congrArg Hom.matrix h1, congrArg Hom.matrix h2, Hom.comm T⟩⟩

/-- For objects of the category of corepresentations the notion says that a direct sum of members
of the family is equivalent to the given object. -/
theorem isDirectSumOf_unitaryCorep (V : ι → UnitaryCorep G) (W : UnitaryCorep G) :
    IsDirectSumOf (fun i => (V i).mat) W.mat ↔ ∃ (N : ℕ) (f : Fin N → ι),
      IsUnitarilyEquivalent (directSum fun k => V (f k)).mat W.mat := by
  refine exists_congr fun N => exists_congr fun f => ?_
  have h : IsUnitarilyEquivalent (directSum fun k => V (f k)).mat
      (blockDiagonal' fun k => (V (f k)).mat) :=
    isUnitarilyEquivalent_submatrix (J := Fin (∑ k, (V (f k)).dim)) finSigmaFinEquiv.symm
      (blockDiagonal' fun k => (V (f k)).mat)
  exact ⟨isUnitarilyEquivalent_trans h,
    isUnitarilyEquivalent_trans (isUnitarilyEquivalent_symm h)⟩

/-- Example: the trivial and the fundamental corepresentation of `SU_q(2)` are inequivalent and
irreducible, of dimensions one and two. -/
theorem isInequivalentIrreducible_SUq (q : ℝ) (hq : q ≠ 0) :
    IsInequivalentIrreducible (SUq q hq).comul fun i : Bool =>
      (bif i then fundamental (SUq q hq) else UnitaryCorep.trivial (SUq q hq)).mat := by
  refine (isInequivalentIrreducible_unitaryCorep fun i : Bool =>
    bif i then fundamental (SUq q hq) else UnitaryCorep.trivial (SUq q hq)).2 ⟨?_, ?_⟩
  · rintro (_ | _)
    · refine ⟨one_ne_zero, fun f => ⟨Hom.matrix f (0 : Fin 1) (0 : Fin 1), hom_ext ?_⟩⟩
      refine Matrix.ext fun (i j : Fin 1) => ?_
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      exact (mul_one (Hom.matrix f (0 : Fin 1) (0 : Fin 1))).symm
    · exact isIrreducible_fundamental_SUq q hq
  · have key : ∀ V W : UnitaryCorep (SUq q hq), V.dim ≠ W.dim → IsEmpty (V ≅ W) := fun V W h =>
      ⟨fun e => h ?_⟩
    · rintro (_ | _) (_ | _) h
      · exact (h rfl).elim
      · exact key _ _ (show (1 : ℕ) ≠ 2 by decide)
      · exact key _ _ (show (2 : ℕ) ≠ 1 by decide)
      · exact (h rfl).elim
    · have h1 : Hom.matrix e.inv * Hom.matrix e.hom = 1 := congrArg Hom.matrix e.hom_inv_id
      have h2 : Hom.matrix e.hom * Hom.matrix e.inv = 1 := congrArg Hom.matrix e.inv_hom_id
      have h3 := trace_mul_comm (Hom.matrix e.inv) (Hom.matrix e.hom)
      rw [h1, h2, trace_one, trace_one, Fintype.card_fin, Fintype.card_fin] at h3
      exact_mod_cast h3

end Category

/-! ## The group with two elements -/

/-- The two characters of the group with two elements. -/
def characters (i : Fin 2) : Matrix (Fin 1) (Fin 1) (Fin 2 → ℂ) :=
  Matrix.of fun _ _ => ![1, ![1, -1]] i

/-- The comultiplication of the functions on the group with two elements, at a character. -/
theorem comul_characters (i : Fin 2) (a b : Fin 1) :
    comul (fun x y : Fin 2 => x + y) (characters i a b) =
      CStarMinTensor.tmul (characters i a b) (characters i a b) := by
  have h : (![1, -1] : Fin 2 → ℂ) = e 0 - e 1 := by
    ext i
    fin_cases i <;> simp [e]
  fin_cases i
  · exact (map_one _).trans CStarMinTensor.tmul_one_one.symm
  · change comul (fun x y : Fin 2 => x + y) ![1, -1] = CStarMinTensor.tmul ![1, -1] ![1, -1]
    rw [FinitePoints.comul, pointHom_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h]
    simp only [CStarMinTensor.tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub,
      pairTensor]
    simp [e]
    abel

/-- Example: the characters of the group with two elements are inequivalent and irreducible. -/
theorem isInequivalentIrreducible_characters :
    IsInequivalentIrreducible (d := fun _ : Fin 2 => 1) (comul fun x y : Fin 2 => x + y)
      characters := by
  have hu : ∀ i, IsUnitaryCorepMatrix (comul fun x y : Fin 2 => x + y) (characters i) := fun i =>
    ⟨by
      rw [Unitary.mem_iff]
      constructor <;>
      · ext a b x
        obtain rfl := Subsingleton.elim a b
        fin_cases i <;> fin_cases x <;> simp [characters, mul_apply, star_apply],
      fun a b => by
        rw [Fintype.sum_subsingleton _ a, comul_characters, Subsingleton.elim b a]⟩
  refine (isInequivalentIrreducible_iff hu).2 ⟨fun _ => one_pos, fun i T _ => ⟨T 0 0, ?_⟩,
    fun i j T hij h => ?_⟩
  · ext a b
    simp [Subsingleton.elim a 0, Subsingleton.elim b 0]
  · have h' := congrFun (congrFun (congrFun h 0) 0) 1
    ext a b
    obtain rfl := Subsingleton.elim a 0
    obtain rfl := Subsingleton.elim b 0
    fin_cases i <;> fin_cases j <;> simp [characters, mul_apply] at hij h' ⊢
    · exact self_eq_neg.1 h'
    · exact self_eq_neg.1 h'.symm

/-- Non-example: a family with a repeated member. -/
theorem not_isInequivalentIrreducible_const :
    ¬IsInequivalentIrreducible (d := fun _ : Fin 2 => 1) (comul fun x y : Fin 2 => x + y)
      fun _ => characters 1 := fun h =>
  h.not_isUnitarilyEquivalent zero_ne_one (isUnitarilyEquivalent_refl _)

/-- Non-example: a family with the two-dimensional trivial corepresentation, which is reducible. -/
theorem not_isInequivalentIrreducible_one :
    ¬IsInequivalentIrreducible (d := fun _ : Unit => 2) (comul fun x y : Fin 2 => x + y)
      fun _ => 1 := fun h => by
  obtain ⟨c, hc⟩ := (h.isIrreducibleMatrix ()).2 !![1, 0; 0, 0] (by simp)
  have h0 := congrFun (congrFun hc 0) 0
  have h1 := congrFun (congrFun hc 1) 1
  simp at h0 h1
  exact one_ne_zero (h0.trans h1.symm)

/-- Non-example: a unitary function that is no character, as a one-dimensional family. -/
theorem not_isInequivalentIrreducible_neg_one :
    ¬IsInequivalentIrreducible (d := fun _ : Unit => 1) (comul fun x y : Fin 2 => x + y)
      fun _ => -1 := fun h => by
  have h' := (h.isUnitaryCorepMatrix ()).comul_apply 0 0
  rw [Fintype.sum_subsingleton _ 0] at h'
  have e : (-1 : Matrix (Fin 1) (Fin 1) (Fin 2 → ℂ)) 0 0 = -1 := rfl
  rw [e, map_neg, map_one, CStarMinTensor.tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
    neg_neg] at h'
  have h1 := congrArg norm (sub_eq_zero.2 (h'.trans CStarMinTensor.tmul_one_one).symm)
  rw [sub_neg_eq_add, ← two_smul ℂ, norm_smul, ← CStarMinTensor.tmul_one_one,
    CStarMinTensor.norm_tmul] at h1
  simp at h1

/-- The regular corepresentation of the group with two elements. -/
def regular : Matrix (Fin 2) (Fin 2) (Fin 2 → ℂ) := !![e 0, e 1; e 1, e 0]

/-- Example: the regular corepresentation is a direct sum of characters. -/
theorem isDirectSumOf_regular : IsDirectSumOf (d := fun _ : Fin 2 => 1) characters regular := by
  have hs : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  refine isDirectSumOf_iff.2 ⟨2, id, fun k => Matrix.of fun a _ =>
    ((√2 : ℝ) : ℂ)⁻¹ * !![1, 1; 1, -1] a k, fun k => ?_, ?_, fun k => ?_⟩
  · ext a b
    obtain rfl := Subsingleton.elim a b
    fin_cases k <;> simp [mul_apply, hs] <;> norm_num
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, mul_apply, hs] <;> norm_num
  · ext a b x
    fin_cases k <;> fin_cases a <;> fin_cases x <;>
      simp [regular, characters, mul_apply, Fin.sum_univ_two, e]

/-- Non-example: the regular corepresentation is no direct sum of trivial corepresentations. -/
theorem not_isDirectSumOf_regular :
    ¬IsDirectSumOf (d := fun _ : Unit => 1) (fun _ => (1 : Matrix (Fin 1) (Fin 1) (Fin 2 → ℂ)))
      regular := fun h => by
  have h' := congrFun (congrFun (congrFun (isDirectSumOf_trivial_iff.1 h) 0) 1) 1
  simp [regular, e] at h'

end Published.QuantumGroup.CorepresentationFamilySanity

end
