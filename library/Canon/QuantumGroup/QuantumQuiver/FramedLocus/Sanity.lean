/-
Tests for the coordinate rings of the open locus of a quiver and of pairs of invertible matrices.
-/
import Canon.QuantumGroup.QuantumQuiver.FramedLocus
import Canon.QuantumGroup.QuantumQuiver.Framed
import Canon.Lemmas.ChainFactorization.Quiver.FramedEmbedding
import Canon.Lemmas.ChainFactorization.Quiver.LocusChart
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Tests for `O(M_fr(Q, d)°)` and `O(GL_N × GL_N)`

The universal properties; the points over a field, with values inside and outside for a loop on a
line; the agreement with `FramedCoordinateRing` without loops and for the pairs of invertible
matrices, its failure at a loop, and the chart between the two rings.
-/

noncomputable section

namespace QuantumGroup.FramedLocusSanity

open SourceTargetQuiver Matrix

section Universal

variable {k : Type*} [CommRing k] {Q : SourceTargetQuiver} [Fintype Q.I₁] {d : Q.I₀ → ℕ}

/-- `O(M_fr(Q, d)°)` is the localisation of the polynomial ring. -/
def toAway : FramedLocusRing k Q d ≃ₐ[k] Localization.Away (locusDeterminant k Q d) :=
  AlgEquiv.refl

/-- The first of the two composites at an arrow, at its start. -/
def startProduct {B : Type*} [CommRing B] (G : Q.MatrixFamily d B) (e : Q.I₁) :
    Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B :=
  let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)
  let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)
  X * Y

theorem aeval_locusDeterminant {B : Type*} [CommRing B] [Algebra k B]
    (f : MvPolynomial (Q.Entry d) k →ₐ[k] B) (G : Q.MatrixFamily d B)
    (hf : ∀ x i j, f (MvPolynomial.X ⟨x, (i, j)⟩) = G x i j) :
    IsUnit (f (locusDeterminant k Q d)) ↔ ∀ e, IsUnit (1 + startProduct G e).det := by
  simp only [locusDeterminant, map_prod, IsUnit.prod_univ_iff, map_mul, IsUnit.mul_iff,
    AlgHom.map_det, AlgHom.mapMatrix_apply]
  refine forall_congr' fun e => ?_
  let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)
  let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)
  have hX : (Matrix.of fun i j => (MvPolynomial.X (⟨.inl e, (i, j)⟩ : Q.Entry d) :
      MvPolynomial (Q.Entry d) k) : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _).map f = X :=
    Matrix.ext fun i j => hf (.inl e) i j
  have hY : (Matrix.of fun i j => (MvPolynomial.X (⟨.inr e, (i, j)⟩ : Q.Entry d) :
      MvPolynomial (Q.Entry d) k) : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _).map f = Y :=
    Matrix.ext fun i j => hf (.inr e) i j
  rw [Matrix.map_add _ (map_add f), Matrix.map_add _ (map_add f), Matrix.map_mul, Matrix.map_mul,
    Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_one _ (map_zero f) (map_one f), hX, hY,
    Matrix.det_one_add_mul_comm Y X, and_self]
  rfl

/-- A family of matrices over a commutative algebra is the family of values of a homomorphism out
of `O(M_fr(Q, d)°)`, and then of only one, exactly if `1 + X_e D_e` is invertible at every arrow,
loops included. -/
theorem locus_universal {B : Type*} [CommRing B] [Algebra k B] (G : Q.MatrixFamily d B) :
    (∀ e, IsUnit (1 + startProduct G e).det) ↔
      ∃! φ : FramedLocusRing k Q d →ₐ[k] B,
        ∀ x i j, φ (FramedLocusRing.gen k Q d x i j) = G x i j := by
  constructor
  · intro h
    let f : MvPolynomial (Q.Entry d) k →ₐ[k] B :=
      MvPolynomial.aeval fun e : Q.Entry d => G e.1 e.2.1 e.2.2
    have hu : IsUnit (f (locusDeterminant k Q d)) :=
      (aeval_locusDeterminant f G fun x i j => MvPolynomial.aeval_X _ _).2 h
    refine ⟨(IsLocalization.Away.liftAlgHom (S := Localization.Away (locusDeterminant k Q d))
      (locusDeterminant k Q d) (f := f) hu).comp toAway.toAlgHom, fun x i j => ?_, fun φ hφ => ?_⟩
    · exact (IsLocalization.Away.lift_eq (S := Localization.Away (locusDeterminant k Q d)) _ hu
        _).trans (MvPolynomial.aeval_X _ _)
    · refine AlgHom.ext fun z => ?_
      have key : φ.comp toAway.symm.toAlgHom =
          IsLocalization.Away.liftAlgHom (S := Localization.Away (locusDeterminant k Q d))
            (locusDeterminant k Q d) (f := f) hu := by
        refine IsLocalization.algHom_ext (Submonoid.powers (locusDeterminant k Q d)) ?_
        refine MvPolynomial.algHom_ext fun e => ?_
        exact (hφ e.1 e.2.1 e.2.2).trans
          (((IsLocalization.Away.lift_eq (S := Localization.Away (locusDeterminant k Q d)) _ hu
            _).trans (MvPolynomial.aeval_X (fun e : Q.Entry d => G e.1 e.2.1 e.2.2) e)).symm)
      exact DFunLike.congr_fun key z
  · rintro ⟨φ, hφ, -⟩
    have hu : IsUnit (algebraMap (MvPolynomial (Q.Entry d) k)
        (Localization.Away (locusDeterminant k Q d)) (locusDeterminant k Q d)) :=
      IsLocalization.Away.algebraMap_isUnit _
    exact (aeval_locusDeterminant ((φ.comp toAway.symm.toAlgHom).comp
      (IsScalarTower.toAlgHom k _ _)) G hφ).1 (hu.map (φ.comp toAway.symm.toAlgHom))

/-- `O(GL_N × GL_N)` is the localisation of the polynomial ring. -/
def pairToAway (N : ℕ) :
    GlPairCoordinateRing k N ≃ₐ[k] Localization.Away (glPairDeterminant k N) :=
  AlgEquiv.refl

/-- Two matrices are the values of a homomorphism out of `O(GL_N × GL_N)`, and then of only one,
exactly if both are invertible. -/
theorem glPair_universal {N : ℕ} {B : Type*} [CommRing B] [Algebra k B]
    (A D : Matrix (Fin N) (Fin N) B) :
    IsUnit A ∧ IsUnit D ↔
      ∃! φ : GlPairCoordinateRing k N →ₐ[k] B, ∀ i j,
        φ (GlPairCoordinateRing.gen k N (.inl 0) i j) = A i j ∧
          φ (GlPairCoordinateRing.gen k N (.inr 0) i j) = D i j := by
  let E := oneLoop.Entry fun _ => N
  let v : E → B := fun e => match e with
    | ⟨.inl _, i, j⟩ => A i j
    | ⟨.inr _, i, j⟩ => D i j
  have hd : ∀ f : MvPolynomial E k →ₐ[k] B,
      (∀ i j, f (MvPolynomial.X ⟨.inl 0, (i, j)⟩) = A i j ∧
        f (MvPolynomial.X ⟨.inr 0, (i, j)⟩) = D i j) →
      (IsUnit (f (glPairDeterminant k N)) ↔ IsUnit A ∧ IsUnit D) := fun f hf => by
    rw [glPairDeterminant, map_mul, IsUnit.mul_iff, AlgHom.map_det, AlgHom.map_det,
      Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
    congr! <;> first
      | exact Matrix.ext fun i j => (hf i j).1
      | exact Matrix.ext fun i j => (hf i j).2
  constructor
  · intro h
    have hu : IsUnit ((MvPolynomial.aeval v) (glPairDeterminant k N)) :=
      (hd (MvPolynomial.aeval v) fun i j =>
        ⟨MvPolynomial.aeval_X _ _, MvPolynomial.aeval_X _ _⟩).2 h
    refine ⟨(IsLocalization.Away.liftAlgHom (S := Localization.Away (glPairDeterminant k N))
      (glPairDeterminant k N) (f := MvPolynomial.aeval v) hu).comp (pairToAway N).toAlgHom,
      fun i j => ⟨?_, ?_⟩, fun φ hφ => ?_⟩
    · exact (IsLocalization.Away.lift_eq (S := Localization.Away (glPairDeterminant k N)) _ hu
        _).trans (MvPolynomial.aeval_X _ _)
    · exact (IsLocalization.Away.lift_eq (S := Localization.Away (glPairDeterminant k N)) _ hu
        _).trans (MvPolynomial.aeval_X _ _)
    · refine AlgHom.ext fun z => ?_
      have key : φ.comp (pairToAway N).symm.toAlgHom =
          IsLocalization.Away.liftAlgHom (S := Localization.Away (glPairDeterminant k N))
            (glPairDeterminant k N) (f := MvPolynomial.aeval v) hu := by
        refine IsLocalization.algHom_ext (Submonoid.powers (glPairDeterminant k N)) ?_
        refine MvPolynomial.algHom_ext fun e => ?_
        refine Eq.trans ?_ ((IsLocalization.Away.lift_eq
          (S := Localization.Away (glPairDeterminant k N)) _ hu _).trans
            (MvPolynomial.aeval_X v e)).symm
        obtain ⟨e | e, i, j⟩ := e <;> obtain rfl : e = (0 : Fin 1) := Subsingleton.elim _ _
        · exact (hφ i j).1
        · exact (hφ i j).2
      exact DFunLike.congr_fun key z
  · rintro ⟨φ, hφ, -⟩
    have hu : IsUnit (algebraMap (MvPolynomial E k)
        (Localization.Away (glPairDeterminant k N)) (glPairDeterminant k N)) :=
      IsLocalization.Away.algebraMap_isUnit _
    exact (hd ((φ.comp (pairToAway N).symm.toAlgHom).comp (IsScalarTower.toAlgHom k _ _)) hφ).1
      (hu.map (φ.comp (pairToAway N).symm.toAlgHom))

end Universal

section Points

variable {K : Type*} [Field K]

/-- The points of `M_fr(Q, d)°` over a field are the representations of the double with
`det (1 + e^∨ e) ≠ 0` for every arrow `e`, the composite on row vectors being `u ↦ u X D`. -/
theorem locus_points {Q : SourceTargetQuiver} [Fintype Q.I₁] {d : Q.I₀ → ℕ}
    (G : Q.MatrixFamily d K) :
    (∃ φ : FramedLocusRing K Q d →ₐ[K] K,
      ∀ x i j, φ (FramedLocusRing.gen K Q d x i j) = G x i j) ↔
      ∀ e, (1 + startProduct G e).det ≠ 0 := by
  simp only [← isUnit_iff_ne_zero]
  refine ⟨fun ⟨φ, hφ⟩ e => ?_, fun h => ((locus_universal G).1 h).exists⟩
  exact (aeval_locusDeterminant ((φ.comp toAway.symm.toAlgHom).comp
    (IsScalarTower.toAlgHom K _ _)) G hφ).1
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (locusDeterminant K Q d))
        (locusDeterminant K Q d)).map (φ.comp toAway.symm.toAlgHom)) e

/-- For a loop on a line the locus is `1 + a b ≠ 0`: `(0, 0)` and `(2, 3)` lie in it and
`(1, -1)` does not. -/
theorem loop_values (a b : ℂ) :
    (∃ φ : FramedLocusRing ℂ oneLoop (fun _ => 1) →ₐ[ℂ] ℂ,
      φ (FramedLocusRing.gen ℂ oneLoop (fun _ => 1) (.inl 0) 0 0) = a ∧
        φ (FramedLocusRing.gen ℂ oneLoop (fun _ => 1) (.inr 0) 0 0) = b) ↔ 1 + a * b ≠ 0 := by
  let G : oneLoop.MatrixFamily (fun _ => 1) ℂ := fun x =>
    Matrix.of fun _ _ => Sum.elim (fun _ => a) (fun _ => b) x
  have h := locus_points (K := ℂ) G
  have hG : (∀ e, (1 + startProduct G e).det ≠ 0) ↔ 1 + a * b ≠ 0 := by
    simp [G, startProduct, Matrix.mul_apply]
  rw [hG] at h
  refine Iff.trans ⟨fun ⟨φ, ha, hb⟩ => ⟨φ, fun x i j => ?_⟩,
    fun ⟨φ, hφ⟩ => ⟨φ, hφ (.inl 0) 0 0, hφ (.inr 0) 0 0⟩⟩ h
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rcases x with e | e <;> obtain rfl : e = (0 : Fin 1) := Subsingleton.elim _ _
  exacts [ha, hb]

/-- The point `(1, -1)` is outside, `(0, 0)` and `(2, 3)` are inside. -/
theorem loop_examples :
    (¬ ∃ φ : FramedLocusRing ℂ oneLoop (fun _ => 1) →ₐ[ℂ] ℂ,
      φ (FramedLocusRing.gen ℂ oneLoop (fun _ => 1) (.inl 0) 0 0) = 1 ∧
        φ (FramedLocusRing.gen ℂ oneLoop (fun _ => 1) (.inr 0) 0 0) = -1) ∧
    (∃ φ : FramedLocusRing ℂ oneLoop (fun _ => 1) →ₐ[ℂ] ℂ,
      φ (FramedLocusRing.gen ℂ oneLoop (fun _ => 1) (.inl 0) 0 0) = 0 ∧
        φ (FramedLocusRing.gen ℂ oneLoop (fun _ => 1) (.inr 0) 0 0) = 0) ∧
    ∃ φ : FramedLocusRing ℂ oneLoop (fun _ => 1) →ₐ[ℂ] ℂ,
      φ (FramedLocusRing.gen ℂ oneLoop (fun _ => 1) (.inl 0) 0 0) = 2 ∧
        φ (FramedLocusRing.gen ℂ oneLoop (fun _ => 1) (.inr 0) 0 0) = 3 :=
  ⟨fun h => (loop_values 1 (-1)).1 h (by norm_num), (loop_values 0 0).2 (by norm_num),
    (loop_values 2 3).2 (by norm_num)⟩

/-- For a loop on a plane `X = !![0, 1; 0, 0]`, `D = !![0, 0; t, 0]` lies in the locus exactly for
`t ≠ -1`, though neither matrix is invertible. -/
theorem loop_plane_values (t : ℂ) :
    (∃ φ : FramedLocusRing ℂ oneLoop (fun _ => 2) →ₐ[ℂ] ℂ, ∀ i j,
      φ (FramedLocusRing.gen ℂ oneLoop (fun _ => 2) (.inl 0) i j) = !![(0 : ℂ), 1; 0, 0] i j ∧
        φ (FramedLocusRing.gen ℂ oneLoop (fun _ => 2) (.inr 0) i j) = !![(0 : ℂ), 0; t, 0] i j) ↔
      t ≠ -1 := by
  let G : oneLoop.MatrixFamily (fun _ => 2) ℂ :=
    fun x => Sum.elim (fun _ => !![(0 : ℂ), 1; 0, 0]) (fun _ => !![(0 : ℂ), 0; t, 0]) x
  have h := locus_points (K := ℂ) G
  have hG : (∀ e, (1 + startProduct G e).det ≠ 0) ↔ t ≠ -1 := by
    simp [G, startProduct, Matrix.det_fin_two, add_eq_zero_iff_eq_neg']
  rw [hG] at h
  refine Iff.trans ⟨fun ⟨φ, hφ⟩ => ⟨φ, fun x i j => ?_⟩,
    fun ⟨φ, hφ⟩ => ⟨φ, fun i j => ⟨hφ (.inl 0) i j, hφ (.inr 0) i j⟩⟩⟩ h
  rcases x with e | e <;> obtain rfl : e = (0 : Fin 1) := Subsingleton.elim _ _
  exacts [(hφ i j).1, (hφ i j).2]

/-- The points of `GL_N × GL_N` over a field are the pairs of matrices of nonzero determinant;
for `N = 1`, `(1, -1)` is one and `(0, 0)`, `(1, 0)` are none. -/
theorem glPair_points {N : ℕ} (A D : Matrix (Fin N) (Fin N) K) :
    (A.det ≠ 0 ∧ D.det ≠ 0 ↔ ∃! φ : GlPairCoordinateRing K N →ₐ[K] K, ∀ i j,
        φ (GlPairCoordinateRing.gen K N (.inl 0) i j) = A i j ∧
          φ (GlPairCoordinateRing.gen K N (.inr 0) i j) = D i j) := by
  simp only [← glPair_universal, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem glPair_examples :
    (∃ φ : GlPairCoordinateRing ℂ 1 →ₐ[ℂ] ℂ,
      φ (GlPairCoordinateRing.gen ℂ 1 (.inl 0) 0 0) = 1 ∧
        φ (GlPairCoordinateRing.gen ℂ 1 (.inr 0) 0 0) = -1) ∧
    ¬ ∃ φ : GlPairCoordinateRing ℂ 1 →ₐ[ℂ] ℂ,
      φ (GlPairCoordinateRing.gen ℂ 1 (.inl 0) 0 0) = 1 ∧
        φ (GlPairCoordinateRing.gen ℂ 1 (.inr 0) 0 0) = 0 := by
  constructor
  · obtain ⟨φ, hφ, -⟩ := (glPair_points (K := ℂ) (Matrix.of ![![(1 : ℂ)]])
      (Matrix.of ![![(-1 : ℂ)]])).1 (by simp)
    exact ⟨φ, (hφ 0 0).1, (hφ 0 0).2⟩
  · rintro ⟨φ, -, h⟩
    have hu : IsUnit (φ (GlPairCoordinateRing.gen ℂ 1 (.inr 0) 0 0)) := by
      let A : Matrix (Fin 1) (Fin 1) (GlPairCoordinateRing ℂ 1) :=
        GlPairCoordinateRing.gen ℂ 1 (.inl 0)
      let D : Matrix (Fin 1) (Fin 1) (GlPairCoordinateRing ℂ 1) :=
        GlPairCoordinateRing.gen ℂ 1 (.inr 0)
      have hD : IsUnit D := ((glPair_universal (k := ℂ) A D).2
        ⟨AlgHom.id ℂ _, fun _ _ => ⟨rfl, rfl⟩, fun ψ hψ => ?_⟩).2
      · exact ((Matrix.det_fin_one D) ▸ (Matrix.isUnit_iff_isUnit_det D).1 hD).map φ
      · refine AlgHom.ext fun z => ?_
        have key : ψ.comp (pairToAway 1).symm.toAlgHom = (pairToAway 1).symm.toAlgHom := by
          refine IsLocalization.algHom_ext (Submonoid.powers (glPairDeterminant ℂ 1)) ?_
          refine MvPolynomial.algHom_ext fun e => ?_
          obtain ⟨e | e, i, j⟩ := e <;> obtain rfl : e = (0 : Fin 1) := Subsingleton.elim _ _
          exacts [(hψ i j).1, (hψ i j).2]
        exact DFunLike.congr_fun key z
    rw [h] at hu
    exact not_isUnit_zero hu

/-- The first matrix must be invertible as well: `(0, 1)` is no point of `GL_1 × GL_1`. -/
theorem glPair_first_invertible :
    ¬ ∃ φ : GlPairCoordinateRing ℂ 1 →ₐ[ℂ] ℂ,
      φ (GlPairCoordinateRing.gen ℂ 1 (.inl 0) 0 0) = 0 ∧
        φ (GlPairCoordinateRing.gen ℂ 1 (.inr 0) 0 0) = 1 := by
  rintro ⟨φ, h, -⟩
  let e : Localization.Away (glPairDeterminant ℂ 1) ≃ₐ[ℂ] GlPairCoordinateRing ℂ 1 := AlgEquiv.refl
  let f : MvPolynomial (oneLoop.Entry fun _ => 1) ℂ →ₐ[ℂ] ℂ :=
    (φ.comp e.toAlgHom).comp
      (IsScalarTower.toAlgHom ℂ _ (Localization.Away (glPairDeterminant ℂ 1)))
  have hu : IsUnit (f (glPairDeterminant ℂ 1)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (glPairDeterminant ℂ 1))
      (glPairDeterminant ℂ 1)).map (φ.comp e.toAlgHom)
  have h' : f (MvPolynomial.X ⟨.inl 0, (0, 0)⟩) = 0 := h
  simp [glPairDeterminant] at hu
  exact hu.1 h'

end Points

section Comparison

variable {Q : SourceTargetQuiver} [DecidableEq Q.I₀] [Fintype Q.I₁] {d : Q.I₀ → ℕ}

/-- Without loops `O(M_fr(Q, d)°)` is `FramedCoordinateRing`. -/
theorem loopless_agrees (hQ : ∀ e, Q.s e ≠ Q.t e) :
    ∃ c : FramedLocusRing ℂ Q d ≃ₐ[ℂ] FramedCoordinateRing ℂ Q d, ∀ x i j,
      c (FramedLocusRing.gen ℂ Q d x i j) = FramedCoordinateRing.gen ℂ Q d x i j := by
  obtain ⟨c, hc⟩ := QuiverFrobenius.exists_awayCongr
    (f := locusDeterminant ℂ Q d) (g := framedDeterminant ℂ Q d) (by
      simp only [locusDeterminant, framedDeterminant, sourceFactor, targetFactor,
        dif_neg (hQ _), one_smul]
      rfl)
  exact ⟨c, fun x i j => hc _⟩

/-- For one loop `O(GL_N × GL_N)` is `FramedCoordinateRing`. -/
theorem glPair_agrees (N : ℕ) :
    ∃ c : GlPairCoordinateRing ℂ N ≃ₐ[ℂ] FramedCoordinateRing ℂ oneLoop (fun _ => N), ∀ x i j,
      c (GlPairCoordinateRing.gen ℂ N x i j) =
        FramedCoordinateRing.gen ℂ oneLoop (fun _ => N) x i j := by
  obtain ⟨c, hc⟩ := QuiverFrobenius.exists_awayCongr
    (f := glPairDeterminant ℂ N) (g := framedDeterminant ℂ oneLoop fun _ => N) (by
      simp [framedDeterminant, glPairDeterminant, sourceFactor, targetFactor])
  exact ⟨c, fun x i j => hc _⟩

/-- At a loop the locus is not `GL_1 × GL_1`: no isomorphism fixes the coordinates. -/
theorem loop_differs :
    ¬ ∃ c : GlPairCoordinateRing ℂ 1 ≃ₐ[ℂ] FramedLocusRing ℂ oneLoop (fun _ => 1), ∀ x i j,
      c (GlPairCoordinateRing.gen ℂ 1 x i j) =
        FramedLocusRing.gen ℂ oneLoop (fun _ => 1) x i j := by
  rintro ⟨c, hc⟩
  obtain ⟨φ, h1, h2⟩ := glPair_examples.1
  refine loop_examples.1 ⟨φ.comp c.symm.toAlgHom, ?_, ?_⟩ <;>
    simpa [← hc] using by assumption

/-- The chart: an injective homomorphism from `O(M_fr(Q, d)°)` to the ring of `GL_N × GL_N` at
the loops, equivariant for natural actions. -/
theorem locus_chart :
    ∃ (σ : GlModuleAlgebra d (FramedLocusRing ℂ Q d))
      (σ' : GlModuleAlgebra d (FramedCoordinateRing ℂ Q d))
      (χ : FramedLocusRing ℂ Q d →ₐ[ℂ] FramedCoordinateRing ℂ Q d),
      IsNaturalAction (FramedLocusRing.gen ℂ Q d) σ ∧
      IsNaturalAction (FramedCoordinateRing.gen ℂ Q d) σ' ∧ Function.Injective χ ∧
        ∀ w h z, χ ((σ.atVertex w).act h z) = (σ'.atVertex w).act h (χ z) := by
  obtain ⟨σ, χ, hσ, hχ, he, -⟩ := QuiverFrobenius.exists_locusChart (Q := Q) (d := d)
  exact ⟨σ, _, χ, hσ, QuiverFrobenius.isNaturalAction_framedAction, hχ, he⟩

end Comparison

end QuantumGroup.FramedLocusSanity

end
