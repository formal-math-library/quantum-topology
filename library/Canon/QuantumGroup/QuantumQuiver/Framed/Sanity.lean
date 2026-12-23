/-
Tests for the coordinate rings of the framed representation spaces of a quiver.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.LoopDeterminant
import Canon.QuantumGroup.QuantumQuiver.Framed
import Canon.QuantumGroup.QuantumQuiver.FramedLocus
import Canon.QuantumGroup.QuantumQuiver.Sanity
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Tests for `O(M_fr(Q, d))` and `O(M_fr(Q, d)°)`

The universal property of the polynomial ring; the complex points of the open locus for one arrow
between lines (`1 + a b ≠ 0`) and for one loop on a line (`a ≠ 0`, `b ≠ 0`); the invertibility of
the moment map factors; the points over a field for every quiver, the agreement at loops with
the characters of `D_1(N)°`, and the pairs of matrices as the points of one arrow; the points as
linear maps of the doubled quiver; the literal locus without loops, and its relation to the
loop locus, of whose ring this one is a localisation.
-/

noncomputable section

namespace QuantumGroup.FramedSanity

open SourceTargetQuiver Matrix
open scoped Kronecker

variable {k : Type*} [CommRing k] {Q : SourceTargetQuiver} {d : Q.I₀ → ℕ}

/-- `O(M_fr(Q, d))` is the polynomial ring on the matrix entries. -/
def toPolynomial : QuiverCoordinateRing k Q d ≃ₐ[k] MvPolynomial (Q.Entry d) k :=
  AlgEquiv.refl

/-- `O(M_fr(Q, d)°)` is the localisation of the polynomial ring. -/
def toAway [DecidableEq Q.I₀] [Fintype Q.I₁] :
    FramedCoordinateRing k Q d ≃ₐ[k] Localization.Away (framedDeterminant k Q d) :=
  AlgEquiv.refl

/-- A family of matrices over a commutative algebra is the family of values of exactly one
homomorphism out of `O(M_fr(Q, d))`. -/
theorem coordinateRing_universal {B : Type*} [CommRing B] [Algebra k B] (G : Q.MatrixFamily d B) :
    ∃! φ : QuiverCoordinateRing k Q d →ₐ[k] B,
      ∀ x i j, φ (QuiverCoordinateRing.gen k Q d x i j) = G x i j := by
  let f : MvPolynomial (Q.Entry d) k →ₐ[k] B :=
    MvPolynomial.aeval fun e : Q.Entry d => G e.1 e.2.1 e.2.2
  refine ⟨f.comp toPolynomial.toAlgHom, fun x i j => ?_, fun φ h => ?_⟩
  · exact MvPolynomial.aeval_X _ (⟨x, (i, j)⟩ : Q.Entry d)
  · have h' : φ.comp toPolynomial.symm.toAlgHom = f :=
      MvPolynomial.algHom_ext fun e =>
        (h e.1 e.2.1 e.2.2).trans (MvPolynomial.aeval_X (fun e : Q.Entry d => G e.1 e.2.1 e.2.2) e).symm
    ext z
    exact DFunLike.congr_fun h' (toPolynomial z)

/-- The coordinate functions of one arrow are Mathlib's matrix of variables: an injective
homomorphism from the polynomials in the entries of this matrix sends it to them. -/
theorem exists_map_mvPolynomialX (x : Q.I₁ ⊕ Q.I₁) :
    ∃ φ : MvPolynomial (Fin (d (Q.doubledSource x)) × Fin (d (Q.doubledTarget x))) k →ₐ[k]
        QuiverCoordinateRing k Q d,
      Function.Injective φ ∧
        (mvPolynomialX _ _ k).map φ = QuiverCoordinateRing.gen k Q d x :=
  let ι (p : Fin (d (Q.doubledSource x)) × Fin (d (Q.doubledTarget x))) : Q.Entry d := ⟨x, p⟩
  have hι : Function.Injective ι := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  ⟨toPolynomial.symm.toAlgHom.comp (MvPolynomial.rename ι),
    toPolynomial.symm.injective.comp (MvPolynomial.rename_injective ι hι),
    Matrix.ext fun i j => MvPolynomial.rename_X ι (i, j)⟩

section Naturality

variable [DecidableEq Q.I₀] {B C : Type*} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
  (f : B →ₐ[k] C)

/-- The determinants of the moment map factors are carried along a homomorphism. -/
theorem det_factor_map (G : Q.MatrixFamily d B) (e : Q.I₁) :
    f (sourceFactor (1 : k) G e).det = (sourceFactor (1 : k) (fun x => (G x).map f) e).det ∧
      f (targetFactor (1 : k) G e).det = (targetFactor (1 : k) (fun x => (G x).map f) e).det := by
  constructor <;> rw [AlgHom.map_det] <;> congr 1 <;> simp only [sourceFactor, targetFactor] <;>
    split_ifs with h
  all_goals first
    | rfl
    | ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        map_add, map_smul]
      congr 1
      · rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
      · exact congrArg ((1 : k) • ·) (congrFun (congrFun (Matrix.map_mul (f := f)) i) j)

end Naturality

/-- The determinants of the two moment map factors of every arrow are invertible in
`O(M_fr(Q, d)°)`. -/
theorem factors_isUnit [DecidableEq Q.I₀] [Fintype Q.I₁] (e : Q.I₁) :
    IsUnit (sourceFactor (1 : k) (FramedCoordinateRing.gen k Q d) e).det ∧
      IsUnit (targetFactor (1 : k) (FramedCoordinateRing.gen k Q d) e).det := by
  let f : MvPolynomial (Q.Entry d) k →ₐ[k] FramedCoordinateRing k Q d :=
    toAway.symm.toAlgHom.comp (IsScalarTower.toAlgHom k _ _)
  have h : IsUnit (f (framedDeterminant k Q d)) :=
    (IsLocalization.Away.algebraMap_isUnit (framedDeterminant k Q d)).map toAway.symm
  unfold framedDeterminant at h
  rw [map_prod, IsUnit.prod_iff] at h
  have he := h e (Finset.mem_univ e)
  rw [map_mul, IsUnit.mul_iff, (det_factor_map f _ e).1, (det_factor_map f _ e).2] at he
  exact he

/-- The points of the open locus for one arrow between lines are the pairs with `1 + a b ≠ 0`. -/
theorem arrow_points (a b : ℂ) :
    (∃ φ : FramedCoordinateRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ] ℂ,
      φ (FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inl 0) 0 0) = a ∧
        φ (FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inr 0) 0 0) = b) ↔
      1 + a * b ≠ 0 := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    have h := factors_isUnit (k := ℂ) (Q := oneArrow) (d := fun _ => 1) 0
    simpa [sourceFactor, targetFactor, Matrix.det_fin_one, Matrix.mul_apply] using h.1.map φ
  · intro hab
    let v : oneArrow.Entry (fun _ => 1) → ℂ := fun e => Sum.elim (fun _ => a) (fun _ => b) e.1
    have hu : IsUnit ((MvPolynomial.aeval v) (framedDeterminant ℂ oneArrow (fun _ => 1))) := by
      simp [framedDeterminant, sourceFactor, targetFactor, Matrix.mul_apply,
        v, mul_comm b a, hab]
    let ψ := IsLocalization.Away.liftAlgHom (S := Localization.Away
      (framedDeterminant ℂ oneArrow (fun _ => 1))) (framedDeterminant ℂ oneArrow (fun _ => 1))
      (f := MvPolynomial.aeval v) hu
    refine ⟨ψ.comp (toAway (k := ℂ) (Q := oneArrow) (d := fun _ => 1)).toAlgHom, ?_, ?_⟩ <;>
      exact (IsLocalization.Away.lift_eq
        (S := Localization.Away (framedDeterminant ℂ oneArrow (fun _ => 1))) _ hu _).trans
          (MvPolynomial.aeval_X v _)

/-- The points of the open locus for one loop on a line are the pairs of nonzero numbers. -/
theorem loop_points (a b : ℂ) :
    (∃ φ : FramedCoordinateRing ℂ oneLoop (fun _ => 1) →ₐ[ℂ] ℂ,
      φ (FramedCoordinateRing.gen ℂ oneLoop (fun _ => 1) (.inl 0) 0 0) = a ∧
        φ (FramedCoordinateRing.gen ℂ oneLoop (fun _ => 1) (.inr 0) 0 0) = b) ↔
      a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    have h := factors_isUnit (k := ℂ) (Q := oneLoop) (d := fun _ => 1) 0
    simpa [sourceFactor, targetFactor, Matrix.det_fin_one, Matrix.mul_apply] using
      And.intro (h.1.map φ) (h.2.map φ)
  · intro hab
    let v : oneLoop.Entry (fun _ => 1) → ℂ := fun e => Sum.elim (fun _ => a) (fun _ => b) e.1
    have hu : IsUnit ((MvPolynomial.aeval v) (framedDeterminant ℂ oneLoop (fun _ => 1))) := by
      simp [framedDeterminant, sourceFactor, targetFactor,
        v, hab]
    let ψ := IsLocalization.Away.liftAlgHom (S := Localization.Away
      (framedDeterminant ℂ oneLoop (fun _ => 1))) (framedDeterminant ℂ oneLoop (fun _ => 1))
      (f := MvPolynomial.aeval v) hu
    refine ⟨ψ.comp (toAway (k := ℂ) (Q := oneLoop) (d := fun _ => 1)).toAlgHom, ?_, ?_⟩ <;>
      exact (IsLocalization.Away.lift_eq
        (S := Localization.Away (framedDeterminant ℂ oneLoop (fun _ => 1))) _ hu _).trans
          (MvPolynomial.aeval_X v _)

section Points
variable {K : Type*} [Field K] {Q : SourceTargetQuiver} [DecidableEq Q.I₀] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ}

/-- The points of `M_fr(Q, d)°` over a field are the families of matrices at which the
determinants of all the factors are nonzero. -/
theorem framed_points (G : Q.MatrixFamily d K) :
    (∃ φ : FramedCoordinateRing K Q d →ₐ[K] K,
      ∀ x i j, φ (FramedCoordinateRing.gen K Q d x i j) = G x i j) ↔
      ∀ e, (sourceFactor (1 : K) G e).det ≠ 0 ∧ (targetFactor (1 : K) G e).det ≠ 0 := by
  constructor
  · rintro ⟨φ, hφ⟩ e
    obtain ⟨hs, ht⟩ := factors_isUnit (k := K) (Q := Q) (d := d) e
    have hG : (fun x => (FramedCoordinateRing.gen K Q d x).map φ) = G :=
      funext fun x => Matrix.ext fun i j => hφ x i j
    have h := det_factor_map φ (FramedCoordinateRing.gen K Q d) e
    rw [hG] at h
    exact ⟨h.1 ▸ (hs.map φ).ne_zero, h.2 ▸ (ht.map φ).ne_zero⟩
  · intro hG
    let v : Q.Entry d → K := fun e => G e.1 e.2.1 e.2.2
    let f : MvPolynomial (Q.Entry d) K →ₐ[K] K := MvPolynomial.aeval v
    have hu : IsUnit (f (framedDeterminant K Q d)) := by
      rw [framedDeterminant, map_prod, IsUnit.prod_iff]
      intro e _
      rw [map_mul, (det_factor_map f _ e).1, (det_factor_map f _ e).2]
      have hv : (fun x => ((Matrix.of fun i j => MvPolynomial.X (⟨x, (i, j)⟩ : Q.Entry d)) :
          Matrix _ _ (MvPolynomial (Q.Entry d) K)).map f) = G :=
        funext fun x => Matrix.ext fun i j => MvPolynomial.aeval_X v _
      rw [hv]
      exact isUnit_iff_ne_zero.2 (mul_ne_zero (hG e).1 (hG e).2)
    refine ⟨(IsLocalization.Away.liftAlgHom (S := Localization.Away (framedDeterminant K Q d))
      (framedDeterminant K Q d) (f := f) hu).comp toAway.toAlgHom, fun x i j => ?_⟩
    exact (IsLocalization.Away.lift_eq (S := Localization.Away (framedDeterminant K Q d)) _ hu
      _).trans (MvPolynomial.aeval_X v _)

end Points

/-- For one loop at any `N` the open locus is `GL_N × GL_N`, and these are also the characters of
`D_q(N)°` at `q = 1`: the localised loop algebra quantises this locus. -/
theorem loop_points_general (N : ℕ) (G : oneLoop.MatrixFamily (fun _ => N) ℂ) :
    ((∃ φ : FramedCoordinateRing ℂ oneLoop (fun _ => N) →ₐ[ℂ] ℂ,
        ∀ x i j, φ (FramedCoordinateRing.gen ℂ oneLoop (fun _ => N) x i j) = G x i j) ↔
      (G (.inl 0) : Matrix (Fin N) (Fin N) ℂ).det ≠ 0 ∧
        (G (.inr 0) : Matrix (Fin N) (Fin N) ℂ).det ≠ 0) ∧
    ((∃ φ : LocalizedQuantumQuiverAlgebra (1 : ℂˣ) oneLoop (fun _ => N) →ₐ[ℂ] ℂ,
        ∀ x i j, φ (LocalizedQuantumQuiverAlgebra.gen (1 : ℂˣ) oneLoop (fun _ => N) x i j) =
          G x i j) ↔
      (G (.inl 0) : Matrix (Fin N) (Fin N) ℂ).det ≠ 0 ∧
        (G (.inr 0) : Matrix (Fin N) (Fin N) ℂ).det ≠ 0) := by
  refine ⟨⟨fun h => ?_, fun h => (framed_points G).2 fun e => ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [sourceFactor, targetFactor] using (framed_points G).1 h 0
  · obtain rfl : e = (0 : Fin 1) := Subsingleton.elim _ _
    simpa [sourceFactor, targetFactor] using h
  · rintro ⟨φ, hφ⟩
    obtain ⟨hs, ht⟩ := QuantumQuiverSanity.factors_isUnit (1 : ℂˣ) (Q := oneLoop)
      (d := fun _ => N) 0
    have hs' := (hs.map φ.mapMatrix).map Matrix.detMonoidHom
    have ht' := (ht.map φ.mapMatrix).map Matrix.detMonoidHom
    rw [AlgHom.mapMatrix_apply, QuantumQuiverSanity.sourceFactor_map] at hs'
    rw [AlgHom.mapMatrix_apply, QuantumQuiverSanity.targetFactor_map] at ht'
    have hG : (fun x => (LocalizedQuantumQuiverAlgebra.gen (1 : ℂˣ) oneLoop (fun _ => N) x).map φ) =
        G := funext fun x => Matrix.ext fun i j => hφ x i j
    rw [hG] at hs' ht'
    exact ⟨by simpa [sourceFactor] using hs'.ne_zero,
      by simpa [targetFactor] using ht'.ne_zero⟩
  · rintro ⟨hA, hD⟩
    refine QuantumQuiverSanity.exists_localized_hom (1 : ℂˣ) G
      (fun e => (sourceFactor (0 : ℂ) G e)⁻¹) (fun e => (targetFactor (0 : ℂ) G e)⁻¹) ?_
    intro a b hab
    have hu : ∀ e : oneLoop.I₁, IsUnit (sourceFactor (0 : ℂ) G e).det ∧
        IsUnit (targetFactor (0 : ℂ) G e).det := fun e => by
      obtain rfl : e = (0 : Fin 1) := Subsingleton.elim _ _
      simpa [sourceFactor, targetFactor, isUnit_iff_ne_zero] using And.intro hA hD
    rcases hab with (⟨e, he, h⟩ | ⟨e, he, -⟩ | ⟨x, y, hxy, -⟩) | ⟨e, h⟩
    · rcases h with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ <;>
        refine congrFun (congrFun ?_ i) j <;>
        simp [QuantumQuiverSanity.glRMatrix_one, ← Matrix.mul_kronecker_mul,
          Matrix.submatrix_one _ Prod.swap_injective] <;> rfl
    · exact absurd rfl he
    · exact absurd hxy (by simp [Fin.fin_one_eq_zero])
    · rcases h with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
          ⟨i, j, rfl, rfl⟩ <;>
        simp [Matrix.mul_nonsing_inv _ (hu e).1, Matrix.nonsing_inv_mul _ (hu e).1,
          Matrix.mul_nonsing_inv _ (hu e).2, Matrix.nonsing_inv_mul _ (hu e).2]

/-- At a loop the locus is not the one where `1 + D A` is invertible: `(1, -1)` is in it
though `1 + D A = 0`, and `(0, 0)` is not though `1 + D A = 1`. -/
theorem loop_locus_values :
    (∃ φ : FramedCoordinateRing ℂ oneLoop (fun _ => 1) →ₐ[ℂ] ℂ,
      φ (FramedCoordinateRing.gen ℂ oneLoop (fun _ => 1) (.inl 0) 0 0) = 1 ∧
        φ (FramedCoordinateRing.gen ℂ oneLoop (fun _ => 1) (.inr 0) 0 0) = -1) ∧
    ¬ ∃ φ : FramedCoordinateRing ℂ oneLoop (fun _ => 1) →ₐ[ℂ] ℂ,
      φ (FramedCoordinateRing.gen ℂ oneLoop (fun _ => 1) (.inl 0) 0 0) = 0 ∧
        φ (FramedCoordinateRing.gen ℂ oneLoop (fun _ => 1) (.inr 0) 0 0) = 0 :=
  ⟨(loop_points 1 (-1)).2 ⟨one_ne_zero, neg_ne_zero.2 one_ne_zero⟩,
    fun h => ((loop_points 0 0).1 h).1 rfl⟩

/-- The points of `M_fr(Q, d)` for one arrow from dimension `N` to dimension `M` are the pairs of
an `N × M` and an `M × N` matrix, each pair of exactly one point: `2 N M` free coordinates. -/
theorem coordinateRing_points (N M : ℕ) :
    Function.Bijective fun φ : QuiverCoordinateRing ℂ oneArrow ![N, M] →ₐ[ℂ] ℂ =>
      (((QuiverCoordinateRing.gen ℂ oneArrow ![N, M] (.inl 0)).map φ :
          Matrix (Fin N) (Fin M) ℂ),
        ((QuiverCoordinateRing.gen ℂ oneArrow ![N, M] (.inr 0)).map φ :
          Matrix (Fin M) (Fin N) ℂ)) := by
  refine ⟨fun φ ψ h => ?_, fun p => ?_⟩
  · obtain ⟨χ, -, hχ⟩ := coordinateRing_universal (k := ℂ) (B := ℂ)
      fun x => (QuiverCoordinateRing.gen ℂ oneArrow ![N, M] x).map φ
    refine (hχ φ fun _ _ _ => rfl).trans (hχ ψ fun x i j => ?_).symm
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    rcases x with e | e <;> obtain rfl : e = (0 : Fin 1) := Subsingleton.elim _ _
    · exact (congrFun (congrFun h1 i) j).symm
    · exact (congrFun (congrFun h2 i) j).symm
  · let G : oneArrow.MatrixFamily ![N, M] ℂ := fun x => match x with
      | .inl e => (Subsingleton.elim (0 : Fin 1) e) ▸ p.1
      | .inr e => (Subsingleton.elim (0 : Fin 1) e) ▸ p.2
    obtain ⟨φ, hφ, -⟩ := coordinateRing_universal (k := ℂ) G
    exact ⟨φ, Prod.ext (Matrix.ext (hφ (.inl 0))) (Matrix.ext (hφ (.inr 0)))⟩

/-- The points of `M_fr(Q, d)` over a field are the representations of the double of `Q`: for
every arrow `a : r → c` a linear map from the space at `r` to that at `c`, `u ↦ u P` on the matrix
`P` of coordinates. -/
theorem points_linearMaps {K : Type*} [Field K] {Q : SourceTargetQuiver} {d : Q.I₀ → ℕ} :
    Function.Bijective fun φ : QuiverCoordinateRing K Q d →ₐ[K] K =>
      fun a => Matrix.vecMulLinear ((QuiverCoordinateRing.gen K Q d a).map φ) := by
  refine ⟨fun φ ψ h => ?_, fun f => ?_⟩
  · obtain ⟨χ, -, hχ⟩ := coordinateRing_universal (k := K) (B := K)
      fun x => (QuiverCoordinateRing.gen K Q d x).map φ
    refine (hχ φ fun _ _ _ => rfl).trans (hχ ψ fun x i j => ?_).symm
    have h' := congrFun (LinearMap.congr_fun (congrFun h x) (Pi.single i 1)) j
    simpa [Matrix.vecMulLinear_apply] using h'.symm
  · obtain ⟨φ, hφ, -⟩ := coordinateRing_universal (k := K)
      (fun a => LinearMap.toMatrixRight' (f a))
    refine ⟨φ, funext fun a => ?_⟩
    have h : (QuiverCoordinateRing.gen K Q d a).map φ = LinearMap.toMatrixRight' (f a) :=
      Matrix.ext (hφ a)
    show Matrix.vecMulLinear _ = _
    rw [h]
    exact LinearMap.toMatrixRight'.symm_apply_apply (f a)

/-- For an arrow from a plane to a space of dimension three the reverse arrow goes back and is
independent of the arrow: a point may send `ℂ²` to `ℂ³` by zero and the third basis vector of
`ℂ³` to the second one of `ℂ²`. -/
theorem reverse_orientation :
    ∃ φ : QuiverCoordinateRing ℂ oneArrow ![2, 3] →ₐ[ℂ] ℂ,
      (∀ i j, φ (QuiverCoordinateRing.gen ℂ oneArrow ![2, 3] (.inl 0) i j) = 0) ∧
        φ (QuiverCoordinateRing.gen ℂ oneArrow ![2, 3] (.inr 0) (2 : Fin 3) (1 : Fin 2)) = 1 := by
  let G : oneArrow.MatrixFamily ![2, 3] ℂ := fun x =>
    Matrix.of fun i j => Sum.elim (fun _ => 0) (fun _ => 1) x
  obtain ⟨φ, hφ, -⟩ := coordinateRing_universal (k := ℂ) G
  exact ⟨φ, fun i j => hφ (.inl 0) i j, hφ (.inr 0) _ _⟩

/-- For an arrow from dimension `N` to dimension `M` a point is a linear map `K^N → K^M`, read on
the arrow, and one back `K^M → K^N`, read on its reverse, each pair once. -/
theorem arrow_linearMaps {K : Type*} [Field K] (N M : ℕ) :
    Function.Bijective fun φ : QuiverCoordinateRing K oneArrow ![N, M] →ₐ[K] K =>
      ((Matrix.vecMulLinear ((QuiverCoordinateRing.gen K oneArrow ![N, M] (.inl 0)).map φ) :
          (Fin N → K) →ₗ[K] Fin M → K),
        (Matrix.vecMulLinear ((QuiverCoordinateRing.gen K oneArrow ![N, M] (.inr 0)).map φ) :
          (Fin M → K) →ₗ[K] Fin N → K)) := by
  let e : (∀ x : oneArrow.I₁ ⊕ oneArrow.I₁, (Fin (![N, M] (oneArrow.doubledSource x)) → K) →ₗ[K]
      Fin (![N, M] (oneArrow.doubledTarget x)) → K) ≃
      ((Fin N → K) →ₗ[K] Fin M → K) × ((Fin M → K) →ₗ[K] Fin N → K) :=
    { toFun := fun f => (f (.inl 0), f (.inr 0))
      invFun := fun p x => match x with
        | .inl a => (Subsingleton.elim (0 : Fin 1) a) ▸ p.1
        | .inr a => (Subsingleton.elim (0 : Fin 1) a) ▸ p.2
      left_inv := fun f => funext fun x => by
        rcases x with a | a <;> obtain rfl : a = (0 : Fin 1) := Subsingleton.elim _ _ <;> rfl
      right_inv := fun p => rfl }
  exact e.bijective.comp (points_linearMaps (K := K) (Q := oneArrow) (d := ![N, M]))

/-- For a loop a point is a pair of endomorphisms of `K^N`. -/
theorem loop_linearMaps {K : Type*} [Field K] (N : ℕ) :
    Function.Bijective fun φ : QuiverCoordinateRing K oneLoop (fun _ => N) →ₐ[K] K =>
      ((Matrix.vecMulLinear ((QuiverCoordinateRing.gen K oneLoop (fun _ => N) (.inl 0)).map φ) :
          Module.End K (Fin N → K)),
        (Matrix.vecMulLinear ((QuiverCoordinateRing.gen K oneLoop (fun _ => N) (.inr 0)).map φ) :
          Module.End K (Fin N → K))) := by
  let e : (∀ x : oneLoop.I₁ ⊕ oneLoop.I₁, (Fin N → K) →ₗ[K] Fin N → K) ≃
      Module.End K (Fin N → K) × Module.End K (Fin N → K) :=
    { toFun := fun f => (f (.inl 0), f (.inr 0))
      invFun := fun p x => Sum.elim (fun _ => p.1) (fun _ => p.2) x
      left_inv := fun f => funext fun x => by
        rcases x with a | a <;> obtain rfl : a = (0 : Fin 1) := Subsingleton.elim _ _ <;> rfl
      right_inv := fun p => rfl }
  exact e.bijective.comp (points_linearMaps (K := K) (Q := oneLoop) (d := fun _ => N))

/-- Without loops the open locus is the one of the source's moment map: `det (1 + e^∨ e) ≠ 0` at
the start of every arrow `e`, the composite on row vectors being `u ↦ u X D`. -/
theorem loopless_points {K : Type*} [Field K] {Q : SourceTargetQuiver} [DecidableEq Q.I₀]
    [Fintype Q.I₁] {d : Q.I₀ → ℕ} (hQ : ∀ e, Q.s e ≠ Q.t e) (G : Q.MatrixFamily d K) :
    (∃ φ : FramedCoordinateRing K Q d →ₐ[K] K,
      ∀ x i j, φ (FramedCoordinateRing.gen K Q d x i j) = G x i j) ↔
      ∀ e,
        let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) K := G (.inl e)
        let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) K := G (.inr e)
        (1 + X * Y).det ≠ 0 := by
  rw [framed_points]
  refine forall_congr' fun e => ?_
  simp only [sourceFactor, targetFactor, dif_neg (hQ e), one_smul]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  exact (Matrix.det_one_add_mul_comm (G (.inr e) : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) K)
    (G (.inl e) : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) K)).trans_ne h

/-- At a loop `(A, D) ↦ (X, X^∨) = (D⁻¹, D (A⁻¹ - 1))` carries `GL_N × GL_N` onto the part of the
locus `det (1 + X^∨ X) ≠ 0` where `X` is invertible, and the commutator `D A⁻¹ D⁻¹ A` to the
moment value `(1 + X^∨ X) (1 + X X^∨)⁻¹`. -/
theorem loop_locus_chart {N : ℕ} (A D : Matrix (Fin N) (Fin N) ℂ) (hA : A.det ≠ 0)
    (hD : D.det ≠ 0) :
    let X := D⁻¹
    let Y := D * (A⁻¹ - 1)
    X.det ≠ 0 ∧ (1 + Y * X).det ≠ 0 ∧ (1 + X * Y)⁻¹ = A ∧ X⁻¹ = D ∧
      (1 + Y * X) * (1 + X * Y)⁻¹ = D * A⁻¹ * D⁻¹ * A := by
  intro X Y
  have hA' : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hD' : IsUnit D.det := isUnit_iff_ne_zero.2 hD
  have hXY : 1 + X * Y = A⁻¹ := by
    simp [X, Y, ← mul_assoc, Matrix.nonsing_inv_mul _ hD']
  have hYX : 1 + Y * X = D * A⁻¹ * D⁻¹ := by
    simp only [X, Y, mul_sub, sub_mul, mul_one, Matrix.mul_nonsing_inv _ hD']
    abel
  have hAi : (A⁻¹).det ≠ 0 := by simpa [Matrix.det_nonsing_inv] using hA
  have hDi : (D⁻¹).det ≠ 0 := by simpa [Matrix.det_nonsing_inv] using hD
  refine ⟨hDi, ?_, ?_, Matrix.nonsing_inv_nonsing_inv _ hD', ?_⟩
  · rw [hYX, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hD hAi) hDi
  · rw [hXY, Matrix.nonsing_inv_nonsing_inv _ hA']
  · rw [hXY, hYX, Matrix.nonsing_inv_nonsing_inv _ hA']

/-- **The ring is `O(M_fr(Q, d)°)[δ⁻¹]`**, for the locus `M_fr(Q, d)°` where `det (1 + X_e^∨ X_e)`
vanishes for no arrow `e`, loops included, and the product `δ` of the determinants of the loops:
its points are the points of this locus at which the matrices of the loops are invertible.  The map
keeps the coordinates of the other arrows, and at a loop `X_e` is the inverse of the second
matrix. -/
theorem isLocalization_locus {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₁]
    {d : Q.I₀ → ℕ} : ∃ χ : FramedLocusRing ℂ Q d →ₐ[ℂ] FramedCoordinateRing ℂ Q d,
      (∀ x, Q.doubledSource x ≠ Q.doubledTarget x →
        (FramedLocusRing.gen ℂ Q d x).map χ = FramedCoordinateRing.gen ℂ Q d x) ∧
      (∀ e, Q.s e = Q.t e →
        let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ :=
          (FramedLocusRing.gen ℂ Q d (.inl e)).map χ
        let D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ :=
          FramedCoordinateRing.gen ℂ Q d (.inr e)
        X * D = 1) ∧
      letI := χ.toRingHom.toAlgebra
      IsLocalization.Away (∏ e, if h : Q.s e = Q.t e then
        Matrix.det (Matrix.of fun i j : Fin (d (Q.s e)) =>
          FramedLocusRing.gen ℂ Q d (.inl e) i (Fin.cast (m := d (Q.t e)) (congrArg d h) j)) else 1)
        (FramedCoordinateRing ℂ Q d) := by
  refine ⟨QuiverFrobenius.locusChart, fun x h => ?_, fun e h => ?_, ?_⟩
  · refine (ShortProofs.QuiverReduction.map_locusChart_gen x).trans ?_
    rcases x with e | e
    · exact dif_neg h
    · exact dif_neg fun h' => h h'.symm
  · have key {r c : Q.I₀} (h : r = c)
        {D : Matrix (Fin (d c)) (Fin (d r)) (FramedCoordinateRing ℂ Q d)}
        (hD : IsUnit (D.submatrix id (Fin.cast (congrArg d h.symm))).det) :
        QuiverFrobenius.chartFst h D * D = 1 := by
      subst h
      exact nonsing_inv_mul _ (by simpa using hD)
    have hD := (QuiverFrobenius.isUnit_det_factor_gen (Q := Q) (d := d) e).2
    rw [targetFactor, dif_pos h] at hD
    intro X D
    rw [show X = _ from (ShortProofs.QuiverReduction.map_locusChart_gen (.inl e)).trans (dif_pos h)]
    exact key h hD
  let := (QuiverFrobenius.locusChart (Q := Q) (d := d)).toRingHom.toAlgebra
  refine ⟨?_, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    exact (map_pow (QuiverFrobenius.locusChart (Q := Q) (d := d)) _ n).symm ▸
      ShortProofs.QuiverReduction.isUnit_locusChart_loopDeterminant.pow n
  · obtain ⟨w, n, h⟩ := ShortProofs.QuiverReduction.exists_locusChart_eq z
    refine ⟨(w, ⟨_, n, rfl⟩), Eq.trans ?_ h⟩
    exact (mul_comm _ _).trans (congrArg (· * z)
      (map_pow (QuiverFrobenius.locusChart (Q := Q) (d := d)) _ n))
  · rw [QuiverFrobenius.locusChart_injective h]

/-- At a root of odd order `ℓ` the element `1 + a^ℓ d^ℓ` is no unit of `D_q(1)°`, so the `ℓ`-th
powers of a loop give no map from the locus where `1 + d a` is invertible: there the embedding
goes through the chart of the open part where `a` and `d` are invertible. -/
theorem loop_power_not_unit {ℓ : ℕ} (hℓ : Odd ℓ) (q : ℂˣ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ¬ IsUnit (1 +
      LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 1) (.inl 0) 0 0 ^ ℓ *
        LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 1) (.inr 0) 0 0 ^ ℓ) := by
  have : NeZero ℓ := ⟨hℓ.pos.ne'⟩
  let z : ℂ := ((q : ℂ) ^ 2)⁻¹
  have hz : z ^ ℓ = 1 := by
    simp [z, inv_pow, ← pow_mul, mul_comm 2 ℓ]
    simp [pow_mul, hq.pow_eq_one]
  let a : Matrix (Fin ℓ) (Fin ℓ) ℂ := Matrix.diagonal fun i => -z ^ (i : ℕ)
  let b : Matrix (Fin ℓ) (Fin ℓ) ℂ := Matrix.of fun i j => if j = i + 1 then 1 else 0
  have hab : a * b = (q : ℂ) ^ 2 • (b * a) := by
    ext i j
    simp only [a, b, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply]
    rcases eq_or_ne j (i + 1) with rfl | h
    · have e : z ^ ((i + 1 : Fin ℓ) : ℕ) = z * z ^ (i : ℕ) := by
        rw [← pow_succ', pow_eq_pow_mod _ hz, pow_eq_pow_mod ((i : ℕ) + 1) hz]
        simp [Fin.val_add, Nat.add_mod]
      simp [e, z, ← mul_assoc]
    · simp [h]
  have ha : IsUnit a.det := by
    simp [a, Matrix.det_diagonal, Finset.prod_ne_zero_iff, z]
  have hb : IsUnit b.det := by
    refine Matrix.isUnit_det_of_right_inverse
      (B := Matrix.of fun i j => if i = j + 1 then 1 else 0) ?_
    ext i j
    simp [b, Matrix.mul_apply, Matrix.one_apply, eq_comm (a := j)]
  let G : oneLoop.MatrixFamily (fun _ => 1) (Matrix (Fin ℓ) (Fin ℓ) ℂ) :=
    fun x => Matrix.of fun _ _ => Sum.elim (fun _ => a) (fun _ => b) x
  obtain ⟨φ, hφ⟩ := QuantumQuiverSanity.exists_localized_hom q G
    (fun _ => Matrix.of fun _ _ => a⁻¹) (fun _ => Matrix.of fun _ _ => b⁻¹) (by
      rintro u v ((⟨e, he, h⟩ | ⟨e, he, -⟩ | ⟨x, y, hxy, -⟩) | ⟨e, h⟩)
      · rcases h with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ <;>
          obtain rfl : i = ((0 : Fin 1), (0 : Fin 1)) := Subsingleton.elim _ _ <;>
          obtain rfl : j = ((0 : Fin 1), (0 : Fin 1)) := Subsingleton.elim _ _ <;>
          simp [G, glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
            Algebra.algebraMap_eq_smul_one, smul_smul]
        rw [hab, pow_two]
      · exact absurd rfl he
      · exact absurd hxy (by simp [Fin.fin_one_eq_zero])
      · rcases h with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
            ⟨i, j, rfl, rfl⟩ <;>
          obtain rfl : i = j := @Subsingleton.elim (Fin 1) _ i j <;>
          simp [G, sourceFactor, targetFactor, Matrix.mul_apply,
            Matrix.mul_nonsing_inv _ ha, Matrix.nonsing_inv_mul _ ha,
            Matrix.mul_nonsing_inv _ hb, Matrix.nonsing_inv_mul _ hb])
  intro h
  have h' := h.map φ
  rw [map_add, map_one, map_mul, map_pow, map_pow, hφ, hφ] at h'
  have hA : a ^ ℓ = -1 := by
    rw [Matrix.diagonal_pow, ← Matrix.diagonal_one, Matrix.diagonal_neg]
    congr 1
    funext i
    simp [hℓ.neg_pow, ← pow_right_comm z ℓ, hz]
  have hB : ∀ n, b ^ n *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      have : b *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
        funext i
        simp [b, Matrix.mulVec, dotProduct]
      rw [this, ih]
  obtain ⟨u, hu⟩ := h'
  have hu' : (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) + a ^ ℓ * b ^ ℓ = (u : Matrix (Fin ℓ) (Fin ℓ) ℂ) := by
    simp [hu, G]
  have h0 : (u : Matrix (Fin ℓ) (Fin ℓ) ℂ) *ᵥ (fun _ => 1) = 0 := by
    rw [← hu', hA, neg_one_mul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, hB,
      add_neg_cancel]
  have h1 := congrArg ((↑u⁻¹ : Matrix (Fin ℓ) (Fin ℓ) ℂ) *ᵥ ·) h0
  simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact one_ne_zero (congrFun h1 0)

/-- So with the locus where `1 + a d` is invertible the embedding of Theorem 5.31 does not exist
at a loop: no homomorphism out of its ring takes the two coordinates to the `ℓ`-th powers. -/
theorem loop_locus_no_powers {ℓ : ℕ} (hℓ : Odd ℓ) (q : ℂˣ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ¬ ∃ φ : FramedLocusRing ℂ oneLoop (fun _ => 1) →ₐ[ℂ]
        LocalizedQuantumQuiverAlgebra q oneLoop (fun _ => 1),
      ∀ x, φ (FramedLocusRing.gen ℂ oneLoop (fun _ => 1) x 0 0) =
        LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => 1) x 0 0 ^ ℓ := by
  rintro ⟨φ, hφ⟩
  refine loop_power_not_unit hℓ q hq ?_
  let a := algebraMap (MvPolynomial (oneLoop.Entry fun _ => 1) ℂ)
    (Localization.Away (locusDeterminant ℂ oneLoop fun _ => 1))
  have hd : locusDeterminant ℂ oneLoop (fun _ => 1) =
      (1 + MvPolynomial.X ⟨.inl 0, ((0 : Fin 1), (0 : Fin 1))⟩ *
          MvPolynomial.X ⟨.inr 0, ((0 : Fin 1), (0 : Fin 1))⟩) *
        (1 + MvPolynomial.X ⟨.inr 0, ((0 : Fin 1), (0 : Fin 1))⟩ *
          MvPolynomial.X ⟨.inl 0, ((0 : Fin 1), (0 : Fin 1))⟩) := by
    simp [locusDeterminant, Matrix.mul_apply]
  have h := isUnit_of_mul_isUnit_left <| (congrArg IsUnit ((congrArg a hd).trans (map_mul a _ _))).mp
    (IsLocalization.Away.algebraMap_isUnit _)
  rw [map_add, map_one, map_mul] at h
  have h' : IsUnit (1 + FramedLocusRing.gen ℂ oneLoop (fun _ => 1) (.inl 0) 0 0 *
      FramedLocusRing.gen ℂ oneLoop (fun _ => 1) (.inr 0) 0 0) := h
  simpa [hφ] using h'.map φ

end QuantumGroup.FramedSanity

end
