/-
Tests for Meyer's cocycle on mapping classes.
-/
import Canon.Surface.MeyerCocycle
import Canon.LinearAlgebra.MeyerSignature.Sanity
import Canon.Surface.SymplecticBasis.Sanity
import Canon.Topology.MappingClassGroup.MeyerCocycle.Sanity

/-!
# Tests for `Surface.HomeoMod.homologySignature`

* It is zero at the trivial class in the first place, and at classes acting trivially.
* On the torus, in the basis of the two circles, it is `1` at two Dehn twists, `-2` at two quarter
  turns and `0` at a twist and its inverse; it is `0` at every class followed by the trivial one;
  in the basis in the other order, which is the
  symplectic one for the other orientation, the value at two twists is `-1`.
* It is not the triple-index cocycle `σ((f g) L, f L, L)`: for the line fixed by the twist that
  one is `0` at two twists.
-/

noncomputable section

namespace Surface.MeyerCocycleSanity

open scoped Manifold
open CategoryTheory AlgebraicTopology Manifold Manifold.FlatTorus Surface.FlatTorusExample
open Matrix Matrix.MeyerSignatureSanity QuadraticMap

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  (o : Manifold.Orientation I S) {g : ℕ}
  (b : Module.Basis (Fin g ⊕ Fin g) ℤ
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of S)))

/-- **The value is Meyer's `τ` of the two matrices**: where they are the symplectic matrices `A`
and `B`, it is `τ(A, B)`. -/
theorem meyerSignature_eq_of_eq {φ ψ : HomeoMod o (∅ : Set S)}
    {A B : symplecticGroup (Fin g) ℝ} (hA : realHomologyMatrix o b φ = symplecticToGL _ A)
    (hB : realHomologyMatrix o b ψ = symplecticToGL _ B) :
    HomeoMod.homologySignature o b (φ, ψ) = Matrix.meyerSignature A B := by
  rw [HomeoMod.homologySignature, dif_pos]
  · congr 1 <;> exact Subtype.ext (by simp only [hA, hB]; rfl)
  · exact ⟨hA ▸ A.2, hB ▸ B.2⟩

/-- The value is zero when the first class acts trivially on the homology. -/
theorem meyerCocycle_eq_zero_of_homologyAction_eq_one {φ : HomeoMod o (∅ : Set S)}
    (h : HomeoMod.homologyAction o φ = 1) (ψ : HomeoMod o (∅ : Set S)) :
    HomeoMod.homologySignature o b (φ, ψ) = 0 := by
  have e : realHomologyMatrix o b φ = 1 := Units.ext (by simp [realHomologyMatrix, h])
  rw [HomeoMod.homologySignature]
  split
  · exact (congrArg (fun A => Matrix.meyerSignature A _)
      (Subtype.ext (by simp [e]) : _ = (1 : symplecticGroup (Fin g) ℝ))).trans
        (meyerSignature_one_left _)
  · rfl

/-- The value is zero when the first class is trivial. -/
theorem meyerCocycle_one_left (ψ : HomeoMod o (∅ : Set S)) :
    HomeoMod.homologySignature o b (1, ψ) = 0 :=
  meyerCocycle_eq_zero_of_homologyAction_eq_one o b (map_one _) ψ

/-- The value is zero when the second class is trivial. -/
theorem meyerSignature_one_class_right (φ : HomeoMod o (∅ : Set S)) :
    HomeoMod.homologySignature o b (φ, 1) = 0 := by
  rw [HomeoMod.homologySignature]
  split
  · exact (congrArg (Matrix.meyerSignature _)
      (Subtype.ext (by simp [map_one]) : _ = (1 : symplecticGroup (Fin g) ℝ))).trans
        (meyerSignature_one_right _)
  · rfl

end General

section Torus

/-- The matrix of the twist in the basis of the circles is the positive shear. -/
theorem realHomologyMatrix_shear :
    realHomologyMatrix (FlatTorus.orientation 2) circleBasis (QuotientGroup.mk shearMember) =
      symplecticShear (Fin 1) 1 := by
  refine Units.ext ?_
  change (LinearMap.toMatrix circleBasis circleBasis _).map _ = _
  rw [SymplecticBasisSanity.toMatrix_shear]
  simp [sumMatrix, dehnTwistMatrix, symplecticShear, fromBlocks_map]

/-- The matrix of the quarter turn in the basis of the circles is `J`. -/
theorem realHomologyMatrix_quarterTurn :
    realHomologyMatrix (FlatTorus.orientation 2) circleBasis
        (QuotientGroup.mk FlatTorusExample.quarterTurn) = Matrix.quarterTurn (Fin 1) := by
  refine Units.ext ?_
  change (LinearMap.toMatrix circleBasis circleBasis _).map _ = _
  rw [SymplecticBasisSanity.toMatrix_quarterTurn]
  simp [sumMatrix, quarterMatrix, Matrix.quarterTurn, J, fromBlocks_map, Matrix.map_neg]

/-- The twist's matrix as a member of the symplectic group. -/
theorem realHomologyMatrix_shear' :
    realHomologyMatrix (FlatTorus.orientation 2) circleBasis (QuotientGroup.mk shearMember) =
      symplecticToGL (Fin 1) (symplecticShearElem (Fin 1) 1) :=
  realHomologyMatrix_shear.trans (Units.ext rfl)

/-- The quarter turn's matrix as a member of the symplectic group. -/
theorem realHomologyMatrix_quarterTurn' :
    realHomologyMatrix (FlatTorus.orientation 2) circleBasis
        (QuotientGroup.mk FlatTorusExample.quarterTurn) =
      symplecticToGL (Fin 1) (quarterTurnElem (Fin 1)) :=
  realHomologyMatrix_quarterTurn.trans (Units.ext rfl)

/-- **Two Dehn twists of the torus have the value `1`.** -/
theorem meyerCocycle_shear_shear :
    HomeoMod.homologySignature (FlatTorus.orientation 2) circleBasis
      (QuotientGroup.mk shearMember, QuotientGroup.mk shearMember) = 1 := by
  rw [meyerSignature_eq_of_eq _ _ realHomologyMatrix_shear' realHomologyMatrix_shear',
    meyerSignature_shear_one]
  simp

/-- Two quarter turns of the torus have the value `-2`. -/
theorem meyerCocycle_quarterTurn :
    HomeoMod.homologySignature (FlatTorus.orientation 2) circleBasis
        (QuotientGroup.mk FlatTorusExample.quarterTurn,
          QuotientGroup.mk FlatTorusExample.quarterTurn) = -2 := by
  rw [meyerSignature_eq_of_eq _ _ realHomologyMatrix_quarterTurn' realHomologyMatrix_quarterTurn',
    meyerSignature_quarterTurn]
  simp

/-- A twist and its inverse have the value `0`. -/
theorem meyerCocycle_shear_inv :
    HomeoMod.homologySignature (FlatTorus.orientation 2) circleBasis
      (QuotientGroup.mk shearMember, (QuotientGroup.mk shearMember)⁻¹) = 0 := by
  rw [meyerSignature_eq_of_eq _ _ realHomologyMatrix_shear'
    (B := (symplecticShearElem (Fin 1) 1)⁻¹)
    (by rw [map_inv, map_inv, realHomologyMatrix_shear'])]
  exact meyerSignature_inv _

/-- Meyer's cocycle is normalised: it vanishes at every class followed by the trivial one. -/
theorem meyerCocycle_one_right :
    ∀ φ : HomeoMod (FlatTorus.orientation 2) (∅ : Set _),
      HomeoMod.homologySignature (FlatTorus.orientation 2) circleBasis (φ, 1) = 0 :=
  meyerSignature_one_class_right _ _

/-- In the basis in the other order the twist is the transposed shear, a conjugate of the
negative shear by the quarter turn, and the value at two twists changes its sign. -/
theorem meyerCocycle_shear_shear_swap :
    HomeoMod.homologySignature (FlatTorus.orientation 2) (circleBasis.reindex (Equiv.sumComm _ _))
        (QuotientGroup.mk shearMember, QuotientGroup.mk shearMember) = -1 := by
  have e : realHomologyMatrix (FlatTorus.orientation 2)
      (circleBasis.reindex (Equiv.sumComm _ _)) (QuotientGroup.mk shearMember) =
        Matrix.quarterTurn (Fin 1) * symplecticShear (Fin 1) (-1) *
          (Matrix.quarterTurn (Fin 1))⁻¹ := by
    refine Units.ext ?_
    change (LinearMap.toMatrix _ _ _).map _ = _
    have h : ∀ i j, LinearMap.toMatrix (circleBasis.reindex (Equiv.sumComm _ _))
        (circleBasis.reindex (Equiv.sumComm _ _))
        (HomeoMod.homologyAction (FlatTorus.orientation 2) (QuotientGroup.mk shearMember)) i j =
          sumMatrix dehnTwistMatrix.1 i.swap j.swap := fun i j => by
      rw [← SymplecticBasisSanity.toMatrix_shear, LinearMap.toMatrix_apply,
        LinearMap.toMatrix_apply, Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]
      rfl
    ext i j
    rw [Matrix.map_apply, h]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [sumMatrix, dehnTwistMatrix, Matrix.quarterTurn, symplecticShear, J,
        fromBlocks_multiply, Fin.eq_zero i, Fin.eq_zero j]
  have e' : realHomologyMatrix (FlatTorus.orientation 2)
      (circleBasis.reindex (Equiv.sumComm _ _)) (QuotientGroup.mk shearMember) =
        symplecticToGL (Fin 1) (quarterTurnElem (Fin 1) * symplecticShearElem (Fin 1) (-1) *
          (quarterTurnElem (Fin 1))⁻¹) := by
    rw [e, map_mul, map_mul, map_inv,
      show symplecticToGL (Fin 1) (quarterTurnElem (Fin 1)) = Matrix.quarterTurn (Fin 1)
        from Units.ext rfl,
      show symplecticToGL (Fin 1) (symplecticShearElem (Fin 1) (-1)) = symplecticShear (Fin 1) (-1)
        from Units.ext rfl]
  rw [meyerSignature_eq_of_eq _ _ e' e', meyerSignature_conj, meyerSignature_shear_neg_one]
  simp

/-- **Another function than the triple-index cocycle.**  At two twists the value is `1`, while
`σ((f g) L, f L, L)` vanishes for the line `L` that the twist fixes. -/
theorem meyerCocycle_ne_wallIndex :
    let f := Matrix.toLin' ((symplecticShear (Fin 1) 1 : GL (Fin 1 ⊕ Fin 1) ℝ) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    let L := ℝ ∙ (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℝ)
    (meyerSymplecticForm (Fin 1)).meyerCocycle L f f = 0 ∧
      HomeoMod.homologySignature (FlatTorus.orientation 2) circleBasis
        (QuotientGroup.mk shearMember, QuotientGroup.mk shearMember) = 1 := by
  intro f L
  have hv : f (Pi.single (Sum.inl 0) 1) = Pi.single (Sum.inl 0) 1 := by
    ext i
    fin_cases i <;> simp [f, symplecticShear, Matrix.mulVec, dotProduct]
  have hL : L.map f = L := by simp [L, Submodule.map_span, Set.image_singleton, hv]
  have h := LinearMap.BilinForm.meyerCocycle_one_left (meyerSymplecticForm (Fin 1)) (L := L)
    (fun x hx y hy => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      simp [meyerSymplecticForm_apply]) 1
  refine ⟨?_, meyerCocycle_shear_shear⟩
  rw [← h]
  unfold LinearMap.BilinForm.meyerCocycle
  rw [Module.End.mul_eq_comp, Submodule.map_comp, hL, hL, one_mul, Module.End.one_eq_id,
    Submodule.map_id]

end Torus

end Surface.MeyerCocycleSanity

end
