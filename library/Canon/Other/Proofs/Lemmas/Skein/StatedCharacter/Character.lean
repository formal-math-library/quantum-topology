import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.EdgeRelations
import Canon.Other.Proofs.Skein.Stated.Algebra
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Characters from matrices on the edges

Over two elements and at `u = 1` every assignment of a matrix of determinant one to each boundary
edge of an oriented Hausdorff surface gives a character of the stated skein algebra. For identity
matrices its value is one exactly at the stated tangles without loops whose arcs have opposite
signs at their two ends. So this algebra is not zero.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {A : Type*} [CommRing A]

/-- The weight as a function of the class, multiplicative for stacking. -/
def edgeClassHom (M : EdgeMatrix F A) : TangleClass F →* A where
  toFun := Quotient.lift (fun α => α.edgeValue M) fun _ _ h =>
    StatedTangle.IsIsotopic.edgeValue_eq h
  map_one' := StatedTangle.edgeValue_empty M
  map_mul' x y := by
    induction x using Quotient.inductionOn with
    | h α =>
      induction y using Quotient.inductionOn with
      | h β => exact StatedTangle.edgeValue_stack M α β

variable [Algebra (ZMod 2) A] (M : EdgeMatrix F A)

lemma lift_edgeClassHom_freeClass (α : StatedTangle F) :
    MonoidAlgebra.lift (ZMod 2) A (TangleClass F) (edgeClassHom M) (freeClass (ZMod 2) α) =
      α.edgeValue M := by
  rw [freeClass, MonoidAlgebra.lift_single, one_smul]
  rfl

variable [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)

lemma lift_edgeClassHom_eq_zero {x : TangleModule F (ZMod 2)}
    (hx : x ∈ relatorIdeal (isStackClosed_statedRelators o (1 : (ZMod 2)ˣ))) :
    MonoidAlgebra.lift (ZMod 2) A (TangleClass F) (edgeClassHom M) x = 0 := by
  set f := MonoidAlgebra.lift (ZMod 2) A (TangleClass F) (edgeClassHom M)
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  change x ∈ Submodule.span (ZMod 2)
    (kauffmanRelators o ((1 : (ZMod 2)ˣ) ^ 2) ∪ boundaryRelators o 1) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with (⟨α, αA, αB, h, rfl⟩ | ⟨β, α, h, rfl⟩) |
      ((⟨β, α, h, rfl⟩ | ⟨ε, β, α, h, rfl⟩) | ⟨α, α', β, h, rfl⟩)
    · simp [f, lift_edgeClassHom_freeClass, StatedCharacter.edgeValue_kauffman M h]
    · simp [f, lift_edgeClassHom_freeClass, StatedCharacter.edgeValue_trivialLoop M h, h2]
    · simp [f, lift_edgeClassHom_freeClass, StatedCharacter.edgeValue_capExtension M h]
    · simp [f, lift_edgeClassHom_freeClass, StatedCharacter.edgeValue_capExtension M h]
    · simp [f, lift_edgeClassHom_freeClass, StatedCharacter.edgeValue_boundaryTriple M h]
  | zero => exact map_zero f
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

namespace StatedSkeinAlgebra

/-- The character of the stated skein algebra over two elements at `u = 1` given by matrices of
determinant one on the boundary edges. -/
def edgeCharacter : StatedSkeinAlgebra o (1 : (ZMod 2)ˣ) →ₐ[ZMod 2] A :=
  Ideal.Quotient.liftₐ _ (MonoidAlgebra.lift (ZMod 2) A (TangleClass F) (edgeClassHom M))
    fun _ => lift_edgeClassHom_eq_zero M o

theorem edgeCharacter_mk (α : StatedTangle F) :
    edgeCharacter M o (mk o 1 α) = α.edgeValue M :=
  lift_edgeClassHom_freeClass M α

/-- The character of the stated skein algebra over two elements at `u = 1` which detects opposite
signs on every arc and no loops. -/
def signCharacter : StatedSkeinAlgebra o (1 : (ZMod 2)ˣ) →ₐ[ZMod 2] ZMod 2 :=
  edgeCharacter (EdgeMatrix.identity F (ZMod 2)) o

omit [T2Space F] in
lemma edgeValue_identity (α : StatedTangle F) :
    α.edgeValue (EdgeMatrix.identity F (ZMod 2)) = α.signValue := by
  classical
  have h : ∀ i, rowPairing (α.endRow (EdgeMatrix.identity F (ZMod 2)) (i, false))
      (α.endRow (EdgeMatrix.identity F (ZMod 2)) (i, true)) =
        if α.state (i, false) ≠ α.state (i, true) then 1 else 0 := fun i => by
    rcases Int.units_eq_one_or (α.state (i, false)) with e | e <;>
      rcases Int.units_eq_one_or (α.state (i, true)) with e' | e' <;>
      simp [rowPairing, StatedTangle.endRow, EdgeMatrix.identity, e, e']
  simp only [StatedTangle.edgeValue, StatedTangle.signValue, h]
  rw [Fintype.prod_boole, ← ite_and]
  congr

theorem signCharacter_mk (α : StatedTangle F) :
    signCharacter o (mk o 1 α) = α.signValue :=
  (edgeCharacter_mk _ o α).trans (edgeValue_identity α)

/-- The stated skein algebra of a surface with boundary is not the zero ring. -/
theorem nontrivial_zmod_two : Nontrivial (StatedSkeinAlgebra o (1 : (ZMod 2)ˣ)) :=
  (signCharacter o).toRingHom.domain_nontrivial

end StatedSkeinAlgebra

end Canon.Skein

end
