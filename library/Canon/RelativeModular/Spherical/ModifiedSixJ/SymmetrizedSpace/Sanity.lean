/-
Tests of the symmetrised multiplicity modules.
-/
import Canon.RelativeModular.Spherical.ModifiedSixJ.SymmetrizedSpace
import Canon.RelativeModular.Spherical.ModifiedSixJ.Sanity

/-!
# Tests of the symmetrised multiplicity modules

* A symmetrised family on a tetrahedron is one member of the symmetrised module of each vertex.
* Evaluation at any one linear order is a bijection onto the multiplicity module of that order.
* In the lines of a flow the signed vectors are members and the vectors with the scalar one are
  not, so there are symmetrised modules that are neither zero nor everything.
-/

namespace CategoryTheory.PivotalCategoryB.SymmetrizedSpaceSanity

open MonoidalCategory StringDiagram RelativeModular TetrahedralLabelling ModifiedSixJSanity
open FurtherTheory.IntegerLines (Line)

noncomputable section

universe w v u

section General

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (L : TetrahedralLabelling C)

/-- Membership: the vectors of following linear orders correspond under the cyclic map. -/
theorem mem_iff (a : Fin 4)
    (x : ∀ τ : {τ : alternatingGroup (Fin 4) // τ.1 0 = a}, L.multiplicitySpace τ.1) :
    x ∈ L.symmetrizedMultiplicitySpace k a ↔
      ∀ τ, x ⟨τ.1 * turn, (turn_mul_apply_zero τ.1).trans τ.2⟩ = L.cyclicMap τ.1 (x τ) := by
  simp only [symmetrizedMultiplicitySpace, Submodule.mem_iInf]
  rfl

/-- A family is symmetrised exactly when it lies in the symmetrised module at every vertex. -/
theorem isSymmetrized_iff (x : ∀ τ, L.multiplicitySpace τ) :
    L.IsSymmetrized x ↔
      ∀ a, (fun τ : {τ : alternatingGroup (Fin 4) // τ.1 0 = a} => x τ.1) ∈
        L.symmetrizedMultiplicitySpace k a := by
  simp only [mem_iff]
  exact ⟨fun h a τ => h τ.1, fun h τ => h (τ.1 0) ⟨τ, rfl⟩⟩

/-- The symmetrised module is the multiplicity module of each compatible linear order. -/
theorem bijective_apply (a : Fin 4) (τ : alternatingGroup (Fin 4)) (hτ : τ.1 0 = a) :
    Function.Bijective
      (fun x : L.symmetrizedMultiplicitySpace k a => x.1 ⟨τ, hτ⟩) := by
  refine ⟨fun x y hxy => ?_, fun φ => ?_⟩
  · refine Subtype.ext (funext fun σ => ?_)
    have key : ∀ z : L.symmetrizedMultiplicitySpace k a,
        z.1 σ = L.carry (k := k) τ σ.1 (σ.2.trans hτ.symm) (z.1 ⟨τ, hτ⟩) := by
      intro z
      have hs : ∀ ρ : {ρ : alternatingGroup (Fin 4) // ρ.1 0 = a},
          z.1 ρ = L.carry (k := k) τ ρ.1 (ρ.2.trans hτ.symm) (z.1 ⟨τ, hτ⟩) →
          z.1 ⟨ρ.1 * turn, (turn_mul_apply_zero ρ.1).trans ρ.2⟩ =
            L.carry (k := k) τ (ρ.1 * turn)
              ((turn_mul_apply_zero ρ.1).trans (ρ.2.trans hτ.symm)) (z.1 ⟨τ, hτ⟩) :=
        fun ρ hρ => by rw [(mem_iff L a z.1).1 z.2 ρ, hρ, ← L.carry_turn]
      have h0 := (L.carry_self (k := k) τ rfl (z.1 ⟨τ, hτ⟩)).symm
      obtain ⟨σ, hσ⟩ := σ
      obtain rfl | rfl | rfl := eq_turn_or τ σ (hσ.trans hτ.symm)
      · exact h0
      · exact hs ⟨τ, hτ⟩ h0
      · exact hs ⟨τ * turn, (turn_mul_apply_zero τ).trans hτ⟩ (hs ⟨τ, hτ⟩ h0)
    rw [key x, key y]
    exact congrArg _ hxy
  · refine ⟨⟨fun σ => L.carry (k := k) τ σ.1 (σ.2.trans hτ.symm) φ, (mem_iff L a _).2 fun σ =>
      L.carry_turn τ σ.1 (σ.2.trans hτ.symm) _ φ⟩, L.carry_self τ rfl φ⟩

end General

attribute [local instance] signPivotal

/-- Example: the signed vectors of the flow lie in the symmetrised module of each vertex. -/
theorem flowVectors_mem (c : Fin 4 → ℚ) (a : Fin 4) :
    (fun τ : {τ : alternatingGroup (Fin 4) // τ.1 0 = a} => flowVectors c τ.1) ∈
      flowLabelling.symmetrizedMultiplicitySpace ℚ a :=
  (isSymmetrized_iff flowLabelling _).1 (isSymmetrized_flowVectors c) a

/-- Non-example: at the vertex `0` the vectors with the scalar one are no member. -/
theorem vec_notMem :
    (fun τ : {τ : alternatingGroup (Fin 4) // τ.1 0 = 0} => vec τ.1 1) ∉
      flowLabelling.symmetrizedMultiplicitySpace ℚ 0 := by
  intro h
  have h1 := congrArg TensorCat.Pointed.scalar ((mem_iff flowLabelling 0 _).1 h ⟨1, rfl⟩)
  rw [scalar_cyclicMap_flow] at h1
  simp only [vec, TensorCat.Pointed.scalar_ofScalar] at h1
  revert h1
  decide +kernel

/-- Some labelling in a rational category has, at the vertex `1`, a family that is no member: the
conditions bind at every vertex, not only at a chosen one. -/
theorem exists_one_ne_top :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : RightRigidCategory C)
      (_ : PivotalCategoryB C) (_ : Preadditive C) (_ : MonoidalPreadditive C) (_ : Linear ℚ C)
      (_ : MonoidalLinear ℚ C) (L : TetrahedralLabelling C),
      L.symmetrizedMultiplicitySpace ℚ 1 ≠ ⊤ := by
  refine ⟨Line, inferInstance, inferInstance, inferInstance, signPivotal, inferInstance,
    inferInstance, inferInstance, inferInstance, flowLabelling, fun h => ?_⟩
  have hm := (mem_iff flowLabelling 1 (fun τ => vec τ.1 1)).1 (h ▸ Submodule.mem_top)
  have h1 := congrArg TensorCat.Pointed.scalar
    (hm ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide +kernel)⟩,
      by decide +kernel⟩)
  rw [scalar_cyclicMap_flow] at h1
  simp only [vec, TensorCat.Pointed.scalar_ofScalar] at h1
  revert h1
  decide +kernel

/-- Some labelling in a rational category has a symmetrised family other than zero: going three
times round multiplies by one, not by minus one. -/
theorem exists_ne_bot :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : RightRigidCategory C)
      (_ : PivotalCategoryB C) (_ : Preadditive C) (_ : MonoidalPreadditive C) (_ : Linear ℚ C)
      (_ : MonoidalLinear ℚ C) (L : TetrahedralLabelling C) (a : Fin 4),
      L.symmetrizedMultiplicitySpace ℚ a ≠ ⊥ := by
  refine ⟨Line, inferInstance, inferInstance, inferInstance, signPivotal, inferInstance,
    inferInstance, inferInstance, inferInstance, flowLabelling, 0, fun h => ?_⟩
  have h0 := flowVectors_mem (fun _ => 1) 0
  rw [h] at h0
  have h1 := congrArg TensorCat.Pointed.scalar
    (congrFun ((Submodule.mem_bot ℚ).1 h0) ⟨1, rfl⟩)
  simp only [flowVectors, vec, TensorCat.Pointed.scalar_ofScalar, Pi.zero_apply,
    TensorCat.Pointed.scalar_zero] at h1
  revert h1
  decide +kernel

end

end CategoryTheory.PivotalCategoryB.SymmetrizedSpaceSanity
