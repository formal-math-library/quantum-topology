/-
Duals of the objects of the category `Rep_q(G)` of a connected reductive group that are free
of finite rank.
-/
import Canon.QuantumGroup.LusztigRepTensor
import Canon.Lemmas.QuantumGroup.LusztigRep.Dual
import Canon.Lemmas.QuantumGroup.LusztigRep.DualRep
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals of the objects of `Rep_q(G)` that are free of finite rank

The dual of a finitely generated object `V` of `Rep_q(G)` is the dual module `V*` with the
contragredient action, `(a • f) v = f (S a • v)` for the antipode `S` of the quantum group, and
with the grading in which a linear form has degree `x` when it vanishes on the graded pieces of
`V` of every degree but `-x`.  The evaluation `V* ⊗ V → k` is a morphism of `Rep_q(G)`, and so is
the coevaluation `k → V ⊗ V*` when `V` is also projective; they make the category
`QuantumGroup.FreeLusztigRep G k q` of the objects that are free of finite rank a right rigid
monoidal category in Mathlib's sense.

## Main definitions

* `QuantumGroup.LusztigRep.dual V`: the dual of a finitely generated object.
* `QuantumGroup.LusztigRep.evaluation V`, `QuantumGroup.LusztigRep.coevaluation V`: the
  evaluation and the coevaluation.
* `QuantumGroup.FreeLusztigRep.rightRigidCategory`: the duals of the objects that are free of
  finite rank, which make their category a right rigid monoidal category.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

namespace LusztigRep

/-- The dual of a finitely generated object `V` of `Rep_q(G)`: the dual module `V*`, on which
the quantum group acts through its antipode, `(a • f) v = f (S a • v)`, graded so that the
linear forms of degree `x` are those that vanish on the graded piece of `V` of every degree
other than `-x`. -/
def dual (V : LusztigRep G k q) [Module.Finite k V.V] : LusztigRep G k q where
  V := Module.Dual k V.V
  ρ := RestrictedUq.contragredient V.ρ
  weight := V.dualWeight
  iSupIndep_weight := V.iSupIndep_dualWeight
  iSup_weight := V.iSup_dualWeight
  K_apply := V.contragredient_K_apply
  kBinomial_apply := V.contragredient_kBinomial_apply
  E_mem := V.contragredient_E_mem
  F_mem := V.contragredient_F_mem
  finite_E := V.finite_contragredient_E
  finite_F := V.finite_contragredient_F

/-- The contraction `f ⊗ v ↦ f v` sends the piece of degree `x` of `V* ⊗ V` into the piece of
degree `x` of the trivial object: it vanishes on the pieces of degree other than `0`. -/
theorem contractLeft_mem_weight (V : LusztigRep G k q) [Module.Finite k V.V] (x : Λ)
    (t : Module.Dual k V.V ⊗[k] V.V) (ht : t ∈ (tensorObj V.dual V).weight x) :
    contractLeft k V.V t ∈ (trivial G k q).weight x := by
  by_cases hx : x = 0
  · rw [hx]
    exact (singleDegree_self k k (0 : Λ)).ge Submodule.mem_top
  · refine Submodule.tensorGrading_induction (p := fun t => contractLeft k V.V t ∈
      (trivial G k q).weight x) ?_ (fun a b hab f hf v hv => ?_)
      (fun s t hs ht => ?_) (fun c t ht => ?_) ht
    · rw [map_zero]
      exact Submodule.zero_mem _
    · have h0 : contractLeft k V.V (f ⊗ₜ[k] v) = 0 :=
        V.apply_eq_zero_of_mem_dualWeight (by rw [hab]; exact hx) hf hv
      rw [h0]
      exact Submodule.zero_mem _
    · rw [map_add]
      exact Submodule.add_mem _ hs ht
    · rw [map_smul]
      exact Submodule.smul_mem _ c ht

/-- The coevaluation of modules sends the piece of degree `x` of the trivial object into the
piece of degree `x` of `V ⊗ V*`: the coevaluation element has degree `0`. -/
theorem projectiveCoevaluation_mem_weight (V : LusztigRep G k q) [Module.Finite k V.V]
    [Module.Projective k V.V] (x : Λ) (c : k) (hc : c ∈ (trivial G k q).weight x) :
    Module.projectiveCoevaluation k V.V c ∈ (tensorObj V V.dual).weight x := by
  change Module.projectiveCoevaluation k V.V c ∈
    Submodule.tensorGrading V.weight V.dualWeight x
  by_cases hx : x = 0
  · have h1 : Module.projectiveCoevaluation k V.V c =
        c • Module.projectiveCoevaluationElement k V.V := rfl
    rw [hx, h1]
    refine Submodule.smul_mem _ c (V.projectiveCoevaluationElement_mem fun a v hv f hf => ?_)
    have h := Submodule.tmul_mem_tensorGrading (P := V.weight) (Q := V.dualWeight) hv hf
    rwa [add_neg_cancel] at h
  · have hc0 : c = 0 := eq_zero_of_mem_singleDegree k k hx hc
    rw [hc0, map_zero]
    exact Submodule.zero_mem _

/-- The evaluation `V* ⊗ V ⟶ 𝟙` of a finitely generated object `V` of `Rep_q(G)`: the linear
map `f ⊗ v ↦ f v`. -/
def evaluation (V : LusztigRep G k q) [Module.Finite k V.V] :
    V.dual ⊗ V ⟶ 𝟙_ (LusztigRep G k q) :=
  ⟨contractLeft k V.V, RestrictedUq.isRepHom_contractLeft_tensorRep G.isFiniteType V.ρ,
    V.contractLeft_mem_weight⟩

/-- The coevaluation `𝟙 ⟶ V ⊗ V*` of a finitely generated projective object `V` of `Rep_q(G)`:
the linear map that sends `1` to the element of `V ⊗ V*` corresponding to the identity of
`V`. -/
def coevaluation (V : LusztigRep G k q) [Module.Finite k V.V] [Module.Projective k V.V] :
    𝟙_ (LusztigRep G k q) ⟶ V ⊗ V.dual :=
  ⟨Module.projectiveCoevaluation k V.V,
    RestrictedUq.isRepHom_projectiveCoevaluation_tensorRep G.isFiniteType V.ρ,
    V.projectiveCoevaluation_mem_weight⟩

end LusztigRep

namespace FreeLusztigRep

/-- The duals of the monoidal category of the objects of `Rep_q(G)` that are free of finite
rank, for a connected reductive group `G`, a commutative ring `k` and a unit `q` of `k`.  The
dual of an object `V` is the dual module `V*`, on which an element `a` of the quantum group
acts by the transpose of the action of `S a` on `V`, for the antipode `S`:
`(a • f) v = f (S a • v)`; a linear form has degree `x` when it vanishes on the graded pieces
of `V` of every degree other than `-x`.  The evaluation `V* ⊗ V ⟶ 𝟙` and the coevaluation
`𝟙 ⟶ V ⊗ V*` are those of `k`-modules: `f ⊗ v ↦ f v`, and `1 ↦ ∑ bᵢ ⊗ bᵢ*` for a basis `bᵢ` of
`V` with dual basis `bᵢ*`, in general the element of `V ⊗ V*` that corresponds to the identity
of `V`.

See more: egno-tensor-categories p.112
Convention: the left duals of part (i) of the cited corollary, which Mathlib calls right duals, for the objects of `Rep_q(G)` that are free of finite rank over a commutative ring: graded modules over the integral form of the quantum group with its antipode; a linear form of degree `x` vanishes off the degree `-x`. -/
@[instance_reducible]
def rightRigidCategory : RightRigidCategory (FreeLusztigRep G k q) where
  rightDual V :=
    { rightDual := ⟨V.obj.dual, Module.dual_finite, Module.dual_free⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk V.obj.coevaluation
          evaluation' := ObjectProperty.homMk V.obj.evaluation
          coevaluation_evaluation' := ObjectProperty.hom_ext _
            (LusztigRep.hom_ext (Module.contractLeft_assoc_projectiveCoevaluation k V.obj.V))
          evaluation_coevaluation' := ObjectProperty.hom_ext _
            (LusztigRep.hom_ext (Module.contractLeft_assoc_projectiveCoevaluation' k V.obj.V)) } }

instance instRightRigidCategory : RightRigidCategory (FreeLusztigRep G k q) :=
  rightRigidCategory

end FreeLusztigRep

end QuantumGroup

end
