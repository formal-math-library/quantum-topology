import Canon.TangleGeneral.Continuous.Proofs.Smoothing

/-!
# Smooth families of labelled tangles model continuous ones

Members of families of labelled tangles form a model of families: the smooth families are those
whose members come from simplices of embedded bordisms, and smoothing in the given coordinates
carries the labels along.  So smooth families restrict to continuous families over topological
simplices by a weak equivalence at every level.

## Main definitions

* `TangleGeneral.Continuous.tangModel π K`: the model.
-/

open CategoryTheory Set Canon.Bordism HigherBord

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {X : Type} [TopologicalSpace X]

/-- The model of families of labelled tangles: the smooth families are those whose members come
from tuples of smooth bordisms. -/
def tangModel (π : C(X, Plane k n)) (K : Fin (k + n) → ℕ) : FamilyModel where
  Member := TangMember π K
  IsFamily v := IsTangFamily v
  isFamily_comp hv φ := hv.comp φ
  isFamily_glue C hC hcov hv := IsTangFamily.of_closedCover C hC hcov hv
  IsSmooth {l} v :=
    IsTangFamily v ∧ ∃ p : StablePBordTuple n (k + n) 1 K l,
      p.toFamily.member = fun s ↦ (v s).base
  isFamily_of_isSmooth hv := hv.1
  isSmooth_comp := fun ⟨hv, p, hp⟩ f ↦
    ⟨hv.comp ⟨_, ExtSimplex.continuous_map f⟩, p.spatial f, by
      rw [StablePBordTuple.toFamily_spatial, ParamFamily.member_pull, hp]
      rfl⟩
  IsRoomy v := IsRoomyFamily fun s ↦ (v s).base
  isRoomy_comp hv φ := hv.comp φ
  isRoomy_glue C hC hcov hv := IsRoomyFamily.of_closedCover C hC hcov hv
  shrink := TangMember.shrink
  shrink_zero μ := TangMember.ext (FamilyMember.shrink_zero μ.base) rfl
  isFamily_shrink hv θ := hv.shrink θ
  isSmooth_shrink := fun ⟨hv, p, hp⟩ c ↦
    ⟨hv.shrink (FamilyModel.affineMap c), by
      obtain ⟨q, hq⟩ := p.exists_shrink c
      refine ⟨q, hq.trans (funext fun s ↦ ?_)⟩
      show (p.toFamily.member s).shrink _ = _
      rw [congrFun hp s]
      rfl⟩
  isRoomy_shrink_one hv := hv.isMemberFamily.isRoomyFamily_shrink_one
  isRoomy_shrink hv hr θ := hv.isMemberFamily.isRoomyFamily_shrink hr θ
  exists_smoothing {_ v} F hv hr hF := by
    obtain ⟨W, hW, h0, hs1, hr1, hF'⟩ :=
      exists_tangSmoothing F v hv hr fun j hj l' f hf ↦ (hF j hj l' f hf).2
    exact ⟨W, hW, h0, ⟨hW.comp ⟨fun s ↦ (s, 1), by fun_prop⟩, hs1⟩, hr1, hF'⟩

end TangleGeneral.Continuous
