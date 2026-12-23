import Canon.Published3.CharacterStack.FreeEquivariantAdjunction

/-!
# Tests of the universal property of free equivariant modules
-/

namespace Published3.EquivariantModule

open CategoryTheory TensorProduct

universe u

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A}

/-- An equivariant map from `A ⊗ V` corresponds to its values on the tensors `1 ⊗ v`. -/
theorem homEquiv_apply (hP : P.IsAlgebraCoaction) {V : Comod.{u, u, u} k H}
    {M : EquivariantModule P} (f : (free hP).obj V ⟶ M) (v : V.carrier) :
    Comod.Hom.toLinearMap ((freeAdjunction hP).homEquiv V M f) v =
      Comod.Hom.toLinearMap ((forget P).map f) ((1 : A) ⊗ₜ[k] v) :=
  rfl

/-- A map of representations from `V` to `M` extends to the equivariant map `a ⊗ v ↦ a f(v)`. -/
theorem homEquiv_symm_apply (hP : P.IsAlgebraCoaction) {V : Comod.{u, u, u} k H}
    {M : EquivariantModule P} (f : V ⟶ M.comod) (a : A) (v : V.carrier) :
    Comod.Hom.toLinearMap ((forget P).map (((freeAdjunction hP).homEquiv V M).symm f))
      (a ⊗ₜ[k] v) = a • Comod.Hom.toLinearMap f v :=
  rfl

/-- The equivariant maps from the module `A` of functions to `M` are the invariant vectors of `M`:
each of these is the value at `1` of exactly one such map. -/
theorem existsUnique_hom_iff (hP : P.IsAlgebraCoaction) (M : EquivariantModule P)
    (m : M.comod.carrier) : M.comod.coact m = m ⊗ₜ[k] (1 : H) ↔
      ∃! f : (free hP).obj (Comod.unitObj k H) ⟶ M,
        Comod.Hom.toLinearMap ((forget P).map f) ((1 : A) ⊗ₜ[k] (1 : k)) = m := by
  constructor
  · intro h
    let e := (freeAdjunction hP).homEquiv (Comod.unitObj k H) M
    let g : Comod.unitObj k H ⟶ M.comod := Comod.ofHom (LinearMap.toSpanSingleton k _ m)
      (LinearMap.ext_ring (by simp [h]))
    refine ⟨e.symm g, (one_smul A ((1 : k) • m)).trans (one_smul k m), fun f hf => e.injective ?_⟩
    exact (Comod.hom_ext (LinearMap.ext_ring (hf.trans (one_smul k m).symm))).trans
      (e.apply_symm_apply g).symm
  · rintro ⟨f, rfl, -⟩
    exact Comod.Hom.comm_apply ((freeAdjunction hP).homEquiv _ M f) (1 : k)

end Published3.EquivariantModule
