import Canon.Topology.Homotopy.MappingCone
import Canon.Topology.Homotopy.NDRPair


universe u v

open unitInterval

namespace ContinuousMap.AttachingMappingCylinder

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def mayRetraction (f : C(X, Y)) : C(f.MappingCylinder, Y) where
  toFun := Quot.lift (Sum.elim (fun p : X × I ↦ f p.1) id) <| by
    rintro _ _ ⟨x, rfl, rfl⟩
    rfl
  continuous_toFun := continuous_quot_lift _ (Continuous.sumElim (by fun_prop) continuous_id)

def toMayCylinder (f : C(X, Y)) : C(f.AttachingMappingCylinder, f.MappingCylinder) :=
  AdjunctionSpace.desc (MappingCylinder.inclTarget f)
    ⟨fun p ↦ Quot.mk _ (.inl (p.1, σ p.2)), by fun_prop⟩
    fun x ↦ Quot.sound ⟨x, congrArg (fun t : I ↦ (.inl (x, t) : X × I ⊕ Y)) symm_one, rfl⟩

def ofMayCylinder (f : C(X, Y)) : C(f.MappingCylinder, f.AttachingMappingCylinder) where
  toFun := Quot.lift (Sum.elim
      (fun p ↦ (AdjunctionSpace.inr : C(X × I, f.AttachingMappingCylinder)) (p.1, σ p.2))
      (AdjunctionSpace.inl : C(Y, f.AttachingMappingCylinder))) <| by
    rintro _ _ ⟨x, rfl, rfl⟩
    show (AdjunctionSpace.inr : C(X × I, f.AttachingMappingCylinder)) (x, σ 0) =
      (AdjunctionSpace.inl : C(Y, f.AttachingMappingCylinder)) (f x)
    rw [symm_zero]
    exact Quot.sound (AdjunctionSpace.Rel.glue x)
  continuous_toFun :=
    continuous_quot_lift _ (Continuous.sumElim (by fun_prop) (ContinuousMap.continuous _))

theorem exists_homeomorph_mappingCylinder_retraction (f : C(X, Y)) :
    ∃ e : f.AttachingMappingCylinder ≃ₜ f.MappingCylinder,
      (∀ x t, e ((AdjunctionSpace.inr : C(X × I, f.AttachingMappingCylinder)) (x, t)) =
        (Quot.mk _ (Sum.inl (x, σ t)) : f.MappingCylinder)) ∧
      (∀ y, e ((AdjunctionSpace.inl : C(Y, f.AttachingMappingCylinder)) y) =
        MappingCylinder.inclTarget f y) ∧
      (∀ x, e ((AdjunctionSpace.inr : C(X × I, f.AttachingMappingCylinder)) (x, 0)) =
        MappingCylinder.incl f x) ∧
      (∀ c, mayRetraction f (e c) = proj f c) ∧
      ∀ c, proj f (e.symm c) = mayRetraction f c := by
  let e : f.AttachingMappingCylinder ≃ₜ f.MappingCylinder :=
    { toFun := toMayCylinder f
      invFun := ofMayCylinder f
      left_inv := by
        rintro ⟨y | ⟨x, t⟩⟩
        · rfl
        · show (AdjunctionSpace.inr : C(X × I, f.AttachingMappingCylinder)) (x, σ (σ t)) =
            (AdjunctionSpace.inr : C(X × I, f.AttachingMappingCylinder)) (x, t)
          rw [symm_symm]
      right_inv := by
        rintro ⟨⟨x, t⟩ | y⟩
        · show (Quot.mk _ (Sum.inl (x, σ (σ t))) : f.MappingCylinder) =
            Quot.mk _ (Sum.inl (x, t))
          rw [symm_symm]
        · rfl
      continuous_toFun := ContinuousMap.continuous _
      continuous_invFun := ContinuousMap.continuous _ }
  refine ⟨e, fun _ _ ↦ rfl, fun _ ↦ rfl,
    fun x ↦ congrArg (fun t : I ↦ (Quot.mk _ (.inl (x, t)) : f.MappingCylinder)) symm_zero, ?_, ?_⟩
  · rintro ⟨y | ⟨x, t⟩⟩ <;> rfl
  · rintro ⟨⟨x, t⟩ | y⟩ <;> rfl

end ContinuousMap.AttachingMappingCylinder
