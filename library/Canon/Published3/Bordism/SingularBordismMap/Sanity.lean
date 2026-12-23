/-
Tests for the homomorphisms between the oriented bordism groups of spaces and of manifolds.
-/
import Canon.Bordism.Witnesses.SignedCount
import Canon.Bordism.Witnesses.SignedCountInvariant
import Canon.Bordism.Witnesses.WeightedCount
import Canon.Published3.Bordism.SingularBordismMap

/-!
# Tests for `Canon.Published3.Bordism.SingularBordismMap`

The induced homomorphism: its value on the class of a map, the identity, composites, homotopic
maps; it is the only homomorphism with these values.  The forgetful homomorphism: its value, its
compatibility with induced homomorphisms, its factorisation through the oriented bordism group of
the one-point space.  Dimension zero: the values on points, a space for which the forgetful
homomorphism is not injective and one for which it is not surjective.
-/

namespace Published3.SingularBordismMapSanity

open BordismB

universe u v w

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z] {d : ℕ} {M : ClosedOrientedManifold d}

/-! ### The induced homomorphism -/

/-- The class of `f : M → X` goes to the class of `φ ∘ f`. -/
theorem map_mk (φ : C(X, Y)) (f : C(M.carrier, X)) :
    singularBordismMap φ d (SingularBordismGroup.mk f) = SingularBordismGroup.mk (φ.comp f) :=
  rfl

/-- The induced homomorphism is the only one with these values. -/
theorem eq_singularBordismMap (φ : C(X, Y))
    (ψ : SingularBordismGroup X d →+ SingularBordismGroup Y d)
    (h : ∀ (M : ClosedOrientedManifold d) (f : C(M.carrier, X)),
      ψ (SingularBordismGroup.mk f) = SingularBordismGroup.mk (φ.comp f)) :
    ψ = singularBordismMap φ d := by
  ext x
  obtain ⟨M, f⟩ := x
  exact h M f

/-- The identity of a space induces the identity. -/
theorem map_id (x : SingularBordismGroup X d) :
    singularBordismMap (ContinuousMap.id X) d x = x := by
  obtain ⟨M, f⟩ := x
  rfl

/-- A composite of continuous maps induces the composite of the induced homomorphisms. -/
theorem map_comp (χ : C(Y, Z)) (φ : C(X, Y)) :
    singularBordismMap (χ.comp φ) d =
      (singularBordismMap χ d).comp (singularBordismMap φ d) := by
  ext x
  obtain ⟨M, f⟩ := x
  rfl

/-- Homotopic continuous maps induce the same homomorphism. -/
theorem map_eq_of_homotopic {φ ψ : C(X, Y)} (h : φ.Homotopic ψ) :
    singularBordismMap φ d = singularBordismMap ψ d := by
  ext x
  obtain ⟨M, f⟩ := x
  exact SingularBordismGroup.mk_eq_mk_of_homotopic (h.comp (ContinuousMap.Homotopic.refl f))

/-! ### The forgetful homomorphism -/

/-- The class of `f : M → X` goes to the class of `M`. -/
theorem forget_mk (f : C(M.carrier, X)) :
    singularBordismForget X d (SingularBordismGroup.mk f) = BordismGroup.mk M :=
  rfl

/-- The forgetful homomorphisms are compatible with the induced homomorphisms. -/
theorem forget_map (φ : C(X, Y)) :
    (singularBordismForget Y d).comp (singularBordismMap φ d) = singularBordismForget X d := by
  ext x
  obtain ⟨M, f⟩ := x
  rfl

/-- For a one-point space the isomorphism sends the class of a manifold with its only map to the
class of the manifold. -/
theorem point_mk [Unique X] (f : C(M.carrier, X)) :
    singularBordismPoint X d (SingularBordismGroup.mk f) = BordismGroup.mk M :=
  rfl

/-- The inverse of the isomorphism sends the class of a manifold to the class of its map to the
point. -/
theorem point_symm_mk [Unique X] (M : ClosedOrientedManifold d) :
    (singularBordismPoint X d).symm (BordismGroup.mk M) =
      SingularBordismGroup.mk (ContinuousMap.const M.carrier default) :=
  (AddEquiv.symm_apply_eq _).2 rfl

/-- Forgetting the maps to `X` is the homomorphism induced by the map of `X` to a point. -/
theorem forget_eq_point_map :
    singularBordismForget X d = (singularBordismPoint PUnit.{1} d).toAddMonoidHom.comp
      (singularBordismMap (ContinuousMap.const X PUnit.unit) d) := by
  ext x
  obtain ⟨M, f⟩ := x
  rfl

/-- A point `x` of `X` splits the forgetful homomorphism: the maps with the constant value `x`. -/
theorem forget_comp_map_const (x : X) :
    (singularBordismForget X d).comp ((singularBordismMap (ContinuousMap.const PUnit.{1} x) d).comp
      (singularBordismPoint PUnit.{1} d).symm.toAddMonoidHom) = AddMonoidHom.id _ := by
  ext y
  obtain ⟨M, rfl⟩ := BordismGroup.exists_eq_mk y
  exact congrArg (fun z => singularBordismForget X d
    (singularBordismMap (ContinuousMap.const PUnit.{1} x) d z)) (point_symm_mk (X := PUnit.{1}) M)

/-! ### Dimension zero -/

/-- The positive point at one of the two points of a discrete space goes to the positive point at
the other one when the two are exchanged. -/
theorem map_not_true :
    singularBordismMap (⟨not, continuous_of_discreteTopology⟩ : C(Bool, Bool)) 0
      (SingularBordismGroup.mk (ContinuousMap.const point.carrier true)) =
        SingularBordismGroup.mk (ContinuousMap.const point.carrier false) :=
  rfl

/-- Exchanging the two points of a discrete space does not induce the identity. -/
theorem map_not_ne_id :
    singularBordismMap (⟨not, continuous_of_discreteTopology⟩ : C(Bool, Bool)) 0 ≠
      AddMonoidHom.id _ := by
  intro h
  have h1 := DFunLike.congr_fun h
    (SingularBordismGroup.mk (ContinuousMap.const point.carrier true))
  have hc : IsLocallyConstant fun b : Bool => if b then (1 : ℤ) else 0 :=
    IsLocallyConstant.of_discrete _
  have h2 := congrArg (SingularBordismGroup.weightedCountHom _ hc) (map_not_true.symm.trans h1)
  rw [SingularBordismGroup.weightedCountHom_mk_const_point] at h2
  exact absurd (h2.trans (SingularBordismGroup.weightedCountHom_mk_const_point hc true))
    (by decide)

/-- The class of a positive point of a discrete space goes to the class of the positive point. -/
theorem forget_true :
    singularBordismForget Bool 0
      (SingularBordismGroup.mk (ContinuousMap.const point.carrier true)) =
        BordismGroup.mk point :=
  rfl

/-- The class of the positive point in the space with one point goes to the class of the positive
point. -/
theorem point_unit :
    singularBordismPoint Unit 0
      (SingularBordismGroup.mk (ContinuousMap.const point.carrier ())) = BordismGroup.mk point :=
  rfl

/-- For a discrete space of two points the forgetful homomorphism is not injective: it does not
tell the two points apart. -/
theorem not_injective_forget_bool : ¬ Function.Injective (singularBordismForget Bool 0) := by
  intro h
  have h1 : SingularBordismGroup.mk (ContinuousMap.const point.carrier true) =
      SingularBordismGroup.mk (ContinuousMap.const point.carrier false) := h rfl
  have hc : IsLocallyConstant fun b : Bool => if b then (1 : ℤ) else 0 :=
    IsLocallyConstant.of_discrete _
  have h2 := congrArg (SingularBordismGroup.weightedCountHom _ hc) h1
  rw [SingularBordismGroup.weightedCountHom_mk_const_point,
    SingularBordismGroup.weightedCountHom_mk_const_point] at h2
  exact absurd h2 (by decide)

/-- For the empty space the forgetful homomorphism is not surjective: the class of a point is not
the class of a manifold with a map to the empty space. -/
theorem not_surjective_forget_empty : ¬ Function.Surjective (singularBordismForget Empty 0) := by
  intro h
  obtain ⟨⟨M, f⟩, hf⟩ := h (BordismGroup.mk point)
  have : IsEmpty M.carrier := Function.isEmpty f
  obtain ⟨W⟩ := BordismGroup.mk_eq_mk_iff.1 hf
  have h1 := signedCount_eq_of_bordism W
  rw [signedCount_of_isEmpty, signedCount_point] at h1
  exact absurd h1 (by decide)

end Published3.SingularBordismMapSanity
