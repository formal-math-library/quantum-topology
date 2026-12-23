import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.Published2.ScalarAction.Finite
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.BimoduleEquivalent
import Canon.TensorCat.TC.Vect

/-!
# Tests for modules over commutative semisimple algebras as finite tensor categories
-/

namespace Published2.ScalarActionSanity

open CategoryTheory MonoidalCategory ScalarAction TensorCat

universe w

section TensorCategory

variable (k S : Type w) [Field k] [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S]

/-- Comparison: for `S = k` it is the tensor category of finite-dimensional vector spaces. -/
theorem finTensorCat_self : finTensorCat k k = FinTensorCat.vect k :=
  rfl

/-- Property: the unit object is simple exactly when `S` is a field. -/
theorem simple_unit_iff : Simple (𝟙_ (finTensorCat k S).carrier) ↔ IsField S :=
  (FiniteModules.simple_iff_isSimpleModule (𝟙_ (FGModuleCat.{w} S))).trans <|
    (isSimpleModule_iff S S).trans Ring.isField_iff_isSimpleOrder_ideal.symm

/-- Example: over `k × k` the unit object is not simple. -/
theorem not_simple_unit_prod : ¬ Simple (𝟙_ (finTensorCat k (k × k)).carrier) := by
  rw [simple_unit_iff]
  intro h
  obtain ⟨x, hx⟩ := h.mul_inv_cancel (a := ((1, 0) : k × k)) (by simp)
  exact zero_ne_one ((zero_mul x.2).symm.trans (congrArg Prod.snd hx))

end TensorCategory

section Regular

attribute [local instance] scalars isScalarTower_scalars

variable (S : Type w) [CommRing S]

private noncomputable def swap (V M : FGModuleCat.{w} S) :
    (leftAction S S).actionObj V M ≅ V ⊗ M :=
  β_ M V

@[instance_reducible]
private noncomputable def leftLinear : @Functor.LeftLinear (FGModuleCat.{w} S) (FGModuleCat.{w} S)
    _ _ (𝟭 _) (FGModuleCat.{w} S) _ _ (leftAction S S) (selfLeftAction _) :=
  @leftLinearOfLineator (FGModuleCat.{w} S) _ _ (FGModuleCat.{w} S) (FGModuleCat.{w} S) _ _
    (leftAction S S) (selfLeftAction _) (𝟭 _) (swap S)
    (fun _ _ => hom_ext <| ext_left fun _ => AddMonoidHom.ext fun _ => rfl)
    (fun _ _ _ _ => hom_ext <| ext_left fun _ => AddMonoidHom.ext fun _ => rfl)
    (fun _ _ _ => hom_ext <| ext_left fun _ => ext_left fun _ => AddMonoidHom.ext fun _ => rfl)
    (fun _ => hom_ext <| ext_left fun _ => AddMonoidHom.ext fun _ => rfl)

@[instance_reducible]
private noncomputable def rightLinear :
    @Functor.RightLinear (FGModuleCat.{w} S) (FGModuleCat.{w} S) _ _ (𝟭 _) (FGModuleCat.{w} S)
      _ _ (letI := leftAction S S; braidedRightAction _ _) (selRightfAction _) :=
  @rightLinearOfLineator (FGModuleCat.{w} S) _ _ (FGModuleCat.{w} S) (FGModuleCat.{w} S) _ _
    (letI := leftAction S S; braidedRightAction _ _) (selRightfAction _) (𝟭 _) (fun M V => Iso.refl (M ⊗ V))
    (fun _ _ _ _ => hom_ext <| ext_left fun _ => AddMonoidHom.ext fun _ => rfl)
    (fun _ _ => hom_ext <| ext_left fun _ => AddMonoidHom.ext fun _ => rfl)
    (fun _ _ _ => hom_ext <| ext_left fun _ => ext_left fun _ => AddMonoidHom.ext fun _ => rfl)
    (fun _ => hom_ext <| ext_left fun _ => AddMonoidHom.ext fun _ => rfl)

/-- Comparison: for `S = T = A` it is the identity bimodule category of the tensor category of
`S`-modules, up to equivalence. -/
theorem isEquivalent_regular (k : Type w) [Field k] [Algebra k S] [Module.Finite k S]
    [IsSemisimpleRing S] :
    (finBimodCat k S S S).IsEquivalent (FinBimodCat.regular (finTensorCat k S)) :=
  ⟨{  toFunctor := 𝟭 (FGModuleCat.{w} S)
      leftLinear := leftLinear S
      rightLinear := rightLinear S
      isRightExactLinear := isRightExactLinear_id
      middle := fun _ _ _ => hom_ext (A := S) <|
        ext_right fun _ => ext_left fun _ => AddMonoidHom.ext fun _ => rfl },
    inferInstanceAs (𝟭 (FGModuleCat.{w} S)).IsEquivalence⟩

end Regular

end Published2.ScalarActionSanity
