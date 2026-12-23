import Canon.TensorCat.CStarPositive
import Canon.TensorCat.UnitaryModule
import Canon.TensorCat.Witnesses.FdHilb
import Canon.TensorCat.Witnesses.SignTwist
import Canon.TensorCat.Witnesses.UnitaryRepSqrt
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.UnitaryRestrict

/-!
# The signed double of Hilbert spaces

Two copies of every finite-dimensional Hilbert space, with the linear maps between them and the
adjoint multiplied by `-1` on the maps from one copy to the other. Hilbert spaces act on both
copies alike, and the laws of a unitary module category other than C*-positivity hold, while for
the identity of the line from one copy to the other `f† ∘ f = -1`.

## Main definitions

* `TensorCat.SignedDouble`: the category.
* `TensorCat.SignedDouble.dagger`, `TensorCat.SignedDouble.action`: its dagger and the action of
  Hilbert spaces; they are no global instances.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction DaggerCategory

/-- Two copies of every finite-dimensional Hilbert space, with the linear maps between them. -/
abbrev SignedDouble : Type 1 :=
  InducedCategory FdHilb (Prod.fst : FdHilb × Bool → FdHilb)

namespace SignedDouble

/-- A Hilbert space in one of the two copies. -/
abbrev signed (X : FdHilb) (b : Bool) : SignedDouble :=
  (X, b)

/-- The underlying Hilbert space of an object of the double. -/
abbrev space (X : SignedDouble) : FdHilb :=
  X.1

/-- The sign of the copy of an object of the double. -/
def copySign (X : SignedDouble) : ℂ :=
  if X.2 = true then -1 else 1

/-- The sign squares to one. -/
theorem copySign_mul_self (X : SignedDouble) : copySign X * copySign X = 1 := by
  unfold copySign
  split <;> norm_num

/-- The sign is real. -/
theorem conj_copySign (X : SignedDouble) : starRingEnd ℂ (copySign X) = copySign X := by
  unfold copySign
  split <;> simp

/-- The sign depends on the copy alone. -/
theorem copySign_signed (X : FdHilb) (Y : SignedDouble) :
    copySign (signed X Y.2) = copySign Y :=
  rfl

/-- The maps of the double are those of the underlying Hilbert spaces, additively. -/
instance : Preadditive SignedDouble :=
  Preadditive.inducedCategory _

/-- The maps of the double are those of the underlying Hilbert spaces, linearly. -/
instance : Linear ℂ SignedDouble :=
  Linear.inducedCategory _

/-- The adjoint multiplied by the signs of source and target. -/
@[instance_reducible]
def signedDagger : DaggerCategory SignedDouble where
  dagger {X Y} :=
    { toFun := fun f =>
        InducedCategory.homMk ((copySign X * copySign Y) • FdHilb.adjoint f.hom)
      map_add' := fun f g => InducedCategory.hom_ext <| by
        change _ • FdHilb.adjoint (f.hom + g.hom) = _ • _ + _ • _
        rw [map_add, smul_add]
      map_smul' := fun c f => InducedCategory.hom_ext <| by
        change _ • FdHilb.adjoint (c • f.hom) = starRingEnd ℂ c • _ • _
        rw [map_smulₛₗ, smul_comm] }
  dagger_comp {X Y Z} f g := InducedCategory.hom_ext <| by
    change (copySign X * copySign Z) • FdHilb.adjoint (f.hom ≫ g.hom) =
      ((copySign Y * copySign Z) • FdHilb.adjoint g.hom) ≫
        ((copySign X * copySign Y) • FdHilb.adjoint f.hom)
    rw [FdHilb.adjoint_comp, Linear.smul_comp, Linear.comp_smul, smul_smul]
    congr 1
    calc copySign X * copySign Z = copySign X * (copySign Y * copySign Y) * copySign Z := by
          rw [copySign_mul_self, mul_one]
      _ = copySign Y * copySign Z * (copySign X * copySign Y) := by ring
  dagger_dagger {X Y} f := InducedCategory.hom_ext <| by
    change (copySign Y * copySign X) •
      FdHilb.adjoint ((copySign X * copySign Y) • FdHilb.adjoint f.hom) = f.hom
    rw [map_smulₛₗ, FdHilb.adjoint_adjoint, smul_smul, map_mul, conj_copySign, conj_copySign]
    have h : copySign Y * copySign X * (copySign X * copySign Y) = 1 := by
      calc copySign Y * copySign X * (copySign X * copySign Y)
          = (copySign Y * copySign Y) * (copySign X * copySign X) := by ring
        _ = 1 := by rw [copySign_mul_self, copySign_mul_self, mul_one]
    rw [h, one_smul]

attribute [local instance] signedDagger

/-- The signed dagger of a map is its adjoint multiplied by the signs of the two copies. -/
theorem signedDagger_hom {X Y : SignedDouble} (f : X ⟶ Y) :
    (dagger f).hom = (copySign X * copySign Y) • FdHilb.adjoint f.hom :=
  rfl

/-- Hilbert spaces act on both copies by the tensor product. -/
@[instance_reducible]
def action : MonoidalLeftAction FdHilb SignedDouble where
  actionObj c X := signed (c ⊗ space X) X.2
  actionHomLeft f X := InducedCategory.homMk (f ▷ space X)
  actionHomRight c _ _ g := InducedCategory.homMk (c ◁ g.hom)
  actionHom f g := InducedCategory.homMk (f ⊗ₘ g.hom)
  actionAssocIso c c' X := InducedCategory.isoMk (α_ c c' (space X))
  actionUnitIso X := InducedCategory.isoMk (λ_ (space X))
  actionHom_def f g := InducedCategory.hom_ext (tensorHom_def f g.hom)
  actionHomRight_id c X := InducedCategory.hom_ext (whiskerLeft_id c (space X))
  id_actionHomLeft c X := InducedCategory.hom_ext (id_whiskerRight c (space X))
  actionHom_comp f₁ f₂ g₁ g₂ :=
    InducedCategory.hom_ext (tensorHom_comp_tensorHom f₁ g₁.hom f₂ g₂.hom).symm
  actionAssocIso_hom_naturality f g h :=
    InducedCategory.hom_ext (associator_naturality f g h.hom)
  actionUnitIso_hom_naturality f :=
    InducedCategory.hom_ext (leftUnitor_naturality f.hom).symm
  whiskerLeft_actionHomLeft c _ _ f X :=
    InducedCategory.hom_ext (whisker_assoc c f (space X))
  whiskerRight_actionHomLeft c f X :=
    InducedCategory.hom_ext (whiskerRight_tensor f c (space X) ▸ by simp)
  associator_actionHom c₁ c₂ c₃ X :=
    InducedCategory.hom_ext (pentagon c₁ c₂ c₃ (space X))
  leftUnitor_actionHom c X := InducedCategory.hom_ext (leftUnitor_whiskerRight c (space X))
  rightUnitor_actionHom c X := InducedCategory.hom_ext (triangle c (space X)).symm

attribute [local instance] action FdHilb.adjointDagger

/-- Forgetting the copy is an equivalence with Hilbert spaces. -/
theorem isEquivalence_forgetCopy :
    (inducedFunctor (Prod.fst : FdHilb × Bool → FdHilb)).IsEquivalence where
  essSurj := ⟨fun X => ⟨signed X false, ⟨Iso.refl X⟩⟩⟩

/-- The double is finite abelian and semisimple, being equivalent to Hilbert spaces. -/
theorem isFiniteAbelian_and_isSemisimple_signedDouble :
    IsFiniteAbelian ℂ SignedDouble ∧ IsSemisimple SignedDouble := by
  have := isEquivalence_forgetCopy
  let G := inducedFunctor (Prod.fst : FdHilb × Bool → FdHilb)
  have : G.Additive := ⟨fun {_ _} {_ _} => rfl⟩
  have : G.Linear ℂ := { map_smul := fun _ _ => rfl }
  have : G.asEquivalence.functor.Additive := ‹G.Additive›
  have : G.asEquivalence.functor.Linear ℂ := ‹G.Linear ℂ›
  have : G.asEquivalence.symm.functor.Additive := G.asEquivalence.inverse_additive
  have : G.asEquivalence.symm.functor.Linear ℂ := G.asEquivalence.inverseLinear ℂ
  exact ⟨IsFiniteAbelian.of_equivalence ℂ G.asEquivalence.symm, IsSemisimple.of_isEquivalence G.inv⟩

variable [IsUnitaryFusion FdHilb] in
/-- The double with the signed adjoint satisfies the laws of a unitary module category over
Hilbert spaces other than C*-positivity: it is a finite semisimple module category, `f ∘ f† = 0`
only for `f = 0`, the action commutes with the daggers, and its constraints are unitary. The
signs are not changed by the action. -/
theorem isUnitaryModuleCategory_signedDouble :
    IsModuleCategory ℂ FdHilb SignedDouble ∧
    (IsFiniteAbelian ℂ SignedDouble ∧ IsSemisimple SignedDouble) ∧
    (∀ (X Y : SignedDouble) (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0) ∧
    (∀ (c c' : FdHilb) (X Y : SignedDouble) (f : c ⟶ c') (g : X ⟶ Y),
      dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g) ∧
    (∀ (c c' : FdHilb) (X : SignedDouble),
      dagger (MonoidalLeftActionStruct.actionAssocIso c c' X).hom =
        (MonoidalLeftActionStruct.actionAssocIso c c' X).inv) ∧
    (∀ X : SignedDouble,
      dagger (MonoidalLeftActionStruct.actionUnitIso (C := FdHilb) X).hom =
        (MonoidalLeftActionStruct.actionUnitIso (C := FdHilb) X).inv) := by
  have h := isFiniteAbelian_and_isSemisimple_signedDouble
  have := h.1
  have : MonoidalPreadditive FdHilb := IsMultitensor.monoidalPreadditiveB (k := ℂ)
  have : MonoidalLinear ℂ FdHilb := IsMultitensor.monoidalLinear
  have : ActionLinear ℂ FdHilb SignedDouble :=
    { add_actionHomLeft := fun f g X => InducedCategory.hom_ext
        (MonoidalPreadditive.add_whiskerRight f g)
      actionHomRight_add := fun c _ _ f g => InducedCategory.hom_ext
        (MonoidalPreadditive.whiskerLeft_add f.hom g.hom)
      smul_actionHomLeft := fun r _ _ f X => InducedCategory.hom_ext
        (MonoidalLinear.smul_whiskerRight r f (space X))
      actionHomRight_smul := fun r c _ _ f => InducedCategory.hom_ext
        (MonoidalLinear.whiskerLeft_smul c r f.hom) }
  refine ⟨isModuleCategory_of_isSemisimple ℂ FdHilb SignedDouble, h, ?_, ?_, ?_, ?_⟩
  · exact fun X Y f hf => InducedCategory.hom_ext <| by
        apply FdHilb.eq_zero_of_adjoint_comp_self
        have h1 := congrArg InducedCategory.Hom.hom hf
        change ((copySign X * copySign Y) • FdHilb.adjoint f.hom) ≫ f.hom = 0 at h1
        rw [Linear.smul_comp] at h1
        refine (smul_eq_zero.1 h1).resolve_left fun h0 => ?_
        have h2 := copySign_mul_self X
        have h3 := copySign_mul_self Y
        rcases mul_eq_zero.1 h0 with h4 | h4
        · rw [h4, mul_zero] at h2
          exact zero_ne_one h2
        · rw [h4, mul_zero] at h3
          exact zero_ne_one h3
  · exact fun c c' X Y f g => InducedCategory.hom_ext <| by
        change (copySign X * copySign Y) • FdHilb.adjoint (f ⊗ₘ g.hom) =
          FdHilb.adjoint f ⊗ₘ ((copySign X * copySign Y) • FdHilb.adjoint g.hom)
        rw [FdHilb.adjoint_tensorHom]
        exact (TensorProduct.map_smul_right _ _ _).symm
  · exact fun c c' X => InducedCategory.hom_ext <| by
        change (copySign X * copySign X) • FdHilb.adjoint (α_ c c' (space X)).hom = _
        rw [copySign_mul_self, one_smul, FdHilb.adjoint_associator_hom]
        rfl
  · exact fun X => InducedCategory.hom_ext <| by
        change (copySign X * copySign X) • FdHilb.adjoint (λ_ (space X)).hom = _
        rw [copySign_mul_self, one_smul, FdHilb.adjoint_leftUnitor_hom]
        rfl

/-- The identity of the line from one copy to the other has `f† ∘ f = -1`. -/
theorem copyIso_comp_dagger :
    (InducedCategory.homMk (𝟙 (𝟙_ FdHilb)) :
        signed (𝟙_ FdHilb) false ⟶ signed (𝟙_ FdHilb) true) ≫
      dagger (InducedCategory.homMk (𝟙 (𝟙_ FdHilb))) =
      -𝟙 (signed (𝟙_ FdHilb) false) := by
  apply InducedCategory.hom_ext
  change 𝟙 (𝟙_ FdHilb) ≫ ((1 * -1 : ℂ) • FdHilb.adjoint (𝟙 (𝟙_ FdHilb))) = -𝟙 (𝟙_ FdHilb)
  rw [show FdHilb.adjoint (𝟙 (𝟙_ FdHilb)) = 𝟙 (𝟙_ FdHilb) from
    DaggerCategory.dagger_id (C := FdHilb) (𝟙_ FdHilb),
    one_mul, neg_one_smul, Category.id_comp]

/-- The signed double is not C*-positive: `-1` is no `g† ∘ g` on a line. -/
theorem not_isCStarPositive : ¬ IsCStarPositive SignedDouble := by
  intro h
  obtain ⟨g, hg⟩ := h (InducedCategory.homMk (𝟙 (𝟙_ FdHilb)) :
    signed (𝟙_ FdHilb) false ⟶ signed (𝟙_ FdHilb) true)
  rw [copyIso_comp_dagger] at hg
  have h1 := congrArg InducedCategory.Hom.hom hg
  change -𝟙 (𝟙_ FdHilb) = g.hom ≫ ((1 * 1 : ℂ) • FdHilb.adjoint g.hom) at h1
  rw [mul_one, one_smul] at h1
  have h2 : (-1 : ℂ) = (FdHilb.adjoint g.hom) (g.hom (1 : ℂ)) :=
    congrArg (fun e => e (1 : ℂ)) h1
  have h3 : inner ℂ (1 : ℂ) ((FdHilb.adjoint g.hom) (g.hom (1 : ℂ))) =
      inner ℂ (g.hom (1 : ℂ)) (g.hom (1 : ℂ)) :=
    FdHilb.adjoint_inner_right g.hom (1 : ℂ) (g.hom (1 : ℂ))
  rw [← h2] at h3
  have h4 := congrArg Complex.re h3
  have h5 := inner_self_nonneg (𝕜 := ℂ) (x := g.hom (1 : ℂ))
  rw [RCLike.re_to_complex] at h5
  rw [← h4] at h5
  simp at h5
  linarith

end SignedDouble

end TensorCat

end
