/-
Tests for the partial traces `id ⊗ Tr₊` and `Tr₋ ⊗ id`.
-/
import Canon.TensorCat.PartialTrace
import Canon.TensorCat.Nondegenerate
import Canon.CategoryTheory.Monoidal.Fusion.SphericalStructure
import Canon.Lemmas.Pivotal.LeftLoop
import Canon.Lemmas.Pivotal.NormalizedLoop
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.Pivotal.Trace
import Canon.Lemmas.TensorCat.PointedDoubleDual
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.VecSpherical

/-!
# Tests for the partial traces `id ⊗ Tr₊` and `Tr₋ ⊗ id`

A natural isomorphism `ψ` from the identity functor to the double dual functor is the same datum
as a structure `CategoryTheory.MonoidalCategory.DoubleDualIso` (`equivDoubleDualIso`), and the
traces `Tr₊` and `Tr₋` of an endomorphism are `DoubleDualIso.tracePlus` and
`DoubleDualIso.traceMinus` for this structure. Each component `ψ_Z : Z ≅ Z**` makes the dual `Z*`
a two-sided dual of `Z`; the tests identify `Tr₊`, `Tr₋` and the two partial traces with the
traces and partial traces of the lemma library for this two-sided dual, and derive from it:

* the values on a tensor product: `(id ⊗ Tr₊)(g ⊗ h) = Tr₊(h) · g` and
  `(Tr₋ ⊗ id)(g ⊗ h) = Tr₋(g) · h`;
* the compatibility with endomorphisms of the factor that is kept, and the cyclicity in the
  factor that is traced, which uses the naturality of `ψ`;
* the identity of the source, `Tr₋((id ⊗ Tr₊)(f)) = Tr₊((Tr₋ ⊗ id)(f))`, in every monoidal
  category with duals;
* for finite-dimensional vector spaces, `(id ⊗ Tr₊)(g ⊗ h) = tr(h) g` and
  `(Tr₋ ⊗ id)(g ⊗ h) = tr(g) h`;
* for graded lines, where `ψ` is any family of units `κ`: `(id ⊗ Tr₊)(f) = κ(deg Y) f` and
  `(Tr₋ ⊗ id)(f) = κ(deg X)⁻¹ f`, so that both depend on `ψ`, differ from each other, see only
  the factor that is traced, and involve no second component of `ψ`;
* the agreement with `DoubleDualIso.partialTracePlus` and `DoubleDualIso.partialTraceMinus`, and
  with the partial trace `TensorCat.partialQuantumTrace` used for non-degenerate braidings.
-/

namespace TensorCat.PartialTraceSanity

open CategoryTheory MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (ψ : 𝟭 C ≅ doubleDualFunctor C)

/-- The component of `ψ` at `Z`, an isomorphism from `Z` to its double dual. -/
def component (Z : C) : Z ≅ ((Zᘁ : C)ᘁ : C) :=
  ψ.app Z

/-- A natural isomorphism from the identity functor to the double dual functor is the same datum
as a structure `CategoryTheory.MonoidalCategory.DoubleDualIso`: the same components, with the
same naturality. -/
def equivDoubleDualIso : (𝟭 C ≅ doubleDualFunctor C) ≃ MonoidalCategory.DoubleDualIso C where
  toFun ψ := ⟨fun Z => ψ.app Z, fun f => ψ.hom.naturality f⟩
  invFun φ := NatIso.ofComponents φ.iso (fun f => φ.naturality f)
  left_inv ψ := by
    ext Z
    rfl
  right_inv φ := rfl

/-- The components of the structure that corresponds to `ψ` are those of `ψ`. -/
@[simp] theorem equivDoubleDualIso_iso (Z : C) : (equivDoubleDualIso ψ).iso Z = ψ.app Z :=
  rfl

/-- Link. `Tr₊` is the right trace for the two-sided dual `Z*` of `Z` defined by `ψ_Z`. -/
theorem tracePlus_eq_rightTrace {Z : C} (g : Z ⟶ Z) :
    (equivDoubleDualIso ψ).tracePlus g =
      @Pivotal.rightTrace C _ _ Z (Zᘁ : C) _ (exactPairingCongrRight (component ψ Z)) g :=
  (Pivotal.rightTrace_exactPairingCongrRight (component ψ Z) g).symm

/-- Link. `Tr₋` is the left trace for the two-sided dual `Z*` of `Z` defined by `ψ_Z`. -/
theorem traceMinus_eq_leftTrace {Z : C} (g : Z ⟶ Z) :
    (equivDoubleDualIso ψ).traceMinus g =
      @Pivotal.leftTrace C _ _ Z (Zᘁ : C) _ (exactPairingCongrRight (component ψ Z)) g :=
  (Pivotal.leftTrace_exactPairingCongrRight (component ψ Z) g).symm

/-- Link. `id ⊗ Tr₊` is the partial trace over the right factor `Y`, for the two-sided dual
`Y*` of `Y` defined by `ψ_Y`. -/
theorem partialTracePlus_eq_rightPartialTrace {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    partialTracePlus ψ f =
      @Pivotal.rightPartialTrace C _ _ Y (Yᘁ : C) _ (exactPairingCongrRight (component ψ Y))
        X X f := by
  rw [Pivotal.rightPartialTrace_exactPairingCongrRight]
  dsimp only [partialTracePlus, component, Iso.app_hom]
  monoidal

/-- Link. `Tr₋ ⊗ id` is the partial trace over the left factor `X`, for the two-sided dual
`X*` of `X` defined by `ψ_X`. -/
theorem partialTraceMinus_eq_leftPartialTrace {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    partialTraceMinus ψ f =
      @Pivotal.leftPartialTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight (component ψ X))
        Y Y f := by
  let _ : ExactPairing (Xᘁ : C) X := exactPairingCongrRight (component ψ X)
  have h : η_ (Xᘁ : C) X = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (component ψ X).inv := rfl
  dsimp only [Pivotal.leftPartialTrace, partialTraceMinus]
  rw [h]
  dsimp only [component, Iso.app_inv]
  monoidal

/-- Link. `id ⊗ Tr₊` is the partial trace `TensorCat.partialQuantumTrace` that closes the
second factor with the component `ψ_Y`, used to state that a braiding is non-degenerate. -/
theorem partialTracePlus_eq_partialQuantumTrace {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    partialTracePlus ψ f = partialQuantumTrace (ψ.hom.app Y) f := by
  dsimp only [partialTracePlus, partialQuantumTrace]
  monoidal

/-- Link. `id ⊗ Tr₊` is the partial trace `DoubleDualIso.partialTracePlus` of the structure
with the components of `ψ`. -/
theorem partialTracePlus_eq_doubleDualIso {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    partialTracePlus ψ f = (equivDoubleDualIso ψ).partialTracePlus f := by
  dsimp only [partialTracePlus, MonoidalCategory.DoubleDualIso.partialTracePlus,
    equivDoubleDualIso_iso, Iso.app_hom]
  monoidal

/-- Link. `Tr₋ ⊗ id` is the partial trace `DoubleDualIso.partialTraceMinus` of the structure
with the components of `ψ`. -/
theorem partialTraceMinus_eq_doubleDualIso {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    partialTraceMinus ψ f = (equivDoubleDualIso ψ).partialTraceMinus f := by
  dsimp only [partialTraceMinus, MonoidalCategory.DoubleDualIso.partialTraceMinus,
    equivDoubleDualIso_iso, Iso.app_inv]
  monoidal

/-- Value. On a tensor product of endomorphisms, `id ⊗ Tr₊` keeps the first and multiplies it
by the trace `Tr₊` of the second. -/
theorem partialTracePlus_tensorHom {X Y : C} (g : X ⟶ X) (h : Y ⟶ Y) :
    partialTracePlus ψ (g ⊗ₘ h) =
      g ≫ (ρ_ X).inv ≫ X ◁ (equivDoubleDualIso ψ).tracePlus h ≫ (ρ_ X).hom := by
  rw [partialTracePlus_eq_rightPartialTrace, tracePlus_eq_rightTrace]
  exact @Pivotal.rightPartialTrace_tensorHom C _ _ Y (Yᘁ : C) _
    (exactPairingCongrRight (component ψ Y)) X X g h

/-- Value. On a tensor product of endomorphisms, `Tr₋ ⊗ id` keeps the second and multiplies it
by the trace `Tr₋` of the first. -/
theorem partialTraceMinus_tensorHom {X Y : C} (g : X ⟶ X) (h : Y ⟶ Y) :
    partialTraceMinus ψ (g ⊗ₘ h) =
      (λ_ Y).inv ≫ (equivDoubleDualIso ψ).traceMinus g ▷ Y ≫ (λ_ Y).hom ≫ h := by
  rw [partialTraceMinus_eq_leftPartialTrace, traceMinus_eq_leftTrace]
  exact @Pivotal.RigidDuals.leftPartialTrace_tensorHom C _ _ X (Xᘁ : C) _
    (exactPairingCongrRight (component ψ X)) Y Y g h

/-- Property. `id ⊗ Tr₊` commutes with composition with endomorphisms of the factor `X`. -/
theorem partialTracePlus_comp_whiskerRight {X Y : C} (a b : X ⟶ X) (f : X ⊗ Y ⟶ X ⊗ Y) :
    partialTracePlus ψ (a ▷ Y ≫ f ≫ b ▷ Y) = a ≫ partialTracePlus ψ f ≫ b := by
  simp only [partialTracePlus_eq_rightPartialTrace]
  rw [@Pivotal.rightPartialTrace_comp_left C _ _ Y (Yᘁ : C) _
      (exactPairingCongrRight (component ψ Y)),
    @Pivotal.rightPartialTrace_comp_right C _ _ Y (Yᘁ : C) _
      (exactPairingCongrRight (component ψ Y))]

/-- Property. `Tr₋ ⊗ id` commutes with composition with endomorphisms of the factor `Y`. -/
theorem partialTraceMinus_comp_whiskerLeft {X Y : C} (a b : Y ⟶ Y) (f : X ⊗ Y ⟶ X ⊗ Y) :
    partialTraceMinus ψ (X ◁ a ≫ f ≫ X ◁ b) = a ≫ partialTraceMinus ψ f ≫ b := by
  simp only [partialTraceMinus_eq_leftPartialTrace]
  rw [@Pivotal.leftPartialTrace_comp_left C _ _ X (Xᘁ : C) _
      (exactPairingCongrRight (component ψ X)),
    @Pivotal.leftPartialTrace_comp_right C _ _ X (Xᘁ : C) _
      (exactPairingCongrRight (component ψ X))]

/-- Property. `Tr₊` is cyclic, `Tr₊(g h) = Tr₊(h g)`, because `ψ` is natural. -/
theorem tracePlus_comp_comm {Z W : C} (g : Z ⟶ W) (h : W ⟶ Z) :
    (equivDoubleDualIso ψ).tracePlus (g ≫ h) = (equivDoubleDualIso ψ).tracePlus (h ≫ g) := by
  rw [tracePlus_eq_rightTrace, tracePlus_eq_rightTrace]
  exact @Pivotal.rightTrace_cyclic C _ _ Z (Zᘁ : C) W (Wᘁ : C) _
    (exactPairingCongrRight (component ψ Z)) _ (exactPairingCongrRight (component ψ W)) g
    (Pivotal.RigidDuals.matesAgree_congrRight (component ψ) (fun f => ψ.hom.naturality f) g) h

/-- Property. `Tr₋` is cyclic, `Tr₋(g h) = Tr₋(h g)`, because `ψ` is natural. -/
theorem traceMinus_comp_comm {Z W : C} (g : Z ⟶ W) (h : W ⟶ Z) :
    (equivDoubleDualIso ψ).traceMinus (g ≫ h) = (equivDoubleDualIso ψ).traceMinus (h ≫ g) := by
  rw [traceMinus_eq_leftTrace, traceMinus_eq_leftTrace]
  exact @Pivotal.leftTrace_cyclic C _ _ Z (Zᘁ : C) W (Wᘁ : C) _
    (exactPairingCongrRight (component ψ Z)) _ (exactPairingCongrRight (component ψ W)) g
    (Pivotal.RigidDuals.matesAgree_congrRight (component ψ) (fun f => ψ.hom.naturality f) g) h

/-- Property. `id ⊗ Tr₊` is cyclic in the factor that is traced, because `ψ` is natural. -/
theorem partialTracePlus_whiskerLeft_comp_comm {X Y : C} (p : Y ⟶ Y) (f : X ⊗ Y ⟶ X ⊗ Y) :
    partialTracePlus ψ (X ◁ p ≫ f) = partialTracePlus ψ (f ≫ X ◁ p) := by
  simp only [partialTracePlus_eq_rightPartialTrace]
  exact @Pivotal.rightPartialTrace_cyclic C _ _ Y (Yᘁ : C) Y (Yᘁ : C) _
    (exactPairingCongrRight (component ψ Y)) _ (exactPairingCongrRight (component ψ Y)) X X p
    (Pivotal.RigidDuals.matesAgree_congrRight (component ψ) (fun f => ψ.hom.naturality f) p) f

/-- Property. `Tr₋ ⊗ id` is cyclic in the factor that is traced, because `ψ` is natural. -/
theorem partialTraceMinus_whiskerRight_comp_comm {X Y : C} (p : X ⟶ X) (f : X ⊗ Y ⟶ X ⊗ Y) :
    partialTraceMinus ψ (p ▷ Y ≫ f) = partialTraceMinus ψ (f ≫ p ▷ Y) := by
  simp only [partialTraceMinus_eq_leftPartialTrace]
  exact @Pivotal.leftPartialTrace_cyclic C _ _ X (Xᘁ : C) X (Xᘁ : C) _
    (exactPairingCongrRight (component ψ X)) _ (exactPairingCongrRight (component ψ X)) Y Y p
    (Pivotal.RigidDuals.matesAgree_congrRight (component ψ) (fun f => ψ.hom.naturality f) p) f

/-- The identity of the source: `Tr₋` of the endomorphism `(id ⊗ Tr₊)(f)` of `X` is `Tr₊` of
the endomorphism `(Tr₋ ⊗ id)(f)` of `Y`. -/
theorem traceMinus_partialTracePlus {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    (equivDoubleDualIso ψ).traceMinus (partialTracePlus ψ f) =
      (equivDoubleDualIso ψ).tracePlus (partialTraceMinus ψ f) := by
  rw [traceMinus_eq_leftTrace, tracePlus_eq_rightTrace, partialTracePlus_eq_rightPartialTrace,
    partialTraceMinus_eq_leftPartialTrace]
  exact @Pivotal.leftTrace_rightPartialTrace C _ _ Y (Yᘁ : C) X (Xᘁ : C) _
    (exactPairingCongrRight (component ψ Y)) _ (exactPairingCongrRight (component ψ X)) f

end General

section Pivotal

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The pivotal isomorphisms of a pivotal category, as a natural isomorphism from the identity
functor to the double dual functor. -/
def pivotalNatIso : 𝟭 C ≅ doubleDualFunctor C :=
  NatIso.ofComponents (fun X => PivotalCategoryB.pivotalIso X)
    (fun f => PivotalCategoryB.pivotalIso_naturality f)

variable {C}

/-- Link. For the pivotal isomorphisms of a pivotal category, `Tr₊` is the right trace. -/
theorem tracePlus_pivotalNatIso {Z : C} (g : Z ⟶ Z) :
    (equivDoubleDualIso (pivotalNatIso C)).tracePlus g = PivotalCategoryB.rightTrace g :=
  rfl

/-- Link. For the pivotal isomorphisms of a pivotal category, `Tr₋` is the left trace. -/
theorem traceMinus_pivotalNatIso {Z : C} (g : Z ⟶ Z) :
    (equivDoubleDualIso (pivotalNatIso C)).traceMinus g = PivotalCategoryB.leftTrace g :=
  rfl

end Pivotal

section Vec

variable {K : Type u} [Field K] [PivotalCategoryB (FGModuleCat.{u} K)]

/-- Example. For finite-dimensional vector spaces, `(id ⊗ Tr₊)(g ⊗ h)` is `tr(h) g`. -/
theorem partialTracePlus_fgModuleCat {V W : FGModuleCat.{u} K} (g : V ⟶ V) (h : W ⟶ W) :
    partialTracePlus (pivotalNatIso (FGModuleCat.{u} K)) (g ⊗ₘ h) =
      LinearMap.trace K W h.hom.hom • g := by
  rw [partialTracePlus_tensorHom, tracePlus_pivotalNatIso, fgModuleCat_pivotal_rightTrace]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, Iso.inv_hom_id]

/-- Example. For finite-dimensional vector spaces, `(Tr₋ ⊗ id)(g ⊗ h)` is `tr(g) h`. -/
theorem partialTraceMinus_fgModuleCat {V W : FGModuleCat.{u} K} (g : V ⟶ V) (h : W ⟶ W) :
    partialTraceMinus (pivotalNatIso (FGModuleCat.{u} K)) (g ⊗ₘ h) =
      LinearMap.trace K V g.hom.hom • h := by
  rw [partialTraceMinus_tensorHom, traceMinus_pivotalNatIso, fgModuleCat_pivotal_leftTrace]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id_assoc]

/-- Example. For finite-dimensional vector spaces, `id ⊗ Tr₊` of the identity of `V ⊗ W` is
the identity of `V` multiplied by the dimension of `W`. -/
theorem partialTracePlus_fgModuleCat_id (V W : FGModuleCat.{u} K) :
    partialTracePlus (pivotalNatIso (FGModuleCat.{u} K)) (𝟙 (V ⊗ W)) =
      (Module.finrank K W : K) • 𝟙 V := by
  rw [← id_tensorHom_id, partialTracePlus_fgModuleCat, FGModuleCat.hom_hom_id,
    LinearMap.trace_id]

/-- Example. For finite-dimensional vector spaces, `Tr₋ ⊗ id` of the identity of `V ⊗ W` is
the identity of `W` multiplied by the dimension of `V`. -/
theorem partialTraceMinus_fgModuleCat_id (V W : FGModuleCat.{u} K) :
    partialTraceMinus (pivotalNatIso (FGModuleCat.{u} K)) (𝟙 (V ⊗ W)) =
      (Module.finrank K V : K) • 𝟙 W := by
  rw [← id_tensorHom_id, partialTraceMinus_fgModuleCat, FGModuleCat.hom_hom_id,
    LinearMap.trace_id]

end Vec

section Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}
  (κ : G → Rˣ)

/-- Value. In the graded lines with `ψ` given by the units `κ`, `Tr₊(g) = κ(deg Z) g`. -/
theorem scalar_tracePlus {z : Pointed b} (g : z ⟶ z) :
    Pointed.scalar ((equivDoubleDualIso (Pointed.doubleDualNatIso κ)).tracePlus g) =
      Pointed.scalar g * κ z.deg := by
  dsimp only [MonoidalCategory.DoubleDualIso.tracePlus]
  simp only [Pointed.scalar_comp, Pointed.scalar_coevaluation, Pointed.scalar_whiskerRight,
    Pointed.scalar_evaluation, one_mul, mul_one]
  exact congrArg (Pointed.scalar g * ·) (Pointed.scalar_doubleDualNatIso_hom_app (b := b) κ z)

/-- Value. In the graded lines with `ψ` given by the units `κ`, `Tr₋(g) = κ(deg Z)⁻¹ g`. -/
theorem scalar_traceMinus {z : Pointed b} (g : z ⟶ z) :
    Pointed.scalar ((equivDoubleDualIso (Pointed.doubleDualNatIso κ)).traceMinus g) =
      ↑(κ z.deg)⁻¹ * Pointed.scalar g := by
  dsimp only [MonoidalCategory.DoubleDualIso.traceMinus]
  simp only [Pointed.scalar_comp, Pointed.scalar_coevaluation, Pointed.scalar_whiskerLeft,
    Pointed.scalar_evaluation, one_mul, mul_one]
  exact congrArg (· * Pointed.scalar g) (Pointed.scalar_doubleDualNatIso_inv_app (b := b) κ z)

/-- Value. In the graded lines with `ψ` given by the units `κ`, `(id ⊗ Tr₊)(f)` is `f`
multiplied by the unit of the degree of the second factor alone. -/
theorem scalar_partialTracePlus {x y : Pointed b} (f : x ⊗ y ⟶ x ⊗ y) :
    Pointed.scalar (partialTracePlus (Pointed.doubleDualNatIso κ) f) =
      Pointed.scalar f * κ y.deg := by
  have h := Pointed.scalar_doubleDualNatIso_hom_app (b := b) κ y
  dsimp only [Functor.id_obj, doubleDualFunctor] at h
  dsimp only [partialTracePlus, Functor.id_obj, doubleDualFunctor]
  simp [h]

/-- Value. In the graded lines with `ψ` given by the units `κ`, `(Tr₋ ⊗ id)(f)` is `f`
multiplied by the inverse of the unit of the degree of the first factor alone. -/
theorem scalar_partialTraceMinus {x y : Pointed b} (f : x ⊗ y ⟶ x ⊗ y) :
    Pointed.scalar (partialTraceMinus (Pointed.doubleDualNatIso κ) f) =
      ↑(κ x.deg)⁻¹ * Pointed.scalar f := by
  have h := Pointed.scalar_doubleDualNatIso_inv_app (b := b) κ x
  dsimp only [Functor.id_obj, doubleDualFunctor] at h
  dsimp only [partialTraceMinus, Functor.id_obj, doubleDualFunctor]
  simp [h]

/-- Example. For the rational lines graded by `ℤ` with `ψ` given by `n ↦ 2 ^ n`, the partial
trace `id ⊗ Tr₊` of the identity of the product of the lines of degrees `1` and `2` is `2 ^ 2`:
only the degree `2` of the second line counts, not the degree `3` of the product. -/
theorem scalar_partialTracePlus_twoPow :
    Pointed.scalar (partialTracePlus
      (Pointed.doubleDualNatIso (b := Pointed.trivialBicharacter ℚ ℤ) Pointed.twoPowCharacter)
      (𝟙 ((⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⊗ ⟨2⟩))) = 4 := by
  rw [scalar_partialTracePlus]
  norm_num [Pointed.twoPowCharacter]

/-- Example. For the same lines and the same `ψ`, the partial trace `Tr₋ ⊗ id` of the identity
of the product of the lines of degrees `2` and `1` is `2 ^ (-2)`: only the degree `2` of the
first line counts. -/
theorem scalar_partialTraceMinus_twoPow :
    Pointed.scalar (partialTraceMinus
      (Pointed.doubleDualNatIso (b := Pointed.trivialBicharacter ℚ ℤ) Pointed.twoPowCharacter)
      (𝟙 ((⟨2⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⊗ ⟨1⟩))) = 1 / 4 := by
  rw [scalar_partialTraceMinus]
  norm_num [Pointed.twoPowCharacter]

/-- Example. The constant family of units `2` is a natural isomorphism `ψ` of the rational
lines that is not monoidal. For it `id ⊗ Tr₊` of the identity is `2`: the component of `ψ`
enters once, at the second factor, and no component at a dual does. -/
theorem scalar_partialTracePlus_const :
    Pointed.scalar (partialTracePlus
      (Pointed.doubleDualNatIso (b := Pointed.trivialBicharacter ℚ ℤ)
        fun _ => Units.mk0 2 two_ne_zero)
      (𝟙 ((⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⊗ ⟨2⟩))) = 2 := by
  rw [scalar_partialTracePlus]
  norm_num

/-- Example. For the constant family of units `2`, `Tr₋ ⊗ id` of the identity is `1 / 2`: the
inverse of the component of `ψ` enters once, at the first factor. -/
theorem scalar_partialTraceMinus_const :
    Pointed.scalar (partialTraceMinus
      (Pointed.doubleDualNatIso (b := Pointed.trivialBicharacter ℚ ℤ)
        fun _ => Units.mk0 2 two_ne_zero)
      (𝟙 ((⟨2⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⊗ ⟨1⟩))) = 1 / 2 := by
  rw [scalar_partialTraceMinus]
  norm_num

/-- The partial trace `id ⊗ Tr₊` depends on `ψ`: the families `n ↦ 2 ^ n` and `n ↦ 1` give
different endomorphisms. -/
theorem partialTracePlus_twoPow_ne_one :
    partialTracePlus
        (Pointed.doubleDualNatIso (b := Pointed.trivialBicharacter ℚ ℤ) Pointed.twoPowCharacter)
        (𝟙 ((⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⊗ ⟨2⟩)) ≠
      partialTracePlus (Pointed.doubleDualNatIso (b := Pointed.trivialBicharacter ℚ ℤ) fun _ => 1)
        (𝟙 ((⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⊗ ⟨2⟩)) := by
  intro h
  have h' := congrArg Pointed.scalar h
  rw [scalar_partialTracePlus_twoPow, scalar_partialTracePlus] at h'
  norm_num at h'

/-- The two partial traces of an endomorphism of `X ⊗ X` differ in general: for the line of
degree `1` and `ψ` given by `n ↦ 2 ^ n` they are `2` and `1 / 2` on the identity. -/
theorem partialTracePlus_ne_partialTraceMinus :
    partialTracePlus
        (Pointed.doubleDualNatIso (b := Pointed.trivialBicharacter ℚ ℤ) Pointed.twoPowCharacter)
        (𝟙 ((⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⊗ ⟨1⟩)) ≠
      partialTraceMinus
        (Pointed.doubleDualNatIso (b := Pointed.trivialBicharacter ℚ ℤ) Pointed.twoPowCharacter)
        (𝟙 ((⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⊗ ⟨1⟩)) := by
  intro h
  have h' := congrArg Pointed.scalar h
  rw [scalar_partialTracePlus, scalar_partialTraceMinus] at h'
  norm_num [Pointed.twoPowCharacter] at h'

end Pointed

/-! ### Vector spaces, with the pivotal structure in the statement -/

section VecExists

/-- Example, with nothing assumed.  Finite-dimensional vector spaces have a pivotal structure,
the canonical isomorphisms from the spaces to their double duals, and for it
`(id ⊗ Tr₊)(g ⊗ h)` is `tr(h) g` and `(Tr₋ ⊗ id)(g ⊗ h)` is `tr(g) h`. -/
theorem exists_pivotalCategory_partialTrace_fgModuleCat (K : Type u) [Field K] :
    ∃ P : PivotalCategoryB (FGModuleCat.{u} K),
      (∀ V : FGModuleCat.{u} K, (P.pivotalIso V).hom.hom.hom = Module.Dual.eval K V) ∧
      ∀ {V W : FGModuleCat.{u} K} (g : V ⟶ V) (h : W ⟶ W),
        partialTracePlus (pivotalNatIso (FGModuleCat.{u} K)) (g ⊗ₘ h) =
          LinearMap.trace K W h.hom.hom • g ∧
        partialTraceMinus (pivotalNatIso (FGModuleCat.{u} K)) (g ⊗ₘ h) =
          LinearMap.trace K V g.hom.hom • h := by
  obtain ⟨P, hP⟩ := fgModuleCat_exists_pivotalCategory (K := K)
  exact ⟨P, hP, fun g h => ⟨partialTracePlus_fgModuleCat g h, partialTraceMinus_fgModuleCat g h⟩⟩

end VecExists

end TensorCat.PartialTraceSanity
