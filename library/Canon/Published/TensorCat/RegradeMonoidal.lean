/-
Monoidal functors between categories of graded vector spaces.
-/
import Canon.Published.TensorCat.Regrade
import Mathlib.Tactic.LinearCombination

/-!
# Monoidal functors between categories of graded vector spaces

Let `ω₁` and `ω₂` be 3-cocycles on groups `G₁` and `G₂` with values in the units of `k`, and let
`f : G₁ →* G₂` be a homomorphism. A monoidal structure on the functor
`Vec_{G₁}^{ω₁} ⥤ Vec_{G₂}^{ω₂}` along `f` is given by a function `μ : G₁ → G₁ → kˣ` whose coboundary
is the quotient of `ω₁` by the pullback of `ω₂`. For `f = id` this compares the associators that two
cohomologous cocycles give.

* `Published.TensorCat.IsTensorCochain ω₁ ω₂ f μ`: the condition on `μ`.
* `Published.TensorCat.regradeTensorIso ω₂ f μ X Y`: multiplication by the values of `μ`, from the
  tensor product of the images of `X` and `Y` to the image of `X ⊗ Y`.
* `Published.TensorCat.regradeMonoidal h`: the monoidal structure on `regrade ω₁ ω₂ f`.
-/

universe u v w

open CategoryTheory MonoidalCategory groupCohomology

namespace Published.TensorCat

open _root_.TensorCat

variable {k : Type u} [CommRing k] {G₁ : Type v} {G₂ : Type w} [Group G₁] [Group G₂]

/-- The condition on a function `μ : G₁ → G₁ → kˣ` to be a monoidal structure on the functor along
`f`: the cocycle `ω₁` is the pullback of `ω₂` along `f` times the coboundary of `μ`.

See more: egno-tensor-categories p.50 -/
def IsTensorCochain (ω₁ : mulCocycles₃ G₁ kˣ) (ω₂ : mulCocycles₃ G₂ kˣ) (f : G₁ →* G₂)
    (μ : G₁ → G₁ → kˣ) : Prop :=
  ∀ g h l : G₁, ω₁.1 g h l * μ (g * h) l * μ g h = μ g (h * l) * μ h l * ω₂.1 (f g) (f h) (f l)

section

variable {ω₁ : mulCocycles₃ G₁ kˣ} {ω₂ : mulCocycles₃ G₂ kˣ} {f : G₁ →* G₂} {μ : G₁ → G₁ → kˣ}

theorem degPreserving_regrade {X Y : VecG k ω₁} {e : X.ι ≃ Y.ι}
    (he : VecG.Obj.DegPreserving X Y e) :
    VecG.Obj.DegPreserving (regradeObj ω₂ f X) (regradeObj ω₂ f Y) e :=
  fun i => congrArg f (he i)

theorem degPreserving_regrade_tensor (X Y : VecG k ω₁) :
    VecG.Obj.DegPreserving (regradeObj ω₂ f X ⊗ regradeObj ω₂ f Y) (regradeObj ω₂ f (X ⊗ Y))
      (Equiv.refl (X.ι × Y.ι)) :=
  fun p => map_mul f (X.deg p.1) (Y.deg p.2)

theorem degPreserving_regrade_unit :
    VecG.Obj.DegPreserving (𝟙_ (VecG k ω₂)) (regradeObj ω₂ f (𝟙_ (VecG k ω₁)))
      (Equiv.refl PUnit) :=
  fun _ => map_one f

theorem regradeHom_mono {X Y : VecG k ω₁} {e : X.ι ≃ Y.ι} (he : VecG.Obj.DegPreserving X Y e)
    (s : X.ι → k) :
    regradeHom ω₂ f (VecG.mono e he s) =
      VecG.mono (X := regradeObj ω₂ f X) (Y := regradeObj ω₂ f Y) e (degPreserving_regrade he) s :=
  rfl

theorem IsTensorCochain.map_one_left (h : IsTensorCochain ω₁ ω₂ f μ) (g : G₁) :
    ω₁.1 1 1 g * μ 1 1 = μ 1 g * ω₂.1 1 1 (f g) := by
  have h1 := h 1 1 g
  simp only [one_mul, map_one] at h1
  rw [mul_right_comm, mul_comm _ (μ 1 g), mul_assoc (μ 1 g)] at h1
  exact mul_left_cancel h1

theorem IsTensorCochain.map_one_right (h : IsTensorCochain ω₁ ω₂ f μ) (g : G₁) :
    ω₁.1 g 1 1 * μ g 1 = μ 1 1 * ω₂.1 (f g) 1 1 := by
  have h1 := h g 1 1
  simp only [mul_one, map_one] at h1
  rw [mul_comm _ (μ g 1), mul_assoc (μ g 1)] at h1
  exact mul_left_cancel h1

end

/-- The isomorphism `F X ⊗ F Y ≅ F (X ⊗ Y)` that a function `μ` gives for the functor `F` along `f`:
on `δ_(f g) ⊗ δ_(f h)` it is multiplication by `μ g h`.

See more: egno-tensor-categories p.50 -/
def regradeTensorIso {ω₁ : mulCocycles₃ G₁ kˣ} (ω₂ : mulCocycles₃ G₂ kˣ) (f : G₁ →* G₂)
    (μ : G₁ → G₁ → kˣ) (X Y : VecG k ω₁) :
    regradeObj ω₂ f X ⊗ regradeObj ω₂ f Y ≅ regradeObj ω₂ f (X ⊗ Y) :=
  VecG.monoIso (Equiv.refl (X.ι × Y.ι)) (degPreserving_regrade_tensor X Y)
    fun p => μ (X.deg p.1) (Y.deg p.2)

/-- The isomorphism `𝟙 ≅ F 𝟙` for the functor `F` along `f`: multiplication by `(μ 1 1)⁻¹`. -/
def regradeUnitIso (ω₁ : mulCocycles₃ G₁ kˣ) (ω₂ : mulCocycles₃ G₂ kˣ) (f : G₁ →* G₂)
    (μ : G₁ → G₁ → kˣ) : 𝟙_ (VecG k ω₂) ≅ regradeObj ω₂ f (𝟙_ (VecG k ω₁)) :=
  VecG.monoIso (Equiv.refl PUnit) degPreserving_regrade_unit fun _ => (μ 1 1)⁻¹

section

variable {ω₁ : mulCocycles₃ G₁ kˣ} {ω₂ : mulCocycles₃ G₂ kˣ} {f : G₁ →* G₂} {μ : G₁ → G₁ → kˣ}

theorem regradeTensorIso_natural {X X' Y Y' : VecG k ω₁} (φ : X ⟶ X') (ψ : Y ⟶ Y') :
    (regradeHom ω₂ f φ ⊗ₘ regradeHom ω₂ f ψ) ≫ (regradeTensorIso ω₂ f μ X' Y').hom =
      (regradeTensorIso ω₂ f μ X Y).hom ≫ regradeHom ω₂ f (φ ⊗ₘ ψ) := by
  apply VecG.hom_ext
  rintro ⟨i, j⟩ ⟨i', j'⟩
  simp only [regradeTensorIso, VecG.monoIso_hom]
  rw [VecG.mat_comp_mono, VecG.mat_mono_comp]
  change VecG.mat φ i i' * VecG.mat ψ j j' * (μ (X'.deg i') (Y'.deg j') : k) =
    (μ (X.deg i) (Y.deg j) : k) * (VecG.mat φ i i' * VecG.mat ψ j j')
  by_cases h₁ : X.deg i = X'.deg i'
  · by_cases h₂ : Y.deg j = Y'.deg j'
    · rw [h₁, h₂, mul_comm]
    · simp [VecG.mat_eq_zero ψ h₂]
  · simp [VecG.mat_eq_zero φ h₁]

theorem regradeTensorIso_associativity (h : IsTensorCochain ω₁ ω₂ f μ) (X Y Z : VecG k ω₁) :
    (regradeTensorIso ω₂ f μ X Y).hom ▷ regradeObj ω₂ f Z ≫
        (regradeTensorIso ω₂ f μ (X ⊗ Y) Z).hom ≫ regradeHom ω₂ f (α_ X Y Z).hom =
      (α_ (regradeObj ω₂ f X) (regradeObj ω₂ f Y) (regradeObj ω₂ f Z)).hom ≫
        regradeObj ω₂ f X ◁ (regradeTensorIso ω₂ f μ Y Z).hom ≫
          (regradeTensorIso ω₂ f μ X (Y ⊗ Z)).hom := by
  simp only [regradeTensorIso, VecG.monoIso_hom]
  rw [VecG.mono_whiskerRight, VecG.whiskerLeft_mono, VecG.associator_hom_eq,
    VecG.associator_hom_eq, regradeHom_mono, VecG.mono_comp_mono, VecG.mono_comp_mono,
    VecG.mono_comp_mono, VecG.mono_comp_mono]
  refine VecG.mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨x, y⟩, z⟩
  have h1 := congrArg Units.val (h (X.deg x) (Y.deg y) (Z.deg z))
  simp only [Units.val_mul] at h1
  change (μ (X.deg x) (Y.deg y) : k) * ((μ (X.deg x * Y.deg y) (Z.deg z) : k) *
      (ω₁.1 (X.deg x) (Y.deg y) (Z.deg z) : k)) =
    (ω₂.1 (f (X.deg x)) (f (Y.deg y)) (f (Z.deg z)) : k) * ((μ (Y.deg y) (Z.deg z) : k) *
      (μ (X.deg x) (Y.deg y * Z.deg z) : k))
  linear_combination h1

theorem regradeTensorIso_left_unitality (h : IsTensorCochain ω₁ ω₂ f μ) (X : VecG k ω₁) :
    (λ_ (regradeObj ω₂ f X)).hom =
      (regradeUnitIso ω₁ ω₂ f μ).hom ▷ regradeObj ω₂ f X ≫
        (regradeTensorIso ω₂ f μ (𝟙_ (VecG k ω₁)) X).hom ≫ regradeHom ω₂ f (λ_ X).hom := by
  simp only [regradeTensorIso, regradeUnitIso, VecG.monoIso_hom]
  rw [VecG.mono_whiskerRight, VecG.leftUnitor_hom_eq, VecG.leftUnitor_hom_eq, regradeHom_mono,
    VecG.mono_comp_mono, VecG.mono_comp_mono]
  refine VecG.mono_congr (fun _ => rfl) ?_
  rintro ⟨u, x⟩
  change (((ω₂.1 1 1 (f (X.deg x)))⁻¹ : kˣ) : k) = (((μ 1 1)⁻¹ : kˣ) : k) *
    ((μ 1 (X.deg x) : k) * (((ω₁.1 1 1 (X.deg x))⁻¹ : kˣ) : k))
  rw [← Units.val_mul, ← Units.val_mul]
  refine congrArg Units.val ?_
  rw [eq_inv_mul_iff_mul_eq, eq_mul_inv_iff_mul_eq, mul_right_comm, mul_inv_eq_iff_eq_mul,
    mul_comm (μ 1 1)]
  exact h.map_one_left (X.deg x)

theorem regradeTensorIso_right_unitality (h : IsTensorCochain ω₁ ω₂ f μ) (X : VecG k ω₁) :
    (ρ_ (regradeObj ω₂ f X)).hom =
      regradeObj ω₂ f X ◁ (regradeUnitIso ω₁ ω₂ f μ).hom ≫
        (regradeTensorIso ω₂ f μ X (𝟙_ (VecG k ω₁))).hom ≫ regradeHom ω₂ f (ρ_ X).hom := by
  simp only [regradeTensorIso, regradeUnitIso, VecG.monoIso_hom]
  rw [VecG.whiskerLeft_mono, VecG.rightUnitor_hom_eq, VecG.rightUnitor_hom_eq, regradeHom_mono,
    VecG.mono_comp_mono, VecG.mono_comp_mono]
  refine VecG.mono_congr (fun _ => rfl) ?_
  rintro ⟨x, u⟩
  change (ω₂.1 (f (X.deg x)) 1 1 : k) = (((μ 1 1)⁻¹ : kˣ) : k) *
    ((μ (X.deg x) 1 : k) * (ω₁.1 (X.deg x) 1 1 : k))
  rw [← Units.val_mul, ← Units.val_mul]
  refine congrArg Units.val ?_
  rw [eq_inv_mul_iff_mul_eq, mul_comm (μ (X.deg x) 1)]
  exact (h.map_one_right (X.deg x)).symm

end

/-- The monoidal structure on the functor along `f` that a function `μ` with
`IsTensorCochain ω₁ ω₂ f μ` gives: its tensor isomorphisms are multiplication by the values of `μ`.
For `f = id` and cohomologous cocycles this is the monoidal equivalence of the two categories.

See more: egno-tensor-categories p.50 -/
@[instance_reducible]
def regradeMonoidal {ω₁ : mulCocycles₃ G₁ kˣ} {ω₂ : mulCocycles₃ G₂ kˣ} {f : G₁ →* G₂}
    {μ : G₁ → G₁ → kˣ} (h : IsTensorCochain ω₁ ω₂ f μ) : (regrade ω₁ ω₂ f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := regradeUnitIso ω₁ ω₂ f μ
      μIso := regradeTensorIso ω₂ f μ
      μIso_hom_natural_left := fun φ Z => regradeTensorIso_natural φ (𝟙 Z)
      μIso_hom_natural_right := fun Z φ => regradeTensorIso_natural (𝟙 Z) φ
      associativity := regradeTensorIso_associativity h
      left_unitality := regradeTensorIso_left_unitality h
      right_unitality := regradeTensorIso_right_unitality h }

end Published.TensorCat
