import Canon.TensorCat.Witnesses.ChargeFluxRep
import Canon.TensorCat.LocalModule
import Canon.Lemmas.TensorCat.Centralizer

/-!
# Tests for local modules

General properties, in any braided monoidal category:

* over the unit object a local module acts through the right unitor;
* a module isomorphic to a local module is local; the free module `X ⊗ A` over a commutative
  algebra is local exactly when `X` centralizes `A`; over a transparent algebra every module is
  local;
* the free local module on `X` has the universal property of a free module, and over the unit
  object it is `X` itself; its action restricted to the generators is the identity of `X ⊗ A`,
  it is functorial in `X`, on the unit object it is the regular module, and its module maps to
  `M` correspond to the morphisms from `X` to `M`;
* the forgetful functor is faithful and reflects isomorphisms.

Examples in the toric code, the braided category `TensorCat.ChargeFluxRep`, for its commutative
algebra `𝟙 ⊕ e`: the regular module and the free module on `e` are local; the free module on
the unit object is the regular module; the module `m ⊗ (𝟙 ⊕ e)` is not isomorphic to any local
module; the free module on `m` does not exist.
-/

namespace TensorCat

namespace LocalMod

open CategoryTheory MonoidalCategory MonObj BraidedCategory

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Over the unit object, a local module acts through the right unitor. -/
theorem act_eq_rightUnitor (M : LocalMod (𝟙_ C)) : M.act = (ρ_ M.X).hom := by
  have h : M.X ◁ 𝟙 (𝟙_ C) ≫ M.act = (ρ_ M.X).hom := M.act_one
  rwa [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h

variable {A : C} [MonObj A]

/-- An action isomorphic to the action of a local module is unchanged by the double braiding
with the algebra. -/
theorem local_of_iso (M : LocalMod A) {Y : C} (a : Y ⊗ A ⟶ Y) (e : M.X ≅ Y)
    (h : M.act ≫ e.hom = e.hom ▷ A ≫ a) : (β_ Y A).hom ≫ (β_ A Y).hom ≫ a = a := by
  have ha : a = e.inv ▷ A ≫ M.act ≫ e.hom := by
    rw [h, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rw [ha, ← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc,
    ← Category.assoc (β_ M.X A).hom, ← Category.assoc ((β_ M.X A).hom ≫ (β_ A M.X).hom),
    Category.assoc (β_ M.X A).hom, M.act_local]

/-- The free module `X ⊗ A` over a commutative algebra `A` is isomorphic to a local module
exactly when `X` centralizes `A`. -/
theorem centralize_iff_exists_iso_free [IsCommMonObj A] (X : C) :
    Centralize X A ↔ ∃ (M : LocalMod A) (e : M.X ≅ X ⊗ A),
      M.act ≫ e.hom = e.hom ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] := by
  constructor
  · intro h
    exact ⟨free A X h, Iso.refl _, by simp [free]⟩
  · rintro ⟨M, e, h⟩
    have hloc := local_of_iso M _ e h
    have hj : ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 (X ⊗ A) := by
      rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
        ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
      monoidal
    have key : (β_ X A).hom ≫ (β_ A X).hom ≫ ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A =
        ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom := by
      rw [braiding_naturality_left_assoc, braiding_naturality_right]
    change (β_ X A).hom ≫ (β_ A X).hom = 𝟙 (X ⊗ A)
    calc (β_ X A).hom ≫ (β_ A X).hom
        = ((β_ X A).hom ≫ (β_ A X).hom ≫ ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A) ≫
            (α_ X A A).hom ≫ X ◁ μ[A] := by
          simp only [Category.assoc]
          rw [hj, Category.comp_id]
      _ = ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫
            (α_ X A A).hom ≫ X ◁ μ[A] := by
          rw [key]
          simp only [Category.assoc]
      _ = 𝟙 (X ⊗ A) := by rw [hloc, hj]

/-- Over a transparent algebra every module is local: a unital and associative action is the
action of a local module.  In particular this holds in a symmetric category. -/
theorem exists_of_transparent (hA : ∀ Y : C, Centralize Y A) (X : C) (a : X ⊗ A ⟶ X)
    (h1 : X ◁ η[A] ≫ a = (ρ_ X).hom) (h2 : X ◁ μ[A] ≫ a = (α_ X A A).inv ≫ a ▷ A ≫ a) :
    ∃ (M : LocalMod A) (e : M.X ≅ X), M.act ≫ e.hom = e.hom ▷ A ≫ a :=
  ⟨⟨X, a, h1, h2, by
    have h : (β_ X A).hom ≫ (β_ A X).hom = 𝟙 (X ⊗ A) := hA X
    rw [← Category.assoc, h, Category.id_comp]⟩, Iso.refl X, by simp⟩

/-- The universal property of the free local module: a morphism `g` from `X` to the underlying
object of a local module `M` extends to exactly one module map from `X ⊗ A`. -/
theorem free_hom_unique [IsCommMonObj A] (X : C) (h : Centralize X A) (M : LocalMod A)
    (g : X ⟶ M.X) : ∃! f : free A X h ⟶ M, (ρ_ X).inv ≫ X ◁ η[A] ≫ f.1 = g := by
  have hj : ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 (X ⊗ A) := by
    rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
    monoidal
  refine ⟨⟨g ▷ A ≫ M.act, ?_⟩, ?_, ?_⟩
  · change ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ g ▷ A ≫ M.act = (g ▷ A ≫ M.act) ▷ A ≫ M.act
    rw [Category.assoc, whisker_exchange_assoc, M.act_mul, comp_whiskerRight, Category.assoc,
      associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc]
  · change (ρ_ X).inv ≫ X ◁ η[A] ≫ g ▷ A ≫ M.act = g
    rw [whisker_exchange_assoc, M.act_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  · intro f hf
    have aux : ∀ f1 : X ⊗ A ⟶ M.X, ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ f1 = f1 ▷ A ≫ M.act →
        (ρ_ X).inv ≫ X ◁ η[A] ≫ f1 = g → f1 = g ▷ A ≫ M.act := by
      intro f1 hf2 hf1
      have e1 : f1 = ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ f1 := by
        rw [← Category.assoc, hj, Category.id_comp]
      rw [e1, hf2, ← comp_whiskerRight_assoc, Category.assoc, hf1]
    exact Subtype.ext (aux f.1 f.2 hf)

/-- Over the unit object, the free local module on `X` has underlying object isomorphic to
`X`. -/
theorem nonempty_iso_free_unit (X : C) (h : Centralize X (𝟙_ C)) :
    Nonempty ((free (𝟙_ C) X h).X ≅ X) :=
  ⟨ρ_ X⟩

/-- The action of the free local module on its generators: the unit `x ⊗ a ↦ (x ⊗ 1) ⊗ a`
followed by the action `(X ⊗ A) ⊗ A ⟶ X ⊗ A` is the identity of `X ⊗ A`. -/
theorem free_unit_act [IsCommMonObj A] (X : C) (h : Centralize X A) :
    ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (free A X h).act = 𝟙 (X ⊗ A) := by
  change ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 (X ⊗ A)
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
  monoidal

/-- The free local module is functorial in the object: a morphism `f : X ⟶ Y` between objects
that centralize `A` gives the module map `f ⊗ A` from the free module on `X` to that on `Y`. -/
theorem free_map [IsCommMonObj A] {X Y : C} (hX : Centralize X A) (hY : Centralize Y A)
    (f : X ⟶ Y) : ∃ g : free A X hX ⟶ free A Y hY, g.1 = f ▷ A := by
  refine ⟨⟨f ▷ A, ?_⟩, rfl⟩
  change ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ f ▷ A = (f ▷ A) ▷ A ≫ (α_ Y A A).hom ≫ Y ◁ μ[A]
  rw [Category.assoc, whisker_exchange, associator_naturality_left_assoc]

/-- The free local module on the unit object is the regular module: its underlying object is
isomorphic to `A`, and the isomorphism carries its action to the multiplication of `A`. -/
theorem free_tensorUnit_regular [IsCommMonObj A] :
    ∃ e : (free A (𝟙_ C) (centralize_unit_left A)).X ≅ A,
      (free A (𝟙_ C) (centralize_unit_left A)).act ≫ e.hom = e.hom ▷ A ≫ μ[A] := by
  refine ⟨λ_ A, ?_⟩
  change ((α_ (𝟙_ C) A A).hom ≫ 𝟙_ C ◁ μ[A]) ≫ (λ_ A).hom = (λ_ A).hom ▷ A ≫ μ[A]
  rw [Category.assoc, leftUnitor_naturality, ← Category.assoc]
  congr 1
  monoidal

/-- Frobenius reciprocity for the free local module: the module maps from `X ⊗ A` to a local
module `M` correspond to the morphisms from `X` to the underlying object of `M`, by restriction
along the unit `X ⟶ X ⊗ A`. -/
theorem free_homEquiv [IsCommMonObj A] (X : C) (h : Centralize X A) (M : LocalMod A) :
    Nonempty ((free A X h ⟶ M) ≃ (X ⟶ M.X)) := by
  refine ⟨Equiv.ofBijective (fun f => (ρ_ X).inv ≫ X ◁ η[A] ≫ f.1) ⟨?_, ?_⟩⟩
  · intro f f' hff'
    obtain ⟨f₀, -, huniq⟩ := free_hom_unique X h M ((ρ_ X).inv ≫ X ◁ η[A] ≫ f.1)
    exact (huniq f rfl).trans (huniq f' hff'.symm).symm
  · intro g
    obtain ⟨f, hf, -⟩ := free_hom_unique X h M g
    exact ⟨f, hf⟩

/-- The forgetful functor from local modules is faithful. -/
theorem forget_faithful (A : C) [MonObj A] : (forget A).Faithful :=
  ⟨fun h => Subtype.ext h⟩

/-- A morphism of local modules whose underlying morphism is an isomorphism is an
isomorphism. -/
theorem isIso_of_isIso_val {M N : LocalMod A} (f : M ⟶ N) [IsIso f.1] : IsIso f :=
  (isoMk (asIso f.1) f.2).isIso_hom

end General

section Toric

open ChargeFluxRep

/-- The regular module of the algebra `𝟙 ⊕ e` of the toric code: a local module. -/
noncomputable def toricRegular : LocalMod chargeAlg where
  X := chargeAlg
  act := μ[chargeAlg]
  act_one := MonObj.mul_one chargeAlg
  act_mul := by rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
  act_local := by rw [IsCommMonObj.mul_comm, IsCommMonObj.mul_comm]

/-- The electric line centralizes the algebra `𝟙 ⊕ e`. -/
theorem toric_centralize_e : Centralize e chargeAlg :=
  ToricRep.braiding_e_chargeAlg

/-- The free module on the electric line over the algebra `𝟙 ⊕ e`: a local module. -/
noncomputable def toricFreeE : LocalMod chargeAlg :=
  free chargeAlg e toric_centralize_e

/-- In the toric code, no local module over `𝟙 ⊕ e` is isomorphic to the module
`m ⊗ (𝟙 ⊕ e)`, whose action is changed by the double braiding. -/
theorem toric_fluxMod_not_local (M : LocalMod chargeAlg) (i : M.X ≅ fluxMod) :
    M.act ≫ i.hom ≠ i.hom ▷ chargeAlg ≫ fluxAct :=
  fun h => ToricRep.fluxAct_not_local (local_of_iso M fluxAct i h)

/-- In the toric code, the free module on the magnetic line over `𝟙 ⊕ e` is not isomorphic
to a local module. -/
theorem toric_free_m_not_local :
    ¬ ∃ (M : LocalMod chargeAlg) (i : M.X ≅ m ⊗ chargeAlg),
      M.act ≫ i.hom = i.hom ▷ chargeAlg ≫ (α_ m chargeAlg chargeAlg).hom ≫ m ◁ μ[chargeAlg] :=
  fun h =>
    have hc : Centralize m chargeAlg := (centralize_iff_exists_iso_free m).2 h
    ToricRep.braiding_m_chargeAlg_ne hc

/-- In the toric code, the free modules over the unit object on the unit object and on the
electric line are not isomorphic. -/
theorem toric_free_unit_not_iso_free_e (h₁ : Centralize (𝟙_ ChargeFluxRep) (𝟙_ ChargeFluxRep))
    (h₂ : Centralize e (𝟙_ ChargeFluxRep)) :
    IsEmpty (free (𝟙_ ChargeFluxRep) (𝟙_ ChargeFluxRep) h₁ ≅ free (𝟙_ ChargeFluxRep) e h₂) :=
  ⟨fun i =>
    have j : 𝟙_ ChargeFluxRep ≅ e :=
      (ρ_ (𝟙_ ChargeFluxRep)).symm ≪≫ (forget (𝟙_ ChargeFluxRep)).mapIso i ≪≫ ρ_ e
    ToricRep.isEmpty_iso_unit_e.false j⟩

/-- In the toric code, the free local module on the unit object over `𝟙 ⊕ e` is isomorphic to
the regular module of `𝟙 ⊕ e`. -/
theorem toric_free_unit_iso_regular :
    Nonempty (free chargeAlg (𝟙_ ChargeFluxRep) (centralize_unit_left chargeAlg) ≅
      toricRegular) := by
  obtain ⟨i, hi⟩ := free_tensorUnit_regular (A := chargeAlg)
  exact ⟨isoMk i hi⟩

end Toric

end LocalMod

end TensorCat
