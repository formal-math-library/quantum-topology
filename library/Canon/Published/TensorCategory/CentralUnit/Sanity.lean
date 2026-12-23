/-
Tests for central objects over the unit object.
-/
import Canon.Lemmas.TensorCat.SVec
import Canon.Published.TensorCategory.CentralUnit
import Canon.TensorCat.SVec

/-!
# Tests for central objects over the unit object

* The two constructions are inverse to each other: the central object of `ψ` gives `ψ` back, and two
  objects of the centre over the unit object give the same automorphism exactly when they are
  isomorphic over the unit object.
* Tensor products go to products, and the double braiding with the central object of `ψ` is `ψ`.
* In a tensor category the identification with the unit object plays no role, and the central objects
  of different automorphisms are not isomorphic.
* Example: in the centre of the category of super vector spaces, the unit object with the
  half-braiding twisted by parity is not the unit object of the centre, and its square is.
-/

namespace Published.TensorCategory.CentralUnitSanity

open CategoryTheory MonoidalCategory TensorCat

universe w v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half-braiding of the central object of `ψ`, read on `U` alone, is `ψ`. -/
theorem centralUnitAut_centralUnit (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    centralUnitAut (centralUnit ψ) (Iso.refl (𝟙_ C)) = ψ := by
  refine identityAut_ext fun U => ?_
  change (λ_ U).inv ≫ 𝟙 (𝟙_ C) ▷ U ≫ ((λ_ U).hom ≫ (identityAutApp ψ U).hom ≫ (ρ_ U).inv) ≫
    U ◁ 𝟙 (𝟙_ C) ≫ (ρ_ U).hom = (identityAutApp ψ U).hom
  simp

/-- The half-braiding of an object of the centre over the unit object, in terms of its
automorphism. -/
theorem halfBraiding_hom_eq (Z : DrinfeldCenter C) (e : (DrinfeldCenter.forget C).obj Z ≅ 𝟙_ C)
    (U : C) :
    (DrinfeldCenter.halfBraiding Z U).hom = e.hom ▷ U ≫ (λ_ U).hom ≫
      (identityAutApp (centralUnitAut Z e) U).hom ≫ (ρ_ U).inv ≫ U ◁ e.inv := by
  change _ = e.hom ▷ U ≫ (λ_ U).hom ≫ ((λ_ U).inv ≫ e.inv ▷ U ≫
    (DrinfeldCenter.halfBraiding Z U).hom ≫ U ◁ e.hom ≫ (ρ_ U).hom) ≫ (ρ_ U).inv ≫ U ◁ e.inv
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  rw [whiskerLeft_hom_inv, Category.comp_id]

/-- Formed with the exchange `U ⊗ Z ≅ Z ⊗ U` in the other direction, which is the inverse of the
half-braiding, the automorphism is the inverse one. -/
theorem centralUnitAut_inv_app (Z : DrinfeldCenter C) (e : (DrinfeldCenter.forget C).obj Z ≅ 𝟙_ C)
    (U : C) :
    (identityAutApp (centralUnitAut Z e)⁻¹ U).hom = (ρ_ U).inv ≫ U ◁ e.inv ≫
      (DrinfeldCenter.halfBraiding Z U).inv ≫ e.hom ▷ U ≫ (λ_ U).hom := by
  change ((((ρ_ U).inv ≫ U ◁ e.inv) ≫ (DrinfeldCenter.halfBraiding Z U).inv) ≫ e.hom ▷ U) ≫
    (λ_ U).hom = _
  simp only [Category.assoc]

/-- Two objects of the centre over the unit object give the same automorphism exactly when they are
isomorphic by an isomorphism compatible with the identifications. -/
theorem centralUnitAut_eq_iff (Z W : DrinfeldCenter C) (e : (DrinfeldCenter.forget C).obj Z ≅ 𝟙_ C)
    (f : (DrinfeldCenter.forget C).obj W ≅ 𝟙_ C) :
    centralUnitAut Z e = centralUnitAut W f ↔
      ∃ φ : Z ≅ W, (DrinfeldCenter.forget C).map φ.hom ≫ f.hom = e.hom := by
  constructor
  · intro h
    let g : Z ⟶ W := DrinfeldCenter.homMk (e.hom ≫ f.inv) fun U => by
      rw [halfBraiding_hom_eq Z e, halfBraiding_hom_eq W f, h]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc,
        whiskerLeft_inv_hom_assoc]
    have : IsIso ((DrinfeldCenter.forget C).map g) := inferInstanceAs (IsIso (e.hom ≫ f.inv))
    have := isIso_of_reflects_iso g (DrinfeldCenter.forget C)
    refine ⟨asIso g, ?_⟩
    change (e.hom ≫ f.inv) ≫ f.hom = e.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rintro ⟨φ, hφ⟩
    refine identityAut_ext fun U => ?_
    change (λ_ U).inv ≫ e.inv ▷ U ≫ (DrinfeldCenter.halfBraiding Z U).hom ≫ U ◁ e.hom ≫ (ρ_ U).hom =
      (λ_ U).inv ≫ f.inv ▷ U ≫ (DrinfeldCenter.halfBraiding W U).hom ≫ U ◁ f.hom ≫ (ρ_ U).hom
    have h : e.inv ≫ (DrinfeldCenter.forget C).map φ.hom = f.inv := by
      rw [← cancel_mono f.hom, Category.assoc, hφ, Iso.inv_hom_id, Iso.inv_hom_id]
    rw [← hφ, whiskerLeft_comp, Category.assoc, ← DrinfeldCenter.halfBraiding_comm_assoc,
      ← comp_whiskerRight_assoc, h]

/-- Every object of the centre over the unit object is the central object of its automorphism. -/
theorem exists_iso_centralUnit (Z : DrinfeldCenter C)
    (e : (DrinfeldCenter.forget C).obj Z ≅ 𝟙_ C) :
    ∃ φ : Z ≅ centralUnit (centralUnitAut Z e), (DrinfeldCenter.forget C).map φ.hom = e.hom := by
  obtain ⟨φ, hφ⟩ := (centralUnitAut_eq_iff Z (centralUnit (centralUnitAut Z e)) e
    (Iso.refl (𝟙_ C))).1 (centralUnitAut_centralUnit _).symm
  exact ⟨φ, (Category.comp_id _).symm.trans hφ⟩

/-- The tensor product of the central objects of two automorphisms gives their product. -/
theorem centralUnitAut_tensor (ψ φ : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    centralUnitAut (centralUnit ψ ⊗ centralUnit φ) (λ_ (𝟙_ C)) = ψ * φ := by
  refine identityAut_ext fun U => ?_
  change (λ_ U).inv ≫ (λ_ (𝟙_ C)).inv ▷ U ≫ ((α_ _ _ _).hom ≫ 𝟙_ C ◁ ((λ_ U).hom ≫
    (identityAutApp φ U).hom ≫ (ρ_ U).inv) ≫ (α_ _ _ _).inv ≫ ((λ_ U).hom ≫
    (identityAutApp ψ U).hom ≫ (ρ_ U).inv) ▷ 𝟙_ C ≫ (α_ _ _ _).hom) ≫ U ◁ (λ_ (𝟙_ C)).hom ≫
    (ρ_ U).hom = (identityAutApp φ U).hom ≫ (identityAutApp ψ U).hom
  monoidal

/-- The unit object of the centre gives the identity. -/
theorem centralUnitAut_unit :
    centralUnitAut (𝟙_ (DrinfeldCenter C)) (Iso.refl (𝟙_ C)) = 1 := by
  refine identityAut_ext fun U => ?_
  change (λ_ U).inv ≫ 𝟙 (𝟙_ C) ▷ U ≫ ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ 𝟙 (𝟙_ C) ≫ (ρ_ U).hom = 𝟙 U
  simp

/-- The double braiding of the central object of `ψ` with an object `W` of the centre is `ψ` on the
underlying object of `W`. -/
theorem braiding_centralUnit (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) (W : DrinfeldCenter C) :
    (DrinfeldCenter.forget C).map ((β_ (centralUnit ψ) W).hom ≫ (β_ W (centralUnit ψ)).hom) =
      (λ_ _).hom ≫ (identityAutApp ψ ((DrinfeldCenter.forget C).obj W)).hom ≫ (λ_ _).inv := by
  have h : (DrinfeldCenter.halfBraiding W (𝟙_ C)).hom = (ρ_ _).hom ≫ (λ_ _).inv :=
    HalfBraiding.β_unit_hom (Sigma.snd (show Center C from W))
  rw [Functor.map_comp]
  change ((λ_ _).hom ≫ (identityAutApp ψ _).hom ≫ (ρ_ _).inv) ≫
    (DrinfeldCenter.halfBraiding W (𝟙_ C)).hom = _
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end General

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- When the endomorphisms of the unit object are the scalars, as in a tensor category, the
automorphism of an object of the centre over the unit object does not depend on the identification
with the unit object. -/
theorem centralUnitAut_eq (h : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (Z : DrinfeldCenter C) (e f : (DrinfeldCenter.forget C).obj Z ≅ 𝟙_ C) :
    centralUnitAut Z e = centralUnitAut Z f := by
  obtain ⟨a, ha⟩ := h (f.inv ≫ e.hom)
  have he : e.hom = a • f.hom := by
    have h1 : f.inv ≫ e.hom = a • 𝟙 (𝟙_ C) := ha.symm
    rw [← cancel_epi f.inv, h1, Linear.comp_smul, Iso.inv_hom_id]
  have hf : f.inv = a • e.inv := by
    rw [← cancel_mono e.hom, Linear.smul_comp, Iso.inv_hom_id]
    exact ha.symm
  refine identityAut_ext fun U => ?_
  change (λ_ U).inv ≫ e.inv ▷ U ≫ (DrinfeldCenter.halfBraiding Z U).hom ≫ U ◁ e.hom ≫ (ρ_ U).hom =
    (λ_ U).inv ≫ f.inv ▷ U ≫ (DrinfeldCenter.halfBraiding Z U).hom ≫ U ◁ f.hom ≫ (ρ_ U).hom
  rw [he, hf, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
  simp only [Linear.smul_comp, Linear.comp_smul]

/-- In a tensor category the central objects of two automorphisms are isomorphic only when the
automorphisms are equal. -/
theorem nonempty_iso_centralUnit_iff (h : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (ψ φ : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    Nonempty (centralUnit ψ ≅ centralUnit φ) ↔ ψ = φ := by
  constructor
  · rintro ⟨i⟩
    let e : (DrinfeldCenter.forget C).obj (centralUnit ψ) ≅ 𝟙_ C := (DrinfeldCenter.forget C).mapIso i
    calc
      ψ = centralUnitAut (centralUnit ψ) (Iso.refl (𝟙_ C)) := (centralUnitAut_centralUnit ψ).symm
      _ = centralUnitAut (centralUnit ψ) e := centralUnitAut_eq h _ _ _
      _ = centralUnitAut (centralUnit φ) (Iso.refl (𝟙_ C)) :=
        (centralUnitAut_eq_iff _ _ _ _).2 ⟨i, Category.comp_id _⟩
      _ = φ := centralUnitAut_centralUnit φ
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- In a tensor category the central object of `ψ` is the unit object of the centre only when `ψ` is
the identity. -/
theorem nonempty_iso_unit_iff (h : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    Nonempty (centralUnit ψ ≅ 𝟙_ (DrinfeldCenter C)) ↔ ψ = 1 := by
  obtain ⟨i, -⟩ := (centralUnitAut_eq_iff (centralUnit 1) (𝟙_ (DrinfeldCenter C))
    (Iso.refl (𝟙_ C)) (Iso.refl (𝟙_ C))).1
      ((centralUnitAut_centralUnit 1).trans centralUnitAut_unit.symm)
  rw [← nonempty_iso_centralUnit_iff h]
  exact ⟨fun ⟨j⟩ => ⟨j ≪≫ i.symm⟩, fun ⟨j⟩ => ⟨j ≪≫ i⟩⟩

end Linear

section SuperVectorSpaces

/-- The parity involutions of the super vector spaces, as a tensor automorphism of the identity
functor. -/
noncomputable def parityAut : Aut (LaxMonoidalFunctor.of (𝟭 SVec.1)) :=
  identityAutMk
    (fun X => ⟨SVec.parity X, SVec.parity X, SVec.parity_comp_parity X, SVec.parity_comp_parity X⟩)
    (fun f => (SVec.parity_naturality f).symm) (by rfl) SVec.parity_tensor

/-- The unit object of the super vector spaces with the half-braiding twisted by parity is an object
of the centre that is not the unit object, though it lies over the unit object. -/
theorem not_nonempty_centralUnit_parityAut_iso_unit :
    ¬ Nonempty (centralUnit parityAut ≅ 𝟙_ (DrinfeldCenter SVec.1)) := by
  have := SVec.isFusion
  rw [nonempty_iso_unit_iff (k := ℂ) IsFusion.unit_end.surjective]
  intro h
  have h1 : SVec.parity SVec.fermion = 𝟙 SVec.fermion :=
    congrArg (fun ψ => (identityAutApp ψ SVec.fermion).hom) h
  rw [SVec.parity_fermion, neg_eq_iff_add_eq_zero, ← two_smul ℂ, smul_eq_zero] at h1
  have := SVec.simple_fermion
  exact h1.elim two_ne_zero (id_nonzero _)

/-- The tensor square of this object is the unit object of the centre. -/
theorem nonempty_centralUnit_parityAut_tensor_self_iso_unit :
    Nonempty (centralUnit parityAut ⊗ centralUnit parityAut ≅ 𝟙_ (DrinfeldCenter SVec.1)) := by
  have h : parityAut * parityAut = 1 := identityAut_ext SVec.parity_comp_parity
  obtain ⟨i, -⟩ := (centralUnitAut_eq_iff (centralUnit parityAut ⊗ centralUnit parityAut)
    (𝟙_ (DrinfeldCenter SVec.1)) (λ_ (𝟙_ SVec.1)) (Iso.refl (𝟙_ SVec.1))).1
      ((centralUnitAut_tensor _ _).trans (h.trans centralUnitAut_unit.symm))
  exact ⟨i⟩

end SuperVectorSpaces

end Published.TensorCategory.CentralUnitSanity
