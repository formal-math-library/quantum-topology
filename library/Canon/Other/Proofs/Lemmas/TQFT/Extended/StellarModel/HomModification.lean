import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.EvalModification
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.CellSquares
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.HomComponents

/-!
# 2-morphisms of stellar Frobenius algebras as modifications

Between the transformations given by two morphisms of stellar separable symmetric Frobenius
algebras, a modification is the same as a 2-morphism: the map of bimodules at the point.
-/

universe u

namespace Canon.StellarFrobenius.Hom

open CategoryTheory Bicategory Alg2 Bord2 Bord2.Unoriented SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] {X Y : StellarFrobenius k} {f g : Hom X Y}

/-- A map of bimodules at the point is natural at the turned elbow exactly if it is compatible. -/
lemma isNatural_coevSquare_iff (c : f.context.hom ⟶ g.context.hom) :
    BicatSquare.IsNatural f.toStellarHom.coevSquare g.toStellarHom.coevSquare (𝟙 _)
        (tensorHom₂ c c) ↔ StellarHom.IsInvCompatible c := by
  rw [← StellarHom.coevIso_natural_iff]
  simp only [BicatSquare.IsNatural, StellarHom.coevSquare, Iso.trans_hom, id_whiskerRight,
    Category.id_comp, Category.assoc, cancel_epi]
  exact eq_comm

/-- The map of a 2-morphism is natural at the elbow. -/
lemma isNatural_evSquare (α : f ⟶ g) :
    BicatSquare.IsNatural f.toStellarHom.evSquare g.toStellarHom.evSquare
      (tensorHom₂ α.iso.homIso.hom α.iso.homIso.hom) (𝟙 _) := by
  simp only [BicatSquare.IsNatural, StellarHom.evSquare, Iso.trans_hom, Bicategory.whiskerLeft_id,
    Category.comp_id]
  rw [← Category.assoc]
  exact congrArg (· ≫ _) (StellarHom.Hom₂.evIso_natural α)

variable (h : f.components.IsNaturalAtGenerators f.generatorSquare)
  (h' : g.components.IsNaturalAtGenerators g.generatorSquare)

/-- A 2-morphism is the value at the point of exactly one modification. -/
theorem existsUnique_modification (α : f ⟶ g) :
    ∃! μ : SymmetricMonoidalModification (f.components.transformation f.generatorSquare h)
        (g.components.transformation g.generatorSquare h'),
      ∀ x, μ.app ⟨.of x⟩ = α.iso.homIso.hom :=
  existsUnique_evalModification h h' (fun _ => α.iso.homIso.hom) fun e => by
    cases e with
    | ev => exact isNatural_evSquare α
    | coev => exact (isNatural_coevSquare_iff _).2 α.isInvCompatible

/-- The value at the point of a modification is the map of exactly one 2-morphism. -/
theorem existsUnique_hom₂
    (μ : SymmetricMonoidalModification (f.components.transformation f.generatorSquare h)
      (g.components.transformation g.generatorSquare h')) :
    ∃! α : f ⟶ g, ∀ x, μ.app ⟨.of x⟩ = α.iso.homIso.hom := by
  have hc : StellarHom.IsInvCompatible (f := f.toStellarHom) (g := g.toStellarHom)
      (μ.app ⟨.of ()⟩) := by
    exact (isNatural_coevSquare_iff _).1 (isNatural_modification h h' μ Elbow.coev)
  obtain ⟨α, hα, huniq⟩ := StellarHom.IsInvCompatible.existsUnique_hom₂ hc
  exact ⟨α, fun _ => hα.symm, fun β hβ => huniq β (hβ ()).symm⟩

/-- The modification of a 2-morphism. -/
noncomputable def modification (α : f ⟶ g) :
    f.components.transformation f.generatorSquare h ⟶
      g.components.transformation g.generatorSquare h' :=
  (existsUnique_modification h h' α).choose

/-- The value at the point of the modification of a 2-morphism. -/
lemma modification_app_of (α : f ⟶ g) (x : Unoriented.presentation.Obj) :
    (modification h h' α).app ⟨.of x⟩ = α.iso.homIso.hom :=
  (existsUnique_modification h h' α).choose_spec.1 x

/-- The modifications of 2-morphisms are all modifications, each once. -/
theorem modification_bijective : Function.Bijective (modification h h') := by
  refine ⟨fun α β e => ?_, fun μ => ?_⟩
  · exact StellarHom.Hom₂.ext_homIso ((modification_app_of h h' α ()).symm.trans
      ((congrArg (fun μ : SymmetricMonoidalModification _ _ => μ.app ⟨.of ()⟩) e).trans
        (modification_app_of h h' β ())))
  · obtain ⟨α, hα, -⟩ := existsUnique_hom₂ h h' μ
    exact ⟨α, modification_ext fun x => (modification_app_of h h' α x).trans (hα x).symm⟩

/-- The modification of an identity is the identity. -/
theorem modification_id : modification h h (𝟙 f) = 𝟙 _ :=
  modification_ext fun x => modification_app_of h h (𝟙 f) x

/-- The modification of a composite is the composite. -/
theorem modification_comp {e : Hom X Y} (h'' : e.components.IsNaturalAtGenerators e.generatorSquare)
    (α : f ⟶ g) (β : g ⟶ e) :
    modification h h'' (α ≫ β) = modification h h' α ≫ modification h' h'' β :=
  modification_ext fun x => (modification_app_of h h'' (α ≫ β) x).trans
    (congrArg₂ (· ≫ ·) (modification_app_of h h' α x) (modification_app_of h' h'' β x)).symm

end Canon.StellarFrobenius.Hom
