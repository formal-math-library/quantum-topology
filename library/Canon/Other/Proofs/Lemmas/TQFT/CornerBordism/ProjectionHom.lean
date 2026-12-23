import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CylinderIso
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Projection
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SumHom
import Canon.Other.Proofs.TQFT.CornerBordism.Square

/-!
# Coherence between bordisms made of cylinders

A 2-morphism lies over two projections if it is the class of the mapping cylinder of a
diffeomorphism which carries one projection to the other. This is closed under both compositions
and disjoint union, holds for the structural 2-morphisms, and determines the 2-morphism if the
target is a cylinder in the sense of its projection. So two composites of structural 2-morphisms
with the same ends are equal as soon as both lie over the evident projections.

## Main results

* `Canon.Bordism.Projection.IsCylinder`, closed under composition and disjoint union;
* `Canon.Bordism.Projection.IsOver.unique`.
-/

open scoped Manifold ContDiff
open CategoryTheory Canon.CornerBordism

noncomputable section

namespace Canon.Bordism.Projection

variable {d : ℕ} {X Y Z U X' Y' : ClosedOrientedManifold d} {W W₁ W₂ : Bordism X Y}
  {V V₁ : Bordism Y Z} {W' W₁' : Bordism X' Y'}
  {f f₁ f₂ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier} {g g₁ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier}
  {f' f₁' : X'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}
  {P : Projection W f} {P₁ : Projection W₁ f₁} {P₂ : Projection W₂ f₂} {Q : Projection V g}
  {Q₁ : Projection V₁ g₁} {P' : Projection W' f'} {P₁' : Projection W₁' f₁'}

/-- A bordism is a cylinder in the sense of its projection if a diffeomorphism relative to the
boundary carries the projection to that of a cylinder. -/
def IsCylinder (P : Projection W f) : Prop :=
  ∃ (f₀ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hf₀ : IsOrientationPreserving X.orientation Y.orientation f₀)
    (ψ : Bordism.Iso W (Bordism.cylinder f₀ hf₀)), ψ.Preserves P (Projection.cylinder f₀ hf₀)

/-- A cylinder is a cylinder in the sense of its manifold coordinate. -/
theorem isCylinder_cylinder (f : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hf : IsOrientationPreserving X.orientation Y.orientation f) :
    (Projection.cylinder f hf).IsCylinder :=
  ⟨f, hf, Bordism.Iso.refl _, Bordism.Iso.Preserves.refl _⟩

/-- Glued cylinders are cylinders. -/
theorem IsCylinder.comp (hP : P.IsCylinder) (hQ : Q.IsCylinder) : (P.comp Q).IsCylinder :=
  let ⟨f₀, hf₀, φ, hφ⟩ := hP
  let ⟨g₀, hg₀, ψ, hψ⟩ := hQ
  ⟨f₀.trans g₀, hg₀.comp hf₀ (g₀.mdifferentiable (by simp)) (f₀.mdifferentiable (by simp)),
    (φ.comp ψ).trans (Bordism.Iso.cylinderTrans f₀ hf₀ g₀ hg₀ _),
    (hφ.comp hψ).trans (Bordism.Iso.preserves_cylinderTrans f₀ hf₀ g₀ hg₀ _)⟩

/-- Disjoint unions of cylinders are cylinders. -/
theorem IsCylinder.sum (hP : P.IsCylinder) (hP' : P'.IsCylinder) : (P.sum P').IsCylinder :=
  let ⟨f₀, hf₀, φ, hφ⟩ := hP
  let ⟨g₀, hg₀, ψ, hψ⟩ := hP'
  ⟨f₀.sumCongr g₀,
    hf₀.sumMap hg₀ (f₀.mdifferentiable (by simp)) (g₀.mdifferentiable (by simp)),
    (φ.sum ψ).trans (Bordism.Iso.cylinderSum f₀ hf₀ g₀ hg₀ _).symm,
    (hφ.sum hψ).trans (Bordism.Iso.preserves_cylinderSum f₀ hf₀ g₀ hg₀ _).symm⟩

/-- A 2-morphism lies over two projections if it is the class of the mapping cylinder of a
diffeomorphism which carries the first to the second. -/
def IsOver (η : W ⟶ W₁) (P : Projection W f) (P₁ : Projection W₁ f₁) : Prop :=
  ∃ θ : Bordism.Iso W W₁, θ.Preserves P P₁ ∧ η = θ.toCategoryIso.hom

/-- The class of a diffeomorphism that preserves projections lies over them. -/
theorem isOver_hom {θ : Bordism.Iso W W₁} (h : θ.Preserves P P₁) :
    IsOver θ.toCategoryIso.hom P P₁ :=
  ⟨θ, h, rfl⟩

/-- So does the class of its inverse, in the other direction. -/
theorem isOver_inv {θ : Bordism.Iso W W₁} (h : θ.Preserves P P₁) :
    IsOver θ.toCategoryIso.inv P₁ P :=
  ⟨θ.symm, h.symm, rfl⟩

/-- An identity lies over a projection and itself. -/
theorem isOver_id (P : Projection W f) : IsOver (𝟙 W) P P :=
  ⟨Bordism.Iso.refl W, Bordism.Iso.Preserves.refl P, rfl⟩

/-- Lying over projections is closed under composition. -/
theorem IsOver.comp {η : W ⟶ W₁} {η' : W₁ ⟶ W₂} (h : IsOver η P P₁) (h' : IsOver η' P₁ P₂) :
    IsOver (η ≫ η') P P₂ := by
  obtain ⟨θ, hθ, rfl⟩ := h
  obtain ⟨θ', hθ', rfl⟩ := h'
  exact ⟨θ.trans θ', hθ.trans hθ', (Bordism.Iso.toCategoryIso_trans θ θ').symm⟩

/-- Lying over projections is closed under inverses. -/
theorem IsOver.inv {e : W ≅ W₁} (h : IsOver e.hom P P₁) : IsOver e.inv P₁ P := by
  obtain ⟨θ, hθ, he⟩ := h
  exact ⟨θ.symm, hθ.symm, congrArg CategoryTheory.Iso.inv (CategoryTheory.Iso.ext he :
    e = θ.toCategoryIso)⟩

/-- Lying over projections is closed under horizontal composition. -/
theorem IsOver.hcompHom {η : W ⟶ W₁} {η' : V ⟶ V₁} (h : IsOver η P P₁) (h' : IsOver η' Q Q₁) :
    IsOver (hcompHom η η') (P.comp Q) (P₁.comp Q₁) := by
  obtain ⟨θ, hθ, rfl⟩ := h
  obtain ⟨ψ, hψ, rfl⟩ := h'
  exact ⟨θ.comp ψ, hθ.comp hψ, Bordism.Iso.hcompHom_toCategoryIso θ ψ⟩

/-- Lying over projections is closed under whiskering on the left. -/
theorem IsOver.whiskerLeft {η : V ⟶ V₁} (P : Projection W f) (h : IsOver η Q Q₁) :
    IsOver (CornerBordism.hcompHom (𝟙 W) η) (P.comp Q) (P.comp Q₁) :=
  (isOver_id P).hcompHom h

/-- Lying over projections is closed under whiskering on the right. -/
theorem IsOver.whiskerRight {η : W ⟶ W₁} (h : IsOver η P P₁) (Q : Projection V g) :
    IsOver (CornerBordism.hcompHom η (𝟙 V)) (P.comp Q) (P₁.comp Q) :=
  h.hcompHom (isOver_id Q)

/-- Lying over projections is closed under disjoint union. -/
theorem IsOver.sumHom {η : W ⟶ W₁} {η' : W' ⟶ W₁'} (h : IsOver η P P₁)
    (h' : IsOver η' P' P₁') : IsOver (sumHom η η') (P.sum P') (P₁.sum P₁') := by
  obtain ⟨θ, hθ, rfl⟩ := h
  obtain ⟨ψ, hψ, rfl⟩ := h'
  exact ⟨θ.sum ψ, hθ.sum hψ, sumHom_toCategoryIso θ ψ⟩

/-- Two 2-morphisms to a bordism which is a cylinder in the sense of its projection are equal if
they lie over the same projections. -/
theorem IsOver.unique {η η' : W ⟶ W₁} (h₁ : P₁.IsCylinder) (h : IsOver η P P₁)
    (h' : IsOver η' P P₁) : η = η' := by
  obtain ⟨θ, hθ, rfl⟩ := h
  obtain ⟨θ', hθ', rfl⟩ := h'
  obtain ⟨f₀, hf₀, ψ, hψ⟩ := h₁
  rw [← cancel_mono ψ.toCategoryIso.hom, ← Bordism.Iso.toCategoryIso_trans,
    ← Bordism.Iso.toCategoryIso_trans,
    Bordism.Iso.toCategoryIso_eq_of_fst (θ.trans ψ) (θ'.trans ψ) fun w ↦
      ((hθ.trans hψ) w).trans ((hθ'.trans hψ) w).symm]

/-! ### The structural 2-morphisms -/

/-- Reassociation lies over glued projections. -/
theorem isOver_assoc {T : Bordism Z U} {h : Z.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ U.carrier}
    (P : Projection W f) (Q : Projection V g) (R : Projection T h) :
    IsOver (Bordism.Iso.assoc W V T).toCategoryIso.hom ((P.comp Q).comp R) (P.comp (Q.comp R)) :=
  isOver_hom (Bordism.Iso.preserves_assoc P Q R)

/-- The left unit lies over the projections. -/
theorem isOver_leftUnit (P : Projection W f) :
    IsOver (Bordism.Iso.leftUnit W).toCategoryIso.hom
      ((Projection.cylinder _ (isOrientationPreserving_id _)).comp P) P :=
  isOver_hom (Bordism.Iso.preserves_leftUnit P)

/-- The right unit lies over the projections. -/
theorem isOver_rightUnit (P : Projection W f) :
    IsOver (Bordism.Iso.rightUnit W).toCategoryIso.hom
      (P.comp (Projection.cylinder _ (isOrientationPreserving_id _))) P :=
  isOver_hom (Bordism.Iso.preserves_rightUnit P)

/-- The square of a diffeomorphism which preserves projections lies over the composites with the
cylinders of its sides. -/
theorem isOver_squareIso {α : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X'.carrier}
    {hα : IsOrientationPreserving X.orientation X'.orientation α}
    {β : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y'.carrier}
    {hβ : IsOrientationPreserving Y.orientation Y'.orientation β}
    {Φ : Bordism.Iso (W.postcomp β hβ) (W'.precomp α hα)}
    (h : Φ.Preserves (P.postcomp β hβ) (P'.precomp α hα)) :
    IsOver (Bordism.Iso.squareIso Φ).hom (P.comp (Projection.cylinder β hβ))
      ((Projection.cylinder α hα).comp P') :=
  (isOver_hom ((Bordism.Iso.preserves_compCylinder P β hβ).trans h)).comp
    (IsOver.inv (e := Bordism.Iso.sourceShiftIso α hα W')
      ((isOver_inv (Bordism.Iso.preserves_cylinderShift α hα P')).comp
        (isOver_hom (Bordism.Iso.preserves_leftUnit (P'.precomp α hα)))))

end Canon.Bordism.Projection
