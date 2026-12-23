import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Descent
import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
import Mathlib.CategoryTheory.Sites.Descent.DescentData
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Polynomial.Basic

universe u

open CategoryTheory Limits Opposite Pseudofunctor.LocallyDiscreteOpToCat AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.Prestack.QuasiCoherent.Descent

/-- `QCoh` of affine schemes: `Spec A ↦ ModuleCat A`, pullback = extension of scalars. -/
noncomputable def qcohAff : Pseudofunctor (LocallyDiscrete AffineScheme.{u}ᵒᵖ) Cat.{u, u + 1} :=
  AffineScheme.Γ.toPseudofunctor.comp CommRingCat.moduleCatExtendScalarsPseudofunctor

section general

variable {F : Pseudofunctor (LocallyDiscrete AffineScheme.{u}ᵒᵖ) Cat.{u, u + 1}}
  {S S' : Scheme.{u}} {f : S' ⟶ S} [IsAffine S] [IsAffine S'] [IsAffineHom f] [Flat f]
  [Surjective f]

/-- The two maps `S' ×_S S' → S' → S` agree. -/
theorem snd_ofHom_eq {S S' : Scheme.{u}} (f : S' ⟶ S) [IsAffine S] [IsAffine S']
    [IsAffineHom f] :
    AffineCoverDescentData.snd f ≫ AffineScheme.ofHom f =
      AffineCoverDescentData.fst f ≫ AffineScheme.ofHom f :=
  (congrArg (AffineScheme.ofHom (X := pullback f f) (Y := S)) pullback.condition).symm

/-- A Mathlib descent datum along the one-element family `AffineScheme.ofHom f`,
read as an `AffineCoverDescentData` (the gluing map over `S' ×_S S'`). -/
noncomputable def ofDescentData
    (D : F.DescentData (fun _ : Unit => AffineScheme.ofHom f)) :
    AffineCoverDescentData F f where
  obj := D.obj ()
  hom := D.hom (AffineCoverDescentData.fst f ≫ AffineScheme.ofHom f)
    (AffineCoverDescentData.fst f) (AffineCoverDescentData.snd f) rfl (snd_ofHom_eq f)
  pullHom_diagonal := by
    have hΔ₁ : AffineScheme.ofHom (pullback.diagonal f) ≫ AffineCoverDescentData.fst f = 𝟙 _ :=
      congrArg AffineScheme.ofHom (pullback.diagonal_fst f)
    have hΔ₂ : AffineScheme.ofHom (pullback.diagonal f) ≫ AffineCoverDescentData.snd f = 𝟙 _ :=
      congrArg AffineScheme.ofHom (pullback.diagonal_snd f)
    rw [D.pullHom_hom (AffineScheme.ofHom (pullback.diagonal f)) _ (AffineScheme.ofHom f)
      (by rw [← Category.assoc, hΔ₁, Category.id_comp]) _ _ rfl (snd_ofHom_eq f) _ _ hΔ₁ hΔ₂]
    exact D.hom_self _ _ (Category.id_comp _)
  cocycle := by
    have hq := snd_ofHom_eq f
    have hcond : AffineCoverDescentData.p₂₃ f ≫ AffineCoverDescentData.fst f =
        AffineCoverDescentData.p₁₂ f ≫ AffineCoverDescentData.snd f :=
      (congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f))
        (Y := S')) (pullback.condition (f := pullback.snd f f) (g := pullback.fst f f))).symm
    have h13a : AffineCoverDescentData.p₁₃ f ≫ AffineCoverDescentData.fst f =
        AffineCoverDescentData.p₁₂ f ≫ AffineCoverDescentData.fst f :=
      congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f))
        (Y := S')) (pullback.lift_fst (pullback.fst _ _ ≫ pullback.fst f f)
          (pullback.snd _ _ ≫ pullback.snd f f) _)
    have h13b : AffineCoverDescentData.p₁₃ f ≫ AffineCoverDescentData.snd f =
        AffineCoverDescentData.p₂₃ f ≫ AffineCoverDescentData.snd f :=
      congrArg (AffineScheme.ofHom (X := pullback (pullback.snd f f) (pullback.fst f f))
        (Y := S')) (pullback.lift_snd (pullback.fst _ _ ≫ pullback.fst f f)
          (pullback.snd _ _ ≫ pullback.snd f f) _)
    set q₃ := AffineCoverDescentData.p₁₂ f ≫ AffineCoverDescentData.fst f ≫
      AffineScheme.ofHom f with hq₃
    have e₁ : (AffineCoverDescentData.p₁₂ f ≫ AffineCoverDescentData.fst f) ≫
        AffineScheme.ofHom f = q₃ := Category.assoc _ _ _
    have e₂ : (AffineCoverDescentData.p₁₂ f ≫ AffineCoverDescentData.snd f) ≫
        AffineScheme.ofHom f = q₃ := by rw [Category.assoc, hq]
    have e₃ : (AffineCoverDescentData.p₂₃ f ≫ AffineCoverDescentData.snd f) ≫
        AffineScheme.ofHom f = q₃ := by
      rw [Category.assoc, hq, ← Category.assoc, hcond, Category.assoc, hq]
    rw [D.pullHom_hom (AffineCoverDescentData.p₁₂ f) _ q₃ rfl _ _ rfl hq _ _ rfl rfl,
      D.pullHom_hom (AffineCoverDescentData.p₂₃ f) _ q₃
        (by rw [← Category.assoc, hcond, Category.assoc, hq]) _ _ rfl hq _ _ hcond rfl,
      D.pullHom_hom (AffineCoverDescentData.p₁₃ f) _ q₃
        (by rw [← Category.assoc, h13a, Category.assoc]) _ _ rfl hq _ _ h13a h13b]
    exact D.hom_comp q₃ _ _ _ e₁ e₂ e₃

/-- A morphism of Mathlib descent data, read as a morphism of `AffineCoverDescentData`. -/
def ofDescentDataHom {D₁ D₂ : F.DescentData (fun _ : Unit => AffineScheme.ofHom f)}
    (φ : D₁ ⟶ D₂) : AffineCoverDescentData.Hom (ofDescentData D₁) (ofDescentData D₂) where
  hom := φ.hom ()
  comm := φ.comm _ _ _ rfl (snd_ofHom_eq f)

end general

/-- `ℤ → ℤ[X]`. -/
noncomputable def polyMap : CommRingCat.of ℤ ⟶ CommRingCat.of (Polynomial ℤ) :=
  CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))

/-- `ℤ → ℤ[X]` is faithfully flat (`ℤ[X]` is a free `ℤ`-module). -/
theorem polyMap_faithfullyFlat : polyMap.hom.FaithfullyFlat :=
  (RingHom.faithfullyFlat_algebraMap_iff).mpr inferInstance

/-- The cover `f : Spec ℤ[X] → Spec ℤ`. -/
noncomputable def cover : Spec (CommRingCat.of (Polynomial ℤ)) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map polyMap

/-- `Spec ℤ[X] → Spec ℤ` is flat. -/
instance flat_cover : Flat cover :=
  ((flat_and_surjective_SpecMap_iff polyMap).mpr polyMap_faithfullyFlat).1

/-- `Spec ℤ[X] → Spec ℤ` is surjective. -/
instance surjective_cover : Surjective cover :=
  ((flat_and_surjective_SpecMap_iff polyMap).mpr polyMap_faithfullyFlat).2

/-- The structure sheaf `𝒪_{Spec ℤ}`, as an object of `QCoh(Spec ℤ)`. -/
noncomputable def structureSheaf :
    qcohAff.obj (.mk (op (AffineScheme.of (Spec (CommRingCat.of ℤ))))) :=
  ModuleCat.of (AffineScheme.Γ.obj (op (AffineScheme.of (Spec (CommRingCat.of ℤ)))))
    (AffineScheme.Γ.obj (op (AffineScheme.of (Spec (CommRingCat.of ℤ)))))

/-- Multiplication by `2` on `𝒪_{Spec ℤ}`. -/
noncomputable def twoEnd : structureSheaf ⟶ structureSheaf :=
  ModuleCat.ofHom (R := AffineScheme.Γ.obj (op (AffineScheme.of (Spec (CommRingCat.of ℤ)))))
    (2 • LinearMap.id)

/-- The descent datum of `QCoh` along the faithfully flat cover `Spec ℤ[X] → Spec ℤ` given by
`f^* 𝒪_{Spec ℤ} = 𝒪_{Spec ℤ[X]}` with its canonical gluing isomorphism
`p₁^* f^* 𝒪 ≅ (f p₁)^* 𝒪 = (f p₂)^* 𝒪 ≅ p₂^* f^* 𝒪` on `Spec (ℤ[X] ⊗ ℤ[X])`.
See more: Frenkel–Gaitsgory, §19.5 (descent data of `QCoh` along a flat affine cover). -/
noncomputable def polyDescentDatum : AffineCoverDescentData qcohAff cover :=
  ofDescentData (.ofObj structureSheaf)

/-- The endomorphism `2 : 𝒪 → 𝒪` of `𝒪_{Spec ℤ}`, pulled back to a morphism of the descent datum
`polyDescentDatum` (multiplication by `2` on `ℤ[X]`, compatible with the gluing).
See more: Frenkel–Gaitsgory, §19.5 (morphisms of descent data). -/
noncomputable def polyDescentTwo : AffineCoverDescentData.Hom polyDescentDatum polyDescentDatum :=
  ofDescentDataHom ((qcohAff.toDescentData _).map twoEnd)

end RT.Witnesses.AlgebraicGeometry.Prestack.QuasiCoherent.Descent
