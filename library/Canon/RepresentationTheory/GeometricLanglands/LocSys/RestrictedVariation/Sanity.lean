import Canon.DerivedGeometry.PrestackFibreProduct.Sanity
import Canon.Lemmas.ComplementaryLemmas.SpectralHecke.DoubledOrigin
import Canon.Lemmas.ComplementaryLemmas.SpectralHecke.Modification
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationPairs
import Canon.Lemmas.FurtherTheory.RelativeMapping.TwoPoints

/-!
# Tests of the spectral Hecke stack at a point

A map to the stack is a pair of families of local systems on `X` with a path between their
restrictions to `X - x`. The identity is a modification. The two local systems of a modification
have the same value at the other points, so two constant local systems with different values are no
modification, and they may have different values at `x`.

Further value: for a nontrivial connected reductive group in characteristic zero, the first
projection is no equivalence on the projective line
(`ComplementaryLemmas.SpectralHecke.not_isEquivalenceOver_spectralHeckeLeft`).
-/

namespace AlgebraicGeometry.RestrictedVariationSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open DerivedGeometry LanglandsStatement InfinityCat SSet CatTransfer
open ComplementaryLemmas.SpectralHecke LanglandsStatement.ProjectiveLine

noncomputable section

section

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (Z : Prestack k)

/-- `X - x` is the complement of the point `x`. -/
theorem range_inclusion_complement [IsSeparated X.hom] :
    Set.range (inclusion x).left = (Set.range x.left)ᶜ :=
  range_inclusion x

/-- A map to the spectral Hecke stack is a triple: two families of local systems on `X` and a path
between their restrictions to `X - x`. -/
theorem existsUnique_triple {T : Prestack k} (F₁ F₂ : T ⟶ localSystems X Z)
    (β : T.points ⊗ Δ[1] ⟶ (localSystems (complement x) Z).points)
    (hβ : β ≫ Prestack.proj _ = CartesianMonoidalCategory.fst _ _ ≫ T.proj)
    (h₁ : ι₀ ≫ β = Prestack.Hom.points F₁ ≫ (restriction x Z).left)
    (h₂ : ι₁ ≫ β = Prestack.Hom.points F₂ ≫ (restriction x Z).left) :
    ∃! h : T ⟶ spectralHeckeStackAt x Z,
      h ≫ spectralHeckeLeft x Z = F₁ ∧ h ≫ spectralHeckeRight x Z = F₂ ∧
        Prestack.Hom.points h ▷ Δ[1] ≫ pathFibreProduct.homotopy _ _ = β :=
  Prestack.PrestackFibreProductSanity.existsUnique_hom _ _ F₁ F₂ β hβ h₁ h₂

/-- The identity of a local system is a modification. -/
theorem exists_identity_modification {T : Prestack k} (F : T ⟶ localSystems X Z) :
    ∃ φ : T ⟶ spectralHeckeStackAt x Z,
      φ ≫ spectralHeckeLeft x Z = F ∧ φ ≫ spectralHeckeRight x Z = F := by
  obtain ⟨δ, h₁, h₂⟩ := exists_identity (x := x) (Z := Z)
  exact ⟨F ≫ δ, by rw [Category.assoc, h₁, Category.comp_id],
    by rw [Category.assoc, h₂, Category.comp_id]⟩

variable {x}

/-- The two local systems of a modification have the same value at every rational point other than
`x`. -/
theorem areNaturallyEquivalentOver_value (p : Over.mk (𝟙 _) ⟶ complement x) :
    AreNaturallyEquivalentOver Z.proj
      ((spectralHeckeLeft x Z).hom ≫
        mappingFibration.evalSection (pointSection (p ≫ inclusion x)) Z.obj).left
      ((spectralHeckeRight x Z).hom ≫
        mappingFibration.evalSection (pointSection (p ≫ inclusion x)) Z.obj).left := by
  have := Z.property.innerFibration
  have h := areNaturallyEquivalentOver_comp_right (r := Z.proj)
    (mappingFibration.evalSection (pointSection p) Z.obj).left (Over.w _)
    (areNaturallyEquivalentOver_restriction (x := x) (Z := Z))
  have congr₂ : ∀ {A : SSet.{u + 1}} {F F' G G' : A ⟶ Z.points}, F = F' → G = G' →
      AreNaturallyEquivalentOver Z.proj F G → AreNaturallyEquivalentOver Z.proj F' G' := by
    rintro _ F F' G G' rfl rfl h₀
    exact h₀
  rw [← pointSection_comp]
  exact congr₂ (mappingFibration.comp_evalSection_precomp _ _ _).symm
    (mappingFibration.comp_evalSection_precomp _ _ _).symm h

end

variable (k : Type u) [Field k]

/-- Counterexample: two constant local systems on the projective line with different values are not
a modification at the origin. -/
theorem exists_not_modification :
    ∃ (Z : Prestack k) (F₁ F₂ : Prestack.point k ⟶ localSystems (projectiveLine k) Z),
      ¬ ∃ φ : Prestack.point k ⟶ spectralHeckeStackAt (origin k) Z,
        φ ≫ spectralHeckeLeft (origin k) Z = F₁ ∧ φ ≫ spectralHeckeRight (origin k) Z = F₂ := by
  let Z := twoPointPrestack k
  obtain ⟨p⟩ := nonempty_point_complement k
  obtain ⟨τ, hτ⟩ :=
    mappingFibration.exists_uncurry_eq_fst (schemeDeRham (projectiveLine k)).obj Z.obj Z.property
  let F (b : Bool) : Prestack.point k ⟶ localSystems (projectiveLine k) Z :=
    ObjectProperty.homMk ((twoPointPrestack.sect k b).hom ≫ τ)
  refine ⟨Z, F false, F true, fun ⟨φ, h₁, h₂⟩ => ?_⟩
  have e : ∀ b (q : spectralHeckeStackAt (origin k) Z ⟶ localSystems (projectiveLine k) Z),
      φ ≫ q = F b → φ.hom.left ≫ (q.hom ≫ mappingFibration.evalSection
        (pointSection (p ≫ inclusion (origin k))) Z.obj).left =
          (twoPointPrestack.sect k b).hom.left := fun b q hq => by
    have h : (φ ≫ q).hom ≫ mappingFibration.evalSection
        (pointSection (p ≫ inclusion (origin k))) Z.obj = (twoPointPrestack.sect k b).hom := by
      rw [hq]
      exact (Category.assoc _ _ _).trans ((congrArg ((twoPointPrestack.sect k b).hom ≫ ·)
        (comp_evalSection_of_trivial Z _ hτ)).trans (Category.comp_id _))
    exact congrArg CommaMorphism.left h
  have h := areNaturallyEquivalentOver_comp_left φ.hom.left (areNaturallyEquivalentOver_value Z p)
  rw [e _ _ h₁, e _ _ h₂] at h
  have h' := FurtherTheory.RelativeMapping.value_eq_of_areNaturallyEquivalentOver h
    (animatedAlgebras.ofAlgebra (k := k) k)
  rw [FurtherTheory.RelativeMapping.value_sect, FurtherTheory.RelativeMapping.value_sect] at h'
  exact Bool.false_ne_true h'

/-- On the affine line there is a modification at the origin whose two local systems have different
values there: the two maps to the de Rham prestack of the line with doubled origin. -/
theorem exists_modification_value_ne :
    ∃ (Z : Prestack k) (φ : Prestack.point k ⟶ spectralHeckeStackAt (lineOrigin k) Z),
      ¬ AreNaturallyEquivalentOver Z.proj
        ((φ ≫ spectralHeckeLeft (lineOrigin k) Z).hom ≫
          mappingFibration.evalSection (pointSection (lineOrigin k)) Z.obj).left
        ((φ ≫ spectralHeckeRight (lineOrigin k) Z).hom ≫
          mappingFibration.evalSection (pointSection (lineOrigin k)) Z.obj).left := by
  have := animatedAlgebras.quasicategory k
  let Z := doubledLineDeRham k
  let T := Prestack.point k
  have := Z.property.innerFibration
  have hF : ∀ b, ∃ e : T.obj ⟶ (localSystems (chartLine k) Z).obj,
      (mappingFibration.uncurry e).left = pullback.snd _ _ ≫ (sheetDeRham k b).left := fun b => by
    obtain ⟨e, he⟩ := mappingFibration.exists_uncurry_eq (N := (schemeDeRham (chartLine k)).obj)
      T.property (Over.homMk (pullback.snd _ _ ≫ (sheetDeRham k b).left)
        ((Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·) (Over.w (sheetDeRham k b)))))
    exact ⟨e, congrArg CommaMorphism.left he⟩
  choose F hF using hF
  have hval : ∀ b, (F b ≫ mappingFibration.evalSection (pointSection (lineOrigin k)) Z.obj).left =
      (pointSection (lineOrigin k) ≫ sheetDeRham k b).left := fun b =>
    (mappingFibration.comp_evalSection_left _ (F b)).trans ((congrArg (_ ≫ ·) (hF b)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans (Category.id_comp _))))
  have hres : ∀ b, (mappingFibration.uncurry (F b ≫ restriction (lineOrigin k) Z)).left =
      pullback.snd _ _ ≫ (chartDeRhamMap (inclusion (lineOrigin k)) ≫ sheetDeRham k b).left :=
    fun b => (mappingFibration.uncurry_precomp_left _ (F b)).trans ((congrArg (_ ≫ ·) (hF b)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)))
  obtain ⟨φ, h₁, h₂⟩ := exists_modification (x := lineOrigin k) (T := T)
    (F₁ := ObjectProperty.homMk (F false)) (F₂ := ObjectProperty.homMk (F true))
    (mappingFibration.areNaturallyEquivalentOver_of_uncurry T.property Z.property
      ((hres false).trans ((congrArg (fun m => pullback.snd _ _ ≫ CommaMorphism.left m)
        (chartDeRhamMap_sheetDeRham k)).trans (hres true).symm) ▸ areNaturallyEquivalentOver_rfl _))
  refine ⟨Z, φ, fun h => not_areNaturallyEquivalentOver_sheetDeRham k ?_⟩
  rw [h₁, h₂] at h
  rw [← hval, ← hval]
  exact h

end

end AlgebraicGeometry.RestrictedVariationSanity
