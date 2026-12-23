import Canon.Published2.FunctionSpectrum

/-!
# Evaluation and constant maps of function spectra

Let `F^L` be the function spectrum of a spectrum `F` and a simplicial set `L`.  A vertex of `L`
gives an evaluation map from `F^L` to `F`, and the constant maps give a map from `F` to `F^L`.

## Main definitions

* `Published2.functionSpectrum.eval F v`: the evaluation at a vertex `v`.
* `Published2.functionSpectrum.const F L`: the map from `F` to `F^L` by constant maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace Published2

section

variable {L Y Z Z' D : SSet.{u}}

private theorem curry_comp_ev (v : L _⦋0⦌) (h : L ⊗ Y ⟶ Z) :
    MonoidalClosed.curry h ≫ lift (SSet.const v) (𝟙 _) ≫ (ihom.ev L).app Z =
      lift (SSet.const v) (𝟙 _) ≫ h := by
  conv_rhs => rw [← MonoidalClosed.uncurry_curry h, MonoidalClosed.uncurry_eq,
    lift_whiskerLeft_assoc, Category.id_comp]
  rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]

private theorem ev_whiskerRight (v : L _⦋0⦌) (s : Z ⊗ D ⟶ Z') :
    lift (SSet.const v) (𝟙 _) ≫ (α_ L ((ihom L).obj Z) D).inv ≫ ((ihom.ev L).app Z ▷ D) ≫ s =
      ((lift (SSet.const v) (𝟙 _) ≫ (ihom.ev L).app Z) ▷ D) ≫ s := by
  rw [comp_whiskerRight_assoc, ← Category.assoc]
  congr 1

private theorem comp_curry_snd (b : Y ⟶ Z) :
    b ≫ MonoidalClosed.curry (snd L Z) = MonoidalClosed.curry (snd L Y ≫ b) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, whiskerLeft_snd]

private theorem curry_snd_comp (s : Z ⊗ D ⟶ Z') :
    (MonoidalClosed.curry (snd L Z) ▷ D) ≫
      MonoidalClosed.curry ((α_ _ _ _).inv ≫ ((ihom.ev L).app Z ▷ D) ≫ s) =
    MonoidalClosed.curry (snd L _ ≫ s) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
    ← Category.assoc]
  congr 1

end

variable (F : SSet.Spectrum.{u}) {L : SSet.{u}}

/-- The *evaluation* of the function spectrum `F^L` at a vertex `v` of `L`: the map of spectra from
`F^L` to `F` that sends a map `g` from `L` to a level of `F` to its value `g v`.

See more: standard textbooks -/
noncomputable def functionSpectrum.eval (v : L _⦋0⦌) : functionSpectrum F L ⟶ F where
  app n := lift (SSet.const v) (𝟙 _) ≫ (ihom.ev L).app (F.X n)
  base n := by
    refine (curry_comp_ev v _).trans ?_
    rw [← Category.assoc, toUnit_unique (_ ≫ _) (𝟙 _), Category.id_comp]
  σ n := (curry_comp_ev v _).trans (ev_whiskerRight v (F.σ n))

variable (L) in
/-- The map of spectra from `F` to the function spectrum `F^L` that sends a simplex of a level of
`F` to the constant map from `L` at it.

See more: standard textbooks -/
noncomputable def functionSpectrum.const : F ⟶ functionSpectrum F L where
  app _ := MonoidalClosed.curry (snd _ _)
  base n := (comp_curry_snd _).trans
    (congrArg (fun t => MonoidalClosed.curry (t ≫ F.base n)) (toUnit_unique _ _))
  σ _ := (comp_curry_snd _).trans (curry_snd_comp _).symm

end Published2
