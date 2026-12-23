import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Laumon

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Laumon

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The functor `D(Coh'_n) ⥤ D(Q̃)` obtained by applying `W`, pulling back along `φ`, shifting
by `d` and tensoring with `ev^* L`, in a pull/!-push formalism `F` on a cartesian monoidal
category `C` of stacks: `W` is `W^{Coh}_n : D(Coh'_n) ⥤ D(Coh'_1)`, `φ : Q̃ ⟶ Coh'_1` Laumon's
smooth projection `φ^{Coh}`, `ev : Q̃ ⟶ 𝔸^1` the evaluation map, `L` the Artin–Schreier sheaf
on `𝔸^1` and `d` the relative dimension of `Q̃` over `Coh'_1`.
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-con-functor-w-coh-n-d-d-via-laumon-s-stack-q. -/
def whittakerCohLift (F : ShriekSheafFormalism.{w} C) {CohN Coh₁ Qt A : C} [AddMonObj A]
    (W : F.D CohN ⥤ F.D Coh₁) (φ : Qt ⟶ Coh₁) (ev : Qt ⟶ A) (L : F.NontrivialCharacterSheaf A)
    (d : ℤ) : F.D CohN ⥤ F.D Qt :=
  W ⋙ F.pull φ ⋙ shiftFunctor (F.D Qt) d ⋙ tensorRight ((F.pull ev).obj L.obj)

/-- `W̃^{Coh}_n` unfolded on objects: `W̃^{Coh}_n(K) = φ^{Coh *}(W^{Coh}_n(K))[d] ⊗ ev^*(A-Sch)`.
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-con-functor-w-coh-n-d-d-via-laumon-s-stack-q. -/
@[simp]
lemma whittakerCohLift_obj (F : ShriekSheafFormalism.{w} C) {CohN Coh₁ Qt A : C} [AddMonObj A]
    (W : F.D CohN ⥤ F.D Coh₁) (φ : Qt ⟶ Coh₁) (ev : Qt ⟶ A) (L : F.NontrivialCharacterSheaf A)
    (d : ℤ) (K : F.D CohN) :
    (whittakerCohLift F W φ ev L d).obj K =
      ((F.pull φ).obj (W.obj K))⟦d⟧ ⊗ (F.pull ev).obj L.obj := rfl

/-- `W̃^{Coh}_n` unfolded on morphisms: `W̃^{Coh}_n(f) = φ^{Coh *}(W^{Coh}_n(f))[d] ▷ ev^*(A-Sch)`.
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-con-functor-w-coh-n-d-d-via-laumon-s-stack-q. -/
@[simp]
lemma whittakerCohLift_map (F : ShriekSheafFormalism.{w} C) {CohN Coh₁ Qt A : C} [AddMonObj A]
    (W : F.D CohN ⥤ F.D Coh₁) (φ : Qt ⟶ Coh₁) (ev : Qt ⟶ A) (L : F.NontrivialCharacterSheaf A)
    (d : ℤ) {K K' : F.D CohN} (f : K ⟶ K') :
    (whittakerCohLift F W φ ev L d).map f =
      ((F.pull φ).map (W.map f))⟦d⟧' ▷ (F.pull ev).obj L.obj := rfl

end AlgebraicGeometry.Laumon
