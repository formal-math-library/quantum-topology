import Canon.CobordismGeneral.Values.Proofs.CapGood.HoPullbackFibration
import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.UnderlyingSegalProduct

/-!
# Pairs of maps that are levelwise fibrations

Two maps out of an n-uple simplicial space form a fibration when at every level the map to the
product of the two targets is a Kan fibration. Such a pair induces one on spaces of arrows, and
lifts every pair of objects in the path components of the images of an object.

## Main definitions and results

* `BraidedDualizability.FFT.IsPairFibration f g`
* `BraidedDualizability.FFT.IsPairFibration.homSpaceMap`
* `BraidedDualizability.FFT.IsPairFibration.exists_objMap_eq`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace BraidedDualizability.FFT

open _root_.HigherCat

section SSet

variable {X Y Z X₁ Y₁ Z₁ X₂ Y₂ Z₂ : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f₁ : X₁ ⟶ Z₁}
  {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}

/-- Two maps of homotopy fibre products form a fibration when their three components do. -/
theorem fibration_lift_hoPullback_map {α₁ : X ⟶ X₁} {β₁ : Y ⟶ Y₁} {γ₁ : Z ⟶ Z₁}
    {α₂ : X ⟶ X₂} {β₂ : Y ⟶ Y₂} {γ₂ : Z ⟶ Z₂} (e₁ : f ≫ γ₁ = α₁ ≫ f₁) (d₁ : g ≫ γ₁ = β₁ ≫ g₁)
    (e₂ : f ≫ γ₂ = α₂ ≫ f₂) (d₂ : g ≫ γ₂ = β₂ ≫ g₂) (hα : Fibration (lift α₁ α₂))
    (hβ : Fibration (lift β₁ β₂)) (hγ : Fibration (lift γ₁ γ₂)) :
    Fibration (lift (hoPullback.map α₁ β₁ γ₁ e₁ d₁) (hoPullback.map α₂ β₂ γ₂ e₂ d₂)) := by
  have := CobordismGeneral.Values.fibration_hoPullback_map (f' := f₁ ⊗ₘ f₂) (g' := g₁ ⊗ₘ g₂)
    (lift α₁ α₂) (lift β₁ β₂) (lift γ₁ γ₂) (by rw [comp_lift, lift_map, e₁, e₂])
    (by rw [comp_lift, lift_map, d₁, d₂])
  have iso : ∀ (P Q : SSet.{u}), IsIso (lift (fst P Q) (snd P Q)) := fun P Q => by
    rw [lift_fst_snd]
    infer_instance
  have := isIso_lift_hoPullback_map (f'' := f₁ ⊗ₘ f₂) (g'' := g₁ ⊗ₘ g₂) (f := f₁) (g := g₁)
    (f' := f₂) (g' := g₂) (fst X₁ X₂) (fst Y₁ Y₂) (fst Z₁ Z₂) (by simp) (by simp) (snd X₁ X₂)
    (snd Y₁ Y₂) (snd Z₁ Z₂) (by simp) (by simp) (iso _ _) (iso _ _) (iso _ _)
  have key : lift (hoPullback.map α₁ β₁ γ₁ e₁ d₁) (hoPullback.map α₂ β₂ γ₂ e₂ d₂) =
      hoPullback.map (f' := f₁ ⊗ₘ f₂) (g' := g₁ ⊗ₘ g₂) (lift α₁ α₂) (lift β₁ β₂) (lift γ₁ γ₂)
        (by rw [comp_lift, lift_map, e₁, e₂]) (by rw [comp_lift, lift_map, d₁, d₂]) ≫ lift
      (hoPullback.map (f := f₁ ⊗ₘ f₂) (g := g₁ ⊗ₘ g₂) (f' := f₁) (g' := g₁) (fst X₁ X₂)
        (fst Y₁ Y₂) (fst Z₁ Z₂) (by simp) (by simp))
      (hoPullback.map (f := f₁ ⊗ₘ f₂) (g := g₁ ⊗ₘ g₂) (f' := f₂) (g' := g₂) (snd X₁ X₂)
        (snd Y₁ Y₂) (snd Z₁ Z₂) (by simp) (by simp)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> refine hoPullback.hom_ext ?_ ?_ ?_
    all_goals simp [← Functor.map_comp]
  rw [key]
  infer_instance

end SSet

open _root_.HigherCat.NUpleSimplicialSpace

variable {n : ℕ}

/-- At every level the map to the product of the two targets is a Kan fibration. -/
def IsPairFibration {X Y₁ Y₂ : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y₁) (g : X ⟶ Y₂) : Prop :=
  ∀ M, Fibration (lift (f.app M) (g.app M))

namespace IsPairFibration

/-- A pair that is a fibration induces one on spaces of arrows. -/
theorem homSpaceMap {X Y₁ Y₂ : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y₁} {g : X ⟶ Y₂}
    (h : IsPairFibration f g) (x y : X.Obj) :
    IsPairFibration (NUpleSimplicialSpace.homSpaceMap f x y)
      (NUpleSimplicialSpace.homSpaceMap g x y) := fun M => by
  dsimp only [NUpleSimplicialSpace.homSpaceMap, hoPullbackFunctor.map]
  let l₀ := lift (((curryMap f).app (op ⦋0⦌)).app M) (((curryMap g).app (op ⦋0⦌)).app M)
  have : Fibration (lift (((curryMap f).app (op ⦋1⦌)).app M)
      (((curryMap g).app (op ⦋1⦌)).app M)) := h _
  have : Fibration (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 _)) := by
    have : IsIso (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 _)) :=
      ⟨fst _ _, lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    infer_instance
  have : Fibration l₀ := h _
  have : Fibration (lift (((curryMap f).app (op ⦋0⦌)).app M ⊗ₘ ((curryMap f).app (op ⦋0⦌)).app M)
      (((curryMap g).app (op ⦋0⦌)).app M ⊗ₘ ((curryMap g).app (op ⦋0⦌)).app M)) := by
    have := fibration_tensorHom l₀ l₀
    let σ : (((Y₁.curry.obj (op ⦋0⦌)).obj M ⊗ (Y₂.curry.obj (op ⦋0⦌)).obj M) ⊗
        ((Y₁.curry.obj (op ⦋0⦌)).obj M ⊗ (Y₂.curry.obj (op ⦋0⦌)).obj M)) ⟶
      (((Y₁.curry.obj (op ⦋0⦌)).obj M ⊗ (Y₁.curry.obj (op ⦋0⦌)).obj M) ⊗
        ((Y₂.curry.obj (op ⦋0⦌)).obj M ⊗ (Y₂.curry.obj (op ⦋0⦌)).obj M)) :=
      lift (fst _ _ ⊗ₘ fst _ _) (snd _ _ ⊗ₘ snd _ _)
    have : IsIso σ := ⟨lift (fst _ _ ⊗ₘ fst _ _) (snd _ _ ⊗ₘ snd _ _),
      by ext : 1 <;> ext : 1 <;> simp [σ], by ext : 1 <;> ext : 1 <;> simp [σ]⟩
    have e : (l₀ ⊗ₘ l₀) ≫ σ = lift
        (((curryMap f).app (op ⦋0⦌)).app M ⊗ₘ ((curryMap f).app (op ⦋0⦌)).app M)
        (((curryMap g).app (op ⦋0⦌)).app M ⊗ₘ ((curryMap g).app (op ⦋0⦌)).app M) := by
      ext : 1 <;> ext : 1 <;> simp [σ, l₀]
    rw [← e]
    infer_instance
  exact fibration_lift_hoPullback_map _ _ _ _ ‹_› ‹_› ‹_›

/-- A pair that is a fibration lifts two objects in the path components of the images of an
object. -/
theorem exists_objMap_eq {X Y₁ Y₂ : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y₁} {g : X ⟶ Y₂}
    (h : IsPairFibration f g) [SSet.KanComplex (Y₁.obj (op (zeroIndex n)))]
    [SSet.KanComplex (Y₂.obj (op (zeroIndex n)))] (x : X.Obj) {y₁ : Y₁.Obj} {y₂ : Y₂.Obj}
    (h₁ : SSet.π₀.mk (objMap f x) = SSet.π₀.mk y₁)
    (h₂ : SSet.π₀.mk (objMap g x) = SSet.π₀.mk y₂) :
    ∃ x' : X.Obj, objMap f x' = y₁ ∧ objMap g x' = y₂ := by
  obtain ⟨e₁⟩ := nonempty_edge_of_π₀_mk_eq _ h₁
  obtain ⟨e₂⟩ := nonempty_edge_of_π₀_mk_eq _ h₂
  let E : Δ[1] ⟶ Y₁.obj (op (zeroIndex n)) ⊗ Y₂.obj (op (zeroIndex n)) :=
    lift (SSet.yonedaEquiv.symm e₁.edge) (SSet.yonedaEquiv.symm e₂.edge)
  have := h (op (zeroIndex n))
  have : HasLiftingProperty (Λ[1, (0 : Fin 2)].ι)
      (lift (f.app (op (zeroIndex n))) (g.app (op (zeroIndex n)))) :=
    SSet.anodyneExtensions.horn_ι (0 : Fin 2) _ ((fibration_iff _).1 inferInstance)
  obtain ⟨c, hc⟩ := exists_comp_hornOne_ι_eq_const.{u} (Y := (Λ[1, (0 : Fin 2)] : SSet.{u})) 0
  rw [hornOne_hom_ext 0 c (𝟙 _), Category.id_comp] at hc
  have ends : ∀ {W : SSet.{u}} {a b : W _⦋0⦌} (e : SSet.Edge a b),
      (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        a := fun e => by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
      ← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
      SSet.yonedaEquiv_symm_zero]
  have sq : CommSq (SSet.const x) Λ[1, (0 : Fin 2)].ι
      (lift (f.app (op (zeroIndex n))) (g.app (op (zeroIndex n)))) E := ⟨by
    rw [hc, SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (Prod.ext (ends e₁).symm (ends e₂).symm)⟩
  refine ⟨SSet.yonedaEquiv ((SSet.stdSimplex.δ (0 : Fin 2)) ≫ sq.lift), ?_, ?_⟩
  · have := congrArg (fun φ => SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ φ ≫ fst _ _))
      sq.fac_right
    simp only [Category.assoc, lift_fst, E, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, e₁.tgt_eq] at this
    rw [objMap, ← SSet.yonedaEquiv_comp, Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact this
  · have := congrArg (fun φ => SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ φ ≫ snd _ _))
      sq.fac_right
    simp only [Category.assoc, lift_snd, E, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, e₂.tgt_eq] at this
    rw [objMap, ← SSet.yonedaEquiv_comp, Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact this

end IsPairFibration

end BraidedDualizability.FFT
