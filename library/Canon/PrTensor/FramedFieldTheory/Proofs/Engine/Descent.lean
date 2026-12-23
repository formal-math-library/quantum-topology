/-
Descent of small subdiagrams to universe zero.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Lift
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Segal
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Adjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.UniverseSegal
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Closure

/-!
# Descent of small subdiagrams to universe zero

A subdiagram with a small set of elements is isomorphic to the lift of a diagram in universe zero,
which inherits completeness and duals, and every map of lifted diagrams is a lift.

## Main results

* `BraidedDualizability.FFTEngine.exists_descent`
* `BraidedDualizability.FFTEngine.exists_pure_descent`
* `BraidedDualizability.FFTEngine.exists_liftHom_eq`
-/

universe v

open CategoryTheory Opposite Simplicial HigherCat
open BraidedDualizability.BrTensModel.Small

namespace BraidedDualizability.FFTEngine

variable {n : ℕ}

/-- A subdiagram with small sets of elements is a lifted diagram. -/
theorem exists_descent {X : Diagram.{v} n} (B : Set (El X)) (hB : IsClosedSet B) [Small.{0} B] :
    ∃ C : Diagram.{0} n, Nonempty (liftGamma.{v} C ≅ sub B hB) := by
  let J := SegalGamma × (Fin n → SimplexCategory)ᵒᵖ
  have hs : ∀ (j : J) (q : SimplexCategoryᵒᵖ),
      _root_.Small.{0} (((Functor.uncurry.obj (sub B hB)).obj j).obj q) := fun j q =>
    small_of_injective (α := {x : (flat.obj X).obj (j, q) // (⟨(j, q), x⟩ : El X) ∈ B}) (β := B)
      (f := fun x => ⟨⟨(j, q), x.1⟩, x.2⟩) fun x y h => Subtype.ext (eq_of_heq
        (Sigma.mk.inj_iff.1 (Subtype.ext_iff.1 h)).2)
  obtain ⟨E₀, e, -⟩ := exists_shrink.{0, v} (Functor.uncurry.obj (sub B hB)) hs
  have h₁ : ∀ (m : SegalGamma) {K L : (Fin n → SimplexCategory)ᵒᵖ} (φ : K ⟶ L),
      (Functor.uncurry.obj (sub B hB)).map (X := (m, K)) (Y := (m, L)) ((𝟙 m, φ) : _ × _) =
        ((sub B hB).obj m).map φ := fun m K L φ => by
    simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp]
  have h₂ : ∀ {m m' : SegalGamma} (g : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (Functor.uncurry.obj (sub B hB)).map (X := (m, K)) (Y := (m', K)) ((g, 𝟙 K) : _ × _) =
        ((sub B hB).map g).app K := fun g K => by
    simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id]
  exact ⟨Functor.curry.obj E₀, ⟨NatIso.ofComponents
    (fun m => NatIso.ofComponents (fun K => e.app (m, K)) fun {K L} φ =>
      (e.hom.naturality (X := (m, K)) (Y := (m, L)) ((𝟙 m, φ) : _ × _)).trans
        (congrArg (e.hom.app (m, K) ≫ ·) (h₁ m φ)))
    fun {m m'} g => NatTrans.ext (funext fun K =>
      (e.hom.naturality (X := (m, K)) (Y := (m', K)) ((g, 𝟙 K) : _ × _)).trans
        (congrArg (e.hom.app (m, K) ≫ ·) (h₂ g K)))⟩⟩

section Transfer

variable {C : Diagram.{0} n} {Y : Diagram.{v} n} (e : liftGamma.{v} C ≅ Y)

/-- The simplices of a diagram isomorphic to a lifted one, as simplices in universe zero. -/
def downFamily (m : SegalGamma) : UTrans (Y.obj m) (C.obj m) where
  app K :=
    { app := fun q y => (((e.inv.app m).app K).app q y).down
      naturality := fun g y => congrArg ULift.down
        (NatTrans.naturality_apply ((e.inv.app m).app K) g y) }
  natural φ := fun q y => congrArg ULift.down
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((e.inv.app m).naturality φ) q) y)

theorem commutes_downFamily {m m' : SegalGamma} (g : m ⟶ m') :
    (downFamily e m).Commutes (downFamily e m') (Y.map g) (C.map g) := fun K q y =>
  congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app (e.inv.naturality g) K) q) y)

theorem isBijective_downFamily (m : SegalGamma) : (downFamily e m).IsBijective := fun K q =>
  Function.bijective_iff_has_inverse.2 ⟨fun c => ((e.hom.app m).app K).app q (ULift.up.{v, 0} c),
    fun y => ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (NatTrans.congr_app e.inv_hom_id m) K) q) y,
    fun c => congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app (NatTrans.congr_app e.hom_inv_id m) K) q) (ULift.up.{v, 0} c))⟩

end Transfer

/-- A small set of elements lies in the image of an injective map from a lifted diagram of
universe zero which inherits completeness and duals. -/
theorem exists_pure_descent {X : Diagram.{v} n} (S : Set (El X)) [Small.{0} S] :
    ∃ (C : Diagram.{0} n) (ι : liftGamma.{v} C ⟶ X), IsInjective ι ∧
      S ⊆ Set.range (elMap ι) ∧
      (IsSymmetricMonoidalComplete X → IsSymmetricMonoidalComplete C) ∧
      ((∀ m K, SSet.KanComplex ((X.obj m).obj K)) →
        (IsSymmetricMonoidal X → IsSymmetricMonoidal C) ∧ (HasDuals X → HasDuals C)) := by
  obtain ⟨B, hS, hBs, hB⟩ := exists_small_pure S
  obtain ⟨C, ⟨e⟩⟩ := exists_descent B hB.isClosedSet
  refine ⟨C, e.hom ≫ subι B hB.isClosedSet, fun m K q x y h => ?_, fun x hx => ?_, fun h => ?_,
    fun hK => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := congrArg (((e.inv.app m).app K).app q) (Subtype.ext h :
      ((e.hom.app m).app K).app q x = ((e.hom.app m).app K).app q y)
    have hi : ∀ z, ((e.inv.app m).app K).app q (((e.hom.app m).app K).app q z) = z := fun z =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (NatTrans.congr_app e.hom_inv_id m) K) q) z
    rwa [hi, hi] at this
  · obtain ⟨⟨⟨m, K⟩, q⟩, a⟩ := x
    refine ⟨⟨((m, K), q), ((e.inv.app m).app K).app q ⟨a, hS hx⟩⟩,
      congrArg (Sigma.mk _) ?_⟩
    exact congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app (NatTrans.congr_app e.inv_hom_id m) K) q) ⟨a, hS hx⟩)
  · exact isSymmetricMonoidalComplete_of_families (downFamily e) (commutes_downFamily e)
      (isBijective_downFamily e) (isSymmetricMonoidalComplete_sub hB h)
  · exact isSymmetricMonoidal_of_families (downFamily e) (commutes_downFamily e)
      (isBijective_downFamily e) (fun m K => kanComplex_obj_sub hB (hK m K))
      (isSymmetricMonoidal_sub hB hK h)
  · exact hasDuals_of_families (downFamily e) (commutes_downFamily e)
      (isBijective_downFamily e) (hasDuals_sub hB hK h)

/-- The lift of a map of diagrams. -/
abbrev liftHom {P Q : Diagram.{0} n} (α : P ⟶ Q) : liftGamma.{v} P ⟶ liftGamma Q :=
  Functor.whiskerRight α _

/-- Every map of lifted diagrams is a lift. -/
theorem exists_liftHom_eq {P Q : Diagram.{0} n} (α : liftGamma.{v} P ⟶ liftGamma Q) :
    ∃ α₀ : P ⟶ Q, liftHom α₀ = α := by
  refine ⟨{
    app := fun m =>
      { app := fun K =>
          { app := fun q => ↾fun x => (((α.app m).app K).app q (ULift.up.{v, 0} x)).down
            naturality := fun q q' g => ConcreteCategory.hom_ext _ _ fun x => congrArg ULift.down
              (NatTrans.naturality_apply ((α.app m).app K) g (ULift.up.{v, 0} x)) }
        naturality := fun K L φ => by
          ext q x
          exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
            ((α.app m).naturality φ) q) (ULift.up.{v, 0} x)) }
    naturality := fun m m' g => by
      ext K q x
      exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app (α.naturality g) K) q) (ULift.up.{v, 0} x)) }, rfl⟩

end BraidedDualizability.FFTEngine
