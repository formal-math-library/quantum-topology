/-
Tests for the bimodule transformation induced on composites of bimodule categories.
-/
import Canon.Lemmas.PrTensor.InducedDiagram
import Canon.Lemmas.PrTensor.InducedTransformationExistence
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.PrTensor.InducedDiagram
import Canon.PrTensor.InducedFunctor.Sanity
import Canon.Published3.PrTensor.InducedTransformation

namespace Published3.InducedTransformationSanity

open CategoryTheory MonoidalCategory PrTensor PrTensor.BimodCatB

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B C : TensCat k} {M M' : BimodCatB A B} {N N' : BimodCatB B C}
  {Q Q' : BimodCatB A C} {c : Composite M N Q} {c' : Composite M' N' Q'}
  {F F' F'' : M ⟶ M'} {G G' G'' : N ⟶ N'} {H H' H'' : Q ⟶ Q'}

/-- The source of an induced transformation is an induced functor. -/
theorem isInducedFunctor_source {e : CompositeComparison c c' F G H}
    {e' : CompositeComparison c c' F' G' H'} {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    (h : IsInducedTransformation c c' e e' α β γ) : IsInducedFunctor c c' F G H :=
  ⟨e, h.1⟩

/-- The target of an induced transformation is an induced functor. -/
theorem isInducedFunctor_target {e : CompositeComparison c c' F G H}
    {e' : CompositeComparison c c' F' G' H'} {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    (h : IsInducedTransformation c c' e e' α β γ) : IsInducedFunctor c c' F' G' H' :=
  ⟨e', h.2.1⟩

/-- Between induced functors, two transformations induce exactly one transformation. -/
theorem existsUnique {e : CompositeComparison c c' F G H}
    {e' : CompositeComparison c c' F' G' H'}
    (he : TensorCat.IsInducedFunctorIso c.functor c'.functor F.toBimoduleFunctor
      G.toBimoduleFunctor H.toBimoduleFunctor e)
    (he' : TensorCat.IsInducedFunctorIso c.functor c'.functor F'.toBimoduleFunctor
      G'.toBimoduleFunctor H'.toBimoduleFunctor e') (α : F ⟶ F') (β : G ⟶ G') :
    ∃! γ : H ⟶ H', IsInducedTransformation c c' e e' α β γ := by
  have := Q'.isLocallyPresentable
  obtain ⟨γ, hγ⟩ := PrTensorLemmas.exists_hom_of_isInducedFunctorIso
    c.isRelativeDeligneKellyProduct (PrTensorLemmas.isCocontinuousLinear_bimodCatHom H)
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom H') Q.leftAction_bilinear.1
    Q.rightAction_bilinear.1 Q'.leftAction_bilinear.1 Q'.rightAction_bilinear.1
    c'.bimoduleStructure.2 he he' α β
  refine ⟨γ, ⟨he, he', hγ⟩, fun γ' h => ?_⟩
  refine PrTensorLemmas.bimodCatHom_ext_of_composite c _ _ fun m n => ?_
  exact (cancel_mono (e' m n).hom).1 ((h.2.2 m n).trans (hγ m n).symm)

/-- The identity transformations induce the identity transformation. -/
theorem id {e : CompositeComparison c c' F G H}
    (he : TensorCat.IsInducedFunctorIso c.functor c'.functor F.toBimoduleFunctor
      G.toBimoduleFunctor H.toBimoduleFunctor e) :
    IsInducedTransformation c c' e e (𝟙 F) (𝟙 G) (𝟙 H) := by
  refine ⟨he, he, fun m n => ?_⟩
  change 𝟙 _ ≫ (e m n).hom =
    (e m n).hom ≫ (c'.functor.functor.map (𝟙 (F.toBimoduleFunctor.toFunctor.obj m))).app _ ≫
      (c'.functor.functor.obj _).map (𝟙 (G.toBimoduleFunctor.toFunctor.obj n))
  simp

/-- The interchange law: composites of transformations induce the composite of the induced
transformations. -/
theorem comp {e : CompositeComparison c c' F G H} {e' : CompositeComparison c c' F' G' H'}
    {e'' : CompositeComparison c c' F'' G'' H''} {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    {α' : F' ⟶ F''} {β' : G' ⟶ G''} {γ' : H' ⟶ H''}
    (h : IsInducedTransformation c c' e e' α β γ)
    (h' : IsInducedTransformation c c' e' e'' α' β' γ') :
    IsInducedTransformation c c' e e'' (α ≫ α') (β ≫ β') (γ ≫ γ') := by
  refine ⟨h.1, h'.2.1, fun m n => ?_⟩
  have hnat := (c'.functor.functor.map (α'.1.app m)).naturality (β.1.app n)
  rw [Hom.comp_val_app, Hom.comp_val_app, Hom.comp_val_app, Category.assoc, h'.2.2 m n,
    reassoc_of% (h.2.2 m n), Functor.map_comp, NatTrans.comp_app, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hnat]

/-- A diagram of bimodule functors is induced on composites exactly when, for one family of
comparison isomorphisms, all its transformations are induced. -/
theorem isInducedDiagram_iff {J : Type*} [Category J] (Φ₁ : J ⥤ (M ⟶ M')) (Φ₂ : J ⥤ (N ⟶ N'))
    (Φ₃ : J ⥤ (Q ⟶ Q')) :
    IsInducedDiagram c c' Φ₁ Φ₂ Φ₃ ↔
      ∃ e : ∀ j : J, CompositeComparison c c' (Φ₁.obj j) (Φ₂.obj j) (Φ₃.obj j),
        ∀ {i j : J} (s : i ⟶ j),
          IsInducedTransformation c c' (e i) (e j) (Φ₁.map s) (Φ₂.map s) (Φ₃.map s) :=
  ⟨fun ⟨e, he, hs⟩ => ⟨e, fun {i j} s => ⟨he i, he j, hs s⟩⟩,
    fun ⟨e, h⟩ => ⟨e, fun j => (h (𝟙 j)).1, fun {_ _} s => (h s).2.2⟩⟩

/-- The isomorphisms that exhibit the identity functor of `M` as induced by the identity functors
of the tensor category `A` and of `M`, on the composite `A ⊠ M ≃ M` given by the left action. -/
def leftComparison (M : BimodCatB A B) :
    CompositeComparison (Composite.ofLeftAction M) (Composite.ofLeftAction M) (𝟙 (regular A))
      (𝟙 M) (𝟙 M) := fun a m =>
  (Functor.LeftLinear.μₗIso (𝟙 M : M ⟶ M).toBimoduleFunctor.toFunctor a m).symm

/-- On the composite `A ⊠ M ≃ M` the scalars `x` of `A` and `y` of `M` induce the scalar
`x * y`. -/
theorem scalar (M : BimodCatB A B) (x y : k) :
    IsInducedTransformation (Composite.ofLeftAction M) (Composite.ofLeftAction M)
      (leftComparison M) (leftComparison M) (BimodCatB.scalar (regular A) x)
      (BimodCatB.scalar M y) (BimodCatB.scalar M (x * y)) := by
  refine ⟨TensorCat.isInducedFunctorIso_ofLeftAction _ _ (𝟙 M : M ⟶ M).toBimoduleFunctor,
    TensorCat.isInducedFunctorIso_ofLeftAction _ _ (𝟙 M : M ⟶ M).toBimoduleFunctor,
    fun (a : A.carrier) m => ?_⟩
  have hl := ((M.leftAction_bilinear.1 a).2.1).map_smul (𝟙 m) y
  have hr := ((M.leftAction_bilinear.2 m).2.1).map_smul (𝟙 a) x
  change ((x * y) • 𝟙 (a ⊙ₗ m)) ≫ 𝟙 (a ⊙ₗ m) =
    𝟙 (a ⊙ₗ m) ≫ ((x • 𝟙 a) ⊵ₗ m) ≫ (a ⊴ₗ (y • 𝟙 m))
  have hl' : a ⊴ₗ (y • 𝟙 m) = y • 𝟙 (a ⊙ₗ m) :=
    hl.trans (congrArg (y • ·) (MonoidalLeftAction.actionHomRight_id a m))
  have hr' : (x • 𝟙 a) ⊵ₗ m = x • 𝟙 (a ⊙ₗ m) :=
    hr.trans (congrArg (x • ·) (MonoidalLeftAction.id_actionHomLeft a m))
  rw [hl', hr', Category.comp_id, Category.id_comp, Linear.smul_comp, Linear.comp_smul,
    Category.comp_id, smul_smul, mul_comm]

/-- On the composite `Vect ⊠ Vect ≃ Vect` of vector spaces the scalars `x` and `y` induce the
scalar `z` exactly when `z = x * y`. -/
theorem scalar_vect_iff (x y z : k) :
    IsInducedTransformation (Composite.ofLeftAction (regular (BrTensCat.vect k).toTensCat))
        (Composite.ofLeftAction (regular (BrTensCat.vect k).toTensCat)) (leftComparison _)
        (leftComparison _) (BimodCatB.scalar (regular (BrTensCat.vect k).toTensCat) x)
        (BimodCatB.scalar (regular (BrTensCat.vect k).toTensCat) y)
        (BimodCatB.scalar (regular (BrTensCat.vect k).toTensCat) z) ↔
      z = x * y := by
  have h := scalar (regular (BrTensCat.vect k).toTensCat) x y
  refine ⟨fun h' => BimodCatB.scalar_injective_vect ?_, fun hz => hz ▸ h⟩
  exact (existsUnique h.1 h.2.1 _ _).unique h' h

/-- The comparison isomorphisms carry the lineators. For a commutative group `G` and `g ≠ 1`, let
`T` be the identity functor of the representations of `G` with its left lineator twisted by the
action of `g`. No isomorphisms make the identity transformation of `T` induced by identity
transformations of identity functors. -/
theorem not_isInducedTransformation_twisted {G : Type} [CommGroup G] {g : G} (hg : g ≠ 1)
    (e : CompositeComparison
      (Composite.ofLeftAction (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (Composite.ofLeftAction (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat)) (𝟙 _)
      (𝟙 _) (PrTensorLemmas.repVectTwistedIdHom k g).toHom) :
    ¬ IsInducedTransformation _ _ e e (𝟙 _) (𝟙 _) (𝟙 _) := fun h =>
  not_isInducedFunctor_repVectTwistedIdHom hg (isInducedFunctor_source h)

end Published3.InducedTransformationSanity
