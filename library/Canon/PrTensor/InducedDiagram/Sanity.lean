/-
Tests for diagrams of bimodule functors induced on composites of bimodule categories.
-/
import Canon.Lemmas.PrTensor.BimodZero
import Canon.Lemmas.PrTensor.InducedDiagram
import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.Lemmas.PrTensor.InducedTransformationExistence
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.PrTensor.InducedDiagram
import Canon.PrTensor.InducedFunctor.Sanity

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

namespace BimodCatB

variable {A B C : TensCat k} {M M' : BimodCatB A B} {N N' : BimodCatB B C}
  {Q Q' : BimodCatB A C} {J : Type*} [Category J]

/-- The functors of a diagram induced on composites are induced functors: for every object
`j`, the functor `Φ₃ j` is induced by `Φ₁ j` and `Φ₂ j`. -/
theorem IsInducedDiagram.isInducedFunctor_obj {c : Composite M N Q} {c' : Composite M' N' Q'}
    {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (Q ⟶ Q')}
    (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) (j : J) :
    IsInducedFunctor c c' (Φ₁.obj j) (Φ₂.obj j) (Φ₃.obj j) :=
  h.elim fun e he => ⟨e j, he.1 j⟩

/-- The notion for single functors back: a constant diagram, on a category with an object,
is induced by constant diagrams exactly when its functor is induced by theirs. -/
theorem isInducedDiagram_const_iff (c : Composite M N Q) (c' : Composite M' N' Q')
    (J : Type*) [Category J] [Nonempty J] (F : M ⟶ M') (G : N ⟶ N') (H : Q ⟶ Q') :
    IsInducedDiagram c c' ((Functor.const J).obj F) ((Functor.const J).obj G)
        ((Functor.const J).obj H) ↔
      IsInducedFunctor c c' F G H := by
  refine ⟨fun h => h.isInducedFunctor_obj (Classical.arbitrary J), fun ⟨e, he⟩ =>
    ⟨fun _ => e, fun _ => he, fun {i j} s m n => ?_⟩⟩
  change 𝟙 _ ≫ (e m n).hom =
    (e m n).hom ≫ (c'.functor.functor.map (𝟙 (F.toBimoduleFunctor.toFunctor.obj m))).app _ ≫
      (c'.functor.functor.obj _).map (𝟙 (G.toBimoduleFunctor.toFunctor.obj n))
  simp

/-- Induced diagrams restrict along functors: if `Φ₃` is induced by `Φ₁` and `Φ₂`, then for
every functor `K : J' ⥤ J` the diagram `K ⋙ Φ₃` is induced by `K ⋙ Φ₁` and `K ⋙ Φ₂`. -/
theorem IsInducedDiagram.comp_functor {c : Composite M N Q} {c' : Composite M' N' Q'}
    {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (Q ⟶ Q')}
    (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) {J' : Type*} [Category J'] (K : J' ⥤ J) :
    IsInducedDiagram c c' (K ⋙ Φ₁) (K ⋙ Φ₂) (K ⋙ Φ₃) :=
  h.elim fun e he => ⟨fun j => e (K.obj j), fun j => he.1 (K.obj j), fun s m n =>
    he.2 (K.map s) m n⟩

/-- The induced transformation is determined by the two transformations that induce it: if
two morphisms `s` and `s'` of `J` have the same images under `Φ₁` and under `Φ₂`, they have
the same image under an induced diagram `Φ₃`. -/
theorem IsInducedDiagram.map_eq_of_map_eq {c : Composite M N Q} {c' : Composite M' N' Q'}
    {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (Q ⟶ Q')}
    (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) {i j : J} (s s' : i ⟶ j)
    (h₁ : Φ₁.map s = Φ₁.map s') (h₂ : Φ₂.map s = Φ₂.map s') : Φ₃.map s = Φ₃.map s' := by
  obtain ⟨e, -, he⟩ := h
  refine PrTensorLemmas.bimodCatHom_ext_of_composite c _ _ fun m n => ?_
  have w := he s m n
  have w' := he s' m n
  rw [h₁, h₂] at w
  exact (cancel_mono (e j m n).hom).1 (w.trans w'.symm)

/-- An induced diagram takes to the identity every endomorphism that the two diagrams
inducing it take to identities: the comparison isomorphisms at the source and at the target
of a morphism of `J` are those of one family. -/
theorem IsInducedDiagram.map_eq_id {c : Composite M N Q} {c' : Composite M' N' Q'}
    {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (Q ⟶ Q')}
    (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) {j : J} (s : j ⟶ j) (h₁ : Φ₁.map s = 𝟙 (Φ₁.obj j))
    (h₂ : Φ₂.map s = 𝟙 (Φ₂.obj j)) : Φ₃.map s = 𝟙 (Φ₃.obj j) :=
  (h.map_eq_of_map_eq s (𝟙 j) (h₁.trans (Φ₁.map_id j).symm)
    (h₂.trans (Φ₂.map_id j).symm)).trans (Φ₃.map_id j)

/-- The diagram induced on composites by two diagrams is unique up to natural isomorphism:
two diagrams induced by the same pair are isomorphic functors from `J` to the category of
bimodule functors and bimodule transformations. -/
theorem IsInducedDiagram.nonempty_iso {c : Composite M N Q} {c' : Composite M' N' Q'}
    {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ Φ₃' : J ⥤ (Q ⟶ Q')}
    (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) (h' : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃') :
    Nonempty (Φ₃ ≅ Φ₃') := by
  obtain ⟨e, he, hs⟩ := h
  obtain ⟨e', he', hs'⟩ := h'
  choose η hη using fun j =>
    PrTensorLemmas.exists_bimodCatHom_iso_of_isInducedFunctorIso c c' (he j) (he' j)
  refine ⟨NatIso.ofComponents η fun {i j} s => ?_⟩
  refine PrTensorLemmas.bimodCatHom_ext_of_composite c _ _ fun m n => ?_
  rw [Hom.comp_val_app, Hom.comp_val_app, hη, hη, ← Category.assoc, hs s m n, Category.assoc,
    Category.assoc, Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
  exact (hs' s m n).symm

/-- Existence: every pair of diagrams of bimodule functors induces a diagram on composites.
Its functors are factorizations of `(m, n) ↦ Φ₁ j m ⊠ Φ₂ j n` through the universal balanced
functor of the composite, and its transformations are those with the components
`Φ₁ s m ⊠ Φ₂ s n` at the objects `m ⊠ n`; they compose because a transformation out of a
composite is determined by these components. -/
theorem exists_isInducedDiagram (c : Composite M N Q) (c' : Composite M' N' Q')
    (Φ₁ : J ⥤ (M ⟶ M')) (Φ₂ : J ⥤ (N ⟶ N')) :
    ∃ Φ₃ : J ⥤ (Q ⟶ Q'), IsInducedDiagram c c' Φ₁ Φ₂ Φ₃ := by
  have := Q'.isLocallyPresentable
  choose H e he using fun j =>
    PrTensorLemmas.exists_bimodCatHom_isInducedFunctor c c' (Φ₁.obj j) (Φ₂.obj j)
  have key : ∀ (i j : J) (s : i ⟶ j), ∃ γ : H i ⟶ H j, ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((c.functor.functor.obj m).obj n) ≫ (e j m n).hom =
        (e i m n).hom ≫
          (c'.functor.functor.map ((Φ₁.map s).1.app m)).app
              ((Φ₂.obj i).toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj ((Φ₁.obj j).toBimoduleFunctor.toFunctor.obj m)).map
              ((Φ₂.map s).1.app n) := fun i j s =>
    PrTensorLemmas.exists_hom_of_isInducedFunctorIso c.isRelativeDeligneKellyProduct
      (PrTensorLemmas.isCocontinuousLinear_bimodCatHom (H i))
      (PrTensorLemmas.isCocontinuousLinear_bimodCatHom (H j)) Q.leftAction_bilinear.1
      Q.rightAction_bilinear.1 Q'.leftAction_bilinear.1 Q'.rightAction_bilinear.1
      c'.bimoduleStructure.2 (he i) (he j) (Φ₁.map s) (Φ₂.map s)
  choose γ hγ using key
  have hid : ∀ j : J, γ j j (𝟙 j) = 𝟙 (H j) := fun j => by
    refine PrTensorLemmas.bimodCatHom_ext_of_composite c _ _ fun m n => ?_
    rw [← cancel_mono (e j m n).hom, hγ j j (𝟙 j) m n, Φ₁.map_id, Φ₂.map_id]
    change _ = 𝟙 _ ≫ (e j m n).hom
    rw [Category.id_comp]
    change (e j m n).hom ≫ (c'.functor.functor.map (𝟙 _)).app _ ≫
      (c'.functor.functor.obj _).map (𝟙 _) = (e j m n).hom
    simp
  have hcomp : ∀ (i j l : J) (s : i ⟶ j) (t : j ⟶ l),
      γ i l (s ≫ t) = γ i j s ≫ γ j l t := fun i j l s t => by
    refine PrTensorLemmas.bimodCatHom_ext_of_composite c _ _ fun m n => ?_
    have hnat := (c'.functor.functor.map ((Φ₁.map t).1.app m)).naturality ((Φ₂.map s).1.app n)
    rw [← cancel_mono (e l m n).hom, hγ i l (s ≫ t) m n, Hom.comp_val_app, Category.assoc,
      hγ j l t m n, reassoc_of% (hγ i j s m n), Φ₁.map_comp, Φ₂.map_comp, Hom.comp_val_app,
      Hom.comp_val_app, Functor.map_comp, NatTrans.comp_app, Functor.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hnat]
  let Φ₃ : J ⥤ (Q ⟶ Q') :=
    { obj := H
      map := fun {i j} s => γ i j s
      map_id := hid
      map_comp := fun {i j l} s t => hcomp i j l s t }
  exact ⟨Φ₃, e, he, fun {i j} s m n => hγ i j s m n⟩

/-- A diagram naturally isomorphic to a diagram induced by `Φ₁` and `Φ₂` is induced by `Φ₁`
and `Φ₂`. -/
theorem IsInducedDiagram.of_iso {c : Composite M N Q} {c' : Composite M' N' Q'}
    {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ Φ₃' : J ⥤ (Q ⟶ Q')} (η : Φ₃ ≅ Φ₃')
    (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃' := by
  obtain ⟨e, he, hs⟩ := h
  choose e' he' hee' using fun j =>
    PrTensorLemmas.exists_isInducedFunctorIso_of_iso
      (H := (Φ₃.obj j).toBimoduleFunctor) (H' := (Φ₃'.obj j).toBimoduleFunctor)
      ⟨(η.app j).hom, (η.app j).inv, (η.app j).hom_inv_id, (η.app j).inv_hom_id⟩ (he j)
  refine ⟨e', he', fun {i j} s m n => ?_⟩
  have hn : (Φ₃'.map s).1.app ((c.functor.functor.obj m).obj n) ≫
      (η.inv.app j).1.app ((c.functor.functor.obj m).obj n) =
      (η.inv.app i).1.app ((c.functor.functor.obj m).obj n) ≫
        (Φ₃.map s).1.app ((c.functor.functor.obj m).obj n) :=
    congrArg (fun t : Φ₃'.obj i ⟶ Φ₃.obj j => t.1.app ((c.functor.functor.obj m).obj n))
      (η.inv.naturality s)
  rw [hee', hee']
  change (Φ₃'.map s).1.app ((c.functor.functor.obj m).obj n) ≫
      (η.inv.app j).1.app ((c.functor.functor.obj m).obj n) ≫ (e j m n).hom =
    ((η.inv.app i).1.app ((c.functor.functor.obj m).obj n) ≫ (e i m n).hom) ≫ _
  rw [reassoc_of% hn, hs s m n, Category.assoc]

/-- The diagram induced by `Φ₁` and `Φ₂` exists and is unique up to natural isomorphism:
there is a diagram `Φ₃` such that the diagrams induced by `Φ₁` and `Φ₂` are exactly those
naturally isomorphic to `Φ₃`. The relation is the graph of an operation on isomorphism
classes of diagrams: composition along an object, of 2-morphisms and of 3-morphisms. -/
theorem exists_forall_isInducedDiagram_iff (c : Composite M N Q) (c' : Composite M' N' Q')
    (Φ₁ : J ⥤ (M ⟶ M')) (Φ₂ : J ⥤ (N ⟶ N')) :
    ∃ Φ₃ : J ⥤ (Q ⟶ Q'), ∀ Φ₃' : J ⥤ (Q ⟶ Q'),
      IsInducedDiagram c c' Φ₁ Φ₂ Φ₃' ↔ Nonempty (Φ₃' ≅ Φ₃) :=
  (exists_isInducedDiagram c c' Φ₁ Φ₂).elim fun Φ₃ h =>
    ⟨Φ₃, fun _ => ⟨fun h' => h'.nonempty_iso h, fun ⟨η⟩ => h.of_iso η.symm⟩⟩

/-- The left unit law, for 2-morphisms and 3-morphisms together: on the composites
`A ⊠ M ≃ M` and `A ⊠ M' ≃ M'` given by the left actions, every diagram `Φ` of bimodule
functors `M ⟶ M'` is induced by the constant diagram at the identity functor of `A` and
`Φ` itself; the comparison isomorphisms are the left lineators, and the condition on a
transformation of the diagram is that it commutes with them. -/
theorem isInducedDiagram_ofLeftAction {M M' : BimodCatB A B} (Φ : J ⥤ (M ⟶ M')) :
    IsInducedDiagram (Composite.ofLeftAction M) (Composite.ofLeftAction M')
      ((Functor.const J).obj (𝟙 (regular A))) Φ Φ := by
  refine ⟨fun j a m =>
      (Functor.LeftLinear.μₗIso (Φ.obj j).toBimoduleFunctor.toFunctor a m).symm,
    fun j => TensorCat.isInducedFunctorIso_ofLeftAction _ _ (Φ.obj j).toBimoduleFunctor,
    fun {i j} s a m => ?_⟩
  change (Φ.map s).1.app (a ⊙ₗ m) ≫ δₗ (Φ.obj j).toBimoduleFunctor.toFunctor a m =
    δₗ (Φ.obj i).toBimoduleFunctor.toFunctor a m ≫
      (𝟙 a ⊵ₗ (Φ.obj i).toBimoduleFunctor.toFunctor.obj m) ≫ (a ⊴ₗ (Φ.map s).1.app m)
  rw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  exact ((Φ.map s).2.1 a m).symm

/-- The value of composition with an identity, for 2-morphisms and 3-morphisms together: on
the composites `A ⊠ M ≃ M` and `A ⊠ M' ≃ M'` given by the left actions, the diagrams induced
by the constant diagram at the identity functor of `A` and a diagram `Φ` of bimodule
functors `M ⟶ M'` are the diagrams naturally isomorphic to `Φ`. -/
theorem isInducedDiagram_ofLeftAction_iff {M M' : BimodCatB A B} (Φ Ψ : J ⥤ (M ⟶ M')) :
    IsInducedDiagram (Composite.ofLeftAction M) (Composite.ofLeftAction M')
      ((Functor.const J).obj (𝟙 (regular A))) Φ Ψ ↔ Nonempty (Ψ ≅ Φ) :=
  ⟨fun h => h.nonempty_iso (isInducedDiagram_ofLeftAction Φ),
    fun ⟨η⟩ => (isInducedDiagram_ofLeftAction Φ).of_iso η.symm⟩

/-- Composition along an object is bilinear on scalars: on the composite `A ⊠ M ≃ M` given
by the left action, the scalars `f z` of the identity functor of `A` and the scalars `g z`
of the identity functor of `M` induce the scalars `f z * g z` of the identity functor of
`M`. -/
theorem isInducedDiagram_scalarDiagram (M : BimodCatB A B) {G : Type*} [Monoid G]
    (f g : G →* k) :
    IsInducedDiagram (Composite.ofLeftAction M) (Composite.ofLeftAction M)
      (scalarDiagram (regular A) f) (scalarDiagram M g) (scalarDiagram M (f * g)) := by
  refine ⟨fun _ a m =>
      (Functor.LeftLinear.μₗIso (𝟙 M : M ⟶ M).toBimoduleFunctor.toFunctor a m).symm,
    fun _ => TensorCat.isInducedFunctorIso_ofLeftAction _ _ (𝟙 M : M ⟶ M).toBimoduleFunctor,
    fun z (a : A.carrier) m => ?_⟩
  have hl := ((M.leftAction_bilinear.1 a).2.1).map_smul (𝟙 m) (g z)
  have hr := ((M.leftAction_bilinear.2 m).2.1).map_smul (𝟙 a) (f z)
  change ((f z * g z) • 𝟙 (a ⊙ₗ m)) ≫ 𝟙 (a ⊙ₗ m) =
    𝟙 (a ⊙ₗ m) ≫ ((f z • 𝟙 a) ⊵ₗ m) ≫ (a ⊴ₗ (g z • 𝟙 m))
  have hl' : a ⊴ₗ (g z • 𝟙 m) = g z • 𝟙 (a ⊙ₗ m) :=
    hl.trans (congrArg (g z • ·) (MonoidalLeftAction.actionHomRight_id a m))
  have hr' : (f z • 𝟙 a) ⊵ₗ m = f z • 𝟙 (a ⊙ₗ m) :=
    hr.trans (congrArg (f z • ·) (MonoidalLeftAction.id_actionHomLeft a m))
  rw [hl', hr', Category.comp_id, Category.id_comp, Linear.smul_comp, Linear.comp_smul,
    Category.comp_id, smul_smul, mul_comm]

/-- The value on scalars: a diagram of scalars `h z` induced on the composite `A ⊠ M ≃ M`
by the scalars `f z` on `A` and the scalars `g z` on `M` has `h z = f z * g z`, as soon as
some object `a ⊙ₗ m` of `M` is not a zero object. -/
theorem IsInducedDiagram.eq_mul_of_scalarDiagram {M : BimodCatB A B} {G : Type*} [Monoid G]
    {f g h : G →* k}
    (H : IsInducedDiagram (Composite.ofLeftAction M) (Composite.ofLeftAction M)
      (scalarDiagram (regular A) f) (scalarDiagram M g) (scalarDiagram M h))
    (a : A.carrier) (m : M.carrier) (h0 : ¬ Limits.IsZero (a ⊙ₗ m)) : h = f * g := by
  obtain ⟨e, -, he⟩ := H
  ext z
  have hl := ((M.leftAction_bilinear.1 a).2.1).map_smul (𝟙 m) (g z)
  have hr := ((M.leftAction_bilinear.2 m).2.1).map_smul (𝟙 a) (f z)
  have hl' : a ⊴ₗ (g z • 𝟙 m) = g z • 𝟙 (a ⊙ₗ m) :=
    hl.trans (congrArg (g z • ·) (MonoidalLeftAction.actionHomRight_id a m))
  have hr' : (f z • 𝟙 a) ⊵ₗ m = f z • 𝟙 (a ⊙ₗ m) :=
    hr.trans (congrArg (f z • ·) (MonoidalLeftAction.id_actionHomLeft a m))
  let e' : a ⊙ₗ m ≅ a ⊙ₗ m := e PUnit.unit a m
  have w : (h z • 𝟙 (a ⊙ₗ m)) ≫ e'.hom =
      e'.hom ≫ ((f z • 𝟙 a) ⊵ₗ m) ≫ (a ⊴ₗ (g z • 𝟙 m)) := he z a m
  rw [hl', hr', Linear.smul_comp, Category.id_comp, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Linear.comp_smul, Category.comp_id, smul_smul] at w
  by_contra hne
  have hz : (h z - f z * g z) • e'.hom = 0 := by
    rw [sub_smul, w, mul_comm, sub_self]
  rcases smul_eq_zero.1 hz with h1 | h1
  · exact hne (sub_eq_zero.1 h1)
  · refine h0 ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
    rw [← e'.hom_inv_id, h1, Limits.zero_comp]

/-- The value on scalars for vector spaces: on the composite `Vect ⊠ Vect ≃ Vect`, the
scalars `h z` are induced by the scalars `f z` and `g z` exactly when `h z = f z * g z`. So
the composite along the object of the 3-morphisms `z` and `z'` is the 3-morphism
`z * z'`. -/
theorem isInducedDiagram_scalarDiagram_vect_iff {G : Type*} [Monoid G] (f g h : G →* k) :
    IsInducedDiagram (Composite.ofLeftAction (regular (BrTensCat.vect k).toTensCat))
        (Composite.ofLeftAction (regular (BrTensCat.vect k).toTensCat))
        (scalarDiagram (regular (BrTensCat.vect k).toTensCat) f)
        (scalarDiagram (regular (BrTensCat.vect k).toTensCat) g)
        (scalarDiagram (regular (BrTensCat.vect k).toTensCat) h) ↔
      h = f * g :=
  ⟨fun H => H.eq_mul_of_scalarDiagram (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) fun hz =>
      PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
        (hz.of_iso (λ_ (𝟙_ (ModuleCat.{u} k))).symm),
    fun H => H ▸ isInducedDiagram_scalarDiagram _ f g⟩

/-- The transformations of an induced diagram are induced, not only its functors: on the
composite `Vect ⊠ Vect ≃ Vect`, the diagram of all scalars of the identity functor is not
induced by the constant diagrams at the identity functors, although each of its functors,
the identity, is induced by the identity functors. -/
theorem not_isInducedDiagram_const_scalarDiagram_vect :
    ¬ IsInducedDiagram (Composite.ofLeftAction (regular (BrTensCat.vect k).toTensCat))
      (Composite.ofLeftAction (regular (BrTensCat.vect k).toTensCat))
      ((Functor.const (SingleObj k)).obj (𝟙 (regular (BrTensCat.vect k).toTensCat)))
      ((Functor.const (SingleObj k)).obj (𝟙 (regular (BrTensCat.vect k).toTensCat)))
      (scalarDiagram (regular (BrTensCat.vect k).toTensCat) (MonoidHom.id k)) := fun H =>
  zero_ne_one (scalar_injective_vect
    ((H.map_eq_id (j := PUnit.unit) (0 : k) rfl rfl).trans (scalar_one _).symm))

/-- One family of comparison isomorphisms serves the whole diagram: on the composite
`Vect ⊠ Vect ≃ Vect`, the diagram of the invertible scalars of the identity functor is not
induced by the constant diagrams at the identity functors as soon as some invertible scalar
is not `1`, although for each invertible scalar there are isomorphisms that exhibit the
identity functor as induced, at the source and at the target, and carry the scalar to the
identity transformation. -/
theorem not_isInducedDiagram_const_scalarDiagram_units_vect {z : kˣ} (hz : z ≠ 1) :
    ¬ IsInducedDiagram (Composite.ofLeftAction (regular (BrTensCat.vect k).toTensCat))
      (Composite.ofLeftAction (regular (BrTensCat.vect k).toTensCat))
      ((Functor.const (SingleObj kˣ)).obj (𝟙 (regular (BrTensCat.vect k).toTensCat)))
      ((Functor.const (SingleObj kˣ)).obj (𝟙 (regular (BrTensCat.vect k).toTensCat)))
      (scalarDiagram (regular (BrTensCat.vect k).toTensCat) (Units.coeHom k)) := fun H =>
  hz (Units.ext (scalar_injective_vect
    ((H.map_eq_id (j := PUnit.unit) z rfl rfl).trans (scalar_one _).symm)))

/-- The zero functor is not induced: on the composite `Vect ⊠ Vect ≃ Vect`, no diagram at
the zero functor is induced by the constant diagrams at the identity functors. -/
theorem not_isInducedDiagram_const_zeroBimodHom_vect (k : Type u) [Field k] (J : Type*)
    [Category J] [Nonempty J] :
    ¬ IsInducedDiagram (Composite.ofLeftAction (regular (BrTensCat.vect k).toTensCat))
      (Composite.ofLeftAction (regular (BrTensCat.vect k).toTensCat))
      ((Functor.const J).obj (𝟙 (regular (BrTensCat.vect k).toTensCat)))
      ((Functor.const J).obj (𝟙 (regular (BrTensCat.vect k).toTensCat)))
      ((Functor.const J).obj (PrTensorLemmas.zeroBimodHom _ _)) := fun ⟨e, _⟩ =>
  PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
    (((PrTensorLemmas.isZero_bimodZeroObject _).of_iso
      (e (Classical.arbitrary J) (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))).symm).of_iso
        (λ_ (𝟙_ (ModuleCat.{u} k))).symm)

/-- The functors of an induced diagram carry the induced lineators: for a commutative group
`G` and `g ≠ 1`, no diagram at the identity functor of the representations of `G` with the
left lineator twisted by the action of `g` is induced by the constant diagrams at the
identity functors, although the identity isomorphisms compare its functor with theirs,
naturally. -/
theorem not_isInducedDiagram_const_repVectTwistedIdHom (J : Type*) [Category J] [Nonempty J]
    {G : Type} [CommGroup G] {g : G} (hg : g ≠ 1) :
    ¬ IsInducedDiagram
      (Composite.ofLeftAction (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (Composite.ofLeftAction (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      ((Functor.const J).obj (𝟙 (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat)))
      ((Functor.const J).obj (𝟙 (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat)))
      ((Functor.const J).obj (PrTensorLemmas.repVectTwistedIdHom k g).toHom) := fun h =>
  not_isInducedFunctor_repVectTwistedIdHom hg ((isInducedDiagram_const_iff _ _ J _ _ _).1 h)

end BimodCatB

end PrTensor
