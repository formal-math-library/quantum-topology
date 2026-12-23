/-
Tests for diagrams of centered bimodule functors induced on horizontal composites of centered
bimodule categories.
-/
import Canon.Lemmas.PrTensor.HCompositeScalar
import Canon.PrTensor.HComposite.Sanity
import Canon.PrTensor.HInducedDiagram

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

namespace CenteredBimod

section HInducedDiagram

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂} {C₂ D₂ : CentralAlg A₂ A₃}
  {CC DD : CentralAlg A₁ A₃} {M M' : CenteredBimod C₁ D₁} {N N' : CenteredBimod C₂ D₂}
  {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
  {Q Q' : CenteredBimod CC DD} {J : Type*} [Category J]

/-- The functors of a diagram induced on horizontal composites are induced functors: for
every object `j`, the functor `Φ₃ j` is induced by `Φ₁ j` and `Φ₂ j`. -/
theorem IsHInducedDiagram.isHInducedFunctor_obj {c : HComposite M N cC cD Q}
    {c' : HComposite M' N' cC cD Q'} {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')}
    {Φ₃ : J ⥤ (Q ⟶ Q')} (h : IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃) (j : J) :
    IsHInducedFunctor c c' (Φ₁.obj j) (Φ₂.obj j) (Φ₃.obj j) :=
  h.elim fun e he => ⟨e j, he.1 j, he.2.1 j, he.2.2.1 j, he.2.2.2.1 j⟩

/-- The notion for single functors back: a constant diagram, on a category with an object,
is induced by constant diagrams exactly when its functor is induced by theirs. -/
theorem isHInducedDiagram_const_iff (c : HComposite M N cC cD Q)
    (c' : HComposite M' N' cC cD Q') (J : Type*) [Category J] [Nonempty J] (F : M ⟶ M')
    (G : N ⟶ N') (H : Q ⟶ Q') :
    IsHInducedDiagram c c' ((Functor.const J).obj F) ((Functor.const J).obj G)
        ((Functor.const J).obj H) ↔
      IsHInducedFunctor c c' F G H := by
  refine ⟨fun h => h.isHInducedFunctor_obj (Classical.arbitrary J), fun ⟨e, h₁, h₂, h₃, h₄⟩ =>
    ⟨fun _ => e, fun _ => h₁, fun _ => h₂, fun _ => h₃, fun _ => h₄, fun {i j} s m n => ?_⟩⟩
  change 𝟙 _ ≫ (e m n).hom =
    (e m n).hom ≫
      (c'.functor.functor.map (𝟙 (F.toHom.toBimoduleFunctor.toFunctor.obj m))).app _ ≫
        (c'.functor.functor.obj _).map (𝟙 (G.toHom.toBimoduleFunctor.toFunctor.obj n))
  simp

/-- Induced diagrams restrict along functors: if `Φ₃` is induced by `Φ₁` and `Φ₂`, then for
every functor `K : J' ⥤ J` the diagram `K ⋙ Φ₃` is induced by `K ⋙ Φ₁` and `K ⋙ Φ₂`. -/
theorem IsHInducedDiagram.comp_functor {c : HComposite M N cC cD Q}
    {c' : HComposite M' N' cC cD Q'} {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')}
    {Φ₃ : J ⥤ (Q ⟶ Q')} (h : IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃) {J' : Type*} [Category J']
    (K : J' ⥤ J) : IsHInducedDiagram c c' (K ⋙ Φ₁) (K ⋙ Φ₂) (K ⋙ Φ₃) :=
  h.elim fun e he => ⟨fun j => e (K.obj j), fun j => he.1 (K.obj j), fun j => he.2.1 (K.obj j),
    fun j => he.2.2.1 (K.obj j), fun j => he.2.2.2.1 (K.obj j), fun s m n =>
      he.2.2.2.2 (K.map s) m n⟩

/-- Two bimodule transformations between centered bimodule functors out of a horizontal
composite are equal as soon as they have the same components at the objects `m ⊠ n`. -/
theorem hom_ext_of_hcomposite (c : HComposite M N cC cD Q) {H H' : Q ⟶ Q'} (θ θ' : H ⟶ H')
    (hθ : ∀ (m : M.carrier) (n : N.carrier),
      θ.1.app ((c.functor.functor.obj m).obj n) = θ'.1.app ((c.functor.functor.obj m).obj n)) :
    θ = θ' := by
  have := Q'.toBimodCatB.isLocallyPresentable
  exact TensorCat.BimoduleFunctor.hom_ext
    (c.natTrans_ext (Hom.isCocontinuousLinear_toFunctor H)
      (Hom.isCocontinuousLinear_toFunctor H') θ.1 θ'.1 hθ)

/-- The induced transformation is determined by the two transformations that induce it: if
two morphisms `s` and `s'` of `J` have the same images under `Φ₁` and under `Φ₂`, they have
the same image under an induced diagram `Φ₃`. -/
theorem IsHInducedDiagram.map_eq_of_map_eq {c : HComposite M N cC cD Q}
    {c' : HComposite M' N' cC cD Q'} {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')}
    {Φ₃ : J ⥤ (Q ⟶ Q')} (h : IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃) {i j : J} (s s' : i ⟶ j)
    (h₁ : Φ₁.map s = Φ₁.map s') (h₂ : Φ₂.map s = Φ₂.map s') : Φ₃.map s = Φ₃.map s' := by
  obtain ⟨e, -, -, -, -, he⟩ := h
  refine hom_ext_of_hcomposite c _ _ fun m n => ?_
  have w := he s m n
  have w' := he s' m n
  rw [h₁, h₂] at w
  exact (cancel_mono (e j m n).hom).1 (w.trans w'.symm)

/-- An induced diagram takes to the identity every endomorphism that the two diagrams
inducing it take to identities: the comparison isomorphisms at the source and at the target
of a morphism of `J` are those of one family. -/
theorem IsHInducedDiagram.map_eq_id {c : HComposite M N cC cD Q}
    {c' : HComposite M' N' cC cD Q'} {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')}
    {Φ₃ : J ⥤ (Q ⟶ Q')} (h : IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃) {j : J} (s : j ⟶ j)
    (h₁ : Φ₁.map s = 𝟙 (Φ₁.obj j)) (h₂ : Φ₂.map s = 𝟙 (Φ₂.obj j)) :
    Φ₃.map s = 𝟙 (Φ₃.obj j) :=
  (h.map_eq_of_map_eq s (𝟙 j) (h₁.trans (Φ₁.map_id j).symm)
    (h₂.trans (Φ₂.map_id j).symm)).trans (Φ₃.map_id j)

/-- Two centered bimodule functors that isomorphisms `e` and `e'` compare with the same
functor `(m, n) ↦ F m ⊠ G n`, naturally and compatibly with the balancings, have isomorphic
underlying functors, by an isomorphism with the components `e m n` followed by the inverse
of `e' m n` at the objects `m ⊠ n`. -/
theorem exists_iso_of_comparison {c : HComposite M N cC cD Q} {c' : HComposite M' N' cC cD Q'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H H' : Q ⟶ Q'}
    (e : ∀ (m : M.carrier) (n : N.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).obj
          (G.toHom.toBimoduleFunctor.toFunctor.obj n))
    (e' : ∀ (m : M.carrier) (n : N.carrier),
      H'.toHom.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).obj
          (G.toHom.toBimoduleFunctor.toFunctor.obj n))
    (he : ∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      H.toHom.toBimoduleFunctor.toFunctor.map
            ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
          (e m' n').hom =
        (e m n).hom ≫
          (c'.functor.functor.map (F.toHom.toBimoduleFunctor.toFunctor.map f)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m')).map
              (G.toHom.toBimoduleFunctor.toFunctor.map g))
    (hb : ∀ (m : M.carrier) (a : A₂.carrier) (n : N.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.map (c.functor.balancing m a n).hom ≫
          (e m (a ⊙ₗ n)).hom ≫
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
              (δₗ G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n) =
        (e (m ⊙ᵣ a) n).hom ≫
          (c'.functor.functor.map
              (δᵣ F.toHom.toBimoduleFunctor.toFunctor m (D₁.right.obj a).1)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.balancing (F.toHom.toBimoduleFunctor.toFunctor.obj m) a
              (G.toHom.toBimoduleFunctor.toFunctor.obj n)).hom)
    (he' : ∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      H'.toHom.toBimoduleFunctor.toFunctor.map
            ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
          (e' m' n').hom =
        (e' m n).hom ≫
          (c'.functor.functor.map (F.toHom.toBimoduleFunctor.toFunctor.map f)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m')).map
              (G.toHom.toBimoduleFunctor.toFunctor.map g))
    (hb' : ∀ (m : M.carrier) (a : A₂.carrier) (n : N.carrier),
      H'.toHom.toBimoduleFunctor.toFunctor.map (c.functor.balancing m a n).hom ≫
          (e' m (a ⊙ₗ n)).hom ≫
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
              (δₗ G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n) =
        (e' (m ⊙ᵣ a) n).hom ≫
          (c'.functor.functor.map
              (δᵣ F.toHom.toBimoduleFunctor.toFunctor m (D₁.right.obj a).1)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.balancing (F.toHom.toBimoduleFunctor.toFunctor.obj m) a
              (G.toHom.toBimoduleFunctor.toFunctor.obj n)).hom) :
    ∃ η : H.toHom.toBimoduleFunctor.toFunctor ≅ H'.toHom.toBimoduleFunctor.toFunctor,
      ∀ (m : M.carrier) (n : N.carrier),
        η.hom.app ((c.functor.functor.obj m).obj n) = (e m n).hom ≫ (e' m n).inv := by
  have := Q'.toBimodCatB.isLocallyPresentable
  have hH := Hom.isCocontinuousLinear_toFunctor H
  have hH' := Hom.isCocontinuousLinear_toFunctor H'
  have h₁ : ∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n'),
      H.toHom.toBimoduleFunctor.toFunctor.map ((c.functor.functor.obj m).map g) ≫
          (e m n' ≪≫ (e' m n').symm).hom =
        (e m n ≪≫ (e' m n).symm).hom ≫
          H'.toHom.toBimoduleFunctor.toFunctor.map ((c.functor.functor.obj m).map g) := by
    intro m n n' g
    have hid : (c.functor.functor.map (𝟙 m)).app n ≫ (c.functor.functor.obj m).map g =
        (c.functor.functor.obj m).map g := by simp
    have w := he (𝟙 m) g
    have w' := he' (𝟙 m) g
    rw [hid] at w w'
    exact PrTensorLemmas.comp_trans_symm_hom_eq _ _ _ _ _ _ _ w w'
  have h₂ : ∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.map ((c.functor.functor.map f).app n) ≫
          (e m' n ≪≫ (e' m' n).symm).hom =
        (e m n ≪≫ (e' m n).symm).hom ≫
          H'.toHom.toBimoduleFunctor.toFunctor.map ((c.functor.functor.map f).app n) := by
    intro m m' f n
    have hid : (c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map (𝟙 n) =
        (c.functor.functor.map f).app n := by simp
    have w := he f (𝟙 n)
    have w' := he' f (𝟙 n)
    rw [hid] at w w'
    exact PrTensorLemmas.comp_trans_symm_hom_eq _ _ _ _ _ _ _ w w'
  have h₃ : ∀ (m : M.carrier) (a : A₂.carrier) (n : N.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.map (c.functor.balancing m a n).hom ≫
          (e m (a ⊙ₗ n) ≪≫ (e' m (a ⊙ₗ n)).symm).hom =
        (e (m ⊙ᵣ a) n ≪≫ (e' (m ⊙ᵣ a) n).symm).hom ≫
          H'.toHom.toBimoduleFunctor.toFunctor.map (c.functor.balancing m a n).hom := by
    intro m a n
    exact PrTensorLemmas.comp_trans_symm_hom_eq_of_comp _ _ _ _ _ _
      ((c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
        (δₗ G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n))
      ((c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
        (μₗ G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n)) _
      (((c'.functor.functor.obj _).map_comp _ _).symm.trans
        ((congrArg (c'.functor.functor.obj _).map (Functor.LeftLinear.δₗ_comp_μₗ
          G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n)).trans
          ((c'.functor.functor.obj _).map_id _)))
      (hb m a n) (hb' m a n)
  obtain ⟨E, hE⟩ : ∃ E : c.functor.postcomp _ hH.isRightExactLinear ≅
      c.functor.postcomp _ hH'.isRightExactLinear,
      ∀ (m : M.carrier) (n : N.carrier),
        (E.hom.natTrans.app m).app n = (e m n).hom ≫ (e' m n).inv :=
    ⟨TensorCat.BalancedFunctor.isoMk
      (NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => e m n ≪≫ (e' m n).symm)
        (fun g => h₁ m g)) (fun f => by ext n; exact h₂ f n)) h₃, fun _ _ => rfl⟩
  obtain ⟨θ, hθ, -⟩ := c.isRelativeDeligneKellyProduct.existsUnique_natTrans hH hH' E.hom
  obtain ⟨θ', hθ', -⟩ := c.isRelativeDeligneKellyProduct.existsUnique_natTrans hH' hH E.inv
  refine ⟨⟨θ, θ', ?_, ?_⟩, fun m n => (hθ m n).trans (hE m n)⟩
  · refine c.natTrans_ext hH hH _ _ fun m n => ?_
    rw [NatTrans.comp_app, hθ, hθ']
    exact congrArg (fun t : c.functor.postcomp _ hH.isRightExactLinear ⟶ _ =>
      (t.natTrans.app m).app n) E.hom_inv_id
  · refine c.natTrans_ext hH' hH' _ _ fun m n => ?_
    rw [NatTrans.comp_app, hθ, hθ']
    exact congrArg (fun t : c.functor.postcomp _ hH'.isRightExactLinear ⟶ _ =>
      (t.natTrans.app m).app n) E.inv_hom_id

/-- The diagram induced on horizontal composites by two diagrams is unique up to natural
isomorphism of the underlying functors: for two diagrams `Φ₃` and `Φ₃'` induced by the same
pair there are isomorphisms of the underlying functors of `Φ₃ j` and `Φ₃' j`, for the
objects `j` of `J`, that carry the transformations of `Φ₃` to those of `Φ₃'`. -/
theorem IsHInducedDiagram.exists_iso {c : HComposite M N cC cD Q}
    {c' : HComposite M' N' cC cD Q'} {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')}
    {Φ₃ Φ₃' : J ⥤ (Q ⟶ Q')} (h : IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃)
    (h' : IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃') :
    ∃ η : ∀ j : J, (Φ₃.obj j).toHom.toBimoduleFunctor.toFunctor ≅
        (Φ₃'.obj j).toHom.toBimoduleFunctor.toFunctor,
      ∀ {i j : J} (s : i ⟶ j), (Φ₃.map s).1 ≫ (η j).hom = (η i).hom ≫ (Φ₃'.map s).1 := by
  obtain ⟨e, he, hb, -, -, hs⟩ := h
  obtain ⟨e', he', hb', -, -, hs'⟩ := h'
  have := Q'.toBimodCatB.isLocallyPresentable
  choose η hη using fun j => exists_iso_of_comparison (e j) (e' j) (he j) (hb j) (he' j) (hb' j)
  refine ⟨η, fun {i j} s => ?_⟩
  refine c.natTrans_ext (Hom.isCocontinuousLinear_toFunctor _)
    (Hom.isCocontinuousLinear_toFunctor _) _ _ fun m n => ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, hη, hη, ← Category.assoc, hs s m n, Category.assoc,
    Category.assoc, Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
  exact (hs' s m n).symm

/-- The composite of identity centered bimodules used in the examples is the one of the
tests of horizontal composites. -/
theorem hcompositeRegular_eq {C₁ : CentralAlg A₁ A₂} {C₂ : CentralAlg A₂ A₃}
    {CC : CentralAlg A₁ A₃} (cC : CentralAlg.Composite C₁ C₂ CC) :
    PrTensorLemmas.hcompositeRegular cC = HComposite.regular cC :=
  rfl

/-- Composition along an object is bilinear on scalars: on every horizontal composite, the
scalars `f z` of the identity functor of `M` and the scalars `g z` of the identity functor
of `N` induce the scalars `f z * g z` of the identity functor of the composite. -/
theorem isHInducedDiagram_scalarDiagram (c : HComposite M N cC cD Q) {G : Type*} [Monoid G]
    (f g : G →* k) :
    IsHInducedDiagram c c (scalarDiagram M f) (scalarDiagram N g) (scalarDiagram Q (f * g)) := by
  refine ⟨fun _ m n => Iso.refl _, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ m m' n n' f g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro _ m a n
    change (c.functor.balancing m a n).hom ≫ 𝟙 _ ≫ (c.functor.functor.obj m).map (𝟙 _) =
      𝟙 _ ≫ (c.functor.functor.map (𝟙 _)).app n ≫ (c.functor.balancing m a n).hom
    simp
  · intro _ c₁ c₂ m n
    change (c.leftIso c₁ c₂ m n).hom ≫ 𝟙 _ ≫ ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ 𝟙 _) =
      𝟙 _ ≫ (c.functor.functor.map (𝟙 _)).app (c₂ ⊙ₗ n) ≫
        (c.functor.functor.obj (c₁ ⊙ₗ m)).map (𝟙 _) ≫ (c.leftIso c₁ c₂ m n).hom
    simp
  · intro _ m n d₁ d₂
    change (c.rightIso m n d₁ d₂).hom ≫ 𝟙 _ ≫ (𝟙 _ ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) =
      𝟙 _ ≫ (c.functor.functor.map (𝟙 _)).app (n ⊙ᵣ d₂) ≫
        (c.functor.functor.obj (m ⊙ᵣ d₁)).map (𝟙 _) ≫ (c.rightIso m n d₁ d₂).hom
    simp
  · intro _ _ z m n
    have hl := ((c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 m).2.1).map_smul
      (𝟙 n) (g z)
    have hr := ((c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 n).2.1).map_smul
      (𝟙 m) (f z)
    change ((f z * g z) • 𝟙 ((c.functor.functor.obj m).obj n)) ≫ 𝟙 _ =
      𝟙 _ ≫ (c.functor.functor.map (f z • 𝟙 m)).app n ≫
        (c.functor.functor.obj m).map (g z • 𝟙 n)
    have hl' : (c.functor.functor.obj m).map (g z • 𝟙 n) =
        g z • 𝟙 ((c.functor.functor.obj m).obj n) :=
      hl.trans (congrArg (g z • ·) ((c.functor.functor.obj m).map_id n))
    have hr' : (c.functor.functor.map (f z • 𝟙 m)).app n =
        f z • 𝟙 ((c.functor.functor.obj m).obj n) :=
      hr.trans (congrArg (f z • ·) ((c.functor.functor.flip.obj n).map_id m))
    rw [hl', hr', Category.comp_id, Category.id_comp, Linear.smul_comp, Linear.comp_smul,
      Category.comp_id, smul_smul, mul_comm]

/-- The value on scalars: a diagram of scalars `h z` induced on a horizontal composite by
the scalars `f z` on `M` and the scalars `g z` on `N` has `h z = f z * g z`, as soon as some
object `m ⊠ n` of the composite is not a zero object. -/
theorem IsHInducedDiagram.eq_mul_of_scalarDiagram {c : HComposite M N cC cD Q} {G : Type*}
    [Monoid G] {f g h : G →* k}
    (H : IsHInducedDiagram c c (scalarDiagram M f) (scalarDiagram N g) (scalarDiagram Q h))
    (m : M.carrier) (n : N.carrier)
    (h0 : ¬ Limits.IsZero ((c.functor.functor.obj m).obj n)) : h = f * g := by
  obtain ⟨e, -, -, -, -, he⟩ := H
  ext z
  have hl := ((c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 m).2.1).map_smul
    (𝟙 n) (g z)
  have hr := ((c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 n).2.1).map_smul
    (𝟙 m) (f z)
  have hl' : (c.functor.functor.obj m).map (g z • 𝟙 n) =
      g z • 𝟙 ((c.functor.functor.obj m).obj n) :=
    hl.trans (congrArg (g z • ·) ((c.functor.functor.obj m).map_id n))
  have hr' : (c.functor.functor.map (f z • 𝟙 m)).app n =
      f z • 𝟙 ((c.functor.functor.obj m).obj n) :=
    hr.trans (congrArg (f z • ·) ((c.functor.functor.flip.obj n).map_id m))
  let e' : (c.functor.functor.obj m).obj n ≅ (c.functor.functor.obj m).obj n :=
    e PUnit.unit m n
  have w : (h z • 𝟙 ((c.functor.functor.obj m).obj n)) ≫ e'.hom =
      e'.hom ≫ (c.functor.functor.map (f z • 𝟙 m)).app n ≫
        (c.functor.functor.obj m).map (g z • 𝟙 n) := he z m n
  rw [hl', hr', Linear.smul_comp, Category.id_comp, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Linear.comp_smul, Category.comp_id, smul_smul] at w
  by_contra hne
  have hz : (h z - f z * g z) • e'.hom = 0 := by
    rw [sub_smul, w, mul_comm, sub_self]
  rcases smul_eq_zero.1 hz with h1 | h1
  · exact hne (sub_eq_zero.1 h1)
  · refine h0 ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
    rw [← e'.hom_inv_id, h1, Limits.zero_comp]

/-- The value on scalars for vector spaces: on the horizontal composite of the identity
centered bimodule of the vector spaces with itself, the scalars `h z` are induced by the
scalars `f z` and `g z` exactly when `h z = f z * g z`. So the composite along the object of
the 4-morphisms `z` and `z'` is the 4-morphism `z * z'`. -/
theorem isHInducedDiagram_scalarDiagram_vect_iff {G : Type*} [Monoid G] (f g h : G →* k) :
    IsHInducedDiagram
        (PrTensorLemmas.hcompositeRegular
          (CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical (BrTensCat.vect k))))
        (PrTensorLemmas.hcompositeRegular
          (CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical (BrTensCat.vect k))))
        (scalarDiagram (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg) f)
        (scalarDiagram (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg) g)
        (scalarDiagram (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)
          h) ↔
      h = f * g :=
  ⟨fun H => H.eq_mul_of_scalarDiagram (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) fun hz =>
      PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
        (hz.of_iso (Functor.Monoidal.εIso (Functor.uncurry.obj
          (CentralAlg.Composite.rightUnit
            (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg
            (CentralAlg.Regular.canonical (BrTensCat.vect k))).balanced.functor))),
    fun H => H ▸ isHInducedDiagram_scalarDiagram _ f g⟩

/-- The transformations of an induced diagram are induced, not only its functors: on the
horizontal composite of the identity centered bimodule of the vector spaces with itself, the
diagram of all scalars of the identity functor is not induced by the constant diagrams at
the identity functors, although each of its functors, the identity, is induced by the
identity functors. -/
theorem not_isHInducedDiagram_const_scalarDiagram_vect :
    ¬ IsHInducedDiagram
      (PrTensorLemmas.hcompositeRegular
        (CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical (BrTensCat.vect k))))
      (PrTensorLemmas.hcompositeRegular
        (CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical (BrTensCat.vect k))))
      ((Functor.const (SingleObj k)).obj
        (𝟙 (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)))
      ((Functor.const (SingleObj k)).obj
        (𝟙 (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)))
      (scalarDiagram (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)
        (MonoidHom.id k)) := fun H =>
  zero_ne_one (scalar_injective_vect (CentralAlg.Regular.canonical (BrTensCat.vect k))
    ((H.map_eq_id (j := PUnit.unit) (0 : k) rfl rfl).trans (scalar_one _).symm))

/-- One family of comparison isomorphisms serves the whole diagram: on the horizontal
composite of the identity centered bimodule of the vector spaces with itself, the diagram of
the invertible scalars of the identity functor is not induced by the constant diagrams at
the identity functors as soon as some invertible scalar is not `1`, although for each
invertible scalar there are isomorphisms that exhibit the identity functor as induced, at
the source and at the target, and carry the scalar to the identity transformation. -/
theorem not_isHInducedDiagram_const_scalarDiagram_units_vect {z : kˣ} (hz : z ≠ 1) :
    ¬ IsHInducedDiagram
      (PrTensorLemmas.hcompositeRegular
        (CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical (BrTensCat.vect k))))
      (PrTensorLemmas.hcompositeRegular
        (CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical (BrTensCat.vect k))))
      ((Functor.const (SingleObj kˣ)).obj
        (𝟙 (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)))
      ((Functor.const (SingleObj kˣ)).obj
        (𝟙 (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)))
      (scalarDiagram (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)
        (Units.coeHom k)) := fun H =>
  hz (Units.ext (scalar_injective_vect (CentralAlg.Regular.canonical (BrTensCat.vect k))
    ((H.map_eq_id (j := PUnit.unit) z rfl rfl).trans (scalar_one _).symm)))

/-- The zero functor is not induced: on the horizontal composite of the identity centered
bimodules of two central algebras whose composite has a nonzero unit object, no diagram at
the zero functor is induced by the constant diagrams at the identity functors. -/
theorem not_isHInducedDiagram_const_zeroCenteredHom {C₁ : CentralAlg A₁ A₂}
    {C₂ : CentralAlg A₂ A₃} {CC : CentralAlg A₁ A₃} (cC : CentralAlg.Composite C₁ C₂ CC)
    (h0 : ¬ Limits.IsZero (𝟙_ CC.carrier)) (J : Type*) [Category J] [Nonempty J] :
    ¬ IsHInducedDiagram (PrTensorLemmas.hcompositeRegular cC)
      (PrTensorLemmas.hcompositeRegular cC) ((Functor.const J).obj (𝟙 (regular C₁)))
      ((Functor.const J).obj (𝟙 (regular C₂)))
      ((Functor.const J).obj (PrTensorLemmas.zeroCenteredHom (regular CC) (regular CC))) :=
  fun h => not_isHInducedFunctor_zero cC h0 ((isHInducedDiagram_const_iff _ _ J _ _ _).1 h)

/-- The functors of an induced diagram carry the induced lineators: for a commutative group
`G` and `g ≠ 1`, no diagram at the identity functor of the representations of `G` with the
left lineator twisted by the action of `g` is induced by the constant diagrams at the
identity functors, on the horizontal composite of the identity centered bimodules of the
representations of `G` and of the vector spaces, although the identity isomorphisms compare
its functor with theirs, naturally. -/
theorem not_isHInducedDiagram_const_repVectTwistedIdHom (J : Type*) [Category J] [Nonempty J]
    {G : Type} [CommGroup G] {g : G} (hg : g ≠ 1) :
    ¬ IsHInducedDiagram (PrTensorLemmas.hcompositeRegular (PrTensorLemmas.repVectComposite k G))
      (PrTensorLemmas.hcompositeRegular (PrTensorLemmas.repVectComposite k G))
      ((Functor.const J).obj (𝟙 (regular (PrTensorLemmas.repVectCentralAlg k G))))
      ((Functor.const J).obj
        (𝟙 (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)))
      ((Functor.const J).obj (PrTensorLemmas.repVectTwistedIdHom k g)) := fun h =>
  not_isHInducedFunctor_repVectTwistedIdHom hg ((isHInducedDiagram_const_iff _ _ J _ _ _).1 h)

/-- An example with functors that are not identities: for a commutative group `G`, the
constant diagram at the identity functor of the representations of `G` with the left
lineator twisted by the action of an element `g` is induced by itself and the constant
diagram at the identity functor of the vector spaces. -/
theorem isHInducedDiagram_const_repVectTwistedIdHom (J : Type*) [Category J] [Nonempty J]
    {G : Type} [CommGroup G] (g : G) :
    IsHInducedDiagram (PrTensorLemmas.hcompositeRegular (PrTensorLemmas.repVectComposite k G))
      (PrTensorLemmas.hcompositeRegular (PrTensorLemmas.repVectComposite k G))
      ((Functor.const J).obj (PrTensorLemmas.repVectTwistedIdHom k g))
      ((Functor.const J).obj
        (𝟙 (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)))
      ((Functor.const J).obj (PrTensorLemmas.repVectTwistedIdHom k g)) :=
  (isHInducedDiagram_const_iff _ _ J _ _ _).2 (isHInducedFunctor_repVectTwistedIdHom g)

/-- The same for the right lineators: for a commutative group `G` and `g ≠ 1`, no diagram at
the identity functor of the representations of `G` with the right lineator twisted by the
action of `g` is induced by the constant diagrams at the identity functors. -/
theorem not_isHInducedDiagram_const_repVectTwistedIdHomRight (J : Type*) [Category J]
    [Nonempty J] {G : Type} [CommGroup G] {g : G} (hg : g ≠ 1) :
    ¬ IsHInducedDiagram (PrTensorLemmas.hcompositeRegular (PrTensorLemmas.repVectComposite k G))
      (PrTensorLemmas.hcompositeRegular (PrTensorLemmas.repVectComposite k G))
      ((Functor.const J).obj (𝟙 (regular (PrTensorLemmas.repVectCentralAlg k G))))
      ((Functor.const J).obj
        (𝟙 (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)))
      ((Functor.const J).obj (PrTensorLemmas.repVectTwistedIdHomRight k g)) := fun h =>
  not_isHInducedFunctor_repVectTwistedIdHomRight hg
    ((isHInducedDiagram_const_iff _ _ J _ _ _).1 h)

/-- For a commutative group `G`, the constant diagram at the identity functor of the
representations of `G` with the right lineator twisted by the action of an element `g` is
induced by itself and the constant diagram at the identity functor of the vector spaces. -/
theorem isHInducedDiagram_const_repVectTwistedIdHomRight (J : Type*) [Category J] [Nonempty J]
    {G : Type} [CommGroup G] (g : G) :
    IsHInducedDiagram (PrTensorLemmas.hcompositeRegular (PrTensorLemmas.repVectComposite k G))
      (PrTensorLemmas.hcompositeRegular (PrTensorLemmas.repVectComposite k G))
      ((Functor.const J).obj (PrTensorLemmas.repVectTwistedIdHomRight k g))
      ((Functor.const J).obj
        (𝟙 (regular (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg)))
      ((Functor.const J).obj (PrTensorLemmas.repVectTwistedIdHomRight k g)) :=
  (isHInducedDiagram_const_iff _ _ J _ _ _).2 (isHInducedFunctor_repVectTwistedIdHomRight g)

/-- The condition on the balancings in the definition of an induced diagram follows from the other
four. -/
theorem isHInducedDiagram_iff_of_actions (c : HComposite M N cC cD Q)
    (c' : HComposite M' N' cC cD Q') {J : Type*} [Category J] (Φ₁ : J ⥤ (M ⟶ M'))
    (Φ₂ : J ⥤ (N ⟶ N')) (Φ₃ : J ⥤ (Q ⟶ Q')) :
    IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃ ↔
      ∃ e : ∀ (j : J) (m : M.carrier) (n : N.carrier),
          (Φ₃.obj j).toHom.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
            (c'.functor.functor.obj ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m)).obj
              ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj n),
        (∀ (j : J) {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
          (Φ₃.obj j).toHom.toBimoduleFunctor.toFunctor.map
                ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
              (e j m' n').hom =
            (e j m n).hom ≫
              (c'.functor.functor.map ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.map f)).app
                  ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj n) ≫
                (c'.functor.functor.obj ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m')).map
                  ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.map g)) ∧
        (∀ (j : J) (c₁ : C₁.carrier) (c₂ : C₂.carrier) (m : M.carrier) (n : N.carrier),
          (Φ₃.obj j).toHom.toBimoduleFunctor.toFunctor.map (c.leftIso c₁ c₂ m n).hom ≫
              δₗ (Φ₃.obj j).toHom.toBimoduleFunctor.toFunctor ((cC.balanced.functor.obj c₁).obj c₂)
                  ((c.functor.functor.obj m).obj n) ≫
                ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (e j m n).hom) =
            (e j (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)).hom ≫
              (c'.functor.functor.map (δₗ (Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor c₁ m)).app
                  ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj (c₂ ⊙ₗ n)) ≫
                (c'.functor.functor.obj
                      (c₁ ⊙ₗ (Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m)).map
                    (δₗ (Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor c₂ n) ≫
                  (c'.leftIso c₁ c₂ ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m)
                    ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj n)).hom) ∧
        (∀ (j : J) (m : M.carrier) (n : N.carrier) (d₁ : D₁.carrier) (d₂ : D₂.carrier),
          (Φ₃.obj j).toHom.toBimoduleFunctor.toFunctor.map (c.rightIso m n d₁ d₂).hom ≫
              δᵣ (Φ₃.obj j).toHom.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n)
                  ((cD.balanced.functor.obj d₁).obj d₂) ≫
                ((e j m n).hom ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) =
            (e j (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)).hom ≫
              (c'.functor.functor.map (δᵣ (Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor m d₁)).app
                  ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj (n ⊙ᵣ d₂)) ≫
                (c'.functor.functor.obj
                      ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m ⊙ᵣ d₁)).map
                    (δᵣ (Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor n d₂) ≫
                  (c'.rightIso ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m)
                    ((Φ₂.obj j).toHom.toBimoduleFunctor.toFunctor.obj n) d₁ d₂).hom) ∧
        ∀ {i j : J} (s : i ⟶ j) (m : M.carrier) (n : N.carrier),
          (Φ₃.map s).1.app ((c.functor.functor.obj m).obj n) ≫ (e j m n).hom =
            (e i m n).hom ≫
              (c'.functor.functor.map ((Φ₁.map s).1.app m)).app
                  ((Φ₂.obj i).toHom.toBimoduleFunctor.toFunctor.obj n) ≫
                (c'.functor.functor.obj ((Φ₁.obj j).toHom.toBimoduleFunctor.toFunctor.obj m)).map
                  ((Φ₂.map s).1.app n) :=
  ⟨fun ⟨e, h₁, _, h₃, h₄, h₅⟩ => ⟨e, h₁, h₃, h₄, h₅⟩, fun ⟨e, h₁, h₃, h₄, h₅⟩ =>
    ⟨e, h₁, fun j => balancing_comparison (e j) (h₁ j) (h₃ j), h₃, h₄, h₅⟩⟩

end HInducedDiagram

end CenteredBimod

end PrTensor
