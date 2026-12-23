/-
Traces along functors between linear categories with non-degenerate traces.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Frobeniusators
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.TensorAdjunction
import Canon.Lemmas.StatementNotions.Functional.Correspondence
import Canon.Lemmas.TensorCat.HomTrace

/-!
# Traces along functors

Let `F : X → Y` be a functor of linear categories with non-degenerate traces and `R` its right
adjoint, with a 2-cell from the identity of `Y` to `R ≫ F` which is the transpose of the counit
for the traces.  Between the two a natural endomorphism of `F` has a trace, an endomorphism of the
identity of `Y`.  Its values are sums over the simple objects of `X`.

## Main definitions

* `PlanarBook.IsTraced F R ε ε' t t'`: the counit `ε` and its transpose `ε'`.

## Main results

* `PlanarBook.IsTraced.comp`, `PlanarBook.IsTraced.tensor`: composites and products with an
  identity.
* `PlanarBook.IsTraced.tr_app_eq_sum`: the values of the trace of a natural endomorphism.
-/

universe w v u t₀

open CategoryTheory Bicategory CategoryTheory.Semisimple
open scoped CategoryTheory.Prod

namespace FurtherProofs.PlanarBook

open FinSemisimpleLinCat BordismPresentation StatementNotions.Functional

variable {k : Type w} [Field k]

/-- The trace of precomposition with an endomorphism is that of composition with it on the
opposite morphism space. -/
theorem trace_leftComp {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [Linear.HomFinite k C] (t : LinearTrace k C) (x : C) {z : C} (f : z ⟶ z) :
    LinearMap.trace k (z ⟶ x) (Linear.leftComp k x f) =
      LinearMap.trace k (x ⟶ z) (Linear.rightComp k x f) := by
  have := Linear.HomFinite.finiteDimensional_hom (k := k) (C := C)
  have hsurj : Function.Surjective (t.toDual x z) := fun φ =>
    (t.existsUnique_rep φ).exists.imp fun g hg => LinearMap.ext hg
  let e : (z ⟶ x) ≃ₗ[k] Module.Dual k (x ⟶ z) :=
    LinearEquiv.ofBijective (t.toDual x z) ⟨t.toDual_injective x z, hsurj⟩
  rw [← LinearMap.trace_transpose' (Linear.rightComp k x f), ← LinearMap.trace_conj' _ e]
  congr 1
  refine LinearMap.ext fun φ => ?_
  obtain ⟨g, rfl⟩ := e.surjective φ
  refine LinearMap.ext fun u => ?_
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  change t.tr x (u ≫ f ≫ g) = t.tr x ((u ≫ f) ≫ g)
  rw [Category.assoc]

variable {X Y Z : FinSemisimpleLinCat.{w, v, u} k}

/-- The 2-cell `ε` is the counit of an adjunction between `F` and `R`, and `ε'` is its transpose
for the traces `t` and `t'`. -/
structure IsTraced (F : X ⟶ Y) (R : Y ⟶ X) (ε : R ≫ F ⟶ 𝟙 Y) (ε' : 𝟙 Y ⟶ R ≫ F)
    (t : LinearTrace k X) (t' : LinearTrace k Y) : Prop where
  exists_adjunction : ∃ adj : Bicategory.Adjunction F R, adj.counit = ε
  tr_eq (y : Y) (E : R.functor.obj y ⟶ R.functor.obj y) :
    t'.tr y (NatTrans.app ε' y ≫ F.functor.map E ≫ NatTrans.app ε y) = t.tr (R.functor.obj y) E

variable {F : X ⟶ Y} {R : Y ⟶ X} {ε : R ≫ F ⟶ 𝟙 Y} {ε' : 𝟙 Y ⟶ R ≫ F} {t : LinearTrace k X}
  {t' : LinearTrace k Y}

/-- **Traces along a composite.** -/
theorem IsTraced.comp (h : IsTraced F R ε ε' t t') {G : Y ⟶ Z} {S : Z ⟶ Y} {δ : S ≫ G ⟶ 𝟙 Z}
    {δ' : 𝟙 Z ⟶ S ≫ G} {t'' : LinearTrace k Z} (h' : IsTraced G S δ δ' t' t'') :
    IsTraced (F ≫ G) (S ≫ R) (𝟙 ((S ≫ R) ≫ F ≫ G) ⊗≫ S ◁ ε ▷ G ⊗≫ δ)
      (δ' ⊗≫ S ◁ ε' ▷ G ⊗≫ 𝟙 ((S ≫ R) ≫ F ≫ G)) t t'' := by
  obtain ⟨adj, rfl⟩ := h.exists_adjunction
  obtain ⟨adj', rfl⟩ := h'.exists_adjunction
  refine ⟨⟨adj.comp adj', rfl⟩, fun z E => ?_⟩
  rw [show t.tr ((S ≫ R).functor.obj z) E = t''.tr z (NatTrans.app δ' z ≫ G.functor.map
      (NatTrans.app ε' (S.functor.obj z) ≫ F.functor.map E ≫
        NatTrans.app adj.counit (S.functor.obj z)) ≫ NatTrans.app adj'.counit z) from
    ((h'.tr_eq z _).trans (h.tr_eq (S.functor.obj z) E)).symm]
  congr 1
  simp only [bicategoricalComp, app_comp, app_whiskerLeft, app_whiskerRight]
  simp only [categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj,
    Functor.comp_map, Functor.id_obj, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_trans, Iso.trans_refl, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, Iso.inv_hom_id, whiskerRight_comp, id_whiskerRight, app_id, Functor.map_comp,
    Category.id_comp, Category.comp_id, Category.assoc]
  change _ ≫ 𝟙 _ ≫ _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ _ ≫ 𝟙 _ ≫ _ = _
  simp only [Category.id_comp]

/-- The defining identity of a traced functor holds as soon as it holds on a generating family. -/
theorem tr_eq_of_generates {J : Type t₀} {G : J → Y} (hG : GeneratesSummands G)
    (h : ∀ (j : J) (E : R.functor.obj (G j) ⟶ R.functor.obj (G j)),
      t'.tr (G j) (NatTrans.app ε' (G j) ≫ F.functor.map E ≫ NatTrans.app ε (G j)) =
        t.tr (R.functor.obj (G j)) E) (y : Y) (E : R.functor.obj y ⟶ R.functor.obj y) :
    t'.tr y (NatTrans.app ε' y ≫ F.functor.map E ≫ NatTrans.app ε y) =
      t.tr (R.functor.obj y) E := by
  obtain ⟨n, j, p, s, hps⟩ := hG y
  have h1 : ∀ i, s i ≫ NatTrans.app ε' y =
      NatTrans.app ε' (G (j i)) ≫ F.functor.map (R.functor.map (s i)) :=
    fun i => NatTrans.naturality ε' (s i)
  have h2 : ∀ i, NatTrans.app ε y ≫ p i =
      F.functor.map (R.functor.map (p i)) ≫ NatTrans.app ε (G (j i)) :=
    fun i => (NatTrans.naturality ε (p i)).symm
  calc t'.tr y (NatTrans.app ε' y ≫ F.functor.map E ≫ NatTrans.app ε y)
      = ∑ i, t'.tr y ((NatTrans.app ε' y ≫ F.functor.map E ≫ NatTrans.app ε y ≫ p i) ≫ s i) := by
        rw [← map_sum]
        congr 1
        simp only [Category.assoc, ← Preadditive.comp_sum, hps]
        exact congrArg (fun f => NatTrans.app ε' y ≫ F.functor.map E ≫ f)
          (Category.comp_id (NatTrans.app ε y)).symm
    _ = ∑ i, t.tr (R.functor.obj (G (j i)))
          (R.functor.map (s i) ≫ E ≫ R.functor.map (p i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [t'.comm, ← h (j i)]
        congr 1
        rw [← Category.assoc, h1, h2]
        simp only [Functor.map_comp, Category.assoc]
    _ = t.tr (R.functor.obj y) E := by
        simp only [t.comm (R.functor.map (s _)), Category.assoc, ← Functor.map_comp]
        rw [← map_sum, ← Preadditive.comp_sum, ← Functor.map_sum, hps,
          CategoryTheory.Functor.map_id, Category.comp_id]

variable {V : DeligneSymMonBicat.{w, v, u} k} {A : FinSemisimpleLinCat.{w, v, u} k}

/-- **Traces along the product with an identity.** -/
theorem IsTraced.tensor (h : IsTraced F R ε ε' t t') (s : LinearTrace k A)
    {T : LinearTrace k (V.monoidal.tensorObj A X)} {T' : LinearTrace k (V.monoidal.tensorObj A Y)}
    (hT : ∀ {a : A} {x : X} (f : a ⟶ a) (g : x ⟶ x),
      T.tr (V.box.pure a x) (V.box.pureHom f g) = s.tr a f * t.tr x g)
    (hT' : ∀ {a : A} {y : Y} (f : a ⟶ a) (g : y ⟶ y),
      T'.tr (V.box.pure a y) (V.box.pureHom f g) = s.tr a f * t'.tr y g) :
    IsTraced (V.monoidal.tensorHom (𝟙 A) F) (V.monoidal.tensorHom (𝟙 A) R)
      (V.monoidal.leftTensorCounit A ε) (V.monoidal.leftTensorUnit A ε') T T' := by
  obtain ⟨adj, rfl⟩ := h.exists_adjunction
  refine ⟨⟨leftTensorAdjunction _ A adj, rfl⟩, tr_eq_of_generates
    (G := fun p : A × Y => V.box.pure p.1 p.2) V.box.generates_pure fun ⟨a, y⟩ E => ?_⟩
  dsimp only at E ⊢
  let e := V.box.mapPure (𝟙 A) R a y
  obtain ⟨E', rfl⟩ : ∃ E', E = e.hom ≫ E' ≫ e.inv := ⟨e.inv ≫ E ≫ e.hom, by simp⟩
  have hE : T.tr ((V.monoidal.tensorHom (𝟙 A) R).functor.obj (V.box.pure a y))
      (e.hom ≫ E' ≫ e.inv) = T.tr (V.box.pure a (R.functor.obj y)) E' := by
    rw [T.comm, Category.assoc, e.inv_hom_id, Category.comp_id]
    rfl
  refine Eq.trans ?_ hE.symm
  rw [ModularObjectOfCategory.app_leftTensorUnit_pure,
    ModularObjectOfCategory.app_leftTensorCounit_pure]
  let p := V.box.mapPure (𝟙 A) F a (R.functor.obj y)
  let G := (V.monoidal.tensorHom (𝟙 A) F).functor
  have hG : (V.box.pureHom (𝟙 a) (NatTrans.app ε' y) ≫ p.inv ≫ G.map e.inv) ≫
      G.map (e.hom ≫ E' ≫ e.inv) ≫ G.map e.hom ≫ p.hom ≫
        V.box.pureHom (𝟙 a) (NatTrans.app adj.counit y) =
      V.box.pureHom (𝟙 a) (NatTrans.app ε' y) ≫ (p.inv ≫ G.map E' ≫ p.hom) ≫
        V.box.pureHom (𝟙 a) (NatTrans.app adj.counit y) := by
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc]
    simp
  refine (congrArg _ hG).trans ?_
  clear hG hE
  change V.box.pure a (R.functor.obj y) ⟶ V.box.pure a (R.functor.obj y) at E'
  induction E' using V.box.pure_induction with
  | pure f g =>
    have h1 : p.inv ≫ G.map (V.box.pureHom f g) ≫ p.hom = V.box.pureHom f (F.functor.map g) := by
      rw [Iso.inv_comp_eq]
      exact V.mapPure_natural (𝟙 A) F f g
    have h2 : V.box.pureHom (𝟙 a) (NatTrans.app ε' y) ≫ V.box.pureHom f (F.functor.map g) ≫
        V.box.pureHom (𝟙 a) (NatTrans.app adj.counit y) =
        V.box.pureHom f (NatTrans.app ε' y ≫ F.functor.map g ≫ NatTrans.app adj.counit y) := by
      refine ((congrArg _ (V.box.pureHom_comp _ _ _ _).symm).trans
        (V.box.pureHom_comp _ _ _ _).symm).trans ?_
      rw [Category.id_comp]
      exact congrArg (fun f' => V.box.pureHom f' _) (Category.comp_id f)
    rw [h1, hT]
    exact (congrArg _ h2).trans ((hT' _ _).trans (congrArg _ (h.tr_eq y g)))
  | zero => simp
  | add u v hu hv =>
    simp only [Functor.map_add, Preadditive.comp_add, Preadditive.add_comp, map_add] at hu hv ⊢
    rw [hu, hv]

/-- **The trace of a natural endomorphism** of a functor is, at every object, a sum over the simple
objects of the source of their dimensions and of the traces on the morphism spaces. -/
theorem IsTraced.tr_app_eq_sum (h : IsTraced F R ε ε' t t') {I : Type*} [Fintype I] {P : I → X}
    (o : HomOrthogonal P) (hs : ∀ i (f : P i ⟶ P i), ∃ c : k, f = c • 𝟙 (P i))
    (h0 : ∀ i, 𝟙 (P i) ≠ 0) (hd : ∀ x, Nonempty (Decomposition P x)) (b : F ⟶ F) (y : Y) :
    t'.tr y (NatTrans.app ε' y ≫ NatTrans.app b (R.functor.obj y) ≫ NatTrans.app ε y) =
      ∑ i, t.tr (P i) (𝟙 (P i)) * LinearMap.trace k (F.functor.obj (P i) ⟶ y)
        (Linear.leftComp k y (NatTrans.app b (P i))) := by
  obtain ⟨adj, rfl⟩ := h.exists_adjunction
  let e := functorAdjunction adj
  let E : R.functor.obj y ⟶ R.functor.obj y :=
    e.homEquiv _ _ (NatTrans.app b (R.functor.obj y) ≫ NatTrans.app adj.counit y)
  have hE : F.functor.map E ≫ NatTrans.app adj.counit y =
      NatTrans.app b (R.functor.obj y) ≫ NatTrans.app adj.counit y :=
    (e.homEquiv_counit _ _ E).symm.trans ((e.homEquiv _ _).symm_apply_apply _)
  rw [← hE, h.tr_eq, (hd _).some.trace_eq_sum_trace_rightComp o hs h0 t.tr fun _ _ => t.comm]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  let l : (P i ⟶ R.functor.obj y) ≃ₗ[k] (F.functor.obj (P i) ⟶ y) := LinearEquiv.ofBijective
    { toFun := fun u => F.functor.map u ≫ NatTrans.app adj.counit y
      map_add' := fun u v => by rw [Functor.map_add, Preadditive.add_comp]
      map_smul' := fun c u => by rw [Functor.map_smul, Linear.smul_comp, RingHom.id_apply] }
    ((funext fun u => (e.homEquiv_counit (P i) y u).symm :
      (fun u => F.functor.map u ≫ NatTrans.app adj.counit y) = (e.homEquiv (P i) y).symm) ▸
        (e.homEquiv (P i) y).symm.bijective)
  rw [← LinearMap.trace_conj' _ l]
  congr 1
  refine LinearMap.ext fun u => ?_
  obtain ⟨u, rfl⟩ := l.surjective u
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  change F.functor.map (u ≫ E) ≫ NatTrans.app adj.counit y =
    NatTrans.app b (P i) ≫ F.functor.map u ≫ NatTrans.app adj.counit y
  rw [Functor.map_comp, Category.assoc, hE]
  exact (reassoc_of% NatTrans.naturality b u) _

end FurtherProofs.PlanarBook
