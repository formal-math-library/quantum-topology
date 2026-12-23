import Canon.Lemmas.ComplementaryLemmas.BettiAction.Points
import Canon.Lemmas.ComplementaryLemmas.BettiAction.TensorEndofunctor
import Canon.Lemmas.Links2.GroupFunctor.Scalar
import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition.Lisse
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.Dimension.Constructions

universe u u₁ u₂ u₃ u₄ v v₁ v₂ w

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace GeometricLanglands

open Published2

section Lisse

variable {k : Type u₁} [Field k] {G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁}}

/-- The Hecke functors `H(V, c) = V ⊗ c` on `Vect_k`. -/
abbrev tensorHecke : GroupFunctor.Rep G ⥤ ModuleCat.{u₁} k ⥤ ModuleCat.{u₁} k :=
  GroupFunctor.Rep.forget G ⋙ tensoringLeft (ModuleCat.{u₁} k)

/-- The Hecke functors `H(V, c) = V` (constant in `c`) on `Vect_k`. -/
abbrev constHecke : GroupFunctor.Rep G ⥤ ModuleCat.{u₁} k ⥤ ModuleCat.{u₁} k :=
  GroupFunctor.Rep.forget G ⋙ Functor.const (ModuleCat.{u₁} k)

/-- The subcategory of `Vect_k` of spaces of dimension at most one. -/
abbrev rankLeOne : ObjectProperty (ModuleCat.{u₁} k) := fun d => Module.rank k d ≤ 1

/-- When `V ∈ Rep(G)` acts on `Vect_k` by `c ↦ V ⊗ c` and `L` is the zero objects, the
lisse subcategory is exactly the zero objects (the trivial representation forces `c = 0`, and
every `V ⊗ 0` vanishes).
See more: agkrrv-restricted-variation, §9.8.4, unnumbered.
Catalogue: rt-def-lisse-subcategory-c-lisse-qcoh-module-category. -/
theorem lisseSubcategory_tensorHecke_isZero_iff (c : ModuleCat.{u₁} k) :
    lisseSubcategory (tensorHecke (k := k) (G := G)) (fun d => IsZero d) c ↔ IsZero c :=
  ⟨fun h => (h (𝟙_ _)).of_iso (λ_ c).symm,
    fun h V => Functor.map_isZero (tensorLeft ((GroupFunctor.Rep.forget G).obj V)) h⟩

/-- Non-instance: if `H(V, c) = V` and `L` is the spaces of dimension `≤ 1`, no object is lisse:
the trivial representation `k²` violates the condition, though the unit `k` satisfies it.
See more: agkrrv-restricted-variation, §9.8.4, unnumbered.
Catalogue: rt-def-lisse-subcategory-c-lisse-qcoh-module-category. -/
theorem not_lisseSubcategory_constHecke_rankLeOne (c : ModuleCat.{u₁} k) :
    ¬ lisseSubcategory (constHecke (k := k) (G := G)) rankLeOne c := fun h => by
  have h2 : Module.rank k (Fin 2 → k) ≤ 1 := h (GroupFunctor.Rep.trivial G (Fin 2 → k))
  rw [rank_fin_fun] at h2
  norm_num at h2

/-- When `V ∈ Rep(Ǧ)` acts on sheaves by `F ↦ V ⊗ F` and `L` is the zero objects, the
Hecke-lisse sheaves are exactly the zero objects.
See more: agkrrv-restricted-variation, §14.4.2, unnumbered.
Catalogue: rt-def-subcategory-shv-hecke-lisse. -/
theorem heckeLisse_tensorHecke_isZero_iff (c : ModuleCat.{u₁} k) :
    heckeLisse (tensorHecke (k := k) (G := G)) (fun d => IsZero d) c ↔ IsZero c :=
  ⟨fun h => (h (𝟙_ _)).of_iso (λ_ c).symm,
    fun h V => Functor.map_isZero (tensorLeft ((GroupFunctor.Rep.forget G).obj V)) h⟩

/-- Non-instance: every `V ∈ Rep(Ǧ)` is tested, not only the trivial one: with `H(V, F) = V` and
`L` the spaces of dimension `≤ 1`, no sheaf is Hecke-lisse (`V = k²` fails).
See more: agkrrv-restricted-variation, §14.4.2, unnumbered.
Catalogue: rt-def-subcategory-shv-hecke-lisse. -/
theorem not_heckeLisse_constHecke_rankLeOne (c : ModuleCat.{u₁} k) :
    ¬ heckeLisse (constHecke (k := k) (G := G)) rankLeOne c := fun h => by
  have h2 : Module.rank k (Fin 2 → k) ≤ 1 := h (GroupFunctor.Rep.trivial G (Fin 2 → k))
  rw [rank_fin_fun] at h2
  norm_num at h2

end Lisse

section Betti

variable {k : Type u₁} [CommRing k] {G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁}} {X : Type u₃}
  [TopologicalSpace X] {C : Type u₄} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Characterisation: the Hecke functor of the trivial representation is the constant local
system, `H(triv, c) ≅ c ⊠ const` (the action is unital).
See more: agkrrv-restricted-variation, §9.8.1, unnumbered.
Catalogue: rt-def-finite-monodromy-subcategory-c-fin-mon-qcoh-module-category. -/
theorem AlgebraicBettiAction.heckeFunctor_unit (A : AlgebraicBettiAction k G X C) :
    Nonempty (A.heckeFunctor.obj (𝟙_ (GroupFunctor.Rep G)) ≅
      Functor.const (FundamentalGroupoid X)) := by
  let := A.monoidal ⟨FintypeCat.of PUnit.{1}⟩
  exact ⟨(((Functor.whiskeringLeft _ _ _).obj
      (FundamentalGroupoid.map ⟨fun x _ => x, continuous_pi fun _ => continuous_id⟩) ⋙
    (Functor.whiskeringRight _ _ _).obj (ObjectProperty.ι _) ⋙ flipFunctor _ _ _).mapIso
      (Functor.Monoidal.εIso (A.app ⟨FintypeCat.of PUnit.{1}⟩))).symm⟩

/-- Characterisation: Hecke functors compose fibrewise, `H(V ⊗ W, c)(x) ≅ H(W, H(V, c)(x))(x)`
(the action is monoidal, `End(C)` under composition).
See more: agkrrv-restricted-variation, §9.8.1, unnumbered.
Catalogue: rt-def-finite-monodromy-subcategory-c-fin-mon-qcoh-module-category. -/
theorem AlgebraicBettiAction.heckeFunctor_tensor (A : AlgebraicBettiAction k G X C)
    (V W : GroupFunctor.Rep G) (c : C) (x : FundamentalGroupoid X) :
    Nonempty (((A.heckeFunctor.obj W).obj (((A.heckeFunctor.obj V).obj c).obj x)).obj x ≅
      ((A.heckeFunctor.obj (V ⊗ W)).obj c).obj x) := by
  let := A.monoidal ⟨FintypeCat.of PUnit.{1}⟩
  let f := GroupFunctor.Rep.restrict (ComplementaryLemmas.groupPowerEval k G PUnit.unit)
  exact ⟨((ObjectProperty.ι _).mapIso ((Functor.Monoidal.μIso
    (A.app ⟨FintypeCat.of PUnit.{1}⟩) (f.obj V) (f.obj W)).app _)).app c⟩

/-- Characterisation: the zero representation has zero Hecke transforms, `H(0, c)(x) = 0`.
See more: agkrrv-restricted-variation, §9.8.1, unnumbered.
Catalogue: rt-def-finite-monodromy-subcategory-c-fin-mon-qcoh-module-category. -/
theorem AlgebraicBettiAction.isZero_heckeFunctor (A : AlgebraicBettiAction k G X C)
    {V : GroupFunctor.Rep G} (hV : IsZero V) (c : C) (x : FundamentalGroupoid X) :
    IsZero (((A.heckeFunctor.obj V).obj c).obj x) := by
  have : (GroupFunctor.Rep.restrict (ComplementaryLemmas.groupPowerEval k G PUnit.unit)).Additive := ⟨rfl⟩
  have h := (A.app ⟨FintypeCat.of PUnit.{1}⟩).map_isZero ((GroupFunctor.Rep.restrict
    (ComplementaryLemmas.groupPowerEval k G PUnit.unit)).map_isZero hV)
  exact (IsZero.iff_id_eq_zero _).2 (congrArg (fun f => (f.app ((FundamentalGroupoid.map
    ⟨fun x _ => x, continuous_pi fun _ => continuous_id⟩).obj x)).hom.app c) (h.eq_of_src (𝟙 _) 0))

/-- Characterisation: a finite-monodromy object `c` has its constant local system in
`C ⊗ QLisse(X)` (the trivial representation is among the tested `V`, and `L` is replete).
See more: agkrrv-restricted-variation, §9.8.1, unnumbered.
Catalogue: rt-def-finite-monodromy-subcategory-c-fin-mon-qcoh-module-category. -/
theorem AlgebraicBettiAction.finiteMonodromy_const (A : AlgebraicBettiAction k G X C)
    (L : ObjectProperty (FundamentalGroupoid X ⥤ C)) [L.IsClosedUnderIsomorphisms] {c : C}
    (h : A.finiteMonodromy L c) : L ((Functor.const (FundamentalGroupoid X)).obj c) := by
  obtain ⟨e⟩ := A.heckeFunctor_unit
  exact L.prop_of_iso (e.app c) (h (𝟙_ _))

/-- Degenerate: with `L = ⊥` (no local system is lisse) the finite-monodromy subcategory is
empty: the trivial representation is among the tested `V`.
See more: agkrrv-restricted-variation, §9.8.1, unnumbered.
Catalogue: rt-def-finite-monodromy-subcategory-c-fin-mon-qcoh-module-category. -/
theorem AlgebraicBettiAction.not_finiteMonodromy_bot (A : AlgebraicBettiAction k G X C) (c : C) :
    ¬ A.finiteMonodromy ⊥ c :=
  fun h => h (𝟙_ _)

end Betti

section BettiModel

/-- The constant-functor functor `D ⥤ (J ⥤ D)` is strict monoidal for the pointwise
monoidal structure on `J ⥤ D`. -/
@[instance_reducible]
def constFunctorMonoidal (J : Type u₁) [Category.{v₁} J] (D : Type u₂) [Category.{v₂} D]
    [MonoidalCategory D] : (Functor.const J : D ⥤ J ⥤ D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y =>
        { hom := { app := fun _ => 𝟙 (X ⊗ Y) }, inv := { app := fun _ => 𝟙 (X ⊗ Y) } }
      μIso_hom_natural_left := by
        intros; ext
        simp only [Monoidal.tensorObj_obj, Functor.const_obj_obj, NatTrans.comp_app,
          Monoidal.whiskerRight_app, Functor.const_map_app, Category.comp_id, Category.id_comp]
      μIso_hom_natural_right := by
        intros; ext
        simp only [Monoidal.tensorObj_obj, Functor.const_obj_obj, NatTrans.comp_app,
          Monoidal.whiskerLeft_app, Functor.const_map_app, Category.comp_id, Category.id_comp]
      associativity := by
        intros; ext
        simp only [Monoidal.tensorObj_obj, Functor.const_obj_obj, NatTrans.comp_app,
          Monoidal.whiskerRight_app, id_whiskerRight, Functor.const_map_app, Category.id_comp,
          Monoidal.associator_hom_app, Monoidal.whiskerLeft_app, whiskerLeft_id, Category.comp_id]
      left_unitality := by
        intros; ext
        simp only [Monoidal.tensorObj_obj, Monoidal.tensorUnit_obj, Functor.const_obj_obj,
          Monoidal.leftUnitor_hom_app, Iso.refl_hom, id_whiskerRight, Category.id_comp,
          NatTrans.comp_app, Functor.const_map_app]
      right_unitality := by
        intros; ext
        simp only [Monoidal.tensorObj_obj, Functor.const_obj_obj, Monoidal.tensorUnit_obj,
          Monoidal.rightUnitor_hom_app, Iso.refl_hom, whiskerLeft_id, Category.id_comp,
          NatTrans.comp_app, Functor.const_map_app] }

/-- The constant-functor functor is additive. -/
instance constFunctor_additive (J : Type u₁) [Category.{v₁} J] (D : Type u₂) [Category.{v₂} D]
    [Preadditive D] : (Functor.const J : D ⥤ J ⥤ D).Additive where

/-- The constant-functor functor is linear. -/
instance constFunctor_linear (k : Type w) [CommRing k] (J : Type u₁) [Category.{v₁} J] (D : Type u₂)
    [Category.{v₂} D] [Preadditive D] [Linear k D] : (Functor.const J : D ⥤ J ⥤ D).Linear k where

attribute [local instance] endofunctorMonoidalCategory constFunctorMonoidal

section Constant

variable {k : Type u₁} [CommRing k] (G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁})

/-- Restriction to the diagonal, `W ↦ Δ^*W`. -/
abbrev restrictDiagonal (I : Type) :
    GroupFunctor.Rep (ComplementaryLemmas.LParameter.power G I) ⥤ GroupFunctor.Rep G :=
  GroupFunctor.Rep.restrict (ComplementaryLemmas.LParameter.diagonal (𝟙 G) I)

instance restrictDiagonal_additive (I : Type) : (restrictDiagonal G I).Additive := ⟨rfl⟩

instance restrictDiagonal_linear (I : Type) : (restrictDiagonal G I).Linear k := ⟨fun _ _ => rfl⟩

variable {G} (X : Type u₃) [TopologicalSpace X] {E : Type u₄} [Category.{v} E]
  (F : GroupFunctor.Rep G ⥤ E)

/-- The functor that sends `W ∈ Rep(G^I)` to the constant local system on `X^I` at
`F(Δ^*W)`, `Δ : G → G^I` the diagonal. -/
def constantComponent (I : LocallyDiscrete FintypeCat.{0}) :
    (ComplementaryLemmas.algebraicRepPowers k G).obj I ⥤ (bettiPowers.{0} X E).obj I :=
  restrictDiagonal G I.as ⋙ F ⋙ Functor.const _

/-- The functor `W ↦ const(F(Δ^*W))` is additive if `F` is. -/
instance constantComponent_additive [Preadditive E] [F.Additive]
    (I : LocallyDiscrete FintypeCat.{0}) : (constantComponent X F I).Additive :=
  inferInstanceAs (restrictDiagonal G I.as ⋙ F ⋙
    Functor.const (FundamentalGroupoid (I.as → X))).Additive

/-- The functor `W ↦ const(F(Δ^*W))` is `k`-linear if `F` is. -/
instance constantComponent_linear [Preadditive E] [Linear k E] [F.Linear k]
    (I : LocallyDiscrete FintypeCat.{0}) : (constantComponent X F I).Linear k :=
  inferInstanceAs ((restrictDiagonal G I.as ⋙ F ⋙
    Functor.const (FundamentalGroupoid (I.as → X))).Linear k)

/-- The functor `W ↦ const(F(Δ^*W))` preserves small colimits if `F` does. -/
instance constantComponent_preservesColimits [PreservesColimitsOfSize.{u₁, u₁} F]
    (I : LocallyDiscrete FintypeCat.{0}) :
    PreservesColimitsOfSize.{u₁, u₁} (constantComponent X F I) :=
  preservesColimits_of_evaluation _ fun _ => inferInstanceAs (PreservesColimitsOfSize.{u₁, u₁}
    (restrictDiagonal G I.as ⋙ F))

/-- The comparison of `W ↦ const(F(Δ^*W))` at `f : I → J` is the identity
(`Δ_J^* f^* W = Δ_I^* W` on the nose). -/
def constantNaturality {I J : LocallyDiscrete FintypeCat.{0}} (f : I ⟶ J) :
    ((ComplementaryLemmas.algebraicRepPowers k G).map f).toFunctor ⋙ constantComponent X F J ≅
      constantComponent X F I ⋙ ((bettiPowers.{0} X E).map f).toFunctor :=
  Iso.refl _

variable [MonoidalCategory E] [F.Monoidal]

/-- The functor `W ↦ const(F(Δ^*W))` is monoidal if `F` is. -/
@[instance_reducible]
def constantComponentMonoidal (I : LocallyDiscrete FintypeCat.{0}) :
    (constantComponent X F I).Monoidal :=
  (inferInstance : (restrictDiagonal G I.as ⋙ F ⋙
    Functor.const (FundamentalGroupoid (I.as → X))).Monoidal)

attribute [local instance] constantComponentMonoidal

/-- Restriction to the diagonals commutes with restriction along `G^J → G^I`. -/
def restrictDiagonalNaturality {I J : Type} (f : I → J) :
    GroupFunctor.Rep.restrict (ComplementaryLemmas.LParameter.reindex G f) ⋙ restrictDiagonal G J ≅
      restrictDiagonal G I ⋙ 𝟭 _ :=
  Iso.refl _

instance isMonoidal_restrictDiagonalNaturality {I J : Type} (f : I → J) :
    NatTrans.IsMonoidal (restrictDiagonalNaturality (G := G) f).hom where
  unit := GroupFunctor.Rep.hom_ext rfl
  tensor _ _ := GroupFunctor.Rep.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The pullback of a constant functor is constant. -/
def constPullback {J J' : Type*} [Category* J] [Category* J'] (p : J' ⥤ J) :
    𝟭 _ ⋙ F ⋙ Functor.const J' ≅ (F ⋙ Functor.const J) ⋙ (Functor.whiskeringLeft _ _ E).obj p :=
  Iso.refl _

instance isMonoidal_constPullback {J J' : Type*} [Category* J] [Category* J'] (p : J' ⥤ J) :
    NatTrans.IsMonoidal (constPullback F p).hom where
  unit := by
    ext x
    simp only [Monoidal.tensorUnit_obj, Functor.comp_obj, Functor.whiskeringLeft_obj_obj,
      Functor.const_obj_obj, Functor.id_obj, Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε,
      Functor.comp_map, CategoryTheory.Functor.map_id, Category.comp_id, constPullback,
      Iso.refl_hom, NatTrans.id_app, NatTrans.comp_app, Functor.const_map_app,
      Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_comp,
      Functor.Monoidal.whiskeringLeft_ε_app, Functor.whiskerLeft_app, Category.id_comp]
    rfl
  tensor V W := by
    ext x
    simp only [Functor.comp_obj, Functor.id_obj, Monoidal.tensorObj_obj, Functor.const_obj_obj,
      Functor.whiskeringLeft_obj_obj, Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ,
      Functor.comp_map, CategoryTheory.Functor.map_id, Category.comp_id, constPullback,
      Iso.refl_hom, NatTrans.id_app, NatTrans.comp_app, Functor.const_map_app, tensorHom_id,
      id_whiskerRight, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_comp, Category.id_comp,
      Functor.Monoidal.whiskeringLeft_μ_app, Functor.whiskerLeft_app]
    rfl

/-- The comparisons are monoidal. -/
theorem isMonoidal_constantNaturality {I J : LocallyDiscrete FintypeCat.{0}} (f : I ⟶ J) :
    NatTrans.IsMonoidal (constantNaturality X F f).hom :=
  ComplementaryLemmas.isMonoidal_paste (restrictDiagonalNaturality (G := G) f.as.hom).hom
    (constPullback F (FundamentalGroupoid.map
      (⟨fun x i => x (f.as.hom i), by fun_prop⟩ : C(J.as → X, I.as → X)))).hom _ fun V =>
    ((Category.comp_id _).trans ((F ⋙ Functor.const _).map_id _)).symm

end Constant

variable (k : Type u₁) [CommRing k] (G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁}) (X : Type u₃)
  [TopologicalSpace X]

/-- `End(Rep(G))`, the `k`-linear endofunctors of `Rep(G)` preserving small colimits. -/
abbrev EndRep : Type (u₁ + 1) :=
  ComplementaryLemmas.LinearCocontinuousEndofunctor k (GroupFunctor.Rep G)

variable {k G} in
/-- `- ⊗ W : Rep(G) ⥤ Rep(G)` preserves small colimits, as `- ⊗ W` does on modules. -/
theorem preservesColimits_tensorRight (W : GroupFunctor.Rep G) :
    PreservesColimits (tensorRight W) := by
  have : PreservesColimits (tensorRight W ⋙ GroupFunctor.Rep.forget G) :=
    have : PreservesColimits (tensorRight (ModuleCat.of k W)) :=
      ComplementaryLemmas.cocontinuousEndofunctors_tensorRight (ModuleCat.of k W)
    inferInstanceAs (PreservesColimits (GroupFunctor.Rep.forget G ⋙
      tensorRight (ModuleCat.of k W)))
  exact preservesColimits_of_reflects_of_preserves _ (GroupFunctor.Rep.forget G)

/-- `- ⊗ W : Rep(G) ⥤ Rep(G)` is `k`-linear and preserves small colimits. -/
theorem linearCocontinuousEndofunctors_tensorRight (W : GroupFunctor.Rep G) :
    ComplementaryLemmas.linearCocontinuousEndofunctors k (GroupFunctor.Rep G)
      ((tensoringRight _).obj W) :=
  ⟨⟨inferInstanceAs (tensorRight W).Additive, inferInstanceAs ((tensorRight W).Linear k)⟩,
    preservesColimits_tensorRight W⟩

/-- `W ↦ - ⊗ W`, `Rep(G) ⥤ End(Rep(G))` (Mathlib's `tensoringRight`). -/
def repTensorRight : GroupFunctor.Rep G ⥤ EndRep k G :=
  ObjectProperty.lift _ (tensoringRight (GroupFunctor.Rep G))
    (linearCocontinuousEndofunctors_tensorRight k G)

/-- `repTensorRight` is additive. -/
instance repTensorRight_additive : (repTensorRight k G).Additive where
  map_add := ObjectProperty.hom_ext _ (NatTrans.ext
    (funext fun _ => MonoidalPreadditive.whiskerLeft_add _ _))

/-- `repTensorRight` is `k`-linear. -/
instance repTensorRight_linear : (repTensorRight k G).Linear k where
  map_smul _ _ := ObjectProperty.hom_ext _ (NatTrans.ext
    (funext fun _ => MonoidalLinear.whiskerLeft_smul _ _ _))

/-- `repTensorRight` preserves small colimits, since `c ⊗ -` does for every representation
`c`. -/
instance repTensorRight_preservesColimits :
    PreservesColimitsOfSize.{u₁, u₁} (repTensorRight k G) := by
  have : PreservesColimitsOfSize.{u₁, u₁} (repTensorRight k G ⋙ ObjectProperty.ι _) :=
    preservesColimits_of_evaluation _ fun c =>
      have := preservesColimits_tensorRight c
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight c).symm
  exact preservesColimits_of_reflects_of_preserves _ (ObjectProperty.ι _)

/-- `repTensorRight` is monoidal (as `tensoringRight` is). -/
@[instance_reducible]
def repTensorRightMonoidal : (repTensorRight k G).Monoidal :=
  ComplementaryLemmas.liftMonoidal _ (tensoringRight (GroupFunctor.Rep G))
    (linearCocontinuousEndofunctors_tensorRight k G)

attribute [local instance] repTensorRightMonoidal

/-- Model of `rt-def-finite-monodromy-subcategory-c-fin-mon-qcoh-module-category`: the action of
`Rep(G)^{⊗X}` on `C = Rep(G)` whose component at `I` sends `W ∈ Rep(G^I)` to the constant local
system on `X^I` at the endofunctor `- ⊗ Δ_I^*W` (`Δ_I : G → G^I` the diagonal). Its Hecke
functors are `H(V, c)(x) = c ⊗ V`, so they see the `G`-action of `V`.
See more: agkrrv-restricted-variation, §9.8.1, unnumbered.
Catalogue: rt-def-finite-monodromy-subcategory-c-fin-mon-qcoh-module-category. -/
def repTensorBettiAction : AlgebraicBettiAction k G X (GroupFunctor.Rep G) where
  app := constantComponent X (repTensorRight k G)
  naturality := constantNaturality X (repTensorRight k G)
  naturality_id := fun I V => (Category.id_comp _).trans ((Cat.eqToHom_app _ _
    ((bettiPowersFunctor.{0} X (EndRep k G)).map_id I.as) _).trans ((eqToHom_refl _ _).trans
      (CategoryTheory.Functor.map_id (constantComponent X (repTensorRight k G) I) V).symm))
  naturality_comp := fun {I _ K} f g V => by
    refine (Category.id_comp _).trans ((Cat.eqToHom_app _ _
      ((bettiPowersFunctor.{0} X (EndRep k G)).map_comp f.as g.as) _).trans
      ((eqToHom_refl _ _).trans ?_))
    refine Eq.symm ((congrArg₂ _
      (CategoryTheory.Functor.map_id (constantComponent X (repTensorRight k G) K) _)
      (Category.id_comp _)).trans ?_)
    exact (Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _)
  monoidal := constantComponentMonoidal X (repTensorRight k G)
  naturality_isMonoidal := isMonoidal_constantNaturality X (repTensorRight k G)

variable {k G X}

/-- Characterisation: the Hecke functors of the model are `H(V, c)(x) = c ⊗ V`, with the
`G`-action of `V`.
See more: agkrrv-restricted-variation, §9.8.1, unnumbered.
Catalogue: rt-def-finite-monodromy-subcategory-c-fin-mon-qcoh-module-category. -/
theorem repTensorBettiAction_heckeFunctor_obj (V c : GroupFunctor.Rep G)
    (x : FundamentalGroupoid X) :
    Nonempty ((((repTensorBettiAction k G X).heckeFunctor.obj V).obj c).obj x ≅ c ⊗ V) :=
  ⟨Iso.refl _⟩

/-- Non-instance: in the model for the multiplicative group, the Hecke transform of the unit by the
standard representation is not the unit: `H(std, 𝟙)(x) ≅ std ≇ 𝟙`. (If `heckeFunctor` forgot the
`G`-action of `V`, it would be `𝟙 ⊗ triv ≅ 𝟙`.)
See more: agkrrv-restricted-variation, §9.8.1, unnumbered.
Catalogue: rt-def-finite-monodromy-subcategory-c-fin-mon-qcoh-module-category. -/
theorem not_repTensorBettiAction_heckeFunctor_standard_unit_iso [Nontrivial k]
    (x : FundamentalGroupoid X) :
    ¬ Nonempty ((((repTensorBettiAction k (GroupFunctor.unitsFunctor k) X).heckeFunctor.obj
      ⟨k, GroupFunctor.weight k 1⟩).obj (𝟙_ _)).obj x ≅ 𝟙_ _) := by
  rintro ⟨e⟩
  obtain ⟨i⟩ := repTensorBettiAction_heckeFunctor_obj (X := X)
    (⟨k, GroupFunctor.weight k 1⟩ : GroupFunctor.Rep (GroupFunctor.unitsFunctor k)) (𝟙_ _) x
  refine zero_ne_one (α := ℤ) (GroupFunctor.weight_eq_of_iso (m := 0) (n := 1) (𝟙_ _) ?_
    (e.symm ≪≫ i ≪≫ λ_ _))
  intro R t y
  rw [zpow_zero, Units.val_one, one_smul]
  rfl

end BettiModel

section Nilp

variable {R : Type u₁} [Category.{v₁} R] {A : Type u₃} [Category.{v} A] {Λ : Type w} {X : Type u₄}
  [TopologicalSpace X]

/-- Characterisation: with `L = ⊤` (no lisse condition) a nilpotent sheaf is
Hecke-finite-monodromic exactly when all its Hecke transforms have nilpotent values.
See more: agkrrv-restricted-variation, (18.7), §18.3.3.
Catalogue: rt-def-hecke-finite-monodromic-subcategory-shv-all-nilp. -/
theorem heckeFiniteMonodromic_top_iff (SS : A → Set Λ) (N : Set Λ)
    (H : R ⥤ A ⥤ FundamentalGroupoid X ⥤ A)
    (F : (nilpotentSheaves SS N).FullSubcategory) :
    heckeFiniteMonodromic SS N H ⊤ F ↔ ∀ V x, SS (((H.obj V).obj F.obj).obj x) ⊆ N :=
  ⟨fun h V x => (h V).2 x, fun h V => ⟨trivial, h V⟩⟩

/-- Degenerate: if the nilpotent cone is the whole cotangent space, a sheaf is
Hecke-finite-monodromic exactly when it is Hecke-lisse.
See more: agkrrv-restricted-variation, (18.7), §18.3.3.
Catalogue: rt-def-hecke-finite-monodromic-subcategory-shv-all-nilp. -/
theorem heckeFiniteMonodromic_univ_iff (SS : A → Set Λ)
    (H : R ⥤ A ⥤ FundamentalGroupoid X ⥤ A)
    (L : ObjectProperty (FundamentalGroupoid X ⥤ A))
    (F : (nilpotentSheaves SS Set.univ).FullSubcategory) :
    heckeFiniteMonodromic SS Set.univ H L F ↔ heckeLisse H L F.obj :=
  ⟨fun h V => (h V).1, fun h V => ⟨h V, fun _ => Set.subset_univ _⟩⟩

end Nilp

end GeometricLanglands

end
