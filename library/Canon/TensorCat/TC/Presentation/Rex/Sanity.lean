/-
Tests for the bicategory of finite families of finitely cocomplete linear categories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Cells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Deligne
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Unit
import Canon.TensorCat.DeligneKelly.Sanity
import Canon.TensorCat.TC.Presentation.Rex
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.SmallComplete

/-!
# Tests for `RexOp` and `RexOp.proj`

## Families and their members

* there are families of every length; the category of finitely generated modules over a
  commutative ring is a member (`fgModules`); the category of all modules is equivalent to no
  member; every member has a zero object and cokernels.

## 1-cells

* a coordinate of a 1-cell is a functor of the variables that are sent to it, and only one functor,
  so no 1-cell from one category to a family of two categories is a diagonal;
* for no, one and two variables, the 1-cells to one category that use all the variables are the
  objects, the right exact linear functors and the functors right exact and linear in each variable;
* examples and non-examples: the tensor product of vector spaces is a 1-cell; the projection
  `(M, N) ↦ M` does not use `N` additively; the torsion functor of a domain is linear and not right
  exact; a functor that changes the action of the scalars is right exact and not linear;
* the 1-cells that use only one variable factor through the projection to this variable.

## 2-cells

* they are the families of natural transformations between the coordinates, as functors of the
  variables that are sent to them: the morphisms of objects for no variable, all natural
  transformations for one and two variables; some are not invertible, and there are none between
  different maps of indices;
* they are whiskered as natural transformations are.

## The bicategory of finitely cocomplete linear categories and its tensor product

* `CategoryTheory.RexCat k` is the part of `RexOp k` of the one-member families and the 1-cells that
  use the variable;
* a Deligne–Kelly product is a universal 1-cell of two variables, the tensor product of vector
  spaces is one, and the line is a universal 1-cell of no variable: the category of
  finite-dimensional vector spaces is the unit.

## The projection to pointed finite sets

* it sends a family with `n` members to `{*, 1, …, n}`, the projections of a family to the maps that
  keep one point, and the tensor product to the map that sends both points to one point.
-/

namespace ComparisonTheorems.TCPresentation

namespace RexOpSanity

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open RexOp

attribute [local instance 2000] Bicategory.toCategoryStruct Bicategory.homCategory

variable {k : Type w} [CommRing k]

/-! ### Families and their members -/

/-- There are families with any number of members, in particular an empty one. -/
theorem exists_size_eq (n : ℕ) : ∃ X : RexOp.{w} k, X.size = n :=
  ⟨⟨n, fun _ => fgModules k⟩, rfl⟩

/-- No member of a family is equivalent to the category of all modules over a nonzero ring, which is
not essentially small. -/
theorem not_nonempty_equivalence_moduleCat [Nontrivial k] (X : RexOp.{w} k) (i : Fin X.size) :
    ¬ Nonempty ((X.cat i : Type (w + 1)) ≌ ModuleCat.{w} k) := by
  rintro ⟨e⟩
  have e' : SmallModel.{w} (X.cat i : Type (w + 1)) ≌ ModuleCat.{w} k :=
    (equivSmallModel _).symm.trans e
  have : HasProducts.{w} (SmallModel.{w} (X.cat i : Type (w + 1))) := fun J =>
    Adjunction.hasLimitsOfShape_of_equivalence e'.functor
  have h : 𝟙 (ModuleCat.of k k) = 0 := e'.inverse.map_injective (Subsingleton.elim _ _)
  exact one_ne_zero (congrArg (fun g => g.hom (1 : k)) h)

/-- Every member of a family has a zero object and cokernels. -/
theorem hasZeroObject_hasCokernels (X : RexOp.{w} k) (i : Fin X.size) :
    HasZeroObject (X.cat i : Type (w + 1)) ∧ HasCokernels (X.cat i : Type (w + 1)) :=
  ⟨hasZeroObject_of_hasInitial_object, inferInstance⟩

/-! ### 1-cells -/

/-- The identity 1-cell has the identity map of indices and the identity functor. -/
theorem id_index_functor (X : RexOp.{w} k) :
    (∀ i, (𝟙 X : X ⟶ X).index i = some i) ∧ (𝟙 X : X ⟶ X).functor = 𝟭 X.total :=
  ⟨fun _ => rfl, rfl⟩

/-- The composite of two 1-cells sends an index first with the first map and then, unless this is
the base point, with the second map; its functor is the composite of the functors. -/
theorem comp_index_functor {X Y Z : RexOp.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (∀ i, (f ≫ g).index i = (f.index i).bind g.index) ∧
      (f ≫ g).functor = f.functor ⋙ g.functor :=
  ⟨fun _ => rfl, rfl⟩

/-- The `j`-th coordinate of the value of a 1-cell depends only on the variables whose index is sent
to `j`. -/
theorem functor_obj_congr {X Y : RexOp.{w} k} (f : X ⟶ Y) (j : Fin Y.size) (x x' : X.total)
    (h : ∀ i, f.index i = some j → x i = x' i) : f.functor.obj x j = f.functor.obj x' j :=
  Hom.functor_obj_congr f j h

/-- The `j`-th coordinate of a 1-cell is a functor of the variables whose index is sent to `j`, and
this functor is unique. -/
theorem existsUnique_functor {X Y : RexOp.{w} k} (f : X ⟶ Y) (j : Fin Y.size) :
    ∃! G : (∀ i : {i : Fin X.size // f.index i = some j}, X.cat i.1) ⥤ Y.cat j,
      f.functor ⋙ Pi.eval _ j = Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val ⋙ G := by
  obtain ⟨G, -, hG⟩ := f.2 j
  refine ⟨G, hG, fun G' hG' => ?_⟩
  have h := fun i => nonempty_cat X i
  let S : (∀ i : {i : Fin X.size // f.index i = some j}, X.cat i.1) ⥤ X.total :=
    Functor.pi' fun i => if hi : f.index i = some j then Pi.eval (fun i :
      {i : Fin X.size // f.index i = some j} => (X.cat i.1 : Type (w + 1))) ⟨i, hi⟩ else
        (Functor.const _).obj (h i).some
  have hS : S ⋙ Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val = 𝟭 _ :=
    Functor.pi_ext _ _ fun i => dif_pos i.2
  exact (congrArg (· ⋙ G') hS).symm.trans ((congrArg (S ⋙ ·) (hG'.symm.trans hG)).trans
    (congrArg (· ⋙ G) hS))

/-- In every variable whose index is sent to `j`, the `j`-th coordinate of a 1-cell is additive,
linear and right exact. -/
theorem additive_linear_preservesFiniteColimits_single {X Y : RexOp.{w} k} (f : X ⟶ Y)
    {i : Fin X.size} {j : Fin Y.size} (hi : f.index i = some j) (x : X.total) :
    (PrTensor.single x i ⋙ f.functor ⋙ Pi.eval (fun j => (Y.cat j : Type (w + 1))) j).Additive ∧
      (PrTensor.single x i ⋙ f.functor ⋙ Pi.eval (fun j => (Y.cat j : Type (w + 1))) j).Linear k ∧
        PreservesFiniteColimits
          (PrTensor.single x i ⋙ f.functor ⋙ Pi.eval (fun j => (Y.cat j : Type (w + 1))) j) :=
  Hom.rexFunctors_single_comp f hi x

/-- There is no diagonal: a 1-cell from one category to a family of two categories has a constant
coordinate. -/
theorem exists_forall_functor_obj_eq {C D E : RexCat.{w, w, w + 1} k} (f : one C ⟶ pair D E) :
    (∃ d : D, ∀ x, f.functor.obj x (0 : Fin 2) = d) ∨
      ∃ e : E, ∀ x, f.functor.obj x (1 : Fin 2) = e := by
  by_cases h : f.index (0 : Fin 1) = some (0 : Fin 2)
  · refine Or.inr ⟨f.functor.obj (fun _ => ⊥_ (C : Type (w + 1))) (1 : Fin 2), fun x => ?_⟩
    refine Hom.functor_obj_congr f (1 : Fin 2) fun i hi => ?_
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [h] at hi
    exact absurd (Option.some_injective _ hi) (by decide)
  · refine Or.inl ⟨f.functor.obj (fun _ => ⊥_ (C : Type (w + 1))) (0 : Fin 2), fun x => ?_⟩
    refine Hom.functor_obj_congr f (0 : Fin 2) fun i hi => ?_
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    exact absurd hi h

/-- The 1-cells from the empty family to a category are its objects. -/
theorem existsUnique_toObj_eq {D : RexCat.{w, w, w + 1} k} (d : D) :
    ∃! f : empty k ⟶ one D, Hom.toObj f = d :=
  ⟨Hom.ofObj d, rfl, fun f hf => by rw [← Hom.ofObj_toObj f, hf]⟩

/-- The functor of a 1-cell between two categories that sends the index to the index is additive,
linear and preserves finite colimits. -/
theorem additive_linear_preservesFiniteColimits_toFunctor {C D : RexCat.{w, w, w + 1} k}
    (f : one C ⟶ one D) (hf : f.index (0 : Fin 1) = some (0 : Fin 1)) :
    (Hom.toFunctor f).Additive ∧ (Hom.toFunctor f).Linear k ∧
      PreservesFiniteColimits (Hom.toFunctor f) :=
  Hom.rexFunctors_toFunctor f hf

/-- Every additive and linear functor that preserves finite colimits is the functor of exactly one
1-cell between its source and its target that sends the index to the index. -/
theorem existsUnique_toFunctor_eq {C D : RexCat.{w, w, w + 1} k} (F : C ⥤ D)
    (hF : F.Additive ∧ F.Linear k ∧ PreservesFiniteColimits F) :
    ∃! f : one C ⟶ one D, f.index (0 : Fin 1) = some (0 : Fin 1) ∧ Hom.toFunctor f = F := by
  refine ⟨Hom.ofFunctor F hF, ⟨rfl, rfl⟩, fun f hf => ?_⟩
  obtain ⟨hf₁, rfl⟩ := hf
  exact (Hom.ofFunctor_toFunctor f hf₁).symm

/-- The functor of two variables of a 1-cell from a family of two categories to a category that
sends both indices to the index of the target is additive, linear and right exact in each variable.
-/
theorem additive_linear_preservesFiniteColimits_toBifunctor {A B D : RexCat.{w, w, w + 1} k}
    (f : pair A B ⟶ one D) (hf : ∀ i, f.index i = some (0 : Fin 1)) :
    (∀ a, ((Hom.toBifunctor f).obj a).Additive ∧ ((Hom.toBifunctor f).obj a).Linear k ∧
        PreservesFiniteColimits ((Hom.toBifunctor f).obj a)) ∧
      ∀ b, ((Hom.toBifunctor f).flip.obj b).Additive ∧
        ((Hom.toBifunctor f).flip.obj b).Linear k ∧
          PreservesFiniteColimits ((Hom.toBifunctor f).flip.obj b) :=
  Hom.rexBifunctors_toBifunctor f hf

/-- Every functor of two variables that is additive, linear and right exact in each variable is, up
to isomorphism, the functor of two variables of a 1-cell that sends both indices to the index of the
target. -/
theorem exists_toBifunctor_iso {A B D : RexCat.{w, w, w + 1} k} (T : A ⥤ B ⥤ D)
    (h₁ : ∀ a, (T.obj a).Additive ∧ (T.obj a).Linear k ∧ PreservesFiniteColimits (T.obj a))
    (h₂ : ∀ b, (T.flip.obj b).Additive ∧ (T.flip.obj b).Linear k ∧
      PreservesFiniteColimits (T.flip.obj b)) :
    ∃ f : pair A B ⟶ one D, (∀ i, f.index i = some (0 : Fin 1)) ∧
      Nonempty (Hom.toBifunctor f ≅ T) :=
  ⟨Hom.ofBifunctor T ⟨h₁, h₂⟩, fun _ => rfl, ⟨Hom.toBifunctorOfBifunctorIso T ⟨h₁, h₂⟩⟩⟩

/-- The tensor product of finite-dimensional vector spaces is a 1-cell that sends both indices to
the index of the target. -/
theorem exists_toBifunctor_tensor_iso (K : Type w) [Field K] :
    ∃ f : pair (fgModules K) (fgModules K) ⟶ one (fgModules K),
      (∀ i, f.index i = some (0 : Fin 1)) ∧
        Nonempty (Hom.toBifunctor f ≅ Functor.curry.obj (tensor (FGModuleCat.{w} K))) :=
  have h := TensorCat.fgModuleCat_isRightExactBilinear_curry_tensor K
  exists_toBifunctor_iso _ h.1 h.2

/-- The projection `(M, N) ↦ M` of two copies of the category of finitely generated modules over a
nonzero ring is not the functor of a 1-cell that sends both indices to the index of the target: it
is not additive in `N`. -/
theorem not_exists_toBifunctor_obj_iso_fst [Nontrivial k] :
    ¬ ∃ f : pair (fgModules k) (fgModules k) ⟶ one (fgModules k),
      (∀ i, f.index i = some (0 : Fin 1)) ∧
        ∀ M N : FGModuleCat.{w} k, Nonempty (((Hom.toBifunctor f).obj M).obj N ≅ M) := by
  rintro ⟨f, hf, h⟩
  have := ((Hom.rexBifunctors_toBifunctor f hf).1 (FGModuleCat.of k k)).1
  obtain ⟨e⟩ := h (FGModuleCat.of k k) (FGModuleCat.of k PUnit)
  have h₀ : IsZero (FGModuleCat.of k PUnit.{w + 1}) :=
    (IsZero.iff_id_eq_zero _).2 (FGModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  have h₁ : IsZero (FGModuleCat.of k k) := (Functor.map_isZero _ h₀).of_iso e.symm
  exact one_ne_zero (congrArg (fun g => g.hom.hom (1 : k)) ((IsZero.iff_id_eq_zero _).1 h₁))

/-- For an element `t` of a noetherian ring `k`, the functor that sends a finitely generated module
`M` to the submodule of the elements `m` with `t m = 0`. -/
noncomputable def torsion (k : Type w) [CommRing k] [IsNoetherianRing k] (t : k) :
    FGModuleCat.{w} k ⥤ FGModuleCat.{w} k where
  obj M := FGModuleCat.of k (LinearMap.ker (LinearMap.lsmul k M t))
  map f := FGModuleCat.ofHom (f.hom.hom.restrict fun m hm => by
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at hm ⊢
    rw [← map_smul, hm, map_zero])

/-- The functor `torsion k t` is additive and linear. -/
theorem additive_linear_torsion [IsNoetherianRing k] (t : k) :
    (torsion k t).Additive ∧ (torsion k t).Linear k :=
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩

/-- For a domain that is not a field the functor `torsion k t`, with `t` neither zero nor a unit, is
not the functor of a 1-cell that sends the index to the index: it is not right exact, since it sends
the quotient map from `k` to `k / t k` to a map from `0` to `k / t k`. -/
theorem not_exists_toFunctor_eq_torsion [IsDomain k] [IsNoetherianRing k] (t : k) (ht : t ≠ 0)
    (ht' : ¬ IsUnit t) :
    ¬ ∃ f : one (fgModules k) ⟶ one (fgModules k), f.index (0 : Fin 1) = some (0 : Fin 1) ∧
      Hom.toFunctor f = torsion k t := by
  rintro ⟨f, hf, h⟩
  have hl := (Hom.rexFunctors_toFunctor f hf).2.2
  rw [h] at hl
  let q : FGModuleCat.of k k ⟶ FGModuleCat.of k (k ⧸ Ideal.span {t}) :=
    FGModuleCat.ofHom (Submodule.mkQ (Ideal.span {t}))
  have hq : Epi q := ConcreteCategory.epi_of_surjective q (Submodule.mkQ_surjective _)
  have h₁ : Epi ((torsion k t).map q) := preserves_epi_of_preservesColimit (torsion k t) q
  have h₂ : (torsion k t).map q = 0 := FGModuleCat.hom_ext (LinearMap.ext fun m => by
    have hm : m = 0 := Subtype.ext ((mul_eq_zero.1 (LinearMap.mem_ker.1 m.2)).resolve_left ht)
    rw [hm, map_zero, map_zero])
  have h₃ : IsZero ((torsion k t).obj (FGModuleCat.of k (k ⧸ Ideal.span {t}))) :=
    IsZero.of_epi_eq_zero _ h₂
  have h₄ : (Submodule.Quotient.mk 1 : k ⧸ Ideal.span {t}) ∈
      LinearMap.ker (LinearMap.lsmul k (k ⧸ Ideal.span {t}) t) := by
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton.2 ⟨1, rfl⟩
  have h₅ : (⟨_, h₄⟩ : LinearMap.ker (LinearMap.lsmul k (k ⧸ Ideal.span {t}) t)) = 0 :=
    congrArg (fun g => g.hom.hom ⟨_, h₄⟩) ((IsZero.iff_id_eq_zero _).1 h₃)
  have h₆ : (1 : k) ∈ Ideal.span {t} :=
    (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val h₅)
  exact ht' (isUnit_of_dvd_one (Ideal.mem_span_singleton.1 h₆))

/-- The category of finitely generated modules over a commutative ring `k`, where the scalars act on
the morphisms through an endomorphism `σ` of `k`. -/
noncomputable abbrev twist (k : Type w) [CommRing k] (σ : k →+* k) : RexCat.{w, w, w + 1} k where
  carrier := FGModuleCat.{w} k
  linear :=
    { homModule X Y := Module.compHom (X ⟶ Y) σ
      smul_comp _ _ _ r f g := Linear.smul_comp _ _ _ (σ r) f g
      comp_smul _ _ _ f r g := Linear.comp_smul _ _ _ f (σ r) g }

/-- The identity functor of the category of finitely generated modules, seen as a functor to the
same category with the action of the scalars through `σ`. -/
noncomputable abbrev toTwist (k : Type w) [CommRing k] (σ : k →+* k) : fgModules k ⥤ twist k σ :=
  𝟭 (FGModuleCat.{w} k)

/-- The functor `toTwist k σ` is additive and preserves finite colimits. -/
theorem additive_preservesFiniteColimits_toTwist (σ : k →+* k) :
    (toTwist k σ).Additive ∧ PreservesFiniteColimits (toTwist k σ) :=
  ⟨⟨rfl⟩, inferInstanceAs (PreservesFiniteColimits (𝟭 (FGModuleCat.{w} k)))⟩

/-- If `σ` is not the identity, the functor `toTwist k σ` is not the functor of a 1-cell that sends
the index to the index: it is not linear. -/
theorem not_exists_toFunctor_eq_toTwist (σ : k →+* k) (hσ : σ ≠ RingHom.id k) :
    ¬ ∃ f : one (fgModules k) ⟶ one (twist k σ), f.index (0 : Fin 1) = some (0 : Fin 1) ∧
      Hom.toFunctor f = toTwist k σ := by
  rintro ⟨f, hf, h⟩
  have hl := (Hom.rexFunctors_toFunctor f hf).2.1
  rw [h] at hl
  refine hσ (RingHom.ext fun r => ?_)
  have h' : r • (1 : k) = σ r • (1 : k) := congrArg
    (fun g : FGModuleCat.of k k ⟶ FGModuleCat.of k k => g.hom.hom (1 : k))
      (hl.map_smul (𝟙 (FGModuleCat.of k k)) r)
  simpa using h'.symm

/-- The 1-cells from a family to a category that send the `i`-th index to the index of the target
and the others to the base point are the composites of the projection of the family to its `i`-th
member with the right exact linear functors from this member. -/
theorem existsUnique_proj_comp_eq (X : RexOp.{w} k) (i : Fin X.size) {D : RexCat.{w, w, w + 1} k}
    (g : X ⟶ one D) (hg : ∀ j, g.index j = if j = i then some (0 : Fin 1) else none) :
    ∃! h : one (X.cat i) ⟶ one D,
      h.index (0 : Fin 1) = some (0 : Fin 1) ∧ Hom.proj X i ≫ h = g :=
  Hom.existsUnique_proj_comp_eq i g hg

/-- A 1-cell is determined by its composites with the projections of its target to its members. -/
theorem hom_ext_proj {X Y : RexOp.{w} k} {f g : X ⟶ Y}
    (h : ∀ j, f ≫ Hom.proj Y j = g ≫ Hom.proj Y j) : f = g :=
  Hom.ext_proj h

/-! ### 2-cells -/

/-- Two 1-cells with a 2-cell between them have the same map of indices. -/
theorem index_eq_of_hom {X Y : RexOp.{w} k} {f g : X ⟶ Y} (η : f ⟶ g) : f.index = g.index :=
  η.2

/-- Every 2-cell comes from exactly one family of natural transformations between the functors of
the variables whose index is sent to `j`, one for every `j`. -/
theorem existsUnique_natTrans {X Y : RexOp.{w} k} {α : Fin X.size → Option (Fin Y.size)}
    {G G' : ∀ j : Fin Y.size, (∀ i : {i : Fin X.size // α i = some j}, X.cat i.1) ⥤ Y.cat j}
    {hG : ∀ j, IsRightExactMultilinear k (G j)} {hG' : ∀ j, IsRightExactMultilinear k (G' j)}
    (η : Hom.ofFamily α G hG ⟶ Hom.ofFamily α G' hG') (j : Fin Y.size) :
    ∃! θ : G j ⟶ G' j, ∀ x : X.total, η.natTrans.app x j = θ.app fun i => x i.1 :=
  Hom.existsUnique_natTrans_ofFamily η j

/-- Every such family of natural transformations gives exactly one 2-cell. -/
theorem existsUnique_hom_of_natTrans {X Y : RexOp.{w} k} {α : Fin X.size → Option (Fin Y.size)}
    {G G' : ∀ j : Fin Y.size, (∀ i : {i : Fin X.size // α i = some j}, X.cat i.1) ⥤ Y.cat j}
    {hG : ∀ j, IsRightExactMultilinear k (G j)} {hG' : ∀ j, IsRightExactMultilinear k (G' j)}
    (θ : ∀ j, G j ⟶ G' j) : ∃! η : Hom.ofFamily α G hG ⟶ Hom.ofFamily α G' hG',
      ∀ (x : X.total) (j : Fin Y.size), η.natTrans.app x j = (θ j).app fun i => x i.1 :=
  ⟨⟨NatTrans.pi' fun j => Functor.whiskerLeft (Pi.comap _ Subtype.val) (θ j), rfl⟩,
    fun _ _ => rfl, fun _ h => hom₂_ext (NatTrans.ext (funext fun x => funext fun j => h x j))⟩

/-- The 2-cells between two 1-cells from the empty family to a category are the morphisms between
their objects. -/
theorem existsUnique_hom_ofObj {D : RexCat.{w, w, w + 1} k} {d d' : D} (a : d ⟶ d') :
    ∃! η : (Hom.ofObj d : empty k ⟶ one D) ⟶ Hom.ofObj d',
      η.natTrans.app (fun i => i.elim0) (0 : Fin 1) = a :=
  Hom.existsUnique_toObj (Hom.ofObj d) (Hom.ofObj d') a

/-- The 2-cells between two 1-cells between categories with the same map of indices are the natural
transformations between their functors. -/
theorem existsUnique_hom_toFunctor {C D : RexCat.{w, w, w + 1} k} {f g : one C ⟶ one D}
    (h : f.index = g.index) (θ : Hom.toFunctor f ⟶ Hom.toFunctor g) :
    ∃! η : f ⟶ g, ∀ c : C, η.natTrans.app (fun _ => c) (0 : Fin 1) = θ.app c :=
  Hom.existsUnique_toFunctor h θ

/-- The 2-cells between two 1-cells from a family of two categories to a category with the same map
of indices are the natural transformations between their functors of two variables. -/
theorem existsUnique_hom_toBifunctor {A B D : RexCat.{w, w, w + 1} k} {f g : pair A B ⟶ one D}
    (h : f.index = g.index) (θ : Hom.toBifunctor f ⟶ Hom.toBifunctor g) :
    ∃! η : f ⟶ g, ∀ (a : A) (b : B),
      η.natTrans.app ((Hom.pairFunctor A B).obj (a, b)) (0 : Fin 1) = (θ.app a).app b :=
  Hom.existsUnique_toBifunctor h θ

/-- Over a nonzero ring there is a 2-cell that is not invertible: the zero map of a nonzero module.
-/
theorem exists_not_isIso [Nontrivial k] :
    ∃ (f : empty k ⟶ one (fgModules k)) (η : f ⟶ f), ¬ IsIso η := by
  obtain ⟨η, hη, -⟩ := existsUnique_hom_ofObj (D := fgModules k) (0 : FGModuleCat.of k k ⟶ _)
  refine ⟨_, η, fun h => ?_⟩
  let b : FGModuleCat.of k k ⟶ FGModuleCat.of k k :=
    (inv η).natTrans.app (fun i => i.elim0) (0 : Fin 1)
  have h₁ : 0 ≫ b = 𝟙 (FGModuleCat.of k k) := (congrArg (· ≫ b) hη.symm).trans
    (congrFun (NatTrans.congr_app (congrArg Hom₂.natTrans (IsIso.hom_inv_id η)) _) (0 : Fin 1))
  rw [zero_comp] at h₁
  exact zero_ne_one (congrArg (fun g => g.hom.hom (1 : k)) h₁)

/-- The whiskering of a 2-cell `η` with a 1-cell `f` before it has the components of `η` at the
values of `f`, and the whiskering with a 1-cell `h` after it has the images under `h` of the
components. -/
theorem whisker_natTrans_app {W X Y Z : RexOp.{w} k} (f : W ⟶ X) {g g' : X ⟶ Y} (η : g ⟶ g')
    (h : Y ⟶ Z) :
    (∀ x, (Bicategory.whiskerLeft f η).natTrans.app x = η.natTrans.app (f.functor.obj x)) ∧
      ∀ x, (Bicategory.whiskerRight η h).natTrans.app x = h.functor.map (η.natTrans.app x) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-! ### The bicategory of finitely cocomplete linear categories -/

/-- A right exact linear functor between two finitely cocomplete linear categories, as a 1-cell
between the one-member families. -/
def ofRex {C D : RexCat.{w, w, w + 1} k} (F : C ⟶ D) : one C ⟶ one D :=
  Hom.ofFunctor F.functor ⟨F.additive, F.linear, F.preservesFiniteColimits⟩

/-- The identities and the composites of `CategoryTheory.RexCat k` are those of `RexOp k`. -/
theorem ofRex_id_comp {C D E : RexCat.{w, w, w + 1} k} (F : C ⟶ D) (G : D ⟶ E) :
    ofRex (𝟙 C) = 𝟙 (one C) ∧ ofRex (F ≫ G) = ofRex F ≫ ofRex G :=
  ⟨Hom.ofFunctor_toFunctor (𝟙 (one C)) rfl, rfl⟩

/-- The 1-cells between one-member families that send the index to the index are the 1-cells of
`CategoryTheory.RexCat k`. -/
theorem existsUnique_ofRex_eq {C D : RexCat.{w, w, w + 1} k} (f : one C ⟶ one D)
    (hf : f.index (0 : Fin 1) = some (0 : Fin 1)) : ∃! F : C ⟶ D, ofRex F = f := by
  obtain ⟨h₁, h₂, h₃⟩ := Hom.rexFunctors_toFunctor f hf
  refine ⟨{ functor := Hom.toFunctor f }, Hom.ofFunctor_toFunctor f hf, ?_⟩
  rintro ⟨⟨F⟩⟩ rfl
  rfl

/-- The 2-cells of `CategoryTheory.RexCat k` are the 2-cells between these 1-cells. -/
theorem existsUnique_hom_ofRex {C D : RexCat.{w, w, w + 1} k} {F G : C ⟶ D} (η : F ⟶ G) :
    ∃! θ : ofRex F ⟶ ofRex G,
      ∀ c : C, θ.natTrans.app (fun _ => c) (0 : Fin 1) = NatTrans.app (F := F.functor) η c :=
  Hom.existsUnique_toFunctor (f := ofRex F) (g := ofRex G) rfl η

/-! ### The tensor product and the unit -/

/-- The universal functor of a Deligne–Kelly product `P` of `A` and `B` is a universal 1-cell: every
1-cell from the family of `A` and `B` to a category `D` that sends both indices to the index of `D`
is, up to isomorphism, its composite with a right exact linear functor from `P` to `D`. -/
theorem exists_ofBifunctor_comp_iso {A B P D : RexCat.{w, w, w + 1} k} {T : A ⥤ B ⥤ P}
    (hT : TensorCat.IsDeligneKellyProduct k T) (g : pair A B ⟶ one D)
    (hg : ∀ i, g.index i = some (0 : Fin 1)) :
    ∃ h : one P ⟶ one D, h.index (0 : Fin 1) = some (0 : Fin 1) ∧
      Nonempty (Hom.ofBifunctor T hT.rexBifunctor ≫ h ≅ g) :=
  RexOp.exists_ofBifunctor_comp_iso hT g hg

/-- The factorization of `exists_ofBifunctor_comp_iso` is unique up to exactly one isomorphism. -/
theorem existsUnique_whiskerLeftIso_eq {A B P D : RexCat.{w, w, w + 1} k} {T : A ⥤ B ⥤ P}
    (hT : TensorCat.IsDeligneKellyProduct k T) (h h' : one P ⟶ one D)
    (hh : h.index (0 : Fin 1) = some (0 : Fin 1)) (hh' : h'.index (0 : Fin 1) = some (0 : Fin 1))
    (β : Hom.ofBifunctor T hT.rexBifunctor ≫ h ≅ Hom.ofBifunctor T hT.rexBifunctor ≫ h') :
    ∃! θ : h ≅ h', Bicategory.whiskerLeftIso (Hom.ofBifunctor T hT.rexBifunctor) θ = β :=
  RexOp.existsUnique_ofBifunctor_whiskerLeftIso_eq hT h h' hh hh' β

/-- The tensor product of finite-dimensional vector spaces is a universal 1-cell of two variables.
-/
theorem exists_tensor_comp_iso {K : Type w} [Field K] {D : RexCat.{w, w, w + 1} K}
    (g : pair (fgModules K) (fgModules K) ⟶ one D) (hg : ∀ i, g.index i = some (0 : Fin 1)) :
    ∃ h : one (fgModules K) ⟶ one D, h.index (0 : Fin 1) = some (0 : Fin 1) ∧
      Nonempty (Hom.ofBifunctor (A := fgModules K) (B := fgModules K) (D := fgModules K)
        (Functor.curry.obj (tensor (FGModuleCat.{w} K)))
          (TensorCat.fgModuleCat_isRightExactBilinear_curry_tensor K) ≫ h ≅ g) :=
  exists_ofBifunctor_comp_iso
    (TensorCat.DeligneKellySanity.isDeligneKellyProduct_tensor_fgModuleCat K) g hg

/-- The category of finite-dimensional vector spaces over a field is the unit: every 1-cell from the
empty family to a category `D` is, up to isomorphism, the composite of the line with a right exact
linear functor to `D`, and the 2-cells between two such composites are the 2-cells between the
functors. -/
theorem exists_lineHom_comp_iso {K : Type w} [Field K] {D : RexCat.{w, w, w + 1} K} :
    (∀ g : empty K ⟶ one D, ∃ h : one (fgModules K) ⟶ one D,
      h.index (0 : Fin 1) = some (0 : Fin 1) ∧ Nonempty (lineHom K ≫ h ≅ g)) ∧
    ∀ h h' : one (fgModules K) ⟶ one D, h.index (0 : Fin 1) = some (0 : Fin 1) →
      h'.index (0 : Fin 1) = some (0 : Fin 1) → ∀ β : lineHom K ≫ h ⟶ lineHom K ≫ h',
        ∃! θ : h ⟶ h', Bicategory.whiskerLeft (lineHom K) θ = β :=
  ⟨RexOp.exists_lineHom_comp_iso, RexOp.existsUnique_lineHom_whiskerLeft_eq⟩

/-! ### The projection to pointed finite sets -/

/-- The projection sends a family with `n` members to the pointed set with `n` points other than the
base point. -/
theorem proj_obj {n : ℕ} (C : Fin n → RexCat.{w, w, w + 1} k) :
    ((RexOp.proj k).obj ⟨n, C⟩).as = InfinityCat.FinPtd.of n :=
  rfl

/-- The projection sends the projection of a family to its `i`-th member to the map that sends `i`
to the one point of the target and the other points to the base point. -/
theorem proj_map_proj (X : RexOp.{w} k) (i : Fin X.size) :
    ((RexOp.proj k).map (Hom.proj X i)).as = fun j => if j = i then some (0 : Fin 1) else none :=
  rfl

/-- The projection sends the functors of two variables to the map that sends both points to one
point. -/
theorem proj_map_ofBifunctor {A B D : RexCat.{w, w, w + 1} k} (T : A ⥤ B ⥤ D)
    (hT : TensorCat.rexBifunctors k A B D T) :
    ((RexOp.proj k).map (Hom.ofBifunctor T hT)).as = fun _ => some (0 : Fin 1) :=
  rfl

end RexOpSanity

end ComparisonTheorems.TCPresentation
