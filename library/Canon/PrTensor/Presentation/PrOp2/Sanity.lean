/-
Tests for the bicategory of finite families of locally presentable linear categories.
-/
import Canon.Lemmas.PrTensor.PrOp2.Universal
import Canon.PrTensor.DeligneKelly.Sanity
import Canon.PrTensor.Operad.Sanity
import Canon.PrTensor.Presentation.PrOp2

/-!
# Tests for `PrOp2` and `PrOp2.proj`

## Families and their members

* there are families of every length; the category of vector spaces is a member (`vect`); the
  category of finite-dimensional vector spaces is equivalent to no member, since every member has
  all small colimits.

## 1-cells

* a coordinate of a 1-cell is a functor of the variables that are sent to it, and only one functor,
  so no 1-cell from one category to a family of two categories is a diagonal;
* for no, one and two variables, the 1-cells to one category that use all the variables are the
  objects, the cocontinuous linear functors and the functors cocontinuous and linear in each
  variable;
* examples and non-examples: the tensor product of vector spaces is a 1-cell; the projection
  `(V, W) ↦ V` does not use `W` additively; the functor of sequences of vectors is linear and not
  cocontinuous; complex conjugation of the scalars is cocontinuous and not linear;
* the 1-cells that use only one variable factor through the projection to this variable.

## 2-cells

* they are the families of natural transformations between the coordinates, as functors of the
  variables that are sent to them: the morphisms of objects for no variable, all natural
  transformations for one and two variables; some are not invertible, and there are none between
  different maps of indices;
* they are whiskered as natural transformations are.

## The bicategory of locally presentable linear categories and its tensor product

* `CategoryTheory.Pr k` is the part of `PrOp2 k` of the one-member families and the 1-cells that use
  the variable;
* a Deligne–Kelly product is a universal 1-cell of two variables, the tensor product of vector
  spaces is one, and the line is a universal 1-cell of no variable: the category of vector spaces is
  the unit.

## The simplicial set `PrOp k`

* it is made from the same families, 1-cells and composites, with the invertible 2-cells alone.

## The projection to pointed finite sets

* it sends a family with `n` members to `{*, 1, …, n}`, the projections of a family to the maps that
  keep one point, and the tensor product to the map that sends both points to one point.
-/

namespace PrTensor

namespace PrOp2Sanity

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

open PrOp2

attribute [local instance 2000] Bicategory.toCategoryStruct Bicategory.homCategory

variable {k : Type w} [Field k]

/-! ### Families and their members -/

/-- There are families with any number of members, in particular an empty one. -/
theorem exists_size_eq (n : ℕ) : ∃ X : PrOp2.{w} k, X.size = n :=
  ⟨⟨n, fun _ => vect k⟩, rfl⟩

/-- Every member of a family has all small colimits. -/
theorem hasColimitsOfSize_cat (X : PrOp2.{w} k) (i : Fin X.size) :
    HasColimitsOfSize.{w, w} (X.cat i) :=
  hasColimitsOfSize_carrier (X.cat i)

/-- No member of a family is equivalent to the category of finite-dimensional vector spaces. -/
theorem not_nonempty_equivalence_fgModuleCat (X : PrOp2.{w} k) (i : Fin X.size) :
    ¬ Nonempty ((X.cat i : Type (w + 1)) ≌ FGModuleCat.{w} k) :=
  OperadSanity.not_nonempty_equivalence_fgModuleCat k X i

/-! ### 1-cells -/

/-- The identity 1-cell has the identity map of indices and the identity functor. -/
theorem id_index_functor (X : PrOp2.{w} k) :
    (∀ i, (𝟙 X : X ⟶ X).index i = some i) ∧ (𝟙 X : X ⟶ X).functor = 𝟭 X.total :=
  ⟨fun _ => rfl, rfl⟩

/-- The composite of two 1-cells sends an index first with the first map and then, unless this is
the base point, with the second map; its functor is the composite of the functors. -/
theorem comp_index_functor {X Y Z : PrOp2.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (∀ i, (f ≫ g).index i = (f.index i).bind g.index) ∧
      (f ≫ g).functor = f.functor ⋙ g.functor :=
  ⟨fun _ => rfl, rfl⟩

/-- The `j`-th coordinate of the value of a 1-cell depends only on the variables whose index is sent
to `j`. -/
theorem functor_obj_congr {X Y : PrOp2.{w} k} (f : X ⟶ Y) (j : Fin Y.size) (x x' : X.total)
    (h : ∀ i, f.index i = some j → x i = x' i) : f.functor.obj x j = f.functor.obj x' j :=
  Hom.functor_obj_congr f j h

/-- The `j`-th coordinate of a 1-cell is a functor of the variables whose index is sent to `j`, and
this functor is unique. -/
theorem existsUnique_functor {X Y : PrOp2.{w} k} (f : X ⟶ Y) (j : Fin Y.size) :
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
linear and preserves small colimits. -/
theorem additive_linear_preservesColimits_single {X Y : PrOp2.{w} k} (f : X ⟶ Y) {i : Fin X.size}
    {j : Fin Y.size} (hi : f.index i = some j) (x : X.total) :
    (single x i ⋙ f.functor ⋙ Pi.eval (fun j => (Y.cat j : Type (w + 1))) j).Additive ∧
      (single x i ⋙ f.functor ⋙ Pi.eval (fun j => (Y.cat j : Type (w + 1))) j).Linear k ∧
        PreservesColimitsOfSize.{w, w}
          (single x i ⋙ f.functor ⋙ Pi.eval (fun j => (Y.cat j : Type (w + 1))) j) :=
  Hom.isCocontinuousLinear_single_comp f hi x

/-- There is no diagonal: a 1-cell from one category to a family of two categories has a constant
coordinate. -/
theorem exists_forall_functor_obj_eq {C D E : Pr.{w, w, w + 1} k} (f : one C ⟶ pair D E) :
    (∃ d : D, ∀ x, f.functor.obj x (0 : Fin 2) = d) ∨
      ∃ e : E, ∀ x, f.functor.obj x (1 : Fin 2) = e := by
  let c : C := (nonempty_carrier C).some
  by_cases h : f.index (0 : Fin 1) = some (0 : Fin 2)
  · refine Or.inr ⟨f.functor.obj (fun _ => c) (1 : Fin 2), fun x => ?_⟩
    refine Hom.functor_obj_congr f (1 : Fin 2) fun i hi => ?_
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [h] at hi
    exact absurd (Option.some_injective _ hi) (by decide)
  · refine Or.inl ⟨f.functor.obj (fun _ => c) (0 : Fin 2), fun x => ?_⟩
    refine Hom.functor_obj_congr f (0 : Fin 2) fun i hi => ?_
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    exact absurd hi h

/-- The 1-cells from the empty family to a category are its objects. -/
theorem existsUnique_toObj_eq {D : Pr.{w, w, w + 1} k} (d : D) :
    ∃! f : empty k ⟶ one D, Hom.toObj f = d :=
  ⟨Hom.ofObj d, rfl, fun f hf => by rw [← Hom.ofObj_toObj f, hf]⟩

/-- The functor of a 1-cell between two categories that sends the index to the index is additive,
linear and preserves small colimits. -/
theorem additive_linear_preservesColimits_toFunctor {C D : Pr.{w, w, w + 1} k} (f : one C ⟶ one D)
    (hf : f.index (0 : Fin 1) = some (0 : Fin 1)) :
    (Hom.toFunctor f).Additive ∧ (Hom.toFunctor f).Linear k ∧
      PreservesColimitsOfSize.{w, w} (Hom.toFunctor f) :=
  Hom.isCocontinuousLinear_toFunctor f hf

/-- Every additive and linear functor that preserves small colimits is the functor of exactly one
1-cell between its source and its target that sends the index to the index. -/
theorem existsUnique_toFunctor_eq {C D : Pr.{w, w, w + 1} k} (F : C ⥤ D)
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F) :
    ∃! f : one C ⟶ one D, f.index (0 : Fin 1) = some (0 : Fin 1) ∧ Hom.toFunctor f = F := by
  refine ⟨Hom.ofFunctor F hF, ⟨rfl, rfl⟩, fun f hf => ?_⟩
  obtain ⟨hf₁, rfl⟩ := hf
  exact (Hom.ofFunctor_toFunctor f hf₁).symm

/-- The functor of two variables of a 1-cell from a family of two categories to a category that
sends both indices to the index of the target is additive, linear and cocontinuous in each variable.
-/
theorem additive_linear_preservesColimits_toBifunctor {A B D : Pr.{w, w, w + 1} k}
    (f : pair A B ⟶ one D) (hf : ∀ i, f.index i = some (0 : Fin 1)) :
    (∀ a, ((Hom.toBifunctor f).obj a).Additive ∧ ((Hom.toBifunctor f).obj a).Linear k ∧
        PreservesColimitsOfSize.{w, w} ((Hom.toBifunctor f).obj a)) ∧
      ∀ b, ((Hom.toBifunctor f).flip.obj b).Additive ∧
        ((Hom.toBifunctor f).flip.obj b).Linear k ∧
          PreservesColimitsOfSize.{w, w} ((Hom.toBifunctor f).flip.obj b) :=
  Hom.isCocontinuousBilinear_toBifunctor f hf

/-- Every functor of two variables that is additive, linear and cocontinuous in each variable is, up
to isomorphism, the functor of two variables of a 1-cell that sends both indices to the index of the
target. -/
theorem exists_toBifunctor_iso {A B D : Pr.{w, w, w + 1} k} (T : A ⥤ B ⥤ D)
    (h₁ : ∀ a, (T.obj a).Additive ∧ (T.obj a).Linear k ∧ PreservesColimitsOfSize.{w, w} (T.obj a))
    (h₂ : ∀ b, (T.flip.obj b).Additive ∧ (T.flip.obj b).Linear k ∧
      PreservesColimitsOfSize.{w, w} (T.flip.obj b)) :
    ∃ f : pair A B ⟶ one D, (∀ i, f.index i = some (0 : Fin 1)) ∧
      Nonempty (Hom.toBifunctor f ≅ T) :=
  ⟨Hom.ofBifunctor T ⟨h₁, h₂⟩, fun _ => rfl, ⟨Hom.toBifunctorOfBifunctorIso T ⟨h₁, h₂⟩⟩⟩

/-- The tensor product of vector spaces is a 1-cell that sends both indices to the index of the
target. -/
theorem exists_toBifunctor_tensor_iso :
    ∃ f : pair (vect k) (vect k) ⟶ one (vect k), (∀ i, f.index i = some (0 : Fin 1)) ∧
      Nonempty (Hom.toBifunctor f ≅ curriedTensor (ModuleCat.{w} k)) :=
  have h := isCocontinuousBilinear_curriedTensor_moduleCat k
  exists_toBifunctor_iso _ h.1 h.2

/-- The projection `(V, W) ↦ V` of two copies of the category of vector spaces is not the functor of
a 1-cell that sends both indices to the index of the target: it is not additive in `W`. -/
theorem not_exists_toBifunctor_iso_fst :
    ¬ ∃ f : pair (vect k) (vect k) ⟶ one (vect k), (∀ i, f.index i = some (0 : Fin 1)) ∧
      Nonempty (Hom.toBifunctor f ≅ Functor.const (ModuleCat.{w} k)) := by
  rintro ⟨f, hf, ⟨e⟩⟩
  exact not_isCocontinuousBilinear_const k
    ((Hom.isCocontinuousBilinear_toBifunctor f hf).of_iso e)

/-- The functor that sends a vector space to the space of its sequences of vectors is not the
functor of a 1-cell that sends the index to the index: it is not cocontinuous. -/
theorem not_exists_toFunctor_eq_hom_finsupp :
    ¬ ∃ f : one (vect k) ⟶ one (vect k), f.index (0 : Fin 1) = some (0 : Fin 1) ∧
      Hom.toFunctor f =
        (linearCoyoneda k (ModuleCat.{w} k)).obj (op (ModuleCat.of k (ℕ →₀ k))) := by
  rintro ⟨f, hf, h⟩
  exact not_isCocontinuousLinear_linearCoyoneda_finsupp k
    (h ▸ Hom.isCocontinuousLinear_toFunctor f hf)

/-- The complex conjugation of the scalars, an additive and cocontinuous functor on complex vector
spaces, is not the functor of a 1-cell that sends the index to the index: it is not linear. -/
theorem not_exists_toFunctor_eq_conj :
    ¬ ∃ f : one (vect ℂ) ⟶ one (vect ℂ), f.index (0 : Fin 1) = some (0 : Fin 1) ∧
      Hom.toFunctor f = ModuleCat.restrictScalars.{0} (starRingEnd ℂ) := by
  rintro ⟨f, hf, h⟩
  exact not_isCocontinuousLinear_restrictScalars_conj (h ▸ Hom.isCocontinuousLinear_toFunctor f hf)

/-- The 1-cells from a family to a category that send the `i`-th index to the index of the target
and the others to the base point are the composites of the projection of the family to its `i`-th
member with the cocontinuous linear functors from this member. -/
theorem existsUnique_proj_comp_eq (X : PrOp2.{w} k) (i : Fin X.size) {D : Pr.{w, w, w + 1} k}
    (g : X ⟶ one D) (hg : ∀ j, g.index j = if j = i then some (0 : Fin 1) else none) :
    ∃! h : one (X.cat i) ⟶ one D,
      h.index (0 : Fin 1) = some (0 : Fin 1) ∧ Hom.proj X i ≫ h = g :=
  Hom.existsUnique_proj_comp_eq i g hg

/-- A 1-cell is determined by its composites with the projections of its target to its members. -/
theorem hom_ext_proj {X Y : PrOp2.{w} k} {f g : X ⟶ Y}
    (h : ∀ j, f ≫ Hom.proj Y j = g ≫ Hom.proj Y j) : f = g :=
  Hom.ext_proj h

/-! ### 2-cells -/

/-- Two 1-cells with a 2-cell between them have the same map of indices. -/
theorem index_eq_of_hom {X Y : PrOp2.{w} k} {f g : X ⟶ Y} (η : f ⟶ g) : f.index = g.index :=
  η.2

/-- Every 2-cell comes from exactly one family of natural transformations between the functors of
the variables whose index is sent to `j`, one for every `j`. -/
theorem existsUnique_natTrans {X Y : PrOp2.{w} k} {α : Fin X.size → Option (Fin Y.size)}
    {G G' : ∀ j : Fin Y.size, (∀ i : {i : Fin X.size // α i = some j}, X.cat i.1) ⥤ Y.cat j}
    {hG : ∀ j, IsCocontinuousMultilinear k (G j)} {hG' : ∀ j, IsCocontinuousMultilinear k (G' j)}
    (η : Hom.ofFamily α G hG ⟶ Hom.ofFamily α G' hG') (j : Fin Y.size) :
    ∃! θ : G j ⟶ G' j, ∀ x : X.total, η.natTrans.app x j = θ.app fun i => x i.1 :=
  Hom.existsUnique_natTrans_ofFamily η j

/-- Every such family of natural transformations gives exactly one 2-cell. -/
theorem existsUnique_hom_of_natTrans {X Y : PrOp2.{w} k} {α : Fin X.size → Option (Fin Y.size)}
    {G G' : ∀ j : Fin Y.size, (∀ i : {i : Fin X.size // α i = some j}, X.cat i.1) ⥤ Y.cat j}
    {hG : ∀ j, IsCocontinuousMultilinear k (G j)} {hG' : ∀ j, IsCocontinuousMultilinear k (G' j)}
    (θ : ∀ j, G j ⟶ G' j) : ∃! η : Hom.ofFamily α G hG ⟶ Hom.ofFamily α G' hG',
      ∀ (x : X.total) (j : Fin Y.size), η.natTrans.app x j = (θ j).app fun i => x i.1 :=
  ⟨⟨NatTrans.pi' fun j => Functor.whiskerLeft (Pi.comap _ Subtype.val) (θ j), rfl⟩,
    fun _ _ => rfl, fun _ h => hom₂_ext (NatTrans.ext (funext fun x => funext fun j => h x j))⟩

/-- The 2-cells between two 1-cells from the empty family to a category are the morphisms between
their objects. -/
theorem existsUnique_hom_ofObj {D : Pr.{w, w, w + 1} k} {d d' : D} (a : d ⟶ d') :
    ∃! η : (Hom.ofObj d : empty k ⟶ one D) ⟶ Hom.ofObj d',
      η.natTrans.app (fun i => i.elim0) (0 : Fin 1) = a :=
  Hom.existsUnique_toObj (Hom.ofObj d) (Hom.ofObj d') a

/-- The 2-cells between two 1-cells between categories with the same map of indices are the natural
transformations between their functors. -/
theorem existsUnique_hom_toFunctor {C D : Pr.{w, w, w + 1} k} {f g : one C ⟶ one D}
    (h : f.index = g.index) (θ : Hom.toFunctor f ⟶ Hom.toFunctor g) :
    ∃! η : f ⟶ g, ∀ c : C, η.natTrans.app (fun _ => c) (0 : Fin 1) = θ.app c :=
  Hom.existsUnique_toFunctor h θ

/-- The 2-cells between two 1-cells from a family of two categories to a category with the same map
of indices are the natural transformations between their functors of two variables. -/
theorem existsUnique_hom_toBifunctor {A B D : Pr.{w, w, w + 1} k} {f g : pair A B ⟶ one D}
    (h : f.index = g.index) (θ : Hom.toBifunctor f ⟶ Hom.toBifunctor g) :
    ∃! η : f ⟶ g, ∀ (a : A) (b : B),
      η.natTrans.app ((Hom.pairFunctor A B).obj (a, b)) (0 : Fin 1) = (θ.app a).app b :=
  Hom.existsUnique_toBifunctor h θ

/-- There is a 2-cell that is not invertible: the zero map of the line. -/
theorem exists_not_isIso : ∃ (X Y : PrOp2.{w} k) (f : X ⟶ Y) (η : f ⟶ f), ¬ IsIso η := by
  obtain ⟨η, hη, -⟩ := existsUnique_hom_ofObj (D := vect k) (0 : ModuleCat.of k k ⟶ _)
  refine ⟨_, _, _, η, fun h => ?_⟩
  let b : ModuleCat.of k k ⟶ ModuleCat.of k k :=
    (inv η).natTrans.app (fun i => i.elim0) (0 : Fin 1)
  have h₁ : 0 ≫ b = 𝟙 (ModuleCat.of k k) := (congrArg (· ≫ b) hη.symm).trans
    (congrFun (NatTrans.congr_app (congrArg Hom₂.natTrans (IsIso.hom_inv_id η)) _) (0 : Fin 1))
  rw [zero_comp] at h₁
  exact zero_ne_one (congrArg (fun g => g.hom (1 : k)) h₁)

/-- The whiskering of a 2-cell `η` with a 1-cell `f` before it has the components of `η` at the
values of `f`, and the whiskering with a 1-cell `h` after it has the images under `h` of the
components. -/
theorem whisker_natTrans_app {W X Y Z : PrOp2.{w} k} (f : W ⟶ X) {g g' : X ⟶ Y} (η : g ⟶ g')
    (h : Y ⟶ Z) :
    (∀ x, (Bicategory.whiskerLeft f η).natTrans.app x = η.natTrans.app (f.functor.obj x)) ∧
      ∀ x, (Bicategory.whiskerRight η h).natTrans.app x = h.functor.map (η.natTrans.app x) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-! ### The bicategory of locally presentable linear categories -/

/-- A cocontinuous linear functor between two locally presentable linear categories, as a 1-cell
between the one-member families. -/
def ofPr {C D : Pr.{w, w, w + 1} k} (F : C ⟶ D) : one C ⟶ one D :=
  Hom.ofFunctor F.functor ⟨F.additive, F.linear, F.preservesColimits⟩

/-- The identities and the composites of `CategoryTheory.Pr k` are those of `PrOp2 k`. -/
theorem ofPr_id_comp {C D E : Pr.{w, w, w + 1} k} (F : C ⟶ D) (G : D ⟶ E) :
    ofPr (𝟙 C) = 𝟙 (one C) ∧ ofPr (F ≫ G) = ofPr F ≫ ofPr G :=
  ⟨Hom.ofFunctor_toFunctor (𝟙 (one C)) rfl, rfl⟩

/-- The 1-cells between one-member families that send the index to the index are the 1-cells of
`CategoryTheory.Pr k`. -/
theorem existsUnique_ofPr_eq {C D : Pr.{w, w, w + 1} k} (f : one C ⟶ one D)
    (hf : f.index (0 : Fin 1) = some (0 : Fin 1)) : ∃! F : C ⟶ D, ofPr F = f := by
  obtain ⟨h₁, h₂, h₃⟩ := Hom.isCocontinuousLinear_toFunctor f hf
  refine ⟨{ functor := Hom.toFunctor f }, Hom.ofFunctor_toFunctor f hf, ?_⟩
  rintro ⟨⟨F⟩⟩ rfl
  rfl

/-- The 2-cells of `CategoryTheory.Pr k` are the 2-cells between these 1-cells. -/
theorem existsUnique_hom_ofPr {C D : Pr.{w, w, w + 1} k} {F G : C ⟶ D} (η : F ⟶ G) :
    ∃! θ : ofPr F ⟶ ofPr G,
      ∀ c : C, θ.natTrans.app (fun _ => c) (0 : Fin 1) = NatTrans.app (F := F.functor) η c :=
  Hom.existsUnique_toFunctor (f := ofPr F) (g := ofPr G) rfl η

/-! ### The simplicial set of locally presentable linear categories -/

/-- A 1-cell as a morphism of the families from which the simplicial set `PrOp k` is made. -/
def toFam {X Y : PrOp2.{w} k} (f : X ⟶ Y) :
    (show PrOp.Fam.{w} k from X) ⟶ (show PrOp.Fam.{w} k from Y) :=
  ⟨(fun i => i.bind f.index, f.functor), isHom_iff.1 f.2⟩

/-- The 1-cells are the morphisms of families of `PrOp k`. -/
theorem bijective_toFam (X Y : PrOp2.{w} k) :
    Function.Bijective (toFam : (X ⟶ Y) → _) := by
  refine ⟨fun f g h => ?_, fun g => ?_⟩
  · exact hom_ext (congrArg PrOp.Fam.Hom.index h) (congrArg PrOp.Fam.Hom.functor h)
  · have hg : (fun i => i.bind (PrOp.Fam.Hom.index g)) = g.1.1 := funext fun i => by
      cases i with
      | none => exact g.2.1.symm
      | some i => rfl
    exact ⟨⟨(PrOp.Fam.Hom.index g, PrOp.Fam.Hom.functor g),
      isHom_iff.2 ((congrArg (fun α => PrOp.Fam.IsHom X Y (α, g.1.2)) hg).mpr g.2)⟩,
      Subtype.ext (Prod.ext hg rfl)⟩

/-- The identities and the composites of the 1-cells are those of the morphisms of families. -/
theorem toFam_id_comp {X Y Z : PrOp2.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toFam (𝟙 X) = 𝟙 _ ∧ toFam (f ≫ g) = toFam f ≫ toFam g :=
  ⟨Subtype.ext (Prod.ext (funext fun i => by cases i <;> rfl) rfl),
    Subtype.ext (Prod.ext (funext fun i => by cases i <;> rfl) rfl)⟩

/-- The isomorphisms of these morphisms of families are the invertible 2-cells. -/
theorem existsUnique_iso_toFam {X Y : PrOp2.{w} k} {f g : X ⟶ Y} (e : toFam f ⟶ toFam g) :
    ∃! a : f ≅ g, a.hom.natTrans = e.1.hom :=
  ⟨isoMk e.1 (funext fun i => congrFun e.2 (some i)), rfl, fun _ h => Iso.ext (hom₂_ext h)⟩

/-! ### The tensor product and the unit -/

/-- The universal functor of a Deligne–Kelly product `P` of `A` and `B` is a universal 1-cell: every
1-cell from the family of `A` and `B` to a category `D` that sends both indices to the index of `D`
is, up to isomorphism, its composite with a cocontinuous linear functor from `P` to `D`. -/
theorem exists_ofBifunctor_comp_iso {A B P D : Pr.{w, w, w + 1} k} {T : A ⥤ B ⥤ P}
    (hT : IsDeligneKellyProduct k T) (g : pair A B ⟶ one D)
    (hg : ∀ i, g.index i = some (0 : Fin 1)) :
    ∃ h : one P ⟶ one D, h.index (0 : Fin 1) = some (0 : Fin 1) ∧
      Nonempty (Hom.ofBifunctor T hT.isCocontinuousBilinear ≫ h ≅ g) :=
  PrOp2.exists_ofBifunctor_comp_iso hT g hg

/-- The 2-cells between the composites of the universal functor with two cocontinuous linear
functors are the 2-cells between these functors. -/
theorem existsUnique_ofBifunctor_whiskerLeft_eq {A B P D : Pr.{w, w, w + 1} k} {T : A ⥤ B ⥤ P}
    (hT : IsDeligneKellyProduct k T) (h h' : one P ⟶ one D)
    (hh : h.index (0 : Fin 1) = some (0 : Fin 1)) (hh' : h'.index (0 : Fin 1) = some (0 : Fin 1))
    (β : Hom.ofBifunctor T hT.isCocontinuousBilinear ≫ h ⟶
      Hom.ofBifunctor T hT.isCocontinuousBilinear ≫ h') :
    ∃! θ : h ⟶ h',
      Bicategory.whiskerLeft (Hom.ofBifunctor T hT.isCocontinuousBilinear) θ = β :=
  PrOp2.existsUnique_ofBifunctor_whiskerLeft_eq hT h h' hh hh' β

/-- The tensor product of vector spaces is a universal 1-cell of two variables. -/
theorem exists_tensor_comp_iso {D : Pr.{w, w, w + 1} k} (g : pair (vect k) (vect k) ⟶ one D)
    (hg : ∀ i, g.index i = some (0 : Fin 1)) :
    ∃ h : one (vect k) ⟶ one D, h.index (0 : Fin 1) = some (0 : Fin 1) ∧
      Nonempty (Hom.ofBifunctor (A := vect k) (B := vect k) (D := vect k)
        (curriedTensor (ModuleCat.{w} k)) (isCocontinuousBilinear_curriedTensor_moduleCat k) ≫ h ≅
          g) :=
  have := isLocallyPresentable_moduleCat k
  exists_ofBifunctor_comp_iso (isDeligneKellyProduct_of_unit k (X := ModuleCat.{w} k)
    (curriedTensor (ModuleCat.{w} k)) (isCocontinuousBilinear_curriedTensor_moduleCat k)
      (leftUnitorNatIso (ModuleCat.{w} k))) g hg

/-- The category of vector spaces is the unit: every 1-cell from the empty family to a category `D`
is, up to isomorphism, the composite of the line with a cocontinuous linear functor to `D`, and the
2-cells between two such composites are the 2-cells between the functors. -/
theorem exists_lineHom_comp_iso {D : Pr.{w, w, w + 1} k} :
    (∀ g : empty k ⟶ one D, ∃ h : one (vect k) ⟶ one D,
      h.index (0 : Fin 1) = some (0 : Fin 1) ∧ Nonempty (lineHom k ≫ h ≅ g)) ∧
    ∀ h h' : one (vect k) ⟶ one D, h.index (0 : Fin 1) = some (0 : Fin 1) →
      h'.index (0 : Fin 1) = some (0 : Fin 1) → ∀ β : lineHom k ≫ h ⟶ lineHom k ≫ h',
        ∃! θ : h ⟶ h', Bicategory.whiskerLeft (lineHom k) θ = β :=
  ⟨PrOp2.exists_lineHom_comp_iso, PrOp2.existsUnique_lineHom_whiskerLeft_eq⟩

/-! ### The projection to pointed finite sets -/

/-- The projection sends a family with `n` members to the pointed set with `n` points other than the
base point. -/
theorem proj_obj {n : ℕ} (C : Fin n → Pr.{w, w, w + 1} k) :
    ((PrOp2.proj k).obj ⟨n, C⟩).as = InfinityCat.FinPtd.of n :=
  rfl

/-- The projection sends the projection of a family to its `i`-th member to the map that sends `i`
to the one point of the target and the other points to the base point. -/
theorem proj_map_proj (X : PrOp2.{w} k) (i : Fin X.size) :
    ((PrOp2.proj k).map (Hom.proj X i)).as = fun j => if j = i then some (0 : Fin 1) else none :=
  rfl

/-- The projection sends the functors of two variables to the map that sends both points to one
point. -/
theorem proj_map_ofBifunctor {A B D : Pr.{w, w, w + 1} k} (T : A ⥤ B ⥤ D)
    (hT : IsCocontinuousBilinear k T) :
    ((PrOp2.proj k).map (Hom.ofBifunctor T hT)).as = fun _ => some (0 : Fin 1) :=
  rfl

end PrOp2Sanity

end PrTensor
