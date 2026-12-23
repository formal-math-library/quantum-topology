import Canon.StandardForms.AnySize.Algebras.Proofs.SegalCategories
import Canon.HigherCat.Duals
import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.IdentityCompletion
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

/-!
# Full subobjects of a Segal `Γ`-object in simplicial categories

A property of the strings of length one at `⟨1⟩` that passes along isomorphisms, composites and
sums of labels cuts out a full subobject: the objects all of whose edges, read along all maps to
`⟨1⟩`, have the property.  It satisfies the Segal conditions when the whole object does, and it
maps to the whole object naturally.

## Main definitions and results

* `StandardForms.AnySize.Algebras.IsStringClosed G Q`: the closure conditions on the property.
* `StandardForms.AnySize.Algebras.fullSub G Q`: the full subobject, `fullSubι` its inclusion.
* `StandardForms.AnySize.Algebras.IsSegalCategories.fullSub`: its Segal conditions.
* `StandardForms.AnySize.Algebras.isFullyDualizable_objMap`: a map out of a symmetric monoidal
  object with duals has fully dualizable values.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

universe v u v' u' w

variable (G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u, u})
  (Q : ObjectProperty ((G.obj (1 : ℕ)).obj (op ⦋1⦌)))

/-- The objects whose edges have the property along every map to `⟨1⟩`. -/
def subProp (m : SegalGamma) (p : SimplexCategoryᵒᵖ) : ObjectProperty ((G.obj m).obj p) :=
  fun x => ∀ (g : m ⟶ (1 : ℕ)) (e : ⦋1⦌ ⟶ p.unop),
    Q (((G.obj (1 : ℕ)).map e.op).toFunctor.obj (((G.map g).app p).toFunctor.obj x))

variable {G Q}

/-- Two edges of a simplex with the same end points are equal. -/
theorem edge_ext {n : ℕ} {f g : ⦋1⦌ ⟶ ⦋n⦌}
    (h₀ : (f.toOrderHom 0).val = (g.toOrderHom 0).val)
    (h₁ : (f.toOrderHom 1).val = (g.toOrderHom 1).val) : f = g := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- Restricting along two maps of vertices is restricting along their composite. -/
theorem map_obj_map {m : SegalGamma} {p q r : SimplexCategory} (θ : q ⟶ p) (e : r ⟶ q)
    (x : (G.obj m).obj (op p)) :
    ((G.obj m).map e.op).toFunctor.obj (((G.obj m).map θ.op).toFunctor.obj x) =
      ((G.obj m).map (e ≫ θ).op).toFunctor.obj x :=
  chainPull_obj_obj (G.obj m) θ e x

/-- Restriction commutes with maps of labels. -/
theorem app_obj_map {m m' : SegalGamma} (g : m ⟶ m') {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q)
    (x : (G.obj m).obj p) :
    ((G.map g).app q).toFunctor.obj (((G.obj m).map θ).toFunctor.obj x) =
      ((G.obj m').map θ).toFunctor.obj (((G.map g).app p).toFunctor.obj x) :=
  congrArg (fun F => F.toFunctor.obj x) ((G.map g).naturality θ)

/-- The property passes to restrictions. -/
theorem subProp_map {m : SegalGamma} {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q)
    (x : (G.obj m).obj p) (hx : subProp G Q m p x) :
    subProp G Q m q (((G.obj m).map θ).toFunctor.obj x) := fun g e => by
  rw [app_obj_map g θ x, ← θ.op_unop, map_obj_map θ.unop e]
  exact hx g (e ≫ θ.unop)

/-- The property passes along maps of labels. -/
theorem subProp_app {m m' : SegalGamma} (f : m ⟶ m') {p : SimplexCategoryᵒᵖ}
    (x : (G.obj m).obj p) (hx : subProp G Q m p x) :
    subProp G Q m' p (((G.map f).app p).toFunctor.obj x) := fun g e => by
  have h := hx (f ≫ g) e
  rw [G.map_comp] at h
  exact h

/-- The two vertices at the junction of a string agree. -/
theorem vertex_head_eq_tail {m : SegalGamma} (a b : ℕ) (x : (G.obj m).obj (op ⦋a + b⦌)) :
    (vertexPull (G.obj m) a (Fin.last a)).obj ((headFunctor G m a b).obj x) =
      (vertexPull (G.obj m) b 0).obj ((tailFunctor G m a b).obj x) := by
  refine (map_obj_map _ _ x).trans (Eq.trans ?_ (map_obj_map _ _ x).symm)
  congr 4
  ext i
  fin_cases i
  exact (Nat.zero_add a).symm

/-- Equal maps of a full subcategory, up to equality of objects, have equal underlying maps. -/
theorem heq_hom_of_heq {C : Type u} [Category.{v} C] {P : ObjectProperty C}
    {x x' y y' : P.FullSubcategory} (hx : x.obj = x'.obj) (hy : y.obj = y'.obj) {f : x ⟶ y}
    {f' : x' ⟶ y'} (h : HEq f f') : HEq f.hom f'.hom := by
  obtain rfl := ObjectProperty.FullSubcategory.ext hx
  obtain rfl := ObjectProperty.FullSubcategory.ext hy
  rw [eq_of_heq h]

/-- Maps of a full subcategory with equal underlying maps, up to equality of objects, are equal. -/
theorem heq_of_heq_hom {C : Type u} [Category.{v} C] {P : ObjectProperty C}
    {x x' y y' : P.FullSubcategory} (hx : x.obj = x'.obj) (hy : y.obj = y'.obj) {f : x ⟶ y}
    {f' : x' ⟶ y'} (h : HEq f.hom f'.hom) : HEq f f' := by
  obtain rfl := ObjectProperty.FullSubcategory.ext hx
  obtain rfl := ObjectProperty.FullSubcategory.ext hy
  exact heq_of_eq (ObjectProperty.hom_ext _ (eq_of_heq h))

/-- The underlying map of an equality of objects of a full subcategory. -/
theorem eqToHom_hom_eq {C : Type u} [Category.{v} C] {P : ObjectProperty C}
    {x y : P.FullSubcategory} (e : x = y) :
    (eqToHom e).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj e) := by
  cases e
  rfl

/-- A property of strings of length one that passes along isomorphisms and is closed under
composites and under sums of labels. -/
structure IsStringClosed (G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u, u})
    (Q : ObjectProperty ((G.obj (1 : ℕ)).obj (op ⦋1⦌))) : Prop where
  /-- Isomorphic strings have the property together. -/
  of_iso : ∀ {x y : (G.obj (1 : ℕ)).obj (op ⦋1⦌)}, (x ≅ y) → Q x → Q y
  /-- Composites of strings with the property have it. -/
  comp : ∀ z : (G.obj (1 : ℕ)).obj (op ⦋2⦌),
    Q (((G.obj (1 : ℕ)).map (SimplexCategory.δ (2 : Fin 3)).op).toFunctor.obj z) →
      Q (((G.obj (1 : ℕ)).map (SimplexCategory.δ (0 : Fin 3)).op).toFunctor.obj z) →
        Q (((G.obj (1 : ℕ)).map (SimplexCategory.δ (1 : Fin 3)).op).toFunctor.obj z)
  /-- The value along every map to `⟨1⟩` has the property when the singletons have it. -/
  labels : ∀ (m : ℕ) (x : (G.obj m).obj (op ⦋1⦌)),
    (∀ β, Q (((G.map (SegalGamma.segalMorphism m β)).app (op ⦋1⦌)).toFunctor.obj x)) →
      ∀ g, Q (((G.map g).app (op ⦋1⦌)).toFunctor.obj x)

variable (G Q)

/-- The full subobject on the strings with the property. -/
def fullSub : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj m :=
    { obj := fun p => Cat.of (subProp G Q m p).FullSubcategory
      map := fun {p q} θ => ((subProp G Q m q).lift
        ((subProp G Q m p).ι ⋙ ((G.obj m).map θ).toFunctor)
        fun x => subProp_map θ x.obj x.property).toCatHom
      map_id := fun p => Cat.Hom.ext (functor_eq_of_comp_eq (ObjectProperty.ι _)
          (fun _ _ => ObjectProperty.FullSubcategory.ext) (by
        change (subProp G Q m p).ι ⋙ ((G.obj m).map (𝟙 p)).toFunctor = (subProp G Q m p).ι
        rw [(G.obj m).map_id]
        rfl))
      map_comp := fun {p q r} θ θ' => Cat.Hom.ext (functor_eq_of_comp_eq (ObjectProperty.ι _)
          (fun _ _ => ObjectProperty.FullSubcategory.ext) (by
        change (subProp G Q m p).ι ⋙ ((G.obj m).map (θ ≫ θ')).toFunctor =
          (subProp G Q m p).ι ⋙ ((G.obj m).map θ).toFunctor ⋙ ((G.obj m).map θ').toFunctor
        rw [(G.obj m).map_comp]
        rfl)) }
  map {m m'} f :=
    { app := fun p => ((subProp G Q m' p).lift
        ((subProp G Q m p).ι ⋙ ((G.map f).app p).toFunctor)
        fun x => subProp_app f x.obj x.property).toCatHom
      naturality := fun {p q} θ => Cat.Hom.ext (functor_eq_of_comp_eq (ObjectProperty.ι _)
          (fun _ _ => ObjectProperty.FullSubcategory.ext) (by
        change (subProp G Q m p).ι ⋙ ((G.obj m).map θ ≫ (G.map f).app q).toFunctor =
          (subProp G Q m p).ι ⋙ ((G.map f).app p ≫ (G.obj m').map θ).toFunctor
        rw [(G.map f).naturality θ])) }
  map_id m := by
    refine NatTrans.ext (funext fun p => Cat.Hom.ext (functor_eq_of_comp_eq (ObjectProperty.ι _)
        (fun _ _ => ObjectProperty.FullSubcategory.ext) ?_))
    change (subProp G Q m p).ι ⋙ ((G.map (𝟙 m)).app p).toFunctor = (subProp G Q m p).ι
    rw [G.map_id]
    rfl
  map_comp {m m' m''} f f' := by
    refine NatTrans.ext (funext fun p => Cat.Hom.ext (functor_eq_of_comp_eq (ObjectProperty.ι _)
        (fun _ _ => ObjectProperty.FullSubcategory.ext) ?_))
    change (subProp G Q m p).ι ⋙ ((G.map (f ≫ f')).app p).toFunctor =
      (subProp G Q m p).ι ⋙ ((G.map f).app p).toFunctor ⋙ ((G.map f').app p).toFunctor
    rw [G.map_comp]
    rfl

/-- The inclusion of the full subobject. -/
def fullSubι : fullSub G Q ⟶ G where
  app m :=
    { app := fun p => (subProp G Q m p).ι.toCatHom
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

variable {G Q}

namespace IsStringClosed

/-- The property passes along isomorphisms at every level. -/
theorem subProp_of_iso (hQ : IsStringClosed G Q) {m : SegalGamma} {p : SimplexCategoryᵒᵖ}
    {x y : (G.obj m).obj p} (e : x ≅ y) (hx : subProp G Q m p x) : subProp G Q m p y :=
  fun g ε => hQ.of_iso (((G.obj (1 : ℕ)).map ε.op).toFunctor.mapIso
    (((G.map g).app p).toFunctor.mapIso e)) (hx g ε)

/-- A string whose two parts are in the subobject is in it. -/
theorem subProp_glue (hQ : IsStringClosed G Q) (a b : ℕ)
    (z : (G.obj (1 : ℕ)).obj (op ⦋a + b⦌))
    (h₁ : subProp G Q (1 : ℕ) (op ⦋a⦌) ((headFunctor G (1 : ℕ) a b).obj z))
    (h₂ : subProp G Q (1 : ℕ) (op ⦋b⦌) ((tailFunctor G (1 : ℕ) a b).obj z)) :
    subProp G Q (1 : ℕ) (op ⦋a + b⦌) z := by
  intro g e
  generalize hg : ((G.map g).app (op ⦋a + b⦌)).toFunctor.obj z = z'
  have H : ∀ ε : ⦋1⦌ ⟶ ⦋a⦌, Q (((G.obj (1 : ℕ)).map
      (ε ≫ SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op).toFunctor.obj z') := by
    intro ε
    have h := h₁ g ε
    rw [app_obj_map g, hg, map_obj_map] at h
    exact h
  have T : ∀ ε : ⦋1⦌ ⟶ ⦋b⦌, Q (((G.obj (1 : ℕ)).map
      (ε ≫ SimplexCategory.subinterval (n := a + b) a b le_rfl).op).toFunctor.obj z') := by
    intro ε
    have h := h₂ g ε
    rw [app_obj_map g, hg, map_obj_map] at h
    exact h
  set s : Fin (a + b + 1) := e.toOrderHom 0 with hs
  set t : Fin (a + b + 1) := e.toOrderHom 1 with ht
  have hst : s ≤ t := e.toOrderHom.monotone (by decide)
  by_cases h : t.val ≤ a
  · have := H (SimplexCategory.mkOfLe ⟨s.val, by omega⟩ ⟨t.val, by omega⟩
      (Fin.mk_le_mk.2 hst))
    convert this using 5
    exact edge_ext (Nat.add_zero _).symm (Nat.add_zero _).symm
  by_cases h' : a ≤ s.val
  · have := T (SimplexCategory.mkOfLe ⟨s.val - a, by omega⟩ ⟨t.val - a, by omega⟩
      (Fin.mk_le_mk.2 (Nat.sub_le_sub_right hst a)))
    convert this using 5
    exact edge_ext (Nat.sub_add_cancel h').symm (Nat.sub_add_cancel (h'.trans hst)).symm
  let σ : ⦋2⦌ ⟶ ⦋a + b⦌ := SimplexCategory.Hom.mk
    ⟨(![s, ⟨a, Nat.lt_succ_of_le (Nat.le_add_right a b)⟩, t] : Fin 3 → Fin (a + b + 1)),
      Fin.monotone_iff_le_succ.2 fun i => by
        fin_cases i
        · exact Fin.mk_le_mk.2 (Nat.le_of_not_le h')
        · exact Fin.mk_le_mk.2 (Nat.le_of_not_le h)⟩
  have key := hQ.comp (((G.obj (1 : ℕ)).map σ.op).toFunctor.obj z') ?_ ?_
  · rw [map_obj_map] at key
    convert key using 5
    exact edge_ext rfl rfl
  · rw [map_obj_map]
    convert H (SimplexCategory.mkOfLe ⟨s.val, Nat.lt_succ_of_le (Nat.le_of_not_le h')⟩
      (Fin.last a)
      (Fin.mk_le_mk.2 (Nat.le_of_not_le h'))) using 5
    exact edge_ext (Nat.add_zero _).symm (Nat.add_zero _).symm
  · rw [map_obj_map]
    convert T (SimplexCategory.mkOfLe 0 ⟨t.val - a, by omega⟩ (Fin.zero_le _)) using 5
    exact edge_ext (Nat.zero_add _).symm (Nat.sub_add_cancel (Nat.le_of_not_le h)).symm

/-- An object whose singletons are in the subobject is in it. -/
theorem subProp_of_singletons (hQ : IsStringClosed G Q) {m : ℕ} {p : SimplexCategoryᵒᵖ}
    (x : (G.obj m).obj p) (h : ∀ β, subProp G Q (1 : ℕ) p
      (((G.map (SegalGamma.segalMorphism m β)).app p).toFunctor.obj x)) :
    subProp G Q m p x := fun g e => by
  rw [← app_obj_map g e.op x]
  refine hQ.labels m _ (fun β => ?_) g
  rw [app_obj_map]
  have h' := h β (𝟙 _) e
  rw [G.map_id] at h'
  exact h'

end IsStringClosed

/-- The full subobject on a closed property of a Segal object satisfies the Segal conditions. -/
theorem IsSegalCategories.fullSub (hG : IsSegalCategories G) (hQ : IsStringClosed G Q) :
    IsSegalCategories (fullSub G Q) where
  isGroupoid m := ⟨fun {x y} f => by
    have := (hG.isGroupoid m).all_isIso f.hom
    exact (ObjectProperty.isIso_hom_iff f).1 this⟩
  exists_lift p x b β := by
    obtain ⟨y, e, h, he⟩ := hG.exists_lift p x.obj (fun i => (b i).obj)
      fun i => (subProp G Q (1 : ℕ) (op ⦋0⦌)).ι.mapIso (β i)
    refine ⟨⟨y, hQ.subProp_of_iso e x.property⟩, ObjectProperty.isoMk _ e,
      fun i => ObjectProperty.FullSubcategory.ext (h i), fun i => ObjectProperty.hom_ext _ ?_⟩
    refine (he i).trans (congrArg ((β i).hom.hom ≫ ·) ?_)
    exact (eqToHom_hom_eq (ObjectProperty.FullSubcategory.ext (h i) :
      (⟨_, subProp_map _ y (hQ.subProp_of_iso e x.property)⟩ :
        (subProp G Q (1 : ℕ) (op ⦋0⦌)).FullSubcategory) = b i).symm).symm
  glue_faithful a b _ _ f g h₁ h₂ := ObjectProperty.hom_ext _
    (hG.glue_faithful a b f.hom g.hom (congrArg (·.hom) h₁) (congrArg (·.hom) h₂))
  glue_full a b x y f g hfg := by
    obtain ⟨h, h₁, h₂⟩ := hG.glue_full a b f.hom g.hom
      (heq_hom_of_heq (vertex_head_eq_tail a b x.obj) (vertex_head_eq_tail a b y.obj) hfg)
    exact ⟨ObjectProperty.homMk h, ObjectProperty.hom_ext _ h₁, ObjectProperty.hom_ext _ h₂⟩
  glue_essSurj a b x y φ := by
    obtain ⟨z, e₁, e₂, he⟩ := hG.glue_essSurj a b x.obj y.obj
      ((subProp G Q (1 : ℕ) (op ⦋0⦌)).ι.mapIso φ)
    refine ⟨⟨z, hQ.subProp_glue a b z (hQ.subProp_of_iso e₁.symm x.property)
        (hQ.subProp_of_iso e₂.symm y.property)⟩, ObjectProperty.isoMk _ e₁,
      ObjectProperty.isoMk _ e₂, heq_of_heq_hom (vertex_head_eq_tail a b z) rfl he⟩
  singletons m p := by
    have := hG.singletons m p
    let F := Functor.pi' fun β : Fin m =>
      ((G.map (SegalGamma.segalMorphism m β)).app p).toFunctor
    refine { faithful := ⟨fun {x y} f g hfg => ?_⟩, full := ⟨fun {x y} f => ?_⟩,
             essSurj := ⟨fun b => ?_⟩ }
    · exact ObjectProperty.hom_ext _
        (F.map_injective (funext fun β => congrArg (·.hom) (congrFun hfg β)))
    · obtain ⟨h, hh⟩ := F.map_surjective
        (X := x.obj) (Y := y.obj) (fun β => (f β).hom)
      exact ⟨ObjectProperty.homMk h, funext fun β => ObjectProperty.hom_ext _ (congrFun hh β)⟩
    · have e := F.objObjPreimageIso fun β => (b β).obj
      refine ⟨⟨F.objPreimage fun β => (b β).obj, hQ.subProp_of_singletons _ fun β =>
        hQ.subProp_of_iso (Pi.isoApp e β).symm (b β).property⟩, ⟨Pi.isoMk fun β => ?_⟩⟩
      exact ObjectProperty.isoMk _ (Pi.isoApp e β)

/-- Values of a map from a symmetric monoidal object with duals are fully dualizable. -/
theorem isFullyDualizable_objMap {n : ℕ} {D C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (F : D ⟶ C) (hD : IsSymmetricMonoidal D) (hd : HasDuals D) (d : (D.obj (1 : ℕ)).Obj) :
    IsFullyDualizable C (objMap (F.app (1 : ℕ)) d) :=
  ⟨D, F, d, hD, hd, isEquivalentObj_self _ _⟩

end StandardForms.AnySize.Algebras
