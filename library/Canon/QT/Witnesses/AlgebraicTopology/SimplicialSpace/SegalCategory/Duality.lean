import Canon.AlgebraicTopology.SimplicialSpace.SegalCategory.Duality
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.End

universe u

open CategoryTheory Opposite Simplicial SimplexCategory SegalCategory

namespace QT.Witnesses.AlgebraicTopology.SimplicialSpace.SegalCategory.Duality

section Const

variable (S : Type u)

/-- Every morphism in the homotopy category of a constant simplicial set is an identity. -/
theorem hoConst_hom_eq {x y : SSet.hoFunctor.obj ((SimplicialObject.const (Type u)).obj S)}
    (f : x ⟶ y) : ∃ h : x = y, f = eqToHom h := by
  let V := (SSet.truncation 2).obj ((SimplicialObject.const (Type u)).obj S)
  let W : MorphismProperty V.HomotopyCategory := fun x y f => ∃ h : x = y, f = eqToHom h
  have : W.IsMultiplicative :=
    { id_mem := fun _ => ⟨rfl, rfl⟩
      comp_mem := by
        rintro _ _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        exact ⟨rfl, by simp⟩ }
  have hW : W = ⊤ := SSet.Truncated.HomotopyCategory.morphismProperty_eq_top (fun {x y} e => by
    have hx : e.edge = x := e.src_eq
    have hy : e.edge = y := e.tgt_eq
    obtain rfl : x = y := hx.symm.trans hy
    obtain rfl : e = .id x := SSet.Truncated.Edge.ext hx
    exact ⟨rfl, by simp⟩)
  exact hW.symm.le (X := x) (Y := y) f trivial

/-- The homotopy category of a constant simplicial set is discrete. -/
instance isDiscrete_hoConst :
    IsDiscrete (SSet.hoFunctor.obj ((SimplicialObject.const (Type u)).obj S)) where
  eq_of_hom f := (hoConst_hom_eq S f).1
  subsingleton _ _ := ⟨fun f g => by
    obtain ⟨rfl, rfl⟩ := hoConst_hom_eq S f
    obtain ⟨_, rfl⟩ := hoConst_hom_eq S g
    rfl⟩

/-- A full subcategory of a discrete category is discrete. -/
instance isDiscrete_fullSubcategory {D : Type*} [Category D] [IsDiscrete D] (P : ObjectProperty D) :
    IsDiscrete P.FullSubcategory where
  eq_of_hom f := ObjectProperty.FullSubcategory.ext (IsDiscrete.eq_of_hom f.hom)
  subsingleton _ _ := ⟨fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

end Const

variable (C : Type u) [Category.{u} C]

/-- The weak 2-category of a category `C`: the nerve of `C`, levelwise discrete. -/
abbrev nerveT : SimplicialObject SSet.{u} := (inclusion 1).obj (nerve C)

variable {C}

/-- The object of `C` underlying an object of `nerveT C`. -/
abbrev pt (a : Obj (nerveT C)) : C := (show ComposableArrows C 0 from a).obj 0

/-- `C` as a locally discrete bicategory on the objects of `nerveT C`. -/
instance bicat : Bicategory.{u, u} (Obj (nerveT C)) where
  Hom a b := Discrete (pt a ⟶ pt b)
  id a := ⟨𝟙 (pt a)⟩
  comp f g := ⟨f.as ≫ g.as⟩
  whiskerLeft f _ _ η :=
    eqToHom (congrArg (fun k => Discrete.mk (f.as ≫ k)) (Discrete.eq_of_hom η))
  whiskerRight η h :=
    eqToHom (congrArg (fun k => Discrete.mk (k ≫ h.as)) (Discrete.eq_of_hom η))
  associator f g h := eqToIso (congrArg Discrete.mk (Category.assoc f.as g.as h.as))
  leftUnitor f := eqToIso (congrArg Discrete.mk (Category.id_comp f.as))
  rightUnitor f := eqToIso (congrArg Discrete.mk (Category.comp_id f.as))

/-- The arrow of `C` given by an object of `hT(a, b)`. -/
def arr {a b : Obj (nerveT C)} (x : (homProp (nerveT C) a b).FullSubcategory) :
    pt a ⟶ pt b :=
  eqToHom (congrArg pt x.property.1.symm) ≫
    (show ComposableArrows C 1 from SSet.hoFunctor.obj.equiv _ x.obj).map' 0 1 ≫
      eqToHom (congrArg pt x.property.2)

theorem arr_eq {a b : Obj (nerveT C)} (x : (homProp (nerveT C) a b).FullSubcategory)
    (e : ComposableArrows C 1) (he : SSet.hoFunctor.obj.equiv _ x.obj = e)
    (h₁ : pt a = e.obj 0) (h₂ : e.obj 1 = pt b) :
    arr x = eqToHom h₁ ≫ e.map' 0 1 ≫ eqToHom h₂ := by
  subst he
  rfl

/-- The object of `hT(a, b)` given by an arrow of `C`. -/
def ofArr {a b : Obj (nerveT C)} (f : pt a ⟶ pt b) : (homProp (nerveT C) a b).FullSubcategory :=
  ⟨(SSet.hoFunctor.obj.equiv _).symm
      (show (nerveT C _⦋1⦌) _⦋0⦌ from ComposableArrows.mk₁ f),
    (congrArg (src (nerveT C)) (Equiv.apply_symm_apply _ _)).trans (ComposableArrows.ext₀ rfl),
    (congrArg (tgt (nerveT C)) (Equiv.apply_symm_apply _ _)).trans (ComposableArrows.ext₀ rfl)⟩

theorem arr_ofArr {a b : Obj (nerveT C)} (f : pt a ⟶ pt b) : arr (ofArr f) = f := by
  rw [arr_eq _ (ComposableArrows.mk₁ f) (Equiv.apply_symm_apply _ _) rfl rfl]
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem ofArr_arr {a b : Obj (nerveT C)} (x : (homProp (nerveT C) a b).FullSubcategory) :
    ofArr (arr x) = x := by
  apply ObjectProperty.FullSubcategory.ext
  refine (Equiv.symm_apply_eq _).2 (ComposableArrows.ext₁ ?_ ?_ ?_)
  · exact congrArg pt x.property.1.symm
  · exact (congrArg pt x.property.2).symm
  · exact rfl

instance (a b : Obj (nerveT C)) : IsDiscrete (homProp (nerveT C) a b).FullSubcategory :=
  @isDiscrete_fullSubcategory _ _ (isDiscrete_hoConst ((nerve C) _⦋1⦌)) _

instance (a b : Obj (nerveT C)) : IsDiscrete (a ⟶ b) := Discrete.isDiscrete (pt a ⟶ pt b)

/-- The hom-category `a ⟶ b`, discrete on the arrows `pt a ⟶ pt b`, is equivalent to
`hT(a, b)`. -/
def homEquiv (a b : Obj (nerveT C)) : (a ⟶ b) ≌ (homProp (nerveT C) a b).FullSubcategory where
  functor := Discrete.functor fun f => ofArr f
  inverse :=
    { obj := fun x => ⟨arr x⟩
      map := fun f => eqToHom (congrArg (fun z => Discrete.mk (arr z)) (IsDiscrete.eq_of_hom f))
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents
    (fun f => eqToIso (congrArg Discrete.mk (arr_ofArr f.as).symm)) (fun _ => Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun x => eqToIso (ofArr_arr x)) (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- A degenerate edge `s₀ a` gives the identity arrow of `pt a`. -/
theorem arr_degenerate (a : Obj (nerveT C)) (x : (homProp (nerveT C) a a).FullSubcategory)
    (hx : SSet.hoFunctor.obj.equiv _ x.obj = ((nerveT C).σ 0).app (op ⦋0⦌) a) :
    arr x = 𝟙 (pt a) := by
  rw [arr_eq x _ hx rfl rfl]
  exact (Category.id_comp _).trans ((Category.comp_id _).trans
    ((show ComposableArrows C 0 from a).map_id _))

theorem equiv_map {X Y : SSet.{u}} (f : X ⟶ Y) (x : SSet.hoFunctor.obj X) :
    SSet.hoFunctor.obj.equiv Y ((SSet.hoFunctor.map f).toFunctor.obj x) =
      f.app _ (SSet.hoFunctor.obj.equiv X x) := by
  obtain ⟨v, rfl⟩ :=
    SSet.Truncated.HomotopyCategory.mk_surjective (V := (SSet.truncation 2).obj X) x
  rfl

/-- The arrows of the edges `d₂ σ`, `d₀ σ` of a 2-simplex compose to that of `d₁ σ`. -/
theorem arr_comp (a b c : Obj (nerveT C)) (σ : (triProp (nerveT C) a b c).FullSubcategory) :
    arr ((edge₀₁ _ a b c).obj σ) ≫ arr ((edge₁₂ _ a b c).obj σ) =
      arr ((edge₀₂ _ a b c).obj σ) := by
  have e₀₁ := equiv_map ((nerveT C).δ (n := 1) 2) σ.obj
  have e₁₂ := equiv_map ((nerveT C).δ (n := 1) 0) σ.obj
  have e₀₂ := equiv_map ((nerveT C).δ (n := 1) 1) σ.obj
  let s : ComposableArrows C 2 := SSet.hoFunctor.obj.equiv _ σ.obj
  have ha : pt a = s.obj 0 :=
    (congrArg pt ((congrArg (src _) e₀₁).symm.trans σ.property.1.1)).symm
  have hb : s.obj 1 = pt b := congrArg pt ((congrArg (tgt _) e₀₁).symm.trans σ.property.1.2)
  have hb' : pt b = s.obj 1 :=
    (congrArg pt ((congrArg (src _) e₁₂).symm.trans σ.property.2.1.1)).symm
  have hc : s.obj 2 = pt c := congrArg pt ((congrArg (tgt _) e₁₂).symm.trans σ.property.2.1.2)
  rw [arr_eq ((edge₀₁ _ a b c).obj σ) _ e₀₁ ha hb,
    arr_eq ((edge₁₂ _ a b c).obj σ) _ e₁₂ hb' hc,
    arr_eq ((edge₀₂ _ a b c).obj σ) _ e₀₂ ha hc]
  change (eqToHom ha ≫ s.map' 0 1 ≫ eqToHom hb) ≫
      (eqToHom hb' ≫ s.map' 1 2 ≫ eqToHom hc) =
    eqToHom ha ≫ s.map' 0 2 ≫ eqToHom hc
  rw [s.map'_comp 0 1 2]
  simp

variable (C) in
/-- The homotopy bicategory of the nerve of `C`: `C` as a locally discrete bicategory. -/
def nerveHomotopyBicategory : HomotopyBicategory (nerveT C) where
  homEquiv := homEquiv
  idIso a x hx := eqToIso (congrArg Discrete.mk (arr_degenerate a x hx))
  compIso a b c := NatIso.ofComponents
    (fun σ => eqToIso (congrArg Discrete.mk (arr_comp a b c σ))) (fun _ => Subsingleton.elim _ _)
  associator_compIso _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  leftUnitor_compIso _ _ _ _ _ := Subsingleton.elim _ _
  rightUnitor_compIso _ _ _ _ _ := Subsingleton.elim _ _

/-- The homotopy bicategory of `BS₃`, the nerve of the symmetric group `S₃` as a one-object
category, included as a weak 2-category (Schommer-Pries, Example 5.15): the one-object locally
discrete bicategory whose 1-cells are the six permutations of `Fin 3`, composed by multiplication.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 21, prose. -/
def homotopyBicategory_permThree :
    HomotopyBicategory ((inclusion 1).obj (nerve (SingleObj (Equiv.Perm (Fin 3))))) :=
  nerveHomotopyBicategory _

/-- In `homotopyBicategory_permThree`, the 1-cells between two objects are the elements of
`S₃`. -/
theorem homotopyBicategory_permThree_hom (a b : Obj (nerveT (SingleObj (Equiv.Perm (Fin 3))))) :
    (letI := homotopyBicategory_permThree.bicat; a ⟶ b) = Discrete (Equiv.Perm (Fin 3)) :=
  rfl

end QT.Witnesses.AlgebraicTopology.SimplicialSpace.SegalCategory.Duality

