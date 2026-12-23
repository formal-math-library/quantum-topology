/-
Disjoint unions and empty surfaces in the spaces of a field theory.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Union.Space

/-!
# Disjoint unions in a field theory

A field theory takes the disjoint union of two simply labelled surfaces to the tensor product of
their spaces and a surface without points to the scalars, compatibly with morphisms,
associativity, symmetry and the unit.

## Main definitions

* `BordismPresentation.ModularFunctor.unionObjIso`, `emptyObjIso`.
* `BordismPresentation.ModularFunctor.GraphTheory.unionIso`, `GraphTheory.emptyIso`.

## Main results

* `BordismPresentation.ModularFunctor.unionObjIso_map`, `unionObjIso_assoc`, `unionObjIso_comm`,
  `unionObjIso_empty`.
* `BordismPresentation.ModularFunctor.GraphTheory.emptyIso_map`, `unionIso_map`,
  `unionIso_assoc`, `unionIso_comm`, `unionIso_empty`.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB BordismB.ParametrizedSurface TensorCat
open scoped TensorProduct

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] {S T X : ParametrizedSurface}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Representatives commute with labelling a disjoint union. -/
theorem unionLab_out (P : Union S T X) (l : S.index → SimpleClass C)
    (m : T.index → SimpleClass C) :
    (fun i => (unionLab P l m i).out) = unionLab P (fun i => (l i).out) fun i => (m i).out :=
  funext fun i => by
    simp only [unionLab, Function.comp_apply]
    rcases P.indexEquiv i with j | j <;> rfl

omit [Preadditive C] in
/-- The cobordism of a disjoint union does not see identifications of equal colours. -/
theorem eqToHom_unionCob (P : Union S T X) (A : SmoothModel S) (B : SmoothModel T)
    (Z : SmoothModel X) {n n' : X.index → C} {l : S.index → C} {m : T.index → C}
    (hn : n = unionLab P l m) (hn' : n' = unionLab P l m)
    (h : (⟨Z.decorate n⟩ : Cob (cobordismLaws C)) = ⟨Z.decorate n'⟩) :
    eqToHom h ≫ (unionCob P A B Z hn').hom = (unionCob P A B Z hn).hom := by
  subst hn hn'
  exact Category.id_comp _

/-- A disjoint union of simply labelled surfaces as a tensor product. -/
def unionObjIso (P : Union S T X) (l : S.index → SimpleClass C) (m : T.index → SimpleClass C) :
    labelObj X (unionLab P l m) ≅ labelObj S l ⊗ labelObj T m :=
  unionCob P (model S) (model T) (model X) (unionLab_out P l m)

/-- A simply labelled surface without points as the unit. -/
def emptyObjIso (E : ParametrizedSurface) [IsEmpty E.surface.carrier]
    (l : E.index → SimpleClass C) : labelObj E l ≅ 𝟙_ (Cob (cobordismLaws C)) :=
  emptyCob (model E) fun i => (l i).out

/-- It takes a disjoint union of morphisms to the tensor product. -/
theorem unionObjIso_map {S' T' X' : ParametrizedSurface} (P : Union S T X)
    (P' : Union S' T' X') (f : Morphism S S') (g : Morphism T T') (k : Morphism X X')
    {hf : S.surface.carrier ≃ₜ S'.surface.carrier} {hg : T.surface.carrier ≃ₜ T'.surface.carrier}
    {hk : X.surface.carrier ≃ₜ X'.surface.carrier} (hfr : f.IsRepresentedBy hf)
    (hgr : g.IsRepresentedBy hg) (hkr : k.IsRepresentedBy hk)
    (hcomm : ∀ x, P'.homeo (hk x) = Sum.map hf hg (P.homeo x))
    (hw : k.weight = f.weight + g.weight) (l : S'.index → SimpleClass C)
    (m : T'.index → SimpleClass C)
    (hl : unionLab P (fun i => l (f.perm i)) (fun i => m (g.perm i)) =
      fun i => unionLab P' l m (k.perm i)) :
    eqToHom (congrArg (labelObj X) hl) ≫
        cylinderMor (model X) (model X') k (fun i => (unionLab P' l m i).out) ≫
          (unionObjIso P' l m).hom =
      (unionObjIso P (fun i => l (f.perm i)) fun i => m (g.perm i)).hom ≫
        (cylinderMor (model S) (model S') f (fun i => (l i).out) ⊗ₘ
          cylinderMor (model T) (model T') g fun i => (m i).out) := by
  have hn : (fun i => (unionLab P' l m (k.perm i)).out) =
      unionLab P (fun i => (l (f.perm i)).out) fun i => (m (g.perm i)).out :=
    (congrArg (fun n : X.index → SimpleClass C => fun i => (n i).out) hl.symm).trans
      (unionLab_out P _ _)
  exact (whisker_eq _ (cylinderMor_unionCob P P' (model S) (model T) (model X) (model S')
    (model T') (model X') f g k hfr hgr hkr hcomm hw (unionLab_out P' l m) hn)).trans
      ((Category.assoc _ _ _).symm.trans (eq_whisker (eqToHom_unionCob P _ _ _ _ hn _) _))

/-- It is associative. -/
theorem unionObjIso_assoc {A B D Y Z : ParametrizedSurface} (PX : Union A B X)
    (PXD : Union X D Z) (PY : Union B D Y) (PAY : Union A Y Z)
    (h : ∀ z, Equiv.sumAssoc A.surface.carrier B.surface.carrier D.surface.carrier
      (Sum.map PX.homeo id (PXD.homeo z)) = Sum.map id PY.homeo (PAY.homeo z))
    (l : A.index → SimpleClass C) (m : B.index → SimpleClass C) (n : D.index → SimpleClass C)
    (hl : unionLab PXD (unionLab PX l m) n = unionLab PAY l (unionLab PY m n)) :
    (unionObjIso PXD (unionLab PX l m) n).hom ≫
        ((unionObjIso PX l m).hom ▷ labelObj D n) ≫ (α_ _ _ _).hom =
      eqToHom (congrArg (labelObj Z) hl) ≫ (unionObjIso PAY l (unionLab PY m n)).hom ≫
        (labelObj A l ◁ (unionObjIso PY m n).hom) :=
  (unionCob_assoc PX PXD PY PAY h (model A) (model B) (model D) (model X) (model Y) (model Z)
    (unionLab_out PXD (unionLab PX l m) n) (unionLab_out PX l m)
    ((congrArg (fun n : Z.index → SimpleClass C => fun i => (n i).out) hl).trans
      (unionLab_out PAY l (unionLab PY m n))) (unionLab_out PY m n)).trans
    ((eq_whisker (eqToHom_unionCob PAY (model A) (model Y) (model Z) _
      (unionLab_out PAY l (unionLab PY m n)) (congrArg (labelObj Z) hl)).symm _).trans
        (Category.assoc _ _ _))

/-- It is symmetric. -/
theorem unionObjIso_comm (P : Union S T X) (P' : Union T S X)
    (h : ∀ x, P'.homeo x = (P.homeo x).swap) (l : S.index → SimpleClass C)
    (m : T.index → SimpleClass C) (hl : unionLab P l m = unionLab P' m l) :
    (unionObjIso P l m).hom ≫ (β_ (labelObj S l) (labelObj T m)).hom =
      eqToHom (congrArg (labelObj X) hl) ≫ (unionObjIso P' m l).hom :=
  (unionCob_comm P P' h (model S) (model T) (model X) (unionLab_out P l m)
    ((congrArg (fun n : X.index → SimpleClass C => fun i => (n i).out) hl).trans
      (unionLab_out P' m l))).trans
    (eqToHom_unionCob P' (model T) (model S) (model X) _ (unionLab_out P' m l)
      (congrArg (labelObj X) hl)).symm

/-- The surface without points is its unit. -/
theorem unionObjIso_empty {E : ParametrizedSurface} [IsEmpty E.surface.carrier] (P : Union S E S)
    (h : ∀ x, P.homeo x = Sum.inl x) (l : S.index → SimpleClass C)
    (m : E.index → SimpleClass C) (hl : l = unionLab P l m) :
    eqToHom (congrArg (labelObj S) hl) ≫ (unionObjIso P l m).hom ≫
      (labelObj S l ◁ (emptyObjIso E m).hom) ≫ (ρ_ (labelObj S l)).hom = 𝟙 _ :=
  (Category.assoc _ _ _).symm.trans ((eq_whisker (eqToHom_unionCob P (model S) (model E) (model S)
    ((congrArg (fun n : S.index → SimpleClass C => fun i => (n i).out) hl).trans
      (unionLab_out P l m)) (unionLab_out P l m) (congrArg (labelObj S) hl)) _).trans
    ((unionCob_empty P h (model S) (model E) (model S) _).trans
      (cylinderMor_id (model S) fun i => (l i).out)))

namespace GraphTheory

variable (Th : GraphTheory C)

omit [Preadditive C] in
/-- The functor takes a square onto tensor products to a square over the inverse tensorators. -/
theorem map_square_δ {A A' B B' W W' W'' : Cob (cobordismLaws C)} (e : W ⟶ W') (c : W' ⟶ W'')
    (u' : W'' ⟶ A' ⊗ B') (u : W ⟶ A ⊗ B) (a : A ⟶ A') (b : B ⟶ B')
    (h : e ≫ c ≫ u' = u ≫ (a ⊗ₘ b)) :
    Th.functor.map e ≫ Th.functor.map c ≫ Th.functor.map u' ≫ (Th.monoidal.μIso A' B').inv =
      (Th.functor.map u ≫ (Th.monoidal.μIso A B).inv) ≫
        (Th.functor.map a ⊗ₘ Th.functor.map b) := by
  let := Th.monoidal.toOplaxMonoidal
  change _ ≫ _ ≫ _ ≫ Functor.OplaxMonoidal.δ Th.functor _ _ =
    (_ ≫ Functor.OplaxMonoidal.δ Th.functor _ _) ≫ _
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, h, Functor.map_comp,
    Category.assoc, Category.assoc, Functor.OplaxMonoidal.δ_natural]

/-- **A surface without points gives the scalars.** -/
def emptyIso (E : ParametrizedSurface) [IsEmpty E.surface.carrier]
    (l : E.index → SimpleClass C) : Th.space E l ≃ₗ[ℂ] ℂ :=
  FGModuleCat.isoToLinearEquiv (Th.functor.mapIso (emptyObjIso E l) ≪≫ Th.monoidal.εIso.symm)

/-- Morphisms of integer zero respect this. -/
theorem emptyIso_map {E F : ParametrizedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty F.surface.carrier] (f : Morphism E F) (hw : f.weight = 0)
    (l : F.index → SimpleClass C) (x : Th.space E fun i => l (f.perm i)) :
    Th.emptyIso F l (Th.spaceMap f l x) = Th.emptyIso E _ x := by
  have h := cylinderMor_emptyCob (model E) (model F) f hw fun i => (l i).out
  refine congrArg (fun y => Th.monoidal.εIso.inv y) ?_
  exact (ConcreteCategory.comp_apply _ _ x).symm.trans
    (congrArg (fun φ => φ x) ((Th.functor.map_comp _ _).symm.trans (congrArg Th.functor.map h)))

/-- **A disjoint union gives the tensor product.** -/
def unionIso (P : Union S T X) (l : S.index → SimpleClass C) (m : T.index → SimpleClass C) :
    Th.space X (unionLab P l m) ≃ₗ[ℂ] Th.space S l ⊗[ℂ] Th.space T m :=
  FGModuleCat.isoToLinearEquiv
    (Th.functor.mapIso (unionObjIso P l m) ≪≫ (Th.monoidal.μIso _ _).symm)

/-- A disjoint union of morphisms acts as the tensor product. -/
theorem unionIso_map {S' T' X' : ParametrizedSurface} (P : Union S T X) (P' : Union S' T' X')
    (f : Morphism S S') (g : Morphism T T') (k : Morphism X X')
    {hf : S.surface.carrier ≃ₜ S'.surface.carrier} {hg : T.surface.carrier ≃ₜ T'.surface.carrier}
    {hk : X.surface.carrier ≃ₜ X'.surface.carrier} (hfr : f.IsRepresentedBy hf)
    (hgr : g.IsRepresentedBy hg) (hkr : k.IsRepresentedBy hk)
    (hcomm : ∀ x, P'.homeo (hk x) = Sum.map hf hg (P.homeo x))
    (hw : k.weight = f.weight + g.weight) (l : S'.index → SimpleClass C)
    (m : T'.index → SimpleClass C)
    (hl : unionLab P (fun i => l (f.perm i)) (fun i => m (g.perm i)) =
      fun i => unionLab P' l m (k.perm i))
    (x : Th.space X (unionLab P (fun i => l (f.perm i)) fun i => m (g.perm i))) :
    Th.unionIso P' l m (Th.spaceMap k _ (congrLab (Th.space X) hl x)) =
      TensorProduct.map (Th.spaceMap f l).toLinearMap (Th.spaceMap g m).toLinearMap
        (Th.unionIso P _ _ x) := by
  have key := Th.map_square_δ
    (eqToHom (congrArg (labelObj X) hl))
    (cylinderMor (model X) (model X') k fun i => (unionLab P' l m i).out)
    (unionObjIso P' l m).hom
    (unionObjIso P (fun i => l (f.perm i)) fun i => m (g.perm i)).hom
    (cylinderMor (model S) (model S') f fun i => (l i).out)
    (cylinderMor (model T) (model T') g fun i => (m i).out)
    (unionObjIso_map P P' f g k hfr hgr hkr hcomm hw l m hl)
  rw [congrLab_space]
  exact congrArg (fun φ => φ x) key

/-- The isomorphisms of disjoint unions are associative. -/
theorem unionIso_assoc {A B D Y Z : ParametrizedSurface} (PX : Union A B X)
    (PXD : Union X D Z) (PY : Union B D Y) (PAY : Union A Y Z)
    (h : ∀ z, Equiv.sumAssoc A.surface.carrier B.surface.carrier D.surface.carrier
      (Sum.map PX.homeo id (PXD.homeo z)) = Sum.map id PY.homeo (PAY.homeo z))
    (l : A.index → SimpleClass C) (m : B.index → SimpleClass C) (n : D.index → SimpleClass C)
    (hl : unionLab PXD (unionLab PX l m) n = unionLab PAY l (unionLab PY m n))
    (x : Th.space Z (unionLab PXD (unionLab PX l m) n)) :
    TensorProduct.assoc ℂ (Th.space A l) (Th.space B m) (Th.space D n)
        (TensorProduct.map (Th.unionIso PX l m).toLinearMap LinearMap.id
          (Th.unionIso PXD _ n x)) =
      TensorProduct.map LinearMap.id (Th.unionIso PY m n).toLinearMap
        (Th.unionIso PAY l _ (congrLab (Th.space Z) hl x)) := by
  let := Th.monoidal.toOplaxMonoidal
  let δ := Functor.OplaxMonoidal.δ Th.functor
  have key : (Th.functor.map (unionObjIso PXD (unionLab PX l m) n).hom ≫ δ _ _) ≫
      ((Th.functor.map (unionObjIso PX l m).hom ≫ δ _ _) ▷ Th.functor.obj (labelObj D n)) ≫
        (α_ _ _ _).hom =
      Th.functor.map (eqToHom (congrArg (labelObj Z) hl)) ≫
        (Th.functor.map (unionObjIso PAY l (unionLab PY m n)).hom ≫ δ _ _) ≫
          (Th.functor.obj (labelObj A l) ◁ (Th.functor.map (unionObjIso PY m n).hom ≫ δ _ _)) := by
    rw [comp_whiskerRight, Category.assoc, Category.assoc,
      Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.OplaxMonoidal.associativity,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
      unionObjIso_assoc PX PXD PY PAY h l m n hl]
    simp only [δ, Functor.map_comp, Category.assoc, whiskerLeft_comp,
      Functor.OplaxMonoidal.δ_natural_right_assoc]
  rw [congrLab_space]
  exact congrArg (fun φ => φ x) key

/-- The isomorphisms of disjoint unions are symmetric. -/
theorem unionIso_comm (P : Union S T X) (P' : Union T S X)
    (h : ∀ x, P'.homeo x = (P.homeo x).swap) (l : S.index → SimpleClass C)
    (m : T.index → SimpleClass C) (hl : unionLab P l m = unionLab P' m l)
    (x : Th.space X (unionLab P l m)) :
    Th.unionIso P' m l (congrLab (Th.space X) hl x) =
      TensorProduct.comm ℂ (Th.space S l) (Th.space T m) (Th.unionIso P l m x) := by
  have hβ : Th.functor.map (β_ (labelObj S l) (labelObj T m)).hom ≫
      (Th.monoidal.μIso (labelObj T m) (labelObj S l)).inv =
      (Th.monoidal.μIso (labelObj S l) (labelObj T m)).inv ≫
        (β_ (Th.functor.obj (labelObj S l)) (Th.functor.obj (labelObj T m))).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, ← Th.braided, Iso.inv_hom_id_assoc]
  have key : Th.functor.map (eqToHom (congrArg (labelObj X) hl)) ≫
      Th.functor.map (unionObjIso P' m l).hom ≫
        (Th.monoidal.μIso (labelObj T m) (labelObj S l)).inv =
      (Th.functor.map (unionObjIso P l m).hom ≫
        (Th.monoidal.μIso (labelObj S l) (labelObj T m)).inv) ≫
        (β_ (Th.functor.obj (labelObj S l)) (Th.functor.obj (labelObj T m))).hom := by
    rw [Category.assoc, ← hβ, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      unionObjIso_comm P P' h l m hl]
  rw [congrLab_space]
  exact congrArg (fun φ => φ x) key

/-- The empty surface is the unit. -/
theorem unionIso_empty {E : ParametrizedSurface} [IsEmpty E.surface.carrier] (P : Union S E S)
    (h : ∀ x, P.homeo x = Sum.inl x) (l : S.index → SimpleClass C)
    (m : E.index → SimpleClass C) (hl : l = unionLab P l m) (x : Th.space S l) :
    Th.unionIso P l m (congrLab (Th.space S) hl x) = x ⊗ₜ[ℂ] (Th.emptyIso E m).symm 1 := by
  let := Th.monoidal.toOplaxMonoidal
  have key : Th.functor.map (eqToHom (congrArg (labelObj S) hl)) ≫
      (Th.functor.map (unionObjIso P l m).hom ≫
        Functor.OplaxMonoidal.δ Th.functor (labelObj S l) (labelObj E m)) ≫
        (Th.functor.obj (labelObj S l) ◁
          (Th.functor.map (emptyObjIso E m).hom ≫ Functor.OplaxMonoidal.η Th.functor)) ≫
          (ρ_ (Th.functor.obj (labelObj S l))).hom = 𝟙 _ := by
    rw [whiskerLeft_comp, Category.assoc, Category.assoc,
      Functor.OplaxMonoidal.δ_natural_right_assoc,
      Functor.OplaxMonoidal.right_unitality_hom, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, unionObjIso_empty P h l m hl, CategoryTheory.Functor.map_id]
  refine ((TensorProduct.congr (LinearEquiv.refl ℂ (Th.space S l)) (Th.emptyIso E m)).trans
    (TensorProduct.rid ℂ (Th.space S l))).injective ?_
  refine Eq.trans (b := x) ?_ (by simp)
  rw [congrLab_space]
  exact congrArg (fun φ => φ x) key

end GraphTheory

end BordismPresentation.ModularFunctor

end
