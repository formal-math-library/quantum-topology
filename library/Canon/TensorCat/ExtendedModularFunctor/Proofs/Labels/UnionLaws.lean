/-
Disjoint unions and the empty surface for all labels.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.GluingLaws

/-!
# Disjoint unions for all labels

The empty surface gives the scalars and a disjoint union the tensor product of the extended
spaces, compatibly with morphisms, associativity, symmetry, the unit and gluing.

## Main definitions

* `BordismPresentation.ModularFunctor.LabelCore.emptyExt`,
  `BordismPresentation.ModularFunctor.LabelCore.unionExt`: the isomorphisms.
-/

universe v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface
open scoped TensorProduct DirectSum

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- An empty surface has no circles. -/
theorem isEmpty_index (E : ParametrizedSurface) [IsEmpty E.surface.carrier] : IsEmpty E.index :=
  ⟨fun i => isEmptyElim (E.disc i 0)⟩

variable {C : Type u} [Category.{v} C]

omit [Category.{v} C] in
/-- The labels at a circle of the first part. -/
theorem labels_inl {S T X : ParametrizedSurface} (P : Union S T X) (l : S.index → C)
    (m : T.index → C) (i : S.index) : P.labels l m (P.indexEquiv.symm (.inl i)) = l i := by
  simp [Union.labels]

omit [Category.{v} C] in
/-- The labels at a circle of the second part. -/
theorem labels_inr {S T X : ParametrizedSurface} (P : Union S T X) (l : S.index → C)
    (m : T.index → C) (j : T.index) : P.labels l m (P.indexEquiv.symm (.inr j)) = m j := by
  simp [Union.labels]

/-- The classes at a circle of the first part. -/
theorem unionLab_inl {β : Type*} {S T X : ParametrizedSurface} (P : Union S T X)
    (a : S.index → β) (b : T.index → β) (i : S.index) :
    unionLab P a b (P.indexEquiv.symm (.inl i)) = a i := by
  simp [unionLab]

/-- The classes at a circle of the second part. -/
theorem unionLab_inr {β : Type*} {S T X : ParametrizedSurface} (P : Union S T X)
    (a : S.index → β) (b : T.index → β) (j : T.index) :
    unionLab P a b (P.indexEquiv.symm (.inr j)) = b j := by
  simp [unionLab]

/-- A circle of a disjoint union is one of a part. -/
theorem union_cases {S T X : ParametrizedSurface} (P : Union S T X) (k : X.index) :
    (∃ i, P.indexEquiv.symm (.inl i) = k) ∨ ∃ j, P.indexEquiv.symm (.inr j) = k := by
  rcases h : P.indexEquiv k with i | j
  · exact .inl ⟨i, P.indexEquiv.symm_apply_eq.2 h.symm⟩
  · exact .inr ⟨j, P.indexEquiv.symm_apply_eq.2 h.symm⟩

/-- Every labelling of a disjoint union comes from labellings of the parts. -/
theorem exists_eq_unionLab {β : Type*} {S T X : ParametrizedSurface} (P : Union S T X)
    (lab : X.index → β) : ∃ a b, lab = unionLab P a b := by
  refine ⟨fun i => lab (P.indexEquiv.symm (.inl i)), fun j => lab (P.indexEquiv.symm (.inr j)),
    funext fun k => ?_⟩
  rcases union_cases P k with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [unionLab_inl]
  · rw [unionLab_inr]

namespace LabelCore

variable [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ} (core : LabelCore θ r)

attribute [local instance] indexFintype

/-- The extended space of the empty surface is the scalars. -/
def emptyExt (E : ParametrizedSurface) [IsEmpty E.surface.carrier] (l : E.index → C) :
    core.ExtSpace E l ≃ₗ[ℂ] ℂ :=
  have := isEmpty_index E
  (Labels.Ext.emptyEquiv (isEmptyElim : E.index → SimpleClass C) l).trans (core.emptyIso E _)

omit [IsFusion ℂ C] in
/-- The scalar of an element, read at any labelling and family of morphisms. -/
theorem emptyExt_eq (E : ParametrizedSurface) [IsEmpty E.surface.carrier] (l : E.index → C)
    (F : core.ExtSpace E l) (lab : E.index → SimpleClass C) (φ : ∀ i, l i ⟶ (lab i).out) :
    core.emptyExt E l F = core.emptyIso E lab (F lab φ) := by
  have := isEmpty_index E
  obtain rfl := Subsingleton.elim lab isEmptyElim
  exact congrArg (core.emptyIso E _) (Labels.Ext.emptyEquiv_apply _ l F φ)

/-- Morphisms of integer zero respect the isomorphism of the empty surface. -/
theorem emptyExt_map {E F : ParametrizedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty F.surface.carrier] (f : Morphism E F) (hf : f.weight = 0) {l l' : F.index → C}
    (η : l ⟶ l') (x : core.ExtSpace E fun i => l (f.perm i)) :
    core.emptyExt F l' (Labels.Ext.map η (core.mapExt f l x)) = core.emptyExt E _ x := by
  have := isEmpty_index F
  rw [core.emptyExt_eq F l' _ isEmptyElim isEmptyElim, Labels.Ext.map_apply, mapExt_apply,
    core.emptyIso_map f hf]
  exact (core.emptyExt_eq E _ x _ _).symm

/-- The extended space of a disjoint union is the tensor product. -/
def unionExt {S T X : ParametrizedSurface} (P : Union S T X) (l : S.index → C)
    (m : T.index → C) :
    core.ExtSpace X (P.labels l m) ≃ₗ[ℂ] core.ExtSpace S l ⊗[ℂ] core.ExtSpace T m :=
  Labels.Ext.unionEquiv P.indexEquiv (core.unionIso P) l m

/-- The values of a product at labels of the two parts. -/
theorem unionExt_symm_apply {S T X : ParametrizedSurface} (P : Union S T X) (l : S.index → C)
    (m : T.index → C) (F : core.ExtSpace S l) (G : core.ExtSpace T m)
    (a : S.index → SimpleClass C) (b : T.index → SimpleClass C)
    (φ : ∀ k, P.labels l m k ⟶ (unionLab P a b k).out) :
    (core.unionExt P l m).symm (F ⊗ₜ G) (unionLab P a b) φ = (core.unionIso P a b).symm
      (F a (fun i => eqToHom (labels_inl P l m i).symm ≫ φ (P.indexEquiv.symm (.inl i)) ≫
          eqToHom (congrArg SimpleClass.out (unionLab_inl P a b i))) ⊗ₜ
        G b (fun j => eqToHom (labels_inr P l m j).symm ≫ φ (P.indexEquiv.symm (.inr j)) ≫
          eqToHom (congrArg SimpleClass.out (unionLab_inr P a b j)))) := by
  have ha : (fun i => unionLab P a b (P.indexEquiv.symm (.inl i))) = a :=
    funext (unionLab_inl P a b)
  have hb : (fun j => unionLab P a b (P.indexEquiv.symm (.inr j))) = b :=
    funext (unionLab_inr P a b)
  refine (Labels.Ext.ofTensor_tmul P.indexEquiv (core.unionIso P) l m F G (unionLab P a b)
    φ).trans ?_
  rw [← Labels.Ext.eval_congr F ha (φ := Labels.Ext.restrictLeft P.indexEquiv l m _ φ) fun i => ?_,
    ← Labels.Ext.eval_congr G hb (φ := Labels.Ext.restrictRight P.indexEquiv l m _ φ) fun j => ?_]
  · exact core.unionIso_symm_congr P ha hb _ _ _
  · exact Category.assoc _ _ _
  · exact Category.assoc _ _ _

/-- The isomorphisms of disjoint unions are natural in the labels. -/
theorem unionExt_natural {S T X : ParametrizedSurface} (P : Union S T X) {l l' : S.index → C}
    {m m' : T.index → C} (η : l ⟶ l') (ξ : m ⟶ m') (x : core.ExtSpace X (P.labels l m)) :
    core.unionExt P l' m' (Labels.Ext.map (P.labelsMap η ξ) x) =
      TensorProduct.map (Labels.Ext.map η) (Labels.Ext.map ξ) (core.unionExt P l m x) := by
  obtain ⟨z, rfl⟩ := (core.unionExt P l m).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply]
  refine Labels.Ext.map_ofTensor P.indexEquiv (core.unionIso P) η ξ (P.labelsMap η ξ)
    (fun i => ?_) (fun j => ?_) z
  · have key : ∀ s (h : s = Sum.inl i), eqToHom (congrArg (Sum.elim l m) h).symm ≫
        Sum.rec (motive := fun s => Sum.elim l m s ⟶ Sum.elim l' m' s) η ξ s =
          η i ≫ eqToHom (congrArg (Sum.elim l' m') h).symm := by
      rintro _ rfl
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    exact key _ (P.indexEquiv.apply_symm_apply _)
  · have key : ∀ s (h : s = Sum.inr j), eqToHom (congrArg (Sum.elim l m) h).symm ≫
        Sum.rec (motive := fun s => Sum.elim l m s ⟶ Sum.elim l' m' s) η ξ s =
          ξ j ≫ eqToHom (congrArg (Sum.elim l' m') h).symm := by
      rintro _ rfl
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    exact key _ (P.indexEquiv.apply_symm_apply _)

/-- A disjoint union of morphisms acts as the tensor product. -/
theorem unionExt_map {S T X S' T' X' : ParametrizedSurface} (P : Union S T X)
    (P' : Union S' T' X') (f : Morphism S S') (g : Morphism T T') (k : Morphism X X')
    (hf : S.surface.carrier ≃ₜ S'.surface.carrier) (hg : T.surface.carrier ≃ₜ T'.surface.carrier)
    (hk : X.surface.carrier ≃ₜ X'.surface.carrier)
    (h1 : f.IsRepresentedBy hf) (h2 : g.IsRepresentedBy hg) (h3 : k.IsRepresentedBy hk)
    (h4 : ∀ x, P'.homeo (hk x) = Sum.map hf hg (P.homeo x))
    (h5 : ∀ i, P'.indexEquiv (k.perm i) = Sum.map f.perm g.perm (P.indexEquiv i))
    (h6 : k.weight = f.weight + g.weight) (l : S'.index → C) (m : T'.index → C)
    (hl : P.labels (fun i => l (f.perm i)) (fun i => m (g.perm i)) =
      fun i => P'.labels l m (k.perm i))
    (x : core.ExtSpace X (P.labels (fun i => l (f.perm i)) fun i => m (g.perm i))) :
    core.unionExt P' l m (core.mapExt k _ (Labels.Ext.map (eqToHom hl :) x)) =
      TensorProduct.map (core.mapExt f l).toLinearMap (core.mapExt g m).toLinearMap
        (core.unionExt P _ _ x) := by
  obtain ⟨z, rfl⟩ :=
    (core.unionExt P (fun i => l (f.perm i)) fun i => m (g.perm i)).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul F G =>
    refine funext fun lab => MultilinearMap.ext fun φ => ?_
    obtain ⟨a, b, rfl⟩ := exists_eq_unionLab P' lab
    have hpl : ∀ i, k.perm (P.indexEquiv.symm (.inl i)) = P'.indexEquiv.symm (.inl (f.perm i)) :=
      fun i => by rw [Equiv.eq_symm_apply, h5]; simp
    have hpr : ∀ j, k.perm (P.indexEquiv.symm (.inr j)) = P'.indexEquiv.symm (.inr (g.perm j)) :=
      fun j => by rw [Equiv.eq_symm_apply, h5]; simp
    have hh : unionLab P (fun i => a (f.perm i)) (fun j => b (g.perm j)) =
        fun i => unionLab P' a b (k.perm i) := funext fun i => by
      rcases union_cases P i with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [unionLab_inl, hpl, unionLab_inl]
      · rw [unionLab_inr, hpr, unionLab_inr]
    rw [TensorProduct.map_tmul, unionExt_symm_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      mapExt_apply, mapExt_apply, mapExt_apply, eqToHom_map,
      ← core.unionIso_map_symm P P' f g k hf hg hk h1 h2 h3 h4 h5 h6 a b hh]
    refine congrArg (core.map k _) ?_
    rw [← Labels.Ext.eval_congr _ hh (φ := fun i => (eqToHom (congrFun hl i) ≫ φ (k.perm i)) ≫
      eqToHom (congrArg SimpleClass.out (congrFun hh i).symm)) fun i => by simp,
      unionExt_symm_apply]
    congr 4
    · funext i
      rw [family_congr φ (hpl i)]
      simp
    · funext j
      rw [family_congr φ (hpr j)]
      simp

/-- Disjoint unions are associative. -/
theorem unionExt_assoc {A B D X Y Z : ParametrizedSurface} (PX : Union A B X) (PXD : Union X D Z)
    (PY : Union B D Y) (PAY : Union A Y Z)
    (h1 : ∀ z, Equiv.sumAssoc A.surface.carrier B.surface.carrier D.surface.carrier
      (Sum.map PX.homeo id (PXD.homeo z)) = Sum.map id PY.homeo (PAY.homeo z))
    (h2 : ∀ i, Equiv.sumAssoc A.index B.index D.index
      (Sum.map PX.indexEquiv id (PXD.indexEquiv i)) = Sum.map id PY.indexEquiv (PAY.indexEquiv i))
    (l : A.index → C) (m : B.index → C) (n : D.index → C)
    (hl : PXD.labels (PX.labels l m) n = PAY.labels l (PY.labels m n))
    (x : core.ExtSpace Z (PXD.labels (PX.labels l m) n)) :
    TensorProduct.assoc ℂ (core.ExtSpace A l) (core.ExtSpace B m) (core.ExtSpace D n)
        (TensorProduct.map (core.unionExt PX l m).toLinearMap LinearMap.id
          (core.unionExt PXD _ n x)) =
      TensorProduct.map LinearMap.id (core.unionExt PY m n).toLinearMap
        (core.unionExt PAY l _ (Labels.Ext.map (eqToHom hl :) x)) := by
  obtain ⟨z, rfl⟩ := (core.unionExt PXD (PX.labels l m) n).symm.surjective x
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul w H =>
    obtain ⟨w, rfl⟩ := (core.unionExt PX l m).symm.surjective w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, TensorProduct.add_tmul, hw, hw']
    | tmul F G =>
      have key : Labels.Ext.map (eqToHom hl :) ((core.unionExt PXD _ n).symm
          ((core.unionExt PX l m).symm (F ⊗ₜ G) ⊗ₜ H)) =
          (core.unionExt PAY l _).symm (F ⊗ₜ (core.unionExt PY m n).symm (G ⊗ₜ H)) := by
        refine funext fun lab => MultilinearMap.ext fun φ => ?_
        obtain ⟨a, bc, rfl⟩ := exists_eq_unionLab PAY lab
        obtain ⟨b, c, rfl⟩ := exists_eq_unionLab PY bc
        have hA : ∀ i, PXD.indexEquiv.symm (.inl (PX.indexEquiv.symm (.inl i))) =
            PAY.indexEquiv.symm (.inl i) := fun i => by
          rw [Equiv.eq_symm_apply]
          refine (Sum.map_injective.2 ⟨Function.injective_id, PY.indexEquiv.injective⟩) ?_
          rw [← h2]
          simp
        have hB : ∀ i, PXD.indexEquiv.symm (.inl (PX.indexEquiv.symm (.inr i))) =
            PAY.indexEquiv.symm (.inr (PY.indexEquiv.symm (.inl i))) := fun i => by
          rw [Equiv.eq_symm_apply]
          refine (Sum.map_injective.2 ⟨Function.injective_id, PY.indexEquiv.injective⟩) ?_
          rw [← h2]
          simp
        have hD : ∀ i, PXD.indexEquiv.symm (.inr i) =
            PAY.indexEquiv.symm (.inr (PY.indexEquiv.symm (.inr i))) := fun i => by
          rw [Equiv.eq_symm_apply]
          refine (Sum.map_injective.2 ⟨Function.injective_id, PY.indexEquiv.injective⟩) ?_
          rw [← h2]
          simp
        have hh : unionLab PXD (unionLab PX a b) c = unionLab PAY a (unionLab PY b c) :=
          funext fun i => by
            rcases union_cases PXD i with ⟨i, rfl⟩ | ⟨j, rfl⟩
            · rcases union_cases PX i with ⟨i, rfl⟩ | ⟨j, rfl⟩
              · rw [unionLab_inl, unionLab_inl, hA, unionLab_inl]
              · rw [unionLab_inl, unionLab_inr, hB, unionLab_inr, unionLab_inl]
            · rw [unionLab_inr, hD, unionLab_inr, unionLab_inr]
        rw [eqToHom_map, unionExt_symm_apply, unionExt_symm_apply,
          ← core.unionIso_assoc_symm PX PXD PY PAY h1 h2 a b c hh,
          ← Labels.Ext.eval_congr _ hh (φ := fun i => (eqToHom (congrFun hl i) ≫ φ i) ≫
            eqToHom (congrArg SimpleClass.out (congrFun hh i).symm)) fun i => by simp,
          unionExt_symm_apply, unionExt_symm_apply]
        congr 6
        · funext i
          rw [family_congr φ (hA i)]
          simp
        · funext i
          rw [family_congr φ (hB i)]
          simp
        · funext i
          rw [family_congr φ (hD i)]
          simp
      simp [key]

/-- Disjoint unions are symmetric. -/
theorem unionExt_comm {S T X : ParametrizedSurface} (P : Union S T X) (P' : Union T S X)
    (h1 : ∀ x, P'.homeo x = (P.homeo x).swap)
    (h2 : ∀ i, P'.indexEquiv i = (P.indexEquiv i).swap)
    (l : S.index → C) (m : T.index → C) (hl : P.labels l m = P'.labels m l)
    (x : core.ExtSpace X (P.labels l m)) :
    core.unionExt P' m l (Labels.Ext.map (eqToHom hl :) x) =
      TensorProduct.comm ℂ (core.ExtSpace S l) (core.ExtSpace T m) (core.unionExt P l m x) := by
  obtain ⟨z, rfl⟩ := (core.unionExt P l m).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul F G =>
    refine funext fun lab => MultilinearMap.ext fun φ => ?_
    obtain ⟨b, a, rfl⟩ := exists_eq_unionLab P' lab
    have hL : ∀ i, P'.indexEquiv.symm (.inr i) = P.indexEquiv.symm (.inl i) := fun i => by
      rw [Equiv.symm_apply_eq, h2]; simp
    have hR : ∀ j, P'.indexEquiv.symm (.inl j) = P.indexEquiv.symm (.inr j) := fun j => by
      rw [Equiv.symm_apply_eq, h2]; simp
    have hh : unionLab P a b = unionLab P' b a := funext fun i => by
      simp [unionLab, h2]
      rcases P.indexEquiv i with i | j <;> rfl
    rw [TensorProduct.comm_tmul, eqToHom_map, unionExt_symm_apply,
      ← core.unionIso_comm_symm P P' h1 h2 a b hh,
      ← Labels.Ext.eval_congr _ hh (φ := fun i => (eqToHom (congrFun hl i) ≫ φ i) ≫
        eqToHom (congrArg SimpleClass.out (congrFun hh i).symm)) fun i => by simp,
      unionExt_symm_apply]
    congr 4
    · funext i
      rw [family_congr φ (hL i).symm]
      simp
    · funext j
      rw [family_congr φ (hR j).symm]
      simp

/-- The empty surface is the unit of disjoint union. -/
theorem unionExt_empty {S E : ParametrizedSurface} [IsEmpty E.surface.carrier]
    (P : Union S E S) (h1 : ∀ x, P.homeo x = Sum.inl x) (h2 : ∀ i, P.indexEquiv i = Sum.inl i)
    (l : S.index → C) (m : E.index → C) (hl : l = P.labels l m) (x : core.ExtSpace S l) :
    core.unionExt P l m (Labels.Ext.map (eqToHom hl :) x) =
      x ⊗ₜ[ℂ] (core.emptyExt E m).symm 1 := by
  have := isEmpty_index E
  rw [← LinearEquiv.eq_symm_apply]
  refine funext fun lab => MultilinearMap.ext fun φ => ?_
  obtain ⟨a, b, rfl⟩ := exists_eq_unionLab P lab
  have hL : ∀ i, P.indexEquiv.symm (.inl i) = i := fun i => by
    rw [Equiv.symm_apply_eq, h2]
  have hh : a = unionLab P a b := funext fun i => by simp [unionLab, h2]
  have h3 : ∀ ψ, ((core.emptyExt E m).symm 1) b ψ = (core.emptyIso E b).symm 1 := fun ψ => by
    rw [LinearEquiv.eq_symm_apply, ← core.emptyExt_eq E m _ b ψ, LinearEquiv.apply_symm_apply]
  rw [eqToHom_map, ← Labels.Ext.eval_congr _ hh (φ := fun i => (eqToHom (congrFun hl i) ≫ φ i) ≫
      eqToHom (congrArg SimpleClass.out (congrFun hh i).symm)) fun i => by simp,
    unionExt_symm_apply, h3, core.unionIso_empty_symm P h1 h2 a b hh]
  congr 3
  funext i
  rw [family_congr φ (hL i)]
  simp

/-- Gluing commutes with disjoint union. -/
theorem glueExt_union {S S' T X X' : ParametrizedSurface} {a b : S.index} (G : Gluing S a b S')
    (P : Union S T X) (P' : Union S' T X')
    (G' : Gluing X (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) X')
    (h1 : ∀ x ∈ X.body, P'.homeo (G'.toFun x) = Sum.map G.toFun id (P.homeo x))
    (h2 : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k))
    (l : S'.index → C) (m : T.index → C) (i : SimpleClass C)
    (hl : G'.labels i.out (i.out)ᘁ (P'.labels l m) = P.labels (G.labels i.out (i.out)ᘁ l) m)
    (x : core.ExtSpace X' (P'.labels l m)) :
    core.unionExt P _ m (Labels.Ext.map (eqToHom hl :) (core.glueExt G' _ x i)) =
      TensorProduct.map
        (DirectSum.component ℂ (SimpleClass C)
            (fun i => core.ExtSpace S (G.labels i.out (i.out)ᘁ l)) i ∘ₗ
          (core.glueExt G l).toLinearMap)
        LinearMap.id (core.unionExt P' l m x) := by
  have hkl : ∀ k, G'.keep (P'.indexEquiv.symm (.inl k)) = P.indexEquiv.symm (.inl (G.keep k)) :=
    fun k => by rw [Equiv.eq_symm_apply, h2]; simp
  have hkr : ∀ k, G'.keep (P'.indexEquiv.symm (.inr k)) = P.indexEquiv.symm (.inr k) :=
    fun k => by rw [Equiv.eq_symm_apply, h2]; simp
  have hlab : ∀ p : SimpleClass C, P.labels (G.labels p.out (p.out)ᘁ l) m =
      G'.labels p.out (p.out)ᘁ (P'.labels l m) := fun p => funext fun s => by
    rcases union_cases P s with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [labels_inl]
      rcases Labels.keep_cases G s with ⟨k, rfl⟩ | rfl | rfl
      · rw [Labels.labels_keep, ← hkl, Labels.labels_keep, labels_inl]
      · rw [Labels.labels_fst, Labels.labels_fst]
      · rw [Labels.labels_snd, Labels.labels_snd]
    · rw [labels_inr, ← hkr, Labels.labels_keep, labels_inr]
  obtain ⟨z, rfl⟩ := (core.unionExt P' l m).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, DirectSum.add_apply, hz, hz']
  | tmul y H =>
    induction y using core.glueExt_induction G l with
    | h0 => simp
    | hadd y y' hy hy' => simp only [TensorProduct.add_tmul, map_add, DirectSum.add_apply, hy, hy']
    | h p F =>
      have key : (core.unionExt P' l m).symm (core.glueSummand G l p F ⊗ₜ H) =
          core.glueSummand G' _ p (Labels.Ext.map (eqToHom (hlab p) :)
            ((core.unionExt P _ m).symm (F ⊗ₜ H))) := by
        refine funext fun lab => MultilinearMap.ext fun φ => ?_
        obtain ⟨α, β, rfl⟩ := exists_eq_unionLab P' lab
        have hh : unionLab P (glueLab G p (SimpleClass.dual ℂ p) α) β =
            glueLab G' p (SimpleClass.dual ℂ p) (unionLab P' α β) := funext fun s => by
          rcases union_cases P s with ⟨s, rfl⟩ | ⟨s, rfl⟩
          · rw [unionLab_inl]
            rcases Labels.keep_cases G s with ⟨k, rfl⟩ | rfl | rfl
            · rw [Labels.glueLab_keep, ← hkl, Labels.glueLab_keep, unionLab_inl]
            · rw [Labels.glueLab_fst, Labels.glueLab_fst]
            · rw [Labels.glueLab_snd, Labels.glueLab_snd]
          · rw [unionLab_inr, ← hkr, Labels.glueLab_keep, unionLab_inr]
        rw [unionExt_symm_apply, glueSummand_apply, glueSummand_apply,
          ← core.glue_union_symm G P P' G' h1 h2 α β p _ (pairing p) hh]
        refine congrArg (core.glue G' _ p _ (pairing p)) ?_
        rw [eqToHom_map,
          ← Labels.Ext.eval_congr _ hh (φ := fun s => (eqToHom (congrFun (hlab p) s) ≫
            Labels.Ext.glueFamily G' _ p _ (dualOutIso p).hom _ φ s) ≫
              eqToHom (congrArg SimpleClass.out (congrFun hh s).symm)) fun s => by simp,
          unionExt_symm_apply]
        congr 4
        · funext s
          rcases Labels.keep_cases G s with ⟨k, rfl⟩ | rfl | rfl
          · rw [family_congr (Labels.Ext.glueFamily G' (P'.labels l m) p _ (dualOutIso p).hom _ φ)
              (hkl k).symm, Labels.Ext.glueFamily_keep, Labels.Ext.glueFamily_keep]
            simp
          · rw [Labels.Ext.glueFamily_fst, Labels.Ext.glueFamily_fst]
            simp
          · rw [Labels.Ext.glueFamily_snd, Labels.Ext.glueFamily_snd]
            simp
        · funext s
          rw [family_congr (Labels.Ext.glueFamily G' (P'.labels l m) p _ (dualOutIso p).hom _ φ)
            (hkr s).symm, Labels.Ext.glueFamily_keep]
          simp
      rw [key, TensorProduct.map_tmul]
      rcases eq_or_ne p i with rfl | hp
      · rw [glueExt_glueSummand_self, LinearMap.comp_apply, LinearEquiv.coe_coe]
        show _ = (core.glueExt G l (core.glueSummand G l p F) p) ⊗ₜ[ℂ] _
        rw [glueExt_glueSummand_self, ← LinearEquiv.eq_symm_apply]
        refine funext fun lab => MultilinearMap.ext fun φ => ?_
        rw [eqToHom_map, eqToHom_map]
        refine congrArg (fun ψ => ((core.unionExt P _ m).symm (F ⊗ₜ H)) lab ψ) (funext fun s => ?_)
        simp
      · rw [glueExt_glueSummand_ne _ _ _ hp, LinearMap.comp_apply, LinearEquiv.coe_coe]
        show _ = (core.glueExt G l (core.glueSummand G l p F) i) ⊗ₜ[ℂ] _
        rw [glueExt_glueSummand_ne _ _ _ hp]
        simp

end LabelCore

end BordismPresentation.ModularFunctor

end
