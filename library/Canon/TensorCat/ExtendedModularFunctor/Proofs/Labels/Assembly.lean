/-
A modular functor on simple labels gives one extended by the category.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.FusionMoves

/-!
# From simple labels to a category of labels

A modular functor on simple labels extends to all labels in the category, and then twists,
braidings, fusions and S-moves act by the data of the category.

## Main results

* `BordismPresentation.ModularFunctor.LabelCore.exists_extendedModularFunctor`.
-/

universe v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface
open scoped TensorProduct DirectSum

noncomputable section

namespace BordismPresentation.ModularFunctor.LabelCore

attribute [local instance] indexFintype

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ}
  (core : LabelCore θ r) (hθ : IsRibbon θ)
  (hC : TensorCat.IsSemisimple C ∧ Finite (SimpleClass C))

section Transport

variable {A B D X Y A' B' D' X' Y' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
  [Module ℂ B] [AddCommGroup D] [Module ℂ D] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
  [Module ℂ Y] [AddCommGroup A'] [Module ℂ A'] [AddCommGroup B'] [Module ℂ B'] [AddCommGroup D']
  [Module ℂ D'] [AddCommGroup X'] [Module ℂ X'] [AddCommGroup Y'] [Module ℂ Y']

omit [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C]
  [BraidedCategory C] [RightRigidCategory C] in
/-- Associativity of tensor decompositions passes along isomorphisms. -/
theorem assoc_transport (eA : A ≃ₗ[ℂ] A') (eB : B ≃ₗ[ℂ] B') (eD : D ≃ₗ[ℂ] D') (eX : X ≃ₗ[ℂ] X')
    (eY : Y ≃ₗ[ℂ] Y') (u : X ≃ₗ[ℂ] A ⊗[ℂ] B) (u' : X' ≃ₗ[ℂ] A' ⊗[ℂ] B')
    (v : Y ≃ₗ[ℂ] B ⊗[ℂ] D) (v' : Y' ≃ₗ[ℂ] B' ⊗[ℂ] D')
    (hu : ∀ x, TensorProduct.congr eA eB (u x) = u' (eX x))
    (hv : ∀ y, TensorProduct.congr eB eD (v y) = v' (eY y)) {z : X ⊗[ℂ] D} {w : A ⊗[ℂ] Y}
    (h : TensorProduct.assoc ℂ A' B' D'
        (TensorProduct.map u'.toLinearMap LinearMap.id (TensorProduct.congr eX eD z)) =
      TensorProduct.map LinearMap.id v'.toLinearMap (TensorProduct.congr eA eY w)) :
    TensorProduct.assoc ℂ A B D (TensorProduct.map u.toLinearMap LinearMap.id z) =
      TensorProduct.map LinearMap.id v.toLinearMap w := by
  refine (TensorProduct.congr eA (TensorProduct.congr eB eD)).injective ?_
  refine Eq.trans (Eq.trans ?_ h) ?_
  · clear h
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul x d =>
      simp only [TensorProduct.congr_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe, ← hu]
      generalize u x = k
      induction k using TensorProduct.induction_on with
      | zero => simp
      | add k k' hk hk' => simp only [map_add, TensorProduct.add_tmul, hk, hk']
      | tmul a b => simp
  · clear h
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | tmul a y =>
      simp only [TensorProduct.congr_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe, ← hv]

end Transport

/-- The extended space in coordinates. -/
abbrev coords (S : ParametrizedSurface) (l : S.index → C) :
    (Labels.extFunctor (core.space S)).obj l ≃ₗ[ℂ] core.ExtSpace S l :=
  Labels.extEquiv (core.space S) l

/-- The action of a morphism, in coordinates. -/
def mapObj {S T : ParametrizedSurface} (f : Morphism S T) (l : T.index → C) :
    (Labels.extFunctor (core.space S)).obj (fun i => l (f.perm i)) ≃ₗ[ℂ]
      (Labels.extFunctor (core.space T)).obj l :=
  ((core.coords S _).trans (core.mapExt f l)).trans (core.coords T l).symm

/-- The action under coordinates. -/
@[simp]
theorem coords_mapObj {S T : ParametrizedSurface} (f : Morphism S T) (l : T.index → C)
    (x : (Labels.extFunctor (core.space S)).obj fun i => l (f.perm i)) :
    core.coords T l (core.mapObj f l x) = core.mapExt f l (core.coords S _ x) := by
  simp [mapObj]

/-- The action of morphisms of labels under coordinates. -/
@[simp]
theorem coords_map {S : ParametrizedSurface} {l l' : S.index → C} (η : l ⟶ l')
    (x : (Labels.extFunctor (core.space S)).obj l) :
    core.coords S l' ((Labels.extFunctor (core.space S)).map η x) =
      Labels.Ext.map η (core.coords S l x) :=
  Labels.extEquiv_map _ η x

/-- Disjoint union, in coordinates. -/
def unionObj {S T X : ParametrizedSurface} (P : Union S T X) (l : S.index → C)
    (m : T.index → C) : (Labels.extFunctor (core.space X)).obj (P.labels l m) ≃ₗ[ℂ]
      (Labels.extFunctor (core.space S)).obj l ⊗[ℂ] (Labels.extFunctor (core.space T)).obj m :=
  ((core.coords X _).trans (core.unionExt P l m)).trans
    (TensorProduct.congr (core.coords S l) (core.coords T m)).symm

/-- Disjoint union under coordinates. -/
theorem congr_unionObj {S T X : ParametrizedSurface} (P : Union S T X) (l : S.index → C)
    (m : T.index → C) (x : (Labels.extFunctor (core.space X)).obj (P.labels l m)) :
    TensorProduct.congr (core.coords S l) (core.coords T m) (core.unionObj P l m x) =
      core.unionExt P l m (core.coords X _ x) := by
  simp [unionObj]

/-- The empty surface, in coordinates. -/
def emptyObj (E : ParametrizedSurface) [IsEmpty E.surface.carrier] (l : E.index → C) :
    (Labels.extFunctor (core.space E)).obj l ≃ₗ[ℂ] ℂ :=
  (core.coords E l).trans (core.emptyExt E l)

/-- Gluing, in coordinates. -/
def glueObj {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (l : T.index → C) :
    (Labels.extFunctor (core.space T)).obj l ≃ₗ[ℂ]
      ⨁ i : SimpleClass C, (Labels.extFunctor (core.space S)).obj (G.labels i.out (i.out)ᘁ l) :=
  ((core.coords T l).trans (core.glueExt G l)).trans
    (DirectSum.congrLinearEquiv fun _ => (core.coords S _).symm)

/-- Gluing under coordinates. -/
@[simp]
theorem coords_glueObj {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (l : T.index → C) (x : (Labels.extFunctor (core.space T)).obj l) (i : SimpleClass C) :
    core.coords S _ (core.glueObj G l x i) = core.glueExt G l (core.coords T l x) i :=
  (core.coords S _).apply_symm_apply _

open Classical in
/-- The inclusion of a summand under coordinates. -/
theorem coords_glueObj_symm_lof {S T : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b T) (l : T.index → C) (i : SimpleClass C)
    (x : (Labels.extFunctor (core.space S)).obj (G.labels i.out (i.out)ᘁ l)) :
    core.coords T l ((core.glueObj G l).symm (DirectSum.lof ℂ _ _ i x)) =
      core.glueSummand G l i (core.coords S _ x) := by
  rw [← LinearEquiv.eq_symm_apply, LinearEquiv.symm_apply_eq]
  show _ = DirectSum.congrLinearEquiv (fun _ => (core.coords S _).symm)
    (core.glueExt G l (core.coords T l _))
  rw [LinearEquiv.apply_symm_apply, glueExt_glueSummand, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

omit [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- Changing one morphism of a family changes one of its composites with a second family. -/
theorem update_comp_eq {ι : Type} [DecidableEq ι] {a b c : ι → C} (η : ∀ i, a i ⟶ b i) (j : ι)
    (v : a j ⟶ b j) (φ : ∀ i, b i ⟶ c i) :
    (fun i => Function.update η j v i ≫ φ i) =
      Function.update (fun i => η i ≫ φ i) j (v ≫ φ j) :=
  funext fun i => Function.apply_update (fun i (g : a i ⟶ b i) => g ≫ φ i) η j v i

/-- The fusion move, in coordinates. -/
theorem fusionObj {S S' X T : ParametrizedSurface} {n m : ℕ} (P : StandardSphere S (n + 1))
    (P' : StandardSphere S' (m + 1)) (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0)))
      (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) T)
    (Q : StandardSphere T (n + m))
    (h1 : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (h2 : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (h3 : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc))
    (h4 : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ))
    (l : T.index → C) (lS : S.index → C) (lS' : S'.index → C) (i : SimpleClass C) (A B : List C)
    (hl : U.labels lS lS' = G.labels i.out (i.out)ᘁ l)
    (hS : A ++ [(i.out)ᘁ] = List.ofFn fun k => lS (P.order k))
    (hS' : i.out :: B = List.ofFn fun k => lS' (P'.order k))
    (hT : A ++ B = List.ofFn fun k => l (Q.order k))
    (u : 𝟙_ C ⟶ tensorWord (A ++ [(i.out)ᘁ])) (v : 𝟙_ C ⟶ tensorWord (i.out :: B)) :
    open Classical in
    core.sphereExt Q l (core.coords T l ((core.glueObj G l).symm (DirectSum.lof ℂ _
      (fun i => (Labels.extFunctor (core.space X)).obj (G.labels i.out (i.out)ᘁ l)) i
      ((Labels.extFunctor (core.space X)).map (eqToHom hl)
        ((core.unionObj U lS lS').symm
          ((core.coords S lS).symm ((core.sphereExt P lS).symm
              (u ≫ eqToHom (congrArg tensorWord hS))) ⊗ₜ[ℂ]
            (core.coords S' lS').symm ((core.sphereExt P' lS').symm
              (v ≫ eqToHom (congrArg tensorWord hS'))))))))) =
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ contractWord A i.out B ≫
        eqToHom (congrArg tensorWord hT) := by
  rw [coords_glueObj_symm_lof, coords_map]
  simp only [unionObj, LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply]
  exact core.fusionExt P P' U G Q h1 h2 h3 h4 l lS lS' i A B hl hS hS' hT u v

set_option maxRecDepth 8000 in
/-- The modular functor extended by `C` of one on simple labels. -/
def toExtended (hδ : r / gaussSum ℂ θ (-1) ≠ 0) : ExtendedModularFunctor C θ hθ hC where
  space S := Labels.extFunctor (core.space S)
  space_update_add S {l l'} η j f g x := (core.coords S l').injective <| by
    classical
    rw [map_add, coords_map, coords_map, coords_map]
    refine funext fun lab => MultilinearMap.ext fun φ => ?_
    simp only [Labels.Ext.map_apply, Pi.add_apply, add_apply, update_comp_eq,
      Preadditive.add_comp, MultilinearMap.map_update_add]
  space_update_smul S {l l'} η j z f x := (core.coords S l').injective <| by
    classical
    rw [map_smul, coords_map, coords_map]
    refine funext fun lab => MultilinearMap.ext fun φ => ?_
    simp only [Labels.Ext.map_apply, Pi.smul_apply, smul_apply, update_comp_eq,
      Linear.smul_comp, MultilinearMap.map_update_smul]
  anomaly := Units.mk0 _ hδ
  map_addWeight {S T} f l x := (core.coords T l).injective <| by
    refine Eq.trans ?_ ((core.coords T l).map_smul _ _).symm
    refine (core.coords_mapObj { f with weight := f.weight + 1 } l x).trans ?_
    refine Eq.trans ?_ (congrArg _ (core.coords_mapObj f l x)).symm
    exact funext fun lab => MultilinearMap.ext fun φ => core.map_addWeight f lab _
  map f l := core.mapObj f l
  map_natural {S T} f {l l'} η x := (core.coords T l').injective <| by
    rw [coords_mapObj, coords_map, coords_map, coords_mapObj]
    rfl
  map_id S l x := (core.coords S l).injective <| by
    refine (core.coords_mapObj (Morphism.id S) l x).trans
      (funext fun lab => MultilinearMap.ext fun φ => ?_)
    exact core.map_id S lab _
  map_comp {S T U} g f l x := (core.coords U l).injective <| by
    refine (core.coords_mapObj (g.comp f) l x).trans (Eq.trans ?_ (core.coords_mapObj g l _).symm)
    rw [coords_mapObj]
    exact funext fun lab => MultilinearMap.ext fun φ => core.map_comp g f lab _
  emptyIso E _ l := core.emptyObj E l
  emptyIso_map {E F} _ _ f hf {l l'} η x := by
    show core.emptyExt F l' (core.coords F l' _) = core.emptyExt E _ (core.coords E _ x)
    rw [coords_map, coords_mapObj]
    exact core.emptyExt_map f hf η _
  unionIso P l m := core.unionObj P l m
  unionIso_natural {S T X} P {l l' m m'} η ξ x := by
    refine (TensorProduct.congr (core.coords S l') (core.coords T m')).injective ?_
    rw [congr_unionObj, coords_map, unionExt_natural, ← congr_unionObj]
    generalize core.unionObj P l m x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul y y' =>
      simp only [TensorProduct.congr_tmul, TensorProduct.map_tmul]
      exact congrArg₂ (· ⊗ₜ[ℂ] ·) (core.coords_map η y).symm (core.coords_map ξ y').symm
  unionIso_map {S T X S' T' X'} P P' f g k hf hg hk h1 h2 h3 h4 h5 h6 l m hl x := by
    refine (TensorProduct.congr (core.coords S' l) (core.coords T' m)).injective ?_
    rw [congr_unionObj, coords_mapObj, coords_map]
    refine (core.unionExt_map P P' f g k hf hg hk h1 h2 h3 h4 h5 h6 l m hl _).trans ?_
    rw [← congr_unionObj]
    generalize core.unionObj P _ _ x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul y y' => simp
  unionIso_assoc {A B D X Y Z} PX PXD PY PAY h1 h2 l m n hl x := by
    refine assoc_transport (core.coords A l) (core.coords B m) (core.coords D n)
      (core.coords X (PX.labels l m)) (core.coords Y (PY.labels m n))
      (core.unionObj PX l m) (core.unionExt PX l m) (core.unionObj PY m n) (core.unionExt PY m n)
      (core.congr_unionObj PX l m) (core.congr_unionObj PY m n) ?_
    rw [congr_unionObj, congr_unionObj, coords_map]
    exact core.unionExt_assoc PX PXD PY PAY h1 h2 l m n hl _
  unionIso_comm {S T X} P P' h1 h2 l m hl x := by
    refine (TensorProduct.congr (core.coords T m) (core.coords S l)).injective ?_
    rw [congr_unionObj, coords_map]
    refine (core.unionExt_comm P P' h1 h2 l m hl _).trans ?_
    rw [← congr_unionObj]
    generalize core.unionObj P l m x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul y y' => simp
  unionIso_empty {S E} _ P h1 h2 l m hl x := by
    refine (TensorProduct.congr (core.coords S l) (core.coords E m)).injective ?_
    rw [congr_unionObj, coords_map]
    refine (core.unionExt_empty P h1 h2 l m hl _).trans ?_
    rw [TensorProduct.congr_tmul]
    exact congrArg (core.coords S l x ⊗ₜ[ℂ] ·) ((core.coords E m).apply_symm_apply _).symm
  glueIso G l := core.glueObj G l
  glueIso_natural {S T a b} G {l l'} η x i := (core.coords S _).injective <| by
    rw [coords_glueObj, coords_map, coords_map, coords_glueObj]
    exact core.glueExt_natural G η _ i
  glueIso_map {S T S' T' a b a' b'} G G' f g hf hg h1 h2 h3 ha hb hk hw l i hl x :=
    (core.coords S' _).injective <| by
      rw [coords_glueObj, coords_mapObj, coords_mapObj, coords_map, coords_glueObj]
      exact core.glueExt_map G G' f g hf hg h1 h2 h3 ha hb hk hw l i hl _
  glueIso_swap {S T a b} G G' hx hkeep l i j s t hst η ha ha' hb hb' hk hηa hηb hηk x :=
    (core.coords S _).injective <| by
      rw [coords_glueObj, coords_map, coords_glueObj]
      exact core.glueExt_swap G G' hx hkeep l i j s t hst η ha ha' hb hb' hk hηa hηb hηk _
  glueIso_comm {S S₁ S₂ T a b c d c₁ d₁ a₂ b₂} G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk hx l i j hl x :=
    (core.coords S _).injective <| by
      rw [coords_map, coords_glueObj, coords_glueObj, coords_glueObj, coords_glueObj]
      exact core.glueExt_comm G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk hx l i j hl _
  glueIso_union {S S' T X X' a b} G P P' G' h1 h2 l m i hl x := by
    refine (TensorProduct.congr (core.coords S _) (core.coords T m)).injective ?_
    rw [congr_unionObj, coords_map, coords_glueObj]
    refine (core.glueExt_union G P P' G' h1 h2 l m i hl _).trans ?_
    rw [← congr_unionObj]
    generalize core.unionObj P' l m x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul y y' =>
      simp only [TensorProduct.congr_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact congrArg (· ⊗ₜ[ℂ] _) (core.coords_glueObj G l y i).symm
  sphereIso P l := (core.coords _ l).trans (core.sphereExt P l)
  sphereIso_natural {S n} P {l l'} η x := by
    show core.sphereExt P l' (core.coords S l' _) = _
    rw [coords_map]
    exact core.sphereExt_natural P η _
  sphereIso_map {S S' n} P P' f h h1 h2 h3 h4 l hl x := by
    show core.sphereExt P' l (core.coords S' l _) = _
    rw [coords_mapObj]
    exact core.sphereExt_map P P' f h h1 h2 h3 h4 l hl _
  ribbonData :=
    { twist := fun P A V B f h h1 h2 h3 l hs ht x =>
        (congrArg (core.sphereExt P l) (core.coords_mapObj f l x)).trans
          (core.twistExt P A V B f h h1 h2 h3 l hs ht _)
      braiding := fun P Q A V W B f h h1 h2 h3 l hs ht x =>
        (congrArg (core.sphereExt Q l) (core.coords_mapObj f l x)).trans
          (core.braidingExt P Q A V W B f h h1 h2 h3 l hs ht _)
      fusion := fun P P' U G Q h1 h2 h3 h4 l lS lS' i A B hl hS hS' hT u v =>
        core.fusionObj P P' U G Q h1 h2 h3 h4 l lS lS' i A B hl hS hS' hT u v }

/-- The S-move, in coordinates. -/
theorem sMoveObj {S T : ParametrizedSurface} (P : StandardSphere S 3)
    (G : Gluing S (P.order 1) (P.order 2) T) (ta tb : T.surface.carrier ≃ₜ T.surface.carrier)
    (h1 : T.IsTwistAlong (G.toFun '' (S.disc (P.order 1) '' Metric.sphere 0 1)) ta)
    (h2 : T.IsTwistAlong (G.toFun '' (P.model '' ((fun z : ℂ => (z : OnePoint ℂ)) ''
      segment ℝ (5 / 2) (7 / 2)))) tb)
    (f : Morphism T T) (h3 : f.IsRepresentedBy ((ta.trans tb).trans ta)) (h4 : f.weight = 0)
    (l : T.index → C) (V : C) (i j : SimpleClass C)
    (hs : [V, i.out, (i.out)ᘁ] = List.ofFn fun k =>
      G.labels i.out (i.out)ᘁ (fun c => l (f.perm c)) (P.order k))
    (ht : [V, j.out, (j.out)ᘁ] = List.ofFn fun k => G.labels j.out (j.out)ᘁ l (P.order k))
    (u : 𝟙_ C ⟶ tensorWord [V, i.out, (i.out)ᘁ]) :
    open Classical in
    core.sphereExt P _ (core.coords S _ (core.glueObj G l (core.mapObj f l
      ((core.glueObj G _).symm (DirectSum.lof ℂ _
        (fun i => (Labels.extFunctor (core.space S)).obj
          (G.labels i.out (i.out)ᘁ fun c => l (f.perm c))) i
        ((core.coords S _).symm ((core.sphereExt P _).symm
          (u ≫ eqToHom (congrArg tensorWord hs))))))) j)) =
      (ribbonScalarDim ℂ θ j.out / r) •
        (u ≫ loopWord θ V i.out j.out ≫ eqToHom (congrArg tensorWord ht)) := by
  rw [coords_glueObj, coords_mapObj, coords_glueObj_symm_lof, LinearEquiv.apply_symm_apply]
  exact core.sMoveExt P G ta tb h1 h2 f h3 h4 l V i j hs ht u

set_option maxRecDepth 8000 in
/-- Its moves act by the data of the category. -/
theorem toExtended_hasModularData (hr : r ^ 2 = premodularDim ℂ θ)
    (hδ : r / gaussSum ℂ θ (-1) ≠ 0) : (core.toExtended hθ hC hδ).HasModularData r where
  ne_zero := (div_ne_zero_iff.1 hδ).1
  sq_eq := hr.trans (if_pos ⟨inferInstance, hθ⟩)
  twist := (core.toExtended hθ hC hδ).ribbonData.twist
  braiding := (core.toExtended hθ hC hδ).ribbonData.braiding
  fusion := (core.toExtended hθ hC hδ).ribbonData.fusion
  sMove P G ta tb h1 h2 f h3 h4 l V i j hs ht u :=
    core.sMoveObj P G ta tb h1 h2 f h3 h4 l V i j hs ht u

include core in
/-- A modular functor on simple labels with moves given by `C`, `θ` and `r` gives a modular functor
extended by `C` whose moves are given by them. -/
theorem exists_extendedModularFunctor (hr : r ^ 2 = premodularDim ℂ θ)
    (hδ : r / gaussSum ℂ θ (-1) ≠ 0) :
    ∃ τ : ExtendedModularFunctor C θ hθ hC, τ.HasModularData r :=
  ⟨core.toExtended hθ hC hδ, core.toExtended_hasModularData hθ hC hr hδ⟩

end BordismPresentation.ModularFunctor.LabelCore

end
