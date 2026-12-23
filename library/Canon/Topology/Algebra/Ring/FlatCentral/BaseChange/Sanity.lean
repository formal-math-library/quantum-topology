import Canon.Topology.Algebra.Ring.FlatCentral.BaseChange
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

universe w u v u₁ v₁

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace CategoryTheory.FlatCentralBaseChangeSanity

/-- The vertices of `C_{c₀//c₁}` are the 2-simplices `σ` with `d₁ σ = f`: fails if the
restriction is along a leg (`δ 0`, `δ 2`) instead of the composite `0 → 2`, or if the fibre is
taken at another point than `f`.
Catalogue: rt-con-cc0-c1-diagrams-fixed-composite. -/
theorem nonempty_vertex_factorizations_iff (X : SSet.{u}) (f : Δ[1] ⟶ X) :
    Nonempty (Δ[0] ⟶ X.factorizations f) ↔ ∃ σ : Δ[2] ⟶ X, SSet.stdSimplex.δ 1 ≫ σ = f := by
  constructor
  · rintro ⟨p⟩
    change Δ[0] ⟶ pullback _ _ at p
    let c : Δ[2] ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
    refine ⟨lift (𝟙 _) c ≫ MonoidalClosed.uncurry (p ≫ pullback.fst _ _), ?_⟩
    have h := congrArg MonoidalClosed.uncurry (p ≫= pullback.condition)
    rw [← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_pre_app,
      MonoidalClosed.uncurry_natural_left (p ≫ pullback.snd _ _), MonoidalClosed.uncurry_curry,
      whiskerLeft_fst_assoc] at h
    have e : SSet.stdSimplex.δ 1 ≫ lift (𝟙 Δ[2]) c =
        lift (𝟙 Δ[1]) (SSet.stdSimplex.δ 1 ≫ c) ≫ SSet.stdSimplex.δ 1 ▷ Δ[0] := by simp
    rw [← Category.assoc, e, Category.assoc, h, lift_fst_assoc, Category.id_comp]
  · rintro ⟨σ, hσ⟩
    exact ⟨pullback.lift (MonoidalClosed.curry (fst Δ[2] Δ[0] ≫ σ)) (𝟙 _) (by
      rw [MonoidalClosed.curry_pre_app, whiskerRight_fst_assoc, hσ, Category.id_comp])⟩

/-- The vertex `0 → 1 → 2` (the identity 2-simplex) of `C_{0//2}` in `Δ[2]`. -/
noncomputable def idFactorization : Δ[0] ⟶ SSet.factorizations Δ[2] (SSet.stdSimplex.δ 1) :=
  pullback.lift (MonoidalClosed.curry (fst Δ[2] Δ[0])) (𝟙 _) (by
    rw [MonoidalClosed.curry_pre_app, whiskerRight_fst, Category.id_comp])

/-- In `Δ[2]` the identity 2-simplex `0 → 1 → 2` is a vertex of the factorisations of
the long edge `0 → 2`, with diagram component the identity 2-simplex (fails if the restriction is
along a leg `δ 0` or `δ 2`: then `0 → 1 → 2` does not lie over `0 → 2`).
Catalogue: rt-con-cc0-c1-diagrams-fixed-composite. -/
theorem factorizations_stdSimplex_two :
    idFactorization ≫ pullback.fst _ _ = MonoidalClosed.curry (fst Δ[2] Δ[0]) :=
  pullback.lift_fst _ _ _

/-- Degenerate (`X = Δ[0]`, the point): the factorisations of its only edge form a point,
`Δ[0].factorizations f` is terminal; fails if the fibre is taken over more than the point `f`
(over `Δ[1]`, or the whole of `Fun(Δ[1], X)`), or if the fibre product is replaced by a
construction that is not a limit (a coproduct of the two sides, say).
Catalogue: rt-con-cc0-c1-diagrams-fixed-composite. -/
theorem isTerminal_factorizations_stdSimplex_zero (f : Δ[1] ⟶ (Δ[0] : SSet.{u})) :
    Nonempty (IsTerminal (SSet.factorizations Δ[0] f)) := by
  have h0 : ∀ (Y : SSet.{u}) (g g' : Y ⟶ Δ[0]), g = g' := fun _ _ _ =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h : ∀ (K Y : SSet.{u}) (g g' : Y ⟶ (ihom K).obj Δ[0]), g = g' := fun _ _ _ _ =>
    MonoidalClosed.uncurry_injective (h0 _ _ _)
  exact ⟨IsTerminal.ofUniqueHom
    (fun Y => pullback.lift (MonoidalClosed.curry (SSet.stdSimplex.isTerminalObj₀.from _))
      (SSet.stdSimplex.isTerminalObj₀.from Y) (h _ _ _ _))
    (fun _ _ => pullback.hom_ext (h _ _ _ _) (h0 _ _ _))⟩

section BaseChange

open Linear

variable {Z : Type u} [CommRing Z] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear Z C]

/-- Test (degenerate `φ = id`): in `C_Z` every action is the central one, `z ↦ z • 𝟙`; fails
if the `Z'`-action is not required to restrict to the central `Z`-action.
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
theorem baseChange_self_act (M : CentralBaseChange Z Z C) (z : Z) :
    M.act z = z • 𝟙 M.obj := by
  have := M.act.commutes z
  rw [Algebra.algebraMap_eq_smul_one (A := End M.obj)] at this
  exact this

/-- For `φ = id` the forgetful functor `C_Z ⥤ C` is full (so `C_Z ≌ C`); fails if `C_Z` has
objects with non-central actions (a morphism of `C` need not commute with them).
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
theorem forget_baseChange_self_full :
    (ModTensorCat.forget Z Z C : CentralBaseChange Z Z C ⥤ C).Full :=
  ⟨fun {M N} g => by
    change M.obj ⟶ N.obj at g
    refine ⟨⟨g, fun a => ?_⟩, rfl⟩
    rw [baseChange_self_act M, baseChange_self_act N, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]⟩

/-- Degenerate: for the zero ring `Z' = 0` every object of `C_{Z'}` is zero
(`𝟙 = act 1 = act 0 = 0`); fails if the action is not unital (a carrier of bare additive maps).
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
theorem isZero_obj_baseChange_punit (M : CentralBaseChange Z PUnit.{v + 1} C) :
    IsZero M.obj := by
  have h : (1 : End M.obj) = 0 := (map_one M.act).symm.trans
    ((congrArg M.act (Subsingleton.elim (1 : PUnit.{v + 1}) 0)).trans (map_zero M.act))
  exact (IsZero.iff_id_eq_zero _).2 h

example (A : Type v) [Ring A] [Algebra Z A] (M N : ModTensorCat Z A C) :
    @HasZeroMorphisms.zero _ _ Preadditive.preadditiveHasZeroMorphisms M N =
      @HasZeroMorphisms.zero _ _ (ModTensorCat.instHasZeroMorphisms Z A C) M N :=
  rfl

/-- For `φ = id`, `z ∈ Z` acts on the objects of `C_Z` through the centre by `z • 𝟙`;
fails for the trivial centre map `z' ↦ 𝟙`.
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
theorem centerMap_self_app (z : Z) (M : CentralBaseChange Z Z C) :
    ((CentralBaseChange.centerMap z).app M).hom = z • 𝟙 M.obj :=
  baseChange_self_act M z

variable {Z' : Type v} [CommRing Z'] [Algebra Z Z']

/-- `0 ∈ Z'` acts by the zero morphism of `C_{Z'}`; fails for the trivial centre map `z' ↦ 𝟙`
(on a nonzero object).
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
theorem centerMap_zero_app (M : CentralBaseChange Z Z' C) :
    (CentralBaseChange.centerMap (0 : Z')).app M = 0 :=
  ModTensorCat.Hom.ext (map_zero M.act)

/-- Mathlib's centre map `Linear.toCatCenter` of the `Z'`-linear structure of `C_{Z'}` acts on
`M` by `M.act z'`: the `Z'`-linear structure is the one the source's centre map gives; fails for
the trivial centre map `z' ↦ 𝟙` (then `z' • f = f`).
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
theorem toCatCenter_app_hom (z' : Z') (M : CentralBaseChange Z Z' C) :
    ((Linear.toCatCenter Z' (CentralBaseChange Z Z' C) z').app M).hom = M.act z' :=
  Category.comp_id _

/-- In `C_{Z'}`, `φ(z) • f` is `z • f` in `C`: the forgetful functor `C_{Z'} ⥤ C` is `Z`-linear
along `φ` (the two `Z`-actions agree on morphisms too); fails if the `Z'`-action is not required
to restrict to the central `Z`-action, and for the trivial centre map `z' ↦ 𝟙`.
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
theorem smul_hom_algebraMap (z : Z) {M N : CentralBaseChange Z Z' C} (f : M ⟶ N) :
    (algebraMap Z Z' z • f).hom = z • f.hom := by
  change M.act (algebraMap Z Z' z) ≫ f.hom = z • f.hom
  rw [M.act.commutes, Algebra.algebraMap_eq_smul_one]
  exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (z • ·) (Category.id_comp f.hom))

/-- For `φ = id` and `Z`-linear `F_Z`, `z` acts on `F_Z(X)` by the scalar `z`; fails if
the action on `F_Z(X)` is not `F_Z` of the given action.
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
theorem actionRingHom_self (F : C ⥤ ModuleCat.{w} Z) [F.Additive] [F.Linear Z]
    (M : CentralBaseChange Z Z C) (z : Z) :
    CentralBaseChange.actionRingHom F M z = z • LinearMap.id := by
  change (F.map (M.act z)).hom = _
  rw [baseChange_self_act, Functor.map_smul, F.map_id]
  rfl

/-- The `Z'`-actions on `F_Z(X)` are intertwined by `F_Z` of morphisms of `C_{Z'}`; fails if the
action on `F_Z(X)` does not come from the action on `X`.
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
theorem actionRingHom_naturality (F : C ⥤ ModuleCat.{w} Z) [F.Additive]
    {M N : CentralBaseChange Z Z' C} (f : M ⟶ N) (z' : Z') :
    (F.map f.hom).hom ∘ₗ CentralBaseChange.actionRingHom F M z' =
      CentralBaseChange.actionRingHom F N z' ∘ₗ (F.map f.hom).hom := by
  change (F.map (M.act z') ≫ F.map f.hom).hom = (F.map f.hom ≫ F.map (N.act z')).hom
  rw [← F.map_comp, ← F.map_comp, f.comm]

/-- `F_{Z'}` restricted along `φ` is `F_Z` (for `Z`-linear `F_Z`): `φ(z) • m = z • m`;
fails if `F_{Z'}(M)` does not have `F_Z(X)` as its underlying module (e.g. the zero module).
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
theorem moduleFunctor_algebraMap_smul (F : C ⥤ ModuleCat.{w} Z) [F.Additive] [F.Linear Z]
    (M : CentralBaseChange Z Z' C) (z : Z) (m : (CentralBaseChange.moduleFunctor F).obj M) :
    algebraMap Z Z' z • m = z • id (α := F.obj M.obj) m := by
  have h : M.act (algebraMap Z Z' z) = z • 𝟙 M.obj := by
    rw [M.act.commutes, Algebra.algebraMap_eq_smul_one]; rfl
  change (F.map (M.act (algebraMap Z Z' z))).hom m = z • id (α := F.obj M.obj) m
  rw [h, Functor.map_smul, F.map_id]
  rfl

/-- The centre `z' ∈ Z'` of `C_{Z'}` acts on `F_{Z'}(M)` by the scalar `z'`; fails for the
trivial centre map and for an `F_{Z'}` that forgets `F_Z(X)`.
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
theorem moduleFunctor_map_centerMap (F : C ⥤ ModuleCat.{w} Z) [F.Additive]
    (M : CentralBaseChange Z Z' C) (z' : Z') :
    ((CentralBaseChange.moduleFunctor F).map
      ((CentralBaseChange.centerMap z').app M)).hom = z' • LinearMap.id :=
  LinearMap.ext fun _ => rfl

end BaseChange

section Extend

variable {Z : Type u} [CommRing Z] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear Z C]

/-- `φ^*` is left adjoint to the forgetful functor; fails for any other functor in the body
(`φ^* ⋙ forget ⋙ φ^*`, say).
Catalogue: rt-con-left-adjoint-phi-forgetful-functor-c-z-c-preservation-flatne. -/
theorem extend_adjunction (A : Type v) [Ring A] [Algebra Z A]
    [(ModTensorCat.forget Z A C).IsRightAdjoint] :
    Nonempty (ModTensorCat.extend Z A C ⊣ ModTensorCat.forget Z A C) :=
  ⟨Adjunction.ofIsRightAdjoint _⟩

/-- For `Z' = Z` the forgetful functor `C_Z ⥤ C` is an equivalence (full, faithful, and
essentially surjective through the central action), so it has a left adjoint: the hypothesis of
`extend_self_obj` holds.
Catalogue: rt-con-left-adjoint-phi-forgetful-functor-c-z-c-preservation-flatne. -/
instance isRightAdjoint_forget_self : (ModTensorCat.forget Z Z C).IsRightAdjoint := by
  have := forget_baseChange_self_full (Z := Z) (C := C)
  have : (ModTensorCat.forget Z Z C).Faithful := ⟨fun h => ModTensorCat.Hom.ext h⟩
  have : (ModTensorCat.forget Z Z C).EssSurj :=
    ⟨fun X => ⟨⟨X, Algebra.ofId Z _⟩, ⟨Iso.refl _⟩⟩⟩
  have : (ModTensorCat.forget Z Z C).IsEquivalence := {}
  infer_instance

/-- Test (degenerate `Z' = Z`, where `φ^*` exists by `isRightAdjoint_forget_self`):
`φ^* X = Z ⊗_Z X ≅ X`. It does not separate `φ^*` from `φ^!`: at `Z' = Z` the forgetful functor
is an equivalence, so its left and right adjoints agree (and so does `φ^* φ^*`); that is
`extend_obj_iso_tensor`'s job. It fails if `φ^*` is not a left adjoint of the forgetful functor.
Catalogue: rt-con-left-adjoint-phi-forgetful-functor-c-z-c-preservation-flatne. -/
theorem extend_self_obj (X : C) :
    Nonempty (((ModTensorCat.extend Z Z C).obj X).obj ≅ X) := by
  have := forget_baseChange_self_full (Z := Z) (C := C)
  have : (ModTensorCat.forget Z Z C).Faithful := ⟨fun h => ModTensorCat.Hom.ext h⟩
  let adj := Adjunction.ofIsRightAdjoint (ModTensorCat.forget Z Z C)
  let Y : ModTensorCat Z Z C := ⟨X, Algebra.ofId Z _⟩
  exact ⟨(ModTensorCat.forget Z Z C).mapIso (asIso (adj.counit.app Y))⟩

end Extend

section ExtendTensor

variable {Z : Type u} [CommRing Z] {Z' : Type v₁} [CommRing Z'] [Algebra Z Z'] {C : Type u₁}
  [Category.{v₁} C] [Preadditive C] [Linear Z C]
  [∀ p, ((Linear.tensorHomFunctor Z C).obj p).IsCorepresentable]

variable (Z') in
/-- `Z' ⊗_Z X` corepresents `Y ↦ Hom_Z(Z', Hom(X, Y))` (a helper for `extend_obj_iso_tensor`). -/
noncomputable def tensorCorepr (X : C) :
    ((Linear.tensorHomFunctor Z C).obj (op (ModuleCat.of Z Z', X))).CorepresentableBy
      ((Linear.tensorFunctor Z C).obj (ModuleCat.of Z Z', X)) :=
  Functor.corepresentableByEquiv.symm
    ((Functor.essImage.liftFunctorCompIso _ _ _ :
      Linear.tensorFunctor Z C ⋙ coyoneda.rightOp ≅ _).app (ModuleCat.of Z Z', X)).unop.symm

variable (Z') in
/-- `Hom(Z' ⊗_Z X, Y) ≃ Hom_Z(Z', Hom(X, Y))` (a helper for `extend_obj_iso_tensor`). -/
noncomputable def tensorEquiv (X : C) {Y : C} :
    ((Linear.tensorFunctor Z C).obj (ModuleCat.of Z Z', X) ⟶ Y) ≃ (Z' →ₗ[Z] (X ⟶ Y)) :=
  (tensorCorepr Z' X).homEquiv

/-- `tensorEquiv` is natural in the target (a helper for `extend_obj_iso_tensor`). -/
theorem tensorEquiv_comp (X : C) {Y Y' : C}
    (f : (Linear.tensorFunctor Z C).obj (ModuleCat.of Z Z', X) ⟶ Y) (g : Y ⟶ Y') :
    tensorEquiv Z' X (f ≫ g) = Linear.rightComp Z X g ∘ₗ tensorEquiv Z' X f :=
  (tensorCorepr Z' X).homEquiv_comp g f

/-- `tensorEquiv g` is `g` composed with the universal element. -/
theorem tensorEquiv_eq (X : C) {Y : C}
    (g : (Linear.tensorFunctor Z C).obj (ModuleCat.of Z Z', X) ⟶ Y) :
    tensorEquiv Z' X g = Linear.rightComp Z X g ∘ₗ tensorEquiv Z' X (𝟙 _) := by
  rw [← tensorEquiv_comp, Category.id_comp]

/-- `tensorEquiv` is additive (a helper for `extend_obj_iso_tensor`). -/
theorem tensorEquiv_add (X : C) {Y : C}
    (g g' : (Linear.tensorFunctor Z C).obj (ModuleCat.of Z Z', X) ⟶ Y) :
    tensorEquiv Z' X (g + g') = tensorEquiv Z' X g + tensorEquiv Z' X g' := by
  rw [tensorEquiv_eq, tensorEquiv_eq X g, tensorEquiv_eq X g']
  ext x
  exact Preadditive.comp_add _ _ _ _ _ _

variable (Z') in
/-- The action of `z' ∈ Z'` on `Z' ⊗_Z X` (multiplication on the left factor), a helper for
`extend_obj_iso_tensor`. -/
noncomputable def tensorActHom (X : C) (z' : Z') :
    (Linear.tensorFunctor Z C).obj (ModuleCat.of Z Z', X) ⟶
      (Linear.tensorFunctor Z C).obj (ModuleCat.of Z Z', X) :=
  (tensorEquiv Z' X).symm (tensorEquiv Z' X (𝟙 _) ∘ₗ LinearMap.mulLeft Z z')

/-- `tensorActHom z'` corresponds to precomposition with `z' * -`. -/
theorem tensorEquiv_tensorActHom (X : C) (z' : Z') :
    tensorEquiv Z' X (tensorActHom Z' X z') = tensorEquiv Z' X (𝟙 _) ∘ₗ LinearMap.mulLeft Z z' :=
  Equiv.apply_symm_apply _ _

/-- `tensorActHom z' ≫ g` corresponds to precomposition with `z' * -`. -/
theorem tensorEquiv_tensorActHom_comp (X : C) (z' : Z') {Y : C}
    (g : (Linear.tensorFunctor Z C).obj (ModuleCat.of Z Z', X) ⟶ Y) :
    tensorEquiv Z' X (tensorActHom Z' X z' ≫ g) = tensorEquiv Z' X g ∘ₗ LinearMap.mulLeft Z z' := by
  rw [tensorEquiv_comp, tensorEquiv_tensorActHom, tensorEquiv_eq X g]
  rfl

variable (Z') in
/-- `Z' ⊗_Z X` as an object of `C_{Z'}` (a helper for `extend_obj_iso_tensor`). -/
noncomputable abbrev tensorObj (X : C) : ModTensorCat Z Z' C where
  obj := (Linear.tensorFunctor Z C).obj (ModuleCat.of Z Z', X)
  act :=
    { toFun := tensorActHom Z' X
      map_one' := (tensorEquiv Z' X).injective <| by
        change _ = tensorEquiv Z' X (𝟙 _)
        rw [tensorEquiv_tensorActHom]
        ext x; simp
      map_mul' := fun a b => (tensorEquiv Z' X).injective <| by
        change _ = tensorEquiv Z' X (tensorActHom Z' X b ≫ tensorActHom Z' X a)
        rw [tensorEquiv_tensorActHom_comp, tensorEquiv_tensorActHom, tensorEquiv_tensorActHom]
        ext x; simp
      map_zero' := (tensorEquiv Z' X).injective <| by
        change _ = tensorEquiv Z' X 0
        rw [tensorEquiv_tensorActHom, tensorEquiv_eq X 0]
        ext x; simp
      map_add' := fun a b => (tensorEquiv Z' X).injective <| by
        change _ = tensorEquiv Z' X (tensorActHom Z' X a + tensorActHom Z' X b)
        rw [tensorEquiv_add, tensorEquiv_tensorActHom, tensorEquiv_tensorActHom,
          tensorEquiv_tensorActHom]
        ext x; simp [add_mul]
      commutes' := fun z => (tensorEquiv Z' X).injective <| by
        change _ = tensorEquiv Z' X (algebraMap Z (End _) z)
        rw [tensorEquiv_tensorActHom, Algebra.algebraMap_eq_smul_one (A := End _),
          tensorEquiv_eq X (_ • _)]
        ext x
        change tensorEquiv (Z := Z) Z' X (𝟙 _) (algebraMap Z Z' z * x) =
          tensorEquiv (Z := Z) Z' X (𝟙 _) x ≫ (z • 𝟙 _)
        rw [← Algebra.smul_def, map_smul, Linear.comp_smul, Category.comp_id] }

/-- `f ↦ (z' ↦ f ≫ N.act z')`, `Hom(X, N) → Hom_Z(Z', Hom(X, N))` (a helper for
`extend_obj_iso_tensor`). -/
def compActLinear {X : C} (N : ModTensorCat Z Z' C) (f : X ⟶ N.obj) : Z' →ₗ[Z] (X ⟶ N.obj) where
  toFun a := f ≫ N.act a
  map_add' a b := by rw [map_add, Preadditive.comp_add]
  map_smul' z a := by rw [map_smul, Linear.comp_smul]; rfl

/-- The map `Z' ⊗_Z X ⟶ N` attached to `f : X ⟶ N` intertwines the `Z'`-actions (a helper for
`extend_obj_iso_tensor`). -/
theorem tensorEquiv_symm_compActLinear_comm (X : C) (N : ModTensorCat Z Z' C) (f : X ⟶ N.obj)
    (a : Z') :
    (tensorObj Z' X).act a ≫ (tensorEquiv Z' X).symm (compActLinear N f) =
      (tensorEquiv Z' X).symm (compActLinear N f) ≫ N.act a := by
  apply (tensorEquiv Z' X).injective
  change tensorEquiv Z' X (tensorActHom Z' X a ≫ _) = _
  rw [tensorEquiv_tensorActHom_comp, tensorEquiv_comp, Equiv.apply_symm_apply]
  ext x
  change f ≫ N.act (a * x) = (f ≫ N.act x) ≫ N.act a
  rw [map_mul, End.mul_def, Category.assoc]

variable [(ModTensorCat.forget Z Z' C).IsRightAdjoint]

/-- `φ^* X ≅ Z' ⊗_Z X`: the underlying object of `φ^* X` is `Z' ⊗_Z X` (the source's formula);
fails for the right adjoint `φ^!` (`Hom_Z(Z', X)`, which is not `Z' ⊗_Z X` for `Z' = ℚ` over
`ℤ`) and for base change applied twice (`Z' ⊗_Z Z' ⊗_Z X`).
Catalogue: rt-con-left-adjoint-phi-forgetful-functor-c-z-c-preservation-flatne. -/
theorem extend_obj_iso_tensor (X : C) :
    Nonempty (((ModTensorCat.extend Z Z' C).obj X).obj ≅
      (Linear.tensorFunctor Z C).obj (ModuleCat.of Z Z', X)) := by
  let e : (ModTensorCat.forget Z Z' C ⋙ coyoneda.obj (op X)).CorepresentableBy
      (tensorObj Z' X) :=
    { homEquiv := fun {N} =>
        { toFun := fun g => tensorEquiv Z' X g.hom 1
          invFun := fun (f : X ⟶ N.obj) => ⟨(tensorEquiv Z' X).symm (compActLinear N f),
            tensorEquiv_symm_compActLinear_comm X N f⟩
          left_inv := fun g => by
            apply ModTensorCat.Hom.ext
            change (tensorEquiv Z' X).symm (compActLinear N (tensorEquiv Z' X g.hom 1)) = g.hom
            rw [Equiv.symm_apply_eq]
            ext x
            have h := congrArg (fun φ => tensorEquiv Z' X φ 1) (g.comm x)
            change tensorEquiv Z' X (tensorActHom Z' X x ≫ g.hom) 1 =
              tensorEquiv Z' X (g.hom ≫ N.act x) 1 at h
            rw [tensorEquiv_tensorActHom_comp, tensorEquiv_comp] at h
            change tensorEquiv Z' X g.hom (x * 1) = tensorEquiv Z' X g.hom 1 ≫ N.act x at h
            rw [mul_one] at h
            exact h.symm
          right_inv := fun f => by
            change tensorEquiv Z' X ((tensorEquiv Z' X).symm (compActLinear N f)) 1 = f
            rw [Equiv.apply_symm_apply]
            change f ≫ N.act 1 = f
            rw [map_one]
            exact Category.comp_id f }
      homEquiv_comp := fun h g => by
        change tensorEquiv Z' X (g.hom ≫ h.hom) 1 = tensorEquiv Z' X g.hom 1 ≫ h.hom
        rw [tensorEquiv_comp]
        rfl }
  exact ⟨(ModTensorCat.forget Z Z' C).mapIso
    (((Adjunction.ofIsRightAdjoint (ModTensorCat.forget Z Z' C)).corepresentableBy X).uniqueUpToIso
      e)⟩

end ExtendTensor

section Tensor

variable {Z : Type v₁} [CommRing Z] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear Z C]

/-- `Hom_Z(0, Hom(X, Y))` is a point; fails if the `Z`-module variable is ignored
(`Hom(X, Y)` is not a point in general).
Catalogue: rt-con-tensor-product-functor-z-mod-x-c-c-z-mapping-center-c. -/
theorem tensorHomFunctor_zero_unique (X Y : C) :
    Nonempty (Unique (((Linear.tensorHomFunctor Z C).obj
      (op (ModuleCat.of Z PUnit.{v₁ + 1}, X))).obj Y)) :=
  ⟨inferInstanceAs (Unique (PUnit.{v₁ + 1} →ₗ[Z] (X ⟶ Y)))⟩

/-- `Hom_Z(Z, Hom(X, -)) ≅ Hom(X, -)`, by evaluation at `1`; fails if the module variable enters
with the wrong variance or is ignored in the maps.
Catalogue: rt-con-tensor-product-functor-z-mod-x-c-c-z-mapping-center-c. -/
theorem tensorHomFunctor_unit (X : C) :
    Nonempty ((Linear.tensorHomFunctor Z C).obj (op (ModuleCat.of Z Z, X)) ≅
      coyoneda.obj (op X)) :=
  ⟨NatIso.ofComponents (fun Y => (LinearMap.ringLmapEquivSelf Z Z (X ⟶ Y)).toEquiv.toIso)
    (fun _ => rfl)⟩

variable [∀ p, ((Linear.tensorHomFunctor Z C).obj p).IsCorepresentable]

/-- Agreement with `Functor.essImage.liftFunctor`: `⊗` is the lift of
`(M, X) ↦ Hom_Z(M, Hom(X, -))` through the co-Yoneda embedding; fails for any other functor
(the projection `(M, X) ↦ X`, say).
Catalogue: rt-con-tensor-product-functor-z-mod-x-c-c-z-mapping-center-c. -/
theorem tensorFunctor_eq_liftFunctor
    (hG : ∀ p, coyoneda.rightOp.essImage ((Linear.tensorHomFunctor Z C).rightOp.obj p)) :
    Linear.tensorFunctor Z C =
      Functor.essImage.liftFunctor (Linear.tensorHomFunctor Z C).rightOp coyoneda.rightOp hG :=
  rfl

/-- `M ⊗_Z X` corepresents `Y ↦ Hom_Z(M, Hom(X, Y))`; fails for `M ⊗_Z X := X`.
Catalogue: rt-con-tensor-product-functor-z-mod-x-c-c-z-mapping-center-c. -/
theorem tensorFunctor_corepresents (M : ModuleCat.{v₁} Z) (X : C) :
    Nonempty ((Linear.tensorHomFunctor Z C).obj (op (M, X)) ≅
      coyoneda.obj (op ((Linear.tensorFunctor Z C).obj (M, X)))) :=
  ⟨((Functor.essImage.liftFunctorCompIso _ _ _ :
    Linear.tensorFunctor Z C ⋙ coyoneda.rightOp ≅ _).app (M, X)).unop⟩

/-- `Z ⊗_Z X ≅ X`; fails if `M ⊗_Z X` is built from the wrong Hom functor.
Catalogue: rt-con-tensor-product-functor-z-mod-x-c-c-z-mapping-center-c. -/
theorem tensorFunctor_unit (X : C) :
    Nonempty ((Linear.tensorFunctor Z C).obj (ModuleCat.of Z Z, X) ≅ X) := by
  obtain ⟨e⟩ := tensorFunctor_corepresents (ModuleCat.of Z Z) X
  obtain ⟨e'⟩ := tensorHomFunctor_unit (Z := Z) X
  exact ⟨(Coyoneda.fullyFaithful.preimageIso (e.symm ≪≫ e')).unop.symm⟩

/-- `0 ⊗_Z X` is initial (so it is not `X`); fails for `M ⊗_Z X := X` and for a Hom
functor that ignores `M`.
Catalogue: rt-con-tensor-product-functor-z-mod-x-c-c-z-mapping-center-c. -/
theorem isInitial_tensorFunctor_zero (X : C) :
    Nonempty (IsInitial ((Linear.tensorFunctor Z C).obj (ModuleCat.of Z PUnit.{v₁ + 1}, X))) := by
  obtain ⟨e⟩ := tensorFunctor_corepresents (ModuleCat.of Z PUnit.{v₁ + 1}) X
  have : ∀ Y, Unique ((Linear.tensorFunctor Z C).obj (ModuleCat.of Z PUnit.{v₁ + 1}, X) ⟶ Y) :=
    fun Y => letI := (tensorHomFunctor_zero_unique (Z := Z) X Y).some
      (e.app Y).toEquiv.symm.unique
  exact ⟨IsInitial.ofUnique _⟩

end Tensor

end CategoryTheory.FlatCentralBaseChangeSanity

