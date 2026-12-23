/-
Tests for the braided G-crossed structure of a de-equivariantization.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber.Sanity
import Canon.Lemmas.FurtherNotions.CenterRep
import Canon.Lemmas.FurtherNotions.ConstantFunctor
import Canon.Lemmas.TensorCat.Gauging.DeEquivBridge
import Canon.Lemmas.TensorCat.Gauging.FreeModule
import Canon.Lemmas.TensorCat.GCrossed.Equivalence
import Canon.Lemmas.TensorCat.GCrossed.Pullback.Structure

/-!
# Tests for the grading and crossed braiding of a de-equivariantization

The functor constant at the unit object is braided but has no de-equivariantization, as it is no
tensor functor. Only the unit element of the group acts trivially on the algebra, which is
commutative and centralizes itself. The tensor product over the algebra is characterised with its
unit, associator and unitors, and is computed on free modules. The free module on an object has
degree one exactly when the object centralizes the algebra, and acting by `g` sends degree `h` to
degree `g h g⁻¹`. The braided `G`-crossed structure exists and is unique, and another choice of the
tensor product over the algebra gives an equivalent one. The tensor category and the action are
those of the central functor of `ι`.

In the centre of the representations of a finite group the algebra is the functions on the group
with left translation, whose invariant vectors are the constants. Tensored with the unit object
half-braided by a central element `z` it has degree `z` and no other degree, its braiding with the
algebra descends to the tensor product with the translate by `z` alone, and functions pass through
the tensor product over the algebra without being translated.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

universe v w u

variable {k : Type v} [Field k] {G : Type v} [Group G] [Finite G] {D : Type u} [Category.{w} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
  (ι : Rep.FinDim k G ⥤ D) [ι.Braided] (hι : IsTensorFunctor k ι)

section Algebra

omit [Finite G] in
/-- The functor constant at the unit object is braided, but it is no tensor functor, so it has no
algebra of functions. -/
theorem not_isTensorFunctor_constUnit (h : 𝟙 (𝟙_ D) ≠ 0) :
    letI := FurtherNotions.braidedConstUnit (Rep.FinDim k G) D
    ¬ IsTensorFunctor k (FurtherNotions.constUnit (Rep.FinDim k G) D) :=
  fun h' => FurtherNotions.not_additive_constUnit _ _ h h'.1

/-- The algebra of functions is commutative for the braiding of `D`. -/
theorem isCommMonObj_deEquivAlgebra : IsCommMonObj (deEquivAlgebra ι).X :=
  Gauging.braidedViaCenter_eq ι ▸ Gauging.isCommMonObj_ofBraided ι

/-- The algebra of functions centralizes itself. -/
theorem monodromy_deEquivAlgebra :
    Pivotal.monodromy (deEquivAlgebra ι).X (deEquivAlgebra ι).X = 𝟙 _ :=
  Gauging.braidedViaCenter_eq ι ▸
    Gauging.monodromy_regularAlgebra _ (Gauging.centralFunctorOfBraided_braided ι)

/-- The translations multiply as the elements of the group. -/
theorem deEquivTranslation_comp (g h : G) :
    deEquivTranslation ι g ≫ deEquivTranslation ι h = deEquivTranslation ι (h * g) :=
  (ι.mapMon.map_comp _ _).symm.trans
    (congrArg _ (Rep.FinDim.regularAlgebraTranslation_comp k G g h))

/-- Translation by the unit element is the identity, and no other translation is. -/
theorem deEquivTranslation_eq_id_iff (g : G) : deEquivTranslation ι g = 𝟙 _ ↔ g = 1 := by
  classical
  refine ⟨fun h => ?_, fun h => h ▸ (congrArg _
    (Rep.FinDim.regularAlgebraTranslation_one k G)).trans (ι.mapMon.map_id _)⟩
  have := hι.faithful
  have e := ι.map_injective ((congrArg Mon.Hom.hom h).trans (ι.map_id _).symm)
  let δ : G → k := Pi.single 1 1
  have e' : (fun x => δ (x * g)) = δ :=
    LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap
      (congrArg Rep.Hom.hom (congrArg InducedCategory.Hom.hom e))) δ
  simpa [δ, Pi.single_apply] using congrFun e' 1

end Algebra

section Tensor

/-- Two maps of modules out of the unit of a tensor product over `A` that agree on the unit of `A`
are equal. -/
theorem IsTensorOver.unit_hom_ext {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [BraidedCategory D] {A : D} [MonObj A] {m : MonoidalCategory (Mod D A)}
    {L : (Mod.forget (D := D) A).LaxMonoidal} (h : IsTensorOver A m L) {M : Mod D A}
    {f f' : 𝟙_ (Mod D A) ⟶ M} (e : L.ε ≫ f.hom = L.ε ≫ f'.hom) : f = f' := by
  obtain ⟨u, hu⟩ := h.1
  rw [hu] at e
  have key (q : A ⟶ M.X) (hq : MonObj.mul (X := A) ≫ q = A ◁ q ≫ ModObj.smul (M := A) (X := M.X)) :
      q = (ρ_ A).inv ≫ A ◁ (MonObj.one (X := A) ≫ q) ≫ ModObj.smul (M := A) (X := M.X) := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hq, MonObj.mul_one_assoc,
      Iso.inv_hom_id_assoc]
  have hl (q : Mod.regular A ⟶ M) := key q.hom (IsModHom.smul_hom (A := A) (f := q.hom))
  refine (cancel_epi u.hom).1 (Mod.hom_ext _ _ ((hl _).trans (Eq.trans ?_ (hl _).symm)))
  exact congrArg (fun x => (ρ_ A).inv ≫ A ◁ x ≫ ModObj.smul (M := A) (X := M.X))
    ((Category.assoc _ _ _).symm.trans (e.trans (Category.assoc _ _ _)))

/-- The functor by which `g` acts is monoidal over the identities of the underlying objects in one
way only. -/
theorem IsTranslationMonoidal.unique {m : MonoidalCategory (Mod D (deEquivAlgebra ι).X)}
    {L : (Mod.forget (D := D) (deEquivAlgebra ι).X).LaxMonoidal}
    (h : IsTensorOver (deEquivAlgebra ι).X m L) {g : G}
    {s s' : (deEquivTranslationFunctor ι g).Monoidal} (hs : IsTranslationMonoidal ι m L g s)
    (hs' : IsTranslationMonoidal ι m L g s') : s = s' :=
  Functor.Monoidal.toLaxMonoidal_injective _ (Functor.LaxMonoidal.ext
    (h.unit_hom_ext (hs.1.trans hs'.1.symm))
    (funext fun M => funext fun N => Mod.hom_ext _ _
      (Cofork.IsColimit.hom_ext (h.2.2 _ _).choose_spec.some
        ((hs.2 M N).trans (hs'.2 M N).symm))))

variable [IsIdempotentComplete D]

/-- The unit of the tensor product over `A` is `A` as a module over itself. -/
theorem deEquivTensorCategory_unit :
    letI := deEquivTensorCategory ι
    Nonempty (Mod.regular (deEquivAlgebra ι).X ≅ 𝟙_ (Mod D (deEquivAlgebra ι).X)) :=
  let ⟨u, _⟩ := (deEquivTensorCategory_spec ι hι).1.1
  ⟨u⟩

/-- The projection `M ⊗ N → M ⊗_A N` is a coequalizer of the action on `M` from the right,
through the inverse of the braiding of `A` with `M` in `D`, and the action on `N`. -/
theorem deEquivTensorCategory_isCoequalizer (M N : Mod D (deEquivAlgebra ι).X) :
    letI := deEquivTensorCategory ι
    ∃ w : ((β_ (deEquivAlgebra ι).X M.X).inv ≫
          ModObj.smul (M := (deEquivAlgebra ι).X) (X := M.X)) ▷ N.X ≫ (deEquivProjection ι).μ M N =
        ((α_ M.X (deEquivAlgebra ι).X N.X).hom ≫
          M.X ◁ ModObj.smul (M := (deEquivAlgebra ι).X) (X := N.X)) ≫ (deEquivProjection ι).μ M N,
      Nonempty (IsColimit (Cofork.ofπ ((deEquivProjection ι).μ M N) w)) :=
  (deEquivTensorCategory_spec ι hι).1.2.2 M N

/-- Two maps out of `M ⊗_A N` that agree after the projection are equal. -/
theorem epi_deEquivProjection (M N : Mod D (deEquivAlgebra ι).X) :
    letI := deEquivTensorCategory ι
    Epi ((deEquivProjection ι).μ M N) :=
  let ⟨_, ⟨h⟩⟩ := deEquivTensorCategory_isCoequalizer ι hι M N
  Cofork.IsColimit.epi h

/-- Two maps out of `(M ⊗_A N) ⊗ X` that agree after the projection are equal. -/
theorem epi_deEquivProjection_whiskerRight (M N : Mod D (deEquivAlgebra ι).X)
    (X : D) :
    letI := deEquivTensorCategory ι
    Epi ((deEquivProjection ι).μ M N ▷ X) := by
  revert M N X
  refine Gauging.braidedViaCenter_eq ι ▸ fun M N X => ?_
  let T := Gauging.centralFunctorOfBraided ι
  let := T.tensorCategory
  let := T.tensorProjection
  exact Gauging.epi_proj_whiskerRight (T := T) T.tensorCategory_spec.1 M N X

/-- Any other coequalizer of the two actions is uniquely isomorphic to `M ⊗_A N` under the
projections, so the choice of the tensor product does not matter. -/
theorem deEquivTensorCategory_tensor_unique (M N : Mod D (deEquivAlgebra ι).X)
    {Q : D} (q : M.X ⊗ N.X ⟶ Q)
    (w : ((β_ (deEquivAlgebra ι).X M.X).inv ≫
          ModObj.smul (M := (deEquivAlgebra ι).X) (X := M.X)) ▷ N.X ≫ q =
        ((α_ M.X (deEquivAlgebra ι).X N.X).hom ≫
          M.X ◁ ModObj.smul (M := (deEquivAlgebra ι).X) (X := N.X)) ≫ q)
    (hq : IsColimit (Cofork.ofπ q w)) :
    letI := deEquivTensorCategory ι
    ∃! f : (M ⊗ N).X ⟶ Q, (deEquivProjection ι).μ M N ≫ f = q ∧ IsIso f := by
  obtain ⟨w', ⟨h⟩⟩ := deEquivTensorCategory_isCoequalizer ι hι M N
  let e := h.coconePointUniqueUpToIso hq
  have he : (deEquivProjection ι).μ M N ≫ e.hom = q :=
    h.comp_coconePointUniqueUpToIso_hom hq WalkingParallelPair.one
  exact ⟨e.hom, ⟨he, e.isIso_hom⟩, fun f hf => Cofork.IsColimit.hom_ext h (hf.1.trans he.symm)⟩

/-- The associator of the tensor product over `A` is the one induced by that of `D`, and is
determined by this. -/
theorem deEquivTensorCategory_associator (M N P : Mod D (deEquivAlgebra ι).X) :
    letI := deEquivTensorCategory ι
    ∀ f : ((M ⊗ N) ⊗ P).X ⟶ (M ⊗ (N ⊗ P)).X,
      (deEquivProjection ι).μ M N ▷ P.X ≫ (deEquivProjection ι).μ (M ⊗ N) P ≫ f =
          (α_ M.X N.X P.X).hom ≫
            M.X ◁ (deEquivProjection ι).μ N P ≫ (deEquivProjection ι).μ M (N ⊗ P) ↔
        f = (α_ M N P).hom.hom := by
  let := deEquivTensorCategory ι
  have h := (deEquivProjection ι).associativity M N P
  refine fun f => ⟨fun hf => ?_, fun hf => hf ▸ h⟩
  have := epi_deEquivProjection ι hι (M ⊗ N) P
  have := epi_deEquivProjection_whiskerRight ι hι M N P.X
  exact (cancel_epi ((deEquivProjection ι).μ (M ⊗ N) P)).1
    ((cancel_epi ((deEquivProjection ι).μ M N ▷ P.X)).1 (hf.trans h.symm))

/-- The unitors of the tensor product over `A` are those of `D` on the unit of `A`, and are
determined by this. -/
theorem deEquivTensorCategory_unitors (M : Mod D (deEquivAlgebra ι).X) :
    letI := deEquivTensorCategory ι
    (∀ f : (𝟙_ (Mod D (deEquivAlgebra ι).X) ⊗ M).X ⟶ M.X,
      (deEquivProjection ι).ε ▷ M.X ≫ (deEquivProjection ι).μ (𝟙_ _) M ≫ f = (λ_ M.X).hom ↔
        f = (λ_ M).hom.hom) ∧
      ∀ f : (M ⊗ 𝟙_ (Mod D (deEquivAlgebra ι).X)).X ⟶ M.X,
        M.X ◁ (deEquivProjection ι).ε ≫ (deEquivProjection ι).μ M (𝟙_ _) ≫ f = (ρ_ M.X).hom ↔
          f = (ρ_ M).hom.hom := by
  let := deEquivTensorCategory ι
  let L := deEquivProjection ι
  have key {X X' Z W : D} (p : X ⟶ X') (q : X' ⟶ Z) (a : Z ≅ W) (b : X ≅ W)
      (h : p ≫ q ≫ a.hom = b.hom) (f : Z ⟶ W) : p ≫ q ≫ f = b.hom ↔ f = a.hom := by
    rw [← Category.assoc, ← Iso.eq_comp_inv] at h
    rw [← Category.assoc, h, Category.assoc, ← Iso.eq_inv_comp, b.inv_hom_id, Iso.inv_comp_eq,
      Category.comp_id]
  exact ⟨key _ _ ((Mod.forget _).mapIso (λ_ M)) (λ_ M.X) (L.left_unitality M).symm,
    key _ _ ((Mod.forget _).mapIso (ρ_ M)) (ρ_ M.X) (L.right_unitality M).symm⟩

/-- The tensor product over `A` of a module `M` with `A` is `M`, by the map that sends the class of
`m ⊗ a` to `m` times `a`. -/
theorem deEquivTensorCategory_tensor_regular (M : Mod D (deEquivAlgebra ι).X) :
    letI := deEquivTensorCategory ι
    ∃ e : (M ⊗ Mod.regular (deEquivAlgebra ι).X).X ≅ M.X,
      (deEquivProjection ι).μ M (Mod.regular _) ≫ e.hom =
        (β_ (deEquivAlgebra ι).X M.X).inv ≫
          ModObj.smul (M := (deEquivAlgebra ι).X) (X := M.X) := by
  let := deEquivTensorCategory ι
  let L := deEquivProjection ι
  let A := (deEquivAlgebra ι).X
  obtain ⟨u, hu⟩ := (deEquivTensorCategory_spec ι hι).1.1
  obtain ⟨w, -⟩ := deEquivTensorCategory_isCoequalizer ι hι M (Mod.regular A)
  have h1 : (ρ_ M.X).hom = M.X ◁ L.ε ≫ L.μ M (𝟙_ _) ≫ (ρ_ M).hom.hom := L.right_unitality M
  have h2 : M.X ◁ u.hom.hom ≫ L.μ M (𝟙_ _) = L.μ M (Mod.regular A) ≫ (M ◁ u.hom).hom :=
    L.μ_natural_right M u.hom
  have h3 : M.X ◁ L.ε = M.X ◁ MonObj.one (X := A) ≫ M.X ◁ u.hom.hom := by
    rw [hu]; exact whiskerLeft_comp _ _ _
  refine ⟨(Mod.forget A).mapIso (whiskerLeftIso M u ≪≫ ρ_ M),
    FurtherNotions.comp_eq_of_unit (A := A) (M := M.X) _ (L.μ M (Mod.regular A))
      (w.trans (Category.assoc _ _ _)) _ ?_⟩
  rw [h1, h3]
  exact (congrArg (M.X ◁ MonObj.one (X := A) ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (ρ_ M).hom.hom) h2.symm).trans (Category.assoc _ _ _)))).trans
      (Category.assoc _ _ _).symm

/-- The tensor product over `A` of the free modules on `U` and `V` is the free module on
`U ⊗ V`. -/
theorem deEquivTensorCategory_tensor_free (U V : D) :
    letI := deEquivTensorCategory ι
    Nonempty ((Gauging.freeMod (deEquivAlgebra ι).X).obj U ⊗
        (Gauging.freeMod (deEquivAlgebra ι).X).obj V ≅
      (Gauging.freeMod (deEquivAlgebra ι).X).obj (U ⊗ V)) := by
  revert U V
  refine Gauging.braidedViaCenter_eq ι ▸ fun U V => ?_
  let T := Gauging.centralFunctorOfBraided ι
  let := T.tensorCategory
  let := T.tensorProjection
  have := Gauging.isCommMonObj_ofBraided ι
  have := Gauging.isIso_freeDelta (Gauging.centralFunctorOfBraided_regularBraiding ι)
    T.tensorCategory_spec.1 U V
  exact ⟨(asIso (Gauging.freeDelta T U V)).symm⟩

/-- The tensor category of `A`-modules with its action of `G` is the de-equivariantization of `D`
as a category over `Rep(G)`, by the central functor of `ι`. -/
theorem deEquivAction_heq_centralFunctor :
    HEq (deEquivAction ι) (Gauging.centralFunctorOfBraided ι).deEquivAction :=
  (congr_arg_heq (fun b : ι.Braided => @deEquivAction k _ G _ _ D _ _ _ _ _ ι b _ hι)
    (Gauging.braidedViaCenter_eq ι)).symm

end Tensor

section Degree

/-- The free module on `X` has degree one exactly when `X` centralizes the algebra: the trivial
component comes from the centralizer of the representations. -/
theorem deEquivComponent_one_free_iff (X : D) :
    deEquivComponent ι 1 ((Gauging.freeMod (deEquivAlgebra ι).X).obj X) ↔
      (β_ (deEquivAlgebra ι).X X).hom ≫ (β_ X (deEquivAlgebra ι).X).hom = 𝟙 _ := by
  let A := (deEquivAlgebra ι).X
  let a : A ⊗ A ⊗ X ⟶ A ⊗ X :=
    ModObj.smul (M := A) (X := ((Gauging.freeMod A).obj X).X)
  have hM : deEquivComponent ι 1 ((Gauging.freeMod A).obj X) ↔
      Pivotal.monodromy A (A ⊗ X) ≫ a = a := by
    unfold deEquivComponent Pivotal.monodromy
    rw [inv_one, (deEquivTranslation_eq_id_iff ι hι 1).2 rfl, Category.assoc]
    exact Eq.congr_right ((congrArg (· ≫ a) (id_whiskerRight A (A ⊗ X))).trans (Category.id_comp a))
  rw [hM]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let u : X ⟶ A ⊗ X := Gauging.freeUnit A X
    have hu : A ◁ u ≫ a = 𝟙 _ := Gauging.whiskerLeft_freeUnit_smul A X
    have e : A ◁ u ≫ Pivotal.monodromy A (A ⊗ X) ≫ a = A ◁ u ≫ a := congrArg _ h
    rw [← Category.assoc, Pivotal.monodromy_naturality_right, Category.assoc, hu,
      Category.comp_id] at e
    exact e
  · have hX : Pivotal.monodromy A X = 𝟙 _ := h
    have e := Pivotal.monodromy_tensor A A X
    rw [hX] at e
    have h1 : Pivotal.monodromy A (A ⊗ X) = 𝟙 _ := by
      have hb : (β_ A A).hom ≫ (β_ A A).hom = 𝟙 _ := monodromy_deEquivAlgebra ι hι
      rw [← cancel_epi (α_ A A X).hom, ← cancel_mono (α_ A A X).inv, Category.assoc, e]
      simp [← comp_whiskerRight, hb]
    rw [h1, Category.id_comp]

/-- The algebra as a module over itself has degree one. -/
theorem deEquivComponent_one_regular :
    deEquivComponent ι 1 (Mod.regular (deEquivAlgebra ι).X) := by
  let A := (deEquivAlgebra ι).X
  let a : A ⊗ A ⟶ A := ModObj.smul (M := A) (X := (Mod.regular A).X)
  have h : Pivotal.monodromy A A ≫ a = (deEquivTranslation ι 1⁻¹).hom ▷ A ≫ a := by
    rw [monodromy_deEquivAlgebra ι hι, inv_one, (deEquivTranslation_eq_id_iff ι hι 1).2 rfl]
    exact congrArg (· ≫ a) (id_whiskerRight A A).symm
  exact (Category.assoc _ _ _).symm.trans h

/-- Acting by `g` sends degree `h` to degree `g * h * g⁻¹`. -/
theorem deEquivComponent_translate [IsIdempotentComplete D] (g h : G)
    (M : Mod D (deEquivAlgebra ι).X) (hM : deEquivComponent ι h M) :
    letI := deEquivTensorCategory ι
    deEquivComponent ι (g * h * g⁻¹) (((deEquivAction ι).F g).obj M) := by
  have hc : ∀ a b : G, (deEquivTranslation ι a).hom ≫ (deEquivTranslation ι b).hom =
      (deEquivTranslation ι (b * a)).hom := fun a b =>
    congrArg Mon.Hom.hom (deEquivTranslation_comp ι hι a b)
  change (β_ (deEquivAlgebra ι).X M.X).hom ≫ (β_ M.X (deEquivAlgebra ι).X).hom ≫
      (deEquivTranslation ι g⁻¹).hom ▷ M.X ≫ ModObj.smul (M := (deEquivAlgebra ι).X) (X := M.X) =
    (deEquivTranslation ι (g * h * g⁻¹)⁻¹).hom ▷ M.X ≫
      (deEquivTranslation ι g⁻¹).hom ▷ M.X ≫ ModObj.smul (M := (deEquivAlgebra ι).X) (X := M.X)
  rw [← BraidedCategory.braiding_naturality_right_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc]
  erw [hM]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hc, hc]
  simp [mul_assoc]

end Degree

section Structure

variable [IsIdempotentComplete D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- Every braided fusion category containing the representations has the structure. -/
theorem exists_isDeEquivariantization :
    letI := deEquivTensorCategory ι
    ∃ S : BraidedGCrossed k G (Mod D (deEquivAlgebra ι).X), IsDeEquivariantization ι S := by
  refine Gauging.braidedViaCenter_eq ι ▸ ?_
  obtain ⟨S, hS⟩ := Gauging.exists_isModuleCrossed_ofBraided ι hι
  exact ⟨S, hS.isDeEquivariantization hι⟩

/-- For `M` of degree `g` the braiding descends to a map `M ⊗_A N → T_g N ⊗_A M`. -/
theorem exists_isInducedBraiding (g : G) (M N : Mod D (deEquivAlgebra ι).X)
    (hM : deEquivComponent ι g M) : ∃ c, IsInducedBraiding ι g M N c :=
  let ⟨_, h⟩ := exists_isDeEquivariantization ι hι
  ⟨_, h.braiding_eq g M ((h.component_iff g M).2 hM) N⟩

/-- A module has at most one degree, unless it is zero. -/
theorem deEquivComponent_unique {g h : G} {M : Mod D (deEquivAlgebra ι).X}
    (hg : deEquivComponent ι g M) (hh : deEquivComponent ι h M) (hne : g ≠ h) : 𝟙 M = 0 := by
  let := deEquivTensorCategory ι
  obtain ⟨S, hS⟩ := exists_isDeEquivariantization ι hι
  exact S.grading.eq_zero_of_ne hne ((hS.component_iff g M).2 hg) ((hS.component_iff h M).2 hh) _

variable {ι hι} in
/-- The structure of the de-equivariantization is determined by its conditions. -/
theorem IsDeEquivariantization.unique
    {S S' : @BraidedGCrossed k _ G _ (Mod D (deEquivAlgebra ι).X) _ _ _
      (deEquivTensorCategory ι)}
    (h : IsDeEquivariantization ι S) (h' : IsDeEquivariantization ι S') :
    letI := deEquivTensorCategory ι
    S.action = S'.action ∧ (∀ g M, S.grading.component g M ↔ S'.grading.component g M) ∧
      ∀ g M (hM : S.grading.component g M) (hM' : S'.grading.component g M) N,
        (S.braiding g M hM N).hom ≫
            eqToHom (congrArg (fun a => (a.F g).obj N) h.action_eq) ▷ M =
          (S'.braiding g M hM' N).hom ≫
            eqToHom (congrArg (fun a => (a.F g).obj N) h'.action_eq) ▷ M := by
  let := deEquivTensorCategory ι
  refine ⟨h.action_eq.trans h'.action_eq.symm,
    fun g M => (h.component_iff g M).trans (h'.component_iff g M).symm, fun g M hM hM' N => ?_⟩
  have := epi_deEquivProjection ι hι M N
  exact Mod.hom_ext _ _ ((cancel_epi ((deEquivProjection ι).μ M N)).1
    ((h.braiding_eq g M hM N).trans (h'.braiding_eq g M hM' N).symm))

end Structure

section Choice

open CategoryTheory.CentralFunctor (IdMonoidal)
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {ι hι}

/-- Two tensor products over the algebra agree up to the identity functor, which is monoidal from
the one to the other over the projections. -/
theorem IsTensorOver.exists_monoidal_id [IsIdempotentComplete D] :
    ∀ (m m' : MonoidalCategory (Mod D (deEquivAlgebra ι).X))
      (L : @Functor.LaxMonoidal _ _ m _ _ _ (Mod.forget (D := D) (deEquivAlgebra ι).X))
      (L' : @Functor.LaxMonoidal _ _ m' _ _ _ (Mod.forget (D := D) (deEquivAlgebra ι).X)),
      IsTensorOver (deEquivAlgebra ι).X m L → IsTensorOver (deEquivAlgebra ι).X m' L' →
        ∃ φ : IdMonoidal m m', L'.ε ≫ φ.ε.hom = L.ε ∧
          ∀ M N, L'.μ M N ≫ (φ.μ M N).hom = L.μ M N := by
  refine Gauging.braidedViaCenter_eq ι ▸ fun m m' L L' h h' => ?_
  exact CentralFunctor.IsRelativeTensor.exists_monoidal_id
    (T := Gauging.centralFunctorOfBraided ι) h h'

variable (ι hι) in
/-- A tensor product over the algebra `A` of functions on `G`, for which the functors by which `G`
acts on the `A`-modules are monoidal over the identities of the underlying objects:
`deEquivTensorCategory` chooses one. -/
structure TensorChoice where
  /-- The monoidal structure. -/
  monoidal : MonoidalCategory (Mod D (deEquivAlgebra ι).X)
  /-- The projections from the tensor product of `D`. -/
  projection : (Mod.forget (D := D) (deEquivAlgebra ι).X).LaxMonoidal
  /-- The functors by which `G` acts are monoidal. -/
  translation (g : G) : (deEquivTranslationFunctor ι g).Monoidal
  /-- The monoidal structure is the tensor product over `A`. -/
  isTensorOver : IsTensorOver (deEquivAlgebra ι).X monoidal projection
  /-- The functors by which `G` acts are monoidal over the identities. -/
  isTranslationMonoidal (g : G) : IsTranslationMonoidal ι monoidal projection g (translation g)
  /-- The isomorphisms between their composites are monoidal. -/
  isMonoidal_comp (g h : G) : NatTrans.IsMonoidal (deEquivTranslationComp ι g h).hom

namespace TensorChoice

variable (c c' : TensorChoice ι hι)

/-- The `A`-modules with the tensor product `c`. -/
def Modules (_ : TensorChoice ι hι) : Type _ := Mod D (deEquivAlgebra ι).X

instance : Category c.Modules := inferInstanceAs (Category (Mod D (deEquivAlgebra ι).X))
instance : MonoidalCategory c.Modules := c.monoidal

/-- The action of `G` on the `A`-modules with the tensor product `c`. -/
def action : GroupAction G c.Modules where
  F g := deEquivTranslationFunctor ι g
  monoidal := c.translation
  isEquivalence := isEquivalence_deEquivTranslationFunctor ι hι
  γ g h := deEquivTranslationComp ι g h
  γ_monoidal := c.isMonoidal_comp
  assoc := deEquivTranslationComp_assoc ι hι

/-- The `A`-modules with two tensor products, as the same category. -/
def refl : c.Modules ≌ c'.Modules :=
  CategoryTheory.Equivalence.refl (C := Mod D (deEquivAlgebra ι).X)

/-- The identity functor is a monoidal equivalence from one tensor product to another, over the
projections. -/
theorem exists_monoidal_refl [IsIdempotentComplete D] :
    ∃ (φ : (c.refl c').functor.Monoidal) (ψ : (c.refl c').inverse.Monoidal),
      (c.refl c').IsMonoidal ∧
      (c'.projection.ε ≫ Mod.Hom.hom φ.ε = c.projection.ε ∧
        ∀ M N, c'.projection.μ M N ≫ Mod.Hom.hom (φ.μ M N) = c.projection.μ M N) ∧
      c.projection.ε ≫ Mod.Hom.hom ψ.ε = c'.projection.ε ∧
        ∀ M N, c.projection.μ M N ≫ Mod.Hom.hom (ψ.μ M N) = c'.projection.μ M N := by
  obtain ⟨φ, h1, h2⟩ := IsTensorOver.exists_monoidal_id _ _ _ _ c.isTensorOver c'.isTensorOver
  obtain ⟨ψ, h3, h4⟩ := IsTensorOver.exists_monoidal_id _ _ _ _ c'.isTensorOver c.isTensorOver
  let φ' : (c.refl c').functor.Monoidal := φ
  let ψ' : (c.refl c').inverse.Monoidal := ψ
  have h5 (M N : c.Modules) : c.projection.μ M N ≫ Mod.Hom.hom (δ (c.refl c').functor M N) =
      c'.projection.μ M N :=
    (congrArg (· ≫ Mod.Hom.hom (δ (c.refl c').functor M N)) (h2 M N).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun t => c'.projection.μ M N ≫ Mod.Hom.hom t)
        (Functor.Monoidal.μ_δ (c.refl c').functor M N)).trans (Category.comp_id _)))
  have h6 : c.projection.ε ≫ Mod.Hom.hom (η (c.refl c').functor) = c'.projection.ε :=
    (congrArg (· ≫ Mod.Hom.hom (η (c.refl c').functor)) h1.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun t => c'.projection.ε ≫ Mod.Hom.hom t)
        (Functor.Monoidal.ε_η (c.refl c').functor)).trans (Category.comp_id _)))
  refine ⟨φ', ψ', ⟨?_, fun M N => ?_⟩, ⟨h1, h2⟩, h3, h4⟩
  · refine c.isTensorOver.unit_hom_ext (h3.trans (h6.symm.trans ?_))
    exact congrArg (fun t => c.projection.ε ≫ Mod.Hom.hom t) (Category.id_comp _).symm
  · refine Mod.hom_ext _ _ (Cofork.IsColimit.hom_ext (c.isTensorOver.2.2 _ _).choose_spec.some
      ((h4 M N).trans ((h5 M N).symm.trans ?_)))
    refine congrArg (fun t => c.projection.μ M N ≫ Mod.Hom.hom t) (Eq.trans ?_
      (Category.id_comp (δ (c.refl c').functor M N ≫
        ((𝟙 M : M ⟶ M) ⊗ₘ (𝟙 N : N ⟶ N)))).symm)
    exact ((congrArg (fun t => δ (c.refl c').functor M N ≫ t) (id_tensorHom_id M N)).trans
      (Category.comp_id _)).symm

/-- The action for one tensor product is the one for another, carried along the identity. -/
theorem exists_pullback_action [IsIdempotentComplete D] :
    ∃ (_ : (c.refl c').functor.Monoidal) (_ : (c.refl c').inverse.Monoidal)
      (_ : (c.refl c').IsMonoidal),
      (∀ M N, c'.projection.μ M N ≫ Mod.Hom.hom (μ (c.refl c').functor M N) =
        c.projection.μ M N) ∧
      GroupAction.pullback (c.refl c') c'.action = c.action := by
  obtain ⟨φ, ψ, h, ⟨h1, h2⟩, h3, h4⟩ := c.exists_monoidal_refl c'
  refine ⟨φ, ψ, h, h2, ?_⟩
  have ext {T T' : GroupAction G c.Modules} (hF : T.F = T'.F) (hm : T.monoidal ≍ T'.monoidal)
      (hγ : T.γ ≍ T'.γ) : T = T' := by
    cases T
    cases T'
    cases hF
    cases hm
    cases hγ
    rfl
  have key {U V W W' Z : D} {p : U ⟶ V} {q : U ⟶ W} {a : V ⟶ W} {b : W ⟶ W'} {q' : U ⟶ W'}
      {d : W' ⟶ Z} {r : U ⟶ Z} (h₁ : p ≫ a = q) (h₂ : q ≫ b = q') (h₃ : q' ≫ d = r) :
      p ≫ (a ≫ b) ≫ d = r := by
    rw [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, h₃]
  refine ext rfl (heq_of_eq (funext fun g => ?_)) (heq_of_eq (funext fun g => funext fun h => ?_))
  · have h5 := c'.isTranslationMonoidal g
    exact IsTranslationMonoidal.unique ι hι c.isTensorOver (g := g)
      ⟨key h3 h5.1 h1, fun M N => key (h4 _ _) (h5.2 M N) (h2 M N)⟩ (c.isTranslationMonoidal g)
  · refine Iso.ext (NatTrans.ext (funext fun M => ?_))
    exact (GroupAction.pullbackγ_hom_app (c.refl c') c'.action g h M).trans
      (Mod.hom_ext _ _ (Category.comp_id _))

variable [MonoidalPreadditive D] [MonoidalLinear k D]

instance : Preadditive c.Modules := inferInstanceAs (Preadditive (Mod D (deEquivAlgebra ι).X))
instance : Linear k c.Modules := inferInstanceAs (Linear k (Mod D (deEquivAlgebra ι).X))

/-- The conditions of `TensorCat.IsDeEquivariantization` on a braided `G`-crossed structure on the
`A`-modules, for the tensor product `c` in the place of the chosen one. -/
structure IsDeEquivariantization (S : BraidedGCrossed k G c.Modules) : Prop where
  /-- The group acts by translations. -/
  action_eq : S.action = c.action
  /-- The homogeneous modules are those of `deEquivComponent`. -/
  component_iff (g : G) (M : c.Modules) : S.grading.component g M ↔ deEquivComponent ι g M
  /-- The crossed braiding is induced by the braiding of `D`. -/
  braiding_eq (g : G) (M : c.Modules) (hM : S.grading.component g M) (N : c.Modules) :
    c.projection.μ M N ≫ Mod.Hom.hom ((S.braiding g M hM N).hom ≫
        eqToHom (congrArg (fun a => (a.F g).obj N) action_eq) ▷ M) =
      (β_ (Mod.X M) (Mod.X N)).hom ≫
        c.projection.μ ((deEquivTranslationFunctor ι g).obj N) M

variable [IsIdempotentComplete D]

variable {c'} in
/-- The structure of the de-equivariantization for one tensor product is equivalent to one for
any other. -/
theorem IsDeEquivariantization.exists_isEquivalent {S : BraidedGCrossed k G c'.Modules}
    (hS : c'.IsDeEquivariantization S) :
    ∃ S' : BraidedGCrossed k G c.Modules, c.IsDeEquivariantization S' ∧ S'.IsEquivalent S := by
  obtain ⟨φ, ψ, h, h1, h2⟩ := c.exists_pullback_action c'
  obtain ⟨gr, act, br, q1, q2, q3, q4, q5, q6, q7, q8⟩ := S
  obtain rfl := hS.action_eq
  let S : BraidedGCrossed k G c'.Modules := ⟨gr, c'.action, br, q1, q2, q3, q4, q5, q6, q7, q8⟩
  have : (c.refl c').functor.Additive := inferInstanceAs (𝟭 (Mod D (deEquivAlgebra ι).X)).Additive
  have : (c.refl c').functor.Linear k :=
    inferInstanceAs ((𝟭 (Mod D (deEquivAlgebra ι).X)).Linear k)
  refine ⟨BraidedGCrossed.pullback (c.refl c') S, ⟨?_, hS.component_iff, fun g M hM N => ?_⟩,
    BraidedGCrossed.isEquivalent_pullback (c.refl c') S⟩
  · exact (congrArg (GroupAction.pullback (c.refl c')) hS.action_eq).trans h2
  · have h3 := hS.braiding_eq g M hM N
    have h4 := BraidedGCrossed.map_pullbackBraiding_hom (c.refl c') S g M hM N
    have h5 : c.projection.μ M N ≫ Mod.Hom.hom (δ (c.refl c').functor M N) =
        c'.projection.μ M N :=
      (congrArg (· ≫ Mod.Hom.hom (δ (c.refl c').functor M N)) (h1 M N).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (fun t => c'.projection.μ M N ≫ Mod.Hom.hom t)
          (Functor.Monoidal.μ_δ (c.refl c').functor M N)).trans (Category.comp_id _)))
    have h6 {c : TensorChoice ι hι} {A B Z : c.Modules} (f : A ⊗ B ⟶ Z ⊗ A) (e : Z = Z) :
        f ≫ eqToHom e ▷ A = f := by simp
    have h7 {A B Z : c'.Modules} (f : A ⟶ Z ⊗ B) {Z' : c'.Modules} (m : Z ⊗ B ⟶ Z') :
        f ≫ 𝟙 Z ▷ B ≫ m = f ≫ m := by simp
    have h8 := (congrArg (fun t => c'.projection.μ M N ≫ Mod.Hom.hom t)
      (h6 (c := c') _ _)).symm.trans h3
    have key {U U' V W W' Z : D} {p : U ⟶ V} {a : V ⟶ W} {q : U ⟶ W} {b : W ⟶ W'} {t : U ⟶ U'}
        {r : U' ⟶ W'} {d : W' ⟶ Z} {r' : U' ⟶ Z} (h₁ : p ≫ a = q) (h₂ : q ≫ b = t ≫ r)
        (h₃ : r ≫ d = r') : p ≫ a ≫ b ≫ d = t ≫ r' := by
      rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
    refine (congrArg (fun t => c.projection.μ M N ≫ Mod.Hom.hom t) ((h6 (c := c) _ _).trans
      (h4.trans (congrArg (fun t => δ (c.refl c').functor M N ≫ t) (h7 _ _))))).trans ?_
    exact key h5 h8 (h1 _ _)

variable (ι hι) in
/-- The tensor product that `deEquivTensorCategory` chooses. -/
def chosen : TensorChoice ι hι where
  monoidal := deEquivTensorCategory ι
  projection := deEquivProjection ι
  translation := deEquivTranslationMonoidal ι hι
  isTensorOver := (deEquivTensorCategory_spec ι hι).1
  isTranslationMonoidal := (deEquivTensorCategory_spec ι hι).2.1
  isMonoidal_comp := (deEquivTensorCategory_spec ι hι).2.2

/-- For the chosen tensor product the conditions are those of `TensorCat.IsDeEquivariantization`. -/
theorem isDeEquivariantization_chosen_iff (S : BraidedGCrossed k G (chosen ι hι).Modules) :
    (chosen ι hι).IsDeEquivariantization S ↔
      TensorCat.IsDeEquivariantization ι (hι := hι) S :=
  ⟨fun h => ⟨h.action_eq, h.component_iff, h.braiding_eq⟩,
    fun h => ⟨h.action_eq, h.component_iff, h.braiding_eq⟩⟩

end TensorChoice

variable [IsIdempotentComplete D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- The choice of the tensor product over the algebra does not matter: a braided `G`-crossed
category is equivalent to the `A`-modules with the structure of the de-equivariantization exactly
when it is equivalent to them with the structure given by the same conditions for any other tensor
product over `A`. -/
theorem exists_isDeEquivariantization_isEquivalent_iff (c : TensorChoice ι hι) {C : Type*}
    [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C] (X : BraidedGCrossed k G C) :
    (letI := deEquivTensorCategory ι
      ∃ S : BraidedGCrossed k G (Mod D (deEquivAlgebra ι).X),
        IsDeEquivariantization ι S ∧ S.IsEquivalent X) ↔
      ∃ S : BraidedGCrossed k G c.Modules, c.IsDeEquivariantization S ∧ S.IsEquivalent X := by
  constructor
  · rintro ⟨S, hS, hX⟩
    obtain ⟨S', hS', h⟩ :=
      ((TensorChoice.isDeEquivariantization_chosen_iff (hι := hι) S).2 hS).exists_isEquivalent c
    exact ⟨S', hS', BraidedGCrossed.isEquivalent_trans h hX⟩
  · rintro ⟨S, hS, hX⟩
    let := deEquivTensorCategory ι
    obtain ⟨S', hS', h⟩ := hS.exists_isEquivalent (.chosen ι hι)
    exact ⟨S', (TensorChoice.isDeEquivariantization_chosen_iff S').1 hS',
      BraidedGCrossed.isEquivalent_trans h hX⟩

end Choice

section Center

open FurtherNotions (isTensorFunctor_centerRep)

variable [IsAlgClosed k] [CharZero k]

/-- In the centre of the representations of `G` the algebra is the functions on `G`, multiplied
pointwise, and translation by `g` sends `f` to `x ↦ f (x * g)`. -/
theorem deEquivAlgebra_center_apply (g : G) (a b : G → k) :
    have h := isTensorFunctor_centerRep k G
    (MonObj.mul (X := (deEquivAlgebra _ h).X)).f.hom.hom.toLinearMap (a ⊗ₜ[k] b) =
        (a * b : G → k) ∧
      (deEquivTranslation _ g h).hom.f.hom.hom.toLinearMap a = (fun x => a (x * g) : G → k) :=
  ⟨rfl, rfl⟩

/-- In the centre of the representations of `G` the group acts on the algebra by left translation:
`g` sends `f` to `x ↦ f (g⁻¹ * x)`. -/
theorem deEquivAlgebra_center_rho (g : G) (a : G → k) :
    have h := isTensorFunctor_centerRep k G
    ((deEquivAlgebra _ h).X.1.obj.ρ g a : G → k) = fun x => a (g⁻¹ * x) :=
  rfl

/-- Acting by `g` on the algebra as a module over itself leaves the functions in place and
multiplies them by translated functions. -/
theorem deEquivAction_center_regular (g : G) (a b : G → k) :
    have h := isTensorFunctor_centerRep k G
    letI := deEquivTensorCategory _ h
    (ModObj.smul (M := (deEquivAlgebra _ h).X)
        (X := (((deEquivAction _ h).F g).obj (Mod.regular _)).X)).f.hom.hom.toLinearMap
      (a ⊗ₜ[k] b) = (fun x => a (x * g⁻¹) * b x : G → k) :=
  rfl

/-- In the centre of the representations of `G` the invariant functions are the constants, the
multiples of the unit of the algebra. -/
theorem deEquivAlgebra_center_invariant_iff (a : G → k) :
    have h := isTensorFunctor_centerRep k G
    (∀ g, ((deEquivAlgebra _ h).X.1.obj.ρ g a : G → k) = a) ↔ ∀ x, a x = a 1 := by
  refine ⟨fun h x => ?_, fun h g => funext fun x => ?_⟩
  · have e : a (x⁻¹ * x) = a x := congrFun (h x) x
    simpa using e.symm
  · exact (h _).trans (h x).symm

/-- The centre of the representations of `G` has a de-equivariantization. -/
theorem exists_isDeEquivariantization_center :
    letI := deEquivTensorCategory _ (isTensorFunctor_centerRep k G)
    ∃ S, IsDeEquivariantization (hι := isTensorFunctor_centerRep k G) _ S :=
  exists_isDeEquivariantization _ _

variable (z : G) (hz : ∀ h : G, z * h = h * z)

/-- The module given by a central element `z` has degree `z` and no other degree. -/
theorem deEquivComponent_fluxModule_iff (g : G) :
    deEquivComponent (hι := isTensorFunctor_centerRep k G) _ g (CenterFlux.fluxModule z hz) ↔
      g = z :=
  ⟨fun h => inv_injective (FurtherNotions.centerTranslation_smul_injective k z hz
      (h.symm.trans (FurtherNotions.fluxModule_doubleBraiding k z hz))),
    by rintro rfl; exact FurtherNotions.fluxModule_doubleBraiding k g hz⟩

/-- The braiding of the module given by a central element `z` with the algebra descends to the
tensor product over the algebra with the translate by `z` in the target, and with no other
translate. -/
theorem exists_isInducedBraiding_fluxModule_iff (g : G) :
    have h := isTensorFunctor_centerRep k G
    (∃ c, IsInducedBraiding (hι := h) _ g (CenterFlux.fluxModule z hz)
      (Mod.regular (deEquivAlgebra _ h).X) c) ↔ g = z := by
  have hι := isTensorFunctor_centerRep k G
  refine ⟨fun ⟨c, hc⟩ => ?_, fun h => exists_isInducedBraiding _ hι g _ _
    ((deEquivComponent_fluxModule_iff z hz g).2 h)⟩
  obtain ⟨w, -⟩ := deEquivTensorCategory_isCoequalizer _ hι (CenterFlux.fluxModule z hz)
    (Mod.regular (deEquivAlgebra _ hι).X)
  obtain ⟨w', ⟨h'⟩⟩ := deEquivTensorCategory_isCoequalizer _ hι
    ((deEquivTranslationFunctor _ g hι).obj
      (Mod.regular (deEquivAlgebra _ hι).X)) (CenterFlux.fluxModule z hz)
  exact FurtherNotions.eq_of_braiding_descends k z hz _ _ g (w.trans (Category.assoc _ _ _)) w' h' _ hc

/-- For a cyclic group of order three the degree is `z`, not its inverse and not one. -/
theorem deEquivComponent_fluxModule_zmod_three :
    let z : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
    let M := CenterFlux.fluxModule (k := ℂ) z fun h => mul_comm z h
    have h := isTensorFunctor_centerRep ℂ (Multiplicative (ZMod 3))
    deEquivComponent (hι := h) _ z M ∧ ¬ deEquivComponent (hι := h) _ z⁻¹ M ∧
      ¬ deEquivComponent (hι := h) _ 1 M :=
  ⟨(deEquivComponent_fluxModule_iff _ _ _).2 rfl,
    fun h => absurd ((deEquivComponent_fluxModule_iff _ _ _).1 h) (by decide),
    fun h => absurd ((deEquivComponent_fluxModule_iff _ _ _).1 h) (by decide)⟩

/-- In the tensor product over the functions of the module given by a central element `z` with the
functions, the classes of `b ⊗ a` and `b' ⊗ a'` are equal exactly when the pointwise products are:
functions pass from one factor to the other without being translated by `z`. -/
theorem deEquivProjection_fluxModule_eq_iff (a a' b b' : G → k) :
    have h := isTensorFunctor_centerRep k G
    letI := deEquivTensorCategory _ h
    let p := ((deEquivProjection _ h).μ (CenterFlux.fluxModule z hz)
      (Mod.regular (deEquivAlgebra _ h).X)).f.hom.hom.toLinearMap
    p ((b ⊗ₜ[k] (1 : k)) ⊗ₜ[k] a) = p ((b' ⊗ₜ[k] (1 : k)) ⊗ₜ[k] a') ↔ a * b = a' * b' := by
  intro h
  let := deEquivTensorCategory _ h
  intro p
  obtain ⟨e, he⟩ := deEquivTensorCategory_tensor_regular _ h (CenterFlux.fluxModule z hz)
  have key (a b : G → k) : e.hom.f.hom.hom.toLinearMap (p ((b ⊗ₜ[k] (1 : k)) ⊗ₜ[k] a)) =
      (a * b : G → k) ⊗ₜ[k] (1 : k) :=
    (LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap
      (congrArg Rep.Hom.hom (congrArg InducedCategory.Hom.hom (congrArg Center.Hom.f he)))) _).trans
        (FurtherNotions.fluxModule_right_smul_apply k z hz a b 1)
  have hinj : Function.Injective e.hom.f.hom.hom.toLinearMap :=
    Function.LeftInverse.injective (g := e.inv.f.hom.hom.toLinearMap) (LinearMap.congr_fun
      (congrArg Representation.IntertwiningMap.toLinearMap (congrArg Rep.Hom.hom
        (congrArg InducedCategory.Hom.hom (congrArg Center.Hom.f e.hom_inv_id)))))
  refine ⟨fun H => ?_, fun H => hinj ((key a b).trans
    ((congrArg (· ⊗ₜ[k] (1 : k)) H).trans (key a' b').symm))⟩
  simpa using congrArg (TensorProduct.rid k (G → k))
    ((key a b).symm.trans ((congrArg _ H).trans (key a' b')))

variable {S : @BraidedGCrossed k _ G _
  (Mod _ (deEquivAlgebra _ (isTensorFunctor_centerRep k G)).X) _ _ _
  (deEquivTensorCategory _ (isTensorFunctor_centerRep k G))}

/-- In the structure of the de-equivariantization the module given by a central element `z` has
degree `z` alone. -/
theorem IsDeEquivariantization.component_fluxModule_iff (h : IsDeEquivariantization _ S) (g : G) :
    letI := deEquivTensorCategory _ (isTensorFunctor_centerRep k G)
    S.grading.component g (CenterFlux.fluxModule z hz) ↔ g = z :=
  (h.component_iff g _).trans (deEquivComponent_fluxModule_iff z hz g)

/-- A structure with every module in degree one, as for a trivial grading, is not that of the
de-equivariantization when the centre of `G` is not trivial. -/
theorem not_isDeEquivariantization_of_component_one (hz1 : z ≠ 1)
    (h1 : letI := deEquivTensorCategory _ (isTensorFunctor_centerRep k G)
      S.grading.component 1 (CenterFlux.fluxModule z hz)) :
    ¬ IsDeEquivariantization _ S :=
  fun h => hz1 ((h.component_fluxModule_iff z hz 1).1 h1).symm

end Center

end TensorCat

end
