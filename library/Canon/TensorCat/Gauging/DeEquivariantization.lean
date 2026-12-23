/-
The braided G-crossed structure of a de-equivariantization.
-/
import Canon.TensorCat.GCrossed
import Canon.CategoryTheory.Monoidal.ModLinear
import Canon.Lemmas.TensorCat.Gauging.EmbeddingViaCenter

/-!
# Grading and crossed braiding of a de-equivariantization

Let `G` be a finite group, `k` a field and `ι` a braided tensor functor from the finite-dimensional
representations of `G` to a braided `k`-linear category `D`. The functions on `G` are an algebra of
`Rep(G)`, and its image in `D` is an algebra `A` on which `G` acts by right translations. The
de-equivariantization of `D` is the category of left `A`-modules with the tensor product over `A`
and the action of `G` that comes from the one on `A`. This file says what its grading and its
crossed braiding are.

That `ι` is a tensor functor is a hypothesis of every definition, found among the hypotheses at
hand. It enters no formula: it leaves out braided functors that are not linear, such as the one
constant at the unit object.

## Main definitions

* `TensorCat.deEquivAlgebra ι`: the algebra `A` of functions on `G` in `D`.
* `TensorCat.deEquivTranslation ι g`: right translation by `g` on `A`.
* `TensorCat.IsTensorOver A m L`: a monoidal structure on the `A`-modules is the tensor product
  over `A`.
* `TensorCat.deEquivTensorCategory ι`: the `A`-modules with the tensor product over `A`.
* `TensorCat.deEquivAction ι`: the action of `G` on the `A`-modules.
* `TensorCat.deEquivComponent ι g`: the `A`-modules of degree `g`.
* `TensorCat.IsInducedBraiding ι g M N c`: `c` comes from the braiding of `D`.
* `TensorCat.IsDeEquivariantization ι S`: a braided `G`-crossed structure on the `A`-modules is
  the one of the de-equivariantization.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

universe v w u

open scoped MonObj in
/-- A monoidal structure `m` on the left modules over an algebra `A` in a braided category `D`,
with a lax monoidal structure `L` on the functor to `D` that forgets the action, is the tensor
product over `A` when:

* the unit object is `A` acting on itself, by an isomorphism of modules that carries the unit of
  `A` to the unit of `L`;
* `A` acts on `M ⊗_A N` through the first factor: the projection `M ⊗ N → M ⊗_A N` of `L`
  intertwines the action on `M` with the action on the tensor product;
* each projection `M ⊗ N → M ⊗_A N` is a coequalizer of the two maps `(M ⊗ A) ⊗ N ⇉ M ⊗ N`, the
  action of `A` on `M` from the right, through the inverse of the braiding `A ⊗ M → M ⊗ A`, and
  the action of `A` on `N`. -/
def IsTensorOver {D : Type u} [Category.{w} D] [MonoidalCategory D] [BraidedCategory D] (A : D)
    [MonObj A] (m : MonoidalCategory (Mod D A)) (L : (Mod.forget (D := D) A).LaxMonoidal) : Prop :=
  (∃ u : Mod.regular A ≅ 𝟙_ (Mod D A), L.ε = η[A] ≫ u.hom.hom) ∧
    (∀ M N : Mod D A,
      A ◁ L.μ M N ≫ γ[A, (M ⊗ N).X] = (α_ A M.X N.X).inv ≫ γ[A, M.X] ▷ N.X ≫ L.μ M N) ∧
    ∀ M N : Mod D A,
      ∃ w : ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ N.X ≫ L.μ M N =
          ((α_ M.X A N.X).hom ≫ M.X ◁ γ[A, N.X]) ≫ L.μ M N,
        Nonempty (IsColimit (Cofork.ofπ (L.μ M N) w))

variable {k : Type v} [Field k] {G : Type v} [Group G] [Finite G] {D : Type u} [Category.{w} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
  (ι : Rep.FinDim k G ⥤ D) [ι.Braided]

/-- The algebra `A` of functions on `G` in `D`: the image under a braided tensor functor `ι` of the
functions `G → k` with the pointwise product, on which `G` acts by left translation.

Convention: `ι` is any braided tensor functor, not asked to be fully faithful.

See more: dgno-braided-fusion-i p.53 -/
def deEquivAlgebra (_ : IsTensorFunctor k ι := by all_goals assumption) : Mon D :=
  ι.mapMon.obj (Rep.FinDim.regularAlgebraMon k G)

/-- The endomorphism of the algebra `A` given by right translation by `g`, the image of
`f ↦ (x ↦ f (x * g))`.

See more: dgno-braided-fusion-i p.53 -/
def deEquivTranslation (g : G) (hι : IsTensorFunctor k ι := by all_goals assumption) :
    deEquivAlgebra ι ⟶ deEquivAlgebra ι :=
  ι.mapMon.map (Rep.FinDim.regularAlgebraTranslation k G g)

/-- The functor by which `g` acts on the `A`-modules: a module keeps its object, and `A` acts on
it through right translation by `g⁻¹`. -/
def deEquivTranslationFunctor (g : G) (hι : IsTensorFunctor k ι := by all_goals assumption) :
    Mod D (deEquivAlgebra ι).X ⥤ Mod D (deEquivAlgebra ι).X :=
  Mod.comap (deEquivTranslation ι g⁻¹).hom

/-- The identity of the object of `M` is a morphism of modules from `M` translated by `h` and then
by `g` to `M` translated by `g * h`. -/
theorem isModHom_deEquivTranslationComp (hι : IsTensorFunctor k ι) (g h : G) :
    ∀ M : Mod D (deEquivAlgebra ι).X,
      IsModHom (deEquivAlgebra ι).X
        (M := ((deEquivTranslationFunctor ι g).obj ((deEquivTranslationFunctor ι h).obj M)).X)
        (N := ((deEquivTranslationFunctor ι (g * h)).obj M).X) (𝟙 M.X) :=
  Gauging.braidedViaCenter_eq ι ▸
    (Gauging.centralFunctorOfBraided ι).isModHom_translationComp g h

/-- The identity of the object of `M` is a morphism of modules from `M` translated by `g * h` to
`M` translated by `h` and then by `g`. -/
theorem isModHom_deEquivTranslationComp_inv (hι : IsTensorFunctor k ι) (g h : G) :
    ∀ M : Mod D (deEquivAlgebra ι).X,
      IsModHom (deEquivAlgebra ι).X (M := ((deEquivTranslationFunctor ι (g * h)).obj M).X)
        (N := ((deEquivTranslationFunctor ι g).obj ((deEquivTranslationFunctor ι h).obj M)).X)
        (𝟙 M.X) :=
  Gauging.braidedViaCenter_eq ι ▸
    (Gauging.centralFunctorOfBraided ι).isModHom_translationComp_inv g h

/-- Acting by `h` and then by `g` is acting by `g * h`: the isomorphism of functors whose
components are the identities of the underlying objects. -/
def deEquivTranslationComp (g h : G) (hι : IsTensorFunctor k ι := by all_goals assumption) :
    deEquivTranslationFunctor ι h ⋙ deEquivTranslationFunctor ι g ≅
      deEquivTranslationFunctor ι (g * h) :=
  NatIso.ofComponents
    (fun M =>
      { hom := Mod.Hom.mk' (𝟙 M.X) (isModHom_deEquivTranslationComp ι hι g h M).smul_hom
        inv := Mod.Hom.mk' (𝟙 M.X) (isModHom_deEquivTranslationComp_inv ι hι g h M).smul_hom
        hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
        inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    (fun _ => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The functors by which the elements of `G` act are equivalences. -/
theorem isEquivalence_deEquivTranslationFunctor (hι : IsTensorFunctor k ι) :
    ∀ g : G, (deEquivTranslationFunctor ι g).IsEquivalence := by
  refine Gauging.braidedViaCenter_eq ι ▸ ?_
  exact (Gauging.centralFunctorOfBraided ι).isEquivalence_translationFunctor

/-- The two ways from acting by `l`, `h` and `g` in turn to acting by `g * h * l` agree. -/
theorem deEquivTranslationComp_assoc (hι : IsTensorFunctor k ι) :
    ∀ (g h l : G) (M : Mod D (deEquivAlgebra ι).X),
      (deEquivTranslationComp ι g h).hom.app ((deEquivTranslationFunctor ι l).obj M) ≫
          (deEquivTranslationComp ι (g * h) l).hom.app M =
        (deEquivTranslationFunctor ι g).map ((deEquivTranslationComp ι h l).hom.app M) ≫
          (deEquivTranslationComp ι g (h * l)).hom.app M ≫
            eqToHom (congrArg (fun m => (deEquivTranslationFunctor ι m).obj M)
              (mul_assoc g h l).symm) := by
  refine Gauging.braidedViaCenter_eq ι ▸ ?_
  exact (Gauging.centralFunctorOfBraided ι).translationComp_assoc

/-- A monoidal structure `s` on the functor by which `g` acts lies over the identities of the
underlying objects: its unit comparison carries the unit of `L` to the unit of `L`, and its tensor
comparison carries the projection `M ⊗ N → M ⊗_A N` of the translated modules to the one of `M`
and `N`. -/
def IsTranslationMonoidal {hι : IsTensorFunctor k ι}
    (m : MonoidalCategory (Mod D (deEquivAlgebra ι).X))
    (L : (Mod.forget (D := D) (deEquivAlgebra ι).X).LaxMonoidal) (g : G)
    (s : (deEquivTranslationFunctor ι g).Monoidal) : Prop :=
  L.ε ≫ s.ε.hom = L.ε ∧
    ∀ M N : Mod D (deEquivAlgebra ι).X,
      L.μ ((deEquivTranslationFunctor ι g).obj M) ((deEquivTranslationFunctor ι g).obj N) ≫
        (s.μ M N).hom = L.μ M N

variable [IsIdempotentComplete D]

/-- The `A`-modules have a monoidal structure that is the tensor product over `A`, for which the
functors by which `G` acts are monoidal over the identities of the underlying objects, and the
isomorphisms between their composites are monoidal. -/
theorem exists_isTensorOver_isTranslationMonoidal (hι : IsTensorFunctor k ι) :
    ∃ (m : MonoidalCategory (Mod D (deEquivAlgebra ι).X))
      (L : (Mod.forget (D := D) (deEquivAlgebra ι).X).LaxMonoidal)
      (s : ∀ g : G, (deEquivTranslationFunctor ι g).Monoidal),
      IsTensorOver (deEquivAlgebra ι).X m L ∧ (∀ g, IsTranslationMonoidal ι m L g (s g)) ∧
        ∀ g h, NatTrans.IsMonoidal (deEquivTranslationComp ι g h).hom := by
  refine Gauging.braidedViaCenter_eq ι ▸ ?_
  exact (Gauging.centralFunctorOfBraided ι).exists_isRelativeTensor_isTranslationMonoidal

/-- The tensor product over `A` of left `A`-modules in an idempotent complete category `D`: `A`
acts on `M` from the right through the inverse of the braiding `A ⊗ M → M ⊗ A`, and `M ⊗_A N` is
the coequalizer of the two actions on `M ⊗ N`; the unit is `A`.

Convention: `D` is any idempotent complete braided linear category and `ι` any braided tensor functor.

See more: dgno-braided-fusion-i p.53 -/
@[instance_reducible]
def deEquivTensorCategory (hι : IsTensorFunctor k ι := by all_goals assumption) :
    MonoidalCategory (Mod D (deEquivAlgebra ι).X) :=
  Classical.choose (exists_isTensorOver_isTranslationMonoidal ι hι)

/-- The projections `M ⊗ N → M ⊗_A N`, as a lax monoidal structure on the functor to `D` that
forgets the action of `A`. -/
@[instance_reducible]
def deEquivProjection (hι : IsTensorFunctor k ι := by all_goals assumption) :
    @Functor.LaxMonoidal _ _ (deEquivTensorCategory ι) _ _ _
      (Mod.forget (D := D) (deEquivAlgebra ι).X) :=
  Classical.choose (Classical.choose_spec (exists_isTensorOver_isTranslationMonoidal ι hι))

/-- The monoidal structure of the functor by which `g` acts, over the identities of the underlying
objects. -/
@[instance_reducible]
def deEquivTranslationMonoidal (hι : IsTensorFunctor k ι) (g : G) :
    @Functor.Monoidal _ _ (deEquivTensorCategory ι) _ _ (deEquivTensorCategory ι)
      (deEquivTranslationFunctor ι g) :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec (exists_isTensorOver_isTranslationMonoidal ι hι))) g

/-- The chosen monoidal structure is the tensor product over `A`, and the functors by which `G`
acts are monoidal over the identities of the underlying objects. -/
theorem deEquivTensorCategory_spec (hι : IsTensorFunctor k ι) :
    letI := deEquivTensorCategory ι
    letI := deEquivTranslationMonoidal ι hι
    IsTensorOver (deEquivAlgebra ι).X (deEquivTensorCategory ι) (deEquivProjection ι) ∧
      (∀ g, IsTranslationMonoidal ι (deEquivTensorCategory ι) (deEquivProjection ι) g
        (deEquivTranslationMonoidal ι hι g)) ∧
      ∀ g h, NatTrans.IsMonoidal (deEquivTranslationComp ι g h).hom :=
  Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_isTensorOver_isTranslationMonoidal ι hι)))

/-- The action of `G` on the `A`-modules that comes from its action on `A`: `g` sends a module to
the same object with `A` acting through right translation by `g⁻¹`, and the isomorphism from
acting by `h` and then by `g` to acting by `g * h` is the identity on underlying objects.

Convention: `D` is any idempotent complete braided linear category and `ι` any braided tensor functor.

See more: dgno-braided-fusion-i p.53 -/
def deEquivAction (hι : IsTensorFunctor k ι := by all_goals assumption) :
    @GroupAction G _ (Mod D (deEquivAlgebra ι).X) _ (deEquivTensorCategory ι) :=
  letI := deEquivTensorCategory ι
  { F := fun g => deEquivTranslationFunctor ι g
    monoidal := deEquivTranslationMonoidal ι hι
    isEquivalence := isEquivalence_deEquivTranslationFunctor ι hι
    γ := fun g h => deEquivTranslationComp ι g h
    γ_monoidal := (deEquivTensorCategory_spec ι hι).2.2
    assoc := deEquivTranslationComp_assoc ι hι }

open scoped MonObj in
/-- The `A`-modules of degree `g` in the de-equivariantization of a braided category `D` along a
braided tensor functor `ι` from the representations of `G`, `A` being the image of the functions on
`G`: the modules `M` on which the double braiding `A ⊗ M → M ⊗ A → A ⊗ M` followed by the action is
the action precomposed with the automorphism of `A` coming from `f ↦ (x ↦ f (x * g⁻¹))`.

Convention: modules are left modules; a zero module has every degree.

See more: dgno-braided-fusion-i p.53 -/
def deEquivComponent {hι : IsTensorFunctor k ι} (g : G) :
    ObjectProperty (Mod D (deEquivAlgebra ι).X) :=
  fun M =>
    (β_ (deEquivAlgebra ι).X M.X).hom ≫ (β_ M.X (deEquivAlgebra ι).X).hom ≫
        γ[(deEquivAlgebra ι).X, M.X] =
      (deEquivTranslation ι g⁻¹).hom ▷ M.X ≫ γ[(deEquivAlgebra ι).X, M.X]

/-- A map of modules `c : M ⊗_A N → T_g N ⊗_A M` is induced by the braiding of `D` when the
projection `M ⊗ N → M ⊗_A N` followed by `c` is the braiding `M ⊗ N → N ⊗ M` followed by the
projection onto `T_g N ⊗_A M`; the translate `T_g N` has the underlying object of `N`. -/
def IsInducedBraiding {hι : IsTensorFunctor k ι} (g : G) (M N : Mod D (deEquivAlgebra ι).X)
    (c : letI := deEquivTensorCategory ι
      M ⊗ N ⟶ (deEquivTranslationFunctor ι g).obj N ⊗ M) : Prop :=
  letI := deEquivTensorCategory ι
  (deEquivProjection ι).μ M N ≫ c.hom =
    (β_ M.X N.X).hom ≫ (deEquivProjection ι).μ ((deEquivTranslationFunctor ι g).obj N) M

variable [MonoidalPreadditive D] [MonoidalLinear k D]

/-- A braided `G`-crossed structure `S` on the category of `A`-modules, with the tensor product
`⊗_A`, is that of the de-equivariantization of `D` along `ι`:

* `G` acts by translations of the action of `A`, and the isomorphisms of the action are the
  identities on underlying objects;
* the modules of degree `g` are those of `deEquivComponent ι g`;
* for `M` of degree `g` and any `N`, the projection `M ⊗ N → M ⊗_A N` followed by the crossed
  braiding is the braiding `M ⊗ N → N ⊗ M` of `D` followed by the projection onto
  `T_g N ⊗_A M`, the translate `T_g N` having the underlying object of `N`.

Convention: `D` is any idempotent complete braided linear category and `ι` any braided tensor functor; the source's case is a braided fusion category and a fully faithful braided tensor functor.

See more: dgno-braided-fusion-i p.53
See more: egno-tensor-categories p.272 -/
structure IsDeEquivariantization {hι : IsTensorFunctor k ι}
    (S : @BraidedGCrossed k _ G _ (Mod D (deEquivAlgebra ι).X) _ _ _
      (deEquivTensorCategory ι)) : Prop where
  /-- The group acts by translations. -/
  action_eq :
    letI := deEquivTensorCategory ι
    S.action = deEquivAction ι
  /-- The homogeneous modules are those of `deEquivComponent`. -/
  component_iff :
    letI := deEquivTensorCategory ι
    ∀ (g : G) (M : Mod D (deEquivAlgebra ι).X),
      S.grading.component g M ↔ deEquivComponent ι g M
  /-- The crossed braiding is induced by the braiding of `D`. -/
  braiding_eq :
    letI := deEquivTensorCategory ι
    ∀ (g : G) (M : Mod D (deEquivAlgebra ι).X)
      (hM : S.grading.component g M) (N : Mod D (deEquivAlgebra ι).X),
      IsInducedBraiding ι g M N
        ((S.braiding g M hM N).hom ≫
          eqToHom (congrArg (fun a => (a.F g).obj N) action_eq) ▷ M)

end TensorCat

end
