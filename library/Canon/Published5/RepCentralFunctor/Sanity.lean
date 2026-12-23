/-
Tests of the central functor from the representations of a group to an equivariantization.
-/
import Canon.CategoryTheory.Monoidal.Center.Lagrangian.Sanity
import Canon.Lemmas.Published5.RepCentralUnique
import Canon.Lemmas.Published5.SignTwist
import Canon.Lemmas.TensorCat.EquivariantFusion.Split
import Canon.Published5.RepCentralFunctor

/-!
# Tests of the central functor `V ↦ V ⊗ 𝟙`

* For every linear action of a group there is a central functor `V ↦ V ⊗ 𝟙`, and any two are
  isomorphic by a monoidal isomorphism that respects the vectors. One exists for the trivial action
  of the symmetric group of three letters on the rational vector spaces.
* The vectors of a representation are different morphisms.
* When `C` is braided, the half-braiding is the braiding of `C`.
* The central functor that is constant at the unit object is no such functor.
* For the group with two elements, acting trivially on its rational representations, the functor
  `V ↦ V ⊗ 𝟙` has other half-braidings: the part of `V` where `-1` acts as `-1` passes an object
  with the action of `-1` on it. This central functor is no such functor either.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal

universe w v u

section General

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- For every linear action of a group on a linear monoidal category with finite direct sums there
is a central functor `V ↦ V ⊗ 𝟙` from the representations to the equivariant objects. -/
theorem exists_isRepCentralFunctor [MonoidalLinear k C] [HasFiniteBiproducts C]
    (T : GroupAction G C) [∀ g, (T.F g).Additive] [∀ g, Functor.Linear k (T.F g)] :
    ∃ (Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T))
      (e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
        (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)),
      IsRepCentralFunctor Φ e :=
  ⟨repCentralFunctor T, _, isRepEmbeddingVia_repCentralFunctor T, whiskerRight_repCentralFunctor T⟩

variable {T : GroupAction G C} {Φ Φ' : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  {e' : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ'.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}

/-- The central functor `V ↦ V ⊗ 𝟙` is unique: between any two there is an isomorphism of monoidal
functors to the centre that respects the vectors. -/
theorem IsRepCentralFunctor.exists_iso (h : IsRepCentralFunctor Φ e)
    (h' : IsRepCentralFunctor Φ' e') :
    ∃ i : Φ.toFunctor ≅ Φ'.toFunctor, NatTrans.IsMonoidal i.hom ∧
      ∀ V x, e V x ≫ (i.hom.app V).f.1 = e' V x := by
  choose i hi using h.exists_iso_obj h'
  refine ⟨NatIso.ofComponents i fun {V W} f => Center.ext _ _ (Equivariant.hom_ext
    ((h.isRepEmbeddingVia.2.1 V _).1 (LinearMap.ext fun x => ?_))), ⟨?_, fun V W => ?_⟩, hi⟩
  · change e V x ≫ (Φ.toFunctor.map f).f.1 ≫ (i W).hom.f.1 =
      e V x ≫ (i V).hom.f.1 ≫ (Φ'.toFunctor.map f).f.1
    have h1 := h.isRepEmbeddingVia.1 V W f x
    have h2 := h'.isRepEmbeddingVia.1 V W f x
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (i W).hom.f.1) h1.symm).trans
      ((hi W _).trans (h2.trans ((congrArg (· ≫ (Φ'.toFunctor.map f).f.1) (hi V x).symm).trans
        (Category.assoc _ _ _)))))
  · refine Center.ext _ _ (Equivariant.hom_ext ?_)
    have h1 : e (𝟙_ (Rep.FinDim k G)) (1 : k) = (ε Φ.toFunctor).f.1 :=
      h.isRepEmbeddingVia.2.2.2.1.trans (Category.id_comp _)
    have h2 : e' (𝟙_ (Rep.FinDim k G)) (1 : k) = (ε Φ'.toFunctor).f.1 :=
      h'.isRepEmbeddingVia.2.2.2.1.trans (Category.id_comp _)
    exact (congrArg (· ≫ (i (𝟙_ _)).hom.f.1) h1.symm).trans
      ((hi (𝟙_ (Rep.FinDim k G)) (1 : k)).trans h2)
  · refine Center.ext _ _ (Equivariant.hom_ext (hom_ext_tensor h.isRepEmbeddingVia fun x y => ?_))
    have h1 : e (V ⊗ W) (x ⊗ₜ[k] y) =
        (λ_ (𝟙_ C)).inv ≫ (e V x ⊗ₘ e W y) ≫ (μ Φ.toFunctor V W).f.1 :=
      (h.isRepEmbeddingVia.2.2.2.2 V W x y).trans
        (congrArg (fun t => (λ_ (𝟙_ C)).inv ≫ (e V x ⊗ₘ e W y) ≫ t) (Category.id_comp _))
    have h2 : e' (V ⊗ W) (x ⊗ₜ[k] y) =
        (λ_ (𝟙_ C)).inv ≫ (e' V x ⊗ₘ e' W y) ≫ (μ Φ'.toFunctor V W).f.1 :=
      (h'.isRepEmbeddingVia.2.2.2.2 V W x y).trans
        (congrArg (fun t => (λ_ (𝟙_ C)).inv ≫ (e' V x ⊗ₘ e' W y) ≫ t) (Category.id_comp _))
    exact tensorHom_comp_of_iso (hi V x) (hi W y) (h1.symm ▸ h2 ▸ hi (V ⊗ W) (x ⊗ₜ[k] y))

omit [MonoidalPreadditive C] in
/-- The functor under the central functor is `V ↦ V ⊗ 𝟙` in the sense of the library. -/
theorem IsRepCentralFunctor.isRepEmbedding (h : IsRepCentralFunctor Φ e) :
    Equivariant.IsRepEmbedding (Φ.toFunctor ⋙ Center.forget (Equivariant T)) :=
  ⟨e, h.isRepEmbeddingVia⟩

omit [MonoidalPreadditive C] in
/-- Different vectors of a representation `V` are different morphisms from the unit object to
`V ⊗ 𝟙`, when the unit object is not zero. -/
theorem IsRepCentralFunctor.injective (h : IsRepCentralFunctor Φ e) (hC : ¬ IsZero (𝟙_ C))
    (V : Rep.FinDim k G) : Function.Injective (e V) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => (Module.forall_dual_apply_eq_zero_iff k x).1
    fun f => ?_
  obtain ⟨p, hp⟩ := (h.isRepEmbeddingVia.2.1 V (𝟙_ C)).2
    ((LinearMap.toSpanSingleton k (𝟙_ C ⟶ 𝟙_ C) (𝟙 _)).comp f)
  have h1 : e V x ≫ p = f x • 𝟙 (𝟙_ C) := LinearMap.congr_fun hp x
  rw [hx, zero_comp] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_right fun h2 => hC ((IsZero.iff_id_eq_zero _).2 h2)

/-- When `C` is braided, the half-braiding of `V ⊗ 𝟙` is the braiding of `C`. -/
theorem IsRepCentralFunctor.halfBraiding_eq_braiding [BraidedCategory C]
    (h : IsRepCentralFunctor Φ e) (V : Rep.FinDim k G) (Y : Equivariant T) :
    ((Φ.toFunctor.obj V).2.β Y).hom.1 =
      (β_ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj Y.obj).hom :=
  (isUnitMultiple h.isRepEmbeddingVia V).map_hom_ext (tensorRight Y.obj) fun x => by
    refine (h.whiskerRight_halfBraiding V x Y).trans ?_
    change _ = e V x ▷ Y.obj ≫ _
    rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left, Category.assoc]

omit [MonoidalPreadditive C] in
/-- The functor to the centre that is constant at the unit object is not the functor `V ↦ V ⊗ 𝟙`. -/
theorem not_isRepCentralFunctor_constUnit (hC : ¬ IsZero (𝟙_ C)) [∀ g, (T.F g).Additive] :
    ¬ ∃ e, IsRepCentralFunctor (k := k) (T := T)
      (CentralFunctorSanity.constUnit (Rep.FinDim k G) (Equivariant T)) e := by
  rintro ⟨e, h⟩
  have h1 := (h.isRepEmbeddingVia.2.1 ⟨Rep.of (1 : G →* Module.End k PUnit.{w + 1}),
    inferInstanceAs (Module.Finite k PUnit)⟩ (𝟙_ C)).1
    (a₁ := 𝟙 (𝟙_ C)) (a₂ := 0) (LinearMap.ext fun x => ?_)
  · exact hC ((IsZero.iff_id_eq_zero _).2 h1)
  · obtain rfl : x = 0 := rfl
    exact (map_zero _).trans (map_zero _).symm

end General

section Example

/-- There is a central functor `V ↦ V ⊗ 𝟙` for the trivial action of the symmetric group of three
letters on the rational vector spaces. -/
theorem exists_isRepCentralFunctor_trivial :
    ∃ (Φ : CentralFunctor (Rep.FinDim ℚ (Equiv.Perm (Fin 3)))
        (Equivariant (GroupAction.trivial (Equiv.Perm (Fin 3)) (ModuleCat.{0} ℚ))))
      (e : ∀ V : Rep.FinDim ℚ (Equiv.Perm (Fin 3)), V.obj.V →ₗ[ℚ] (𝟙_ (ModuleCat.{0} ℚ) ⟶
        ((Φ.toFunctor ⋙ Center.forget (Equivariant (GroupAction.trivial _ _))).obj V).obj)),
      IsRepCentralFunctor Φ e :=
  exists_isRepCentralFunctor _

/-- The half-braidings belong to the notion: there is a central functor over `V ↦ V ⊗ 𝟙` that has
others, for the trivial action of the group with two elements on its rational representations. -/
theorem exists_isRepEmbedding_not_isRepCentralFunctor :
    ∃ Φ : CentralFunctor (Rep.FinDim ℚ ℤˣ) (Equivariant (GroupAction.trivial ℤˣ
        (Equivariant (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))))),
      Equivariant.IsRepEmbedding (Φ.toFunctor ⋙ Center.forget _) ∧
        ¬ ∃ e, IsRepCentralFunctor Φ e := by
  have : HasFiniteBiproducts (Equivariant (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))) :=
    Equivariant.hasFiniteBiproducts
  let : BraidedCategory (Equivariant (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))) := trivialBraided
  obtain ⟨Φ, e, h⟩ := exists_isRepCentralFunctor (k := ℚ) (GroupAction.trivial ℤˣ
    (Equivariant (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))))
  refine ⟨innerTwist Φ h.isRepEmbeddingVia, ⟨e, isRepEmbeddingVia_innerTwist Φ _⟩, ?_⟩
  rintro ⟨e', h'⟩
  obtain ⟨Y, hY⟩ := exists_halfBraiding_innerTwist_ne Φ h.isRepEmbeddingVia
  exact hY (Equivariant.hom_ext ((h'.halfBraiding_eq_braiding rationalSign Y).trans
    (h.halfBraiding_eq_braiding rationalSign Y).symm))

end Example

end Published5

end
