/-
Tests for the embedding of representations into an equivariantization.
-/
import Canon.TensorCat.Gauging.RepEmbedding
import Canon.TensorCat.GroupAction.Examples
import Canon.Lemmas.TensorCat.Gauging.CorrespondenceExamples
import Canon.Lemmas.TensorCat.Gauging.RepEmbeddingExamples
import Canon.Lemmas.TensorCat.Gauging.RepFunctor
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Data.Rat.Init

/-!
# Tests for the embedding of representations

* Two embeddings have isomorphic values.
* When the endomorphisms of the unit are the scalars, an embedding is fully faithful: the
  equivariantization contains the representations.
* The condition on the unit map follows from the other conditions.
* In the equivariant vector spaces of the trivial action a representation embeds as its vector
  space with its action; this functor is an embedding.
* For a finite group of invertible order this functor is an equivalence, so the representations
  form a fusion category.
* The functor that forgets the action is monoidal and is not an embedding when some element of
  the group acts non-trivially on some representation.
* An embedding into these vector spaces carries the braiding of the representations to that of
  the spaces: its tensor structure is fixed on vectors.
* For every action by linear functors an embedding exists, in particular for conjugation on
  graded vector spaces, which moves the lines whose degree is not central.
* Into the equivariant graded vector spaces of the group with two elements no embedding is
  essentially surjective.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe w v u

namespace Equivariant

section Unique

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C}

/-- The values of two embeddings at one representation are isomorphic equivariant objects. -/
theorem IsRepEmbedding.nonempty_iso {F F' : Rep.FinDim k G ⥤ Equivariant T} [F.Monoidal]
    [F'.Monoidal] (hF : IsRepEmbedding F) (hF' : IsRepEmbedding F') (V : Rep.FinDim k G) :
    Nonempty (F.obj V ≅ F'.obj V) := by
  obtain ⟨e, _, hb, hq, _, _⟩ := hF
  obtain ⟨e', _, hb', hq', _, _⟩ := hF'
  obtain ⟨f, hf⟩ := (hb V _).2 (e' V)
  obtain ⟨f', hf'⟩ := (hb' V _).2 (e V)
  have h₁ : ∀ x, e V x ≫ f = e' V x := fun x => LinearMap.congr_fun hf x
  have h₂ : ∀ x, e' V x ≫ f' = e V x := fun x => LinearMap.congr_fun hf' x
  have i₁ : f ≫ f' = 𝟙 _ := (hb V _).1 (LinearMap.ext fun x => by
    change e V x ≫ f ≫ f' = e V x ≫ 𝟙 _
    rw [reassoc_of% h₁ x, h₂ x, Category.comp_id])
  have i₂ : f' ≫ f = 𝟙 _ := (hb' V _).1 (LinearMap.ext fun x => by
    change e' V x ≫ f' ≫ f = e' V x ≫ 𝟙 _
    rw [reassoc_of% h₂ x, h₁ x, Category.comp_id])
  refine ⟨isoMk ⟨f, f', i₁, i₂⟩ fun g => ?_⟩
  -- the translate of `F.obj V` is again a copy of `V ⊗ 𝟙`
  refine (cancel_epi ((F.obj V).u g).inv).1 ((hb V _).1 (LinearMap.ext fun x => ?_))
  have hx : e V x = ε (T.F g) ≫ (T.F g).map (e V (V.obj.ρ g⁻¹ x)) ≫ ((F.obj V).u g).hom := by
    rw [hq V g, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hx' : e' V x = ε (T.F g) ≫ (T.F g).map (e' V (V.obj.ρ g⁻¹ x)) ≫ ((F'.obj V).u g).hom := by
    rw [hq' V g, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  change e V x ≫ ((F.obj V).u g).inv ≫ (T.F g).map f ≫ ((F'.obj V).u g).hom =
    e V x ≫ ((F.obj V).u g).inv ≫ ((F.obj V).u g).hom ≫ f
  rw [Iso.inv_hom_id_assoc, h₁ x]
  conv_lhs => rw [hx]
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, h₁, ← hx']

/-- A morphism out of the value of an embedding is determined by the vectors of the
representation. -/
theorem IsRepEmbedding.hom_ext {F : Rep.FinDim k G ⥤ Equivariant T} [F.Monoidal]
    (hF : IsRepEmbedding F) (V : Rep.FinDim k G) :
    ∃ e : V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj),
      ∀ (X : C) (f f' : (F.obj V).obj ⟶ X), (∀ x, e x ≫ f = e x ≫ f') → f = f' := by
  obtain ⟨e, _, hb, _⟩ := hF
  exact ⟨e V, fun X f f' h => (hb V X).1 (LinearMap.ext h)⟩

/-- When the unit has scalar endomorphisms, as in a fusion category, an embedding is fully
faithful: the equivariantization contains the representations. -/
theorem IsRepEmbedding.full_and_faithful {F : Rep.FinDim k G ⥤ Equivariant T} [F.Monoidal]
    (hF : IsRepEmbedding F) (h1 : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    F.Full ∧ F.Faithful := by
  obtain ⟨e, hn, hb, hq, -, -⟩ := hF
  -- the functionals on a representation give morphisms to the unit
  have hdual : ∀ (U : Rep.FinDim k G) (l : U.obj.V →ₗ[k] k), ∃ h : (F.obj U).obj ⟶ 𝟙_ C,
      ∀ x, e U x ≫ h = l x • 𝟙 (𝟙_ C) := fun U l =>
    let ⟨h, hh⟩ := (hb U (𝟙_ C)).2 ((LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ C))).comp l)
    ⟨h, fun x => LinearMap.congr_fun hh x⟩
  have halg : ∀ c : k, algebraMap k (End (𝟙_ C)) c = c • 𝟙 (𝟙_ C) := fun c =>
    Algebra.algebraMap_eq_smul_one c
  have hbij : ∀ U : Rep.FinDim k G, Function.Bijective (e U) := by
    intro U
    have : Module.Finite k U.obj.V := U.property
    refine ⟨(injective_iff_map_eq_zero (e U)).2 fun x hx => ?_, fun p => ?_⟩
    · refine (Module.forall_dual_apply_eq_zero_iff k x).1 fun l => h1.1 ?_
      obtain ⟨h, hh⟩ := hdual U l
      rw [halg, map_zero, ← hh, hx, Limits.zero_comp]
    · let b := Module.Free.chooseBasis k U.obj.V
      choose h hh using fun i => hdual U (b.coord i)
      have hid : ∑ i, h i ≫ e U (b i) = 𝟙 (F.obj U).obj := (hb U _).1 (LinearMap.ext fun x => by
        change e U x ≫ ∑ i, h i ≫ e U (b i) = e U x ≫ 𝟙 _
        rw [Preadditive.comp_sum, Category.comp_id]
        simp only [← Category.assoc, hh, Linear.smul_comp, Category.id_comp, ← map_smul,
          ← map_sum, Module.Basis.coord_apply, b.sum_repr])
      choose c hc using fun i => h1.2 (p ≫ h i)
      refine ⟨∑ i, c i • b i, ?_⟩
      rw [map_sum, ← Category.comp_id p, ← hid, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← Category.assoc, ← hc i, halg, Linear.smul_comp, Category.id_comp]
  refine ⟨⟨fun {V W} φ => ?_⟩, ⟨fun {V W f f'} h => ?_⟩⟩
  · choose l hl using fun x => (hbij W).2 (e V x ≫ φ.1)
    let L : V.obj.V →ₗ[k] W.obj.V :=
      { toFun := l
        map_add' := fun x y => (hbij W).1 (by
          rw [map_add, hl, hl, hl, map_add, Preadditive.add_comp])
        map_smul' := fun a x => (hbij W).1 (by
          rw [RingHom.id_apply, map_smul, hl, hl, map_smul, Linear.smul_comp]) }
    refine ⟨ObjectProperty.homMk (Rep.ofHom ⟨L, fun g => LinearMap.ext fun x => (hbij W).1 ?_⟩),
      Equivariant.hom_ext ((hb V _).1 (LinearMap.ext fun x => ?_))⟩
    · change e W (l (V.obj.ρ g x)) = e W (W.obj.ρ g (l x))
      rw [hl, ← hq V g x, ← hq W g (l x), hl, Functor.map_comp_assoc, Category.assoc,
        Category.assoc, φ.2 g]
    · exact ((hn V W _ x).symm.trans (hl x))
  · refine ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun x => (hbij W).1 ?_)))
    exact (hn V W f x).trans ((congrArg (e V x ≫ ·) (congrArg Subtype.val h)).trans
      (hn V W f' x).symm)

/-- An embedding is linear on morphisms. -/
theorem IsRepEmbedding.map_linear {F : Rep.FinDim k G ⥤ Equivariant T} [F.Monoidal]
    (hF : IsRepEmbedding F) {V W : Rep.FinDim k G} (c : k) (f g : V ⟶ W) :
    (F.map (c • f + g)).1 = c • (F.map f).1 + (F.map g).1 := by
  obtain ⟨e, hn, hb, -⟩ := hF
  refine (hb V _).1 (LinearMap.ext fun x => ?_)
  change e V x ≫ (F.map (c • f + g)).1 = e V x ≫ (c • (F.map f).1 + (F.map g).1)
  rw [Preadditive.comp_add, Linear.comp_smul, ← hn, ← hn, ← hn, ← map_smul, ← map_add]
  rfl

/-- The condition on the unit map follows from the other ones: leaving it out changes nothing. -/
theorem isRepEmbeddingVia_of_tensor {F : Rep.FinDim k G ⥤ Equivariant T} [F.Monoidal]
    {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)}
    (hn : ∀ (V V' : Rep.FinDim k G) (f : V ⟶ V') (x : V.obj.V),
      e V' (f.hom.hom x) = e V x ≫ (F.map f).1)
    (hb : ∀ (V : Rep.FinDim k G) (X : C), Function.Bijective
      fun h : (F.obj V).obj ⟶ X => (Linear.rightComp k (𝟙_ C) h).comp (e V))
    (hq : ∀ (V : Rep.FinDim k G) (g : G) (x : V.obj.V),
      ε (T.F g) ≫ (T.F g).map (e V x) ≫ ((F.obj V).u g).hom = e V (V.obj.ρ g x))
    (ht : ∀ (V V' : Rep.FinDim k G) (x : V.obj.V) (x' : V'.obj.V),
      e (V ⊗ V') (x ⊗ₜ[k] x') = (λ_ (𝟙_ C)).inv ≫ (e V x ⊗ₘ e V' x') ≫ (μ F V V').1) :
    IsRepEmbeddingVia F e := by
  refine ⟨hn, hb, hq, ?_, ht⟩
  let u : 𝟙_ C ⟶ (F.obj (𝟙_ _)).obj := e (𝟙_ (Rep.FinDim k G)) (1 : k)
  let i : 𝟙_ C ⟶ (F.obj (𝟙_ _)).obj := (ε F).1
  let j : (F.obj (𝟙_ _)).obj ⟶ 𝟙_ C := (Functor.OplaxMonoidal.η F).1
  have hji : j ≫ i = 𝟙 _ := congrArg Subtype.val (Functor.Monoidal.η_ε F)
  -- the unit law of `F` shows that `u ≫ j` fixes `u`
  have h1 : (λ_ (F.obj (𝟙_ _)).obj).hom =
      i ▷ (F.obj (𝟙_ _)).obj ≫ (μ F (𝟙_ _) (𝟙_ _)).1 ≫ (F.map (λ_ (𝟙_ _)).hom).1 :=
    congrArg Subtype.val (left_unitality F (𝟙_ _))
  have h2 : u ▷ (F.obj (𝟙_ _)).obj =
      (u ≫ j) ▷ (F.obj (𝟙_ _)).obj ≫ i ▷ (F.obj (𝟙_ _)).obj := by
    rw [← comp_whiskerRight, Category.assoc, hji, Category.comp_id]
  have h3 : u = ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u) ≫ (μ F (𝟙_ _) (𝟙_ _)).1) ≫
      (F.map (λ_ (𝟙_ _)).hom).1 := by
    rw [← ht, ← hn]
    exact congrArg (e (𝟙_ _)) (one_smul k (1 : k)).symm
  rw [tensorHom_def', h2] at h3
  simp only [Category.assoc] at h3
  rw [← h1, whisker_exchange_assoc, leftUnitor_naturality, unitors_equal,
    rightUnitor_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc] at h3
  -- and `u` has a retraction
  obtain ⟨r, hr⟩ := (hb (𝟙_ _) (𝟙_ C)).2 (LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ C)))
  have hur : u ≫ r = 𝟙 (𝟙_ C) := (LinearMap.congr_fun hr (1 : k)).trans (one_smul k _)
  have h4 : u ≫ j = 𝟙 (𝟙_ C) := by
    have h := congrArg (· ≫ r) h3
    simpa only [Category.assoc, hur, Category.comp_id] using h.symm
  have h5 := congrArg (· ≫ i) h4
  simpa only [Category.assoc, hji, Category.comp_id, Category.id_comp] using h5

end Unique

section Example

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- The functor sending a representation to its space with its action is an embedding. -/
theorem isRepEmbedding_vectFunctor : IsRepEmbedding (vectFunctor k G) := by
  refine ⟨vectVectors k G, ?_, ?_, ?_, ?_, ?_⟩
  · intro V V' f x
    refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (1 : k) • f.hom.hom x = f.hom.hom ((1 : k) • x)
    rw [one_smul, one_smul]
  · intro V X
    constructor
    · intro f f' h
      refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      have := congrArg (fun t => t.hom.hom (1 : k)) (LinearMap.congr_fun h x)
      change f.hom.hom ((1 : k) • x) = f'.hom.hom ((1 : k) • x) at this
      rwa [one_smul] at this
    · intro l
      refine ⟨FGModuleCat.ofHom
        { toFun := fun x => (l x).hom.hom (1 : k)
          map_add' := fun x y => by rw [map_add]; rfl
          map_smul' := fun a x => by rw [map_smul]; rfl }, LinearMap.ext fun x => ?_⟩
      refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change (l ((1 : k) • x)).hom.hom (1 : k) = (l x).hom.hom (1 : k)
      rw [one_smul]
  · intro V g x
    refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change V.obj.ρ g ((1 : k) • x) = (1 : k) • V.obj.ρ g x
    rw [one_smul, one_smul]
  · refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (1 : k) • (1 : k) = (1 : k)
    rw [one_smul]
  · intro V V' x x'
    refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (1 : k) • (x ⊗ₜ[k] x') = ((1 : k) • x) ⊗ₜ[k] ((1 : k) • x')
    rw [one_smul, one_smul, one_smul]

/-- An embedding into the equivariant vector spaces of the trivial action does not forget a
non-trivial action: the functor that forgets it is no embedding. -/
theorem not_isRepEmbedding_forgetFunctor (V : Rep.FinDim k G) (g : G) (x : V.obj.V)
    (hx : V.obj.ρ g x ≠ x) : ¬ IsRepEmbedding (forgetFunctor k G) := by
  rintro ⟨e, _, hb, hq, _, _⟩
  have h1 : e V (V.obj.ρ g x) = e V x := by
    rw [← hq V g x]
    change 𝟙 _ ≫ e V x ≫ 𝟙 _ = e V x
    simp
  -- a linear functional separating the two vectors
  obtain ⟨l, hl⟩ : ∃ l : V.obj.V →ₗ[k] k, l (V.obj.ρ g x - x) ≠ 0 :=
    Module.Projective.exists_dual_ne_zero k (sub_ne_zero.2 hx)
  let m : V.obj.V →ₗ[k] (𝟙_ (FGModuleCat k) ⟶ 𝟙_ (FGModuleCat k)) :=
    (LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ (FGModuleCat k)))).comp l
  obtain ⟨f, hf⟩ := (hb V (𝟙_ (FGModuleCat k))).2 m
  have h2 : ∀ y, e V y ≫ f = l y • 𝟙 _ := fun y => LinearMap.congr_fun hf y
  have h3 := h2 (V.obj.ρ g x)
  rw [h1, h2] at h3
  refine hl ?_
  have h4 := congrArg (fun t => t.hom.hom (1 : k)) h3
  change l x • (1 : k) = l (V.obj.ρ g x) • (1 : k) at h4
  rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h4
  rw [map_sub, h4, sub_self]

/-- The sign representation of the units of the rationals separates the two functors: the
forgetful one is no embedding. -/
theorem not_isRepEmbedding_forgetFunctor_rat :
    ¬ IsRepEmbedding (forgetFunctor ℚ ℚˣ) := by
  let ρ : Representation ℚ ℚˣ ℚ :=
    (Algebra.lmul ℚ ℚ).toMonoidHom.comp (Units.coeHom ℚ)
  refine not_isRepEmbedding_forgetFunctor ℚ ℚˣ ⟨Rep.of ρ, Module.Finite.self ℚ⟩ (-1) 1 ?_
  change ((-1 : ℚˣ) : ℚ) * (1 : ℚ) ≠ 1
  norm_num

/-- For the vector spaces with the trivial action the embedding is all of the equivariantization,
and for a finite group of invertible order the representations form a fusion category. -/
theorem vectFunctor_isEquivalence_and_isFusion [Finite G] [NeZero (Nat.card G : k)] :
    (vectFunctor k G).IsEquivalence ∧ IsFusion k (Rep.FinDim k G) :=
  ⟨vectFunctor_isEquivalence k G, isFusion_repFinDim k G⟩

/-- An embedding into the equivariant vector spaces of the trivial action respects the braidings:
the tensor structure is fixed on vectors. -/
theorem IsRepEmbedding.respects_braiding
    {F : Rep.FinDim k G ⥤ Equivariant (GroupAction.trivial G (FGModuleCat k))} [F.Monoidal]
    (hF : IsRepEmbedding F) (V W : Rep.FinDim k G) :
    (μ F V W).1 ≫ (F.map (β_ V W).hom).1 =
      (β_ (F.obj V).obj (F.obj W).obj).hom ≫ (μ F W V).1 := by
  obtain ⟨e, hn, hb, -, -, ht⟩ := hF
  -- every vector of a value is the vector of a vector of the representation
  have hsurj : ∀ (U : Rep.FinDim k G) (y : (F.obj U).obj), ∃ x, (e U x).hom.hom (1 : k) = y := by
    intro U y
    have : Module.Finite k U.obj.V := U.property
    obtain ⟨f, hf⟩ := (hb U (FGModuleCat.of k U.obj.V)).2
      { toFun := fun x => FGModuleCat.ofHom (LinearMap.toSpanSingleton k U.obj.V x)
        map_add' := fun x x' => FGModuleCat.hom_ext (LinearMap.ext_ring (by
          change (1 : k) • (x + x') = (1 : k) • x + (1 : k) • x'
          rw [smul_add]))
        map_smul' := fun c x => FGModuleCat.hom_ext (LinearMap.ext_ring (by
          change (1 : k) • c • x = c • (1 : k) • x
          rw [one_smul, one_smul])) }
    have hfx : ∀ x, f.hom.hom ((e U x).hom.hom (1 : k)) = x := fun x =>
      (congrArg (fun t => t.hom.hom (1 : k)) (LinearMap.congr_fun hf x)).trans (one_smul k x)
    let f' : FGModuleCat.of k U.obj.V ⟶ (F.obj U).obj := FGModuleCat.ofHom
      { toFun := fun x => (e U x).hom.hom (1 : k)
        map_add' := fun x x' => by rw [map_add]; rfl
        map_smul' := fun c x => by rw [map_smul]; rfl }
    have hid : f ≫ f' = 𝟙 _ := (hb U _).1 (LinearMap.ext fun x => FGModuleCat.hom_ext
      (LinearMap.ext_ring (congrArg (fun z => (e U z).hom.hom (1 : k)) (hfx x))))
    exact ⟨f.hom.hom y, congrArg (fun t => t.hom.hom y) hid⟩
  -- the tensor structure on two vectors
  have hμ : ∀ (U U' : Rep.FinDim k G) (x : U.obj.V) (x' : U'.obj.V),
      (μ F U U').1.hom.hom ((e U x).hom.hom (1 : k) ⊗ₜ[k] (e U' x').hom.hom (1 : k)) =
        (e (U ⊗ U') (x ⊗ₜ[k] x')).hom.hom (1 : k) := fun U U' x x' => by
    rw [ht U U' x x']
    rfl
  refine FGModuleCat.hom_ext (TensorProduct.ext' fun y z => ?_)
  obtain ⟨x, rfl⟩ := hsurj V y
  obtain ⟨x', rfl⟩ := hsurj W z
  change (F.map (β_ V W).hom).1.hom.hom ((μ F V W).1.hom.hom _) = (μ F W V).1.hom.hom _
  rw [hμ V W x x']
  refine Eq.trans ?_ (hμ W V x' x).symm
  exact (congrArg (fun t => t.hom.hom (1 : k)) (hn _ _ (β_ V W).hom (x ⊗ₜ[k] x'))).symm

end Example

section General

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [Limits.HasFiniteBiproducts C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

open Gauging Limits Functor.OplaxMonoidal in
/-- For every action by linear functors on a category with finite biproducts the functor
`V ↦ V ⊗ 𝟙` is an embedding. -/
theorem isRepEmbedding_repFunctor (T : GroupAction G C) [∀ g, (T.F g).Additive]
    [∀ g, Functor.Linear k (T.F g)] :
    letI := repFunctorMonoidal (k := k) T
    IsRepEmbedding (repFunctor (k := k) T) := by
  let := repFunctorMonoidal (k := k) T
  refine ⟨fun V => repVec C V, fun V V' f x => (repVec_comp_repMap f x).symm, fun V X => ?_,
    fun V g x => ?_, ?_, fun V V' x x' => ?_⟩
  · exact ⟨fun h h' e => (isUnitMultiple_repVec V).hom_ext fun x => LinearMap.congr_fun e x,
      fun L => ⟨(isUnitMultiple_repVec V).desc L,
        LinearMap.ext fun x => (isUnitMultiple_repVec V).fac L x⟩⟩
  · calc ε (T.F g) ≫ (T.F g).map (repVec C V x) ≫ (repU T V g).hom
        = ε (T.F g) ≫ η (T.F g) ≫ repVec C V (V.obj.ρ g x) := by rw [map_repVec_comp_repU]
      _ = repVec C V (V.obj.ρ g x) := by rw [Functor.Monoidal.ε_η_assoc]
  · change repVec C (𝟙_ (Rep.FinDim k G)) (1 : k) = (repεIso (C := C) (k := k) (G := G)).hom
    rw [← smul_comp_repεIso (C := C) (1 : k), one_smul, Category.id_comp]
  · exact (repVec_tensor_comp_repμIso V V' x x').symm

end General

section Conjugation

open VecG groupCohomology

/-- Conjugation moves a line whose degree is not central, and the equivariantization of graded
vector spaces by conjugation has an embedding. -/
theorem exists_isRepEmbedding_conjugation (k G : Type) [Field k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] {a c : G} (hac : a * c * a⁻¹ ≠ c) :
    (conjObj a (single k (1 : mulCocycles₃ G kˣ) c)).deg PUnit.unit ≠ c ∧
    ∃ (F : Rep.FinDim k G ⥤ Equivariant (BraidedGCrossedFusion.vecGObj k G).crossed.action)
      (_ : F.Monoidal), IsRepEmbedding F := by
  let S := (BraidedGCrossedFusion.vecGObj k G).crossed
  have : Limits.HasFiniteBiproducts (BraidedGCrossedFusion.vecGObj k G).carrier :=
    inferInstanceAs (Limits.HasFiniteBiproducts (VecG k (1 : mulCocycles₃ G kˣ)))
  have : MonoidalPreadditive (BraidedGCrossedFusion.vecGObj k G).carrier :=
    inferInstanceAs (MonoidalPreadditive (VecG k (1 : mulCocycles₃ G kˣ)))
  have : MonoidalLinear k (BraidedGCrossedFusion.vecGObj k G).carrier :=
    inferInstanceAs (MonoidalLinear k (VecG k (1 : mulCocycles₃ G kˣ)))
  exact ⟨hac, _, _, isRepEmbedding_repFunctor S.action⟩

/-- In the graded vector spaces of the group with two elements the line of non-trivial degree is
no multiple of the unit object, so an embedding is not essentially surjective. -/
theorem IsRepEmbedding.not_essSurj_vecG
    {F : Rep.FinDim ℚ ℤˣ ⥤ Equivariant (BraidedGCrossedFusion.vecGObj ℚ ℤˣ).crossed.action}
    [F.Monoidal] (hF : IsRepEmbedding F) : ¬ F.EssSurj := fun h => by
  obtain ⟨V, ⟨i⟩⟩ := h.mem_essImage (Gauging.lineWith (-1) 1)
  obtain ⟨e, -, hb, -⟩ := hF
  have hi : i.hom.1 = 0 := (hb V _).1 (LinearMap.ext fun x => by
    change e V x ≫ i.hom.1 = e V x ≫ 0
    rw [Limits.comp_zero]
    exact single_hom_eq_zero (show (1 : ℤˣ) ≠ -1 by decide) _)
  exact id_single_ne_zero (-1 : ℤˣ) ((congrArg Subtype.val i.inv_hom_id).symm.trans
    ((congrArg (i.inv.1 ≫ ·) hi).trans Limits.comp_zero))

end Conjugation

end Equivariant

end TensorCat
