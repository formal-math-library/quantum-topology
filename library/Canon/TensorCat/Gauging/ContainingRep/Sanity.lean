/-
Tests for the bicategory of braided fusion categories containing the representations of a group.
-/
import Canon.TensorCat.Gauging.ContainingRep
import Canon.Lemmas.TensorCat.Gauging.RepVectFunctor
import Canon.Lemmas.TensorCat.Gauging.CorrespondenceExamples
import Canon.Lemmas.TensorCat.Gauging.RepFunctor
import Canon.Lemmas.TensorCat.Gauging.RepCentral
import Canon.Lemmas.TensorCat.Gauging.RepRestriction
import Canon.Lemmas.TensorCat.Gauging.SuperRepBraiding
import Canon.Lemmas.TensorCat.Gauging.TwistedRepEmbedding
import Canon.Lemmas.TensorCat.Gauging.Correspondence.Equivariantization
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.DrinfeldCenter.EmbeddingClass
import Canon.TensorCat.DrinfeldCenter.Embedding
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for braided fusion categories containing representations

* For a finite group of order invertible in the field the representations themselves, with the
  identity functor, are an object.
* Composition, whiskering, associators and unitors are those of functors.
* The embedding is bijective on morphisms, the isomorphism of embeddings is the canonical one at
  the unit, and 2-cells are determined on the embedded representations.
* A central element `z` gives a monoidal natural automorphism of the identity functor. It is a
  2-cell of the identity exactly when it acts trivially on every representation; it is one from
  the identity functor with the embedding isomorphism changed by `z` to the identity, whereas the
  identity transformation is one only if `z` acts trivially.
* When the embedding reaches every object, every endomorphism is isomorphic to the identity.
* A functor sending the sign representation to the unit object is no 1-cell.
* The sign representation is not sent to the unit object, and the representations of the group
  with two elements contain those of the trivial group with two different 2-cells of the identity.
* The representations of the group with two elements are properly contained in those of the
  group of two commuting involutions.
* In the source's setting every braided fusion category with a fully faithful braided tensor
  functor from the representations is an object; over the complex numbers those of the
  permutations of three letters are properly contained in a larger one.
* The representations of a group with a non-trivial character do not embed in vector spaces.
* The isomorphism of embeddings of a 1-cell is no non-trivial multiple of the canonical one at
  the unit.
* The isomorphism of embeddings respects tensor products and is no other multiple there.
* A 1-cell keeps trivial self-braidings trivial, so the identity functor underlies none from the
  representations of the group with two elements to the super vector spaces.
* A 2-cell kills no tensor-invertible object; in particular not the character of the second of
  two commuting involutions.
* The embedded representations need not centralise the category: in the equivariantization of
  the graded vector spaces of the group with two elements they do not.
* The equivariantization of every braided `G`-crossed fusion category contains the representations.
* Composed with the functor to the Drinfeld centre the embedding is fully faithful and lifts
  itself, so the category is one over the representations, as for a central functor.
* The embedded representations are bosons: two embedded sign representations commute, and the
  endomorphisms of the two unit objects are identified as algebras over the field.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory
open Gauging (signRep isEmpty_signRep_iso_unit)
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace BraidedFusionContainingRep

variable {k : Type u} [Field k] {G : Type u} [Group G]

section Values

variable {X Y Z : BraidedFusionContainingRep.{u, v, w} k G}

/-- A 1-cell composite has the composite functor, its isomorphism of embeddings being the
composite of the two. -/
theorem comp_values (F : X ⟶ Y) (F' : Y ⟶ Z) :
    (F ≫ F').functor = F.functor ⋙ F'.functor ∧
      ∀ V, (F ≫ F').compIso.hom.app V =
        F'.functor.map (F.compIso.hom.app V) ≫ F'.compIso.hom.app V :=
  ⟨rfl, fun _ => rfl⟩

/-- The identity 1-cell is the identity functor, with the identity isomorphism of embeddings. -/
theorem id_values : (𝟙 X : X ⟶ X).functor = 𝟭 _ ∧
    ∀ V, (𝟙 X : X ⟶ X).compIso.hom.app V = 𝟙 (X.embedding.obj V) :=
  ⟨rfl, fun _ => rfl⟩

/-- Whiskering is whiskering of natural transformations. -/
theorem whisker_values {F₁ F₂ : X ⟶ Y} (τ : F₁ ⟶ F₂) {F₁' F₂' : Y ⟶ Z} (τ' : F₁' ⟶ F₂')
    (A : X.carrier) :
    (Bicategory.whiskerRight τ F₁').app.app A = F₁'.functor.map (τ.app.app A) ∧
      (Bicategory.whiskerLeft F₁ τ').app.app A = τ'.app.app (F₁.functor.obj A) :=
  ⟨rfl, rfl⟩

/-- The associator and the unitors have identity components. -/
theorem coherence_values {W : BraidedFusionContainingRep.{u, v, w} k G} (F : X ⟶ Y)
    (F' : Y ⟶ Z) (F'' : Z ⟶ W) (A : X.carrier) :
    (Bicategory.associator F F' F'').hom.app.app A = 𝟙 _ ∧
      (Bicategory.leftUnitor F).hom.app.app A = 𝟙 _ ∧
        (Bicategory.rightUnitor F).hom.app.app A = 𝟙 _ :=
  ⟨rfl, rfl, rfl⟩

/-- Two embedded representations that are isomorphic in the category are isomorphic. -/
theorem nonempty_iso_of_embedding (V W : Rep.FinDim k G)
    (i : X.embedding.obj V ≅ X.embedding.obj W) : Nonempty (V ≅ W) :=
  have := X.embedding_full
  have := X.embedding_faithful
  ⟨X.embedding.preimageIso i⟩

/-- A transformation between 1-cells is a monoidal natural transformation which is the given
isomorphism on the embedded representations. -/
theorem exists_hom₂_iff {F F' : X ⟶ Y} (τ : F.functor ⟶ F'.functor) [NatTrans.IsMonoidal τ] :
    (∃ σ : F ⟶ F', σ.app = τ) ↔
      ∀ V, τ.app (X.embedding.obj V) = F.compIso.hom.app V ≫ F'.compIso.inv.app V := by
  constructor
  · rintro ⟨σ, rfl⟩ V
    rw [← σ.comm V, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  · intro h
    exact ⟨⟨τ, inferInstance, fun V => by rw [h, Category.assoc, Iso.inv_hom_id_app,
      Category.comp_id]⟩, rfl⟩

/-- The embedding is linear over the field, and it kills no morphism. -/
theorem embedding_linear_injective {V W : Rep.FinDim k G} (a : k) (f : V ⟶ W) :
    X.embedding.map (a • f) = a • X.embedding.map f ∧
      (X.embedding.map f = 0 → f = 0) := by
  refine ⟨X.embedding_isTensorFunctor.map_smul a f, fun h => ?_⟩
  have := X.embedding_isTensorFunctor.additive
  have := X.embedding_isTensorFunctor.faithful
  exact X.embedding.map_injective (h.trans (X.embedding.map_zero V W).symm)

/-- A 1-cell is linear over the field and preserves finite limits and colimits. -/
theorem hom_linear_exact (F : X ⟶ Y) {A B : X.carrier} (a : k) (f : A ⟶ B) :
    F.functor.map (a • f) = a • F.functor.map f ∧
      Limits.PreservesFiniteLimits F.functor ∧ Limits.PreservesFiniteColimits F.functor :=
  ⟨F.isTensorFunctor.map_smul a f, F.isTensorFunctor.preservesFiniteLimits,
    F.isTensorFunctor.preservesFiniteColimits⟩

/-- The embedding and the 1-cells respect the braidings. -/
theorem braided_values (F : X ⟶ Y) (V W : Rep.FinDim k G) :
    μ X.embedding V W ≫ X.embedding.map (β_ V W).hom =
        (β_ (X.embedding.obj V) (X.embedding.obj W)).hom ≫ μ X.embedding W V ∧
      μ F.functor (X.embedding.obj V) (X.embedding.obj W) ≫
          F.functor.map (β_ (X.embedding.obj V) (X.embedding.obj W)).hom =
        (β_ (F.functor.obj (X.embedding.obj V)) (F.functor.obj (X.embedding.obj W))).hom ≫
          μ F.functor (X.embedding.obj W) (X.embedding.obj V) :=
  ⟨Functor.LaxBraided.braided V W, Functor.LaxBraided.braided _ _⟩

/-- The embedding is bijective on morphisms. -/
theorem embedding_bijective (X : BraidedFusionContainingRep.{u, v, w} k G)
    (V W : Rep.FinDim k G) :
    Function.Bijective (X.embedding.map : (V ⟶ W) → (X.embedding.obj V ⟶ X.embedding.obj W)) :=
  ⟨fun _ _ h => X.embedding_faithful.map_injective h, X.embedding_full.map_surjective⟩

/-- The isomorphism of embeddings of a 1-cell is the canonical one at the unit object. -/
theorem compIso_unit {X Y : BraidedFusionContainingRep.{u, v, w} k G} (F : Hom X Y) :
    ε F.functor ≫ F.functor.map (ε X.embedding) ≫ F.compIso.hom.app (𝟙_ (Rep.FinDim k G)) =
      ε Y.embedding := by
  have := F.compIso_monoidal
  have h := NatTrans.IsMonoidal.unit (τ := F.compIso.hom)
  simpa [Functor.LaxMonoidal.comp_ε] using h

/-- When the embedding reaches every object up to isomorphism, two 1-cells have at most one
2-cell between them: a 2-cell is determined on the embedded representations. -/
theorem subsingleton_hom₂_of_essSurj {X Y : BraidedFusionContainingRep.{u, v, w} k G}
    (h : X.embedding.EssSurj) (F F' : X ⟶ Y) : Subsingleton (F ⟶ F') :=
  ⟨fun τ τ' => hom₂_ext (NatTrans.ext (funext fun A => by
    rw [← cancel_epi (F.functor.map (X.embedding.objObjPreimageIso A).hom), τ.app.naturality,
      τ'.app.naturality]
    exact congrArg (· ≫ F'.functor.map (X.embedding.objObjPreimageIso A).hom)
      ((((@exists_hom₂_iff _ _ _ _ X Y F F' τ.app τ.isMonoidal).1 ⟨τ, rfl⟩ _)).trans
        ((@exists_hom₂_iff _ _ _ _ X Y F F' τ'.app τ'.isMonoidal).1 ⟨τ', rfl⟩ _).symm)))⟩

/-- A 2-cell is monoidal: it is compatible with the tensor maps and with the units. -/
theorem hom₂_app_tensor {F F' : X ⟶ Y} (σ : F ⟶ F') (A B : X.carrier) :
    μ F.functor A B ≫ σ.app.app (A ⊗ B) = (σ.app.app A ⊗ₘ σ.app.app B) ≫ μ F'.functor A B ∧
      ε F.functor ≫ σ.app.app (𝟙_ X.carrier) = ε F'.functor :=
  ⟨σ.isMonoidal.tensor A B, σ.isMonoidal.unit⟩

/-- The isomorphism of embeddings of a 1-cell carries the tensor maps of the first embedding,
followed by those of the functor, to the tensor maps of the second embedding. -/
theorem compIso_tensor (F : X ⟶ Y) (V W : Rep.FinDim k G) :
    μ F.functor (X.embedding.obj V) (X.embedding.obj W) ≫
        F.functor.map (μ X.embedding V W) ≫ F.compIso.hom.app (V ⊗ W) =
      (F.compIso.hom.app V ⊗ₘ F.compIso.hom.app W) ≫ μ Y.embedding V W := by
  have := F.compIso_monoidal
  have h := NatTrans.IsMonoidal.tensor (τ := F.compIso.hom) V W
  simpa [Functor.LaxMonoidal.comp_μ] using h

/-- The isomorphism of embeddings at a non-zero tensor product is the product of those at the
factors and no other multiple of it: scaling one isotypic part by `c` with `c ^ 2 ≠ 1` is not
allowed, although it respects the unit. -/
theorem compIso_tensor_ne_smul (F : X ⟶ Y) (V W : Rep.FinDim k G) (hVW : 𝟙 (V ⊗ W) ≠ 0)
    (c : k) (hc : c ≠ 1) :
    μ F.functor (X.embedding.obj V) (X.embedding.obj W) ≫
        F.functor.map (μ X.embedding V W) ≫ F.compIso.hom.app (V ⊗ W) ≠
      c • ((F.compIso.hom.app V ⊗ₘ F.compIso.hom.app W) ≫ μ Y.embedding V W) := fun h => by
  rw [compIso_tensor F V W] at h
  set a := (F.compIso.hom.app V ⊗ₘ F.compIso.hom.app W) ≫ μ Y.embedding V W with ha
  have h₀ : (c - 1) • a = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  have h₁ : a = 0 := (smul_eq_zero.1 h₀).resolve_left (sub_ne_zero.2 hc)
  have : IsIso a := by rw [ha]; infer_instance
  have h₂ : 𝟙 (Y.embedding.obj (V ⊗ W)) = 0 := by
    exact (IsIso.inv_hom_id a).symm.trans ((congrArg (inv a ≫ ·) h₁).trans Limits.comp_zero)
  exact hVW ((embedding_linear_injective (X := Y) (1 : k) (𝟙 (V ⊗ W))).2
    (by rw [CategoryTheory.Functor.map_id]; exact h₂))

/-- The category of an object is semisimple. -/
theorem carrier_isSemisimpleObject (A : X.carrier) : IsSemisimpleObject A :=
  IsSemisimple.isSemisimpleObject (C := X.carrier) A

/-- The isomorphism of embeddings of a 1-cell is no multiple by `c ≠ 1` of the canonical one at
the unit object, so twice the canonical one is not allowed. -/
theorem compIso_unit_ne_smul (F : X ⟶ Y) (c : k) (hc : c ≠ 1) :
    ε F.functor ≫ F.functor.map (ε X.embedding) ≫ F.compIso.hom.app (𝟙_ (Rep.FinDim k G)) ≠
      c • ε Y.embedding := fun h => hc <| IsFusion.unit_end.1 <| by
  rw [compIso_unit F] at h
  have h' := congrArg (· ≫ η Y.embedding) h
  simp only [Functor.Monoidal.ε_η, Linear.smul_comp] at h'
  change c • 𝟙 (𝟙_ Y.carrier) = (1 : k) • 𝟙 (𝟙_ Y.carrier)
  rw [one_smul]
  exact h'.symm

/-- When the embedding reaches every object up to isomorphism, every 1-cell of the object to
itself has a 2-cell to the identity: the representations contained in themselves have no other
endomorphism than the identity, up to isomorphism. -/
theorem nonempty_hom₂_id_of_essSurj {X : BraidedFusionContainingRep.{u, v, w} k G}
    (h : X.embedding.EssSurj) (F : X ⟶ X) : Nonempty (F ⟶ 𝟙 X) := by
  have := X.embedding_full
  have := X.embedding_faithful
  let i (A : X.carrier) : X.embedding.obj (X.embedding.objPreimage A) ≅ A :=
    X.embedding.objObjPreimageIso A
  let τ : F.functor ⟶ 𝟭 X.carrier :=
    { app A := F.functor.map (i A).inv ≫ F.compIso.hom.app (X.embedding.objPreimage A) ≫ (i A).hom
      naturality A B f := by
        have hn := F.compIso.hom.naturality (X.embedding.preimage ((i A).hom ≫ f ≫ (i B).inv))
        simp only [Functor.comp_map, Functor.map_preimage] at hn
        change F.functor.map f ≫ F.functor.map (i B).inv ≫
            F.compIso.hom.app _ ≫ (i B).hom =
          (F.functor.map (i A).inv ≫ F.compIso.hom.app _ ≫ (i A).hom) ≫ f
        have e : F.functor.map f ≫ F.functor.map (i B).inv =
            F.functor.map (i A).inv ≫ F.functor.map ((i A).hom ≫ f ≫ (i B).inv) := by
          simp [← Functor.map_comp]
        rw [reassoc_of% e, reassoc_of% hn]
        simp }
  have hτ (V : Rep.FinDim k G) : τ.app (X.embedding.obj V) = F.compIso.hom.app V := by
    have hn := F.compIso.hom.naturality (X.embedding.preimage (i (X.embedding.obj V)).hom)
    simp only [Functor.comp_map, Functor.map_preimage] at hn
    change F.functor.map (i (X.embedding.obj V)).inv ≫ F.compIso.hom.app _ ≫
      (i (X.embedding.obj V)).hom = _
    rw [← hn, ← Functor.map_comp_assoc, Iso.inv_hom_id]
    simp
  have hmon : NatTrans.IsMonoidal τ :=
    { unit := by
        have hn : F.functor.map (ε X.embedding) ≫ τ.app (X.embedding.obj (𝟙_ _)) =
            τ.app (𝟙_ X.carrier) ≫ ε X.embedding := τ.naturality (ε X.embedding)
        rw [hτ] at hn
        rw [← cancel_mono (ε X.embedding), Category.assoc, ← hn, compIso_unit F]
        simp
      tensor := fun A B => by
        let V := X.embedding.objPreimage A
        let W := X.embedding.objPreimage B
        have key : μ F.functor (X.embedding.obj V) (X.embedding.obj W) ≫
            τ.app (X.embedding.obj V ⊗ X.embedding.obj W) =
              τ.app (X.embedding.obj V) ⊗ₘ τ.app (X.embedding.obj W) := by
          have hn : F.functor.map (μ X.embedding V W) ≫ τ.app (X.embedding.obj (V ⊗ W)) =
              τ.app (X.embedding.obj V ⊗ X.embedding.obj W) ≫ μ X.embedding V W :=
            τ.naturality (μ X.embedding V W)
          rw [hτ] at hn
          rw [← cancel_mono (μ X.embedding V W), Category.assoc, ← hn, compIso_tensor F V W,
            hτ, hτ]
        have hA : F.functor.map (i A).hom ≫ τ.app A = τ.app (X.embedding.obj V) ≫ (i A).hom :=
          τ.naturality (i A).hom
        have hB : F.functor.map (i B).hom ≫ τ.app B = τ.app (X.embedding.obj W) ≫ (i B).hom :=
          τ.naturality (i B).hom
        have hAB : F.functor.map ((i A).hom ⊗ₘ (i B).hom) ≫ τ.app (A ⊗ B) =
            τ.app (X.embedding.obj V ⊗ X.embedding.obj W) ≫ ((i A).hom ⊗ₘ (i B).hom) :=
          τ.naturality ((i A).hom ⊗ₘ (i B).hom)
        rw [← cancel_epi (F.functor.map (i A).hom ⊗ₘ F.functor.map (i B).hom),
          μ_natural_assoc, hAB, reassoc_of% key]
        simp [hA, hB] }
  exact ⟨⟨τ, hmon, fun V => by rw [hτ]; exact Category.comp_id _⟩⟩

/-- A 1-cell is braided: it sends an object whose self-braiding is trivial to another one. -/
theorem hom_trivial_selfBraiding (F : X ⟶ Y) {A : X.carrier} (h : (β_ A A).hom = 𝟙 _) :
    (β_ (F.functor.obj A) (F.functor.obj A)).hom = 𝟙 _ :=
  Gauging.braiding_eq_id_of_braided F.functor (Iso.refl _) h

/-- A 2-cell kills no object with a tensor inverse. -/
theorem hom₂_app_ne_zero {F F' : X ⟶ Y} (σ : F ⟶ F') {A B : X.carrier} (i : A ⊗ B ≅ 𝟙_ _) :
    σ.app.app A ≠ 0 := by
  intro h0
  have := σ.isMonoidal
  have ht := NatTrans.IsMonoidal.tensor (τ := σ.app) A B
  rw [h0, MonoidalCategory.tensorHom_def, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
    Limits.zero_comp] at ht
  have hAB : σ.app.app (A ⊗ B) = 0 := by
    rw [← cancel_epi (μ F.functor A B), ht, Limits.comp_zero]
  have h1 : σ.app.app (𝟙_ X.carrier) = 0 := by
    rw [← cancel_epi (F.functor.map i.hom), σ.app.naturality, hAB, Limits.zero_comp,
      Limits.comp_zero]
  have h2 := NatTrans.IsMonoidal.unit (τ := σ.app)
  rw [h1, Limits.comp_zero] at h2
  have h3 : (𝟙 (𝟙_ Y.carrier) : _ ⟶ _) = 0 := by
    rw [← Functor.Monoidal.ε_η (F := F'.functor), ← h2, Limits.zero_comp]
  refine one_ne_zero (α := k) ((IsFusion.unit_end (k := k) (C := Y.carrier)).1 ?_)
  rw [map_one, map_zero]
  exact h3

/-- The embedding identifies the endomorphisms of the two unit objects as algebras over the
field: the scalar `c` goes to the scalar `c`, not to a Galois conjugate. -/
theorem embedding_unit_scalar (X : BraidedFusionContainingRep.{u, v, w} k G) (c : k) :
    ε X.embedding ≫ X.embedding.map (c • 𝟙 (𝟙_ (Rep.FinDim k G))) ≫ η X.embedding =
      algebraMap k (End (𝟙_ X.carrier)) c := by
  rw [X.embedding_isTensorFunctor.map_smul, X.embedding.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Functor.Monoidal.ε_η, Algebra.algebraMap_eq_smul_one]
  rfl

/-- The embedding followed by the functor to the Drinfeld centre is fully faithful, and forgetting
the half-braidings gives the embedding back: it is a central functor, through which the category
lies over the representations. -/
theorem embedding_ofBraided_fullyFaithful (X : BraidedFusionContainingRep.{u, v, w} k G) :
    (X.embedding ⋙ DrinfeldCenter.ofBraided X.carrier).Full ∧
      (X.embedding ⋙ DrinfeldCenter.ofBraided X.carrier).Faithful ∧
        Nonempty ((X.embedding ⋙ DrinfeldCenter.ofBraided X.carrier) ⋙
          DrinfeldCenter.forget X.carrier ≅ X.embedding) := by
  have := X.embedding_full
  have := X.embedding_faithful
  have := DrinfeldCenter.full_ofBraided (C := X.carrier)
  have := DrinfeldCenter.faithful_ofBraided (C := X.carrier)
  exact ⟨inferInstance, inferInstance, ⟨Functor.associator _ _ _ ≪≫ Iso.refl _⟩⟩

end Values

section Central

variable (z : G) (hz : ∀ g : G, g * z = z * g)

variable [Finite G] [NeZero (Nat.card G : k)]

/-- The automorphism by a central element is a 2-cell of the identity 1-cell only when the
element acts trivially on every representation. -/
theorem exists_central_hom₂_iff :
    (∃ σ : 𝟙 (repSelf k G) ⟶ 𝟙 (repSelf k G), σ.app = (centralIso z hz).hom) ↔
      ∀ (V : Rep.FinDim k G) (x : V.obj.V), V.obj.ρ z x = x := by
  have := centralIso_isMonoidal (k := k) z hz
  refine (@exists_hom₂_iff _ _ _ _ (repSelf k G) (repSelf k G) (𝟙 _) (𝟙 _)
    (centralIso z hz).hom this).trans ?_
  constructor
  · intro h V x
    have h' := congrArg (fun f => f.hom.hom x) (h V)
    exact h'
  · intro h V
    exact ObjectProperty.hom_ext _ (Rep.hom_ext (by
      ext x
      exact h V x))

/-- The identity functor with the isomorphism of embeddings given by a central element. -/
noncomputable def twistedId : repSelf k G ⟶ repSelf k G where
  functor := 𝟭 _
  isTensorFunctor := IsTensorFunctor.id k _
  compIso := centralIso z hz
  compIso_monoidal := centralIso_isMonoidal z hz

/-- The twisted identity is a different 1-cell: the identity transformation relates it to the
identity 1-cell only when the element acts trivially. -/
theorem not_exists_id_hom₂_twistedId (V : Rep.FinDim k G) (x : V.obj.V)
    (hx : V.obj.ρ z x ≠ x) :
    ¬ ∃ σ : twistedId z hz ⟶ 𝟙 (repSelf k G), σ.app = 𝟙 _ := by
  rintro ⟨σ, hσ⟩
  have h := σ.comm V
  rw [hσ] at h
  exact hx (congrArg (fun f => f.hom.hom x) h).symm

end Central

/-- Vector spaces contain the representations of no group with a character other than `1`:
two characters with isomorphic images are equal. -/
theorem not_full_faithful_monoidal_to_vect (χ : Rep.FinDim k G)
    (hχ : Module.finrank k χ.obj.V = 1) (g : G) (x : χ.obj.V) (hg : χ.obj.ρ g x ≠ x) :
    ¬ ∃ (E : Rep.FinDim k G ⥤ FGModuleCat k) (_ : E.Monoidal), E.Full ∧ E.Faithful := by
  rintro ⟨E, _, hfull, hfaith⟩
  have : Module.Finite k χ.obj.V := χ.property
  -- the endomorphisms of the character commute, so those of its image do
  have hcomm : ∀ a b : χ ⟶ χ, a ≫ b = b ≫ a := fun a b => by
    obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 hχ
    obtain ⟨c, hc⟩ := hv (a.hom.hom v)
    obtain ⟨d, hd⟩ := hv (b.hom.hom v)
    refine ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun y => ?_))
    obtain ⟨e, he⟩ := hv y
    change b.hom.hom (a.hom.hom y) = a.hom.hom (b.hom.hom y)
    simp only [← he, map_smul, ← hc, ← hd, smul_smul, mul_right_comm e c d]
  have hcommE : ∀ a b : E.obj χ ⟶ E.obj χ, a ≫ b = b ≫ a := fun a b => by
    obtain ⟨a, rfl⟩ := E.map_surjective a
    obtain ⟨b, rfl⟩ := E.map_surjective b
    rw [← E.map_comp, ← E.map_comp, hcomm]
  -- a space with commuting endomorphisms has dimension at most one
  have hle : Module.finrank k (E.obj χ) ≤ 1 := by
    by_contra hlt
    let B := Module.finBasis k (E.obj χ)
    let i : Fin (Module.finrank k (E.obj χ)) := ⟨0, by omega⟩
    let j : Fin (Module.finrank k (E.obj χ)) := ⟨1, by omega⟩
    have h := hcommE (FGModuleCat.ofHom ((LinearMap.toSpanSingleton k _ (B i)).comp (B.coord i)))
      (FGModuleCat.ofHom ((LinearMap.toSpanSingleton k _ (B j)).comp (B.coord i)))
    have h' := congrArg (fun f => B.coord j (f.hom.hom (B i))) h
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    change B.coord j (B.coord i (B.coord i (B i) • B i) • B j) =
      B.coord j (B.coord i (B.coord i (B i) • B j) • B i) at h'
    simp [hij] at h'
  -- and a non-zero one exactly one
  have hpos : 0 < Module.finrank k (E.obj χ) := by
    by_contra h0
    have : Subsingleton (E.obj χ) := (Module.finrank_zero_iff (R := k)).1 (by omega)
    obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.1 hχ
    have h := E.map_injective (X := χ) (Y := χ) (a₁ := 𝟙 χ)
      (a₂ := ObjectProperty.homMk (Rep.ofHom 0))
      (FGModuleCat.hom_ext (LinearMap.ext fun y => Subsingleton.elim _ _))
    exact hv (congrArg (fun f => f.hom.hom v) h)
  have h1 : Module.finrank k (E.obj χ) = Module.finrank k (𝟙_ (FGModuleCat k) : FGModuleCat k) := by
    rw [show Module.finrank k (𝟙_ (FGModuleCat k) : FGModuleCat k) = 1 from Module.finrank_self k]
    omega
  let i := E.preimageIso ((LinearEquiv.ofFinrankEq _ _ h1).toFGModuleCatIso ≪≫
    Functor.Monoidal.εIso E)
  refine hg ?_
  have h2 := i.hom.hom.hom.isIntertwining' g
  have h3 : i.hom.hom.hom (χ.obj.ρ g x) = i.hom.hom.hom x := LinearMap.congr_fun h2 x
  have h4 : ∀ y, i.inv.hom.hom (i.hom.hom.hom y) = y := fun y =>
    congrArg (fun f => f.hom.hom y) i.hom_inv_id
  rw [← h4 (χ.obj.ρ g x), h3, h4]

/-- Rational vector spaces contain the representations of the group with two elements by no
monoidal functor: none is fully faithful. -/
theorem not_full_faithful_monoidal_ratVect :
    ¬ ∃ (E : Rep.FinDim ℚ ℤˣ ⥤ FGModuleCat ℚ) (_ : E.Monoidal), E.Full ∧ E.Faithful :=
  not_full_faithful_monoidal_to_vect signRep (Module.finrank_self ℚ) (-1) (1 : ℚ) (by
    change (((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ) ≠ (1 : ℚ)
    norm_num)

/-- The twisted identity by the non-trivial element of the group with two elements is a functor
of objects containing the representations to which the identity transformation gives no
2-cell. -/
theorem not_exists_id_hom₂_twistedId_rat :
    ¬ ∃ σ : twistedId (k := ℚ) (-1 : ℤˣ) (fun g => mul_comm g _) ⟶ 𝟙 (repSelf ℚ ℤˣ),
      σ.app = 𝟙 _ :=
  not_exists_id_hom₂_twistedId _ _ signRep (1 : ℚ) (by
    change (((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ) ≠ (1 : ℚ)
    norm_num)

/-- A contained sign representation is not isomorphic to the unit object. -/
theorem isEmpty_embedding_signRep_iso_unit (X : BraidedFusionContainingRep.{0, 0, 1} ℚ ℤˣ) :
    IsEmpty (X.embedding.obj signRep ≅ 𝟙_ X.carrier) := ⟨fun i =>
  have := X.embedding_full
  have := X.embedding_faithful
  isEmpty_signRep_iso_unit.false
    (X.embedding.preimageIso (i ≪≫ Functor.Monoidal.εIso X.embedding))⟩

/-- No category containing the representations of the group with two elements has a fully
faithful monoidal functor to vector spaces. -/
theorem not_exists_fullyFaithful_to_vect (X : BraidedFusionContainingRep.{0, 0, 1} ℚ ℤˣ) :
    ¬ ∃ (E : X.carrier ⥤ FGModuleCat ℚ) (_ : E.Monoidal), E.Full ∧ E.Faithful := by
  rintro ⟨E, _, hfull, hfaith⟩
  have := X.embedding_full
  have := X.embedding_faithful
  exact not_full_faithful_monoidal_ratVect
    ⟨X.embedding ⋙ E, inferInstance, inferInstance, inferInstance⟩

/-- Two embedded sign representations commute: the contained subcategory is Tannakian, so it has
no fermion, and super vector spaces contain the representations of the group with two elements
by no functor that keeps the sign representation odd. -/
theorem selfBraiding_embedding_signRep (X : BraidedFusionContainingRep.{0, 0, 1} ℚ ℤˣ) :
    (β_ (X.embedding.obj signRep) (X.embedding.obj signRep)).hom = 𝟙 _ :=
  Gauging.braiding_eq_id_of_braided X.embedding (Iso.refl _) Gauging.braiding_signRep

/-- A functor that sends the sign representation to the unit is no 1-cell of the representations
containing themselves. -/
theorem not_exists_hom_signRep_to_unit :
    ¬ ∃ F : repSelf ℚ ℤˣ ⟶ repSelf ℚ ℤˣ, Nonempty (F.functor.obj signRep ≅ 𝟙_ _) := by
  rintro ⟨F, ⟨i⟩⟩
  exact isEmpty_signRep_iso_unit.false ((F.compIso.app signRep).symm ≪≫ i)

/-- The representations of the trivial group in those of the group with two elements. -/
noncomputable def trivialInSign : BraidedFusionContainingRep.{0, 0, 1} ℚ PUnit where
  carrier := Rep.FinDim ℚ ℤˣ
  isFusion := Equivariant.isFusion_repFinDim ℚ ℤˣ
  embedding := Gauging.restriction (1 : ℤˣ →* PUnit)
  embedding_isTensorFunctor := Gauging.isTensorFunctor_restriction _
  embedding_full := Gauging.full_restriction _ fun _ => ⟨1, rfl⟩
  embedding_faithful := Gauging.faithful_restriction _

/-- The non-trivial element of the group with two elements is a 2-cell of the identity of the
representations containing those of the trivial group, and it is not the identity. -/
theorem exists_two_hom₂ :
    ∃ (X : BraidedFusionContainingRep.{0, 0, 1} ℚ PUnit) (σ σ' : 𝟙 X ⟶ 𝟙 X), σ ≠ σ' := by
  refine ⟨trivialInSign, ⟨(centralIso (k := ℚ) (-1 : ℤˣ) fun g => mul_comm g _).hom,
    centralIso_isMonoidal _ _, fun V => ?_⟩, 𝟙 _, fun h => ?_⟩
  · refine ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun x => ?_))
    exact LinearMap.congr_fun V.obj.ρ.map_one x
  · have h' := congrArg (fun t : 𝟙 trivialInSign ⟶ 𝟙 trivialInSign =>
      (t.app.app signRep).hom.hom (1 : ℚ)) h
    change (((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ) = 1 at h'
    norm_num at h'

/-- The central element gives a 2-cell from the twisted identity to the identity 1-cell. -/
theorem exists_hom₂_twistedId_rat :
    ∃ σ : twistedId (k := ℚ) (-1 : ℤˣ) (fun g => mul_comm g _) ⟶ 𝟙 (repSelf ℚ ℤˣ),
      σ.app = (centralIso (-1 : ℤˣ) fun g => mul_comm g _).hom :=
  ⟨⟨(centralIso (-1 : ℤˣ) fun g => mul_comm g _).hom, centralIso_isMonoidal _ _,
    fun _ => Category.comp_id _⟩, rfl⟩

/-- The representations of the group with two elements braided as super vector spaces, containing
those of the trivial group. -/
noncomputable def trivialInSuper : BraidedFusionContainingRep.{0, 0, 1} ℚ PUnit where
  carrier := Rep.FinDim ℚ ℤˣ
  braiding := Gauging.superBraided
  isFusion := Equivariant.isFusion_repFinDim ℚ ℤˣ
  embedding := Gauging.restriction (1 : ℤˣ →* PUnit)
  embeddingBraided := Gauging.restrictionSuperBraided
  embedding_isTensorFunctor := Gauging.isTensorFunctor_restriction _
  embedding_full := Gauging.full_restriction _ fun _ => ⟨1, rfl⟩
  embedding_faithful := Gauging.faithful_restriction _

/-- A non-example: the identity functor is monoidal and commutes with the two embeddings, but
two sign representations commute in one category and anticommute in the other, so no 1-cell has
it as functor, even up to isomorphism. -/
theorem not_exists_hom_iso_id :
    ¬ ∃ F : trivialInSign ⟶ trivialInSuper, Nonempty (F.functor ≅ 𝟭 (Rep.FinDim ℚ ℤˣ)) := by
  rintro ⟨F, ⟨e⟩⟩
  have h := @Gauging.braiding_eq_id_of_braided _ _ _ _ _ _ trivialInSign.braiding
    trivialInSuper.braiding F.functor F.braided signRep signRep (e.app signRep)
    Gauging.braiding_signRep
  have h' : (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) = -((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) :=
    (congrArg (fun f => f.hom.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) h).symm.trans
      Gauging.superBraiding_signRep
  have h'' := congrArg (TensorProduct.lid ℚ ℚ) h'
  rw [map_neg] at h''
  norm_num at h''

open Equivariant.Twisted in
/-- The tensor square of a line with signs is trivial. -/
noncomputable def signLineSq (χ : ℤˣ × ℤˣ →* ℤˣ) :
    signLine χ ⊗ signLine χ ≅ 𝟙_ (Rep.FinDim ℚ (ℤˣ × ℤˣ)) :=
  ObjectProperty.isoMk _ (Rep.mkIso (Representation.Equiv.mk (TensorProduct.lid ℚ ℚ) fun g =>
    TensorProduct.ext' fun (x y : ℚ) => by
      change (((χ g : ℤ) : ℚ) • x) • (((χ g : ℤ) : ℚ) • y) = x • y
      rcases Int.units_eq_one_or (χ g) with h | h <;> simp [h]))

/-- A non-example: the projection to the invariants of the second involution is no 2-cell of the
identity, as such a 2-cell does not kill that character. -/
theorem hom₂_app_snd_ne_zero (σ : 𝟙 signInKlein ⟶ 𝟙 signInKlein) :
    σ.app.app (Equivariant.Twisted.signLine (MonoidHom.snd ℤˣ ℤˣ)) ≠ 0 :=
  hom₂_app_ne_zero σ
    (signLineSq (MonoidHom.snd ℤˣ ℤˣ))

section
open VecG groupCohomology

/-- The equivariantization of the graded vector spaces of the group with two elements, with the
embedding of the representations. -/
noncomputable def gradedEquivariant : BraidedFusionContainingRep.{0, 0, 1} ℚ ℤˣ :=
  let X := BraidedGCrossedFusion.vecGObj ℚ ℤˣ
  haveI : Limits.HasFiniteBiproducts X.carrier := IsLocallyFinite.hasFiniteBiproducts ℚ X.carrier
  haveI : MonoidalPreadditive X.carrier := IsMultitensor.monoidalPreadditiveB ℚ
  haveI : MonoidalLinear ℚ X.carrier := IsMultitensor.monoidalLinear
  { carrier := Equivariant X.crossed.action
    braiding := X.crossed.equivariantBraidedCategory
    isFusion := Equivariant.isFusion ℚ X.crossed.action
    embedding := Gauging.repFunctor (k := ℚ) X.crossed.action
    embeddingBraided := repFunctorBraided X.crossed
    embedding_isTensorFunctor := isTensorFunctor_repFunctor X.crossed
    embedding_full :=
      (Gauging.repFunctor_fullyFaithful (k := ℚ) X.crossed.action IsFusion.unit_end).1
    embedding_faithful :=
      (Gauging.repFunctor_fullyFaithful (k := ℚ) X.crossed.action IsFusion.unit_end).2 }

open Gauging in
/-- The embedded representations need not centralise the category: in the equivariant graded
vector spaces of the group with two elements the sign representation has a non-trivial double
braiding with a line of the non-trivial degree. -/
theorem exists_monodromy_embedding_ne_id :
    ∃ A : gradedEquivariant.carrier,
      (β_ A (gradedEquivariant.embedding.obj signRep)).hom ≫
        (β_ (gradedEquivariant.embedding.obj signRep) A).hom ≠ 𝟙 _ := by
  let X := BraidedGCrossedFusion.vecGObj ℚ ℤˣ
  have : Limits.HasFiniteBiproducts X.carrier := IsLocallyFinite.hasFiniteBiproducts ℚ X.carrier
  have : MonoidalPreadditive X.carrier := IsMultitensor.monoidalPreadditiveB ℚ
  have : MonoidalLinear ℚ X.carrier := IsMultitensor.monoidalLinear
  let L := lineWith 1 signCharRat
  have hL : IsEquivariantVec X.crossed.action L (fun g => signRep.obj.ρ g)
      (unitVec ℚ X.carrier) := fun g (a : ℚ) => by
    apply VecG.hom_ext
    intro i j
    change mat ((conjMap g (a • 𝟙 (𝟙_ X.carrier))) ≫ (L.u g).hom) i j =
      mat (η (X.crossed.action.F g) ≫ ((((g : ℤ) : ℚ) • a) • 𝟙 (𝟙_ X.carrier))) i j
    erw [VecG.mat_comp_apply, VecG.mat_comp_apply, Fintype.sum_unique (ι := PUnit),
      Fintype.sum_unique (ι := PUnit)]
    cases i
    cases j
    change a * 1 * ((g : ℤ) : ℚ) = ((1 : ℚˣ)⁻¹ : ℚˣ) * ((((g : ℤ) : ℚ) • a) * 1)
    simp [mul_comm]
  let B := (repFunctor (k := ℚ) X.crossed.action).obj signRep
  let i : B ≅ L :=
    Equivariant.isoMk ((isUnitMultiple_repVec signRep).compare
        (isUnitMultiple_unitVec (k := ℚ) (C := X.carrier)))
      ((isEquivariantVec_repVec X.crossed.action signRep).isHom hL (isUnitMultiple_repVec signRep)
        _ LinearMap.id (fun x => (isUnitMultiple_repVec signRep).fac _ x) fun _ _ => rfl)
  refine ⟨lineWith (-1) 1, fun h => monodromy_lineWith_ne_one
    X.crossed.equivariantBraidedCategory ?_ ?_⟩
  · exact fun X' Y' g W hW j => X.crossed.whiskerRight_comp_equivariantBraiding X' Y' hW j
  · let _ := X.crossed.equivariantBraidedCategory
    have h : (β_ (lineWith (-1) 1) B).hom ≫ (β_ B (lineWith (-1) 1)).hom = 𝟙 _ := h
    have : Epi (𝟙 (lineWith (-1) 1) ⊗ₘ i.hom) :=
      inferInstanceAs (Epi (Iso.refl (lineWith (-1) 1) ⊗ᵢ i).hom)
    rw [← cancel_epi (𝟙 (lineWith (-1) 1) ⊗ₘ i.hom), BraidedCategory.braiding_naturality_assoc,
      BraidedCategory.braiding_naturality]
    erw [reassoc_of% h, Category.comp_id]

end

open Equivariant.Twisted in
/-- The containment is proper: the character of the second factor is no embedded
representation. -/
theorem not_essSurj_signInKlein : ¬ signInKlein.embedding.EssSurj := fun h => by
  obtain ⟨V, ⟨i⟩⟩ := h.mem_essImage (signLine (MonoidHom.snd ℤˣ ℤˣ))
  let x := i.inv.hom.hom (1 : ℚ)
  have hx : i.hom.hom.hom x = (1 : ℚ) := congrArg (fun f => f.hom.hom (1 : ℚ)) i.inv_hom_id
  have h1 := LinearMap.congr_fun (i.hom.hom.hom.isIntertwining' (1, -1)) x
  change i.hom.hom.hom (V.obj.ρ 1 x) = (((-1 : ℤˣ) : ℤ) : ℚ) • i.hom.hom.hom x at h1
  rw [map_one] at h1
  change i.hom.hom.hom x = _ at h1
  rw [hx] at h1
  change (1 : ℚ) = (-1 : ℚ) • (1 : ℚ) at h1
  norm_num at h1

/-- In the setting of the source, `G` finite and `k` algebraically closed of characteristic zero,
every braided fusion category with a fully faithful braided tensor functor from the
representations is an object, with that functor as embedding. -/
theorem exists_obj_of_embedding {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] (ι : Rep.FinDim k G ⥤ C) [ι.Braided]
    (hι : IsTensorFunctor k ι) [ι.Full] [ι.Faithful] :
    ∃ X : BraidedFusionContainingRep.{w, v, u} k G, X.carrier = C ∧ HEq X.embedding ι :=
  ⟨{ carrier := C
     embedding := ι
     embedding_isTensorFunctor := hι
     embedding_full := inferInstance
     embedding_faithful := inferInstance }, rfl, HEq.rfl⟩

/-- In the setting of the source the equivariantization of every braided `G`-crossed fusion
category, with the representations as the objects on multiples of the unit, contains `Rep(G)`. -/
theorem exists_obj_equivariant {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {G : Type w}
    [Group G] [Finite G] (X : BraidedGCrossedFusion.{w, w, w, w + 1} k G) :
    ∃ Y : BraidedFusionContainingRep.{w, w, w + 1} k G,
      Y.carrier = Equivariant X.crossed.action ∧
        HEq Y.embedding (Gauging.repFunctor (k := k) X.crossed.action) :=
  haveI : Limits.HasFiniteBiproducts X.carrier := IsLocallyFinite.hasFiniteBiproducts k X.carrier
  haveI : MonoidalPreadditive X.carrier := IsMultitensor.monoidalPreadditiveB k
  haveI : MonoidalLinear k X.carrier := IsMultitensor.monoidalLinear
  ⟨{ carrier := Equivariant X.crossed.action
     braiding := X.crossed.equivariantBraidedCategory
     isFusion := Equivariant.isFusion k X.crossed.action
     embedding := Gauging.repFunctor (k := k) X.crossed.action
     embeddingBraided := repFunctorBraided X.crossed
     embedding_isTensorFunctor := isTensorFunctor_repFunctor X.crossed
     embedding_full :=
       (Gauging.repFunctor_fullyFaithful (k := k) X.crossed.action IsFusion.unit_end).1
     embedding_faithful :=
       (Gauging.repFunctor_fullyFaithful (k := k) X.crossed.action IsFusion.unit_end).2 },
    rfl, HEq.rfl⟩

/-- Over the complex numbers the representations of the permutations of three letters are
properly contained in those of their product with the group with two elements: a line on which
only the second factor acts is no embedded representation. -/
theorem exists_obj_complex_not_essSurj :
    ∃ X : BraidedFusionContainingRep.{0, 0, 1} ℂ (Equiv.Perm (Fin 3)),
      ¬ X.embedding.EssSurj := by
  let H := Equiv.Perm (Fin 3) × ℤˣ
  have : NeZero (Nat.card H : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have : NeZero (Nat.card (Equiv.Perm (Fin 3)) : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  refine ⟨{ carrier := Rep.FinDim ℂ H
            isFusion := Equivariant.isFusion_repFinDim ℂ H
            embedding := Gauging.restriction (MonoidHom.fst (Equiv.Perm (Fin 3)) ℤˣ)
            embedding_isTensorFunctor := Gauging.isTensorFunctor_restriction _
            embedding_full := Gauging.full_restriction _ fun g => ⟨(g, 1), rfl⟩
            embedding_faithful := Gauging.faithful_restriction _ }, fun h => ?_⟩
  let L : Rep.FinDim ℂ H :=
    ⟨Rep.of (X := ℂ)
      { toFun := fun g => ((g.2 : ℤ) : ℂ) • LinearMap.id
        map_one' := by ext; simp
        map_mul' := fun g g' => by
          ext
          simp [H, Prod.snd_mul, mul_comm] },
      Module.Finite.self ℂ⟩
  obtain ⟨V, ⟨i⟩⟩ := h.mem_essImage L
  let x := i.inv.hom.hom (1 : ℂ)
  have hx : i.hom.hom.hom x = (1 : ℂ) := congrArg (fun f => f.hom.hom (1 : ℂ)) i.inv_hom_id
  have h1 := LinearMap.congr_fun (i.hom.hom.hom.isIntertwining' (1, -1)) x
  change i.hom.hom.hom (V.obj.ρ 1 x) = (((-1 : ℤˣ) : ℤ) : ℂ) • i.hom.hom.hom x at h1
  rw [map_one] at h1
  change i.hom.hom.hom x = _ at h1
  rw [hx] at h1
  change (1 : ℂ) = (((-1 : ℤˣ) : ℤ) : ℂ) • (1 : ℂ) at h1
  norm_num at h1

end BraidedFusionContainingRep

end TensorCat
