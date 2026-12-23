import Canon.TensorCat.DeligneIdempotent
import Canon.TensorCat.Deligne.Sanity
import Canon.Lemmas.CategoryTheory.KaroubiLinear
import Canon.Lemmas.TensorCat.RetractExtension
import Canon.Lemmas.TensorCat.RetractModels
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Idempotents.FunctorCategories
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for the idempotent complete Deligne product

* Values: the tensor product of vector spaces, the graded vector spaces
  `Vect^I ⊠ Vect^J = Vect^(I × J)`, and the spaces of a fixed dimension `d ≠ 0`, which generate all
  spaces under direct summands (and under direct sums only for `d = 1`).
* Failures, one for each clause: no direct sums in the target, an idempotent that does not split,
  a functor that is not bilinear, and a functor whose values are all zero.
* Over `ℝ`, for the one-object category of `ℂ` in both variables, the completion by direct
  summands is needed: `ℂ ⊗ ℂ` has an idempotent whose image is no sum of copies of the pair.
* The completion under finite direct sums and direct summands of the `k`-linear product has the
  property, a Deligne product with split idempotents has it, and conversely the property gives a
  Deligne product exactly when every object is a direct sum of pure tensors.
* The universal property: bilinear functors to idempotent complete categories with direct sums
  extend, transformations of additive functors are determined on pure tensors, and two functors
  with the property have linearly equivalent targets.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory TensorProduct

universe u w v v' u₁ u₂ u₃ u₄

section Properties

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

/-- A Deligne product with split idempotents has the idempotent complete property: a finite direct
sum is a direct summand of itself. -/
theorem IsDeligneProduct.isKaroubiDeligneProduct (h : IsDeligneProduct k T)
    [IsIdempotentComplete E] : IsKaroubiDeligneProduct k T where
  hasFiniteBiproducts := h.hasFiniteBiproducts
  isIdempotentComplete := inferInstance
  exists_homEquiv := h.exists_homEquiv
  exists_retract Z := by
    obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_biproduct Z
    refine ⟨n, X, Y, fun i => e.inv ≫ b.π i, fun i => b.ι i ≫ e.hom, ?_⟩
    have h1 : ∀ i, (e.inv ≫ b.π i) ≫ b.ι i ≫ e.hom = e.inv ≫ (b.π i ≫ b.ι i) ≫ e.hom :=
      fun i => by simp only [Category.assoc]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      IsBilimit.total hb, Category.id_comp, Iso.inv_hom_id]

/-- With the idempotent complete property, being a Deligne product is having every object a finite
direct sum of pure tensors. -/
theorem IsKaroubiDeligneProduct.isDeligneProduct_iff (h : IsKaroubiDeligneProduct k T) :
    IsDeligneProduct k T ↔ ∀ Z : E, ∃ (n : ℕ) (X : Fin n → C) (Y : Fin n → D)
      (b : Bicone fun i => T.obj (X i, Y i)), Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) :=
  ⟨fun h' => h'.exists_biproduct, fun hb => ⟨h.hasFiniteBiproducts, h.exists_homEquiv, hb⟩⟩

/-- The product functor is additive in its first variable. -/
theorem IsKaroubiDeligneProduct.map_add_left (h : IsKaroubiDeligneProduct k T) {X X' : C}
    {Y Y' : D} (f f' : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom (f + f') g) = T.map (Prod.mkHom f g) + T.map (Prod.mkHom f' g) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  exact map_add_left_of_tmul e.toLinearMap he f f' g

/-- The product functor is additive in its second variable. -/
theorem IsKaroubiDeligneProduct.map_add_right (h : IsKaroubiDeligneProduct k T) {X X' : C}
    {Y Y' : D} (f : X ⟶ X') (g g' : Y ⟶ Y') :
    T.map (Prod.mkHom f (g + g')) = T.map (Prod.mkHom f g) + T.map (Prod.mkHom f g') := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  exact map_add_right_of_tmul e.toLinearMap he f g g'

/-- The product functor commutes with scalars in its first variable. -/
theorem IsKaroubiDeligneProduct.map_smul_left (h : IsKaroubiDeligneProduct k T) {X X' : C}
    {Y Y' : D} (a : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom (a • f) g) = a • T.map (Prod.mkHom f g) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  exact map_smul_left_of_tmul e.toLinearMap he a f g

/-- The product functor commutes with scalars in its second variable. -/
theorem IsKaroubiDeligneProduct.map_smul_right (h : IsKaroubiDeligneProduct k T) {X X' : C}
    {Y Y' : D} (a : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom f (a • g)) = a • T.map (Prod.mkHom f g) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  exact map_smul_right_of_tmul e.toLinearMap he a f g

/-- The image of a pair of morphisms vanishes exactly when one of them does. -/
theorem IsKaroubiDeligneProduct.map_eq_zero_iff (h : IsKaroubiDeligneProduct k T) {X X' : C}
    {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom f g) = 0 ↔ f = 0 ∨ g = 0 := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  exact map_eq_zero_iff_of_tmul e he f g

/-- The dimension of a space of morphisms between pure tensors is the product of the two
dimensions. -/
theorem IsKaroubiDeligneProduct.finrank_hom (h : IsKaroubiDeligneProduct k T) (X X' : C)
    (Y Y' : D) :
    Module.finrank k (T.obj (X, Y) ⟶ T.obj (X', Y')) =
      Module.finrank k (X ⟶ X') * Module.finrank k (Y ⟶ Y') := by
  obtain ⟨e, -⟩ := h.exists_homEquiv X X' Y Y'
  rw [← e.finrank_eq, Module.finrank_tensorProduct]

/-- Every object is a direct summand of an actual finite direct sum of pure tensors. -/
theorem IsKaroubiDeligneProduct.exists_retract_biproduct (h : IsKaroubiDeligneProduct k T)
    (Z : E) : ∃ (n : ℕ) (X : Fin n → C) (Y : Fin n → D) (b : Bicone fun i => T.obj (X i, Y i))
      (i : Z ⟶ b.pt) (r : b.pt ⟶ Z), Nonempty b.IsBilimit ∧ i ≫ r = 𝟙 Z := by
  have := h.hasFiniteBiproducts
  obtain ⟨n, X, Y, into, back, hsum⟩ := h.exists_retract Z
  obtain ⟨i, r, hir⟩ := exists_retract_biproduct_of_sum into back hsum
  exact ⟨n, X, Y, biproduct.bicone _, i, r, ⟨biproduct.isBilimit _⟩, hir⟩

/-- Exchanging the two variables preserves the property. -/
theorem IsKaroubiDeligneProduct.swap (h : IsKaroubiDeligneProduct k T) :
    IsKaroubiDeligneProduct k (CategoryTheory.Prod.swap D C ⋙ T) where
  hasFiniteBiproducts := h.hasFiniteBiproducts
  isIdempotentComplete := h.isIdempotentComplete
  exists_homEquiv Y Y' X X' := by
    obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
    exact ⟨(TensorProduct.comm k (Y ⟶ Y') (X ⟶ X')).trans e, fun g f => he f g⟩
  exists_retract Z := by
    obtain ⟨n, X, Y, into, back, hsum⟩ := h.exists_retract Z
    exact ⟨n, Y, X, into, back, hsum⟩

variable {A : Type u₄} [Category.{v'} A] [Preadditive A]

/-- Natural transformations between additive functors out of the product are the transformations
between their restrictions to pure tensors. -/
theorem IsKaroubiDeligneProduct.bijective_whiskerLeft (h : IsKaroubiDeligneProduct k T)
    (F F' : E ⥤ A) [F.Additive] [F'.Additive] :
    Function.Bijective fun α : F ⟶ F' => Functor.whiskerLeft T α :=
  bijective_whiskerLeft_of_retract T F F'
    (fun Z => by
      obtain ⟨n, X, Y, into, back, hsum⟩ := h.exists_retract Z
      exact ⟨n, fun i => (X i, Y i), into, back, hsum⟩)
    fun τ a b φ => by
      obtain ⟨e, he⟩ := h.exists_homEquiv a.1 b.1 a.2 b.2
      obtain ⟨t, rfl⟩ := e.surjective φ
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f g =>
        rw [he]
        exact τ.naturality (Prod.mkHom f g)
      | add s t hs ht =>
        rw [map_add, F.map_add, F'.map_add, Preadditive.add_comp, Preadditive.comp_add, hs, ht]

/-- An additive functor out of the product is determined, up to isomorphism, by its restriction to
pure tensors. -/
theorem IsKaroubiDeligneProduct.nonempty_iso_of_comp_iso (h : IsKaroubiDeligneProduct k T)
    {F F' : E ⥤ A} [F.Additive] [F'.Additive] (i : T ⋙ F ≅ T ⋙ F') : Nonempty (F ≅ F') := by
  obtain ⟨α, hα : Functor.whiskerLeft T α = i.hom⟩ := (h.bijective_whiskerLeft F F').2 i.hom
  obtain ⟨β, hβ : Functor.whiskerLeft T β = i.inv⟩ := (h.bijective_whiskerLeft F' F).2 i.inv
  refine ⟨⟨α, β, (h.bijective_whiskerLeft F F).1 ?_, (h.bijective_whiskerLeft F' F').1 ?_⟩⟩
  · change Functor.whiskerLeft T (α ≫ β) = Functor.whiskerLeft T (𝟙 F)
    rw [Functor.whiskerLeft_comp, hα, hβ, Iso.hom_inv_id]
    rfl
  · change Functor.whiskerLeft T (β ≫ α) = Functor.whiskerLeft T (𝟙 F')
    rw [Functor.whiskerLeft_comp, hα, hβ, Iso.inv_hom_id]
    rfl

end Properties

section Completion

attribute [local instance] matCompletionLinear Idempotents.Karoubi.linear

/-- The completion of the `k`-linear product under finite direct sums and direct summands, with
the functor `(X, Y) ↦ (X, Y)`, has the property. -/
theorem isKaroubiDeligneProduct_of_comp_toKaroubi (k : Type w) [Field k]
    (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C]
    (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear k D] :
    IsKaroubiDeligneProduct k ((LinearProd.of k C D ⋙ Mat_.embedding (LinearProd k C D)) ⋙
      toKaroubi (Mat_ (LinearProd k C D))) where
  hasFiniteBiproducts := inferInstance
  isIdempotentComplete := inferInstance
  exists_homEquiv X X' Y Y' :=
    ⟨(embeddingHomLinearEquiv k (LinearProd k C D) ⟨X, Y⟩ ⟨X', Y'⟩).trans
      { toFun := fun f => (toKaroubi (Mat_ (LinearProd k C D))).map f
        invFun := fun f => f.f
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }, fun _ _ => rfl⟩
  exists_retract P := by
    obtain ⟨n, a, b, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_embedding P.X
    let K := toKaroubi (Mat_ (LinearProd k C D))
    refine ⟨n, fun i => (a i).fst, fun i => (a i).snd,
      fun i => P.decompId_i ≫ K.map (e.inv ≫ b.π i),
      fun i => K.map (b.ι i ≫ e.hom) ≫ P.decompId_p, ?_⟩
    have h1 : ∀ i, (P.decompId_i ≫ K.map (e.inv ≫ b.π i)) ≫ K.map (b.ι i ≫ e.hom) ≫ P.decompId_p =
        P.decompId_i ≫ K.map (e.inv ≫ (b.π i ≫ b.ι i) ≫ e.hom) ≫ P.decompId_p :=
      fun i => by simp only [Category.assoc, K.map_comp]
    change ∑ i, (P.decompId_i ≫ K.map (e.inv ≫ b.π i)) ≫ K.map (b.ι i ≫ e.hom) ≫ P.decompId_p = 𝟙 P
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← K.map_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb,
      Category.id_comp, Iso.inv_hom_id, K.map_id]
    erw [Category.id_comp]
    exact (P.decompId).symm

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}

/-- The universal property, existence: a bilinear functor on `C × D` to a category with direct sums
and split idempotents is, up to isomorphism, a linear functor on the product restricted to pure
tensors. -/
theorem IsKaroubiDeligneProduct.exists_lift {A : Type u₄} [Category.{v} A] [Preadditive A]
    [Linear k A] [HasFiniteBiproducts A] [IsIdempotentComplete A]
    (h : IsKaroubiDeligneProduct k T) (B : C × D ⥤ A)
    (hB : ∀ (X X' : C) (Y Y' : D),
      ∃ b : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k] (B.obj (X, Y) ⟶ B.obj (X', Y')),
        ∀ (f : X ⟶ X') (g : Y ⟶ Y'), b (f ⊗ₜ[k] g) = B.map (Prod.mkHom f g)) :
    ∃ (F : E ⥤ A) (_ : F.Additive) (_ : F.Linear k), Nonempty (T ⋙ F ≅ B) := by
  have := h.hasFiniteBiproducts
  have := h.isIdempotentComplete
  have hgen := h.exists_retract
  choose e he using h.exists_homEquiv
  choose b hb using hB
  let G : LinearProd k C D ⥤ E :=
    { obj := fun p => T.obj (p.fst, p.snd)
      map := fun {p q} t => e p.fst q.fst p.snd q.snd t
      map_id := fun p => (he _ _ _ _ (𝟙 p.fst) (𝟙 p.snd)).trans (T.map_id _)
      map_comp := fun {p q r} s t =>
        map_map₂_comp_of_tmul (e _ _ _ _).toLinearMap (he _ _ _ _) (e _ _ _ _).toLinearMap
          (he _ _ _ _) (e _ _ _ _).toLinearMap (he _ _ _ _) s t }
  let B' : LinearProd k C D ⥤ A :=
    { obj := fun p => B.obj (p.fst, p.snd)
      map := fun {p q} t => b p.fst q.fst p.snd q.snd t
      map_id := fun p => (hb _ _ _ _ (𝟙 p.fst) (𝟙 p.snd)).trans (B.map_id _)
      map_comp := fun {p q r} s t =>
        map_map₂_comp_of_tmul (b _ _ _ _) (hb _ _ _ _) (b _ _ _ _) (hb _ _ _ _) (b _ _ _ _)
          (hb _ _ _ _) s t }
  have : G.Additive := ⟨fun {p q s t} => (e p.fst q.fst p.snd q.snd).map_add s t⟩
  have : G.Linear k := ⟨fun {p q} s a => (e p.fst q.fst p.snd q.snd).map_smul a s⟩
  have : G.Full := ⟨fun {p q} φ => ⟨(e p.fst q.fst p.snd q.snd).symm φ,
    (e _ _ _ _).apply_symm_apply φ⟩⟩
  have : G.Faithful := ⟨fun {p q} s t hst => (e p.fst q.fst p.snd q.snd).injective hst⟩
  have : B'.Additive := ⟨fun {p q s t} => (b p.fst q.fst p.snd q.snd).map_add s t⟩
  have : B'.Linear k := ⟨fun {p q} s a => (b p.fst q.fst p.snd q.snd).map_smul a s⟩
  have hT : LinearProd.of k C D ⋙ G = T :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun p q f => by
      change e p.1 q.1 p.2 q.2 (f.1 ⊗ₜ[k] f.2) = 𝟙 (T.obj p) ≫ T.map f ≫ 𝟙 (T.obj q)
      rw [Category.id_comp, Category.comp_id]
      exact he p.1 q.1 p.2 q.2 f.1 f.2
  have hB' : LinearProd.of k C D ⋙ B' = B :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun p q f => by
      change b p.1 q.1 p.2 q.2 (f.1 ⊗ₜ[k] f.2) = 𝟙 (B.obj p) ≫ B.map f ≫ 𝟙 (B.obj q)
      rw [Category.id_comp, Category.comp_id]
      exact hb p.1 q.1 p.2 q.2 f.1 f.2
  have := splitLift_essSurj (matLift G) fun Z => by
    obtain ⟨n, X, Y, into, back, hsum⟩ := hgen Z
    exact ⟨⟨Fin n, fun i => ⟨X i, Y i⟩⟩, exists_retract_biproduct_of_sum into back hsum⟩
  have : (splitLift (matLift G)).IsEquivalence := {}
  let eq : Karoubi (Mat_ (LinearProd k C D)) ≌ E := (splitLift (matLift G)).asEquivalence
  have : eq.functor.Additive := inferInstanceAs (splitLift (matLift G)).Additive
  have hG : (splitLift (matLift G)).Linear k := ⟨fun {P Q} f a =>
    show splitInto (matLift G) P ≫ (matLift G).map (a • f.f) ≫ splitOnto (matLift G) Q =
      a • (splitInto (matLift G) P ≫ (matLift G).map f.f ≫ splitOnto (matLift G) Q) by
    rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]⟩
  have : eq.functor.Linear k := hG
  have : eq.inverse.Additive := eq.inverse_additive
  have : (splitLift (matLift B')).Linear k := ⟨fun {P Q} f a =>
    show splitInto (matLift B') P ≫ (matLift B').map (a • f.f) ≫ splitOnto (matLift B') Q =
      a • (splitInto (matLift B') P ≫ (matLift B').map f.f ≫ splitOnto (matLift B') Q) by
    rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]⟩
  refine ⟨eq.inverse ⋙ splitLift (matLift B'), inferInstance, inferInstance, ⟨?_⟩⟩
  exact eqToIso (congrArg (fun R => R ⋙ eq.inverse ⋙ splitLift (matLift B')) hT.symm) ≪≫
    Functor.isoWhiskerLeft (LinearProd.of k C D)
      (Functor.isoWhiskerRight (((Functor.isoWhiskerLeft (Mat_.embedding _)
          (toKaroubiSplitLiftIso (matLift G))) ≪≫ embeddingMatLiftIso G).symm)
          (eq.inverse ⋙ splitLift (matLift B')) ≪≫
        Functor.isoWhiskerLeft (Mat_.embedding _ ⋙ toKaroubi _)
          (Functor.isoWhiskerRight eq.unitIso.symm (splitLift (matLift B'))) ≪≫
        Functor.isoWhiskerLeft (Mat_.embedding _) (toKaroubiSplitLiftIso (matLift B')) ≪≫
        embeddingMatLiftIso B') ≪≫ eqToIso hB'

/-- The product is unique: two functors with the property have linearly equivalent targets, by an
equivalence that carries the first functor to the second. -/
theorem IsKaroubiDeligneProduct.exists_equivalence {E' : Type u₄} [Category.{v} E']
    [Preadditive E'] [Linear k E'] {T' : C × D ⥤ E'} (h : IsKaroubiDeligneProduct k T)
    (h' : IsKaroubiDeligneProduct k T') :
    ∃ (F : E ≌ E') (_ : F.functor.Additive) (_ : F.functor.Linear k),
      Nonempty (T ⋙ F.functor ≅ T') := by
  have := h.hasFiniteBiproducts
  have := h'.hasFiniteBiproducts
  have := h.isIdempotentComplete
  have := h'.isIdempotentComplete
  obtain ⟨F, _, _, ⟨i⟩⟩ := h.exists_lift T' fun X X' Y Y' =>
    (h'.exists_homEquiv X X' Y Y').elim fun e he => ⟨e.toLinearMap, he⟩
  obtain ⟨G, _, _, ⟨j⟩⟩ := h'.exists_lift T fun X X' Y Y' =>
    (h.exists_homEquiv X X' Y Y').elim fun e he => ⟨e.toLinearMap, he⟩
  obtain ⟨η⟩ := h.nonempty_iso_of_comp_iso (F := 𝟭 E) (F' := F ⋙ G)
    (T.rightUnitor ≪≫ j.symm ≪≫ Functor.isoWhiskerRight i.symm G ≪≫ Functor.associator T F G)
  obtain ⟨ε⟩ := h'.nonempty_iso_of_comp_iso (F := G ⋙ F) (F' := 𝟭 E')
    ((Functor.associator T' G F).symm ≪≫ Functor.isoWhiskerRight j F ≪≫ i ≪≫
      T'.rightUnitor.symm)
  exact ⟨CategoryTheory.Equivalence.mk F G η ε, inferInstanceAs F.Additive,
    inferInstanceAs (F.Linear k), ⟨i⟩⟩

end Completion

section Models

variable (k : Type u) [Field k]

/-- Finite-dimensional vector spaces have split idempotents. -/
theorem isIdempotentComplete_fgModuleCat : IsIdempotentComplete (FGModuleCat.{u} k) :=
  (Idempotents.isIdempotentComplete_iff_idempotents_have_kernels _).2 fun _ _ _ => inferInstance

/-- The tensor product exhibits finite-dimensional vector spaces as their own product. -/
theorem isKaroubiDeligneProduct_tensor_fgModuleCat :
    IsKaroubiDeligneProduct k (tensor (FGModuleCat.{u} k)) :=
  have := isIdempotentComplete_fgModuleCat k
  (isDeligneProduct_tensor_fgModuleCat k).isKaroubiDeligneProduct

/-- For finite sets `I` and `J`, the modules over `k^I ⊗ k^J = k^(I × J)`: graded vector spaces
multiply as `Vect^I ⊠ Vect^J = Vect^(I × J)`. -/
theorem isKaroubiDeligneProduct_gradedTensor (I J : Type) [Finite I] [Finite J] :
    IsKaroubiDeligneProduct k (gradedTensor k I J) :=
  have := isIdempotentComplete_fgModuleCat k
  (isDeligneProduct_gradedTensor (k := k) (I := I) (J := J)).isKaroubiDeligneProduct

/-- The spaces of dimension `d` generate all finite-dimensional spaces, under tensor product,
direct sums and direct summands, exactly when `d ≠ 0`; a Deligne product needs `d = 1`. -/
theorem isKaroubiDeligneProduct_dimTensor_iff (d : ℕ) :
    IsKaroubiDeligneProduct k (dimTensor k d) ↔ d ≠ 0 := by
  constructor
  · rintro h rfl
    obtain ⟨n, X, Y, into, back, hsum⟩ := h.exists_retract (𝟙_ (FGModuleCat.{u} k))
    have h0 : ∀ i, into i = 0 := fun i =>
      ((fgModuleCat_isZero_iff_finrank _).2
        ((finrank_dimTensor_obj k 0 (X i, Y i)).trans (Nat.zero_mul 0))).eq_of_tgt _ _
    exact fgModuleCat_id_unit_ne_zero k (by rw [← hsum]; simp [h0])
  · intro hd
    exact ⟨fgModuleCat_hasFiniteBiproducts k, isIdempotentComplete_fgModuleCat k,
      fgModuleCat_tensor_restrict_exists_homEquiv k _ _, exists_retract_dimTensor k d hd⟩

/-- The tensor product of planes with values in the spaces of dimension divisible by four fails the
property: an idempotent of rank one does not split there. -/
theorem not_isKaroubiDeligneProduct_planeTensor :
    ¬ IsKaroubiDeligneProduct k (planeTensor k) := by
  intro h
  have := h.isIdempotentComplete
  let W : (hasFinrankDvdFour k).FullSubcategory :=
    ⟨FGModuleCat.of k (Fin 4 → k), dvd_of_eq (Module.finrank_fin_fun k).symm⟩
  obtain ⟨s, r, hsr⟩ := fgModuleCat_exists_retract_field k W.obj
    (ne_of_eq_of_ne (Module.finrank_fin_fun k) (by decide))
  obtain ⟨Z, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split W
    (ObjectProperty.homMk (r ≫ s))
    (ObjectProperty.hom_ext _ (by
      change (r ≫ s) ≫ r ≫ s = r ≫ s
      rw [Category.assoc, reassoc_of% hsr]))
  have hie' : i.hom ≫ e.hom = 𝟙 Z.obj := congrArg (fun f => f.hom) hie
  have hei' : e.hom ≫ i.hom = r ≫ s := congrArg (fun f => f.hom) hei
  have iso : Z.obj ≅ FGModuleCat.of k k :=
    { hom := i.hom ≫ r
      inv := s ≫ e.hom
      hom_inv_id := by
        rw [Category.assoc, ← Category.assoc r, ← hei', Category.assoc, hie', Category.comp_id,
          hie']
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc e.hom, hei', Category.assoc, hsr, Category.comp_id,
          hsr] }
  have h1 : Module.finrank k Z.obj = 1 :=
    (FGModuleCat.isoToLinearEquiv iso).finrank_eq.trans (Module.finrank_self k)
  have h4 : 4 ∣ Module.finrank k Z.obj := Z.property
  rw [h1] at h4
  exact absurd h4 (by decide)

/-- The tensor product of lines with values in lines fails the property: no direct sums. -/
theorem not_isKaroubiDeligneProduct_tensorLines :
    ¬ IsKaroubiDeligneProduct k (tensorLines k) := fun h =>
  fgModuleCat_fullSubcategory_not_hasFiniteBiproducts k (ofDim k 1)
    (fun V hV h0 => one_ne_zero ((show Module.finrank k V = 1 from hV).symm.trans h0))
    h.hasFiniteBiproducts

/-- The first projection fails the property: it is not bilinear on morphisms. -/
theorem not_isKaroubiDeligneProduct_fstLines :
    ¬ IsKaroubiDeligneProduct k (fstLines k) := by
  intro h
  obtain ⟨e, he⟩ := h.exists_homEquiv (𝟙_ _) (𝟙_ _)
    ⟨𝟙_ _, Module.finrank_self k⟩ ⟨𝟙_ _, Module.finrank_self k⟩
  exact fgModuleCat_id_unit_ne_zero k (map_zero_right_of_tmul e.toLinearMap he (𝟙 _))

end Models

section Complex

/-- The one-object category of the real algebra `ℂ` is `ℝ`-linear. -/
@[instance_reducible]
noncomputable def complexSingleObjLinear : Linear ℝ (SingleObj ℂ) where
  homModule _ _ := inferInstanceAs (Module ℝ ℂ)
  smul_comp _ _ _ r f g := mul_smul_comm (α := ℝ) (β := ℂ) r g f
  comp_smul _ _ _ f r g := smul_mul_assoc (α := ℝ) (β := ℂ) r g f

attribute [local instance] complexSingleObjLinear matCompletionLinear Idempotents.Karoubi.linear

/-- The functor of two variables from the one-object category of `ℂ` over `ℝ` to the completion,
under direct sums and direct summands, of its square. -/
noncomputable def complexPair : SingleObj ℂ × SingleObj ℂ ⥤
    Karoubi (Mat_ (LinearProd ℝ (SingleObj ℂ) (SingleObj ℂ))) :=
  (LinearProd.of ℝ (SingleObj ℂ) (SingleObj ℂ) ⋙ Mat_.embedding _) ⋙ toKaroubi _

/-- Over `ℝ`, no Deligne product in the form without direct summands of two copies of `ℂ` has
split idempotents: the image of `(1 ⊗ 1 - i ⊗ i) / 2` would be a direct sum of copies of the
pair. -/
theorem IsDeligneProduct.not_isIdempotentComplete_complex {E : Type u₁} [Category.{0} E]
    [Preadditive E] [Linear ℝ E] {T : SingleObj ℂ × SingleObj ℂ ⥤ E}
    (h : IsDeligneProduct ℝ T) : ¬ IsIdempotentComplete E := by
  intro hE
  obtain ⟨e, he⟩ :=
    h.exists_homEquiv (SingleObj.star ℂ) (SingleObj.star ℂ) (SingleObj.star ℂ) (SingleObj.star ℂ)
  let P := T.obj (SingleObj.star ℂ, SingleObj.star ℂ)
  let t : ℂ ⊗[ℝ] ℂ := (2⁻¹ : ℝ) • ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) - Complex.I ⊗ₜ[ℝ] Complex.I)
  let q : P ⟶ P := e t
  let μ : ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℝ :=
    TensorProduct.lift ((LinearMap.mul ℝ ℝ).compl₁₂ Complex.reLm Complex.reLm)
  have hμ : μ t = 2⁻¹ := by simp [t, μ]
  have hμ1 : μ ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)) = 1 := by simp [μ]
  have hq0 : q ≠ 0 := fun h0 => by
    have := congrArg μ (e.injective (h0.trans e.map_zero.symm))
    rw [hμ, map_zero] at this
    norm_num at this
  have hid : e ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)) = 𝟙 P :=
    (he (1 : ℂ) (1 : ℂ)).trans (T.map_id _)
  have hq1 : q ≠ 𝟙 P := fun h0 => by
    have := congrArg μ (e.injective (h0.trans hid.symm))
    rw [hμ, hμ1] at this
    norm_num at this
  have hmul : ∀ a b c d : ℂ,
      e (a ⊗ₜ[ℝ] b) ≫ e (c ⊗ₜ[ℝ] d) = e ((c * a) ⊗ₜ[ℝ] (d * b)) := fun a b c d => by
    erw [he a b, he c d, he (c * a) (d * b), ← T.map_comp]
    rfl
  have hqq : q ≫ q = q := by
    simp only [q, t, map_smul, map_sub, Linear.comp_smul, Linear.smul_comp, Preadditive.sub_comp,
      Preadditive.comp_sub, hmul, one_mul, mul_one, Complex.I_mul_I, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, neg_neg]
    module
  obtain ⟨Z, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split P q hqq
  obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨iso⟩⟩ := h.exists_biproduct Z
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hZ : 𝟙 Z = 0 := by
      rw [← cancel_epi iso.hom, Category.comp_id, comp_zero, ← Category.id_comp iso.hom,
        ← IsBilimit.total hb]
      simp
    exact hq0 (by rw [← hpi, ← Category.comp_id p, hZ, comp_zero, zero_comp])
  · let j : P ⟶ P := (b.ι ⟨0, hn⟩ ≫ iso.hom) ≫ i
    let back : P ⟶ P := p ≫ iso.inv ≫ b.π ⟨0, hn⟩
    have hjb : j ≫ back = 𝟙 P := by
      simp only [j, back, Category.assoc, reassoc_of% hip, Iso.hom_inv_id_assoc]
      exact bicone_ι_π_self b _
    have hinj : Function.Injective (Linear.rightComp ℝ P j) := fun f g hfg => by
      have := congrArg (fun x => x ≫ back) hfg
      simpa [Category.assoc, hjb] using this
    have hfin : Module.Finite ℝ (P ⟶ P) := Module.Finite.equiv e
    obtain ⟨g, hg : g ≫ j = 𝟙 P⟩ := LinearMap.surjective_of_injective hinj (𝟙 P)
    apply hq1
    calc q = (g ≫ j) ≫ q := by rw [hg, Category.id_comp]
      _ = g ≫ j := by simp only [j, ← hpi, Category.assoc, reassoc_of% hip]
      _ = 𝟙 P := hg

/-- Over `ℝ` the pair of two copies of `ℂ` has the idempotent complete property, and its target is
not a Deligne product without direct summands. -/
theorem isKaroubiDeligneProduct_complexPair_and_not_isDeligneProduct :
    IsKaroubiDeligneProduct ℝ complexPair ∧ ¬ IsDeligneProduct ℝ complexPair :=
  ⟨isKaroubiDeligneProduct_of_comp_toKaroubi ℝ _ _,
    fun h => h.not_isIdempotentComplete_complex inferInstance⟩

/-- Over `ℝ` the formal direct sums of pairs alone fail the property for two copies of `ℂ`: their
idempotents do not all split. -/
theorem not_isKaroubiDeligneProduct_complexPair_sums :
    ¬ IsKaroubiDeligneProduct ℝ (LinearProd.of ℝ (SingleObj ℂ) (SingleObj ℂ) ⋙
      Mat_.embedding (LinearProd ℝ (SingleObj ℂ) (SingleObj ℂ))) := fun h =>
  (isDeligneProduct_of_comp_embedding ℝ _ _).not_isIdempotentComplete_complex
    h.isIdempotentComplete

end Complex

end TensorCat
