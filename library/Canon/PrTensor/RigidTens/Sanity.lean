/-
Tests for sub-3-categories of the Morita 3-category of tensor categories and for the
sub-3-category of cp-rigid tensor categories.
-/
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.Lemmas.PrTensor.IdempotentRep
import Canon.Lemmas.PrTensor.ModuleCells
import Canon.Lemmas.PrTensor.RepBrTensCat
import Canon.Lemmas.PrTensor.RigidTensClosure
import Canon.Lemmas.PrTensor.TensorHom
import Canon.Lemmas.PrTensor.TorsionBimodule
import Canon.Lemmas.PrTensor.VectEquivalence
import Canon.PrTensor.Basic.Sanity
import Canon.PrTensor.CompactProjective.Sanity
import Canon.PrTensor.DeligneKelly.Sanity
import Canon.PrTensor.ExternalProduct.Sanity
import Canon.PrTensor.IndCompletion.Sanity
import Canon.PrTensor.InducedFunctor.Sanity
import Canon.PrTensor.RigidBrTens
import Canon.PrTensor.RigidTens

/-!
# Tests for sub-3-categories of `Tens` and for `RigidTens`

The definition-proposition of Brochier, Jordan and Snyder is proved: exactly one
sub-3-category is `RigidTens`.

## Sub-3-categories

* `Tens` itself is the largest one; a sub-3-category is given by its cells, and it is `Tens`
  exactly when it contains every bimodule functor.
* Every sub-3-category contains the unit cells, so none is without objects, 1-morphisms or
  2-morphisms; the cells around a 2-morphism belong to it; the cells common to two form one.
* It contains the composites and the products of its 1-morphisms; its 2-morphisms are closed
  under isomorphism, under the functors induced between composites, which exist and compare
  two presentations of a composite, and under products.
* A class of tensor categories that contains the vector spaces and is closed under products
  spans a full sub-3-category; the tensor categories equivalent to the vector spaces give a
  proper one.
* A class of 2-morphisms that is not closed under composition is not that of a
  sub-3-category.
* A bimodule category equivalent to a 1-morphism is a 1-morphism, and the equivalence a
  2-morphism.

## The cells of `RigidTens`

* The vector spaces, and the modules over every commutative algebra, are cp-rigid, and their
  identity 1-morphisms have enough compact projectives; the identity 1-morphism of the
  modules over the dual numbers is not finite semisimple.
* The representations of the monoid `{1, 0}` have enough compact projectives and are not
  cp-rigid: they fail the condition on objects.

## A sub-3-category that is `RigidTens`

* It exists; its cells are described without reference to it; it is full on 2-morphisms, so
  tensoring with a vector space of any dimension is a 2-morphism; two such sub-3-categories
  are equal.
* It contains the modules over every commutative algebra with their identity 1-morphisms. It
  contains neither the representations of the monoid `{1, 0}` nor, as a 1-morphism from the
  modules over `k[X]` to themselves, the modules on which `X` acts locally nilpotently; so it
  is not `Tens`.
* A composite of bimodule categories with enough compact projectives over a cp-rigid tensor
  category has enough compact projectives, and so has a product, with no sub-3-category
  assumed.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

universe u

namespace SubTens

variable {k : Type u} [Field k]

/-! ### The Morita 3-category itself -/

section Top

variable {S T : SubTens k}

/-- Every tensor category is an object, every bimodule category a 1-morphism and every
bimodule functor a 2-morphism of `Tens`, the largest sub-3-category. -/
theorem obj_and_one_and_two_top {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N) :
    (⊤ : SubTens k).obj C ∧ (⊤ : SubTens k).one M ∧ (⊤ : SubTens k).two f :=
  ⟨trivial, trivial, trivial⟩

/-- Two sub-3-categories with the same objects, 1-morphisms and 2-morphisms are equal: a
sub-3-category is given by its cells. -/
theorem ext (h₀ : ∀ C : TensCat k, S.obj C ↔ T.obj C)
    (h₁ : ∀ {C D : TensCat k} (M : BimodCatB C D), S.one M ↔ T.one M)
    (h₂ : ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N), S.two f ↔ T.two f) :
    S = T := by
  obtain ⟨o, o1, o2⟩ := S
  obtain ⟨p, p1, p2⟩ := T
  have e0 : o = p := funext fun C => propext (h₀ C)
  have e1 : @o1 = @p1 := by funext C D M; exact propext (h₁ M)
  have e2 : @o2 = @p2 := by funext C D M N f; exact propext (h₂ f)
  subst e0 e1 e2
  rfl

/-- A sub-3-category is `Tens` itself exactly when every bimodule functor is one of its
2-morphisms: the sources and targets of its cells then give all 1-morphisms and all
objects. -/
theorem eq_top_iff_forall_two :
    S = ⊤ ↔ ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N), S.two f := by
  refine ⟨fun h _ _ _ _ f => h ▸ trivial, fun h => ?_⟩
  have h1 : ∀ {C D : TensCat k} (M : BimodCatB C D), S.one M := fun M => S.one_source (h (𝟙 M))
  have h0 : ∀ C : TensCat k, S.obj C := fun C => S.obj_source (h1 (BimodCatB.regular C))
  exact ext (fun C => ⟨fun _ => trivial, fun _ => h0 C⟩)
    (fun M => ⟨fun _ => trivial, fun _ => h1 M⟩) (fun f => ⟨fun _ => trivial, fun _ => h f⟩)

end Top

/-! ### The laws of a sub-3-category -/

section Laws

variable (S T : SubTens k)

/-- Every sub-3-category contains the unit cells: the category of vector spaces, its
identity 1-morphism and the identity functor of that. -/
theorem regular_vect :
    S.obj (BrTensCat.vect k).toTensCat ∧
      S.one (BimodCatB.regular (BrTensCat.vect k).toTensCat) ∧
      S.two (𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat)) :=
  ⟨S.obj_vect, S.one_regular S.obj_vect, S.two_id (S.one_regular S.obj_vect)⟩

/-- No sub-3-category is without objects. -/
theorem not_exists_forall_not_obj : ¬ ∃ S : SubTens k, ∀ C : TensCat k, ¬ S.obj C :=
  fun ⟨S, h⟩ => h _ S.obj_vect

/-- No sub-3-category is without 1-morphisms: the identity 1-morphism of the category of
vector spaces is one. -/
theorem not_exists_forall_not_one :
    ¬ ∃ S : SubTens k, ∀ {C D : TensCat k} (M : BimodCatB C D), ¬ S.one M :=
  fun ⟨S, h⟩ => h _ (regular_vect S).2.1

/-- No sub-3-category is without 2-morphisms: the identity functors of its 1-morphisms are
2-morphisms. -/
theorem not_exists_forall_not_two :
    ¬ ∃ S : SubTens k, ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N), ¬ S.two f :=
  fun ⟨S, h⟩ => h _ (regular_vect S).2.2

/-- The cells around a 2-morphism of a sub-3-category are cells of it: its source and its
target, and the two objects. -/
theorem one_and_obj_of_two {C D : TensCat k} {M N : BimodCatB C D} {f : M ⟶ N}
    (hf : S.two f) : S.one M ∧ S.one N ∧ S.obj C ∧ S.obj D :=
  ⟨S.one_source hf, S.one_target hf, S.obj_source (S.one_source hf),
    S.obj_target (S.one_source hf)⟩

/-- In a sub-3-category a composite of three 2-morphisms is a 2-morphism. -/
theorem two_comp_comp {C D : TensCat k} {M N P Q : BimodCatB C D} {f : M ⟶ N} {g : N ⟶ P}
    {e : P ⟶ Q} (hf : S.two f) (hg : S.two g) (he : S.two e) : S.two ((f ≫ g) ≫ e) :=
  S.two_comp (S.two_comp hf hg) he

/-- Every sub-3-category contains every Deligne–Kelly product of the category of vector
spaces with itself, and the identity 1-morphism of such a product. -/
theorem one_regular_of_product_vect {E : TensCat k}
    (P : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat E) :
    S.obj E ∧ S.one (BimodCatB.regular E) :=
  ⟨S.obj_product P S.obj_vect S.obj_vect, S.one_regular (S.obj_product P S.obj_vect S.obj_vect)⟩

/-- Every sub-3-category contains every composite of two of its 1-morphisms and every
Deligne–Kelly product of two of them, with the identity functors of these: in particular
every composite and every product of the identity 1-morphism of the category of vector
spaces with itself. -/
theorem one_and_two_id_of_composite_of_product {B C D : TensCat k} {M : BimodCatB B C}
    {N : BimodCatB C D} {Q : BimodCatB B D} (c : BimodCatB.Composite M N Q)
    {C₁ C₂ C' D₁ D₂ D' : TensCat k} {M' : BimodCatB C₁ D₁} {N' : BimodCatB C₂ D₂}
    {TC : TensCat.Product C₁ C₂ C'} {TD : TensCat.Product D₁ D₂ D'} {P : BimodCatB C' D'}
    (p : BimodCatB.ExternalProduct M' N' TC TD P) (hM : S.one M) (hN : S.one N)
    (hM' : S.one M') (hN' : S.one N') :
    (S.one Q ∧ S.two (𝟙 Q)) ∧ S.one P ∧ S.two (𝟙 P) :=
  ⟨⟨S.one_composite c hM hN, S.two_id (S.one_composite c hM hN)⟩,
    S.one_product p hM' hN', S.two_id (S.one_product p hM' hN')⟩

/-- The 2-morphisms of a sub-3-category are closed under isomorphism: a bimodule functor
isomorphic to a 2-morphism `F` is induced by `F` and an identity functor, on the composites
with an identity 1-morphism that the right actions give. -/
theorem two_of_iso {C D : TensCat k} {M N : BimodCatB C D} {F H : M ⟶ N} (hF : S.two F)
    (φ : H ≅ F) : S.two H :=
  S.two_induced (BimodCatB.Composite.ofRightAction M) (BimodCatB.Composite.ofRightAction N)
    ((BimodCatB.isInducedFunctor_ofRightAction_iff F H).2 ⟨φ⟩) hF
    (S.two_id (S.one_regular (S.obj_target (S.one_source hF))))

/-- A sub-3-category is closed under the composition of 2-morphisms along an object, and
the composite exists: two 2-morphisms of `S` between composable 1-morphisms induce a functor
between any composites of these, and that functor is a 2-morphism of `S`. -/
theorem exists_two_induced {B C D : TensCat k} {M M' : BimodCatB B C} {N N' : BimodCatB C D}
    {Q Q' : BimodCatB B D} (c : BimodCatB.Composite M N Q)
    (c' : BimodCatB.Composite M' N' Q') {f : M ⟶ M'} {g : N ⟶ N'} (hf : S.two f)
    (hg : S.two g) : ∃ h : Q ⟶ Q', BimodCatB.IsInducedFunctor c c' f g h ∧ S.two h :=
  (PrTensorLemmas.exists_bimodCatHom_isInducedFunctor c c' f g).elim fun h hh =>
    ⟨h, hh, S.two_induced c c' hh hf hg⟩

/-- Two presentations of a composite of two 1-morphisms of a sub-3-category are compared
inside it: the functor that the identity functors induce between them exists and is a
2-morphism, and every bimodule functor isomorphic to it is one. -/
theorem exists_two_induced_id {B C D : TensCat k} {M : BimodCatB B C} {N : BimodCatB C D}
    {Q Q' : BimodCatB B D} (c : BimodCatB.Composite M N Q) (c' : BimodCatB.Composite M N Q')
    (hM : S.one M) (hN : S.one N) :
    ∃ h : Q ⟶ Q', BimodCatB.IsInducedFunctor c c' (𝟙 M) (𝟙 N) h ∧
      ∀ h' : Q ⟶ Q', Nonempty (h' ≅ h) → S.two h' :=
  (exists_two_induced S c c' (S.two_id hM) (S.two_id hN)).elim fun h hh =>
    ⟨h, hh.1, fun _ ⟨φ⟩ => two_of_iso S hh.2 φ⟩

/-- A sub-3-category is closed under the Deligne–Kelly product of 2-morphisms, whatever
functor presents it: a bimodule functor that is a product of two 2-morphisms of `S` is a
2-morphism, and so is every bimodule functor isomorphic to it; the product of two identity
functors is the identity functor. -/
theorem two_of_iso_of_isProductFunctor {C₁ C₂ C D₁ D₂ D : TensCat k}
    {M M' : BimodCatB C₁ D₁} {N N' : BimodCatB C₂ D₂} {TC : TensCat.Product C₁ C₂ C}
    {TD : TensCat.Product D₁ D₂ D} {Q Q' : BimodCatB C D}
    (E : BimodCatB.ExternalProduct M N TC TD Q) (E' : BimodCatB.ExternalProduct M' N' TC TD Q')
    {f : M ⟶ M'} {g : N ⟶ N'} {h h' : Q ⟶ Q'} (hh : BimodCatB.IsProductFunctor E E' f g h)
    (φ : h' ≅ h) (hf : S.two f) (hg : S.two g) :
    S.two h' ∧ BimodCatB.IsProductFunctor E E (𝟙 M) (𝟙 N) (𝟙 Q) :=
  ⟨S.two_product E E' (hh.of_iso φ) hf hg, BimodCatB.isProductFunctor_id E⟩

/-- A bimodule category equivalent to a 1-morphism of a sub-3-category is one of its
1-morphisms, and the equivalence and its inverse are 2-morphisms of it. -/
theorem one_of_equivalence {C D : TensCat k} {M N : BimodCatB C D}
    (e : Bicategory.Equivalence M N) (hM : S.one M) : S.one N ∧ S.two e.hom ∧ S.two e.inv :=
  ⟨S.one_target (S.two_equivalence e hM).1, S.two_equivalence e hM⟩

/-- The cells common to two sub-3-categories form a sub-3-category. -/
theorem exists_inf :
    ∃ U : SubTens k, (∀ C : TensCat k, U.obj C ↔ S.obj C ∧ T.obj C) ∧
      (∀ {C D : TensCat k} (M : BimodCatB C D), U.one M ↔ S.one M ∧ T.one M) ∧
      ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N), U.two f ↔ S.two f ∧ T.two f :=
  ⟨{ obj := fun C => S.obj C ∧ T.obj C
     one := fun M => S.one M ∧ T.one M
     two := fun f => S.two f ∧ T.two f
     obj_source := fun h => ⟨S.obj_source h.1, T.obj_source h.2⟩
     obj_target := fun h => ⟨S.obj_target h.1, T.obj_target h.2⟩
     one_source := fun h => ⟨S.one_source h.1, T.one_source h.2⟩
     one_target := fun h => ⟨S.one_target h.1, T.one_target h.2⟩
     obj_vect := ⟨S.obj_vect, T.obj_vect⟩
     obj_product := fun P hC hD => ⟨S.obj_product P hC.1 hD.1, T.obj_product P hC.2 hD.2⟩
     one_regular := fun hC => ⟨S.one_regular hC.1, T.one_regular hC.2⟩
     one_composite := fun c hM hN =>
       ⟨S.one_composite c hM.1 hN.1, T.one_composite c hM.2 hN.2⟩
     one_product := fun P hM hN => ⟨S.one_product P hM.1 hN.1, T.one_product P hM.2 hN.2⟩
     two_id := fun hM => ⟨S.two_id hM.1, T.two_id hM.2⟩
     two_comp := fun hf hg => ⟨S.two_comp hf.1 hg.1, T.two_comp hf.2 hg.2⟩
     two_induced := fun c c' => fun hh hf hg =>
       ⟨S.two_induced c c' hh hf.1 hg.1, T.two_induced c c' hh hf.2 hg.2⟩
     two_product := fun E E' => fun hh hf hg =>
       ⟨S.two_product E E' hh hf.1 hg.1, T.two_product E E' hh hf.2 hg.2⟩
     two_equivalence := fun e hM =>
       ⟨⟨(S.two_equivalence e hM.1).1, (T.two_equivalence e hM.2).1⟩,
         ⟨(S.two_equivalence e hM.1).2, (T.two_equivalence e hM.2).2⟩⟩ },
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- A class of tensor categories that contains the category of vector spaces and is closed
under Deligne–Kelly products spans a full sub-3-category: its cells are all the cells of
`Tens` between objects of the class. -/
theorem exists_full (P : TensCat k → Prop) (hv : P (BrTensCat.vect k).toTensCat)
    (hp : ∀ {C D E : TensCat k}, TensCat.Product C D E → P C → P D → P E) :
    ∃ S : SubTens k, (∀ C : TensCat k, S.obj C ↔ P C) ∧
      (∀ {C D : TensCat k} (M : BimodCatB C D), S.one M ↔ P C ∧ P D) ∧
      ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N), S.two f ↔ P C ∧ P D :=
  ⟨{ obj := P
     one := fun {C D} _ => P C ∧ P D
     two := fun {C D} _ _ _ => P C ∧ P D
     obj_source := fun h => h.1
     obj_target := fun h => h.2
     one_source := fun h => h
     one_target := fun h => h
     obj_vect := hv
     obj_product := fun T hC hD => hp T hC hD
     one_regular := fun hC => ⟨hC, hC⟩
     one_composite := fun _ hM hN => ⟨hM.1, hN.2⟩
     one_product := fun {_ _ _ _ _ _ _ _ TC TD _} _ hM hN =>
       ⟨hp TC hM.1 hN.1, hp TD hM.2 hN.2⟩
     two_id := fun hM => hM
     two_comp := fun hf _ => hf
     two_induced := fun _ _ => fun _ hf hg => ⟨hf.1, hg.2⟩
     two_product := fun {_ _ _ _ _ _ _ _ _ _ TC TD _ _} _ _ => fun _ hf hg =>
       ⟨hp TC hf.1 hg.1, hp TD hf.2 hg.2⟩
     two_equivalence := fun _ hM => ⟨hM, hM⟩ },
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- A proper sub-3-category: the tensor categories whose category is equivalent to the
category of vector spaces by a cocontinuous linear functor, with all the cells of `Tens`
between them. A Deligne–Kelly product of two such categories is such a category. The
modules over `k × k` are not an object of it, so it is not `Tens`. -/
theorem exists_obj_iff_equivalence_moduleCat :
    ∃ S : SubTens k,
      (∀ C : TensCat k, S.obj C ↔
        ∃ e : ModuleCat.{u} k ≌ C.carrier, IsCocontinuousLinear k e.functor) ∧
      (∀ {C D : TensCat k} (M : BimodCatB C D), S.one M ↔ S.obj C ∧ S.obj D) ∧
      (∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N), S.two f ↔ S.obj C ∧ S.obj D) ∧
      ¬ S.obj (PrTensorLemmas.moduleBrTensCat k (k × k)).toTensCat ∧ S ≠ ⊤ := by
  obtain ⟨S, h0, h1, h2⟩ := exists_full
    (fun C : TensCat k => ∃ e : ModuleCat.{u} k ≌ C.carrier, IsCocontinuousLinear k e.functor)
    ⟨CategoryTheory.Equivalence.refl, isCocontinuousLinear_id k⟩
    (fun {C D E} T ⟨a, ha⟩ ⟨b, hb⟩ => by
      have := ha.1
      have := ha.2.1
      have := hb.1
      have := hb.2.1
      obtain ⟨e, he, -⟩ := (isDeligneKellyProduct_curriedTensor_moduleCat k).exists_equivalence k
        (T.isDeligneKellyProduct.precomp_equivalence a b)
      exact ⟨e, he⟩)
  have hnot : ¬ S.obj (PrTensorLemmas.moduleBrTensCat k (k × k)).toTensCat := fun h => by
    obtain ⟨e, he⟩ := (h0 _).1 h
    exact PrTensorLemmas.not_exists_additive_equivalence_moduleCat_prod k ⟨e, he.1⟩
  exact ⟨S, h0, fun M => by rw [h1, h0, h0], fun f => by rw [h2, h0, h0], hnot,
    fun hS => hnot (hS ▸ trivial)⟩

/-- A class of 2-morphisms that is not closed under composition is not that of a
sub-3-category: no sub-3-category has, as its endomorphisms of the identity 1-morphism of the
category of vector spaces, exactly the bimodule functors that send the ground field `k` to
`kⁿ` for some `n ≤ 2`. Tensoring with `k²` is such a functor, and its composite with itself
sends `k` to a space of dimension `4`. -/
theorem not_exists_forall_two_iff_exists_le_two :
    ¬ ∃ S : SubTens k,
      ∀ f : BimodCatB.regular (BrTensCat.vect k).toTensCat ⟶
          BimodCatB.regular (BrTensCat.vect k).toTensCat,
        S.two f ↔ ∃ n ≤ 2, Nonempty
          (f.toBimoduleFunctor.toFunctor.obj (ModuleCat.of k k) ≅
            ModuleCat.of k (Fin n → k)) := by
  rintro ⟨S, h⟩
  have hV : S.two (BimodCatB.tensorRightHom (BrTensCat.vect k) (ModuleCat.of k (Fin 2 → k))) :=
    (h _).2 ⟨2, le_rfl, ⟨(TensorProduct.lid k (Fin 2 → k)).toModuleIso⟩⟩
  obtain ⟨n, hn, ⟨i⟩⟩ := (h _).1 (S.two_comp hV hV)
  have i' : ModuleCat.of k (TensorProduct k (TensorProduct k k (Fin 2 → k)) (Fin 2 → k)) ≅
      ModuleCat.of k (Fin n → k) := i
  have e := i'.toLinearEquiv.finrank_eq
  simp [Module.finrank_tensorProduct] at e
  omega

end Laws

/-! ### The cells of `RigidTens` -/

section Cells

variable (k) in
/-- The category of vector spaces satisfies the condition on the objects of `RigidTens`, and
its identity 1-morphism the condition on 1-morphisms. -/
theorem IsRigidTens.isObj_and_isOne_vect :
    IsRigidTens.IsObj (BrTensCat.vect k).toTensCat ∧
      IsRigidTens.IsOne (BimodCatB.regular (BrTensCat.vect k).toTensCat) :=
  ⟨PrTensorLemmas.isCpRigid_moduleCat k, hasEnoughCompactProjectives_moduleCat k⟩

variable (k) in
/-- The modules over a commutative `k`-algebra `R` satisfy the condition on the objects of
`RigidTens`, and their identity 1-morphism the condition on 1-morphisms, whatever `R` is:
the finitely generated projective modules have duals. -/
theorem IsRigidTens.isObj_and_isOne_moduleBrTensCat (R : Type u) [CommRing R] [Algebra k R] :
    IsRigidTens.IsObj (PrTensorLemmas.moduleBrTensCat k R).toTensCat ∧
      IsRigidTens.IsOne (BimodCatB.regular (PrTensorLemmas.moduleBrTensCat k R).toTensCat) :=
  ⟨PrTensorLemmas.isCpRigid_moduleCat_algebra k R,
    hasEnoughCompactProjectives_moduleCat_algebra k R⟩

variable (k) in
/-- The identity 1-morphism of the modules over the dual numbers `k[ε]` satisfies the
condition on the 1-morphisms of `RigidTens` and is not finite semisimple: enough compact
projectives do not ask for semisimplicity. -/
theorem IsRigidTens.isOne_and_not_isFiniteSemisimple_moduleBrTensCat_dualNumber :
    IsRigidTens.IsOne
        (BimodCatB.regular (PrTensorLemmas.moduleBrTensCat k (DualNumber k)).toTensCat) ∧
      ¬ IsFiniteSemisimple k
        (BimodCatB.regular (PrTensorLemmas.moduleBrTensCat k (DualNumber k)).toTensCat).carrier :=
  ⟨hasEnoughCompactProjectives_moduleCat_algebra k (DualNumber k),
    not_isFiniteSemisimple_moduleCat_dualNumber k⟩

variable (k) in
/-- The representations of the monoid with the two elements `1` and `0` have enough compact
projectives and fail the condition on the objects of `RigidTens`: a compact projective
object has no dual. As a bimodule category over themselves they satisfy the condition on
1-morphisms, which asks nothing of duals. -/
theorem IsRigidTens.not_isObj_and_isOne_repBrTensCat_withZero_unit :
    HasEnoughCompactProjectives k
        (PrTensorLemmas.repBrTensCat k (WithZero Unit)).toTensCat.carrier ∧
      ¬ IsRigidTens.IsObj (PrTensorLemmas.repBrTensCat k (WithZero Unit)).toTensCat ∧
      IsRigidTens.IsOne
        (BimodCatB.regular (PrTensorLemmas.repBrTensCat k (WithZero Unit)).toTensCat) :=
  ⟨PrTensorLemmas.hasEnoughCompactProjectives_action_withZero_unit k,
    not_isCpRigid_action_withZero_unit k,
    PrTensorLemmas.hasEnoughCompactProjectives_action_withZero_unit k⟩

/-- A tensor category that satisfies the condition on the objects of `RigidTens` has enough
compact projectives, and each of its compact projective objects has a right dual and a left
dual; so its identity 1-morphism satisfies the condition on 1-morphisms. -/
theorem IsRigidTens.IsObj.isOne_regular_and_nonempty_hasDual {C : TensCat k}
    (h : IsRigidTens.IsObj C) :
    IsRigidTens.IsOne (BimodCatB.regular C) ∧
      ∀ x : C.carrier, IsCompactProjective k x →
        Nonempty (HasRightDual x) ∧ Nonempty (HasLeftDual x) :=
  ⟨h.hasEnoughCompactProjectives, fun x hx =>
    ⟨h.hasRightDual_of_isCompactProjective x hx, h.hasLeftDual_of_isCompactProjective x hx⟩⟩

/-- The tensor categories under the objects and the 1-morphisms of `RigidBrTens` satisfy the
condition on the objects of `RigidTens`. -/
theorem IsRigidTens.isObj_of_isRigidBrTens {A B : BrTensCat k} (C : CentralAlg A B) :
    (SubBrTens.IsRigidBrTens.IsObj A → IsRigidTens.IsObj A.toTensCat) ∧
      (SubBrTens.IsRigidBrTens.IsOne C → IsRigidTens.IsObj C.toTensCat) :=
  ⟨fun h => h, fun h => h⟩

end Cells

/-! ### A sub-3-category that is `RigidTens` -/

section Sub

variable {S T : SubTens k}

/-- In `RigidTens` a tensor category is an object exactly when it is cp-rigid. -/
theorem IsRigidTens.obj_iff (hS : S.IsRigidTens) (C : TensCat k) :
    S.obj C ↔ IsCpRigid k C.carrier :=
  hS.1 C

/-- In `RigidTens` a bimodule category is a 1-morphism exactly when its source and its
target are cp-rigid and it has enough compact projectives. -/
theorem IsRigidTens.one_iff (hS : S.IsRigidTens) {C D : TensCat k} (M : BimodCatB C D) :
    S.one M ↔
      IsCpRigid k C.carrier ∧ IsCpRigid k D.carrier ∧ HasEnoughCompactProjectives k M.carrier :=
  ⟨fun h => ⟨(hS.1 C).1 (S.obj_source h), (hS.1 D).1 (S.obj_target h),
      (hS.2.1 M (S.obj_source h) (S.obj_target h)).1 h⟩,
    fun h => (hS.2.1 M ((hS.1 C).2 h.1) ((hS.1 D).2 h.2.1)).2 h.2.2⟩

/-- `RigidTens` is full on 2-morphisms: a bimodule functor is a 2-morphism exactly when its
source and its target are 1-morphisms. -/
theorem IsRigidTens.two_iff (hS : S.IsRigidTens) {C D : TensCat k} {M N : BimodCatB C D}
    (f : M ⟶ N) : S.two f ↔ S.one M ∧ S.one N :=
  ⟨fun h => ⟨S.one_source h, S.one_target h⟩, fun h => hS.2.2 f h.1 h.2⟩

/-- `RigidTens` is determined by its description: two sub-3-categories that both are
`RigidTens` are equal. -/
theorem IsRigidTens.unique (hS : S.IsRigidTens) (hT : T.IsRigidTens) : S = T := by
  have h₀ : ∀ C : TensCat k, S.obj C ↔ T.obj C := fun C => (hS.1 C).trans (hT.1 C).symm
  have h₁ : ∀ {C D : TensCat k} (M : BimodCatB C D), S.one M ↔ T.one M :=
    fun M => (hS.one_iff M).trans (hT.one_iff M).symm
  exact ext h₀ h₁ (fun f => by rw [hS.two_iff, hT.two_iff, h₁, h₁])

variable (k) in
/-- The modules over every commutative `k`-algebra `R` are an object of `RigidTens`, and their
identity 1-morphism and its identity functor are cells of it. -/
theorem IsRigidTens.obj_and_one_and_two_moduleBrTensCat (hS : S.IsRigidTens) (R : Type u)
    [CommRing R] [Algebra k R] :
    S.obj (PrTensorLemmas.moduleBrTensCat k R).toTensCat ∧
      S.one (BimodCatB.regular (PrTensorLemmas.moduleBrTensCat k R).toTensCat) ∧
      S.two (𝟙 (BimodCatB.regular (PrTensorLemmas.moduleBrTensCat k R).toTensCat)) :=
  have h := (hS.obj_iff _).2 (PrTensorLemmas.isCpRigid_moduleCat_algebra k R)
  ⟨h, S.one_regular h, S.two_id (S.one_regular h)⟩

/-- The representations of the monoid with the two elements `1` and `0` are an object of
`Tens` and not of `RigidTens`. -/
theorem IsRigidTens.not_obj_repBrTensCat_withZero_unit (hS : S.IsRigidTens) :
    ¬ S.obj (PrTensorLemmas.repBrTensCat k (WithZero Unit)).toTensCat :=
  fun h => not_isCpRigid_action_withZero_unit k ((hS.obj_iff _).1 h)

/-- The modules over `k[X]` on which `X` acts locally nilpotently are a bimodule category over
an object of `RigidTens` on both sides, and are not one of its 1-morphisms: they have no
enough compact projectives. -/
theorem IsRigidTens.obj_and_not_one_torsionBimod (hS : S.IsRigidTens) :
    S.obj (PrTensorLemmas.moduleBrTensCat k (Polynomial k)).toTensCat ∧
      ¬ S.one (PrTensorLemmas.torsionBimod k) :=
  ⟨(hS.obj_and_one_and_two_moduleBrTensCat k (Polynomial k)).1, fun h =>
    PrTensorLemmas.not_hasEnoughCompactProjectives_torsionBimod k ((hS.one_iff _).1 h).2.2⟩

/-- Tensoring with any vector space `V`, finite-dimensional or not, is a 2-morphism of
`RigidTens` from the identity 1-morphism of the category of vector spaces to itself. -/
theorem IsRigidTens.two_tensorRightHom (hS : S.IsRigidTens) (V : ModuleCat.{u} k) :
    S.two (BimodCatB.tensorRightHom (BrTensCat.vect k) V) :=
  (hS.two_iff _).2 ⟨(regular_vect S).2.1, (regular_vect S).2.1⟩

/-- `Tens` itself is not `RigidTens`. -/
theorem not_isRigidTens_top : ¬ (⊤ : SubTens k).IsRigidTens := fun h =>
  h.not_obj_repBrTensCat_withZero_unit trivial

/-- Brochier, Jordan and Snyder, Definition-Proposition 4.6: over every field exactly one
sub-3-category of `Tens` is `RigidTens`. -/
theorem IsRigidTens.existsUnique : ∃! S : SubTens k, S.IsRigidTens :=
  ⟨PrTensorLemmas.rigidTens k, PrTensorLemmas.isRigidTens_rigidTens k,
    fun _ hT => hT.unique (PrTensorLemmas.isRigidTens_rigidTens k)⟩

variable (k) in
/-- `RigidTens` has content with nothing assumed: there is such a sub-3-category; it contains
the modules over the dual numbers with their identity 1-morphism, and neither the
representations of the monoid `{1, 0}` nor the torsion bimodule category over `k[X]`. -/
theorem IsRigidTens.exists_obj_and_not_obj :
    ∃ S : SubTens k, S.IsRigidTens ∧
      S.obj (PrTensorLemmas.moduleBrTensCat k (DualNumber k)).toTensCat ∧
      S.one (BimodCatB.regular (PrTensorLemmas.moduleBrTensCat k (DualNumber k)).toTensCat) ∧
      ¬ S.obj (PrTensorLemmas.repBrTensCat k (WithZero Unit)).toTensCat ∧
      ¬ S.one (PrTensorLemmas.torsionBimod k) ∧ S ≠ ⊤ :=
  have h := PrTensorLemmas.isRigidTens_rigidTens k
  have h' := h.obj_and_one_and_two_moduleBrTensCat k (DualNumber k)
  ⟨_, h, h'.1, h'.2.1, h.not_obj_repBrTensCat_withZero_unit,
    h.obj_and_not_one_torsionBimod.2, fun e => not_isRigidTens_top (e ▸ h)⟩

/-- Closure under composition, with no sub-3-category assumed: over a cp-rigid tensor
category a composite of two bimodule categories with enough compact projectives has enough
compact projectives. -/
theorem IsRigidTens.isOne_composite {B C D : TensCat k} {M : BimodCatB B C}
    {N : BimodCatB C D} {Q : BimodCatB B D} (c : BimodCatB.Composite M N Q)
    (hB : IsRigidTens.IsObj B) (hC : IsRigidTens.IsObj C) (hD : IsRigidTens.IsObj D)
    (hM : IsRigidTens.IsOne M) (hN : IsRigidTens.IsOne N) : IsRigidTens.IsOne Q :=
  (PrTensorLemmas.isRigidTensOneCell_composite c ⟨hB, hC, hM⟩ ⟨hC, hD, hN⟩).2.2

/-- Closure under the monoidal product, with no sub-3-category assumed: a Deligne–Kelly
product of two cp-rigid tensor categories is cp-rigid. -/
theorem IsRigidTens.isObj_product {C D E : TensCat k} (P : TensCat.Product C D E)
    (hC : IsRigidTens.IsObj C) (hD : IsRigidTens.IsObj D) : IsRigidTens.IsObj E :=
  (PrTensorLemmas.rigidTens k).obj_product P hC hD

end Sub

end SubTens

end PrTensor
