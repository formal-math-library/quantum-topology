/-
Tests for sub-4-categories of the Morita 4-category of braided tensor categories.
-/
import Canon.Lemmas.PrTensor.CenteredZero
import Canon.Lemmas.PrTensor.CompactGenerators
import Canon.Lemmas.PrTensor.HCompositeScalar
import Canon.Lemmas.PrTensor.ModuleCells
import Canon.Lemmas.PrTensor.RightRestrictedRegular
import Canon.Lemmas.PrTensor.TensorHom
import Canon.Lemmas.PrTensor.UnitFunctor
import Canon.Lemmas.PrTensor.VectEquivalence
import Canon.PrTensor.CentralProduct.Sanity
import Canon.PrTensor.ExternalProduct.Sanity
import Canon.PrTensor.Fusion.Sanity
import Canon.PrTensor.InducedDiagram.Sanity
import Canon.PrTensor.SubBrTens

/-!
# Tests for sub-4-categories of the Morita theory of braided tensor categories

* `BrTens` itself, the largest sub-4-category `⊤`: every cell belongs to it, among them
  braided tensor categories that are not cp-rigid; a sub-4-category is given by its cells, and
  it is `BrTens` as soon as it contains every centered bimodule functor.
* The laws: every sub-4-category contains the unit cells, so none is without objects or
  without 1-, 2- or 3-morphisms; the cells around one of its 3-morphisms belong to it; two
  of its 3-morphisms induce a functor between composites, again one of its 3-morphisms; with the
  zero endofunctor of the vector spaces it contains those of all its objects, products of this
  one; the cells common to two sub-4-categories form a sub-4-category; every sub-4-category contains
  the Deligne–Kelly products of the category of vector spaces with itself, and the composites
  and the Deligne–Kelly products of its identity 1-morphism with itself. A class of braided
  tensor categories that contains the category of vector spaces and is closed under
  Deligne–Kelly products spans a full sub-4-category; the categories equivalent to the
  category of vector spaces give a proper one, without the modules over `k × k`. The
  endomorphisms of the unit 2-morphism that send `k` to `kⁿ` with `n ≤ 2` are the 3-morphisms
  of no sub-4-category: they are not closed under composition. Over the real numbers neither are
  the functors whose values generate their target, with all functors out of the braided tensor
  categories that contain a square root of `-1`: they are not closed under composition along an
  object. The functors whose values generate their target, between the centered bimodule
  categories over central algebras that their unit object generates, are those of a
  sub-4-category, which is full neither on 1-morphisms nor on 3-morphisms.
* `BrFus`: the four conditions of `PrTensor.SubBrTens.IsBrFus` on the modules over a
  commutative algebra `R`, which satisfy the condition on objects exactly when `R` is the
  ground field and whose identity 1-morphism satisfies the condition on 1-morphisms exactly
  when `R` is semisimple of finite dimension, so that `k × k` gives a multifusion category
  whose unit object is not simple, while the dual numbers and the rational functions fail
  all conditions; tensoring with a vector space satisfies the condition on 3-morphisms
  exactly when the space is finite-dimensional. A sub-4-category that is `BrFus` is
  determined by this: its cells are described without reference to it, two such are equal,
  it is not `BrTens`, its 1-morphisms with a simple unit object whose endomorphisms are the
  scalars are the fusion categories, it contains the representations of the group with two
  elements as a 1-morphism between vector spaces and not those of the monoid `{1, 0}`.
* `RigidBrTens`, the sub-4-category of the source, is not constructed: that its cells are
  closed under the composites and the products is the definition-proposition of Brochier,
  Jordan and Snyder. At most one sub-4-category has its cells, the cp-rigid braided tensor
  categories, the cp-rigid central algebras, the centered bimodule categories with enough
  compact projectives and all centered bimodule functors between them; such a one contains
  the modules over every commutative algebra with their identity cells, and not the
  representations of the monoid `{1, 0}`, so it is not `BrTens`; it is not `BrFus`, and it
  contains the objects and the 1-morphisms of `BrFus`.
-/

namespace PrTensor

universe u w

namespace BrTensCat

open CategoryTheory MonoidalCategory

variable {k : Type u} [Field k]

/-- The endomorphisms of the unit object of the families indexed by `I` of objects of a
braided tensor category are the families of endomorphisms of its unit object. -/
noncomputable def endUnitFamilyEquiv (A : BrTensCat k) [Limits.HasPullbacks A.carrier]
    (I : Type u) : End (𝟙_ (A.family I).carrier) ≃ₗ[k] (I → End (𝟙_ A.carrier)) where
  toFun η i := η.app ⟨i⟩
  invFun f := Discrete.natTrans fun i => f i.as
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := NatTrans.ext (funext fun ⟨_⟩ => rfl)
  right_inv _ := rfl

/-- The endomorphisms of the unit object of the families indexed by a finite type `I` have
dimension the number of elements of `I` times that of the endomorphisms of the unit object. -/
theorem finrank_end_unit_family (A : BrTensCat k) [Limits.HasPullbacks A.carrier] (I : Type u)
    [Fintype I] [Module.Finite k (End (𝟙_ A.carrier))] :
    Module.finrank k (End (𝟙_ (A.family I).carrier)) =
      Fintype.card I * Module.finrank k (End (𝟙_ A.carrier)) := by
  rw [(endUnitFamilyEquiv A I).finrank_eq, Module.finrank_pi_fintype]
  simp

end BrTensCat

namespace SubBrTens

open CategoryTheory MonoidalCategory

variable {k : Type u} [Field k]

/-! ### The Morita 4-category itself -/

section Top

variable {S T : SubBrTens k}

/-- Every braided tensor category is an object of `BrTens`, the largest sub-4-category. -/
theorem obj_top (X : BrTensCat k) : (⊤ : SubBrTens k).obj X :=
  trivial

/-- Every central algebra is a 1-morphism of `BrTens`. -/
theorem one_top {A B : BrTensCat k} (C : CentralAlg A B) : (⊤ : SubBrTens k).one C :=
  trivial

/-- Every centered bimodule category is a 2-morphism of `BrTens`. -/
theorem two_top {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D) :
    (⊤ : SubBrTens k).two M :=
  trivial

/-- Every centered bimodule functor is a 3-morphism of `BrTens`. -/
theorem three_top {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}
    (f : M ⟶ N) : (⊤ : SubBrTens k).three f :=
  trivial

/-- `BrTens` contains braided tensor categories that are not cp-rigid, such as the
representations of the monoid with the two elements `1` and `0`: it is larger than its part
of cp-rigid braided tensor categories. -/
theorem obj_top_repBrTensCat_withZero_unit :
    (⊤ : SubBrTens k).obj (PrTensorLemmas.repBrTensCat k (WithZero Unit)) ∧
      ¬ IsCpRigid k (PrTensorLemmas.repBrTensCat k (WithZero Unit)).carrier := by
  refine ⟨trivial, fun h => ?_⟩
  obtain ⟨X, hX, hr, -⟩ :=
    PrTensorLemmas.exists_isCompactProjective_isEmpty_hasDual_action_withZero_unit k
  exact hr.false (h.hasRightDual_of_isCompactProjective X hX).some

/-- The objects of `BrTens` are the braided tensor categories. -/
theorem bijective_val_obj_top :
    Function.Bijective (Subtype.val : (⊤ : SubBrTens k).Obj → BrTensCat k) :=
  ⟨Subtype.val_injective, fun X => ⟨⟨X, trivial⟩, rfl⟩⟩

/-- Two sub-4-categories with the same objects, 1-morphisms, 2-morphisms and 3-morphisms are
equal: a sub-4-category is given by its cells. -/
theorem ext (h₀ : ∀ X : BrTensCat k, S.obj X ↔ T.obj X)
    (h₁ : ∀ {A B : BrTensCat k} (C : CentralAlg A B), S.one C ↔ T.one C)
    (h₂ : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D),
      S.two M ↔ T.two M)
    (h₃ : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N),
      S.three f ↔ T.three f) : S = T := by
  obtain ⟨o, o1, o2, o3⟩ := S
  obtain ⟨p, p1, p2, p3⟩ := T
  have e0 : o = p := funext fun X => propext (h₀ X)
  have e1 : @o1 = @p1 := by funext A B C; exact propext (h₁ C)
  have e2 : @o2 = @p2 := by funext A B C D M; exact propext (h₂ M)
  have e3 : @o3 = @p3 := by funext A B C D M N f; exact propext (h₃ f)
  subst e0 e1 e2 e3
  rfl

/-- A sub-4-category is `BrTens` itself exactly when every centered bimodule functor is one
of its 3-morphisms: the sources and targets of its cells then give all 2-morphisms, all
1-morphisms and all objects. -/
theorem eq_top_iff_forall_three :
    S = ⊤ ↔ ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N),
      S.three f := by
  refine ⟨fun h _ _ _ _ _ _ f => h ▸ three_top f, fun h => ?_⟩
  have h2 : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D), S.two M :=
    fun M => S.two_source (h (𝟙 M))
  have h1 : ∀ {A B : BrTensCat k} (C : CentralAlg A B), S.one C :=
    fun C => S.one_source (h2 (CenteredBimod.regular C))
  have h0 : ∀ X : BrTensCat k, S.obj X := fun X => S.obj_source (h1 (CentralAlg.regular X))
  exact ext (fun X => ⟨fun _ => trivial, fun _ => h0 X⟩)
    (fun C => ⟨fun _ => trivial, fun _ => h1 C⟩) (fun M => ⟨fun _ => trivial, fun _ => h2 M⟩)
    (fun f => ⟨fun _ => trivial, fun _ => h f⟩)

/-- A sub-4-category is determined by its 3-morphisms: two sub-4-categories with the same
3-morphisms are equal. A centered bimodule category is a 2-morphism exactly when its identity
functor is a 3-morphism, a central algebra is a 1-morphism exactly when its identity
2-morphism is one, and a braided tensor category is an object exactly when its identity
1-morphism is one. -/
theorem eq_of_forall_three_iff
    (h : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N),
      S.three f ↔ T.three f) : S = T := by
  have h2 : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D),
      S.two M ↔ T.two M := fun M =>
    ⟨fun hM => T.two_source ((h (𝟙 M)).1 (S.three_id hM)),
      fun hM => S.two_source ((h (𝟙 M)).2 (T.three_id hM))⟩
  have h1 : ∀ {A B : BrTensCat k} (C : CentralAlg A B), S.one C ↔ T.one C := fun C =>
    ⟨fun hC => T.one_source ((h2 (CenteredBimod.regular C)).1 (S.two_regular hC)),
      fun hC => S.one_source ((h2 (CenteredBimod.regular C)).2 (T.two_regular hC))⟩
  have h0 : ∀ X : BrTensCat k, S.obj X ↔ T.obj X := fun X =>
    ⟨fun hX => T.obj_source ((h1 (CentralAlg.regular X)).1 (S.one_regular hX)),
      fun hX => S.obj_source ((h1 (CentralAlg.regular X)).2 (T.one_regular hX))⟩
  exact ext h0 h1 h2 h

end Top

/-! ### The laws of a sub-4-category -/

section Laws

variable (S T : SubBrTens k)

/-- Every sub-4-category contains the unit cells: the category of vector spaces, its
identity 1-morphism, the identity 2-morphism of that and its identity functor. -/
theorem regular_vect :
    S.obj (BrTensCat.vect k) ∧ S.one (CentralAlg.regular (BrTensCat.vect k)) ∧
      S.two (CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k))) ∧
      S.three (𝟙 (CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k)))) :=
  ⟨S.obj_vect, S.one_regular S.obj_vect, S.two_regular (S.one_regular S.obj_vect),
    S.three_id (S.two_regular (S.one_regular S.obj_vect))⟩

/-- No sub-4-category is without objects. -/
theorem not_exists_forall_not_obj : ¬ ∃ S : SubBrTens k, ∀ X : BrTensCat k, ¬ S.obj X :=
  fun ⟨S, h⟩ => h _ S.obj_vect

/-- No sub-4-category is without 1-morphisms: the identity 1-morphism of the category of
vector spaces is one. -/
theorem not_exists_forall_not_one :
    ¬ ∃ S : SubBrTens k, ∀ {A B : BrTensCat k} (C : CentralAlg A B), ¬ S.one C :=
  fun ⟨S, h⟩ => h _ (regular_vect S).2.1

/-- No sub-4-category is without 2-morphisms: the identity 2-morphism of the identity
1-morphism of the category of vector spaces is one. -/
theorem not_exists_forall_not_two :
    ¬ ∃ S : SubBrTens k, ∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D),
      ¬ S.two M :=
  fun ⟨S, h⟩ => h _ (regular_vect S).2.2.1

/-- No sub-4-category is without 3-morphisms: the identity functors of its 2-morphisms are
3-morphisms. -/
theorem not_exists_forall_not_three :
    ¬ ∃ S : SubBrTens k, ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}
      (f : M ⟶ N), ¬ S.three f :=
  fun ⟨S, h⟩ => h _ (regular_vect S).2.2.2

/-- The cells around a 3-morphism of a sub-4-category are cells of it: its source and its
target, their source and their target, and the two objects. -/
theorem two_and_one_and_obj_of_three {A B : BrTensCat k} {C D : CentralAlg A B}
    {M N : CenteredBimod C D} {f : M ⟶ N} (hf : S.three f) :
    S.two M ∧ S.two N ∧ S.one C ∧ S.one D ∧ S.obj A ∧ S.obj B :=
  ⟨S.two_source hf, S.two_target hf, S.one_source (S.two_source hf),
    S.one_target (S.two_source hf), S.obj_source (S.one_source (S.two_source hf)),
    S.obj_target (S.one_source (S.two_source hf))⟩

/-- In a sub-4-category a composite of three 3-morphisms is a 3-morphism. -/
theorem three_comp_comp {X Y : S.Obj} {C D : S.One X Y} {M N P Q : S.Two C D}
    (f : S.Three M N) (g : S.Three N P) (e : S.Three P Q) : S.three ((f.1 ≫ g.1) ≫ e.1) :=
  S.three_comp (S.three_comp f.2 g.2) e.2

/-- A sub-4-category is closed under the composition of 3-morphisms along a 1-morphism, and
the composite exists: two 3-morphisms of `S` between composable 2-morphisms induce a functor
between any composites of these, and that functor is a 3-morphism of `S`. -/
theorem exists_three_induced {X Y : BrTensCat k} {C D E : CentralAlg X Y}
    {M M' : CenteredBimod C D} {N N' : CenteredBimod D E} {Q Q' : CenteredBimod C E}
    (c : CenteredBimod.Composite M N Q) (c' : CenteredBimod.Composite M' N' Q') {f : M ⟶ M'}
    {g : N ⟶ N'} (hf : S.three f) (hg : S.three g) :
    ∃ h : Q ⟶ Q', CenteredBimod.IsInducedFunctor c c' f g h ∧ S.three h :=
  (PrTensorLemmas.exists_isInducedFunctor c c' f g).elim fun h hh =>
    ⟨h, hh, S.three_induced c c' hh hf hg⟩

/-- A sub-4-category is closed under the monoidal product of 3-morphisms: if it contains the
zero endofunctor of the identity 2-morphism of the category of vector spaces, it contains that
of the identity 2-morphism of each of its objects, which is its product with an identity
functor. -/
theorem three_zeroCenteredHom_regular {X : BrTensCat k} (hX : S.obj X)
    (h : S.three (PrTensorLemmas.zeroCenteredHom
      (CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k)))
      (CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k))))) :
    S.three (PrTensorLemmas.zeroCenteredHom (CenteredBimod.regular (CentralAlg.regular X))
      (CenteredBimod.regular (CentralAlg.regular X))) := by
  obtain ⟨T⟩ := BrTensCat.nonempty_product_vect X
  let P := CenteredBimod.Product.regular (CentralAlg.Product.regular T)
  have hz := PrTensorLemmas.isZero_zeroCenteredHom_obj
    (CenteredBimod.regular (CentralAlg.regular X)) (CenteredBimod.regular (CentralAlg.regular X))
  refine S.three_product P P ?_ h (S.three_id (S.two_regular (S.one_regular hX)))
  refine ⟨fun m n => (hz _).iso ?_, fun _ _ => (hz _).eq_of_src _ _,
    fun _ _ _ _ => (hz _).eq_of_src _ _, fun _ _ _ _ => (hz _).eq_of_src _ _⟩
  have := (P.toExternalProduct.isDeligneKellyProduct.isCocontinuousBilinear.2 n).1
  exact (P.toExternalProduct.functor.flip.obj n).map_isZero
    (PrTensorLemmas.isZero_zeroCenteredHom_obj _ _ m)

/-- The cells common to two sub-4-categories form a sub-4-category. -/
theorem exists_inf :
    ∃ U : SubBrTens k, (∀ X : BrTensCat k, U.obj X ↔ S.obj X ∧ T.obj X) ∧
      (∀ {A B : BrTensCat k} (C : CentralAlg A B), U.one C ↔ S.one C ∧ T.one C) ∧
      (∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D),
        U.two M ↔ S.two M ∧ T.two M) ∧
      ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N),
        U.three f ↔ S.three f ∧ T.three f :=
  ⟨{ obj := fun X => S.obj X ∧ T.obj X
     one := fun C => S.one C ∧ T.one C
     two := fun M => S.two M ∧ T.two M
     three := fun f => S.three f ∧ T.three f
     obj_source := fun h => ⟨S.obj_source h.1, T.obj_source h.2⟩
     obj_target := fun h => ⟨S.obj_target h.1, T.obj_target h.2⟩
     one_source := fun h => ⟨S.one_source h.1, T.one_source h.2⟩
     one_target := fun h => ⟨S.one_target h.1, T.one_target h.2⟩
     two_source := fun h => ⟨S.two_source h.1, T.two_source h.2⟩
     two_target := fun h => ⟨S.two_target h.1, T.two_target h.2⟩
     obj_vect := ⟨S.obj_vect, T.obj_vect⟩
     obj_product := fun P hX hY => ⟨S.obj_product P hX.1 hY.1, T.obj_product P hX.2 hY.2⟩
     one_regular := fun hX => ⟨S.one_regular hX.1, T.one_regular hX.2⟩
     one_composite := fun c hC hD =>
       ⟨S.one_composite c hC.1 hD.1, T.one_composite c hC.2 hD.2⟩
     one_product := fun P hC hC' => ⟨S.one_product P hC.1 hC'.1, T.one_product P hC.2 hC'.2⟩
     two_regular := fun hC => ⟨S.two_regular hC.1, T.two_regular hC.2⟩
     two_composite := fun c hM hN =>
       ⟨S.two_composite c hM.1 hN.1, T.two_composite c hM.2 hN.2⟩
     two_hcomposite := fun c hM hN =>
       ⟨S.two_hcomposite c hM.1 hN.1, T.two_hcomposite c hM.2 hN.2⟩
     two_product := fun P hM hM' => ⟨S.two_product P hM.1 hM'.1, T.two_product P hM.2 hM'.2⟩
     three_id := fun hM => ⟨S.three_id hM.1, T.three_id hM.2⟩
     three_comp := fun hf hg => ⟨S.three_comp hf.1 hg.1, T.three_comp hf.2 hg.2⟩
     three_induced := fun c c' => fun hh hf hg =>
       ⟨S.three_induced c c' hh hf.1 hg.1, T.three_induced c c' hh hf.2 hg.2⟩
     three_hinduced := fun c c' => fun hh hf hg =>
       ⟨S.three_hinduced c c' hh hf.1 hg.1, T.three_hinduced c c' hh hf.2 hg.2⟩
     three_product := fun E E' => fun hh hf hf' =>
       ⟨S.three_product E E' hh hf.1 hf'.1, T.three_product E E' hh hf.2 hf'.2⟩ },
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- Every sub-4-category contains every Deligne–Kelly product of the category of vector
spaces with itself, and the identity 1-morphism of such a product. -/
theorem one_regular_of_product_vect {Q : BrTensCat k}
    (P : BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k) Q) :
    S.obj Q ∧ S.one (CentralAlg.regular Q) :=
  ⟨S.obj_product P S.obj_vect S.obj_vect, S.one_regular (S.obj_product P S.obj_vect S.obj_vect)⟩

/-- Every sub-4-category contains every composite of the identity 1-morphism of the category
of vector spaces with itself, and every Deligne–Kelly product of it with itself. -/
theorem one_of_composite_of_product_regular_vect
    {E : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)}
    (c : CentralAlg.Composite (CentralAlg.regular (BrTensCat.vect k))
      (CentralAlg.regular (BrTensCat.vect k)) E)
    {XX YY : BrTensCat k} {PX : BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k) XX}
    {PY : BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k) YY} {F : CentralAlg XX YY}
    (p : CentralAlg.Product (CentralAlg.regular (BrTensCat.vect k))
      (CentralAlg.regular (BrTensCat.vect k)) PX PY F) :
    S.one E ∧ S.one F :=
  ⟨S.one_composite c (S.one_regular S.obj_vect) (S.one_regular S.obj_vect),
    S.one_product p (S.one_regular S.obj_vect) (S.one_regular S.obj_vect)⟩

/-- The closure of a sub-4-category under the product of objects does not depend on the
order of the two factors: a presentation of a product `Q` of two of its objects `X` and `Y`
is, with the variables exchanged, a presentation of `Q` as a product of `Y` and `X`, and the
sub-4-category contains `Q` and its identity 1-morphism. -/
theorem exists_product_swap_and_one_regular {X Y Q : BrTensCat k}
    (P : BrTensCat.Product X Y Q) (hX : S.obj X) (hY : S.obj Y) :
    (∃ P' : BrTensCat.Product Y X Q, ∀ (y : Y.carrier) (x : X.carrier),
      P'.functor.obj (y, x) = P.functor.obj (x, y)) ∧
      S.obj Q ∧ S.one (CentralAlg.regular Q) :=
  ⟨BrTensCat.Product.exists_swap P, S.obj_product P hX hY,
    S.one_regular (S.obj_product P hX hY)⟩

/-- A sub-4-category is replete on objects: a braided tensor category that is equivalent to
one of its objects, by an equivalence of categories whose functor is additive, linear and
braided monoidal, is an object of it. -/
theorem obj_of_braided_equivalence {X P : BrTensCat k} (hX : S.obj X)
    (e : X.carrier ≌ P.carrier) [e.functor.Additive] [e.functor.Linear k]
    [e.functor.Braided] : S.obj P := by
  obtain ⟨T⟩ := BrTensCat.nonempty_product_vect X
  obtain ⟨T', -⟩ := T.exists_comp_equivalence e
  exact S.obj_product T' S.obj_vect hX

variable (k) in
/-- A class of braided tensor categories that is not closed under Deligne–Kelly products is
not the class of objects of a sub-4-category: no sub-4-category has as objects exactly the
braided tensor categories in which the endomorphisms of the unit object form a space of
dimension at most `2`. The pairs of vector spaces are such a category, and a product of two
copies of it, the quadruples of vector spaces, is not. -/
theorem not_exists_forall_obj_iff_finrank_end_unit_le_two :
    ¬ ∃ S : SubBrTens k, ∀ X : BrTensCat k,
      S.obj X ↔ Module.finrank k (End (𝟙_ X.carrier)) ≤ 2 := by
  rintro ⟨S, h⟩
  have e₁ : Module.finrank k (End (𝟙_ (BrTensCat.vect k).carrier)) = 1 :=
    (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ (ModuleCat.{u} k))))
      (bijective_algebraMap_end_unit_moduleCat k)).finrank_eq.symm.trans (Module.finrank_self k)
  have : Module.Finite k (End (𝟙_ (BrTensCat.vect k).carrier)) :=
    Module.finite_of_finrank_pos (by rw [e₁]; exact one_pos)
  have e₂ := BrTensCat.finrank_end_unit_family (BrTensCat.vect k) (ULift.{u} Bool)
  rw [e₁] at e₂
  have : Module.Finite k (End (𝟙_ ((BrTensCat.vect k).family (ULift.{u} Bool)).carrier)) :=
    Module.finite_of_finrank_pos (by rw [e₂]; simp)
  have e₃ := BrTensCat.finrank_end_unit_family ((BrTensCat.vect k).family (ULift.{u} Bool))
    (ULift.{u} Bool)
  rw [e₂] at e₃
  have hA : S.obj ((BrTensCat.vect k).family (ULift.{u} Bool)) := (h _).2 (by rw [e₂]; simp)
  obtain ⟨T, -⟩ := BrTensCat.exists_product_family_family k (ULift.{u} Bool) (ULift.{u} Bool)
  have hQ := (h _).1 (S.obj_product T hA hA)
  rw [e₃] at hQ
  simp at hQ

/-- A class of braided tensor categories that contains the category of vector spaces and is
closed under Deligne–Kelly products spans a full sub-4-category: its cells are all the
cells of `BrTens` between objects of the class. -/
theorem exists_full (P : BrTensCat k → Prop) (hv : P (BrTensCat.vect k))
    (hp : ∀ {X Y Z : BrTensCat k}, BrTensCat.Product X Y Z → P X → P Y → P Z) :
    ∃ S : SubBrTens k, (∀ X : BrTensCat k, S.obj X ↔ P X) ∧
      (∀ {A B : BrTensCat k} (C : CentralAlg A B), S.one C ↔ P A ∧ P B) ∧
      (∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D),
        S.two M ↔ P A ∧ P B) ∧
      ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N),
        S.three f ↔ P A ∧ P B :=
  ⟨{ obj := P
     one := fun {A B} _ => P A ∧ P B
     two := fun {A B} _ _ _ => P A ∧ P B
     three := fun {A B} _ _ _ _ _ => P A ∧ P B
     obj_source := fun h => h.1
     obj_target := fun h => h.2
     one_source := fun h => h
     one_target := fun h => h
     two_source := fun h => h
     two_target := fun h => h
     obj_vect := hv
     obj_product := fun T hX hY => hp T hX hY
     one_regular := fun hX => ⟨hX, hX⟩
     one_composite := fun _ hC hD => ⟨hC.1, hD.2⟩
     one_product := fun {_ _ _ _ _ _ _ _ PX PY _} _ hC hC' =>
       ⟨hp PX hC.1 hC'.1, hp PY hC.2 hC'.2⟩
     two_regular := fun hC => hC
     two_composite := fun _ hM _ => hM
     two_hcomposite := fun _ hM hN => ⟨hM.1, hN.2⟩
     two_product := fun {_ _ _ _ _ _ _ _ _ _ _ _ PX PY _ _ _ _ _} _ hM hM' =>
       ⟨hp PX hM.1 hM'.1, hp PY hM.2 hM'.2⟩
     three_id := fun hM => hM
     three_comp := fun hf _ => hf
     three_induced := fun _ _ => fun _ hf _ => hf
     three_hinduced := fun _ _ => fun _ hf hg => ⟨hf.1, hg.2⟩
     three_product := fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ PX PY _ _ _ _ _ _} _ _ => fun _ hf hf' =>
       ⟨hp PX hf.1 hf'.1, hp PY hf.2 hf'.2⟩ },
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- A proper sub-4-category: the braided tensor categories whose category is equivalent to
the category of vector spaces by a cocontinuous linear functor, with all the cells of
`BrTens` between them. A Deligne–Kelly product of two such categories is such a category.
The modules over `k × k` are not an object of it, so it is not `BrTens`. -/
theorem exists_obj_iff_equivalence_moduleCat :
    ∃ S : SubBrTens k,
      (∀ X : BrTensCat k, S.obj X ↔
        ∃ e : ModuleCat.{u} k ≌ X.carrier, IsCocontinuousLinear k e.functor) ∧
      (∀ {A B : BrTensCat k} (C : CentralAlg A B), S.one C ↔ S.obj A ∧ S.obj B) ∧
      (∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D),
        S.two M ↔ S.obj A ∧ S.obj B) ∧
      (∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N),
        S.three f ↔ S.obj A ∧ S.obj B) ∧
      ¬ S.obj (PrTensorLemmas.moduleBrTensCat k (k × k)) ∧ S ≠ ⊤ := by
  obtain ⟨S, h0, h1, h2, h3⟩ := exists_full
    (fun X : BrTensCat k => ∃ e : ModuleCat.{u} k ≌ X.carrier, IsCocontinuousLinear k e.functor)
    ⟨CategoryTheory.Equivalence.refl, isCocontinuousLinear_id k⟩
    (fun {X Y Z} T ⟨a, ha⟩ ⟨b, hb⟩ => by
      have := ha.1
      have := ha.2.1
      have := hb.1
      have := hb.2.1
      obtain ⟨e, he, -⟩ := (isDeligneKellyProduct_curriedTensor_moduleCat k).exists_equivalence k
        (T.isDeligneKellyProduct.precomp_equivalence a b)
      exact ⟨e, he⟩)
  have hnot : ¬ S.obj (PrTensorLemmas.moduleBrTensCat k (k × k)) := fun h => by
    obtain ⟨e, he⟩ := (h0 _).1 h
    exact PrTensorLemmas.not_exists_additive_equivalence_moduleCat_prod k ⟨e, he.1⟩
  exact ⟨S, h0, fun C => by rw [h1, h0, h0], fun M => by rw [h2, h0, h0],
    fun f => by rw [h3, h0, h0], hnot, fun hS => hnot (hS ▸ trivial)⟩

variable (k) in
/-- A second proper sub-4-category: the symmetric braided tensor categories, those whose
double braiding is the identity, with all the cells of `BrTens` between them. A Deligne–Kelly
product of two symmetric braided tensor categories is symmetric. When `2 ≠ 0` in `k`, the
representations of the Klein four-group with the twisted braiding are not an object of
it. -/
theorem exists_obj_iff_symmetric [NeZero (2 : k)] :
    ∃ S : SubBrTens k,
      (∀ X : BrTensCat k, S.obj X ↔
        ∀ x y : X.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y)) ∧
      (∀ {A B : BrTensCat k} (C : CentralAlg A B), S.one C ↔ S.obj A ∧ S.obj B) ∧
      ¬ S.obj (PrTensorLemmas.kleinBrTensCat k) ∧ S ≠ ⊤ := by
  obtain ⟨S, h0, h1, -, -⟩ := exists_full
    (fun X : BrTensCat k => ∀ x y : X.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y))
    (fun (x y : ModuleCat.{u} k) => SymmetricCategory.symmetry x y)
    (fun T hX hY => T.symmetric hX hY)
  have hnot : ¬ S.obj (PrTensorLemmas.kleinBrTensCat k) := fun h =>
    PrTensorLemmas.kleinBraiding_not_symmetric k ((h0 _).1 h _ _)
  exact ⟨S, h0, fun C => by rw [h1, h0, h0], hnot, fun hS => hnot (hS ▸ trivial)⟩

/-- A class of 3-morphisms that is not closed under composition is not that of a
sub-4-category: no sub-4-category has, as its endomorphisms of the identity 2-morphism of
the identity 1-morphism of the category of vector spaces, exactly the centered bimodule
functors that send the ground field `k` to `kⁿ` for some `n ≤ 2`. Tensoring with `k²` is
such a functor, and its composite with itself sends `k` to a space of dimension `4`. -/
theorem not_exists_forall_three_iff_exists_le_two :
    ¬ ∃ S : SubBrTens k,
      ∀ f : CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k)) ⟶
          CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k)),
        S.three f ↔ ∃ n ≤ 2, Nonempty
          (f.toHom.toBimoduleFunctor.toFunctor.obj (ModuleCat.of k k) ≅
            ModuleCat.of k (Fin n → k)) := by
  rintro ⟨S, h⟩
  have hV : S.three (PrTensorLemmas.tensorCenteredHom (ModuleCat.of k (Fin 2 → k))) :=
    (h _).2 ⟨2, le_rfl, ⟨(TensorProduct.lid k (Fin 2 → k)).toModuleIso⟩⟩
  obtain ⟨n, hn, ⟨i⟩⟩ := (h _).1 (S.three_comp hV hV)
  have i' : ModuleCat.of k (TensorProduct k (TensorProduct k k (Fin 2 → k)) (Fin 2 → k)) ≅
      ModuleCat.of k (Fin n → k) := i
  have e := i'.toLinearEquiv.finrank_eq
  simp [Module.finrank_tensorProduct] at e
  omega

attribute [local instance] CenteredBimod.leftAction CenteredBimod.rightAction in
/-- A class of 3-morphisms that is not closed under composition along an object is not that of a
sub-4-category. Over the real numbers no sub-4-category has as its 3-morphisms exactly the
centered bimodule functors, over objects `A` and `B`, for which the unit object of `A` has an
endomorphism of square `-1` or whose values generate their target: a cocontinuous linear functor
to vector spaces that vanishes on them is zero. The identity functor of the complex vector
spaces, as a central algebra from the real to the complex vector spaces, is such a functor, and
so is the zero endofunctor of the identity 2-morphism of the complex vector spaces; on the
composite along the complex vector spaces they induce the zero functor, which is not. -/
theorem not_exists_forall_three_iff_sq_eq_neg_one_or_generates :
    ¬ ∃ S : SubBrTens ℝ, ∀ {A B : BrTensCat ℝ} {C D : CentralAlg A B} {M N : CenteredBimod C D}
      (f : M ⟶ N),
      S.three f ↔ (∃ i : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier, i ≫ i = -𝟙 (𝟙_ A.carrier)) ∨
        ∀ H : N.carrier ⥤ ModuleCat.{0} ℝ, IsCocontinuousLinear ℝ H →
          (∀ m, Limits.IsZero (H.obj (f.toHom.toBimoduleFunctor.toFunctor.obj m))) →
            ∀ n, Limits.IsZero (H.obj n) := by
  rintro ⟨S, h⟩
  have hp := PrTensorLemmas.isPrTensor_moduleCat_algebra ℝ ℂ
  have := hp.monoidalPreadditiveB
  have := hp.monoidalLinear
  have := hp.preservesColimits_tensorRight
  have hJ : IsCocontinuousLinear ℝ (PrTensorLemmas.unitFunctor ℝ (ModuleCat.{0} ℂ)) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  let B := PrTensorLemmas.moduleBrTensCat ℝ ℂ
  let C : CentralAlg (BrTensCat.vect ℝ) B := @PrTensorLemmas.targetCentralAlg _ _
    (BrTensCat.vect ℝ) B _ (PrTensorLemmas.unitFunctorBraided ℝ (ModuleCat.{0} ℂ)) hJ
  let c := PrTensorLemmas.hcompositeRegular
    (CentralAlg.Composite.rightUnit C (CentralAlg.Regular.canonical B))
  have hz := PrTensorLemmas.isZero_zeroCenteredHom_obj (CenteredBimod.regular C)
    (CenteredBimod.regular C)
  have hc : CenteredBimod.IsHInducedFunctor c c (𝟙 _) (PrTensorLemmas.zeroCenteredHom _ _)
      (PrTensorLemmas.zeroCenteredHom _ _) := by
    refine ⟨fun m n => (hz _).iso ?_, fun _ _ => (hz _).eq_of_src _ _,
      fun _ _ _ => (hz _).eq_of_src _ _, fun _ _ _ _ => (hz _).eq_of_src _ _,
      fun _ _ _ _ => (hz _).eq_of_src _ _⟩
    have := (c.functor.isRightExactBilinear.1 m).1
    exact (c.functor.functor.obj m).map_isZero (PrTensorLemmas.isZero_zeroCenteredHom_obj _ _ n)
  have hi : ∃ i : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ), i ≫ i = -𝟙 _ := by
    refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ ℂ Complex.I),
      ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
    refine (?_ : ((1 : ℂ) • Complex.I) • Complex.I = -(1 : ℂ)).trans ?_
    · simp
    · rw [ModuleCat.hom_neg]
      rfl
  obtain ⟨i, hi⟩ | h₀ := (h _).1 (S.three_hinduced c c hc ((h _).2 (Or.inr fun _ _ h₀ => h₀))
    ((h _).2 (Or.inl hi)))
  · let j : ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℝ := i
    have h₁ : j ≫ j = -𝟙 _ := hi
    have h₂ : j.hom (j.hom 1) = -1 := by
      simpa using congrArg (fun f : ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℝ => f.hom (1 : ℝ)) h₁
    have h₃ : j.hom (j.hom 1) = j.hom 1 * j.hom 1 := by
      conv_lhs => rw [← mul_one (j.hom 1), ← smul_eq_mul, map_smul, smul_eq_mul]
    nlinarith [mul_self_nonneg (j.hom (1 : ℝ))]
  · let H := (linearCoyoneda ℝ (ModuleCat.{0} ℂ)).obj (Opposite.op (ModuleCat.of ℂ ℂ))
    have hH : IsCocontinuousLinear ℝ H := PrTensorLemmas.isCocontinuousLinear_linearCoyoneda ℝ
      (PrTensorLemmas.preservesColimits_linearCoyoneda_regular ℝ ℂ)
    have := hH.1
    have h₁ : 𝟙 (ModuleCat.of ℂ ℂ) = 0 := (ModuleCat.subsingleton_of_isZero
      (h₀ H hH (fun m => H.map_isZero (hz m)) (ModuleCat.of ℂ ℂ))).elim _ _
    simpa using congrArg (fun f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ => f.hom (1 : ℂ)) h₁

end Laws

/-! ### A sub-4-category that is full neither on 1-morphisms nor on 3-morphisms -/

section Generates

open Limits

variable {M N P : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [Category.{u} N]
  [Preadditive N] [Linear k N] [Category.{u} P] [Preadditive P] [Linear k P]
  {H : P ⥤ ModuleCat.{u} k}

/-- Let a functor `(m, n) ↦ m ⊠ n` be linear and cocontinuous in each variable, let the objects
`x i` generate `M` and the objects `y j` generate `N`, in the sense that a cocontinuous linear
functor to vector spaces that vanishes on them is zero. Then a cocontinuous linear functor to
vector spaces that vanishes on the objects `x i ⊠ y j` vanishes on all `m ⊠ n`. -/
theorem isZero_obj_obj_of_generates {T : M ⥤ N ⥤ P} (hT : IsCocontinuousBilinear k T)
    {I J : Type*} {x : I → M} {y : J → N}
    (hx : ∀ F : M ⥤ ModuleCat.{u} k, IsCocontinuousLinear k F →
      (∀ i, IsZero (F.obj (x i))) → ∀ m, IsZero (F.obj m))
    (hy : ∀ F : N ⥤ ModuleCat.{u} k, IsCocontinuousLinear k F →
      (∀ j, IsZero (F.obj (y j))) → ∀ n, IsZero (F.obj n))
    (hH : IsCocontinuousLinear k H) (h : ∀ i j, IsZero (H.obj ((T.obj (x i)).obj (y j))))
    (m : M) (n : N) : IsZero (H.obj ((T.obj m).obj n)) :=
  hy (T.obj m ⋙ H) ((hT.1 m).comp k hH)
    (fun j => hx (T.flip.obj (y j) ⋙ H) ((hT.2 _).comp k hH) (fun i => h i j) m) n

/-- A cocontinuous linear functor to vector spaces that vanishes on the objects `m ⊠ n` of a
Deligne–Kelly product is zero. -/
theorem isZero_obj_of_isDeligneKellyProduct {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T)
    (hH : IsCocontinuousLinear k H) (h : ∀ m n, IsZero (H.obj ((T.obj m).obj n))) (p : P) :
    IsZero (H.obj p) := by
  have := PrTensorLemmas.isLocallyPresentable_moduleCat k
  have h₁ : 𝟙 H = 0 := hT.natTrans_ext hH hH fun m n => (h m n).eq_of_src _ _
  exact (IsZero.iff_id_eq_zero _).2 (congrArg (fun t => t.app p) h₁)

/-- A cocontinuous linear functor to vector spaces that vanishes on the objects `m ⊠ n` of a
relative Deligne–Kelly product is zero. -/
theorem isZero_obj_of_isRelativeDeligneKellyProduct {A : Type (u + 1)} [Category.{u} A]
    {_ : MonoidalCategory A} {_ : MonoidalRightAction A M} {_ : MonoidalLeftAction A N}
    {T : TensorCat.BalancedFunctor k A M N P} (hT : IsRelativeDeligneKellyProduct k T)
    (hH : IsCocontinuousLinear k H) (h : ∀ m n, IsZero (H.obj ((T.functor.obj m).obj n)))
    (p : P) : IsZero (H.obj p) := by
  have := PrTensorLemmas.isLocallyPresentable_moduleCat k
  have h₁ : 𝟙 H = 0 := hT.natTrans_ext_balanced hH hH fun m n => (h m n).eq_of_src _ _
  exact (IsZero.iff_id_eq_zero _).2 (congrArg (fun t => t.app p) h₁)

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal CenteredBimod.leftAction CenteredBimod.rightAction in
/-- A sub-4-category that is full neither on 1-morphisms nor on 3-morphisms. A family of objects
generates a category when a cocontinuous linear functor from it to vector spaces that vanishes on
the family is zero. The objects are the braided tensor categories generated by their unit object,
the 1-morphisms the central algebras between them generated by their unit object, the 2-morphisms
all centered bimodule categories between those, and the 3-morphisms the centered bimodule functors
whose values generate their target. The representations of the monoid `{1, 0}`, as a central
algebra over the vector spaces on both sides, are not one of its 1-morphisms, although their
source and their target are objects; and the zero endofunctor of its identity 2-morphism of the
vector spaces is not one of its 3-morphisms, although it is a composite of the identity functor, a
3-morphism, with a functor. -/
theorem exists_forall_iff_generates :
    ∃ S : SubBrTens k,
      (∀ X : BrTensCat k, S.obj X ↔ ∀ H : X.carrier ⥤ ModuleCat.{u} k,
        IsCocontinuousLinear k H → IsZero (H.obj (𝟙_ X.carrier)) → ∀ x, IsZero (H.obj x)) ∧
      (∀ {A B : BrTensCat k} (C : CentralAlg A B), S.one C ↔ S.obj A ∧ S.obj B ∧
        ∀ H : C.carrier ⥤ ModuleCat.{u} k, IsCocontinuousLinear k H →
          IsZero (H.obj (𝟙_ C.carrier)) → ∀ x, IsZero (H.obj x)) ∧
      (∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D),
        S.two M ↔ S.one C ∧ S.one D) ∧
      (∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N),
        S.three f ↔ S.two M ∧ S.two N ∧ ∀ H : N.carrier ⥤ ModuleCat.{u} k,
          IsCocontinuousLinear k H →
            (∀ m, IsZero (H.obj (f.toHom.toBimoduleFunctor.toFunctor.obj m))) →
              ∀ n, IsZero (H.obj n)) ∧
      ¬ S.one (PrTensorLemmas.repVectCentralAlg k (WithZero Unit)) ∧
      ¬ S.three (PrTensorLemmas.zeroCenteredHom
        (CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k)))
        (CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k)))) := by
  let U : BrTensCat k → Prop := fun X => ∀ H : X.carrier ⥤ ModuleCat.{u} k,
    IsCocontinuousLinear k H → IsZero (H.obj (𝟙_ X.carrier)) → ∀ x, IsZero (H.obj x)
  let V : ∀ {A B : BrTensCat k}, CentralAlg A B → Prop := fun {A B} C => U A ∧ U B ∧
    ∀ H : C.carrier ⥤ ModuleCat.{u} k, IsCocontinuousLinear k H →
      IsZero (H.obj (𝟙_ C.carrier)) → ∀ x, IsZero (H.obj x)
  have hU : ∀ {X Y P : BrTensCat k}, BrTensCat.Product X Y P → U X → U Y → U P :=
    fun {X Y P} T hX hY H hH h =>
      isZero_obj_of_isDeligneKellyProduct T.isDeligneKellyProduct hH
        (isZero_obj_obj_of_generates T.isDeligneKellyProduct.isCocontinuousBilinear
          (x := fun _ : Unit => 𝟙_ X.carrier) (y := fun _ : Unit => 𝟙_ Y.carrier)
          (fun F hF h => hX F hF (h ())) (fun F hF h => hY F hF (h ())) hH fun _ _ =>
            h.of_iso (H.mapIso (Functor.Monoidal.εIso T.functor).symm))
  have hV : ∀ {X Y Z : BrTensCat k} {C : CentralAlg X Y} {D : CentralAlg Y Z}
      {E : CentralAlg X Z}, CentralAlg.Composite C D E → V C → V D → V E :=
    fun {X Y Z C D E} c hC hD => ⟨hC.1, hD.2.1, fun H hH h =>
      isZero_obj_of_isRelativeDeligneKellyProduct c.isRelativeDeligneKellyProduct hH
        (isZero_obj_obj_of_generates c.isRelativeDeligneKellyProduct.isCocontinuousBilinear
          (x := fun _ : Unit => 𝟙_ C.carrier) (y := fun _ : Unit => 𝟙_ D.carrier)
          (fun F hF h => hC.2.2 F hF (h ())) (fun F hF h => hD.2.2 F hF (h ())) hH fun _ _ =>
            h.of_iso (H.mapIso
              (Functor.Monoidal.εIso (Functor.uncurry.obj c.balanced.functor)).symm))⟩
  have hV' : ∀ {X Y X' Y' XX YY : BrTensCat k} {C : CentralAlg X Y} {C' : CentralAlg X' Y'}
      {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY} {E : CentralAlg XX YY},
      CentralAlg.Product C C' PX PY E → V C → V C' → V E :=
    fun {_ _ _ _ _ _ C C' PX PY _} T hC hC' => ⟨hU PX hC.1 hC'.1, hU PY hC.2.1 hC'.2.1,
      fun H hH h => isZero_obj_of_isDeligneKellyProduct T.toProduct.isDeligneKellyProduct hH
        (isZero_obj_obj_of_generates T.toProduct.isDeligneKellyProduct.isCocontinuousBilinear
          (x := fun _ : Unit => 𝟙_ C.carrier) (y := fun _ : Unit => 𝟙_ C'.carrier)
          (fun F hF h => hC.2.2 F hF (h ())) (fun F hF h => hC'.2.2 F hF (h ())) hH fun _ _ =>
            h.of_iso (H.mapIso (Functor.Monoidal.εIso T.toProduct.functor).symm))⟩
  refine ⟨
    { obj := U
      one := V
      two := fun {_ _ C D} _ => V C ∧ V D
      three := fun {_ _ C D _ N} f => V C ∧ V D ∧ ∀ H : N.carrier ⥤ ModuleCat.{u} k,
        IsCocontinuousLinear k H →
          (∀ m, IsZero (H.obj (f.toHom.toBimoduleFunctor.toFunctor.obj m))) →
            ∀ n, IsZero (H.obj n)
      obj_source := fun h => h.1
      obj_target := fun h => h.2.1
      one_source := fun h => h.1
      one_target := fun h => h.2
      two_source := fun h => ⟨h.1, h.2.1⟩
      two_target := fun h => ⟨h.1, h.2.1⟩
      obj_vect := ?_
      obj_product := hU
      one_regular := fun h => ⟨h, h, h⟩
      one_composite := hV
      one_product := hV'
      two_regular := fun h => ⟨h, h⟩
      two_composite := fun _ hM hN => ⟨hM.1, hN.2⟩
      two_hcomposite := fun {_ _ _ _ _ _ _ _ _ _ _ cC cD _} _ hM hN =>
        ⟨hV cC hM.1 hN.1, hV cD hM.2 hN.2⟩
      two_product := fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PC PD _} _ hM hM' =>
        ⟨hV' PC hM.1 hM'.1, hV' PD hM.2 hM'.2⟩
      three_id := fun h => ⟨h.1, h.2, fun _ _ h => h⟩
      three_comp := ?_
      three_induced := ?_
      three_hinduced := ?_
      three_product := ?_ }, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ => ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩,
    fun h => ?_, fun h => ?_⟩
  · intro (H : ModuleCat.{u} k ⥤ ModuleCat.{u} k) hH h
    have : PreservesColimitsOfSize.{u, u} H := hH.2.2
    have h₁ : 𝟙 H = 0 := PrTensorLemmas.natTrans_ext_of_app_unit (h.eq_of_src _ _)
    exact fun V => (IsZero.iff_id_eq_zero _).2 (congrArg (fun t => t.app V) h₁)
  · exact fun {_ _ _ _ _ _ _ _ g} hf hg => ⟨hf.1, hf.2.1, fun H hH h => hg.2.2 H hH
      (hf.2.2 _ ((PrTensorLemmas.isCocontinuousLinear_bimodCatHom g.toHom).comp k hH) h)⟩
  · exact fun {_ _ _ _ _ _ _ _ _ _ _} c c' {_ _ h} ⟨e, _⟩ hf hg => ⟨hf.1, hg.2.1, fun H hH h₀ =>
      isZero_obj_of_isRelativeDeligneKellyProduct c'.toComposite.isRelativeDeligneKellyProduct hH
        (isZero_obj_obj_of_generates
          c'.toComposite.isRelativeDeligneKellyProduct.isCocontinuousBilinear hf.2.2 hg.2.2 hH
          fun m n => (h₀ _).of_iso (H.mapIso (e m n).symm))⟩
  · exact fun {_ _ _ _ _ _ _ _ _ _ _ _ _ cC cD _ _} c c' {_ _ h} ⟨e, _⟩ hf hg =>
      ⟨hV cC hf.1 hg.1, hV cD hf.2.1 hg.2.1, fun H hH h₀ =>
        isZero_obj_of_isRelativeDeligneKellyProduct c'.isRelativeDeligneKellyProduct hH
          (isZero_obj_obj_of_generates c'.isRelativeDeligneKellyProduct.isCocontinuousBilinear
            hf.2.2 hg.2.2 hH fun m n => (h₀ _).of_iso (H.mapIso (e m n).symm))⟩
  · exact fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PC PD _ _} E E' {_ _ h} ⟨e, _⟩ hf hg =>
      ⟨hV' PC hf.1 hg.1, hV' PD hf.2.1 hg.2.1, fun H hH h₀ =>
        isZero_obj_of_isDeligneKellyProduct E'.toExternalProduct.isDeligneKellyProduct hH
          (isZero_obj_obj_of_generates
            E'.toExternalProduct.isDeligneKellyProduct.isCocontinuousBilinear hf.2.2 hg.2.2 hH
            fun m n => (h₀ _).of_iso (H.mapIso (e m n).symm))⟩
  · let X := PrTensorLemmas.lineRep k false
    have hX := PrTensorLemmas.isCompactProjective_lineRep k false
    have h₀ : ∀ f : X ⟶ 𝟙_ (Action (ModuleCat.{u} k) (WithZero Unit)), f = 0 := fun f => by
      ext : 1
      have h₁ := f.comm 0
      rw [PrTensorLemmas.lineRep_ρ_zero] at h₁
      exact (Category.comp_id _).symm.trans (h₁.symm.trans zero_comp)
    have h₂ := h.2.2 _ (PrTensorLemmas.isCocontinuousLinear_linearCoyoneda k hX)
      (ModuleCat.isZero_iff_subsingleton.2 ⟨fun f g => (h₀ f).trans (h₀ g).symm⟩) X
    have h₃ : 𝟙 X = 0 := (ModuleCat.subsingleton_of_isZero h₂).elim _ _
    have h₄ : (1 : k) = 0 := congrArg (fun f : X ⟶ X => f.hom.hom (1 : k)) h₃
    exact one_ne_zero h₄
  · have h₂ := h.2.2 (𝟭 (ModuleCat.{u} k)) (isCocontinuousLinear_id k)
      (PrTensorLemmas.isZero_zeroCenteredHom_obj _ _) (ModuleCat.of k k)
    have h₃ : (1 : k) = 0 := (ModuleCat.subsingleton_of_isZero h₂).elim _ _
    exact one_ne_zero h₃

end Generates

/-! ### The cells of `BrFus` -/

section BrFus

variable {S T : SubBrTens k}

/-- The category of vector spaces, its identity 1-morphism and the identity 2-morphism of
that satisfy the conditions on the objects, the 1-morphisms and the 2-morphisms of
`BrFus`. -/
theorem IsBrFus.isObj_and_isOne_and_isTwo_vect :
    IsBrFus.IsObj (BrTensCat.vect k) ∧ IsBrFus.IsOne (CentralAlg.regular (BrTensCat.vect k)) ∧
      IsBrFus.IsTwo (CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k))) :=
  ⟨⟨isPrFusion_moduleCat k, bijective_algebraMap_end_unit_moduleCat k⟩,
    isPrMultifusion_moduleCat k, isFiniteSemisimple_moduleCat k⟩

variable (k) in
/-- The modules over a commutative `k`-algebra `R` satisfy the condition on the objects of
`BrFus` exactly when `R` is `k`. -/
theorem IsBrFus.isObj_moduleBrTensCat_iff (R : Type u) [CommRing R] [Algebra k R] :
    IsBrFus.IsObj (PrTensorLemmas.moduleBrTensCat k R) ↔ Function.Bijective (algebraMap k R) :=
  isPrFusion_moduleCat_algebra_and_bijective_iff k R

/-- The complex vector spaces, a braided fusion category over the real numbers whose unit
object has the complex numbers as endomorphisms, fail the condition on the objects of
`BrFus`; so do the modules over `ℂ ⊗[ℝ] ℂ`, which do not even form a fusion category. -/
theorem IsBrFus.isPrFusion_and_not_isObj_moduleBrTensCat_complex :
    IsPrFusion ℝ (PrTensorLemmas.moduleBrTensCat ℝ ℂ).carrier ∧
      ¬ IsBrFus.IsObj (PrTensorLemmas.moduleBrTensCat ℝ ℂ) ∧
      ¬ IsPrFusion ℝ (PrTensorLemmas.moduleBrTensCat ℝ (TensorProduct ℝ ℂ ℂ)).carrier :=
  ⟨(isPrFusion_moduleCat_field_iff ℝ ℂ).2 inferInstance, fun h => by
      obtain ⟨x, hx⟩ := ((IsBrFus.isObj_moduleBrTensCat_iff ℝ ℂ).1 h).2 Complex.I
      simpa using congrArg Complex.im hx,
    not_isPrFusion_moduleCat_complex_tensorProduct_complex⟩

variable (k) in
/-- The identity 1-morphism of the modules over a commutative `k`-algebra `R` satisfies the
condition on the 1-morphisms of `BrFus` exactly when `R` is a semisimple ring of finite
dimension over `k`: its unit object need not be simple. -/
theorem IsBrFus.isOne_regular_moduleBrTensCat_iff (R : Type u) [CommRing R] [Algebra k R] :
    IsBrFus.IsOne (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k R)) ↔
      IsSemisimpleRing R ∧ Module.Finite k R :=
  isPrMultifusion_moduleCat_algebra_iff k R

variable (k) in
/-- For a commutative `k`-algebra `R` of finite dimension, the identity centered bimodule
category of the identity 1-morphism of the modules over `R` satisfies the condition on the
2-morphisms of `BrFus` exactly when `R` is a semisimple ring. -/
theorem IsBrFus.isTwo_regular_moduleBrTensCat_iff (R : Type u) [CommRing R] [Algebra k R]
    [Module.Finite k R] :
    IsBrFus.IsTwo (CenteredBimod.regular
        (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k R))) ↔
      IsSemisimpleRing R :=
  isFiniteSemisimple_moduleCat_iff_isSemisimpleRing k R

/-- The modules over `k × k` fail the condition on the objects of `BrFus`, but their
identity 1-morphism satisfies the condition on 1-morphisms, a multifusion category whose
unit object is not simple, and its identity centered bimodule category the condition on
2-morphisms. -/
theorem IsBrFus.not_isObj_and_isOne_and_isTwo_moduleBrTensCat_prod :
    ¬ IsBrFus.IsObj (PrTensorLemmas.moduleBrTensCat k (k × k)) ∧
      IsBrFus.IsOne (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k (k × k))) ∧
      IsBrFus.IsTwo (CenteredBimod.regular
        (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k (k × k)))) :=
  ⟨fun h => PrTensorLemmas.not_bijective_algebraMap_prod k
      ((IsBrFus.isObj_moduleBrTensCat_iff k (k × k)).1 h),
    (IsBrFus.isOne_regular_moduleBrTensCat_iff k (k × k)).2 ⟨inferInstance, inferInstance⟩,
    (IsBrFus.isTwo_regular_moduleBrTensCat_iff k (k × k)).2 inferInstance⟩

/-- The modules over the dual numbers `k[ε]` fail the three conditions of `BrFus`: on
objects, on their identity 1-morphism and on its identity centered bimodule category,
because they are not semisimple. -/
theorem IsBrFus.not_isObj_and_not_isOne_and_not_isTwo_moduleBrTensCat_dualNumber :
    ¬ IsBrFus.IsObj (PrTensorLemmas.moduleBrTensCat k (DualNumber k)) ∧
      ¬ IsBrFus.IsOne (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k (DualNumber k))) ∧
      ¬ IsBrFus.IsTwo (CenteredBimod.regular
        (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k (DualNumber k)))) :=
  ⟨fun h => not_isPrFusion_moduleCat_dualNumber k h.1,
    not_isPrMultifusion_moduleCat_dualNumber k, not_isFiniteSemisimple_moduleCat_dualNumber k⟩

/-- The vector spaces over the field of rational functions `k(X)`, a braided tensor category
over `k`, fail the three conditions of `BrFus`: the endomorphisms of the unit object have
infinite dimension over `k`. -/
theorem IsBrFus.not_isObj_and_not_isOne_and_not_isTwo_moduleBrTensCat_ratFunc :
    ¬ IsBrFus.IsObj (PrTensorLemmas.moduleBrTensCat k (RatFunc k)) ∧
      ¬ IsBrFus.IsOne (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k (RatFunc k))) ∧
      ¬ IsBrFus.IsTwo (CenteredBimod.regular
        (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k (RatFunc k)))) :=
  ⟨fun h => PrTensorLemmas.not_finite_ratFunc k (Module.Finite.of_surjective
      (Algebra.linearMap k (RatFunc k)) ((IsBrFus.isObj_moduleBrTensCat_iff k (RatFunc k)).1 h).2),
    not_isPrMultifusion_moduleCat_ratFunc k, fun h =>
      PrTensorLemmas.not_finite_ratFunc k
        (@finite_of_isFiniteSemisimple_moduleCat k _ (RatFunc k) _ _ h)⟩

/-- Tensoring with a vector space `V`, an endomorphism of the identity 2-morphism of the
identity 1-morphism of the category of vector spaces, satisfies the condition on the
3-morphisms of `BrFus` exactly when `V` is finite-dimensional. -/
theorem IsBrFus.isThree_tensorCenteredHom_iff (V : ModuleCat.{u} k) :
    IsBrFus.IsThree (PrTensorLemmas.tensorCenteredHom V) ↔ Module.Finite k V :=
  PrTensorLemmas.preservesCompactObjects_tensorCenteredHom_iff V

/-- The identity functor of a centered bimodule category satisfies the condition on the
3-morphisms of `BrFus`, and so does the composite of two functors that satisfy it: the
condition is compatible with the laws on identities and composites of 3-morphisms. -/
theorem IsBrFus.isThree_id_and_comp {A B : BrTensCat k} {C D : CentralAlg A B}
    {M N P : CenteredBimod C D} (f : M ⟶ N) (g : N ⟶ P) :
    IsBrFus.IsThree (𝟙 M) ∧
      (IsBrFus.IsThree f → IsBrFus.IsThree g → IsBrFus.IsThree (f ≫ g)) :=
  ⟨preservesCompactObjects_id, preservesCompactObjects_comp⟩

/-- `BrFus` exists only over a field of characteristic zero. -/
theorem IsBrFus.charZero (hS : S.IsBrFus) : CharZero k :=
  hS.1

/-- Over a field of prime characteristic no sub-4-category of `BrTens` is `BrFus`. -/
theorem not_isBrFus_of_charP (p : ℕ) [Fact p.Prime] [CharP k p] : ¬ S.IsBrFus := fun hS =>
  have := hS.charZero
  (Fact.out : p.Prime).ne_zero (CharP.eq k inferInstance (CharP.ofCharZero k))

/-- In `BrFus` a braided tensor category is an object exactly when it is a braided fusion
category in which the endomorphisms of the unit object are the scalars. -/
theorem IsBrFus.obj_iff (hS : S.IsBrFus) (X : BrTensCat k) :
    S.obj X ↔ IsPrFusion k X.carrier ∧ Function.Bijective (algebraMap k (End (𝟙_ X.carrier))) :=
  hS.2.1 X

/-- Over an algebraically closed field the objects of `BrFus` are the braided fusion
categories, and also the braided multifusion categories in which the endomorphisms of the
unit object are the scalars. -/
theorem IsBrFus.obj_iff_of_isAlgClosed [IsAlgClosed k] (hS : S.IsBrFus) (X : BrTensCat k) :
    (S.obj X ↔ IsPrFusion k X.carrier) ∧
      (S.obj X ↔ IsPrMultifusion k X.carrier ∧
        Function.Bijective (algebraMap k (End (𝟙_ X.carrier)))) :=
  ⟨(hS.obj_iff X).trans ⟨fun h => h.1, fun h => ⟨h, h.bijective_algebraMap⟩⟩,
    (hS.obj_iff X).trans ((and_iff_left_of_imp fun h => h.bijective_algebraMap).trans
      (isPrFusion_iff_of_isAlgClosed k X.carrier))⟩

/-- In `BrFus` a central algebra is a 1-morphism exactly when its source and its target are
objects of `BrFus` and its tensor category is multifusion. -/
theorem IsBrFus.one_iff (hS : S.IsBrFus) {A B : BrTensCat k} (C : CentralAlg A B) :
    S.one C ↔ IsBrFus.IsObj A ∧ IsBrFus.IsObj B ∧ IsPrMultifusion k C.carrier :=
  ⟨fun h => ⟨(hS.2.1 A).1 (S.obj_source h), (hS.2.1 B).1 (S.obj_target h),
      (hS.2.2.1 (X := ⟨A, S.obj_source h⟩) (Y := ⟨B, S.obj_target h⟩) C).1 h⟩,
    fun h => (hS.2.2.1 (X := ⟨A, (hS.2.1 A).2 h.1⟩) (Y := ⟨B, (hS.2.1 B).2 h.2.1⟩) C).2 h.2.2⟩

/-- In `BrFus` a centered bimodule category is a 2-morphism exactly when its source and its
target are 1-morphisms and it is finite semisimple. -/
theorem IsBrFus.two_iff (hS : S.IsBrFus) {A B : BrTensCat k} {C D : CentralAlg A B}
    (M : CenteredBimod C D) :
    S.two M ↔ S.one C ∧ S.one D ∧ IsFiniteSemisimple k M.carrier :=
  ⟨fun h => ⟨S.one_source h, S.one_target h,
      (hS.2.2.2.1 (X := ⟨A, S.obj_source (S.one_source h)⟩)
        (Y := ⟨B, S.obj_target (S.one_source h)⟩) (C := ⟨C, S.one_source h⟩)
        (D := ⟨D, S.one_target h⟩) M).1 h⟩,
    fun h => (hS.2.2.2.1 (X := ⟨A, S.obj_source h.1⟩) (Y := ⟨B, S.obj_target h.1⟩)
      (C := ⟨C, h.1⟩) (D := ⟨D, h.2.1⟩) M).2 h.2.2⟩

/-- In `BrFus` a centered bimodule functor is a 3-morphism exactly when its source and its
target are 2-morphisms and it preserves compact objects. -/
theorem IsBrFus.three_iff (hS : S.IsBrFus) {A B : BrTensCat k} {C D : CentralAlg A B}
    {M N : CenteredBimod C D} (f : M ⟶ N) :
    S.three f ↔ S.two M ∧ S.two N ∧
      PreservesCompactObjects f.toHom.toBimoduleFunctor.toFunctor :=
  ⟨fun h => ⟨S.two_source h, S.two_target h,
      (hS.2.2.2.2 (X := ⟨A, S.obj_source (S.one_source (S.two_source h))⟩)
        (Y := ⟨B, S.obj_target (S.one_source (S.two_source h))⟩)
        (C := ⟨C, S.one_source (S.two_source h)⟩) (D := ⟨D, S.one_target (S.two_source h)⟩)
        (M := ⟨M, S.two_source h⟩) (N := ⟨N, S.two_target h⟩) f).1 h⟩,
    fun h => (hS.2.2.2.2 (X := ⟨A, S.obj_source (S.one_source h.1)⟩)
      (Y := ⟨B, S.obj_target (S.one_source h.1)⟩) (C := ⟨C, S.one_source h.1⟩)
      (D := ⟨D, S.one_target h.1⟩) (M := ⟨M, h.1⟩) (N := ⟨N, h.2.1⟩) f).2 h.2.2⟩

/-- `BrFus` is determined by its description: two sub-4-categories that both are `BrFus`
are equal. -/
theorem IsBrFus.unique (hS : S.IsBrFus) (hT : T.IsBrFus) : S = T := by
  have h₀ : ∀ X : BrTensCat k, S.obj X ↔ T.obj X := fun X => (hS.2.1 X).trans (hT.2.1 X).symm
  have h₁ : ∀ {A B : BrTensCat k} (C : CentralAlg A B), S.one C ↔ T.one C :=
    fun C => (hS.one_iff C).trans (hT.one_iff C).symm
  have h₂ : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D),
      S.two M ↔ T.two M := fun M => by
    rw [hS.two_iff, hT.two_iff, h₁, h₁]
  have h₃ : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}
      (f : M ⟶ N), S.three f ↔ T.three f := fun f => by
    rw [hS.three_iff, hT.three_iff, h₂, h₂]
  exact ext h₀ h₁ h₂ h₃

variable (k) in
/-- The modules over a commutative `k`-algebra `R` are an object of `BrFus` exactly when `R`
is `k`. -/
theorem IsBrFus.obj_moduleBrTensCat_iff (hS : S.IsBrFus) (R : Type u) [CommRing R]
    [Algebra k R] :
    S.obj (PrTensorLemmas.moduleBrTensCat k R) ↔ Function.Bijective (algebraMap k R) :=
  (hS.2.1 _).trans (IsBrFus.isObj_moduleBrTensCat_iff k R)

variable (k) in
/-- The identity 1-morphism of the modules over a commutative `k`-algebra `R`, and its
identity centered bimodule category, are cells of `BrFus` exactly when `R` is `k`: a cell
of `BrFus` lies between cells of `BrFus`. For `R = k × k` the identity 1-morphism is
multifusion and is not a 1-morphism of `BrFus`. -/
theorem IsBrFus.one_and_two_regular_moduleBrTensCat_iff (hS : S.IsBrFus) (R : Type u)
    [CommRing R] [Algebra k R] :
    (S.one (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k R)) ↔
        Function.Bijective (algebraMap k R)) ∧
      (S.two (CenteredBimod.regular
          (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k R))) ↔
        Function.Bijective (algebraMap k R)) :=
  have h := hS.obj_moduleBrTensCat_iff k R
  ⟨⟨fun h1 => h.1 (S.obj_source h1), fun hb => S.one_regular (h.2 hb)⟩,
    fun h2 => h.1 (S.obj_source (S.one_source h2)),
    fun hb => S.two_regular (S.one_regular (h.2 hb))⟩

/-- The 1-morphisms of the cited page among those of `BrFus`: a central algebra between two
objects of `BrFus` is a 1-morphism of `BrFus` with simple unit object exactly when it is a
fusion category. -/
theorem IsBrFus.one_and_simple_unit_iff_isPrFusion (hS : S.IsBrFus) {X Y : S.Obj}
    (C : CentralAlg X.1 Y.1) :
    S.one C ∧ Simple (𝟙_ C.carrier) ↔ IsPrFusion k C.carrier :=
  (and_congr_left fun _ => hS.2.2.1 C).trans
    (isPrFusion_iff_isPrMultifusion_and_simple k C.carrier).symm

/-- When `2 ≠ 0` in `k`, the representations of the group with two elements, as a central
algebra over the vector spaces on both sides, are a 1-morphism of `BrFus` from the category
of vector spaces to itself. -/
theorem IsBrFus.one_repVectCentralAlg_units_int [NeZero (2 : k)] (hS : S.IsBrFus) :
    S.one (PrTensorLemmas.repVectCentralAlg k ℤˣ) :=
  (hS.one_iff _).2 ⟨IsBrFus.isObj_and_isOne_and_isTwo_vect.1,
    IsBrFus.isObj_and_isOne_and_isTwo_vect.1, isPrMultifusion_action_units_int k⟩

/-- The representations of the monoid with the two elements `1` and `0`, as a central
algebra over the vector spaces on both sides, are a 1-morphism of `BrTens` between objects
of `BrFus` that is not a 1-morphism of `BrFus`: they are not cp-rigid. -/
theorem IsBrFus.not_one_repVectCentralAlg_withZero_unit (hS : S.IsBrFus) :
    (⊤ : SubBrTens k).one (PrTensorLemmas.repVectCentralAlg k (WithZero Unit)) ∧
      ¬ S.one (PrTensorLemmas.repVectCentralAlg k (WithZero Unit)) := by
  refine ⟨trivial, fun h => ?_⟩
  have hr : IsCpRigid k (Action (ModuleCat.{u} k) (WithZero Unit)) :=
    ((hS.one_iff _).1 h).2.2.1
  obtain ⟨X, hX, hd, -⟩ :=
    PrTensorLemmas.exists_isCompactProjective_isEmpty_hasDual_action_withZero_unit k
  exact hd.false (hr.hasRightDual_of_isCompactProjective X hX).some

/-- Tensoring with a vector space `V`, an endomorphism of the identity 2-morphism of the
identity 1-morphism of the category of vector spaces, is a 3-morphism of `BrFus` exactly
when `V` is finite-dimensional. -/
theorem IsBrFus.three_tensorCenteredHom_iff (hS : S.IsBrFus) (V : ModuleCat.{u} k) :
    S.three (PrTensorLemmas.tensorCenteredHom V) ↔ Module.Finite k V :=
  (hS.three_iff _).trans
    ⟨fun h => (PrTensorLemmas.preservesCompactObjects_tensorCenteredHom_iff V).1 h.2.2,
      fun h => ⟨(regular_vect S).2.2.1, (regular_vect S).2.2.1,
        (PrTensorLemmas.preservesCompactObjects_tensorCenteredHom_iff V).2 h⟩⟩

/-- Tensoring with the space of finitely supported sequences is a 3-morphism of `BrTens`
between 2-morphisms of `BrFus` that is not a 3-morphism of `BrFus`. -/
theorem IsBrFus.not_three_tensorCenteredHom_finsupp (hS : S.IsBrFus) :
    (⊤ : SubBrTens k).three (PrTensorLemmas.tensorCenteredHom (ModuleCat.of k (ℕ →₀ k))) ∧
      S.two (CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k))) ∧
      ¬ S.three (PrTensorLemmas.tensorCenteredHom (ModuleCat.of k (ℕ →₀ k))) :=
  ⟨trivial, (regular_vect S).2.2.1, fun h =>
    PrTensorLemmas.not_finite_finsupp_nat (k := k)
      ((hS.three_tensorCenteredHom_iff (ModuleCat.of k (ℕ →₀ k))).1 h)⟩

/-- `BrTens` itself is not `BrFus`: the modules over `k × k` are a braided tensor category
that is not fusion. -/
theorem not_isBrFus_top : ¬ (⊤ : SubBrTens k).IsBrFus := fun h =>
  PrTensorLemmas.not_bijective_algebraMap_prod k
    ((h.obj_moduleBrTensCat_iff k (k × k)).1 trivial)

/-- `BrFus` is a proper sub-4-category of `BrTens`. -/
theorem IsBrFus.ne_top (hS : S.IsBrFus) : S ≠ ⊤ := fun h =>
  not_isBrFus_top (h ▸ hS)

end BrFus

/-! ### The cells of `RigidBrTens` -/

section RigidBrTens

variable {S T : SubBrTens k}

/-- The sub-4-category `S` has the cells of `RigidBrTens` (Brochier, Jordan and Snyder,
Definition-Proposition 4.7 and Theorem 1.9): its objects are the cp-rigid braided tensor
categories, its 1-morphisms the cp-rigid central algebras between two of its objects, its
2-morphisms the centered bimodule categories with enough compact projectives between two of
its 1-morphisms, and its 3-morphisms all the centered bimodule functors between two of its
2-morphisms. That some sub-4-category has these cells is the assertion of the source; it is
not proved here. -/
def HasCpRigidCells (S : SubBrTens k) : Prop :=
  (∀ X, S.obj X ↔ IsCpRigid k X.carrier) ∧
    (∀ {A B} (C : CentralAlg A B), S.one C ↔ S.obj A ∧ S.obj B ∧ IsCpRigid k C.carrier) ∧
    (∀ {A B} {C D : CentralAlg A B} (M : CenteredBimod C D),
      S.two M ↔ S.one C ∧ S.one D ∧ HasEnoughCompactProjectives k M.carrier) ∧
    ∀ {A B} {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N),
      S.three f ↔ S.two M ∧ S.two N

/-- The sub-4-category of the source is given back by its cells: at most one
sub-4-category has the cells of `RigidBrTens`. -/
theorem HasCpRigidCells.unique (hS : S.HasCpRigidCells) (hT : T.HasCpRigidCells) : S = T := by
  have h₀ : ∀ X : BrTensCat k, S.obj X ↔ T.obj X := fun X => (hS.1 X).trans (hT.1 X).symm
  have h₁ : ∀ {A B : BrTensCat k} (C : CentralAlg A B), S.one C ↔ T.one C := fun C => by
    rw [hS.2.1, hT.2.1, h₀, h₀]
  have h₂ : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D),
      S.two M ↔ T.two M := fun M => by
    rw [hS.2.2.1, hT.2.2.1, h₁, h₁]
  have h₃ : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}
      (f : M ⟶ N), S.three f ↔ T.three f := fun f => by
    rw [hS.2.2.2, hT.2.2.2, h₂, h₂]
  exact ext h₀ h₁ h₂ h₃

variable (k) in
/-- The modules over every commutative `k`-algebra `R`, among them the vector spaces and
the modules over the dual numbers, are an object of a sub-4-category with the cells of
`RigidBrTens`, and their identity 1-morphism and its identity 2-morphism are cells of it. -/
theorem HasCpRigidCells.obj_and_one_and_two_moduleBrTensCat (hS : S.HasCpRigidCells)
    (R : Type u) [CommRing R] [Algebra k R] :
    S.obj (PrTensorLemmas.moduleBrTensCat k R) ∧
      S.one (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k R)) ∧
      S.two (CenteredBimod.regular (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k R))) :=
  have h := (hS.1 _).2 (PrTensorLemmas.isCpRigid_moduleCat_algebra k R)
  ⟨h, S.one_regular h, S.two_regular (S.one_regular h)⟩

/-- The representations of the monoid with the two elements `1` and `0`, an object of
`BrTens`, are not an object of a sub-4-category with the cells of `RigidBrTens`; as a
central algebra over the vector spaces on both sides, a 1-morphism of `BrTens` between two
of its objects, they are not a 1-morphism of it. -/
theorem HasCpRigidCells.not_obj_and_not_one_withZero_unit (hS : S.HasCpRigidCells) :
    ¬ S.obj (PrTensorLemmas.repBrTensCat k (WithZero Unit)) ∧
      ¬ S.one (PrTensorLemmas.repVectCentralAlg k (WithZero Unit)) :=
  ⟨fun h => (obj_top_repBrTensCat_withZero_unit (k := k)).2 ((hS.1 _).1 h),
    fun h => (obj_top_repBrTensCat_withZero_unit (k := k)).2 ((hS.2.1 _).1 h).2.2⟩

/-- `BrTens` itself does not have the cells of `RigidBrTens`: a sub-4-category with these
cells is a proper one. -/
theorem HasCpRigidCells.ne_top (hS : S.HasCpRigidCells) : S ≠ ⊤ := fun h =>
  hS.not_obj_and_not_one_withZero_unit.1 (h ▸ trivial)

/-- A sub-4-category with the cells of `RigidBrTens` is not `BrFus`: the modules over
`k × k` are an object of it, and not of `BrFus`. -/
theorem HasCpRigidCells.not_isBrFus (hS : S.HasCpRigidCells) : ¬ S.IsBrFus := fun h =>
  PrTensorLemmas.not_bijective_algebraMap_prod k
    ((h.obj_moduleBrTensCat_iff k (k × k)).1 (hS.obj_and_one_and_two_moduleBrTensCat k (k × k)).1)

/-- The objects and the 1-morphisms of `BrFus` are cells of a sub-4-category with the
cells of `RigidBrTens`: a braided fusion category is cp-rigid, and so is a multifusion
central algebra. -/
theorem HasCpRigidCells.obj_and_one_of_isBrFus (hS : S.HasCpRigidCells) (hT : T.IsBrFus)
    {A B : BrTensCat k} (C : CentralAlg A B) :
    (T.obj A → S.obj A) ∧ (T.one C → S.one C) :=
  have h₀ : ∀ X : BrTensCat k, T.obj X → S.obj X := fun X h =>
    (hS.1 X).2 ((hT.obj_iff X).1 h).1.2.1.1
  ⟨h₀ A, fun h => (hS.2.1 C).2
    ⟨h₀ A (T.obj_source h), h₀ B (T.obj_target h), ((hT.one_iff C).1 h).2.2.1⟩⟩

end RigidBrTens

end SubBrTens

end PrTensor
