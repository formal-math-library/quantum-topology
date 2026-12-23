import Canon.TensorCat.Deligne
import Canon.Lemmas.TensorCat.DiscreteFamily
import Canon.Lemmas.TensorCat.HomTensor
import Canon.Lemmas.TensorCat.MatCompletion
import Canon.Lemmas.TensorCat.VecTensor

/-!
# Tests for the Deligne product

The tests take place in Mathlib's category `FGModuleCat k` of finite-dimensional vector
spaces over a field `k`.

* The tensor product functor exhibits `FGModuleCat k` as the Deligne product of
  `FGModuleCat k` with itself.
* Restricted to the spaces of a fixed dimension `d` in both variables, it is a Deligne
  product exactly for `d = 1`: the category of lines is not closed under direct sums, and its
  Deligne square is all of `FGModuleCat k`; for `d ≠ 1` the line `k` is not a direct sum of
  tensor products of spaces of dimension `d`.
* Three functors fail one clause each: the tensor product of lines with values in the
  category of lines (no direct sums in the target), the first projection (not bilinear on
  morphisms), and the constant functor at the zero space (not faithful).
* A Deligne product functor is bilinear on morphisms, vanishes on a pair of morphisms only
  if one of them vanishes, multiplies the dimensions of morphism spaces, sends a pair of
  objects with scalar endomorphisms to an object with scalar endomorphisms, and stays a
  Deligne product functor under isomorphism of functors and under exchange of the variables.
* A product of categories with several simple objects.  For finite sets `I` and `J`, the
  category of `I × J`-graded finite-dimensional vector spaces is the Deligne product of the
  categories of `I`-graded and of `J`-graded ones, by `(V ⊠ W)_(i, j) = V_i ⊗ W_j`.  The
  lines of the degrees `i` in `I` have only scalar endomorphisms and admit no non-zero
  morphisms between distinct degrees; the product of the lines of degrees `i` and `j` is the
  line of degree `(i, j)`; and in any Deligne product of the two categories the products of
  lines have only scalar endomorphisms and admit no non-zero morphisms between distinct
  degrees `(i, j)`.

The last two sections compare the property with Müger's construction and prove the universal
property, for arbitrary `k`-linear categories `C` and `D`.  The `k`-linear product `C ⊗ₖ D`
is built as `TensorCat.LinearProd`, and its completion under finite direct sums is Mathlib's
`Mat_`.

* The functor from `C × D` to this completion is a Deligne product functor.
* Every Deligne product functor factors through `C ⊗ₖ D` by a fully faithful linear functor.
* Two Deligne product functors on `C × D` differ by a linear equivalence of their targets;
  the property is invariant under such equivalences; so a functor has it exactly when it is
  Müger's construction up to a linear equivalence.
* The universal property.  A functor on `C × D` that is bilinear on morphisms, with values in
  a `k`-linear category with finite direct sums, factors through a Deligne product functor by
  a linear functor.  The natural transformations between two additive functors on the
  Deligne product are, by restriction, the natural transformations between their composites
  with the Deligne product functor; so the factorization is unique up to a unique
  isomorphism.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe u w v v' u₁ u₂ u₃ u₄

section Models

variable (k : Type u) [Field k]

/-- The class of finite-dimensional vector spaces of dimension `d`. -/
def ofDim (d : ℕ) : ObjectProperty (FGModuleCat.{u} k) :=
  fun V => Module.finrank k V = d

/-- The tensor product of finite-dimensional vector spaces, restricted in both variables to
the full subcategory of spaces of dimension `d`. -/
noncomputable def tensorOfDim (d : ℕ) :
    (ofDim k d).FullSubcategory × (ofDim k d).FullSubcategory ⥤ FGModuleCat.{u} k :=
  ((ofDim k d).ι.prod (ofDim k d).ι) ⋙ tensor (FGModuleCat.{u} k)

/-- The tensor product of two lines is a line. -/
theorem ofDim_one_tensorOfDim
    (Z : (ofDim k 1).FullSubcategory × (ofDim k 1).FullSubcategory) :
    ofDim k 1 ((tensorOfDim k 1).obj Z) :=
  fgModuleCat_tensor_restrict_finrank_obj k (ofDim k 1) (ofDim k 1) (fun _ hV => hV)
    (fun _ hV => hV) Z.1 Z.2

/-- The tensor product of lines, as a functor with values in the category of lines. -/
noncomputable def tensorLines :
    (ofDim k 1).FullSubcategory × (ofDim k 1).FullSubcategory ⥤
      (ofDim k 1).FullSubcategory :=
  (ofDim k 1).lift (tensorOfDim k 1) (ofDim_one_tensorOfDim k)

/-- The first projection from pairs of a vector space and a line. -/
def fstLines : FGModuleCat.{u} k × (ofDim k 1).FullSubcategory ⥤ FGModuleCat.{u} k :=
  CategoryTheory.Prod.fst (FGModuleCat.{u} k) (ofDim k 1).FullSubcategory

/-- The constant functor of two variables at the zero vector space, with values in the
category of zero-dimensional vector spaces. -/
noncomputable def constZero :
    FGModuleCat.{u} k × FGModuleCat.{u} k ⥤ (ofDim k 0).FullSubcategory :=
  (Functor.const (FGModuleCat.{u} k × FGModuleCat.{u} k)).obj
    ⟨FGModuleCat.of k PUnit.{u + 1}, Module.finrank_zero_of_subsingleton⟩

end Models

section Examples

variable (k : Type u) [Field k]

/-- The tensor product of finite-dimensional vector spaces exhibits their category as its
own Deligne square. -/
theorem isDeligneProduct_tensor_fgModuleCat :
    IsDeligneProduct k (tensor (FGModuleCat.{u} k)) where
  hasFiniteBiproducts := fgModuleCat_hasFiniteBiproducts k
  exists_homEquiv := fgModuleCat_tensor_exists_homEquiv k
  exists_biproduct Z := by
    obtain ⟨n, b, hb, hZ⟩ := fgModuleCat_exists_biproduct_unit k Z
    exact ⟨n, fun _ => 𝟙_ _, fun _ => 𝟙_ _, b, hb, hZ⟩

/-- The tensor product restricted to the spaces of dimension `d` is a Deligne product with
target all finite-dimensional vector spaces exactly when `d = 1`. -/
theorem isDeligneProduct_tensorOfDim_iff (d : ℕ) :
    IsDeligneProduct k (tensorOfDim k d) ↔ d = 1 := by
  constructor
  · intro h
    by_contra hd
    exact fgModuleCat_tensor_restrict_not_exists_biproduct k (ofDim k d) (ofDim k d)
      (fun _ hV => hV) (fun _ hV => hV) (fun h1 => hd (Nat.eq_one_of_mul_eq_one_left h1))
      (h.exists_biproduct (𝟙_ _))
  · rintro rfl
    exact ⟨fgModuleCat_hasFiniteBiproducts k,
      fgModuleCat_tensor_restrict_exists_homEquiv k _ _,
      fgModuleCat_tensor_restrict_exists_biproduct k _ _ (Module.finrank_self k)
        (Module.finrank_self k)⟩

/-- The tensor product of lines with values in the category of lines is not a Deligne
product: the target has no direct sums. -/
theorem not_isDeligneProduct_tensorLines : ¬ IsDeligneProduct k (tensorLines k) := fun h =>
  fgModuleCat_fullSubcategory_not_hasFiniteBiproducts k (ofDim k 1)
    (fun V hV h0 => one_ne_zero ((show Module.finrank k V = 1 from hV).symm.trans h0))
    h.hasFiniteBiproducts

/-- The first projection is not a Deligne product functor: it is not bilinear on
morphisms. -/
theorem not_isDeligneProduct_fstLines : ¬ IsDeligneProduct k (fstLines k) := by
  intro h
  obtain ⟨e, he⟩ := h.exists_homEquiv (𝟙_ _) (𝟙_ _)
    ⟨𝟙_ _, Module.finrank_self k⟩ ⟨𝟙_ _, Module.finrank_self k⟩
  exact fgModuleCat_id_unit_ne_zero k (map_zero_right_of_tmul e.toLinearMap he (𝟙 _))

/-- The constant functor at the zero space is not a Deligne product functor: it is not
faithful. -/
theorem not_isDeligneProduct_constZero : ¬ IsDeligneProduct k (constZero k) := by
  intro h
  obtain ⟨e, he⟩ := h.exists_homEquiv (𝟙_ _) (𝟙_ _) (𝟙_ _) (𝟙_ _)
  have h1 := (map_eq_zero_iff_of_tmul e he (𝟙 _) (𝟙 _)).mp
    ((fgModuleCat_fullSubcategory_isZero k (ofDim k 0) (fun _ hV => hV) _).eq_of_src _ _)
  exact h1.elim (fgModuleCat_id_unit_ne_zero k) (fgModuleCat_id_unit_ne_zero k)

end Examples

section Properties

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

/-- A Deligne product functor is additive in its first variable. -/
theorem IsDeligneProduct.map_add_left (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    (f f' : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom (f + f') g) = T.map (Prod.mkHom f g) + T.map (Prod.mkHom f' g) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  exact map_add_left_of_tmul e.toLinearMap he f f' g

/-- A Deligne product functor is additive in its second variable. -/
theorem IsDeligneProduct.map_add_right (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    (f : X ⟶ X') (g g' : Y ⟶ Y') :
    T.map (Prod.mkHom f (g + g')) = T.map (Prod.mkHom f g) + T.map (Prod.mkHom f g') := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  exact map_add_right_of_tmul e.toLinearMap he f g g'

/-- A Deligne product functor commutes with scalars in its first variable. -/
theorem IsDeligneProduct.map_smul_left (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    (a : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom (a • f) g) = a • T.map (Prod.mkHom f g) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  exact map_smul_left_of_tmul e.toLinearMap he a f g

/-- A Deligne product functor commutes with scalars in its second variable. -/
theorem IsDeligneProduct.map_smul_right (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    (a : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom f (a • g)) = a • T.map (Prod.mkHom f g) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  exact map_smul_right_of_tmul e.toLinearMap he a f g

/-- A Deligne product functor is faithful on pairs: `T (f, g)` vanishes exactly when `f` or
`g` does. -/
theorem IsDeligneProduct.map_eq_zero_iff (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom f g) = 0 ↔ f = 0 ∨ g = 0 := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  exact map_eq_zero_iff_of_tmul e he f g

/-- For a Deligne product, the dimension of `Hom(T (X, Y), T (X', Y'))` is the product of the
dimensions of `Hom(X, X')` and `Hom(Y, Y')`. -/
theorem IsDeligneProduct.finrank_hom (h : IsDeligneProduct k T) (X X' : C) (Y Y' : D) :
    Module.finrank k (T.obj (X, Y) ⟶ T.obj (X', Y')) =
      Module.finrank k (X ⟶ X') * Module.finrank k (Y ⟶ Y') := by
  obtain ⟨e, -⟩ := h.exists_homEquiv X X' Y Y'
  rw [← e.finrank_eq, Module.finrank_tensorProduct]

/-- For a Deligne product, if every endomorphism of `X` and every endomorphism of `Y` is a
scalar multiple of the identity, then so is every endomorphism of `T (X, Y)`. -/
theorem IsDeligneProduct.end_eq_smul_id (h : IsDeligneProduct k T) {X : C} {Y : D}
    (hX : ∀ f : X ⟶ X, ∃ a : k, f = a • 𝟙 X) (hY : ∀ g : Y ⟶ Y, ∃ a : k, g = a • 𝟙 Y)
    (φ : T.obj (X, Y) ⟶ T.obj (X, Y)) : ∃ a : k, φ = a • 𝟙 (T.obj (X, Y)) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X Y Y
  exact end_eq_smul_id_of_tmul e he hX hY φ

/-- Being a Deligne product functor is invariant under isomorphism of functors. -/
theorem IsDeligneProduct.of_iso (h : IsDeligneProduct k T) {T' : C × D ⥤ E} (i : T ≅ T') :
    IsDeligneProduct k T' where
  hasFiniteBiproducts := h.hasFiniteBiproducts
  exists_homEquiv X X' Y Y' := by
    obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
    exact exists_homEquiv_of_iso i e he
  exists_biproduct Z := by
    obtain ⟨n, X, Y, b, ⟨hb⟩, hZ⟩ := h.exists_biproduct Z
    obtain ⟨b', hb', hpt⟩ := exists_bicone_of_iso (fun j => i.app (X j, Y j)) b hb
    exact ⟨n, X, Y, b', hb', hpt ▸ hZ⟩

/-- The Deligne product is symmetric: exchanging the two variables of a Deligne product
functor gives a Deligne product functor. -/
theorem IsDeligneProduct.swap (h : IsDeligneProduct k T) :
    IsDeligneProduct k (CategoryTheory.Prod.swap D C ⋙ T) where
  hasFiniteBiproducts := h.hasFiniteBiproducts
  exists_homEquiv Y Y' X X' := by
    obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
    exact ⟨(TensorProduct.comm k (Y ⟶ Y') (X ⟶ X')).trans e, fun g f => he f g⟩
  exists_biproduct Z := by
    obtain ⟨n, X, Y, b, hb, hZ⟩ := h.exists_biproduct Z
    exact ⟨n, Y, X, b, hb, hZ⟩

end Properties

section Graded

variable (k : Type u) [Field k] (I J : Type)

/-- The functor `(V, W) ↦ V ⊠ W` from pairs of an `I`-graded and a `J`-graded
finite-dimensional vector space to `I × J`-graded vector spaces, with
`(V ⊠ W)_(i, j) = V_i ⊗ W_j`.  An `I`-graded vector space is a family of vector spaces
indexed by `I`, that is, a functor on the discrete category `I`. -/
noncomputable def gradedTensor :
    (Discrete I ⥤ FGModuleCat.{u} k) × (Discrete J ⥤ FGModuleCat.{u} k) ⥤
      (Discrete (I × J) ⥤ FGModuleCat.{u} k) where
  obj P := Discrete.functor fun p => P.1.obj ⟨p.1⟩ ⊗ P.2.obj ⟨p.2⟩
  map f := Discrete.natTrans fun p => f.1.app ⟨p.as.1⟩ ⊗ₘ f.2.app ⟨p.as.2⟩
  map_id P := by
    ext ⟨p⟩
    simp
  map_comp f g := by
    ext ⟨p⟩
    simp

variable {I J}

/-- The line of degree `i`: the `I`-graded vector space that is `k` in degree `i` and zero in
the other degrees. -/
noncomputable def gradedLine [DecidableEq I] (i : I) : Discrete I ⥤ FGModuleCat.{u} k :=
  Discrete.functor fun i' =>
    if i' = i then 𝟙_ (FGModuleCat.{u} k) else FGModuleCat.of k PUnit.{u + 1}

/-- The line of degree `i` has dimension one in degree `i` and dimension zero in the other
degrees. -/
theorem finrank_gradedLine_obj [DecidableEq I] (i i' : I) :
    Module.finrank k ((gradedLine k i).obj ⟨i'⟩) = if i' = i then 1 else 0 :=
  (fgModuleCat_finrank_ite k _ _ _).trans <| by
    rw [show Module.finrank k (𝟙_ (FGModuleCat.{u} k)) = 1 from Module.finrank_self k,
      show Module.finrank k (FGModuleCat.of k PUnit.{u + 1}) = 0 from
        Module.finrank_zero_of_subsingleton]

/-- The lines of distinct degrees admit no non-zero morphism between them, and the
endomorphisms of a line are the scalars: the morphisms from the line of degree `i` to the
line of degree `i'` form a space of dimension one if `i = i'` and zero otherwise. -/
theorem finrank_gradedLine_hom [Finite I] [DecidableEq I] (i i' : I) :
    Module.finrank k (gradedLine k i ⟶ gradedLine k i') = if i = i' then 1 else 0 := by
  have := Fintype.ofFinite I
  rw [(discreteHomLinearEquiv (k := k) (gradedLine k i) (gradedLine k i')).finrank_eq,
    Module.finrank_pi_fintype]
  have h : ∀ q : I, Module.finrank k ((gradedLine k i).obj ⟨q⟩ ⟶ (gradedLine k i').obj ⟨q⟩) =
      if q = i then (if i = i' then 1 else 0) else 0 := fun q => by
    rw [(fgHomLinearEquiv k _ _).finrank_eq, Module.finrank_linearMap,
      finrank_gradedLine_obj, finrank_gradedLine_obj]
    by_cases hq : q = i
    · subst hq
      simp
    · simp [hq]
  rw [Finset.sum_congr rfl fun q _ => h q, Finset.sum_ite_eq' Finset.univ i]
  simp

/-- The product of the lines of degrees `i` and `j` has dimension one in degree `(i, j)` and
dimension zero in the other degrees. -/
theorem finrank_gradedTensor_gradedLine_obj [DecidableEq I] [DecidableEq J] (i : I) (j : J)
    (q : I × J) :
    Module.finrank k (((gradedTensor k I J).obj (gradedLine k i, gradedLine k j)).obj ⟨q⟩) =
      if q = (i, j) then 1 else 0 := by
  have h : Module.finrank k
      (tensorObj ((gradedLine k i).obj ⟨q.1⟩) ((gradedLine k j).obj ⟨q.2⟩) : FGModuleCat.{u} k) =
        Module.finrank k ((gradedLine k i).obj ⟨q.1⟩) *
          Module.finrank k ((gradedLine k j).obj ⟨q.2⟩) := Module.finrank_tensorProduct
  refine h.trans ?_
  rw [finrank_gradedLine_obj, finrank_gradedLine_obj]
  by_cases h1 : q.1 = i <;> by_cases h2 : q.2 = j <;> simp [Prod.ext_iff, h1, h2]

/-- The product of the lines of degrees `i` and `j` is the line of degree `(i, j)`. -/
theorem nonempty_gradedTensor_gradedLine_iso [DecidableEq I] [DecidableEq J] (i : I) (j : J) :
    Nonempty ((gradedTensor k I J).obj (gradedLine k i, gradedLine k j) ≅
      gradedLine k (i, j)) :=
  fgModuleCat_discrete_nonempty_iso k fun q =>
    (finrank_gradedTensor_gradedLine_obj k i j q).trans (finrank_gradedLine_obj k (i, j) q).symm

/-- A Deligne product of categories with several simple objects: for finite sets `I` and `J`,
the functor `(V, W) ↦ V ⊠ W` exhibits the category of `I × J`-graded finite-dimensional
vector spaces as the Deligne product of the categories of `I`-graded and of `J`-graded
finite-dimensional vector spaces. -/
theorem isDeligneProduct_gradedTensor [Finite I] [Finite J] :
    IsDeligneProduct k (gradedTensor k I J) where
  hasFiniteBiproducts :=
    have := fgModuleCat_hasFiniteBiproducts k
    discrete_functor_hasFiniteBiproducts (I × J) (FGModuleCat.{u} k)
  exists_homEquiv F F' G G' := by
    choose e he using fun p : I × J =>
      fgModuleCat_tensor_exists_homEquiv k (F.obj ⟨p.1⟩) (F'.obj ⟨p.1⟩) (G.obj ⟨p.2⟩)
        (G'.obj ⟨p.2⟩)
    obtain ⟨ε, hε⟩ := exists_homEquiv_discrete (H := (gradedTensor k I J).obj (F, G))
      (H' := (gradedTensor k I J).obj (F', G')) e
    exact ⟨ε, fun α β => NatTrans.ext (funext fun ⟨p⟩ => (hε α β p).trans (he p _ _))⟩
  exists_biproduct Z := by
    classical
    obtain ⟨n, c, hc⟩ := exists_fin_map_card_fiber fun q => Module.finrank k (Z.obj ⟨q⟩)
    obtain ⟨b, hb, hZ⟩ := fgModuleCat_discrete_exists_bicone k
      (fun a => (gradedTensor k I J).obj (gradedLine k (c a).1, gradedLine k (c a).2)) Z
      fun q => by
        rw [← hc q]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [finrank_gradedTensor_gradedLine_obj]
        by_cases h : c a = q
        · simp [h]
        · simp [h, Ne.symm h]
    exact ⟨n, fun a => gradedLine k (c a).1, fun a => gradedLine k (c a).2, b, hb, hZ⟩

variable {k} in
/-- In a Deligne product of the categories of `I`-graded and of `J`-graded vector spaces, the
morphisms from the product of the lines of degrees `i` and `j` to the product of the lines of
degrees `i'` and `j'` form a space of dimension one if `(i, j) = (i', j')` and zero
otherwise: the products of lines have only scalar endomorphisms, and there is no non-zero
morphism between two of them in distinct degrees. -/
theorem IsDeligneProduct.finrank_hom_gradedLine [Finite I] [Finite J] [DecidableEq I]
    [DecidableEq J] {E : Type u₃} [Category.{u} E] [Preadditive E] [Linear k E]
    {T : (Discrete I ⥤ FGModuleCat.{u} k) × (Discrete J ⥤ FGModuleCat.{u} k) ⥤ E}
    (h : IsDeligneProduct k T) (i i' : I) (j j' : J) :
    Module.finrank k
        (T.obj (gradedLine k i, gradedLine k j) ⟶ T.obj (gradedLine k i', gradedLine k j')) =
      if (i, j) = (i', j') then 1 else 0 := by
  rw [h.finrank_hom, finrank_gradedLine_hom, finrank_gradedLine_hom]
  by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> simp [h1, h2]

end Graded

section Construction

/-- The objects of the `k`-linear product `C ⊗ₖ D` of two `k`-linear categories: the pairs
of an object of `C` and an object of `D`. -/
structure LinearProd (k : Type w) (C : Type u₁) (D : Type u₂) where
  /-- The object of the first category. -/
  fst : C
  /-- The object of the second category. -/
  snd : D

variable (k : Type w) [Field k]
  (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear k D]

/-- The `k`-linear product `C ⊗ₖ D`: the morphisms from `(X, Y)` to `(X', Y')` are the
elements of `Hom(X, X') ⊗ₖ Hom(Y, Y')`, and composition is the bilinear extension of
`(f ⊗ g) ≫ (f' ⊗ g') = (f ≫ f') ⊗ (g ≫ g')`. -/
instance LinearProd.category : Category.{v} (LinearProd k C D) where
  Hom p q := (p.fst ⟶ q.fst) ⊗[k] (p.snd ⟶ q.snd)
  id p := 𝟙 p.fst ⊗ₜ[k] 𝟙 p.snd
  comp {p q r} s t :=
    TensorProduct.map₂ (Linear.comp p.fst q.fst r.fst) (Linear.comp p.snd q.snd r.snd) s t
  id_comp := map₂_comp_id_left
  comp_id := map₂_comp_id_right
  assoc := map₂_comp_assoc

instance LinearProd.preadditive : Preadditive (LinearProd k C D) where
  homGroup p q := inferInstanceAs (AddCommGroup ((p.fst ⟶ q.fst) ⊗[k] (p.snd ⟶ q.snd)))
  add_comp p q r s s' t :=
    (TensorProduct.map₂ (Linear.comp p.fst q.fst r.fst) (Linear.comp p.snd q.snd r.snd)).map_add₂
      s s' t
  comp_add p q r s t t' :=
    (TensorProduct.map₂ (Linear.comp p.fst q.fst r.fst) (Linear.comp p.snd q.snd r.snd) s).map_add
      t t'

instance LinearProd.linear : Linear k (LinearProd k C D) where
  homModule p q := inferInstanceAs (Module k ((p.fst ⟶ q.fst) ⊗[k] (p.snd ⟶ q.snd)))
  smul_comp p q r a s t :=
    (TensorProduct.map₂ (Linear.comp p.fst q.fst r.fst) (Linear.comp p.snd q.snd r.snd)).map_smul₂
      a s t
  comp_smul p q r s a t :=
    (TensorProduct.map₂ (Linear.comp p.fst q.fst r.fst) (Linear.comp p.snd q.snd r.snd) s).map_smul
      a t

/-- The functor from the product category to the `k`-linear product that is the identity on
objects and sends a pair of morphisms `(f, g)` to `f ⊗ g`. -/
def LinearProd.of : C × D ⥤ LinearProd k C D where
  obj p := ⟨p.1, p.2⟩
  map f := f.1 ⊗ₜ[k] f.2
  map_id _ := rfl
  map_comp _ _ := rfl

attribute [local instance] matCompletionLinear

/-- Müger's construction is a Deligne product: the functor `(X, Y) ↦ (X, Y)`,
`(f, g) ↦ f ⊗ g` from `C × D` to the completion under finite direct sums of the `k`-linear
product `C ⊗ₖ D` has the property. -/
theorem isDeligneProduct_of_comp_embedding :
    IsDeligneProduct k (LinearProd.of k C D ⋙ Mat_.embedding (LinearProd k C D)) where
  hasFiniteBiproducts := inferInstance
  exists_homEquiv X X' Y Y' :=
    ⟨embeddingHomLinearEquiv k (LinearProd k C D) ⟨X, Y⟩ ⟨X', Y'⟩, fun _ _ => rfl⟩
  exists_biproduct M := by
    obtain ⟨n, a, b, hb, hM⟩ := exists_bicone_embedding M
    exact ⟨n, fun i => (a i).fst, fun i => (a i).snd, b, hb, hM⟩

variable {k C D}
variable {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}

/-- A Deligne product functor factors through the `k`-linear product `C ⊗ₖ D`, by a fully
faithful linear functor. -/
theorem IsDeligneProduct.exists_fullyFaithful_lift (h : IsDeligneProduct k T) :
    ∃ (G : LinearProd k C D ⥤ E) (_ : G.Additive) (_ : G.Linear k),
      G.Full ∧ G.Faithful ∧ LinearProd.of k C D ⋙ G = T := by
  choose e he using h.exists_homEquiv
  let G : LinearProd k C D ⥤ E :=
    { obj := fun p => T.obj (p.fst, p.snd)
      map := fun {p q} t => e p.fst q.fst p.snd q.snd t
      map_id := fun p => (he _ _ _ _ (𝟙 p.fst) (𝟙 p.snd)).trans (T.map_id _)
      map_comp := fun {p q r} s t =>
        map_map₂_comp_of_tmul (e _ _ _ _).toLinearMap (he _ _ _ _) (e _ _ _ _).toLinearMap
          (he _ _ _ _) (e _ _ _ _).toLinearMap (he _ _ _ _) s t }
  have hA : G.Additive := ⟨fun {p q s t} => (e p.fst q.fst p.snd q.snd).map_add s t⟩
  refine ⟨G, hA, ⟨fun {p q} s a => (e p.fst q.fst p.snd q.snd).map_smul a s⟩,
    ⟨fun {p q} φ => ⟨(e p.fst q.fst p.snd q.snd).symm φ, (e _ _ _ _).apply_symm_apply φ⟩⟩,
    ⟨fun {p q} s t hst => (e p.fst q.fst p.snd q.snd).injective hst⟩, ?_⟩
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun p q f => by
    change e p.1 q.1 p.2 q.2 (f.1 ⊗ₜ[k] f.2) = 𝟙 (T.obj p) ≫ T.map f ≫ 𝟙 (T.obj q)
    rw [Category.id_comp, Category.comp_id]
    exact he p.1 q.1 p.2 q.2 f.1 f.2

/-- The Deligne product is unique: two Deligne product functors on `C × D` have linearly
equivalent targets, by an equivalence that carries the first functor to the second. -/
theorem IsDeligneProduct.exists_equivalence {E' : Type u₄} [Category.{v} E'] [Preadditive E']
    [Linear k E'] {T' : C × D ⥤ E'} (h : IsDeligneProduct k T) (h' : IsDeligneProduct k T') :
    ∃ (F : E ≌ E') (_ : F.functor.Additive) (_ : F.functor.Linear k),
      Nonempty (T ⋙ F.functor ≅ T') := by
  have := h.hasFiniteBiproducts
  have := h'.hasFiniteBiproducts
  obtain ⟨G, _, _, _, _, rfl⟩ := h.exists_fullyFaithful_lift
  obtain ⟨G', _, _, _, _, rfl⟩ := h'.exists_fullyFaithful_lift
  obtain ⟨F, hA, hL, ⟨i⟩⟩ := exists_equivalence_of_fullyFaithful (k := k) G G'
    (fun Z => by
      obtain ⟨n, X, Y, b, hb, hZ⟩ := h.exists_biproduct Z
      exact ⟨n, fun i => ⟨X i, Y i⟩, b, hb, hZ⟩)
    (fun Z => by
      obtain ⟨n, X, Y, b, hb, hZ⟩ := h'.exists_biproduct Z
      exact ⟨n, fun i => ⟨X i, Y i⟩, b, hb, hZ⟩)
  exact ⟨F, hA, hL, ⟨Functor.isoWhiskerLeft (LinearProd.of k C D) i⟩⟩

/-- Being a Deligne product functor is invariant under linear equivalences of the target. -/
theorem IsDeligneProduct.comp_equivalence {E' : Type u₄} [Category.{v} E'] [Preadditive E']
    [Linear k E'] (h : IsDeligneProduct k T) (F : E ≌ E') [F.functor.Additive]
    [F.functor.Linear k] : IsDeligneProduct k (T ⋙ F.functor) where
  hasFiniteBiproducts :=
    have := h.hasFiniteBiproducts
    hasFiniteBiproducts_of_equivalence F
  exists_homEquiv X X' Y Y' := by
    obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
    exact exists_homEquiv_comp_equivalence T F e he
  exists_biproduct := exists_biproduct_comp_equivalence T F h.exists_biproduct

/-- A functor of two variables is a Deligne product functor exactly when it is, up to a
linear equivalence of the targets, the functor `(X, Y) ↦ (X, Y)`, `(f, g) ↦ f ⊗ g` from
`C × D` to the completion under finite direct sums of the `k`-linear product `C ⊗ₖ D`. -/
theorem isDeligneProduct_iff_exists_equivalence :
    IsDeligneProduct k T ↔
      ∃ (F : Mat_ (LinearProd k C D) ≌ E) (_ : F.functor.Additive) (_ : F.functor.Linear k),
        Nonempty ((LinearProd.of k C D ⋙ Mat_.embedding (LinearProd k C D)) ⋙ F.functor ≅ T) :=
  ⟨fun h => (isDeligneProduct_of_comp_embedding k C D).exists_equivalence h,
    fun ⟨F, _, _, ⟨i⟩⟩ =>
      ((isDeligneProduct_of_comp_embedding k C D).comp_equivalence F).of_iso i⟩

end Construction

section Universal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}

attribute [local instance] matCompletionLinear

/-- The universal property of the Deligne product, existence: a functor `B` on `C × D` that
is bilinear on morphisms, with values in a `k`-linear category with finite direct sums,
factors through a Deligne product functor `T` by a linear functor, up to an isomorphism. -/
theorem IsDeligneProduct.exists_lift {A : Type u₄} [Category.{v} A] [Preadditive A]
    [Linear k A] [HasFiniteBiproducts A] (h : IsDeligneProduct k T) (B : C × D ⥤ A)
    (hB : ∀ (X X' : C) (Y Y' : D),
      ∃ b : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k] (B.obj (X, Y) ⟶ B.obj (X', Y')),
        ∀ (f : X ⟶ X') (g : Y ⟶ Y'), b (f ⊗ₜ[k] g) = B.map (Prod.mkHom f g)) :
    ∃ (F : E ⥤ A) (_ : F.Additive) (_ : F.Linear k), Nonempty (T ⋙ F ≅ B) := by
  have := h.hasFiniteBiproducts
  have hgen := h.exists_biproduct
  obtain ⟨G, _, _, _, _, rfl⟩ := h.exists_fullyFaithful_lift
  choose b hb using hB
  let B' : LinearProd k C D ⥤ A :=
    { obj := fun p => B.obj (p.fst, p.snd)
      map := fun {p q} t => b p.fst q.fst p.snd q.snd t
      map_id := fun p => (hb _ _ _ _ (𝟙 p.fst) (𝟙 p.snd)).trans (B.map_id _)
      map_comp := fun {p q r} s t =>
        map_map₂_comp_of_tmul (b _ _ _ _) (hb _ _ _ _) (b _ _ _ _) (hb _ _ _ _) (b _ _ _ _)
          (hb _ _ _ _) s t }
  have hA : B'.Additive := ⟨fun {p q s t} => (b p.fst q.fst p.snd q.snd).map_add s t⟩
  have hL : B'.Linear k := ⟨fun {p q} s a => (b p.fst q.fst p.snd q.snd).map_smul a s⟩
  have hB' : LinearProd.of k C D ⋙ B' = B :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun p q f => by
      change b p.1 q.1 p.2 q.2 (f.1 ⊗ₜ[k] f.2) = 𝟙 (B.obj p) ≫ B.map f ≫ 𝟙 (B.obj q)
      rw [Category.id_comp, Category.comp_id]
      exact hb p.1 q.1 p.2 q.2 f.1 f.2
  have := matLift_isEquivalence G fun Z => by
    obtain ⟨n, X, Y, c, hc, hZ⟩ := hgen Z
    exact ⟨n, fun i => ⟨X i, Y i⟩, c, hc, hZ⟩
  let e : Mat_ (LinearProd k C D) ≌ E := (matLift G).asEquivalence
  have : e.functor.Additive := inferInstanceAs (matLift G).Additive
  have : e.functor.Linear k := inferInstanceAs ((matLift G).Linear k)
  have : e.inverse.Additive := e.inverse_additive
  refine ⟨e.inverse ⋙ matLift B', inferInstance, inferInstance, ⟨?_⟩⟩
  exact Functor.isoWhiskerLeft (LinearProd.of k C D)
    (Functor.isoWhiskerRight (embeddingMatLiftIso G).symm (e.inverse ⋙ matLift B') ≪≫
      Functor.isoWhiskerLeft (Mat_.embedding (LinearProd k C D))
        (Functor.isoWhiskerRight e.unitIso.symm (matLift B')) ≪≫
      embeddingMatLiftIso B') ≪≫ eqToIso hB'

variable {A : Type u₄} [Category.{v'} A] [Preadditive A]

/-- A natural transformation between the composites of a Deligne product functor `T` with two
additive functors is natural for every morphism between values of `T`, and not only for the
images of pairs of morphisms. -/
theorem IsDeligneProduct.naturality_of_additive (h : IsDeligneProduct k T) {F F' : E ⥤ A}
    [F.Additive] [F'.Additive] (τ : T ⋙ F ⟶ T ⋙ F') {X X' : C} {Y Y' : D}
    (φ : T.obj (X, Y) ⟶ T.obj (X', Y')) :
    F.map φ ≫ τ.app (X', Y') = τ.app (X, Y) ≫ F'.map φ := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [he]
    exact τ.naturality (Prod.mkHom f g)
  | add s t hs ht =>
    rw [map_add, F.map_add, F'.map_add, Preadditive.add_comp, Preadditive.comp_add, hs, ht]

/-- The universal property of the Deligne product, uniqueness: for additive functors `F` and
`F'` on the target of a Deligne product functor `T`, every natural transformation from
`T ⋙ F` to `T ⋙ F'` is the restriction along `T` of exactly one natural transformation from
`F` to `F'`. -/
theorem IsDeligneProduct.bijective_whiskerLeft (h : IsDeligneProduct k T) (F F' : E ⥤ A)
    [F.Additive] [F'.Additive] :
    Function.Bijective fun α : F ⟶ F' => Functor.whiskerLeft T α := by
  have hdec : ∀ Z : E, ∃ (n : ℕ) (X : Fin n → C) (Y : Fin n → D)
      (p : ∀ i, Z ⟶ T.obj (X i, Y i)) (s : ∀ i, T.obj (X i, Y i) ⟶ Z),
      ∑ i, p i ≫ s i = 𝟙 Z := fun Z => by
    obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_biproduct Z
    refine ⟨n, X, Y, fun i => e.inv ≫ b.π i, fun i => b.ι i ≫ e.hom, ?_⟩
    have h1 : ∀ i, (e.inv ≫ b.π i) ≫ b.ι i ≫ e.hom = e.inv ≫ (b.π i ≫ b.ι i) ≫ e.hom :=
      fun i => by simp only [Category.assoc]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      IsBilimit.total hb, Category.id_comp, Iso.inv_hom_id]
  choose n X Y p s hps using hdec
  have hF : ∀ (G : E ⥤ A) [G.Additive] (Z : E),
      ∑ i, G.map (p Z i) ≫ G.map (s Z i) = 𝟙 (G.obj Z) := fun G _ Z => by
    simp only [← G.map_comp, ← G.map_sum, hps, G.map_id]
  constructor
  · intro α α' hα
    have happ : ∀ q : C × D, α.app (T.obj q) = α'.app (T.obj q) := fun q =>
      congrArg (fun τ : T ⋙ F ⟶ T ⋙ F' => τ.app q) hα
    ext Z
    have key : ∀ β : F ⟶ F', β.app Z =
        ∑ i, F.map (p Z i) ≫ β.app (T.obj (X Z i, Y Z i)) ≫ F'.map (s Z i) := fun β => by
      rw [← Category.id_comp (β.app Z), ← hF F Z, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Category.assoc, β.naturality]
    rw [key α, key α']
    exact Finset.sum_congr rfl fun i _ => by rw [happ]
  · intro τ
    have nat := fun {X X' : C} {Y Y' : D} (φ : T.obj (X, Y) ⟶ T.obj (X', Y')) =>
      h.naturality_of_additive τ φ
    refine ⟨{ app := fun Z => ∑ i, F.map (p Z i) ≫ τ.app (X Z i, Y Z i) ≫ F'.map (s Z i)
              naturality := fun Z Z' φ => ?_ }, ?_⟩
    · have hL : ∀ j, F.map φ ≫ F.map (p Z' j) =
          ∑ i, F.map (p Z i) ≫ F.map (s Z i ≫ φ ≫ p Z' j) := fun j => by
        rw [← Category.id_comp (F.map φ), ← hF F Z, Preadditive.sum_comp, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => by simp only [Functor.map_comp, Category.assoc]
      have hR : ∀ i, F'.map (s Z i) ≫ F'.map φ =
          ∑ j, F'.map (s Z i ≫ φ ≫ p Z' j) ≫ F'.map (s Z' j) := fun i => by
        rw [← Category.comp_id (F'.map φ), ← hF F' Z', Preadditive.comp_sum,
          Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [Functor.map_comp, Category.assoc]
      calc F.map φ ≫ ∑ j, F.map (p Z' j) ≫ τ.app (X Z' j, Y Z' j) ≫ F'.map (s Z' j)
          = ∑ j, ∑ i, F.map (p Z i) ≫ τ.app (X Z i, Y Z i) ≫ F'.map (s Z i ≫ φ ≫ p Z' j) ≫
              F'.map (s Z' j) := by
            rw [Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Category.assoc, hL, Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Category.assoc, ← Category.assoc (F.map (s Z i ≫ φ ≫ p Z' j)), nat,
              Category.assoc]
        _ = ∑ i, ∑ j, F.map (p Z i) ≫ τ.app (X Z i, Y Z i) ≫ F'.map (s Z i ≫ φ ≫ p Z' j) ≫
              F'.map (s Z' j) := Finset.sum_comm
        _ = (∑ i, F.map (p Z i) ≫ τ.app (X Z i, Y Z i) ≫ F'.map (s Z i)) ≫ F'.map φ := by
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Category.assoc, Category.assoc, hR, Preadditive.comp_sum, Preadditive.comp_sum]
    · ext q
      change ∑ i, F.map (p (T.obj q) i) ≫ τ.app (X (T.obj q) i, Y (T.obj q) i) ≫
        F'.map (s (T.obj q) i) = τ.app q
      have h2 : ∀ i, F.map (p (T.obj q) i) ≫ τ.app (X (T.obj q) i, Y (T.obj q) i) ≫
          F'.map (s (T.obj q) i) = (F.map (p (T.obj q) i) ≫ F.map (s (T.obj q) i)) ≫ τ.app q :=
        fun i => by
          rw [Category.assoc]
          exact congrArg (F.map (p (T.obj q) i) ≫ ·)
            (nat (X' := q.1) (Y' := q.2) (s (T.obj q) i)).symm
      rw [Finset.sum_congr rfl fun i _ => h2 i, ← Preadditive.sum_comp, hF F, Category.id_comp]

/-- The factorization of a functor through a Deligne product functor is unique: two additive
functors on the target whose composites with the Deligne product functor are isomorphic are
isomorphic. -/
theorem IsDeligneProduct.nonempty_iso_of_comp_iso (h : IsDeligneProduct k T) {F F' : E ⥤ A}
    [F.Additive] [F'.Additive] (i : T ⋙ F ≅ T ⋙ F') : Nonempty (F ≅ F') := by
  obtain ⟨α, hα : Functor.whiskerLeft T α = i.hom⟩ := (h.bijective_whiskerLeft F F').2 i.hom
  obtain ⟨β, hβ : Functor.whiskerLeft T β = i.inv⟩ := (h.bijective_whiskerLeft F' F).2 i.inv
  refine ⟨⟨α, β, (h.bijective_whiskerLeft F F).1 ?_, (h.bijective_whiskerLeft F' F').1 ?_⟩⟩
  · change Functor.whiskerLeft T (α ≫ β) = Functor.whiskerLeft T (𝟙 F)
    rw [Functor.whiskerLeft_comp, hα, hβ, Iso.hom_inv_id]
    rfl
  · change Functor.whiskerLeft T (β ≫ α) = Functor.whiskerLeft T (𝟙 F')
    rw [Functor.whiskerLeft_comp, hα, hβ, Iso.inv_hom_id]
    rfl

end Universal

end TensorCat
