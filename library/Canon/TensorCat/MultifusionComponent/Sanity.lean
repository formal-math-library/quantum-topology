/-
Tests for the component categories of a multifusion category.
-/
import Canon.TensorCat.MultifusionComponent
import Canon.TensorCat.DiagonalComponent.Sanity
import Canon.TensorCat.Witnesses.PairCategory
import Canon.Lemmas.TensorCat.PairUnitComponent
import Canon.Lemmas.TensorCat.UnitComponentFamily
import Canon.Lemmas.TensorCat.UnitEndTrace.Idempotents
import Canon.Lemmas.TensorCat.VecFusion
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic

/-!
# Tests for the component categories of a multifusion category

* The indices: the unit object of a multifusion category has finitely many components, they
  are simple objects, their idempotents are pairwise orthogonal and have sum the identity;
  every simple object `S` has exactly one component `𝟙_i` with `𝟙_i ⊗ S ≠ 0` and exactly one
  component `𝟙_j` with `S ⊗ 𝟙_j ≠ 0`, and then `𝟙_i ⊗ S ≅ S ≅ S ⊗ 𝟙_j`.
* The simple objects of `C_ij` are the simple objects with these two components, and the
  objects of `C_ij` are the direct sums of finitely many of them; `C_ij` is closed under
  subobjects, quotients and direct sums.
* `C_ij` consists of the objects on which the idempotent `p_i` acts as the identity from the
  left and `p_j` from the right, that is of the objects `𝟙_i ⊗ Y ⊗ 𝟙_j`; it only depends on the
  two idempotents.
* The splitting: every object is a direct sum of objects of component categories, different
  component categories have only zero objects in common and only zero morphisms between them;
  in a braided multifusion category the component categories `C_ij` with `i ≠ j` are zero.
* The tensor product maps `C_ij × C_jl` to `C_il` and is zero on `C_ij × C_j'l` for `j ≠ j'`;
  the diagonal blocks `C_ii` and `C_jj` act on `C_ij` from the left and from the right, and
  `𝟙_i ⊗ X ≅ X ≅ X ⊗ 𝟙_j` for `X` in `C_ij`; duals of objects of `C_ij` lie in `C_ji`.
* The diagonal blocks: the objects of `C_ii` are those of the diagonal component category of
  `𝟙_i`, a fusion category with unit object `𝟙_i` and the tensor product of `C`.
* Examples: for finite dimensional vector spaces the only component category is the whole
  category; for pairs of finite dimensional vector spaces there are two components of the unit
  object, `(k, 0)` and `(0, k)`, the component categories `C_11` and `C_22` consist of the
  pairs `(V, 0)` and of the pairs `(0, W)`, the off-diagonal component categories are zero, and
  the unit object lies in none.
-/

namespace TensorCat

namespace MultifusionComponentSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Indices

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The unit object of a multifusion category has finitely many components: there is a finite
family of components, with pairwise orthogonal idempotents of sum the identity, which are
simple objects, and the idempotent of every component is one of theirs. -/
theorem exists_fin_components [IsMultifusion k C] :
    ∃ (n : ℕ) (c : Fin n → UnitComponent C),
      (∀ a b, a ≠ b → (c a).idem ≫ (c b).idem = 0) ∧ ∑ a, (c a).idem = 𝟙 (𝟙_ C) ∧
        (∀ a, Simple (c a).obj) ∧ ∀ d : UnitComponent C, ∃ a, (c a).idem = d.idem := by
  obtain ⟨n, c, h1, h2, h3⟩ := exists_fin_unitComponent k (C := C)
  exact ⟨n, c, h1, h2, fun a => (c a).simple_obj k, h3⟩

/-- Every simple object `S` of a multifusion category has exactly one component `𝟙_i` of the
unit object with `𝟙_i ⊗ S ≠ 0`. -/
theorem exists_left_component [IsMultifusion k C] (S : C) [Simple S] :
    ∃ c : UnitComponent C, ¬ IsZero (c.obj ⊗ S) ∧
      ∀ c' : UnitComponent C, ¬ IsZero (c'.obj ⊗ S) → c'.idem = c.idem := by
  let := IsLocallyFinite.toAbelian k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨n, c, horth, hsum, hall⟩ := exists_fin_unitComponent k (C := C)
  obtain ⟨a, ha, hau⟩ := existsUnique_whiskerRight_eq_id (fun a => (c a).idem) horth hsum S
  refine ⟨c a, fun hz => ?_, fun c' hc' => ?_⟩
  · obtain ⟨e⟩ := (c a).nonempty_tensor_iso_of_idem_whiskerRight_eq_id ha
    exact Simple.not_isZero S (hz.of_iso e.symm)
  · obtain ⟨a', ha'⟩ := hall c'
    have h1 : (c a').idem ▷ S = 𝟙 _ := by
      rw [ha']
      exact c'.idem_whiskerRight_eq_id_of_not_isZero hc'
    rw [← ha', hau a' h1]

/-- Every simple object `S` of a multifusion category has exactly one component `𝟙_j` of the
unit object with `S ⊗ 𝟙_j ≠ 0`. -/
theorem exists_right_component [IsMultifusion k C] (S : C) [Simple S] :
    ∃ d : UnitComponent C, ¬ IsZero (S ⊗ d.obj) ∧
      ∀ d' : UnitComponent C, ¬ IsZero (S ⊗ d'.obj) → d'.idem = d.idem := by
  let := IsLocallyFinite.toAbelian k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨n, c, horth, hsum, hall⟩ := exists_fin_unitComponent k (C := C)
  obtain ⟨a, ha, hau⟩ := existsUnique_whiskerLeft_eq_id (fun a => (c a).idem) horth hsum S
  refine ⟨c a, fun hz => ?_, fun d' hd' => ?_⟩
  · obtain ⟨e⟩ := (c a).nonempty_tensor_iso_of_whiskerLeft_idem_eq_id ha
    exact Simple.not_isZero S (hz.of_iso e.symm)
  · obtain ⟨a', ha'⟩ := hall d'
    have h1 : S ◁ (c a').idem = 𝟙 _ := by
      rw [ha']
      exact d'.whiskerLeft_idem_eq_id_of_not_isZero hd'
    rw [← ha', hau a' h1]

/-- For the component `𝟙_i` with `𝟙_i ⊗ S ≠ 0`, the simple object `S` is isomorphic to
`𝟙_i ⊗ S`. -/
theorem nonempty_tensor_iso_of_simple_left [IsMultifusion k C] (c : UnitComponent C) (S : C)
    [Simple S]
    (h : ¬ IsZero (c.obj ⊗ S)) : Nonempty (c.obj ⊗ S ≅ S) :=
  let := IsLocallyFinite.toAbelian k C
  c.nonempty_tensor_iso_of_idem_whiskerRight_eq_id (c.idem_whiskerRight_eq_id_of_not_isZero h)

/-- For the component `𝟙_j` with `S ⊗ 𝟙_j ≠ 0`, the simple object `S` is isomorphic to
`S ⊗ 𝟙_j`. -/
theorem nonempty_tensor_iso_of_simple_right [IsMultifusion k C] (d : UnitComponent C) (S : C)
    [Simple S]
    (h : ¬ IsZero (S ⊗ d.obj)) : Nonempty (S ⊗ d.obj ≅ S) :=
  let := IsLocallyFinite.toAbelian k C
  d.nonempty_tensor_iso_of_whiskerLeft_idem_eq_id (d.whiskerLeft_idem_eq_id_of_not_isZero h)

end Indices

section Objects

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultifusion k C] (c d : UnitComponent C)

/-- The component category `C_ij` consists of the objects on which the idempotent `p_i` acts
as the identity from the left and `p_j` from the right: it is the component subcategory of the
two idempotents. -/
theorem componentCategory_iff_componentSubcategory (X : C) :
    componentCategory k c d X ↔ componentSubcategory c.idem d.idem X :=
  (componentSubcategory_iff_forall_simple k c d X).symm

/-- The simple objects of `C_ij` are the simple objects `S` with `𝟙_i ⊗ S ≠ 0` and
`S ⊗ 𝟙_j ≠ 0`. -/
theorem componentCategory_simple_iff (S : C) [Simple S] :
    componentCategory k c d S ↔ ¬ IsZero (c.obj ⊗ S) ∧ ¬ IsZero (S ⊗ d.obj) := by
  let := IsLocallyFinite.toAbelian k C
  constructor
  · intro h
    exact h S (𝟙 S) inferInstance (id_nonzero S)
  · intro h
    rw [componentCategory_iff_componentSubcategory]
    exact ⟨c.idem_whiskerRight_eq_id_of_not_isZero h.1,
      d.whiskerLeft_idem_eq_id_of_not_isZero h.2⟩

/-- Every simple object lies in a component category. -/
theorem exists_componentCategory_of_simple (S : C) [Simple S] :
    ∃ c d : UnitComponent C, componentCategory k c d S := by
  obtain ⟨c, hc, -⟩ := exists_left_component k S
  obtain ⟨d, hd, -⟩ := exists_right_component k S
  exact ⟨c, d, (componentCategory_simple_iff k c d S).2 ⟨hc, hd⟩⟩

/-- The zero objects lie in every component category. -/
theorem componentCategory_of_isZero {X : C} (h : IsZero X) : componentCategory k c d X :=
  fun _ f _ hf => absurd (h.eq_of_tgt f 0) hf

/-- A component category is closed under isomorphisms. -/
theorem componentCategory_of_iso {X Y : C} (e : X ≅ Y) (h : componentCategory k c d Y) :
    componentCategory k c d X := by
  rw [componentCategory_iff_componentSubcategory] at h ⊢
  exact componentSubcategory_of_mono e.hom h

/-- A component category is closed under subobjects. -/
theorem componentCategory_of_mono {X Y : C} (f : X ⟶ Y) [Mono f]
    (h : componentCategory k c d Y) : componentCategory k c d X := by
  rw [componentCategory_iff_componentSubcategory] at h ⊢
  exact componentSubcategory_of_mono f h

/-- A component category is closed under quotients. -/
theorem componentCategory_of_epi {X Y : C} (f : X ⟶ Y) [Epi f]
    (h : componentCategory k c d X) : componentCategory k c d Y := by
  rw [componentCategory_iff_componentSubcategory] at h ⊢
  exact componentSubcategory_of_epi f h

/-- A component category is closed under direct sums. -/
theorem componentCategory_biprod {X Y : C} [HasBinaryBiproduct X Y]
    (hX : componentCategory k c d X) (hY : componentCategory k c d Y) :
    componentCategory k c d (X ⊞ Y) := by
  rw [componentCategory_iff_componentSubcategory] at hX hY ⊢
  exact (componentSubcategory c.idem d.idem).prop_of_isLimit (BinaryBiproduct.isLimit X Y)
    (by rintro ⟨_ | _⟩ <;> assumption)

/-- The objects of `C_ij` are the direct sums of finitely many simple objects `S` with
`𝟙_i ⊗ S ≠ 0` and `S ⊗ 𝟙_j ≠ 0`. -/
theorem componentCategory_iff_exists_bicone (X : C) :
    componentCategory k c d X ↔
      ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
        (∀ a, Simple (S a) ∧ ¬ IsZero (c.obj ⊗ S a) ∧ ¬ IsZero (S a ⊗ d.obj)) ∧
          Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  constructor
  · intro h
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
    refine ⟨n, S, b, fun a => ⟨hS a, ?_⟩, ⟨hb⟩, ⟨e⟩⟩
    have := hS a
    have hm : Mono (b.ι a ≫ e.inv) :=
      (IsSplitMono.mk' ⟨e.hom ≫ b.π a, by simp⟩).mono
    exact (componentCategory_simple_iff k c d (S a)).1
      (componentCategory_of_mono k c d (b.ι a ≫ e.inv) h)
  · rintro ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩
    rw [componentCategory_iff_componentSubcategory]
    have hmem : ∀ a, componentSubcategory c.idem d.idem (S a) := fun a =>
      have := (hS a).1
      (componentCategory_iff_componentSubcategory k c d (S a)).1
        ((componentCategory_simple_iff k c d (S a)).2 (hS a).2)
    exact (componentSubcategory c.idem d.idem).prop_of_iso e.symm
      ((componentSubcategory c.idem d.idem).prop_of_isLimit hb.isLimit fun j => hmem j.as)

/-- The objects of `C_ij` are the objects isomorphic to `𝟙_i ⊗ Y ⊗ 𝟙_j` for some `Y`. -/
theorem componentCategory_iff_exists_iso (X : C) :
    componentCategory k c d X ↔ ∃ Y : C, Nonempty (X ≅ (c.obj ⊗ Y) ⊗ d.obj) := by
  rw [componentCategory_iff_componentSubcategory]
  have h := ComponentSanity.mem_iff_exists_iso c.retract d.retract X
  rwa [show c.retract.r ≫ c.retract.i = c.idem from c.π_comp_ι,
    show d.retract.r ≫ d.retract.i = d.idem from d.π_comp_ι] at h

/-- A component category only depends on the idempotents of the two components, not on the
chosen images. -/
theorem componentCategory_congr {c c' d d' : UnitComponent C} (hc : c.idem = c'.idem)
    (hd : d.idem = d'.idem) : componentCategory k c d = componentCategory k c' d' := by
  funext X
  rw [eq_iff_iff, componentCategory_iff_componentSubcategory,
    componentCategory_iff_componentSubcategory, hc, hd]

end Objects

section Splitting

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultifusion k C]

/-- As an additive category, `C` is the direct sum of its component categories: every object
is a direct sum of finitely many objects, each in a component category. -/
theorem exists_bicone_componentCategory (X : C) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, ∃ c d : UnitComponent C, componentCategory k c d (S a)) ∧
        Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨n, S, b, hS, hb, e⟩ := exists_bicone_simple k X
  exact ⟨n, S, b, fun a => have := hS a; exists_componentCategory_of_simple k (S a), hb, e⟩

/-- Different component categories have only zero objects in common. -/
theorem idem_eq_of_componentCategory {c d c' d' : UnitComponent C} {X : C} (hX : ¬ IsZero X)
    (h : componentCategory k c d X) (h' : componentCategory k c' d' X) :
    c.idem = c'.idem ∧ d.idem = d'.idem := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  rw [componentCategory_iff_componentSubcategory] at h h'
  constructor
  · by_contra hne
    have h3 : (c.idem ≫ c'.idem) ▷ X = 𝟙 _ := by
      rw [comp_whiskerRight, h.1, h'.1, Category.comp_id]
    rw [c.idem_comp_idem_eq_zero_of_ne c' hne, MonoidalPreadditive.zero_whiskerRight] at h3
    exact hX (((IsZero.iff_id_eq_zero _).2 h3.symm).of_iso (λ_ X).symm)
  · by_contra hne
    have h3 : X ◁ (d.idem ≫ d'.idem) = 𝟙 _ := by
      rw [MonoidalCategory.whiskerLeft_comp, h.2, h'.2, Category.comp_id]
    rw [d.idem_comp_idem_eq_zero_of_ne d' hne, MonoidalPreadditive.whiskerLeft_zero] at h3
    exact hX (((IsZero.iff_id_eq_zero _).2 h3.symm).of_iso (ρ_ X).symm)

/-- There are only zero morphisms between objects of different component categories. -/
theorem eq_zero_of_componentCategory {c d c' d' : UnitComponent C} {X Y : C}
    (hX : componentCategory k c d X) (hY : componentCategory k c' d' Y)
    (h : c.idem ≠ c'.idem ∨ d.idem ≠ d'.idem) (f : X ⟶ Y) : f = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  rw [componentCategory_iff_componentSubcategory] at hX hY
  rcases h with hne | hne
  · have h1 := leftUnitor_conj_naturality c.idem f
    have h2 : c.idem ▷ Y = 0 := by
      calc c.idem ▷ Y = c.idem ▷ Y ≫ c'.idem ▷ Y := by rw [hY.1, Category.comp_id]
        _ = 0 := by
          rw [← comp_whiskerRight, c.idem_comp_idem_eq_zero_of_ne c' hne,
            MonoidalPreadditive.zero_whiskerRight]
    rw [hX.1, h2] at h1
    simpa using h1
  · have h1 := rightUnitor_conj_naturality d.idem f
    have h2 : Y ◁ d.idem = 0 := by
      calc Y ◁ d.idem = Y ◁ d.idem ≫ Y ◁ d'.idem := by rw [hY.2, Category.comp_id]
        _ = 0 := by
          rw [← MonoidalCategory.whiskerLeft_comp, d.idem_comp_idem_eq_zero_of_ne d' hne,
            MonoidalPreadditive.whiskerLeft_zero]
    rw [hX.2, h2] at h1
    simpa using h1

/-- In a braided multifusion category the component categories `C_ij` with `i ≠ j` are
zero. -/
theorem isZero_of_componentCategory_of_braided [BraidedCategory C] {c d : UnitComponent C}
    (h : c.idem ≠ d.idem) {X : C} (hX : componentCategory k c d X) : IsZero X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  rw [componentCategory_iff_componentSubcategory] at hX
  have h1 : d.idem ▷ X = 𝟙 _ := by
    have h2 := BraidedCategory.braiding_naturality_right X d.idem
    rw [hX.2, Category.id_comp] at h2
    rw [← cancel_epi (β_ X (𝟙_ C)).hom, ← h2, Category.comp_id]
  have h3 : (c.idem ≫ d.idem) ▷ X = 𝟙 _ := by
    rw [comp_whiskerRight, hX.1, h1, Category.comp_id]
  rw [c.idem_comp_idem_eq_zero_of_ne d h, MonoidalPreadditive.zero_whiskerRight] at h3
  exact ((IsZero.iff_id_eq_zero _).2 h3.symm).of_iso (λ_ X).symm

end Splitting

section Tensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultifusion k C]

/-- The tensor product maps `C_ij × C_jl` to `C_il`. -/
theorem componentCategory_tensor {c d e : UnitComponent C} {X Y : C}
    (hX : componentCategory k c d X) (hY : componentCategory k d e Y) :
    componentCategory k c e (X ⊗ Y) := by
  rw [componentCategory_iff_componentSubcategory] at hX hY ⊢
  exact componentSubcategory_tensor hX hY

/-- The tensor product of an object of `C_ij` and an object of `C_j'l` is zero for
`j ≠ j'`. -/
theorem isZero_tensor_of_idem_ne {c d d' e : UnitComponent C} {X Y : C}
    (hX : componentCategory k c d X) (hY : componentCategory k d' e Y)
    (h : d.idem ≠ d'.idem) : IsZero (X ⊗ Y) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  rw [componentCategory_iff_componentSubcategory] at hX hY
  exact ComponentSanity.tensor_isZero hX hY (d.idem_comp_idem_eq_zero_of_ne d' h)

/-- The diagonal block `C_ii` acts on `C_ij` from the left by the tensor product of `C`. -/
theorem componentCategory_tensor_diagonal_left {c d : UnitComponent C} {X Y : C}
    (hX : c.diagonal X) (hY : componentCategory k c d Y) : componentCategory k c d (X ⊗ Y) := by
  rw [componentCategory_iff_componentSubcategory] at hY ⊢
  exact componentSubcategory_tensor
    ((DiagonalComponentSanity.diagonal_iff_componentSubcategory c X).1 hX) hY

/-- The diagonal block `C_jj` acts on `C_ij` from the right by the tensor product of `C`. -/
theorem componentCategory_tensor_diagonal_right {c d : UnitComponent C} {X Y : C}
    (hX : componentCategory k c d X) (hY : d.diagonal Y) : componentCategory k c d (X ⊗ Y) := by
  rw [componentCategory_iff_componentSubcategory] at hX ⊢
  exact componentSubcategory_tensor hX
    ((DiagonalComponentSanity.diagonal_iff_componentSubcategory d Y).1 hY)

/-- The component `𝟙_i` is a left unit on `C_ij`: `𝟙_i ⊗ X ≅ X` for `X` in `C_ij`. -/
theorem nonempty_tensor_iso_left {c d : UnitComponent C} {X : C}
    (h : componentCategory k c d X) : Nonempty (c.obj ⊗ X ≅ X) :=
  c.nonempty_tensor_iso_of_idem_whiskerRight_eq_id
    ((componentCategory_iff_componentSubcategory k c d X).1 h).1

/-- The component `𝟙_j` is a right unit on `C_ij`: `X ⊗ 𝟙_j ≅ X` for `X` in `C_ij`. -/
theorem nonempty_tensor_iso_right {c d : UnitComponent C} {X : C}
    (h : componentCategory k c d X) : Nonempty (X ⊗ d.obj ≅ X) :=
  d.nonempty_tensor_iso_of_whiskerLeft_idem_eq_id
    ((componentCategory_iff_componentSubcategory k c d X).1 h).2

/-- A right dual of an object of `C_ij` lies in `C_ji`. -/
theorem componentCategory_rightDual {c d : UnitComponent C} (X : C) [HasRightDual X]
    (h : componentCategory k c d X) : componentCategory k d c Xᘁ := by
  rw [componentCategory_iff_componentSubcategory] at h ⊢
  exact ComponentSanity.rightDual_mem X h

/-- A left dual of an object of `C_ij` lies in `C_ji`. -/
theorem componentCategory_leftDual {c d : UnitComponent C} (X : C) [HasLeftDual X]
    (h : componentCategory k c d X) : componentCategory k d c (ᘁX) := by
  rw [componentCategory_iff_componentSubcategory] at h ⊢
  exact ComponentSanity.leftDual_mem X h

end Tensor

section Diagonal

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultifusion k C] (c d : UnitComponent C)

/-- The component `𝟙_i` lies in the diagonal block `C_ii`. -/
theorem componentCategory_obj : componentCategory k c c c.obj := by
  rw [componentCategory_iff_componentSubcategory]
  exact UnitComponentSanity.componentSubcategory_obj c

/-- The component `𝟙_l` lies in `C_ij` only for `i = j = l`. -/
theorem componentCategory_obj_iff (e : UnitComponent C) :
    componentCategory k c d e.obj ↔ c.idem = e.idem ∧ d.idem = e.idem := by
  constructor
  · intro h
    exact idem_eq_of_componentCategory k e.not_isZero_obj h (componentCategory_obj k e)
  · rintro ⟨h1, h2⟩
    rw [componentCategory_congr k h1 h2]
    exact componentCategory_obj k e

/-- The unit object lies in `C_ij` only when `𝟙_i` and `𝟙_j` are the whole unit object. -/
theorem componentCategory_unit_iff :
    componentCategory k c d (𝟙_ C) ↔ c.idem = 𝟙 (𝟙_ C) ∧ d.idem = 𝟙 (𝟙_ C) := by
  rw [componentCategory_iff_componentSubcategory]
  exact ComponentSanity.unit_mem_iff c.idem d.idem

/-- The objects of the diagonal block `C_ii` are the objects of the diagonal component
category of `𝟙_i`, the monoidal category `TensorCat.UnitComponent.diagonalMonoidalCategory`
with unit object `𝟙_i` and the tensor product of `C`. -/
theorem componentCategory_self_eq_diagonal : componentCategory k c c = c.diagonal := by
  funext X
  rw [eq_iff_iff, componentCategory_iff_componentSubcategory,
    DiagonalComponentSanity.diagonal_iff_componentSubcategory]

/-- The diagonal block `C_ii` of a multifusion category over an algebraically closed field,
with the tensor product of `C` and the unit object `𝟙_i`, is a fusion category. -/
theorem isFusion_diagonal [IsAlgClosed k] : IsFusion k c.diagonal.FullSubcategory :=
  DiagonalComponentSanity.isFusion_diagonal c k

end Diagonal

section Examples

variable (k : Type) [Field k]

attribute [local instance] fgModuleCat_isMultifusion pairFGModuleCat_isMultifusion

/-- For the category of finite dimensional vector spaces the only component category is the
whole category. -/
theorem componentCategory_fgModuleCat (c d : UnitComponent (FGModuleCat.{0} k))
    (X : FGModuleCat.{0} k) : componentCategory k c d X := by
  rw [componentCategory_iff_componentSubcategory, UnitComponentSanity.idem_eq_id_fgModuleCat k c,
    UnitComponentSanity.idem_eq_id_fgModuleCat k d]
  exact ComponentSanity.mem_id_id X

/-- The unit object `(k, k)` of the category of pairs of finite dimensional vector spaces has
two components with different idempotents. -/
theorem exists_idem_ne_pairs :
    ∃ c d : UnitComponent (Discrete WalkingPair ⥤ FGModuleCat.{0} k), c.idem ≠ d.idem :=
  exists_unitComponent_idem_ne k
    (fun h => discreteFunctor_id_unit_ne_zero k WalkingPair ((IsZero.iff_id_eq_zero _).1 h))
    pairFGModuleCat_not_simple_unit

/-- The component categories `C_ij` with `i ≠ j` of the category of pairs of finite
dimensional vector spaces are zero. -/
theorem isZero_of_componentCategory_pairs
    (c d : UnitComponent (Discrete WalkingPair ⥤ FGModuleCat.{0} k)) (h : c.idem ≠ d.idem)
    (X : Discrete WalkingPair ⥤ FGModuleCat.{0} k) (hX : componentCategory k c d X) :
    IsZero X :=
  isZero_of_componentCategory_of_braided k h hX

/-- The unit object `(k, k)` of the category of pairs of finite dimensional vector spaces lies
in no component category. -/
theorem not_componentCategory_unit_pairs
    (c d : UnitComponent (Discrete WalkingPair ⥤ FGModuleCat.{0} k)) :
    ¬ componentCategory k c d (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{0} k)) := by
  intro h
  have hc := ((componentCategory_unit_iff k c d).1 h).1
  obtain ⟨e, e', hne⟩ := exists_idem_ne_pairs k
  have h1 : ∀ x : UnitComponent (Discrete WalkingPair ⥤ FGModuleCat.{0} k),
      x.idem = c.idem := fun x => by
    by_contra hx
    have h2 := x.idem_comp_idem_eq_zero_of_ne c hx
    rw [hc, Category.comp_id] at h2
    exact x.idem_ne_zero h2
  exact hne ((h1 e).trans (h1 e').symm)

/-- The component category `C_ij` of the category of pairs of finite dimensional vector
spaces, for the components of the unit pair at the indices `j` and `l`, consists of the pairs
that are zero at the other indices: `C_11` consists of the pairs `(V, 0)`, `C_22` of the pairs
`(0, W)`, and `C_12` and `C_21` of the zero objects. -/
theorem componentCategory_pairUnitComponent_iff (j l : WalkingPair)
    (X : Discrete WalkingPair ⥤ FGModuleCat.{0} k) :
    componentCategory k (pairUnitComponent k j) (pairUnitComponent k l) X ↔
      IsZero (X.obj ⟨WalkingPair.swap j⟩) ∧ IsZero (X.obj ⟨WalkingPair.swap l⟩) := by
  rw [componentCategory_iff_componentSubcategory]
  exact componentSubcategory_pairUnitIdempotent_iff j l X

/-- The pair `(V, W)` lies in the component category `C_11` of the category of pairs of finite
dimensional vector spaces exactly when `W` is zero. -/
theorem componentCategory_pairUnitComponent_left_pair (V W : FGModuleCat.{0} k) :
    componentCategory k (pairUnitComponent k .left) (pairUnitComponent k .left) (pair V W) ↔
      IsZero W :=
  (componentCategory_pairUnitComponent_iff k .left .left (pair V W)).trans and_self_iff

end Examples

end MultifusionComponentSanity

end TensorCat
