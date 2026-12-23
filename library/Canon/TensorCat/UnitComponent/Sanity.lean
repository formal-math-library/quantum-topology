/-
Tests for the components of the unit object.
-/
import Canon.TensorCat.UnitComponent
import Canon.TensorCat.Component.Sanity
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.TensorCat.Component
import Canon.Lemmas.TensorCat.UnitEndVec
import Canon.CategoryTheory.Monoidal.Fusion.DiagonalRing.Sanity
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Tests for the components of the unit object

* First properties: the component `𝟙_i` is a direct summand of the unit object and is not
  zero; the image of a primitive idempotent is unique; different components are orthogonal;
  `𝟙_i ⊗ 𝟙_i ≅ 𝟙_i` and `𝟙_i ⊗ 𝟙_j = 0`.
* The unit object is the direct sum of its components, when their idempotents have sum the
  identity; in a multiring category over an algebraically closed field there are finitely many
  components and their idempotents have sum the identity.
* In an abelian category every primitive idempotent has a component, its image.
* Examples: the line is the only component of the unit object of the category of finite
  dimensional vector spaces, and of every category whose unit object has the scalars as
  endomorphisms; the unit object of the category of pairs of vector spaces has two components,
  and is not one of them.
* Links: the idempotents are the primitive idempotents of the ring of endomorphisms of the unit
  object; the object of the component for an idempotent `p` is the image of `p`; it lies in the
  diagonal component subcategory of `p`.
-/

namespace TensorCat

namespace UnitComponentSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The inclusion of a component followed by the projection is the identity: a component is a
direct summand of the unit object. -/
theorem ι_comp_π (c : UnitComponent C) : c.ι ≫ c.π = 𝟙 c.obj := by
  have := c.epi_π
  have := c.mono_ι
  have h : c.π ≫ (c.ι ≫ c.π) ≫ c.ι = c.π ≫ 𝟙 c.obj ≫ c.ι :=
    calc c.π ≫ (c.ι ≫ c.π) ≫ c.ι = (c.π ≫ c.ι) ≫ c.π ≫ c.ι := by simp only [Category.assoc]
      _ = c.π ≫ 𝟙 c.obj ≫ c.ι := by
        rw [c.π_comp_ι, c.idem_comp_idem, Category.id_comp, c.π_comp_ι]
  exact (cancel_mono c.ι).1 ((cancel_epi c.π).1 h)

/-- The idempotent of a component fixes its inclusion. -/
theorem ι_comp_idem (c : UnitComponent C) : c.ι ≫ c.idem = c.ι := by
  rw [← c.π_comp_ι, ← Category.assoc, ι_comp_π, Category.id_comp]

/-- The idempotent of a component fixes its projection. -/
theorem idem_comp_π (c : UnitComponent C) : c.idem ≫ c.π = c.π := by
  rw [← c.π_comp_ι, Category.assoc, ι_comp_π, Category.comp_id]

/-- A component of the unit object is not a zero object. -/
theorem not_isZero_obj (c : UnitComponent C) : ¬ IsZero c.obj := fun h =>
  c.idem_ne_zero (by rw [← c.π_comp_ι, h.eq_of_tgt c.π 0, zero_comp])

/-- The image of a primitive idempotent is unique: two components with the same idempotent
are isomorphic, by an isomorphism that commutes with the inclusions and the projections. -/
theorem exists_iso_of_idem_eq (c d : UnitComponent C) (h : c.idem = d.idem) :
    ∃ e : c.obj ≅ d.obj, e.hom ≫ d.ι = c.ι ∧ c.π ≫ e.hom = d.π := by
  refine ⟨⟨c.ι ≫ d.π, d.ι ≫ c.π, ?_, ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc d.π, d.π_comp_ι, ← h, ← Category.assoc, ι_comp_idem,
      ι_comp_π]
  · rw [Category.assoc, ← Category.assoc c.π, c.π_comp_ι, h, ← Category.assoc, ι_comp_idem,
      ι_comp_π]
  · change (c.ι ≫ d.π) ≫ d.ι = c.ι
    rw [Category.assoc, d.π_comp_ι, ← h, ι_comp_idem]
  · change c.π ≫ c.ι ≫ d.π = d.π
    rw [← Category.assoc, c.π_comp_ι, h, idem_comp_π]

/-- The product of the idempotent of a component with an idempotent endomorphism of the unit
object is zero or the idempotent of the component. -/
theorem idem_comp_eq_zero_or_eq (c : UnitComponent C) (g : 𝟙_ C ⟶ 𝟙_ C) (hg : g ≫ g = g) :
    c.idem ≫ g = 0 ∨ c.idem ≫ g = c.idem := by
  have hcomm : g ≫ c.idem = c.idem ≫ g := unit_end_comm _ _
  have hee := c.idem_comp_idem
  have h1 : (c.idem ≫ g) ≫ (c.idem ≫ g) = c.idem ≫ g :=
    calc (c.idem ≫ g) ≫ (c.idem ≫ g) = c.idem ≫ (g ≫ c.idem) ≫ g := by
          simp only [Category.assoc]
      _ = (c.idem ≫ c.idem) ≫ (g ≫ g) := by rw [hcomm]; simp only [Category.assoc]
      _ = c.idem ≫ g := by rw [hee, hg]
  have h2 : (c.idem ≫ g) ≫ c.idem = c.idem ≫ g := by
    rw [Category.assoc, hcomm, ← Category.assoc, hee]
  have h3 : c.idem ≫ (c.idem ≫ g) = c.idem ≫ g := by rw [← Category.assoc, hee]
  rcases c.eq_zero_or_eq_zero (c.idem ≫ g) (c.idem - c.idem ≫ g) h1
      (by simp only [Preadditive.sub_comp, Preadditive.comp_sub, hee, h1, h2, h3]; abel)
      (by simp only [Preadditive.comp_sub, h1, h2, sub_self])
      (by simp only [Preadditive.sub_comp, h1, h3, sub_self])
      (by abel) with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h).symm

/-- Different components are orthogonal: the product of their idempotents is zero. -/
theorem idem_comp_idem_eq_zero_of_ne (c d : UnitComponent C) (h : c.idem ≠ d.idem) :
    c.idem ≫ d.idem = 0 := by
  rcases idem_comp_eq_zero_or_eq c d.idem d.idem_comp_idem with h1 | h1
  · exact h1
  · rcases idem_comp_eq_zero_or_eq d c.idem c.idem_comp_idem with h2 | h2
    · rw [unit_end_comm, h2]
    · exact absurd (h1.symm.trans ((unit_end_comm _ _).trans h2)) h

/-- The inclusion of a component followed by the projection to a different component is
zero. -/
theorem ι_comp_π_eq_zero_of_ne (c d : UnitComponent C) (h : c.idem ≠ d.idem) :
    c.ι ≫ d.π = 0 := by
  have := c.epi_π
  have := d.mono_ι
  have h1 : c.π ≫ (c.ι ≫ d.π) ≫ d.ι = c.π ≫ 0 ≫ d.ι := by
    rw [zero_comp, comp_zero, Category.assoc, ← Category.assoc, c.π_comp_ι, d.π_comp_ι,
      idem_comp_idem_eq_zero_of_ne c d h]
  exact (cancel_mono d.ι).1 ((cancel_epi c.π).1 h1)

/-- The component `𝟙_i` lies in the diagonal component subcategory `C_ii` of its idempotent. -/
theorem componentSubcategory_obj (c : UnitComponent C) :
    componentSubcategory c.idem c.idem c.obj := by
  have h := componentSubcategory_retract (⟨c.ι, c.π, ι_comp_π c⟩ : Retract c.obj (𝟙_ C))
  rwa [c.π_comp_ι] at h

/-- The tensor product of a component with itself is the component: `𝟙_i ⊗ 𝟙_i ≅ 𝟙_i`. -/
theorem nonempty_tensor_self_iso (c : UnitComponent C) : Nonempty (c.obj ⊗ c.obj ≅ c.obj) :=
  ComponentSanity.retract_tensor_self_iso ⟨c.ι, c.π, ι_comp_π c⟩

/-- The tensor product of two different components is zero: `𝟙_i ⊗ 𝟙_j = 0`. -/
theorem isZero_tensor_of_ne [MonoidalPreadditive C] (c d : UnitComponent C)
    (h : c.idem ≠ d.idem) : IsZero (c.obj ⊗ d.obj) :=
  ComponentSanity.retract_tensor_isZero ⟨c.ι, c.π, ι_comp_π c⟩ ⟨d.ι, d.π, ι_comp_π d⟩
    (by
      change (c.π ≫ c.ι) ≫ d.π ≫ d.ι = 0
      rw [c.π_comp_ι, d.π_comp_ι]
      exact idem_comp_idem_eq_zero_of_ne c d h)

/-- The idempotent of a component is a primitive idempotent of the ring of endomorphisms of
the unit object. -/
theorem isPrimitiveIdempotentElem_idem (c : UnitComponent C) :
    IsPrimitiveIdempotentElem (A := End (𝟙_ C)) c.idem :=
  @IsPrimitiveIdempotentElem.mk (End (𝟙_ C)) _ c.idem c.idem_comp_idem c.idem_ne_zero
    fun f g hf hg hfg hgf hsum => c.eq_zero_or_eq_zero f g hf hg hgf hfg hsum

open Classical in
/-- The unit object with the inclusions and the projections of a family of components with
pairwise different idempotents. -/
noncomputable def unitBicone {J : Type w} (c : J → UnitComponent C)
    (hc : Function.Injective fun j => (c j).idem) : Bicone fun j => (c j).obj where
  pt := 𝟙_ C
  π j := (c j).π
  ι j := (c j).ι
  ι_π j j' := by
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl, eqToHom_refl]
      exact ι_comp_π (c j)
    · rw [dif_neg h]
      exact ι_comp_π_eq_zero_of_ne _ _ fun h' => h (hc h')

/-- The unit object is the direct sum of its components: for a finite family of components
with pairwise different idempotents whose sum is the identity, the unit object with the
inclusions and the projections of the components is their direct sum. -/
theorem nonempty_isBilimit_unitBicone {J : Type w} [Fintype J] (c : J → UnitComponent C)
    (hc : Function.Injective fun j => (c j).idem) (hsum : ∑ j, (c j).idem = 𝟙 (𝟙_ C)) :
    Nonempty (unitBicone c hc).IsBilimit :=
  ⟨isBilimitOfTotal _ (by
    change ∑ j, (c j).π ≫ (c j).ι = 𝟙 (𝟙_ C)
    rw [← hsum]
    exact Finset.sum_congr rfl fun j _ => (c j).π_comp_ι)⟩

end General

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- In an abelian category every primitive idempotent of the ring of endomorphisms of the unit
object has a component: its image. -/
noncomputable def ofPrimitive (p : End (𝟙_ C)) (hp : IsPrimitiveIdempotentElem p) :
    UnitComponent C where
  idem := p
  idem_comp_idem := hp.isIdempotentElem.eq
  idem_ne_zero := hp.ne_zero
  eq_zero_or_eq_zero e f he hf hef hfe hsum := hp.eq_zero_or_eq_zero e f he hf hfe hef hsum
  obj := Limits.image (p : 𝟙_ C ⟶ 𝟙_ C)
  π := factorThruImage (p : 𝟙_ C ⟶ 𝟙_ C)
  ι := image.ι (p : 𝟙_ C ⟶ 𝟙_ C)
  epi_π := inferInstance
  mono_ι := inferInstance
  π_comp_ι := image.fac _

/-- In an abelian category the idempotents of the components of the unit object are exactly
the primitive idempotents of the ring of endomorphisms of the unit object. -/
theorem exists_idem_eq_iff (p : End (𝟙_ C)) :
    (∃ c : UnitComponent C, c.idem = p) ↔ IsPrimitiveIdempotentElem p :=
  ⟨fun ⟨c, hc⟩ => hc ▸ isPrimitiveIdempotentElem_idem c, fun hp => ⟨ofPrimitive p hp, rfl⟩⟩

/-- The object of a component with idempotent `p` is the image of `p`, the object
`CategoryTheory.MonoidalCategory.unitComponent p`. -/
theorem nonempty_obj_iso_unitComponent (c : UnitComponent C) :
    Nonempty (c.obj ≅ CategoryTheory.MonoidalCategory.unitComponent c.idem) := by
  obtain ⟨e, -, -⟩ := exists_iso_of_idem_eq c
    (ofPrimitive c.idem (isPrimitiveIdempotentElem_idem c)) rfl
  exact ⟨e⟩

end Abelian

section Multiring

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- In a multiring category over an algebraically closed field the unit object has finitely
many components: there is a finite family of components with pairwise different idempotents
such that every component has the idempotent of a member of the family, and the sum of the
idempotents of the family is the identity. By `nonempty_isBilimit_unitBicone` the unit object
is the direct sum of the components of the family. Moreover the product of the idempotent of a
component with an endomorphism of the unit object is a scalar multiple of the idempotent. -/
theorem exists_fin_components_of_isMultiringCategory [IsMultiringCategory k C] :
    ∃ (m : ℕ) (c : Fin m → UnitComponent C), Function.Injective (fun j => (c j).idem) ∧
      (∀ d : UnitComponent C, ∃ j, d.idem = (c j).idem) ∧ ∑ j, (c j).idem = 𝟙 (𝟙_ C) ∧
        ∀ j (g : 𝟙_ C ⟶ 𝟙_ C), ∃ a : k, (c j).idem ≫ g = a • (c j).idem := by
  classical
  obtain ⟨-, m, ⟨φ⟩⟩ := IsMultiringCategory.semisimple_end_tensorUnit (C := C) k
  let p : Fin m → End (𝟙_ C) := fun j => φ.symm (Pi.single j 1)
  have hφp : ∀ j, φ (p j) = Pi.single j 1 := fun j => φ.apply_symm_apply _
  have hpp : ∀ j, p j * p j = p j := fun j => by
    apply φ.injective
    rw [map_mul, hφp, ← Pi.single_mul, mul_one]
  have hp0 : ∀ j, p j ≠ 0 := fun j h => by
    have h1 := congrFun (congrArg φ h) j
    rw [hφp, map_zero, Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hprim : ∀ j, IsPrimitiveIdempotentElem (p j) := fun j =>
    ⟨hpp j, hp0 j, fun e f he hf hef _ hsum => by
      have hsum' : φ e + φ f = Pi.single j 1 := by rw [← map_add, hsum, hφp]
      have hef' : φ e * φ f = 0 := by rw [← map_mul, hef, map_zero]
      have he' : φ e * φ e = φ e := by rw [← map_mul, he.eq]
      have hf' : φ f * φ f = φ f := by rw [← map_mul, hf.eq]
      have hoff : ∀ i, i ≠ j → φ e i = 0 ∧ φ f i = 0 := fun i hi => by
        have h1 : φ e i + φ f i = 0 := by
          have := congrFun hsum' i
          rwa [Pi.add_apply, Pi.single_eq_of_ne hi] at this
        have h2 : φ e i * φ f i = 0 := congrFun hef' i
        have h3 : φ e i * φ e i = φ e i := congrFun he' i
        have h4 : φ f i * φ f i = φ f i := congrFun hf' i
        exact ⟨by linear_combination (-1 : k) * h3 + φ e i * h1 - h2,
          by linear_combination (-1 : k) * h4 + φ f i * h1 - h2⟩
      rcases mul_eq_zero.1 (congrFun hef' j) with h | h
      · refine Or.inl (φ.injective ?_)
        rw [map_zero]
        funext i
        by_cases hi : i = j
        · rw [hi]; exact h
        · exact (hoff i hi).1
      · refine Or.inr (φ.injective ?_)
        rw [map_zero]
        funext i
        by_cases hi : i = j
        · rw [hi]; exact h
        · exact (hoff i hi).2⟩
  refine ⟨m, fun j => ofPrimitive (p j) (hprim j), fun i j hij => ?_, fun d => ?_, ?_,
    fun j g => ?_⟩
  · have h1 := congrFun (congrArg φ (show p i = p j from hij)) i
    rw [hφp, hφp, Pi.single_eq_same] at h1
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at h1
    exact one_ne_zero h1
  · have hd0 : φ d.idem ≠ 0 := fun h => d.idem_ne_zero (φ.injective (by rw [h, map_zero]))
    obtain ⟨i, hi⟩ : ∃ i, φ d.idem i ≠ 0 := by
      by_contra hall
      exact hd0 (funext fun i => not_not.1 fun h => hall ⟨i, h⟩)
    have hne : d.idem ≫ p i ≠ 0 := fun h => by
      have h0 : p i * (show End (𝟙_ C) from d.idem) = 0 := h
      have h1 := congrFun (congrArg φ h0) i
      rw [map_mul, hφp, map_zero, Pi.mul_apply, Pi.single_eq_same, one_mul, Pi.zero_apply] at h1
      exact hi h1
    refine ⟨i, ?_⟩
    have h1 : d.idem ≫ p i = d.idem :=
      (idem_comp_eq_zero_or_eq d (p i) (hpp i)).resolve_left hne
    have h2 : p i ≫ d.idem = p i :=
      (idem_comp_eq_zero_or_eq (ofPrimitive (p i) (hprim i)) d.idem d.idem_comp_idem).resolve_left
        (by rw [show (ofPrimitive (p i) (hprim i)).idem = p i from rfl, unit_end_comm]; exact hne)
    exact h1.symm.trans ((unit_end_comm _ _).trans h2)
  · change ∑ j, p j = 1
    apply φ.injective
    rw [map_sum, map_one]
    simp only [hφp]
    exact Finset.univ_sum_single (1 : Fin m → k)
  · refine ⟨φ g j, ?_⟩
    change (show End (𝟙_ C) from g) * p j = φ g j • p j
    apply φ.injective
    rw [map_mul, map_smul, hφp]
    funext i
    by_cases hi : i = j
    · rw [hi, Pi.mul_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    · rw [Pi.mul_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, mul_zero, smul_zero]

/-- In a multiring category over an algebraically closed field the endomorphisms of a
component of the unit object are the scalars: `End(𝟙_i) = k`. -/
theorem exists_eq_smul_id_obj_of_isMultiringCategory [IsMultiringCategory k C]
    (d : UnitComponent C) (f : d.obj ⟶ d.obj) : ∃ a : k, f = a • 𝟙 d.obj := by
  obtain ⟨m, c, -, hall, -, hscal⟩ := exists_fin_components_of_isMultiringCategory (C := C) k
  obtain ⟨j, hj⟩ := hall d
  obtain ⟨a, ha⟩ := hscal j (d.π ≫ f ≫ d.ι)
  rw [← hj] at ha
  refine ⟨a, ?_⟩
  have h1 : d.ι ≫ (d.idem ≫ d.π ≫ f ≫ d.ι) ≫ d.π = f := by
    rw [← Category.assoc d.idem, idem_comp_π]
    simp only [Category.assoc]
    rw [ι_comp_π, Category.comp_id, ← Category.assoc, ι_comp_π, Category.id_comp]
  rw [← h1, ha, Linear.smul_comp, Linear.comp_smul, idem_comp_π, ι_comp_π]

end Multiring

section Ring

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- When the endomorphisms of the unit object are the scalars, as in a ring category, the unit
object is a component of itself, with idempotent the identity. -/
def unit (hb : Function.Bijective fun a : k => a • 𝟙 (𝟙_ C)) : UnitComponent C where
  idem := 𝟙 _
  idem_comp_idem := Category.id_comp _
  idem_ne_zero h := one_ne_zero (hb.1 (show (1 : k) • 𝟙 (𝟙_ C) = (0 : k) • 𝟙 (𝟙_ C) by
    rw [one_smul, zero_smul, h]))
  eq_zero_or_eq_zero e f _ _ hef _ _ := by
    obtain ⟨a, rfl⟩ := hb.2 e
    obtain ⟨b, rfl⟩ := hb.2 f
    have h : (a * b) • 𝟙 (𝟙_ C) = (0 : k) • 𝟙 (𝟙_ C) := by
      rw [zero_smul, ← hef, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
    rcases mul_eq_zero.1 (hb.1 h) with h | h
    · exact Or.inl (by rw [h]; exact zero_smul k _)
    · exact Or.inr (by rw [h]; exact zero_smul k _)
  obj := 𝟙_ C
  π := 𝟙 _
  ι := 𝟙 _
  epi_π := inferInstance
  mono_ι := inferInstance
  π_comp_ι := Category.id_comp _

/-- When the endomorphisms of the unit object are the scalars, the identity is the idempotent
of every component of the unit object: the unit object has one component. -/
theorem idem_eq_id_of_bijective (hb : Function.Bijective fun a : k => a • 𝟙 (𝟙_ C))
    (c : UnitComponent C) : c.idem = 𝟙 (𝟙_ C) := by
  obtain ⟨a, ha⟩ := hb.2 c.idem
  change a • 𝟙 (𝟙_ C) = c.idem at ha
  have h1 : (a * a) • 𝟙 (𝟙_ C) = a • 𝟙 (𝟙_ C) := by
    have h := c.idem_comp_idem
    rw [← ha, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at h
    exact h
  have h2 : a * a = a := hb.1 h1
  have h3 : a ≠ 0 := fun h => c.idem_ne_zero (by rw [← ha, h, zero_smul])
  rw [← ha, mul_left_cancel₀ h3 (h2.trans (mul_one a).symm), one_smul]

/-- When the endomorphisms of the unit object are the scalars, every component of the unit
object is isomorphic to the unit object. -/
theorem nonempty_obj_iso_unit_of_bijective (hb : Function.Bijective fun a : k => a • 𝟙 (𝟙_ C))
    (c : UnitComponent C) : Nonempty (c.obj ≅ 𝟙_ C) := by
  obtain ⟨e, -, -⟩ := exists_iso_of_idem_eq c (unit k hb) (idem_eq_id_of_bijective k hb c)
  exact ⟨e⟩

end Ring

section Vec

variable (k : Type) [Field k]

/-- The endomorphisms of the line are the scalars. -/
theorem bijective_smul_id_fgModuleCat :
    Function.Bijective fun a : k => a • 𝟙 (𝟙_ (FGModuleCat.{0} k)) :=
  ⟨fun a b h => (fgModuleCat_smul_id_unit_eq_iff k a b).1 h,
    fun φ => ⟨_, (fgModuleCat_unit_end_eq_smul_id k φ).symm⟩⟩

/-- The unit object of the category of finite dimensional vector spaces has a component. -/
theorem nonempty_unitComponent_fgModuleCat : Nonempty (UnitComponent (FGModuleCat.{0} k)) :=
  ⟨unit k (bijective_smul_id_fgModuleCat k)⟩

/-- The identity is the idempotent of every component of the unit object of the category of
finite dimensional vector spaces. -/
theorem idem_eq_id_fgModuleCat (c : UnitComponent (FGModuleCat.{0} k)) :
    c.idem = 𝟙 (𝟙_ (FGModuleCat.{0} k)) :=
  idem_eq_id_of_bijective k (bijective_smul_id_fgModuleCat k) c

/-- Every component of the unit object of the category of finite dimensional vector spaces is
the line. -/
theorem nonempty_obj_iso_unit_fgModuleCat (c : UnitComponent (FGModuleCat.{0} k)) :
    Nonempty (c.obj ≅ 𝟙_ (FGModuleCat.{0} k)) :=
  nonempty_obj_iso_unit_of_bijective k (bijective_smul_id_fgModuleCat k) c

end Vec

section Pairs

open CategoryTheory.DiagonalRingSanity.VecTwoModel

variable (k : Type) [Field k]

/-- The unit object `(k, k)` of the category of pairs of finite dimensional vector spaces has
a component whose idempotent is the identity on the first line and zero on the second. -/
theorem exists_idem_eq_p₀_pairs : ∃ c : UnitComponent (VecTwo k), c.idem = p₀ k :=
  ⟨ofPrimitive (p₀ k) (isPrimitiveIdempotentElem_p₀ k), rfl⟩

/-- The unit object of the category of pairs of finite dimensional vector spaces is not a
component of itself: the identity is not the idempotent of a component. -/
theorem not_exists_idem_eq_id_pairs :
    ¬ ∃ c : UnitComponent (Discrete (Fin 2) ⥤ FGModuleCat.{0} k),
      c.idem = 𝟙 (𝟙_ (Discrete (Fin 2) ⥤ FGModuleCat.{0} k)) := by
  rintro ⟨c, hc⟩
  have hp := isPrimitiveIdempotentElem_p₀ k
  obtain ⟨q, hq⟩ : ∃ q : 𝟙_ (VecTwo k) ⟶ 𝟙_ (VecTwo k), q = p₀ k := ⟨_, rfl⟩
  have hqq : q ≫ q = q := by rw [hq]; exact hp.isIdempotentElem.eq
  rcases c.eq_zero_or_eq_zero q (𝟙 _ - q) hqq
      (by simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
        Category.comp_id, hqq]; abel)
      (by simp only [Preadditive.comp_sub, Category.comp_id, hqq, sub_self])
      (by simp only [Preadditive.sub_comp, Category.id_comp, hqq, sub_self])
      (by rw [hc]; abel) with h | h
  · exact hp.ne_zero (hq ▸ h)
  · exact p₀_ne_one k (hq ▸ (sub_eq_zero.1 h).symm)

/-- The unit object of the category of pairs of finite dimensional vector spaces has a
component that is not the whole unit object: its idempotent is not the identity. -/
theorem exists_idem_ne_id_pairs :
    ∃ c : UnitComponent (Discrete (Fin 2) ⥤ FGModuleCat.{0} k),
      c.idem ≠ 𝟙 (𝟙_ (Discrete (Fin 2) ⥤ FGModuleCat.{0} k)) := by
  obtain ⟨c, hc⟩ := exists_idem_eq_p₀_pairs k
  exact ⟨c, fun h => p₀_ne_one k (hc.symm.trans h)⟩

/-- The category of pairs of finite dimensional vector spaces over an algebraically closed
field is a multiring category: its unit object has finitely many components, whose
idempotents have sum the identity. -/
theorem exists_fin_components_pairs [IsAlgClosed k] :
    ∃ (m : ℕ) (c : Fin m → UnitComponent (VecTwo k)),
      Function.Injective (fun j => (c j).idem) ∧
        (∀ d : UnitComponent (VecTwo k), ∃ j, d.idem = (c j).idem) ∧
          ∑ j, (c j).idem = 𝟙 (𝟙_ (VecTwo k)) := by
  have := isMultiringCategory k
  obtain ⟨m, c, h1, h2, h3, -⟩ := exists_fin_components_of_isMultiringCategory (C := VecTwo k) k
  exact ⟨m, c, h1, h2, h3⟩

end Pairs

end UnitComponentSanity

end TensorCat
