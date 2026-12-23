/-
Tests for the pointed pre-modular category of a pre-metric group.
-/
import Canon.TensorCat.PreMetricGroupCategory
import Canon.TensorCat.PointedFusion
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SimpleFamily
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.TrivialTwist

/-!
# Tests for `TensorCat.IsPreMetricGroupCategory`

* What the notion contains: a pre-modular category that is a pointed fusion category
  (`isPremodular_of_isPreMetricGroupCategory`, `isPointedFusion_of_isPreMetricGroupCategory`)
  with as many classes of simple objects as the group has elements (`rank_eq_card`); for the
  trivial group the unit object is the only simple object (`nonempty_iso_unit_of_subsingleton`).
* The category determines the group and the function `q` up to an isomorphism of groups
  (`exists_mulEquiv_of_isPreMetricGroupCategory`), and the double braiding of the objects of
  `g` and `h` is the scalar `q (g * h) / (q g * q h)` (`exists_double_braiding_eq`).
* Examples: the category of graded vector spaces of an abelian 3-cocycle `(ω, c)` with the
  twist `c g g` is a category `C(G, q)` for `q g = c g g` (`isPreMetricGroupCategory_twist`);
  so are the category of a bicharacter and the category with trivial braiding, for `q = 1`
  (`isPreMetricGroupCategory_ofBicharacter`, `isPreMetricGroupCategory_one`); the semion and
  the fermion on the group with two elements have `q = i` and `q = -1` at the generator
  (`isPreMetricGroupCategory_semion`, `isPreMetricGroupCategory_fermion`).
* Non-examples: the semion is not the category of the inverse form, and the fermion is not the
  category of the trivial form (`not_isPreMetricGroupCategory_semion_inv`,
  `not_isPreMetricGroupCategory_fermion_one`); the fermion with the trivial twist, a
  pre-modular category in which the generator has dimension `-1`, is not the category of its
  form (`not_isPreMetricGroupCategory_fermion_refl`); the graded vector spaces of the cyclic
  group of order four are not a category of the group of exponent two with four elements
  (`not_isPreMetricGroupCategory_cyclicFour_klein`), and those of the trivial group are not a
  category of the group with two elements (`not_isPreMetricGroupCategory_punit_two`).
-/

namespace TensorCat

namespace PreMetricGroupCategorySanity

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

universe w v u x x'

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {G : Type x} [CommGroup G] {q : G → kˣ}

/-- A category `C(G, q)` is pre-modular. -/
theorem isPremodular_of_isPreMetricGroupCategory (h : IsPreMetricGroupCategory k θ q) :
    IsPremodular k θ :=
  h.1

/-- A category `C(G, q)` is a pointed fusion category. -/
theorem isPointedFusion_of_isPreMetricGroupCategory (h : IsPreMetricGroupCategory k θ q) :
    IsPointedFusion k C :=
  ⟨h.1.1, h.2.1⟩

/-- The category determines the pre-metric group: if a category is `C(G, q)` and `C(G', q')`,
some isomorphism of the groups carries `q` to `q'`. -/
theorem exists_mulEquiv_of_isPreMetricGroupCategory {G' : Type x'} [CommGroup G']
    {q' : G' → kˣ} (h : IsPreMetricGroupCategory k θ q)
    (h' : IsPreMetricGroupCategory k θ q') : ∃ φ : G' ≃* G, ∀ g, q' g = q (φ g) := by
  obtain ⟨-, -, X, hs, hu, hm, -, ht⟩ := h
  obtain ⟨-, -, X', hs', hu', hm', -, ht'⟩ := h'
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_of_simple_families hs hu hm hs' hu' hm'
  refine ⟨φ, fun g => ?_⟩
  obtain ⟨e⟩ := hφ g
  have h1 := app_eq_smul_of_iso θ e.symm (ht (φ g))
  have := hs' g
  exact Units.ext (smul_id_injective_of_simple (X' g) ((ht' g).symm.trans h1))

/-- A category `C(G, q)` has as many classes of simple objects as `G` has elements. -/
theorem rank_eq_card (h : IsPreMetricGroupCategory k θ q) : rank C = Nat.card G := by
  obtain ⟨-, -, X, hs, hu, -⟩ := h
  have hb : Function.Bijective fun g => @SimpleClass.mk C _ _ (X g) (hs g) := by
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · have := hs a
      have := hs b
      exact eq_of_iso_of_simple_family hs hu ((SimpleClass.mk_eq_mk_iff (X a) (X b)).1 hab)
    · obtain ⟨g, ⟨e⟩, -⟩ := hu a.out inferInstance
      have := hs g
      exact ⟨g, ((SimpleClass.mk_eq_mk_iff (X g) a.out).2 ⟨e.symm⟩).trans
        (SimpleClass.mk_out a)⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hb)).symm

/-- For the trivial group, the unit object is, up to isomorphism, the only simple object of
a category `C(G, q)`. -/
theorem nonempty_iso_unit_of_subsingleton [Subsingleton G]
    (h : IsPreMetricGroupCategory k θ q) (S : C) (hS : Simple S) : Nonempty (S ≅ 𝟙_ C) := by
  obtain ⟨⟨hF, -⟩, -, X, -, hu, hm, -⟩ := h
  obtain ⟨e⟩ := nonempty_unit_iso_of_simple_family hu hm (IsFusion.simple_unit k C)
  obtain ⟨g, ⟨i⟩, -⟩ := hu S hS
  rw [Subsingleton.elim g 1] at i
  exact ⟨i ≪≫ e.symm⟩

/-- The bicharacter of `q` is the double braiding: in a category `C(G, q)` there are simple
objects `X g` with `X g ⊗ X h ≅ X (g * h)` such that the double braiding of `X g` and `X h`
is the scalar `q (g * h) / (q g * q h)`. -/
theorem exists_double_braiding_eq (h : IsPreMetricGroupCategory k θ q) :
    ∃ X : G → C, (∀ g, Simple (X g)) ∧ (∀ g h, Nonempty (X g ⊗ X h ≅ X (g * h))) ∧
      ∀ g h, (β_ (X g) (X h)).hom ≫ (β_ (X h) (X g)).hom =
        ((q (g * h) * (q g)⁻¹ * (q h)⁻¹ : kˣ) : k) • 𝟙 (X g ⊗ X h) := by
  obtain ⟨⟨hF, hR⟩, -, X, hs, -, hm, -, ht⟩ := h
  refine ⟨X, hs, hm, fun g h => ?_⟩
  let _ := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  obtain ⟨m⟩ := hm g h
  have h1 := app_eq_smul_of_iso θ m.symm (ht (g * h))
  have h2 := hR.1 (X g) (X h)
  have hten : ((q g : k) • 𝟙 (X g)) ⊗ₘ ((q h : k) • 𝟙 (X h)) =
      ((q g * q h : kˣ) : k) • 𝟙 (X g ⊗ X h) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id, Linear.smul_comp,
      Linear.comp_smul, Category.comp_id, smul_smul, Units.val_mul]
  rw [h1, ht g, ht h, hten, Linear.comp_smul, Linear.comp_smul, Category.comp_id] at h2
  have h3 := congrArg (fun f => (((q g * q h)⁻¹ : kˣ) : k) • f) h2
  simp only [smul_smul] at h3
  rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h3
  rw [← h3, mul_inv, mul_comm, ← mul_assoc]

end General

section Examples

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] [Finite G]

/-- The category of graded vector spaces of an abelian 3-cocycle `(ω, c)` on a finite abelian
group, with the twist `c g g`, is a category `C(G, q)` for `q g = c g g`. -/
theorem isPreMetricGroupCategory_twist (ζ : mulAbelianCocycles₃ G kˣ) :
    IsPreMetricGroupCategory k (VecG.twist ζ) fun g => ζ.1.2 g g :=
  ⟨VecG.isPremodular_twist ζ, VecG.isPointed k (toCocycle ζ),
    fun g => VecG.single k (toCocycle ζ) g, fun g => VecG.single_simple g,
    fun S hS => VecG.existsUnique_iso_single_of_simple (toCocycle ζ) S hS,
    fun g h => VecG.nonempty_single_tensor_single_iso g h, VecG.braiding_single_self ζ,
    VecG.twist_hom_app_single ζ⟩

/-- The category of a bicharacter `c` of a finite abelian group, the graded vector spaces
with the braiding `c g h` on the objects of `g` and `h`, is a category `C(G, q)` for the
quadratic form `q g = c g g`. -/
theorem isPreMetricGroupCategory_ofBicharacter (c : G → G → kˣ)
    (hl : ∀ a b x, c (a * b) x = c a x * c b x) (hr : ∀ x a b, c x (a * b) = c x a * c x b) :
    IsPreMetricGroupCategory k (VecG.twist (mulAbelianCocycles₃.ofBicharacter c hl hr))
      fun g => c g g :=
  isPreMetricGroupCategory_twist (mulAbelianCocycles₃.ofBicharacter c hl hr)

/-- The graded vector spaces of a finite abelian group with the trivial braiding are a
category `C(G, q)` for the trivial form `q = 1`. -/
theorem isPreMetricGroupCategory_one :
    IsPreMetricGroupCategory k (VecG.twist (1 : mulAbelianCocycles₃ G kˣ))
      fun _ : G => (1 : kˣ) :=
  isPreMetricGroupCategory_twist (1 : mulAbelianCocycles₃ G kˣ)

end Examples

section Concrete

open VecG

/-- The semion: the graded vector spaces of the group with two elements whose associativity
constraint is `-1` on the generator and whose braiding of the generator with itself is the
imaginary unit `i` form the category `C(G, q)` of the form with `q = i` at the generator. -/
theorem isPreMetricGroupCategory_semion :
    IsPreMetricGroupCategory ℂ (twist semion)
      fun a : Multiplicative (ZMod 2) => if a = genTwo then imagUnit else 1 := by
  have h := isPreMetricGroupCategory_twist semion
  have e : (fun g => semion.1.2 g g) = fun a => if a = genTwo then imagUnit else 1 := by
    funext a
    rw [semion_braid]
    by_cases ha : a = genTwo <;> simp [ha]
  rwa [e] at h

/-- The semion is not the category of the inverse form, with `q = i⁻¹` at the generator. -/
theorem not_isPreMetricGroupCategory_semion_inv :
    ¬ IsPreMetricGroupCategory ℂ (twist semion)
      fun a : Multiplicative (ZMod 2) => if a = genTwo then imagUnit⁻¹ else 1 := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_of_isPreMetricGroupCategory isPreMetricGroupCategory_semion h
  have hφg : φ genTwo = genTwo := by
    rcases eq_one_or_eq_genTwo (φ genTwo) with h0 | h0
    · exact absurd ((map_eq_one_iff φ φ.injective).1 h0) one_ne_genTwo.symm
    · exact h0
  have h1 := hφ genTwo
  rw [hφg, if_pos rfl, if_pos rfl] at h1
  have h2 : imagUnit * imagUnit = 1 := by
    nth_rewrite 1 [← h1]
    exact inv_mul_cancel _
  have h3 := congrArg Units.val h2
  simp [imagUnit] at h3
  norm_num at h3

/-- The fermion: the graded vector spaces of the group with two elements with the trivial
associativity constraint and the braiding `-1` of the generator with itself, the super vector
spaces, form the category `C(G, q)` of the form with `q = -1` at the generator. -/
theorem isPreMetricGroupCategory_fermion :
    IsPreMetricGroupCategory ℂ (twist fermion)
      fun a : Multiplicative (ZMod 2) => if a = genTwo then -1 else 1 := by
  have h := isPreMetricGroupCategory_twist fermion
  have e : (fun g => fermion.1.2 g g) = fun a => if a = genTwo then -1 else 1 := by
    funext a
    rw [fermion_braid]
    by_cases ha : a = genTwo <;> simp [ha]
  rwa [e] at h

/-- The fermion is not the category of the trivial form. -/
theorem not_isPreMetricGroupCategory_fermion_one :
    ¬ IsPreMetricGroupCategory ℂ (twist fermion) fun _ : Multiplicative (ZMod 2) => (1 : ℂˣ) := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_of_isPreMetricGroupCategory h isPreMetricGroupCategory_fermion
  have h1 := hφ genTwo
  rw [if_pos rfl] at h1
  have h2 := congrArg Units.val h1
  norm_num at h2

/-- The twist is part of the notion. With the trivial twist the fermion is a pre-modular
category, in which the object of the generator has dimension `-1`; it is not the category of
its form, whose twist at the generator is `-1`. -/
theorem isPremodular_and_not_isPreMetricGroupCategory_fermion_refl :
    IsPremodular ℂ (Iso.refl (𝟭 (VecG ℂ (toCocycle fermion)))) ∧
      ¬ IsPreMetricGroupCategory ℂ (Iso.refl (𝟭 (VecG ℂ (toCocycle fermion))))
        fun a : Multiplicative (ZMod 2) => if a = genTwo then -1 else 1 := by
  refine ⟨isPremodular_refl fermion fermion_pairing, ?_⟩
  rintro ⟨-, -, X, hs, -, -, -, ht⟩
  have h1 : 𝟙 (X genTwo) = ((-1 : ℂˣ) : ℂ) • 𝟙 (X genTwo) := by
    have h0 := ht genTwo
    simpa using h0
  have := hs genTwo
  have h2 : (1 : ℂ) = ((-1 : ℂˣ) : ℂ) :=
    smul_id_injective_of_simple (X genTwo) ((one_smul ℂ _).trans h1)
  norm_num at h2

/-- The group is part of the notion. The graded vector spaces of the cyclic group of order
four with the trivial braiding are not a category of the group of exponent two with four
elements. -/
theorem not_isPreMetricGroupCategory_cyclicFour_klein :
    ¬ IsPreMetricGroupCategory ℂ
      (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 4)) ℂˣ))
      fun _ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) => (1 : ℂˣ) := by
  intro h
  obtain ⟨φ, -⟩ := exists_mulEquiv_of_isPreMetricGroupCategory
    (isPreMetricGroupCategory_one (k := ℂ) (G := Multiplicative (ZMod 4))) h
  have h1 : ∀ y : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), y * y = 1 := by decide
  have h2 := congrArg φ (h1 (φ.symm (Multiplicative.ofAdd 1)))
  rw [φ.map_mul, φ.map_one, MulEquiv.apply_symm_apply] at h2
  exact absurd h2 (by decide)

/-- The simple objects of the family are pairwise non-isomorphic. The vector spaces, graded
by the trivial group, are not a category of the group with two elements. -/
theorem not_isPreMetricGroupCategory_punit_two :
    ¬ IsPreMetricGroupCategory ℂ (twist (1 : mulAbelianCocycles₃ PUnit ℂˣ))
      fun _ : Multiplicative (ZMod 2) => (1 : ℂˣ) := by
  intro h
  have h1 := rank_eq_card h
  rw [VecG.rank_eq, Nat.card_unique, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card] at h1
  exact absurd h1 (by decide)

end Concrete

end PreMetricGroupCategorySanity

end TensorCat
