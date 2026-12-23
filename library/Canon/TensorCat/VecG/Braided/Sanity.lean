import Canon.TensorCat.VecG.Braided
import Canon.Lemmas.AbelianCocycle.Basic
import Canon.Lemmas.Checks.GradedBraidings
import Canon.Lemmas.TensorCat.VecG.Fusion
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Tests for the braiding of graded vector spaces

General facts, for an abelian 3-cocycle `(ω, c)` on an abelian group `G`:

* the braiding of `X ⊗ Y` is the exchange of the factors scaled by `c` at the two degrees, and
  the associator is scaled by `ω`;
* the braiding of `δ_g` with itself is the scalar `c g g` (Etingof–Gelaki–Nikshych–Ostrik,
  *Tensor categories*, Exercise 8.4.5);
* the double braiding is the scalar `c g h * c h g` on a pair of basis vectors of degrees `g`
  and `h`, and the braiding is symmetric exactly when all these scalars are `1`;
* the self-braiding scalars form a quadratic function with polarisation the double braiding
  scalars (Lemma 8.4.2);
* conversely, scalars satisfying the two hexagon axioms on lines form an abelian 3-cocycle
  (Exercise 8.4.3), and every braiding of the monoidal category with associator `ω` is the exchange
  scaled by exactly one `c`, for which `(ω, c)` is an abelian 3-cocycle;
* over a field and for a finite group the category is fusion, and a bicharacter `β` gives the
  braiding `x₁ ⊗ x₂ ↦ β g₁ g₂ • (x₂ ⊗ x₁)`.

Examples:

* the trivial abelian 3-cocycle gives the exchange of the factors, a symmetric braiding
  (Example 8.2.1 of the same book);
* super vector spaces: on the group with two elements, trivial associator and `c = -1` on the
  pair of generators; the braiding is symmetric and the odd line braids with itself by `-1`
  (Example 8.2.2);
* the semion: non-trivial associator and `c` a square root of `-1` on the pair of generators;
  the double braiding of the non-trivial line with itself is `-1`, so the braiding is not
  symmetric.

The concrete examples are over the field `ZMod 5`, where `2` is a square root of `-1`.
-/

namespace TensorCat

namespace VecGBraidedSanity

open CategoryTheory MonoidalCategory groupCohomology VecG

universe u v

section General

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G]
  (ζ : mulAbelianCocycles₃ G kˣ)

/-- The braiding is the exchange of the two factors, scaled on the basis vector `(i, j)` by
`c` at the degrees of `i` and `j`. -/
theorem mat_braiding_hom (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (p : X.ι × Y.ι)
    (q : Y.ι × X.ι) :
    mat (β_ X Y).hom p q =
      if (p.2, p.1) = q then (ζ.1.2 (X.deg p.1) (Y.deg p.2) : k) else 0 :=
  rfl

/-- The associator of the underlying monoidal category is scaled by the first component of
the abelian 3-cocycle. -/
theorem mat_associator_hom_toCocycle (X Y Z : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    (p : (X.ι × Y.ι) × Z.ι) (q : X.ι × Y.ι × Z.ι) :
    mat (α_ X Y Z).hom p q =
      if (p.1.1, p.1.2, p.2) = q then (ζ.1.1 (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2) : k)
      else 0 :=
  rfl

/-- On the one-dimensional objects, the braiding `δ_g ⊗ δ_h ⟶ δ_h ⊗ δ_g` is the scalar
`c g h`. -/
theorem mat_braiding_single (g h : G) (p q : PUnit × PUnit) :
    mat (β_ (single k (mulAbelianCocycles₃.toCocycle ζ) g)
      (single k (mulAbelianCocycles₃.toCocycle ζ) h)).hom p q = (ζ.1.2 g h : k) :=
  rfl

/-- The braiding of `δ_g` with itself is the scalar `c g g`. -/
theorem braiding_single_self (g : G) :
    (β_ (single k (mulAbelianCocycles₃.toCocycle ζ) g)
        (single k (mulAbelianCocycles₃.toCocycle ζ) g)).hom =
      (ζ.1.2 g g : k) • 𝟙 _ := by
  apply hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [mat_braiding_hom, mat_smul, Matrix.smul_apply, mat_id, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, if_pos rfl]

/-- The self-braiding scalars `q(g) = c g g` form a quadratic function: the object
`δ_g ⊗ δ_h`, of degree `g * h`, braids with itself by `q(g) q(h) b(g,h)`, where
`b(g,h) = c g h * c h g` is the double braiding scalar. -/
theorem mat_braiding_tensor_single_self (g h : G) (p q : (PUnit × PUnit) × PUnit × PUnit) :
    mat (β_ (single k (mulAbelianCocycles₃.toCocycle ζ) g ⊗
          single k (mulAbelianCocycles₃.toCocycle ζ) h)
        (single k (mulAbelianCocycles₃.toCocycle ζ) g ⊗
          single k (mulAbelianCocycles₃.toCocycle ζ) h)).hom p q =
      (ζ.1.2 g g : k) * (ζ.1.2 h h : k) * ((ζ.1.2 g h : k) * (ζ.1.2 h g : k)) := by
  have h₁ : (ζ.1.2 (g * h) (g * h) : k) =
      (ζ.1.2 g g : k) * (ζ.1.2 h h : k) * ((ζ.1.2 g h : k) * (ζ.1.2 h g : k)) := by
    have h₂ := congrArg Units.val (IsAbelianMulCocycle₃.quad_mul ζ.2 g h)
    simp only [Units.val_mul] at h₂
    rw [h₂]
    ring
  rw [← h₁]
  rfl

/-- The double braiding is diagonal, with the scalar `c g h * c h g` on a pair of basis
vectors of degrees `g` and `h`. -/
theorem mat_double_braiding (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (p q : X.ι × Y.ι) :
    mat ((β_ X Y).hom ≫ (β_ Y X).hom) p q =
      if p = q then (ζ.1.2 (X.deg p.1) (Y.deg p.2) : k) * (ζ.1.2 (Y.deg p.2) (X.deg p.1) : k)
      else 0 := by
  have hβ : (β_ Y X).hom = mono (Equiv.prodComm Y.ι X.ι) (degPreserving_prodComm Y X)
      (fun r : Y.ι × X.ι => (ζ.1.2 (Y.deg r.1) (X.deg r.2) : k)) := rfl
  rw [hβ, mat_comp_mono, mat_braiding_hom]
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  change (if (j, i) = (j', i') then (ζ.1.2 (X.deg i) (Y.deg j) : k) else 0) *
      (ζ.1.2 (Y.deg j') (X.deg i') : k) =
    if (i, j) = (i', j') then (ζ.1.2 (X.deg i) (Y.deg j) : k) * (ζ.1.2 (Y.deg j) (X.deg i) : k)
    else 0
  by_cases h : (i, j) = (i', j')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg, zero_mul]
    intro h'
    exact h (Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h'))

/-- The braiding is symmetric exactly when `c g h * c h g = 1` for all `g` and `h`. -/
theorem symmetric_iff :
    (∀ X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ), (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _) ↔
      ∀ g h : G, ζ.1.2 g h * ζ.1.2 h g = 1 := by
  constructor
  · intro H g h
    have h₁ : mat ((β_ (single k (mulAbelianCocycles₃.toCocycle ζ) g)
          (single k (mulAbelianCocycles₃.toCocycle ζ) h)).hom ≫ (β_ _ _).hom)
        (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) =
        mat (𝟙 (single k (mulAbelianCocycles₃.toCocycle ζ) g ⊗
          single k (mulAbelianCocycles₃.toCocycle ζ) h))
          (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) := by
      rw [H]
    rw [mat_double_braiding, if_pos rfl, mat_id, Matrix.one_apply_eq] at h₁
    apply Units.ext
    rw [Units.val_mul, Units.val_one]
    exact h₁
  · intro H X Y
    apply hom_ext
    intro p q
    rw [mat_double_braiding, mat_id, Matrix.one_apply]
    by_cases h : p = q
    · rw [if_pos h, if_pos h, ← Units.val_mul, H, Units.val_one]
    · rw [if_neg h, if_neg h]

/-- The converse direction: scalars `c` whose exchanges satisfy both hexagon axioms on the
lines `δ_g` form, with the associator `ω`, an abelian 3-cocycle. -/
theorem isAbelianMulCocycle₃_of_hexagons {ω : mulCocycles₃ G kˣ} (c : G → G → kˣ)
    (hf : ∀ X Y Z : VecG k ω,
      (α_ X Y Z).hom ≫ (braidingIso c X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
        (braidingIso c X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (braidingIso c X Z).hom)
    (hr : ∀ X Y Z : VecG k ω,
      (α_ X Y Z).inv ≫ (braidingIso c (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
        X ◁ (braidingIso c Y Z).hom ≫ (α_ X Z Y).inv ≫ (braidingIso c X Z).hom ▷ Y) :
    IsAbelianMulCocycle₃ ω.1 c := by
  refine ⟨ω.2, fun a b d => ?_, fun a b d => ?_⟩
  · have h := hf (single k ω a) (single k ω b) (single k ω d)
    rw [braidingIso_hom, braidingIso_hom, braidingIso_hom, associator_hom_eq, associator_hom_eq,
      associator_hom_eq, mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono,
      mono_comp_mono, mono_comp_mono] at h
    have h₁ := congrArg (fun f => mat f ((PUnit.unit, PUnit.unit), PUnit.unit)
      (PUnit.unit, PUnit.unit, PUnit.unit)) h
    rw [mat_mono_apply, mat_mono_apply] at h₁
    change (ω.1 a b d : k) * ((c a (b * d) : k) * (ω.1 b d a : k)) =
      (c a b : k) * ((ω.1 b a d : k) * (c a d : k)) at h₁
    apply Units.ext
    simp only [Units.val_mul]
    linear_combination h₁
  · have h := hr (single k ω a) (single k ω b) (single k ω d)
    rw [braidingIso_hom, braidingIso_hom, braidingIso_hom, associator_inv_eq, associator_inv_eq,
      associator_inv_eq, mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono,
      mono_comp_mono, mono_comp_mono] at h
    have h₁ := congrArg (fun f => mat f (PUnit.unit, PUnit.unit, PUnit.unit)
      ((PUnit.unit, PUnit.unit), PUnit.unit)) h
    rw [mat_mono_apply, mat_mono_apply] at h₁
    change (((ω.1 a b d)⁻¹ : kˣ) : k) * ((c (a * b) d : k) * (((ω.1 d a b)⁻¹ : kˣ) : k)) =
      (c b d : k) * ((((ω.1 a d b)⁻¹ : kˣ) : k) * (c a d : k)) at h₁
    apply Units.ext
    simp only [Units.val_mul]
    linear_combination h₁

/-- **All braidings** of the monoidal category `VecG k ω` are given by abelian 3-cocycles: a braided
structure on it is that of exactly one `c` for which `(ω, c)` is an abelian 3-cocycle. -/
theorem bijective_braidedOfScalars (ω : mulCocycles₃ G kˣ) :
    Function.Bijective fun c : {c : G → G → kˣ // IsAbelianMulCocycle₃ ω.1 c} =>
      (braidedOfScalars c.1 c.2 : BraidedCategory (VecG k ω)) := by
  refine ⟨fun c c' h => Subtype.ext ?_, fun B => ?_⟩
  · have hc := Checks.GradedBraidings.existsUnique_scalars (braidedOfScalars (k := k) c.1 c.2)
    exact hc.unique ⟨c.2, fun _ _ => rfl⟩ ⟨c'.2, fun X Y => congrArg (fun B => B.braiding X Y) h⟩
  · obtain ⟨c, ⟨hc, hB⟩, -⟩ := Checks.GradedBraidings.existsUnique_scalars B
    obtain ⟨b, _, _, _, _⟩ := B
    obtain rfl : b = braidingIso c := funext₂ hB
    exact ⟨⟨c, hc⟩, rfl⟩

end General

section Fusion

variable {k : Type u} [Field k] {G : Type v} [CommGroup G]

/-- For a finite group and a field, the braided category is a braided fusion category: its
underlying monoidal category is fusion. -/
theorem isFusion_toCocycle [Finite G] (ζ : mulAbelianCocycles₃ G kˣ) :
    IsFusion k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) :=
  inferInstance

/-- A bicharacter `β` gives the category `C_β`: trivial associator, and the exchange scaled by
`β` at the two degrees, as braiding. -/
theorem bicharacter_category (β : G → G → kˣ) (hl : ∀ a b d, β (a * b) d = β a d * β b d)
    (hr : ∀ a b d, β a (b * d) = β a b * β a d) :
    ∃ ζ : mulAbelianCocycles₃ G kˣ, mulAbelianCocycles₃.toCocycle ζ = 1 ∧
      ∀ (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (p : X.ι × Y.ι) (q : Y.ι × X.ι),
        mat (β_ X Y).hom p q =
          if (p.2, p.1) = q then (β (X.deg p.1) (Y.deg p.2) : k) else 0 :=
  ⟨⟨(1, β), (isAbelianMulCocycle₃_one_left_iff β).2 ⟨hl, hr⟩⟩, rfl, fun _ _ _ _ => rfl⟩

end Fusion

section Trivial

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G]

/-- For the trivial abelian 3-cocycle the braiding is the exchange of the two factors. -/
theorem mat_braiding_hom_one
    (X Y : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)))
    (p : X.ι × Y.ι) (q : Y.ι × X.ι) :
    mat (β_ X Y).hom p q = if (p.2, p.1) = q then 1 else 0 := by
  rw [mat_braiding_hom]
  rfl

/-- For the trivial abelian 3-cocycle the braiding is symmetric. -/
theorem braiding_one_symmetric
    (X Y : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ))) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ := by
  apply hom_ext
  intro p q
  rw [mat_double_braiding, mat_id, Matrix.one_apply]
  by_cases h : p = q
  · rw [if_pos h, if_pos h]
    change ((1 : kˣ) : k) * ((1 : kˣ) : k) = 1
    simp
  · rw [if_neg h, if_neg h]

end Trivial

section TwoElements

/-- The generator of the group with two elements. -/
def gen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The square root `2` of `-1` in the units of `ZMod 5`. -/
def imag : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- The abelian 3-cocycle of super vector spaces: trivial associator, and braiding scalar `-1`
on the pair of generators. -/
def superCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ :=
  ⟨(1, fun a b => if a = gen ∧ b = gen then -1 else 1), by
    change IsAbelianMulCocycle₃ _ _
    unfold IsAbelianMulCocycle₃ IsMulCocycle₃B
    decide⟩

/-- The abelian 3-cocycle of the semion: associator scalar `-1` on the triple of generators,
and braiding scalar a square root of `-1` on the pair of generators. -/
def semionCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ :=
  ⟨(fun a b c => if a = gen ∧ b = gen ∧ c = gen then -1 else 1,
    fun a b => if a = gen ∧ b = gen then imag else 1), by
    change IsAbelianMulCocycle₃ _ _
    unfold IsAbelianMulCocycle₃ IsMulCocycle₃B
    decide⟩

/-- Super vector spaces are symmetric. -/
theorem super_symmetric
    (X Y : VecG (ZMod 5) (mulAbelianCocycles₃.toCocycle superCocycle)) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ :=
  (symmetric_iff superCocycle).2 (by decide) X Y

/-- In super vector spaces the odd line braids with itself by `-1`. -/
theorem super_braiding_odd :
    (β_ (single (ZMod 5) (mulAbelianCocycles₃.toCocycle superCocycle) gen)
        (single (ZMod 5) (mulAbelianCocycles₃.toCocycle superCocycle) gen)).hom =
      (-1 : ZMod 5) • 𝟙 _ := by
  rw [braiding_single_self]
  rfl

/-- In super vector spaces the braiding of the odd line with itself is not the identity. -/
theorem super_braiding_odd_ne_id :
    (β_ (single (ZMod 5) (mulAbelianCocycles₃.toCocycle superCocycle) gen)
        (single (ZMod 5) (mulAbelianCocycles₃.toCocycle superCocycle) gen)).hom ≠ 𝟙 _ := by
  intro h
  have h₁ := congrArg (fun f => mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h
  revert h₁
  decide

/-- The non-trivial line of the semion braids with itself by a square root of `-1`. -/
theorem semion_braiding_self :
    (β_ (single (ZMod 5) (mulAbelianCocycles₃.toCocycle semionCocycle) gen)
        (single (ZMod 5) (mulAbelianCocycles₃.toCocycle semionCocycle) gen)).hom =
      (2 : ZMod 5) • 𝟙 _ := by
  rw [braiding_single_self]
  rfl

/-- The double braiding of the non-trivial line of the semion with itself is `-1`. -/
theorem semion_double_braiding :
    (β_ (single (ZMod 5) (mulAbelianCocycles₃.toCocycle semionCocycle) gen)
        (single (ZMod 5) (mulAbelianCocycles₃.toCocycle semionCocycle) gen)).hom ≫
      (β_ (single (ZMod 5) (mulAbelianCocycles₃.toCocycle semionCocycle) gen)
        (single (ZMod 5) (mulAbelianCocycles₃.toCocycle semionCocycle) gen)).hom =
      (-1 : ZMod 5) • 𝟙 _ := by
  rw [semion_braiding_self, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
  congr 1

/-- The braiding of the semion is not symmetric. -/
theorem semion_not_symmetric :
    ¬ ∀ X Y : VecG (ZMod 5) (mulAbelianCocycles₃.toCocycle semionCocycle),
      (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ := by
  rw [symmetric_iff]
  decide

end TwoElements

end VecGBraidedSanity

end TensorCat
