/-
Tests for refinable and spin modular categories.
-/
import Canon.TensorCat.SpinRefinable
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.FurtherTheory.SpinRefinable.QuantumSl2
import Canon.Lemmas.TensorCat.VecG.InvertibleClasses
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.TensorCat.SpinRefinable.Witnesses

/-!
# Tests for refinable and spin modular categories

* Every simple class has exactly one character, and the characters grade the category.
* A group `H` refines a modular category exactly when its objects have trivial double braidings with
  the objects in `G`.  For the group `G` of all invertible objects this is the notion as printed; it
  implies the one for every smaller `G`, and the weakest is that for `G = H`.
* The trivial group always refines a modular category, and no category is spin for it.
* The twists on a refining group are a character with square `1`, so the category is spin exactly
  when one of them is `-1`, and an element with the twist `-1` has even order.
* A group `H` refines a category exactly when the grading by the characters of `H` has the setting
  of the refined invariants.  The category is spin exactly when the spin character there is not
  trivial.
* The source's example: the two invertible objects of quantum `sl₂` at `q = e^{πi/r}` refine the
  category exactly for even `r`, and it is spin for them exactly when `4` divides `r`.
* Graded vector spaces are refined by the groups of degrees that pair trivially with one another.
  The toric code is spin for its fermion; its bosons refine it, but it is not spin for them.  Asked
  for all invertible objects, the condition leaves the trivial group alone.
* Values of characters: `4` for the generator of `ℤ/4` at itself, over the field with `17` elements,
  and `(-1) ^ n` for the simple object `W_n` of quantum `sl₂` at the invertible one.
-/

namespace TensorCat.SpinRefinableSanity

universe w v u

open CategoryTheory MonoidalCategory FurtherTheory groupCohomology
  groupCohomology.mulAbelianCocycles₃

section Character

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- In terms of objects: `χ` is the character of a simple class exactly when its values are the
double braidings with the invertible objects. -/
theorem isCharacterObject_iff_doubleBraiding (χ : InvertibleClasses C →* kˣ) (b : SimpleClass C) :
    IsCharacterObject k χ b ↔ ∀ (g : InvertibleClasses C) (X : C), toSkeleton X = (g : Skeleton C) →
      (β_ X b.out).hom ≫ (β_ b.out X).hom = (χ g : k) • 𝟙 (X ⊗ b.out) :=
  ⟨fun h g _ hX => (braidingCoefficient_eq_iff b hX _).1 (h g), fun h g =>
    (braidingCoefficient_eq_iff b (toSkeleton_fromSkeleton_obj (g : Skeleton C)) _).2
      (h g _ (toSkeleton_fromSkeleton_obj (g : Skeleton C)))⟩

variable [IsAlgClosed k] [IsFusion k C]

/-- The braiding character of a simple class is its character. -/
theorem isCharacterObject_iff_eq (χ : InvertibleClasses C →* kˣ) (b : SimpleClass C) :
    IsCharacterObject k χ b ↔ braidingCharacter k b = χ := by
  rw [MonoidHom.ext_iff]
  refine forall_congr' fun g => ?_
  have hg := toSkeleton_fromSkeleton_obj (g : Skeleton C)
  rw [(braidingCoefficient_eq_iff b hg _).2 (braidingCharacter_spec k b hg), Units.ext_iff]

/-- Every simple class has exactly one character. -/
theorem existsUnique_isCharacterObject (b : SimpleClass C) :
    ∃! χ : InvertibleClasses C →* kˣ, IsCharacterObject k χ b := by
  simp only [isCharacterObject_iff_eq]
  exact existsUnique_eq'

/-- The characters grade the category: there is a grading by the characters of the group of
invertible objects in which the simple objects of degree `χ` are those with the character `χ`. -/
theorem exists_grading_isCharacterObject_iff :
    ∃ γ : FusionGrading k (InvertibleClasses C →* kˣ) C, ∀ χ b,
      IsCharacterObject k χ b ↔ γ.deg b = χ :=
  ⟨braidingGrading k, isCharacterObject_iff_eq⟩

end Character

section Refinable

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {H G : Subgroup (InvertibleClasses C)}

/-- In terms of objects: a group refines a modular category exactly when its objects have trivial
double braidings with the objects in `G`. -/
theorem isRefinable_iff_doubleBraiding :
    IsRefinable k θ H G ↔ IsModular k θ ∧ H ≤ G ∧ ∀ h ∈ H, ∀ g ∈ G, ∀ X Y : C,
      toSkeleton X = (h : Skeleton C) → toSkeleton Y = (g : Skeleton C) →
        (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  refine and_congr_right fun hC => and_congr_right fun _ =>
    ⟨fun hH h hh g hg X Y hX hY => ?_, fun hH h hh a ha g hg => ?_⟩
  · have := hC.1.1
    obtain ⟨a, ha⟩ := exists_simpleClass_toSkeleton k h
    obtain ⟨e⟩ := nonempty_iso_of_toSkeleton_eq (ha.trans hX.symm)
    have h1 := doubleBraiding_of_iso (Iso.refl Y) e ((braidingCoefficient_eq_iff a hY 1).1
      ((hH h hh a ha g hg).trans Units.val_one.symm))
    rw [Units.val_one, one_smul] at h1
    rw [← cancel_mono (β_ X Y).hom, Category.assoc, h1, Category.comp_id, Category.id_comp]
  · have hY := toSkeleton_fromSkeleton_obj (g : Skeleton C)
    refine ((braidingCoefficient_eq_iff a hY 1).2 ?_).trans Units.val_one
    have h1 := hH h hh g hg a.out _ ha hY
    rw [Units.val_one, one_smul, ← cancel_mono (β_ _ a.out).hom, Category.assoc, h1,
      Category.comp_id, Category.id_comp]

/-- The notion as it is printed, where `G` is the group of all invertible objects: the objects in
`H` have the trivial character. -/
theorem isRefinable_top_iff :
    IsRefinable k θ H ⊤ ↔ IsModular k θ ∧ ∀ h ∈ H, ∀ a : SimpleClass C,
      toSkeleton a.out = (h : Skeleton C) → IsCharacterObject k 1 a := by
  simp [IsRefinable, IsCharacterObject]

/-- The condition is weakest for `G = H`, where the objects in `H` braid trivially with one
another. -/
theorem isRefinable_self (h : IsRefinable k θ H G) : IsRefinable k θ H H :=
  ⟨h.1, le_rfl, fun x hx a ha g hg => h.2.2 x hx a ha g (h.2.1 hg)⟩

/-- Subgroups of a refining group refine. -/
theorem isRefinable_of_le {K : Subgroup (InvertibleClasses C)} (hK : K ≤ H)
    (h : IsRefinable k θ H G) : IsRefinable k θ K G :=
  ⟨h.1, hK.trans h.2.1, fun x hx => h.2.2 x (hK hx)⟩

/-- The trivial group refines every modular category, and no category is spin for it. -/
theorem isRefinable_bot_iff :
    (IsRefinable k θ ⊥ G ↔ IsModular k θ) ∧ ¬ IsSpinRefinable k θ ⊥ G := by
  refine ⟨isRefinable_iff_doubleBraiding.trans
    (and_iff_left_of_imp fun hC => ⟨bot_le, fun h hh g _ X Y hX _ => ?_⟩),
    fun ⟨⟨hC, _⟩, h, hh, hne⟩ => hne ?_⟩
  · rw [Subgroup.mem_bot.1 hh, Units.val_one] at hX
    obtain ⟨e⟩ := nonempty_iso_of_toSkeleton_eq (hX.trans Skeleton.one_eq)
    have h1 := doubleBraiding_of_iso (k := k) (s := 1) e.symm (Iso.refl Y) (by simp)
    rwa [one_smul] at h1
  · have := hC.1.1
    obtain ⟨e⟩ : Nonempty ((fromSkeleton C).obj (h : Skeleton C) ≅ 𝟙_ C) :=
      nonempty_iso_of_toSkeleton_eq (by
        rw [toSkeleton_fromSkeleton_obj, Subgroup.mem_bot.1 hh, Units.val_one, Skeleton.one_eq])
    rw [twistScalar_eq_of_iso k θ e]
    exact hC.1.2.1.twistScalar_unit k
      (id_ne_zero_of_bijective_algebraMap (k := k) IsTensor.unit_end)

end Refinable

section Source

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {H G : Subgroup (InvertibleClasses C)}

/-- The objects of a refining group have trivial braiding coefficients among themselves. -/
theorem braidingCoefficient_eq_one (hH : IsRefinable ℂ θ H G) :
    ∀ g ∈ H, ∀ h ∈ H, ∀ a : SimpleClass C, toSkeleton a.out = (g : Skeleton C) →
      braidingCoefficient ℂ a h = 1 :=
  fun g hg h hh a ha => hH.2.2 g hg a ha h (hH.2.1 hh)

/-- The category is spin for a refining group exactly when the twists on it are not the trivial
character. -/
theorem isSpinRefinable_iff_ne_one (hH : IsRefinable ℂ θ H G) {v : H →* ℂˣ}
    (hv : ∀ h : H, twistScalar ℂ θ
      ((fromSkeleton C).obj ((h : InvertibleClasses C) : Skeleton C)) = v h) :
    IsSpinRefinable ℂ θ H G ↔ v ≠ 1 := by
  rw [IsSpinRefinable, and_iff_right hH, ne_eq, MonoidHom.ext_iff, not_forall]
  refine ⟨fun ⟨h, hh, h1⟩ => ⟨⟨h, hh⟩, fun h2 => h1 ?_⟩, fun ⟨h, h1⟩ => ⟨h, h.2, fun h2 => h1 ?_⟩⟩
  · rw [hv ⟨h, hh⟩, h2, MonoidHom.one_apply, Units.val_one]
  · exact Units.ext ((hv h).symm.trans h2)

/-- The spin character: on a refining group the twists are a character `v` with `v² = 1`. -/
theorem exists_twistCharacter (hH : IsRefinable ℂ θ H G) :
    ∃ v : H →* ℂˣ, v * v = 1 ∧ ∀ h : H, twistScalar ℂ θ
      ((fromSkeleton C).obj ((h : InvertibleClasses C) : Skeleton C)) = v h := by
  have := hH.1.1.1
  obtain ⟨v, hv, ht⟩ := ReshetikhinTuraev.exists_twistCharacter hH.1 (braidingCoefficient_eq_one hH)
  exact ⟨v, hv, fun h => ht h _ (toSkeleton_fromSkeleton_obj _)⟩

/-- The two conditions of the source agree: the twists on a refining group are not all `1` exactly
when one of them is `-1`. -/
theorem isSpinRefinable_iff_exists_eq_neg_one :
    IsSpinRefinable ℂ θ H G ↔ IsRefinable ℂ θ H G ∧
      ∃ h ∈ H, twistScalar ℂ θ ((fromSkeleton C).obj (h : Skeleton C)) = -1 := by
  refine and_congr_right fun hH => exists_congr fun h => and_congr_right fun hh => ?_
  obtain ⟨v, hv, ht⟩ := exists_twistCharacter hH
  have h1 : (v ⟨h, hh⟩ : ℂ) * v ⟨h, hh⟩ = 1 := by
    rw [← Units.val_mul, ← MonoidHom.mul_apply, hv, MonoidHom.one_apply, Units.val_one]
  rw [ht ⟨h, hh⟩]
  refine ⟨(mul_self_eq_one_iff.1 h1).resolve_left, fun h2 => ?_⟩
  rw [h2]
  norm_num

/-- In a refining group an element with the twist `-1` has even order. -/
theorem even_orderOf_of_twistScalar_eq_neg_one (hH : IsRefinable ℂ θ H G) {h : InvertibleClasses C}
    (hh : h ∈ H) (ht : twistScalar ℂ θ ((fromSkeleton C).obj (h : Skeleton C)) = -1) :
    Even (orderOf h) := by
  obtain ⟨v, -, hv⟩ := exists_twistCharacter hH
  rw [hv ⟨h, hh⟩] at ht
  have h1 : v ⟨h, hh⟩ ^ orderOf h = 1 := by
    rw [← map_pow, ← map_one v]
    exact congrArg v (Subtype.ext (pow_orderOf_eq_one h))
  refine (neg_one_pow_eq_one_iff_even (show (-1 : ℂ) ≠ 1 by norm_num)).1 ?_
  rw [← ht, ← Units.val_pow_eq_pow_val, h1, Units.val_one]

/-- The setting of the refined invariants: an `H`-refinable category is graded by the characters of
`H`, the degree of a simple object being its braiding coefficients with `H`, and every character of
the group of degrees belongs to an invertible object of trivial degree whose twist is the value at
the spin character.  The category is `H`-spin exactly when the spin character is not trivial. -/
theorem exists_isSpinRefinable_grading [IsFusion ℂ C] (hH : IsRefinable ℂ θ H G) :
    ∃ (γ : FusionGrading ℂ (H →* ℂˣ) C) (v : H →* ℂˣ),
      (∀ (b : SimpleClass C) (h : H), braidingCoefficient ℂ b h = γ.deg b h) ∧
      (∀ h : H, twistScalar ℂ θ
        ((fromSkeleton C).obj ((h : InvertibleClasses C) : Skeleton C)) = v h) ∧
      ReshetikhinTuraev.IsSpinRefinable ℂ θ γ v ∧ (IsSpinRefinable ℂ θ H G ↔ v ≠ 1) :=
  have ⟨γ, v, hγ, hv, h⟩ := ReshetikhinTuraev.exists_isSpinRefinable_of_subgroup hH.1
    (braidingCoefficient_eq_one hH)
  have ht := fun h : H => hv h _ (toSkeleton_fromSkeleton_obj _)
  ⟨γ, v, hγ, ht, h, isSpinRefinable_iff_ne_one hH ht⟩

/-- Conversely, if the grading by the characters of `H` has the setting of the refined invariants,
then the category is `H`-refinable.  So nothing is asked of the invertible objects outside `H`. -/
theorem isRefinable_of_grading [IsFusion ℂ C] {γ : FusionGrading ℂ (H →* ℂˣ) C} {v : H →* ℂˣ}
    (hγ : ∀ (b : SimpleClass C) (h : H), braidingCoefficient ℂ b h = γ.deg b h)
    (h : ReshetikhinTuraev.IsSpinRefinable ℂ θ γ v) : IsRefinable ℂ θ H H := by
  refine ⟨h.1, le_rfl, fun g hg a ha x hx => ?_⟩
  obtain ⟨a', ⟨-, ha'⟩, h1, -⟩ := h.2.2 (MonoidHom.eval ⟨g, hg⟩)
  have h2 := eq_of_doubleBraiding_eq h.1 (fun b => (γ.deg b ⟨g, hg⟩ : ℂ))
    (fun b => (braidingCoefficient_eq_iff b ha _).1 (hγ b ⟨g, hg⟩)) ha'
  rw [hγ a ⟨x, hx⟩, h2, h1, MonoidHom.one_apply, Units.val_one]

end Source

section VecG

variable {k : Type u} [Field k] {A : Type v} [CommGroup A] (ζ : mulAbelianCocycles₃ A kˣ)

/-- In graded vector spaces the character of a simple object of degree `h` sends the line of degree
`g` to the double braiding scalar of `g` and `h`. -/
theorem isCharacterObject_simpleClassEquiv_iff
    (χ : InvertibleClasses (VecG k (toCocycle ζ)) →* kˣ) (h : A) :
    IsCharacterObject k χ (VecG.simpleClassEquiv k (toCocycle ζ) h) ↔
      ∀ g : A, χ (VecG.invertibleClassesEquiv k (toCocycle ζ) g) = ζ.1.2 g h * ζ.1.2 h g := by
  refine ((VecG.invertibleClassesEquiv k (toCocycle ζ)).surjective.forall).trans
    (forall_congr' fun g => ?_)
  rw [VecG.braidingCoefficient_simpleClassEquiv, Units.ext_iff, eq_comm]

variable [Finite A]

/-- Over any field the simple objects of graded vector spaces have characters. -/
theorem exists_isCharacterObject_simpleClassEquiv (h : A) :
    ∃ χ : InvertibleClasses (VecG k (toCocycle ζ)) →* kˣ,
      IsCharacterObject k χ (VecG.simpleClassEquiv k (toCocycle ζ) h) := by
  have hu : ∀ g, ∃ s : kˣ,
      braidingCoefficient k (VecG.simpleClassEquiv k (toCocycle ζ) h) g = s := fun g => by
    obtain ⟨x, rfl⟩ := (VecG.invertibleClassesEquiv k (toCocycle ζ)).surjective g
    exact ⟨_, VecG.braidingCoefficient_simpleClassEquiv ζ x h⟩
  choose s hs using hu
  exact ⟨MonoidHom.mk' s fun x y =>
    Units.ext ((hs (x * y)).symm.trans (braidingCoefficient_mul _ (hs x) (hs y))), hs⟩

/-- Graded vector spaces are refined by a group `H` of degrees exactly when no degree but the unit
pairs trivially with all degrees, and those in `H` pair trivially with those in `G`. -/
theorem isRefinable_vecG_iff (H G : Subgroup A) :
    IsRefinable k (VecG.twist ζ) (H.map (VecG.invertibleClassesEquiv k (toCocycle ζ)).toMonoidHom)
      (G.map (VecG.invertibleClassesEquiv k (toCocycle ζ)).toMonoidHom) ↔
      (∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1) ∧
        H ≤ G ∧ ∀ g ∈ H, ∀ h ∈ G, ζ.1.2 g h * ζ.1.2 h g = 1 := by
  rw [← VecG.isModular_twist_iff]
  refine and_congr_right fun _ => and_congr (Subgroup.map_le_map_iff_of_injective
    (f := (VecG.invertibleClassesEquiv k (toCocycle ζ)).toMonoidHom)
    (VecG.invertibleClassesEquiv k (toCocycle ζ)).injective) ⟨fun h x hx y hy => ?_, ?_⟩
  · have h1 := h _ ⟨x, hx, rfl⟩ _ (VecG.toSkeleton_out_simpleClassEquiv k _ x) _ ⟨y, hy, rfl⟩
    exact (mul_comm _ _).trans (Units.ext
      ((VecG.braidingCoefficient_simpleClassEquiv ζ y x).symm.trans h1))
  · rintro h _ ⟨x, hx, rfl⟩ a ha _ ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := (VecG.simpleClassEquiv k (toCocycle ζ)).surjective a
    obtain rfl : z = x := (VecG.invertibleClassesEquiv k _).injective
      (Units.ext ((VecG.toSkeleton_out_simpleClassEquiv k _ z).symm.trans ha))
    refine (VecG.braidingCoefficient_simpleClassEquiv ζ y z).trans ?_
    rw [mul_comm, h z hx y hy, Units.val_one]

/-- Asked for all invertible objects, as it is printed, the condition leaves the trivial group alone
for graded vector spaces. -/
theorem isRefinable_vecG_top_iff (H : Subgroup (InvertibleClasses (VecG k (toCocycle ζ)))) :
    IsRefinable k (VecG.twist ζ) H ⊤ ↔
      (∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1) ∧ H = ⊥ := by
  rw [← VecG.isModular_twist_iff]
  refine ⟨fun hH => ⟨hH.1, (Subgroup.eq_bot_iff_forall H).2 fun h hh => ?_⟩, fun ⟨hC, hH⟩ =>
    hH ▸ isRefinable_bot_iff.1.2 hC⟩
  obtain ⟨g, rfl⟩ := (VecG.invertibleClassesEquiv k (toCocycle ζ)).surjective h
  have hg : g = 1 := (VecG.isModular_twist_iff ζ).1 hH.1 g fun x => by
    rw [mul_comm]
    exact ((isCharacterObject_simpleClassEquiv_iff ζ 1 g).1 ((isRefinable_top_iff.1 hH).2 _ hh _
      (VecG.toSkeleton_out_simpleClassEquiv k _ g)) x).symm
  rw [hg, map_one]

end VecG

section Four

/-- Seventeen is prime. -/
theorem fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

attribute [local instance] fact_prime_seventeen

/-- The twists `2 ^ (a * a)` on `ℤ/4` over the field with `17` elements, where `2` has order
`8`. -/
noncomputable abbrev fourCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 4)) (ZMod 17)ˣ :=
  cyclic (n := 4) (⟨2, 9, by decide, by decide⟩ : (ZMod 17)ˣ) (by decide) (by decide)

/-- Value, with its direction: over the field with `17` elements the generator of `ℤ/4` has a
character, whose value at the generator is `4`, not `4⁻¹ = 13`. -/
theorem exists_isCharacterObject_four :
    ∃ χ : InvertibleClasses (VecG (ZMod 17) (toCocycle fourCocycle)) →* (ZMod 17)ˣ,
      IsCharacterObject (ZMod 17) χ (VecG.simpleClassEquiv _ _ (Multiplicative.ofAdd 1)) ∧
        (χ (VecG.invertibleClassesEquiv _ _ (Multiplicative.ofAdd 1)) : ZMod 17) = 4 := by
  obtain ⟨χ, hχ⟩ := exists_isCharacterObject_simpleClassEquiv fourCocycle (Multiplicative.ofAdd 1)
  refine ⟨χ, hχ, ?_⟩
  rw [(isCharacterObject_simpleClassEquiv_iff _ χ _).1 hχ]
  decide

end Four

section Toric

open VecG (toricCocycle invertibleClassesEquiv)

/-- The fermion `(1, 1)` of the toric code has the twist `-1` and braids trivially with itself. -/
theorem twistScalar_toric_fermion :
    twistScalar ℂ (VecG.twist (toricCocycle ℂ)) ((fromSkeleton _).obj
      (invertibleClassesEquiv ℂ (toCocycle (toricCocycle ℂ)) (Multiplicative.ofAdd (1, 1)) :
        Skeleton (VecG ℂ (toCocycle (toricCocycle ℂ))))) = -1 ∧
    braidingCoefficient ℂ
      (VecG.simpleClassEquiv ℂ (toCocycle (toricCocycle ℂ)) (Multiplicative.ofAdd (1, 1)))
      (invertibleClassesEquiv ℂ _ (Multiplicative.ofAdd (1, 1))) = 1 := by
  rw [VecG.twistScalar_invertibleClassesEquiv, VecG.braidingCoefficient_simpleClassEquiv,
    VecG.toricCocycle_braid_self]
  simp

/-- Each invertible object of the toric code generates a group that refines the category, and the
category is spin for this group exactly when the object is the fermion `(1, 1)`. -/
theorem isSpinRefinable_toric_iff (p : Multiplicative (ZMod 2 × ZMod 2))
    {H : Subgroup (InvertibleClasses (VecG ℂ (toCocycle (toricCocycle ℂ))))}
    (hH : H = Subgroup.zpowers (invertibleClassesEquiv ℂ _ p)) :
    IsRefinable ℂ (VecG.twist (toricCocycle ℂ)) H H ∧
      (IsSpinRefinable ℂ (VecG.twist (toricCocycle ℂ)) H H ↔
        p = Multiplicative.ofAdd (1, 1)) := by
  subst hH
  have h1 : IsRefinable ℂ (VecG.twist (toricCocycle ℂ))
      (Subgroup.zpowers (invertibleClassesEquiv ℂ _ p))
      (Subgroup.zpowers (invertibleClassesEquiv ℂ _ p)) := by
    have h := (isRefinable_vecG_iff (toricCocycle ℂ) (Subgroup.zpowers p) (Subgroup.zpowers p)).2
      ⟨VecG.toricCocycle_nondegenerate two_ne_zero, le_rfl, ?_⟩
    · rwa [MonoidHom.map_zpowers] at h
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      have h2 := CharTwo.add_self_eq_zero ((m : ZMod 2) * n * (p.toAdd.1 * p.toAdd.2))
      rw [VecG.toricCocycle_pairing, ← VecG.zsign_zero, ← h2]
      congr 1
      simp only [toAdd_zpow, zsmul_eq_mul, Prod.fst_mul, Prod.snd_mul, Prod.fst_intCast,
        Prod.snd_intCast]
      ring
  refine ⟨h1, (and_iff_right h1).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨n, rfl⟩, h⟩
    dsimp only at h
    rw [← map_zpow, VecG.twistScalar_invertibleClassesEquiv, VecG.toricCocycle_braid_self] at h
    have h2 : (n : ZMod 2 × ZMod 2) * p.toAdd = (1, 1) := by
      by_contra h3
      rw [toAdd_zpow, zsmul_eq_mul, if_neg h3] at h
      exact h Units.val_one
    have h3 : ∀ a b : ZMod 2, a * b = 1 → b = 1 := by decide
    exact Multiplicative.toAdd.injective
      (Prod.ext (h3 _ _ (congrArg Prod.fst h2)) (h3 _ _ (congrArg Prod.snd h2)))
  · rintro rfl
    refine ⟨_, Subgroup.mem_zpowers _, ?_⟩
    rw [twistScalar_toric_fermion.1]
    norm_num

/-- Non-example: the group of all invertible objects does not refine the toric code, because the two
bosons `(1, 0)` and `(0, 1)` braid by the sign `-1`. -/
theorem not_isRefinable_toric_top : ¬ IsRefinable ℂ (VecG.twist (toricCocycle ℂ)) ⊤ ⊤ := fun h => by
  have h1 := Subgroup.mem_bot.1 (((isRefinable_vecG_top_iff _ _).1 h).2 ▸ Subgroup.mem_top
    (invertibleClassesEquiv ℂ _ (Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2)))))
  exact absurd ((MulEquiv.map_eq_one_iff _).1 h1) (by decide)

/-- Asked for all invertible objects, as it is printed, the condition would exclude the fermion: the
toric code would be spin for no group. -/
theorem not_isSpinRefinable_toric
    (H : Subgroup (InvertibleClasses (VecG ℂ (toCocycle (toricCocycle ℂ))))) :
    ¬ IsSpinRefinable ℂ (VecG.twist (toricCocycle ℂ)) H ⊤ := fun h => by
  obtain rfl := ((isRefinable_vecG_top_iff _ H).1 h.1).2
  exact isRefinable_bot_iff.2 h

/-- Non-example: with the trivial braiding the graded vector spaces are not modular, so no group
refines them, not even the trivial one. -/
theorem not_isRefinable_trivialBraiding
    (H G : Subgroup (InvertibleClasses (VecG ℂ (toCocycle (1 : mulAbelianCocycles₃ ℤˣ ℂˣ))))) :
    ¬ IsRefinable ℂ (VecG.twist (1 : mulAbelianCocycles₃ ℤˣ ℂˣ)) H G := fun h =>
  absurd ((VecG.isModular_twist_iff 1).1 h.1 (-1) fun x => by simp) (by decide)

end Toric

section SlTwo

open QuantumSl2 QuantumSl2.FundamentalQuotient

/-- The number `s = e^{πi/(2r)}`, `r = K + 2`, the square root of `q = e^{πi/r}`. -/
noncomputable def slRoot (K : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (4 * (K + 2 : ℕ)))) (Complex.exp_ne_zero _)

theorem isPrimitiveRoot_slRoot (K : ℕ) : IsPrimitiveRoot ((slRoot K : ℂ) ^ 4) (K + 2) := by
  have h : ((K + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e : ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (4 * (K + 2 : ℕ))) =
      2 * Real.pi * Complex.I / (K + 2 : ℕ) := by
    field_simp
    push_cast
    ring
  rw [slRoot, Units.val_mk0, ← Complex.exp_nat_mul, e]
  exact Complex.isPrimitiveRoot_exp _ (by omega)

theorem slRoot_pow (K : ℕ) : (slRoot K : ℂ) ^ (2 * (K + 2)) = -1 := by
  have e : ((2 * (K + 2) : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (4 * (K + 2 : ℕ))) =
      Real.pi * Complex.I := by
    have : ((K + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at this ⊢
    field_simp
    ring
  rw [slRoot, Units.val_mk0, ← Complex.exp_nat_mul, e, Complex.exp_pi_mul_I]

/-- The invertible objects of the modular category of quantum `sl₂` at `q = e^{πi/r}`, `r = K + 2`,
are the unit and the last simple object `W_K`, which has dimension `r - 1`. -/
theorem isInvertible_slTwo_iff (K : ℕ)
    (h : IsFundamentalSummand (slRoot K ^ 2) (weylModule (slRoot K ^ 2) K))
    (X : FundamentalQuotient (slRoot K)) :
    IsInvertible X ↔ Nonempty (X ≅ 𝟙_ _) ∨ Nonempty (X ≅ weyl (slRoot K) K h) := by
  have hr : 2 ≤ K + 2 := by omega
  have hs := isPrimitiveRoot_slRoot K
  have := isFusion hr hs
  rw [← weylSeq_eq hr hs (by omega) h]
  refine ⟨fun hX => ?_, ?_⟩
  · have := IsFusion.simple_unit ℂ (FundamentalQuotient (slRoot K))
    have := simple_tensor hX (𝟙_ _)
    have := Simple.of_iso (ρ_ X).symm
    obtain ⟨n, hn, ⟨e⟩⟩ := exists_weylSeq_iso_of_simple hr hs X inferInstance
    have hW := isFundamentalSummand_weylModule_of_lt hr hs (show n < K + 2 by omega)
    have h1 := hX.of_iso e
    rw [FrobeniusPerron.isInvertible_iff_FPdim_eq_one ℂ, weylSeq_eq hr hs (by omega) hW,
      FPdim_weyl hr hs (by omega) hW, div_eq_one_iff_eq (sin_pi_div_pos _ hr).ne',
      Real.sin_eq_sin_iff] at h1
    have hπ := Real.pi_pos.ne'
    have h0 : ((K + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨m, hm | hm⟩ := h1
    · have h2 : ((1 : ℤ) : ℝ) = ((2 * m * (K + 2) + (n + 1) : ℤ) : ℝ) := by
        field_simp at hm
        push_cast at hm ⊢
        linarith
      have h3 : (1 : ℤ) = 2 * m * (K + 2) + (n + 1) := by exact_mod_cast h2
      have hn0 : n = 0 := by
        obtain h4 | rfl | h4 := lt_trichotomy m 0
        · nlinarith
        · omega
        · nlinarith
      subst hn0
      exact Or.inl ⟨e ≪≫ (nonempty_weylSeq_zero_iso hr hs).some⟩
    · have h2 : ((1 : ℤ) : ℝ) = (((2 * m + 1) * (K + 2) - (n + 1) : ℤ) : ℝ) := by
        field_simp at hm
        push_cast at hm ⊢
        linarith
      have h3 : (1 : ℤ) = (2 * m + 1) * (K + 2) - (n + 1) := by exact_mod_cast h2
      have hnK : n = K := by
        obtain h4 | rfl | h4 := lt_trichotomy m 0
        · nlinarith
        · omega
        · nlinarith
      subst hnK
      exact Or.inr ⟨e⟩
  · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · exact IsInvertible.unit.of_iso e.symm
    · exact (SlTwo.isInvertible_weylSeq hr hs rfl).of_iso e.symm

/-- The characters of the simple objects `W_n` of quantum `sl₂` at `q = e^{πi/r}`, `r = K + 2`: the
value at the invertible object `W_K` is `(-1) ^ n`. -/
theorem exists_isCharacterObject_slTwo (K : ℕ) {n : ℕ} (hn : n ≤ K)
    (h : ∀ m ≤ K, IsFundamentalSummand (slRoot K ^ 2) (weylModule (slRoot K ^ 2) m))
    {b : SimpleClass (FundamentalQuotient (slRoot K))}
    (hb : Nonempty (b.out ≅ weyl (slRoot K) n (h n hn)))
    {g : InvertibleClasses (FundamentalQuotient (slRoot K))}
    (hg : toSkeleton (weyl (slRoot K) K (h K le_rfl)) = (g : Skeleton _)) :
    ∃ χ : InvertibleClasses (FundamentalQuotient (slRoot K)) →* ℂˣ,
      IsCharacterObject ℂ χ b ∧ (χ g : ℂ) = (-1) ^ n := by
  have hr : 2 ≤ K + 2 := by omega
  have hs := isPrimitiveRoot_slRoot K
  have := isFusion hr hs
  obtain ⟨χ, hχ, -⟩ := existsUnique_isCharacterObject (k := ℂ) b
  obtain ⟨e⟩ := hb
  have h1 := SlTwo.doubleBraiding_weylSeq hr hs rfl (slRoot_pow K) hn
  rw [weylSeq_eq hr hs (by omega) (h K le_rfl), weylSeq_eq hr hs (by omega) (h n hn)] at h1
  refine ⟨χ, hχ, (hχ g).symm.trans ?_⟩
  rw [(braidingCoefficient_eq_iff b hg ((-1) ^ n)).2 (doubleBraiding_of_iso (Iso.refl _) e.symm
    (by simpa using h1))]
  simp

/-- The source's example.  The group of the invertible objects of quantum `sl₂` at `q = e^{πi/r}`,
`r = K + 2`, refines the category exactly for even `r`, and the category is spin for it exactly when
`4` divides `r`. -/
theorem isRefinable_slTwo_iff (K : ℕ) :
    (IsRefinable ℂ (FundamentalQuotient.twist (slRoot K)) ⊤ ⊤ ↔ Even (K + 2)) ∧
      (IsSpinRefinable ℂ (FundamentalQuotient.twist (slRoot K)) ⊤ ⊤ ↔ 4 ∣ K + 2) := by
  have hr : 2 ≤ K + 2 := by omega
  have hs := isPrimitiveRoot_slRoot K
  have hq := slRoot_pow K
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  have := isFusion hr hs
  have hmod := isModular_twist hr hs (hq.trans_ne hne)
  let W := weylSeq hr hs K
  have hW : IsInvertible W := SlTwo.isInvertible_weylSeq hr hs rfl
  obtain ⟨J, hJ⟩ := (isUnit_toSkeleton_iff W).2 ((exists_exactPairing_isIso_iff W).1 hW)
  have := simple_weylSeq hr hs K (by omega)
  have hWW := SlTwo.doubleBraiding_weylSeq hr hs rfl hq le_rfl
  have hinv {X : FundamentalQuotient (slRoot K)} (hX : IsInvertible X) :
      Nonempty (X ≅ 𝟙_ _) ∨ Nonempty (X ≅ W) := by
    have h := isFundamentalSummand_weylModule_of_lt hr hs (show K < K + 2 by omega)
    have h1 := (isInvertible_slTwo_iff K h X).1 hX
    rwa [← weylSeq_eq hr hs (by omega) h] at h1
  have href : IsRefinable ℂ (FundamentalQuotient.twist (slRoot K)) ⊤ ⊤ ↔ Even K := by
    rw [isRefinable_iff_doubleBraiding, and_iff_right hmod]
    refine ⟨fun h => ?_, fun h => ⟨le_rfl, fun g _ g' _ X Y hX hY => ?_⟩⟩
    · have h1 := h.2 J trivial J trivial W W hJ.symm hJ.symm
      have := simple_tensor hW W
      rw [hWW, ← one_smul ℂ (𝟙 (W ⊗ W)), smul_smul, mul_one] at h1
      exact (neg_one_pow_eq_one_iff_even hne).1 (smul_left_injective ℂ (id_nonzero (W ⊗ W)) h1)
    · rw [← one_smul ℂ (𝟙 (X ⊗ Y))]
      obtain ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ := hinv (isInvertible_of_toSkeleton_eq hX)
      · exact doubleBraiding_of_iso e.symm (Iso.refl Y) (by simp)
      obtain ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := hinv (isInvertible_of_toSkeleton_eq hY)
      · exact doubleBraiding_of_iso (Iso.refl X) f.symm (by simp)
      · exact doubleBraiding_of_iso e.symm f.symm (hWW.trans (by rw [h.neg_one_pow]))
  have htw (n : ℕ) (hn : K = 2 * n) {X : FundamentalQuotient (slRoot K)} (e : X ≅ W) :
      twistScalar ℂ (FundamentalQuotient.twist (slRoot K)) X = (-1) ^ n := by
    rw [twistScalar_eq_of_iso ℂ _ e]
    refine ((congrArg (endScalar ℂ) (SlTwo.twist_hom_app_weylSeq hr hs (by omega))).trans
      (endScalar_smul_id ℂ (X := W) (id_nonzero W) _)).trans ?_
    rw [show K * (K + 2) = 2 * (K + 2) * n by subst hn; ring, pow_mul, hq]
  refine ⟨href.trans ⟨fun h => h.add even_two, fun h => (Nat.even_add.1 h).2 even_two⟩, ?_⟩
  refine ⟨fun ⟨h, g, _, hg⟩ => ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := href.1 h
    obtain ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ := hinv (isInvertible_of_toSkeleton_eq (g := g)
      (toSkeleton_fromSkeleton_obj g.1))
    · have := IsFusion.simple_unit ℂ (FundamentalQuotient (slRoot K))
      exact absurd ((twistScalar_eq_of_iso ℂ _ e).trans
        (hmod.1.2.1.twistScalar_unit ℂ (id_nonzero _))) hg
    · rw [htw n (by omega) e, ne_eq, neg_one_pow_eq_one_iff_even hne, Nat.even_iff] at hg
      omega
  · obtain ⟨e⟩ := nonempty_iso_of_toSkeleton_eq ((toSkeleton_fromSkeleton_obj J.1).trans hJ)
    obtain ⟨m, hm⟩ := h
    refine ⟨href.2 ⟨2 * m - 1, by omega⟩, J, trivial, ?_⟩
    rw [htw (2 * m - 1) (by omega) e, ne_eq, neg_one_pow_eq_one_iff_even hne, Nat.even_iff]
    omega

end SlTwo

end TensorCat.SpinRefinableSanity
