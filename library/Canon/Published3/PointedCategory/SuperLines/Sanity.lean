import Canon.Published3.PointedCategory.SuperLines

/-!
# Tests of the ribbon structures on super lines

* The exchange of two odd lines is `-1`.
* The twists and the dimensions of the even line and of the odd line.
* There is no ribbon structure with another twist.
-/

namespace Published3.SuperLines.Sanity

open CategoryTheory MonoidalCategory Multiplicative

universe u

variable (k : Type u) [Field k]

/-- The odd line. -/
def odd : GradedLine (superSign k) where
  degree := ofAdd 1

/-- The even line. -/
def even : GradedLine (superSign k) where
  degree := ofAdd 0

theorem superSign_odd : (superSign k (ofAdd 1) (ofAdd 1) : k) = -1 := by
  change ((Units.map (Int.castRingHom k) ((-1 : ℤˣ) ^ (1 * 1 : ZMod 2)) : kˣ) : k) = -1
  simp

/-- The exchange of two odd lines is `-1`. -/
theorem braiding_odd : (β_ (odd k) (odd k)).hom = -𝟙 (odd k ⊗ odd k) :=
  Subtype.ext (superSign_odd k)

/-! ### The unitary ribbon structure -/

/-- The twist of the odd line is `-1`. -/
theorem twist_superTwist_odd : ((superTwist k).twist (odd k)).hom = -𝟙 (odd k) :=
  Subtype.ext (superSign_odd k)

/-- The twist of the even line is `1`. -/
theorem twist_superTwist_even : ((superTwist k).twist (even k)).hom = 𝟙 (even k) :=
  Subtype.ext <| by
    change (superSign k (ofAdd 0) (ofAdd 0) : k) = 1
    rw [ofAdd_zero, map_one]
    rfl

/-- The dimension of the odd line is `1`. -/
theorem dim_superTwist_odd :
    @RibbonCategory.dim _ _ _ _ _ (superTwist k) (odd k) = 𝟙 (𝟙_ (GradedLine (superSign k))) :=
  Subtype.ext <| by
    change (1 : k) * (superSign k (ofAdd 1) (ofAdd 1) * (((1 : kˣ)⁻¹ : kˣ) *
      (1 * (((1 : kˣ)⁻¹ : kˣ) * (superSign k (ofAdd 1) (ofAdd 1) * (1 * 1))))) * 1) = 1
    rw [superSign_odd]
    simp

/-! ### The trivial twist -/

/-- The twist of each line is the identity. -/
theorem twist_trivialTwist (x : GradedLine (superSign k)) :
    ((trivialTwist k).twist x).hom = 𝟙 x :=
  rfl

/-- The dimension of the odd line is `-1`. -/
theorem dim_trivialTwist_odd :
    @RibbonCategory.dim _ _ _ _ _ (trivialTwist k) (odd k) = -𝟙 (𝟙_ (GradedLine (superSign k))) :=
  Subtype.ext <| by
    change (1 : k) * (1 * (((1 : kˣ)⁻¹ : kˣ) *
      (1 * (((1 : kˣ)⁻¹ : kˣ) * (superSign k (ofAdd 1) (ofAdd 1) * (1 * 1))))) * 1) = -1
    rw [superSign_odd]
    simp

/-! ### Uniqueness -/

/-- The tensor product of two odd lines is the unit. -/
theorem odd_tensor_odd : odd k ⊗ odd k = 𝟙_ (GradedLine (superSign k)) :=
  congrArg GradedLine.mk (show ofAdd (1 : ZMod 2) * ofAdd 1 = 1 by decide)

/-- In every ribbon structure the twist of the odd line is `1` or `-1`. -/
theorem twist_odd (R : RibbonCategory (GradedLine (superSign k))) :
    (R.twist (odd k)).hom = ((trivialTwist k).twist (odd k)).hom ∨
      (R.twist (odd k)).hom = ((superTwist k).twist (odd k)).hom := by
  have h1 : (R.twist (odd k ⊗ odd k)).hom.1 = superSign k (ofAdd 1) (ofAdd 1) *
      (superSign k (ofAdd 1) (ofAdd 1) * ((R.twist (odd k)).hom.1 * (R.twist (odd k)).hom.1)) :=
    congrArg Subtype.val (R.twist_tensor (odd k) (odd k))
  have h2 : ∀ x, x = 𝟙_ (GradedLine (superSign k)) → (R.twist x).hom.1 = 1 := by
    rintro _ rfl
    exact congrArg Subtype.val R.twist_unit
  rw [h2 _ (odd_tensor_odd k), superSign_odd, neg_one_mul, neg_one_mul, neg_neg] at h1
  exact (mul_self_eq_one_iff.1 h1.symm).imp Subtype.ext fun h =>
    Subtype.ext (h.trans (superSign_odd k).symm)

end Published3.SuperLines.Sanity
