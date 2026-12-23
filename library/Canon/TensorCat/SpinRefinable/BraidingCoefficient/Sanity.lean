/-
Tests for braiding coefficients.
-/
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.FurtherTheory.SpinRefinable.BraidingCharacter
import Canon.Lemmas.FurtherTheory.SpinRefinable.Subgroup
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for braiding coefficients

* Over an algebraically closed field the coefficients of a simple class with the invertible
  classes are one character of their group, the character `χ_b` of the source, and they give the
  double braiding of every simple object with every invertible object.
* The characters multiply along tensor products: `χ_Z = χ_X χ_Y` for a simple summand `Z` of
  `X ⊗ Y`; the S-matrix has the entry `χ_b(g) d(g) d(b)`.
* In graded vector spaces the coefficient of the lines of degrees `g` and `h` is the double braiding
  scalar of `g` and `h`.
* Values: `4` for the generator of `ℤ/4` with itself over the field with `17` elements, which is
  not its own inverse; `-1` for the electric and the magnetic particle of the toric code.
-/

namespace FurtherTheory.BraidingCoefficientSanity

universe w v u

open CategoryTheory MonoidalCategory TensorCat groupCohomology
  groupCohomology.mulAbelianCocycles₃

section General

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- The character of a simple class has the braiding coefficients as its values. -/
theorem braidingCharacter_eq (b : SimpleClass C) (g : InvertibleClasses C) :
    (braidingCharacter k b g : k) = braidingCoefficient k b g :=
  have h := toSkeleton_fromSkeleton_obj (g : Skeleton C)
  ((braidingCoefficient_eq_iff b h _).2 (braidingCharacter_spec k b h)).symm

/-- The character `χ_b` of the source: the braiding coefficients of a simple class are the values
of exactly one character of the group of invertible classes. -/
theorem existsUnique_character (b : SimpleClass C) :
    ∃! ψ : InvertibleClasses C →* kˣ, ∀ g, (ψ g : k) = braidingCoefficient k b g :=
  ⟨braidingCharacter k b, braidingCharacter_eq b, fun _ hψ =>
    MonoidHom.ext fun g => Units.ext ((hψ g).trans (braidingCharacter_eq b g).symm)⟩

/-- The double braiding of a simple object with any object of an invertible class is the braiding
coefficient. -/
theorem doubleBraiding_eq_smul (b : SimpleClass C) {g : InvertibleClasses C} {X : C}
    (hX : toSkeleton X = (g : Skeleton C)) :
    (β_ X b.out).hom ≫ (β_ b.out X).hom = braidingCoefficient k b g • 𝟙 (X ⊗ b.out) := by
  rw [← braidingCharacter_eq, braidingCharacter_spec k b hX]

/-- Neither value depends on the chosen objects: the double braiding of any object of an invertible
class with any simple object is the braiding coefficient of the two classes. -/
theorem doubleBraiding_mk_eq_smul (Y : C) [Simple Y] {g : InvertibleClasses C} {X : C}
    (hX : toSkeleton X = (g : Skeleton C)) :
    (β_ X Y).hom ≫ (β_ Y X).hom = braidingCoefficient k (SimpleClass.mk Y) g • 𝟙 (X ⊗ Y) :=
  have ⟨e⟩ := SimpleClass.nonempty_out_mk_iso Y
  doubleBraiding_of_iso (Iso.refl X) e (doubleBraiding_eq_smul (SimpleClass.mk Y) hX)

/-- The characters multiply along tensor products. -/
theorem braidingCoefficient_of_retract {X Y Z : C} [Simple X] [Simple Y] [Simple Z]
    (r : Retract Z (X ⊗ Y)) (g : InvertibleClasses C) :
    braidingCoefficient k (SimpleClass.mk Z) g =
      braidingCoefficient k (SimpleClass.mk X) g * braidingCoefficient k (SimpleClass.mk Y) g := by
  rw [← braidingCharacter_eq, ← braidingCharacter_eq, ← braidingCharacter_eq, ← Units.val_mul,
    ← MonoidHom.mul_apply]
  exact congrArg (fun ψ : InvertibleClasses C →* kˣ => (ψ g : k))
    ((braidingGrading k (C := C)).deg_eq_mul X Y Z ⟨r⟩)

/-- The braiding coefficient is the entry of the S-matrix divided by the two dimensions. -/
theorem sMatrix_eq [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {a : SimpleClass C}
    {g : InvertibleClasses C} (ha : toSkeleton a.out = (g : Skeleton C)) (b : SimpleClass C) :
    sMatrix k θ a b = braidingCoefficient k b g *
      (ribbonScalarDim k θ a.out * ribbonScalarDim k θ b.out) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [sMatrix, sPairing, doubleBraiding_eq_smul (k := k) b ha, ribbonTrace_smul,
    endScalar_smul IsFusion.unit_end]
  change _ * endScalar k (ribbonDim θ (a.out ⊗ b.out)) = _
  rw [ribbonDim_tensor hθ, endScalar_comp IsFusion.unit_end]
  rfl

end General

section VecG

variable {k : Type u} [Field k] {A : Type v} [CommGroup A]
  (ζ : mulAbelianCocycles₃ A kˣ)

/-- The line of degree `g` is invertible. -/
theorem isUnit_toSkeleton_single (g : A) :
    IsUnit (toSkeleton (VecG.single k (toCocycle ζ) g)) := by
  obtain ⟨e₁⟩ := VecG.nonempty_single_tensor_single_iso (k := k) (ω := toCocycle ζ) g g⁻¹
  obtain ⟨e₂⟩ := VecG.nonempty_single_tensor_single_iso (k := k) (ω := toCocycle ζ) g⁻¹ g
  rw [mul_inv_cancel] at e₁
  rw [inv_mul_cancel] at e₂
  exact (isUnit_toSkeleton_iff _).2 ⟨_, ⟨e₁⟩, ⟨e₂⟩⟩

/-- The invertible class of the line of degree `g`. -/
noncomputable def line (g : A) : InvertibleClasses (VecG k (toCocycle ζ)) :=
  (isUnit_toSkeleton_single ζ g).unit

/-- In graded vector spaces the braiding coefficient of two lines is the double braiding scalar of
their degrees. -/
theorem braidingCoefficient_line (g h : A) :
    braidingCoefficient k (VecG.simpleClassEquiv k (toCocycle ζ) h) (line ζ g) =
      ((ζ.1.2 g h * ζ.1.2 h g : kˣ) : k) := by
  obtain ⟨e⟩ := VecG.nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) h
  exact (braidingCoefficient_eq_iff _ (isUnit_toSkeleton_single ζ g).unit_spec.symm _).2
    (doubleBraiding_of_iso (Iso.refl _) e.symm (VecG.double_braiding_single (ζ := ζ) g h))

/-- Seventeen is prime. -/
theorem fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

attribute [local instance] fact_prime_seventeen

/-- The twists `2 ^ (a * a)` on `ℤ/4` over the field with `17` elements, where `2` has order
`8`. -/
noncomputable abbrev fourCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 4)) (ZMod 17)ˣ :=
  cyclic (n := 4) (⟨2, 9, by decide, by decide⟩ : (ZMod 17)ˣ) (by decide) (by decide)

/-- Value: the generator of `ℤ/4` has the braiding coefficient `4` with itself, not `4⁻¹ = 13`. -/
theorem braidingCoefficient_four :
    braidingCoefficient (ZMod 17) (VecG.simpleClassEquiv _ _ (Multiplicative.ofAdd 1))
      (line fourCocycle (Multiplicative.ofAdd 1)) = 4 := by
  rw [braidingCoefficient_line]
  decide

/-- The signs of the toric code: `-1` exactly at `g.1 = h.2 = -1`. -/
def toricSign (g h : ℤˣ × ℤˣ) : ℤˣ := if g.1 = -1 ∧ h.2 = -1 then -1 else 1

/-- The signs as complex units. -/
noncomputable def sign : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom

/-- The abelian 3-cocycle of the toric code. -/
noncomputable def toric : mulAbelianCocycles₃ (ℤˣ × ℤˣ) ℂˣ :=
  ofBicharacter (fun g h => sign (toricSign g h))
    (fun a b d => by
      rw [← map_mul]; exact congrArg sign ((by decide : ∀ a b d : ℤˣ × ℤˣ,
        toricSign (a * b) d = toricSign a d * toricSign b d) a b d))
    (fun a b d => by
      rw [← map_mul]; exact congrArg sign ((by decide : ∀ a b d : ℤˣ × ℤˣ,
        toricSign a (b * d) = toricSign a b * toricSign a d) a b d))

/-- In the toric code the braiding coefficient of two lines is a sign. -/
theorem braidingCoefficient_toric (g h : ℤˣ × ℤˣ) :
    braidingCoefficient ℂ (VecG.simpleClassEquiv ℂ (toCocycle toric) h) (line toric g) =
      ((toricSign g h * toricSign h g : ℤˣ) : ℤ) := by
  rw [braidingCoefficient_line]
  change ((sign (toricSign g h) * sign (toricSign h g) : ℂˣ) : ℂ) = _
  rw [← map_mul]
  rfl

/-- Value: the electric and the magnetic particle of the toric code have the braiding coefficient
`-1`. -/
theorem braidingCoefficient_electric_magnetic :
    braidingCoefficient ℂ (VecG.simpleClassEquiv ℂ (toCocycle toric) (1, -1))
      (line toric (-1, 1)) = -1 := by
  rw [braidingCoefficient_toric,
    (by decide : toricSign (-1, 1) (1, -1) * toricSign (1, -1) (-1, 1) = -1)]
  simp

/-- Value: the electric particle has the braiding coefficient `1` with itself. -/
theorem braidingCoefficient_electric :
    braidingCoefficient ℂ (VecG.simpleClassEquiv ℂ (toCocycle toric) (-1, 1))
      (line toric (-1, 1)) = 1 := by
  rw [braidingCoefficient_toric,
    (by decide : toricSign (-1, 1) (-1, 1) * toricSign (-1, 1) (-1, 1) = 1)]
  simp

end VecG

end FurtherTheory.BraidingCoefficientSanity
