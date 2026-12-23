import Canon.Lemmas.AbelianCocycle.Basic
import Canon.Published2.AbelianCocycle

/-!
# Tests of the abelian cocycles of bicharacters

The abelian 3-cocycles with trivial associator are those of the bicharacters, each of one only.
-/

namespace Published2.AbelianCocycleTests

open groupCohomology AbelianCocycle

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- An abelian cocycle with trivial associator comes from exactly one bicharacter. -/
theorem existsUnique_ofBicharacter (ζ : mulAbelianCocycles₃ G A) (h : ζ.1.1 = 1) :
    ∃! b : G →* G →* A, ofBicharacter b = ζ := by
  obtain ⟨⟨ω, c⟩, hζ⟩ := ζ
  obtain rfl : ω = 1 := h
  obtain ⟨hl, hr⟩ := (isAbelianMulCocycle₃_one_left_iff c).1 hζ
  refine ⟨MonoidHom.mk' (fun g => MonoidHom.mk' (c g) (hr g)) fun g h => MonoidHom.ext (hl g h),
    rfl, fun b hb => ?_⟩
  ext g h
  exact congrFun (congrFun (congrArg (fun ζ => ζ.1.2) hb) g) h

/-- Bicharacters multiply as their cocycles do. -/
theorem ofBicharacter_mul (b b' : G →* G →* A) :
    ofBicharacter (b * b') = ofBicharacter b * ofBicharacter b' :=
  Subtype.ext (Prod.ext (mul_one 1).symm rfl)

/-- There is the bicharacter `(u, v) ↦ u₁ v₂` on `ℤ²`, which is not symmetric; the braiding of the
degrees `(2, 0)` and `(0, 3)` is `6` for it, and the one of `(0, 3)` and `(2, 0)` is `0`. -/
theorem exists_ofBicharacter :
    ∃ b : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) →* Multiplicative ℤ,
      (∀ u v, b (.ofAdd u) (.ofAdd v) = .ofAdd (u.1 * v.2)) ∧
        (ofBicharacter b).1.2 (.ofAdd (2, 0)) (.ofAdd (0, 3)) = .ofAdd 6 ∧
          (ofBicharacter b).1.2 (.ofAdd (0, 3)) (.ofAdd (2, 0)) = 1 :=
  ⟨MonoidHom.mk' (fun u => MonoidHom.mk' (fun v => .ofAdd (u.toAdd.1 * v.toAdd.2))
    fun v w => by simp [mul_add]) fun u v => by ext w; simp [add_mul],
    fun _ _ => rfl, rfl, rfl⟩

end Published2.AbelianCocycleTests
