/-
Gradings of graded vector spaces with refined invariants.
-/
import Canon.Lemmas.FurtherTheory.SpinRefinable.Refinable
import Canon.Lemmas.TensorCat.VecG.FusionSupport
import Canon.Lemmas.TensorCat.VecG.InvertibleClasses

/-!
# Gradings of graded vector spaces with refined invariants

Gradings of graded vector spaces by images of the degrees often satisfy the hypotheses of the
refined invariants on a graded modular category.  For the toric code, the graded vector spaces for
`ℤˣ × ℤˣ`, these are the pairings with the fermion and with the bosons.
-/

namespace TensorCat.SpinRefinableSanity

universe w v u

open CategoryTheory MonoidalCategory FurtherTheory groupCohomology
  groupCohomology.mulAbelianCocycles₃

section VecG

variable {k : Type u} [Field k] {A : Type v} [CommGroup A] [Finite A]
  (ζ : mulAbelianCocycles₃ A kˣ) {G : Type w} [CommGroup G] (φ : A →* G)

/-- The grading of graded vector spaces by the image of the degree under `φ`. -/
noncomputable def homGrading : FusionGrading k G (VecG k (toCocycle ζ)) where
  deg a := φ ((VecG.simpleClassEquiv k (toCocycle ζ)).symm a)
  deg_eq_mul X Y Z _ _ _ := by
    rintro ⟨r⟩
    rw [← map_mul]
    congr 1
    by_contra h
    set e := VecG.simpleClassEquiv k (toCocycle ζ)
    have hiso : ∀ (W : VecG k (toCocycle ζ)) [Simple W],
        Nonempty (W ≅ VecG.single k (toCocycle ζ) (e.symm (SimpleClass.mk W))) := fun W _ =>
      (SimpleClass.mk_eq_mk_iff _ _).1 (e.apply_symm_apply (SimpleClass.mk W)).symm
    have h0 := VecG.eq_zero_of_iso_single_of_ne (hiso Z).some (hiso X).some (hiso Y).some h r.i
    exact id_nonzero Z (by rw [← r.retract, h0, Limits.zero_comp])

@[simp]
theorem deg_homGrading (g : A) :
    (homGrading ζ φ).deg (VecG.simpleClassEquiv k (toCocycle ζ) g) = φ g := by
  simp [homGrading]

/-- In graded vector spaces the class of degree `g` realises a character `χ` of the group of
degrees exactly when the pairing of `g` with every degree `h` is `χ (φ h)`. -/
theorem isCharacterObject_vecG_iff (χ : G →* kˣ) (g : A) :
    ReshetikhinTuraev.RealisesCharacter k (homGrading ζ φ) χ
      (VecG.simpleClassEquiv k (toCocycle ζ) g) ↔
        ∀ h : A, ζ.1.2 g h * ζ.1.2 h g = χ (φ h) := by
  have hg := VecG.toSkeleton_out_simpleClassEquiv k (toCocycle ζ) g
  refine (and_iff_right (isInvertible_of_toSkeleton_eq hg)).trans
    ((VecG.simpleClassEquiv k (toCocycle ζ)).surjective.forall.trans (forall_congr' fun h => ?_))
  rw [deg_homGrading, ← braidingCoefficient_eq_iff _ hg, VecG.braidingCoefficient_simpleClassEquiv,
    Units.ext_iff]

end VecG

section Toric

/-- The signs of the toric code: `-1` exactly at `g.1 = h.2 = -1`. -/
def toricSign (g h : ℤˣ × ℤˣ) : ℤˣ := if g.1 = -1 ∧ h.2 = -1 then -1 else 1

/-- The signs as complex units. -/
noncomputable def sign : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom

theorem sign_neg_one : sign (-1) = -1 := Units.ext (by simp [sign])

theorem neg_one_ne_one : (-1 : ℂˣ) ≠ 1 := fun h => by
  have := congrArg Units.val h
  norm_num at this

/-- The abelian 3-cocycle of the toric code. -/
noncomputable def toric : mulAbelianCocycles₃ (ℤˣ × ℤˣ) ℂˣ :=
  ofBicharacter (fun g h => sign (toricSign g h))
    (fun a b d => by
      rw [← map_mul]; exact congrArg sign ((by decide : ∀ a b d : ℤˣ × ℤˣ,
        toricSign (a * b) d = toricSign a d * toricSign b d) a b d))
    (fun a b d => by
      rw [← map_mul]; exact congrArg sign ((by decide : ∀ a b d : ℤˣ × ℤˣ,
        toricSign a (b * d) = toricSign a b * toricSign a d) a b d))

theorem toric_braid (g h : ℤˣ × ℤˣ) : toric.1.2 g h = sign (toricSign g h) := rfl

theorem sign_injective : Function.Injective sign := fun x y e => by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    simp_all [sign_neg_one, neg_one_ne_one.symm]

/-- The toric code is modular. -/
theorem isModular_toric : IsModular ℂ (VecG.twist toric) :=
  (VecG.isModular_twist_iff toric).2 fun g hg =>
    (by decide : ∀ g : ℤˣ × ℤˣ, (∀ h, toricSign g h * toricSign h g = 1) → g = 1) g fun h =>
      sign_injective (by rw [map_mul, map_one, ← toric_braid, ← toric_braid, hg h])

/-- A character of `ℤˣ` is trivial or the sign. -/
theorem eq_one_or_eq_sign (χ : ℤˣ →* ℂˣ) : χ = 1 ∨ χ = sign := by
  have h : (χ (-1) : ℂ) * χ (-1) = 1 := by
    rw [← Units.val_mul, ← map_mul]; simp
  refine (mul_self_eq_one_iff.1 h).imp (fun h => ?_) fun h => ?_ <;>
    refine MonoidHom.ext fun x => ?_ <;> rcases Int.units_eq_one_or x with rfl | rfl
  · simp
  · exact Units.ext (by simpa using h)
  · simp
  · exact sign_neg_one ▸ Units.ext (by simpa using h)

/-- The product of the two coordinates: the pairing with the fermion. -/
def mulCoord : ℤˣ × ℤˣ →* ℤˣ where
  toFun g := g.1 * g.2
  map_one' := rfl
  map_mul' g h := mul_mul_mul_comm g.1 h.1 g.2 h.2

/-- The setting of the refined invariants holds for the toric code graded by the pairing with an
element `f` of trivial degree, with the twist of `f` as the sign `c`. -/
theorem isSpinRefinable_toric {φ : ℤˣ × ℤˣ →* ℤˣ} {c : ℤˣ} (f : ℤˣ × ℤˣ) (hf : φ f = 1)
    (hpair : ∀ h, toricSign f h * toricSign h f = φ h) (htwist : toricSign f f = c) :
    ReshetikhinTuraev.IsSpinRefinable ℂ (VecG.twist toric) (homGrading toric φ) c := by
  refine ⟨isModular_toric, ⟨Int.units_mul_self c,
    fun g hg => sign_injective ((hg sign).trans (map_one sign).symm)⟩, fun χ => ?_⟩
  rcases eq_one_or_eq_sign χ with rfl | rfl
  · refine ⟨VecG.simpleClassEquiv ℂ (toCocycle toric) 1,
      (isCharacterObject_vecG_iff toric φ 1 1).2 fun h => ?_, by simp, ?_⟩
    · rw [toric_braid, toric_braid, ← map_mul, MonoidHom.one_apply,
        (by decide : ∀ h, toricSign 1 h * toricSign h 1 = 1) h, map_one]
    · rw [VecG.twistScalar_twist_out, toric_braid,
        (by decide : toricSign 1 1 = 1), map_one, MonoidHom.one_apply]
  · refine ⟨VecG.simpleClassEquiv ℂ (toCocycle toric) f,
      (isCharacterObject_vecG_iff toric φ sign f).2 fun h => ?_, by simpa using hf, ?_⟩
    · rw [toric_braid, toric_braid, ← map_mul, hpair h]
    · rw [VecG.twistScalar_twist_out, toric_braid, htwist]

/-- The setting of the refined invariants, spin case: the fermion `(-1, -1)` of the toric code. -/
theorem isSpinRefinable_toric_fermion :
    ReshetikhinTuraev.IsSpinRefinable ℂ (VecG.twist toric) (homGrading toric mulCoord) (-1) :=
  isSpinRefinable_toric (-1, -1) (by decide) (by decide) (by decide)

/-- The setting of the refined invariants, cohomological case: the boson `(-1, 1)`. -/
theorem isSpinRefinable_toric_boson :
    ReshetikhinTuraev.IsSpinRefinable ℂ (VecG.twist toric)
      (homGrading toric (MonoidHom.snd ℤˣ ℤˣ)) 1 :=
  isSpinRefinable_toric (-1, 1) (by decide) (by decide) (by decide)

end Toric

end TensorCat.SpinRefinableSanity
