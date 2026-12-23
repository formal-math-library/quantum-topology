import Canon.Lemmas.Links3.Khovanov.SmallTangles
import Canon.Published3.Khovanov.ChainObject
import Canon.Published3.Khovanov.InternalShift

/-!
# Tests for the objects of the complex of a tangle diagram

They are the objects of the complex of the cube of resolutions, and up to the shift those of the
complex of an oriented diagram.  For a diagram of the unknot with one crossing the degrees are those
of `A ⊗ A` and `A{-1}`.
-/

namespace Published3.Khovanov.ChainObjectSanity

open CategoryTheory Limits TangleB RightGradedModuleCat KhovanovArc SmallTangles

variable {m n : ℕ} (D : PD (2 * n) (2 * m))

/-- A degree is not taken exactly when no labelled resolution has it. -/
theorem deg_chainObject_eq_bot_iff (k z : ℤ) : (chainObject D k).deg z = ⊥ ↔
    ∀ T : Finset D.Crossing, (T.card : ℤ) = k →
      ∀ v : Generator D (resolutionAt D T), v.degree - k ≠ z := by
  classical
  constructor
  · intro h T hT v hv
    let G := fun T : {T : Finset D.Crossing // (T.card : ℤ) = k} =>
      (resolutionBimodule D (resolutionAt D T.1)).shift (-k)
    let x : Generator D (resolutionAt D T) → ℤ := Pi.single v 1
    have hx : (GradedBimodule.sumInj G ⟨T, hT⟩).1 x ∈ (chainObject D k).deg z :=
      (GradedBimodule.sumInj G ⟨T, hT⟩).2.2.2 z x
        (show x ∈ supportedIn Generator.degree (z - -k) by
          rw [← hv, sub_neg_eq_add, sub_add_cancel]
          exact single_mem_supportedIn _ v 1)
    rw [h] at hx
    have h0 : x = 0 := DirectSum.of_injective (β := fun T => (G T).carrier) ⟨T, hT⟩
      ((AddSubgroup.mem_bot.1 hx).trans (map_zero _).symm)
    have h1 : x v = 0 := congrFun h0 v
    simp [x] at h1
  · intro h
    refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => DFinsupp.ext fun T => funext fun v => ?_
    by_contra hv
    have h1 : v.degree = z - -k := hx T v hv
    exact h T.1 T.2 v (by omega)

/-- The diagram of the unknot with one positive crossing: the 0-resolution has two circles and the
degrees of `A ⊗ A`. -/
theorem deg_kink_zero (z : ℤ) :
    (chainObject (kink true) 0).deg z ≠ ⊥ ↔ z = -2 ∨ z = 0 ∨ z = 2 := by
  rw [Ne, deg_chainObject_eq_bot_iff]
  push Not
  constructor
  · rintro ⟨T, hT, v, rfl⟩
    revert T
    decide +kernel
  · have h : ∀ z : ℤ, z = -2 ∨ z = 0 ∨ z = 2 →
        ∃ v : Generator (kink true) (resolutionAt _ ∅), v.degree = z := by
      rintro z (rfl | rfl | rfl) <;> decide +kernel
    exact fun hz => (h z hz).elim fun v hv => ⟨∅, rfl, v, by rw [hv, sub_zero]⟩

/-- The 1-resolution has one circle and the degrees of `A{-1}`. -/
theorem deg_kink_one (z : ℤ) :
    (chainObject (kink true) 1).deg z ≠ ⊥ ↔ z = -2 ∨ z = 0 := by
  rw [Ne, deg_chainObject_eq_bot_iff]
  push Not
  constructor
  · rintro ⟨T, hT, v, rfl⟩
    revert T
    decide +kernel
  · have h : ∀ z : ℤ, z = -2 ∨ z = 0 →
        ∃ v : Generator (kink true) (resolutionAt _ Finset.univ), v.degree - 1 = z := by
      rintro z (rfl | rfl) <;> decide +kernel
    exact fun hz => (h z hz).elim fun v hv => ⟨Finset.univ, rfl, v, hv⟩

/-- The objects are those of the complex of the cube of resolutions. -/
theorem nonempty_iso_cube (k : ℤ) :
    Nonempty (chainObject D k ≅ (tangleCube D 0).totalComplex.X k) := by
  classical
  let G := fun T : {T : Finset D.Crossing // (T.card : ℤ) = k} => (tangleCube D 0).obj T.1
  have hG : chainObject D k = GradedBimodule.sum G :=
    congrArg GradedBimodule.sum (funext fun T =>
      congrArg (resolutionBimodule D (resolutionAt D T.1)).shift (by rw [T.2, zero_sub]))
  exact ⟨eqToIso hG ≪≫
    (GradedBimodule.sumIsColimit G).coconePointUniqueUpToIso (biproduct.isColimit G)⟩

/-- Shifting twice shifts by the sum. -/
theorem shift_shift {A B : Type} [Ring A] [Ring B] {𝒜 : ℤ → Submodule ℤ A} {ℬ : ℤ → Submodule ℤ B}
    (F : GradedBimodule 𝒜 ℬ ℤ) (a b : ℤ) : (F.shift a).shift b = F.shift (a + b) := by
  have h : (fun z => F.deg (z - b - a)) = fun z => F.deg (z - (a + b)) :=
    funext fun z => by rw [sub_sub, add_comm b]
  simp only [GradedBimodule.shift]
  congr 1

/-- Up to the internal shift the objects are those of the complex of an oriented diagram, which is
moved by the number of negative crossings. -/
theorem nonempty_iso_tangleComplex (o : D.Orientation) (i : ℤ) :
    Nonempty ((chainObject D (i + D.xCount o)).shift (internalShift D o) ≅
      (tangleComplex D o).X i) := by
  classical
  let G := fun T : {T : Finset D.Crossing // (T.card : ℤ) = i + D.xCount o} =>
    (tangleCube D (internalShift D o)).obj T.1
  have hG : (chainObject D (i + D.xCount o)).shift (internalShift D o) = GradedBimodule.sum G :=
    congrArg (GradedBimodule.sum (J := {T : Finset D.Crossing // (T.card : ℤ) = i + D.xCount o}))
      (funext fun T => (shift_shift (resolutionBimodule D (resolutionAt D T.1)) _ _).trans
        (congrArg (resolutionBimodule D (resolutionAt D T.1)).shift (by have := T.2; omega)))
  exact ⟨eqToIso hG ≪≫
    (GradedBimodule.sumIsColimit G).coconePointUniqueUpToIso (biproduct.isColimit G)⟩

end Published3.Khovanov.ChainObjectSanity
