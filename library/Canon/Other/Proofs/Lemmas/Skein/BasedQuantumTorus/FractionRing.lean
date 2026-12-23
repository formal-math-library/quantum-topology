import Canon.Other.Proofs.Skein.BasedQuantumTorus.FractionRing

/-!
# The skew field of fractions of a based quantum torus: universal property

The torus embeds in its skew field of fractions, every element of which is a left fraction; an
injective map into a division algebra extends to it uniquely.
-/

open scoped nonZeroDivisors

namespace Canon.BasedQuantumTorus

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {R : Type*} [CommRing R] [IsDomain R]
variable (u : Rˣ) (L : Matrix ι ι ℤ)

theorem toFractionRing_injective : Function.Injective (toFractionRing u L) :=
  OreLocalization.numeratorHom_inj fun _ hs => (mem_nonZeroDivisors_iff.mp hs).1

theorem toFractionRing_ne_zero {x : BasedQuantumTorus u L} (hx : x ≠ 0) :
    toFractionRing u L x ≠ 0 :=
  fun h => hx (toFractionRing_injective u L (h.trans (map_zero _).symm))

/-- Every element of the skew field of fractions is a left fraction `s⁻¹ * r`. -/
theorem exists_inv_mul_eq (x : FractionRing u L) :
    ∃ r s, s ≠ 0 ∧ x = (toFractionRing u L s)⁻¹ * toFractionRing u L r := by
  induction x using OreLocalization.ind with
  | _ r s =>
    refine ⟨r, s, nonZeroDivisors.ne_zero s.2, ?_⟩
    rw [eq_inv_mul_iff_mul_eq₀ (toFractionRing_ne_zero u L (nonZeroDivisors.ne_zero s.2))]
    exact OreLocalization.mul_cancel

section LiftFraction

variable {u L} {D : Type*} [DivisionRing D] [Algebra R D]

/-- The units by which an injective map into a division ring realises non-zero elements. -/
noncomputable def denominatorUnits (f : BasedQuantumTorus u L →ₐ[R] D)
    (hf : Function.Injective f) : (BasedQuantumTorus u L)⁰ →* Dˣ :=
  Units.liftRight (f.toMonoidHom.comp (BasedQuantumTorus u L)⁰.subtype)
    (fun s => Units.mk0 (f s) ((map_ne_zero_iff f hf).mpr (nonZeroDivisors.ne_zero s.2)))
    fun _ => rfl

/-- The extension to the skew field of fractions of an injective map into a division algebra. -/
noncomputable def liftFraction (f : BasedQuantumTorus u L →ₐ[R] D) (hf : Function.Injective f) :
    FractionRing u L →ₐ[R] D where
  toRingHom := OreLocalization.universalHom f.toRingHom (denominatorUnits f hf) fun _ => rfl
  commutes' r := (OreLocalization.universalHom_commutes f.toRingHom (denominatorUnits f hf)
    fun _ => rfl).trans (f.commutes r)

@[simp]
theorem liftFraction_toFractionRing (f : BasedQuantumTorus u L →ₐ[R] D)
    (hf : Function.Injective f) (x : BasedQuantumTorus u L) :
    liftFraction f hf (toFractionRing u L x) = f x :=
  OreLocalization.universalHom_commutes f.toRingHom (denominatorUnits f hf) fun _ => rfl

variable {v : Rˣ} {L' : Matrix κ κ ℤ}

/-- The map of skew fields of fractions induced by an injective multiplicatively linear map. -/
noncomputable def mapFraction (H : (ι → ℤ) →+ (κ → ℤ))
    (h : ∀ a b, v ^ (H a ⬝ᵥ L'.mulVec (H b)) = u ^ (a ⬝ᵥ L.mulVec b))
    (hH : Function.Injective H) : FractionRing u L →ₐ[R] FractionRing v L' :=
  liftFraction ((toFractionRing v L').comp (map H h))
    ((toFractionRing_injective v L').comp (map_injective H h hH))

end LiftFraction

end Canon.BasedQuantumTorus
