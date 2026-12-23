/-
Tests for the character and the dimension of virtual representations.
-/
import Canon.Published3.Representation.GrothendieckCharacter

namespace Published3

open CategoryTheory TensorCat

universe u v

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

/-- The class of a representation goes to its character. -/
theorem characterHom_mk (V : FDRep k G) :
    characterHom k G (GrothendieckRing.mk V) = V.character := by
  rw [characterHom, GrothendieckRing.liftRingHom_mk]
  exact FDRep.char_iso (fromSkeletonToSkeletonIso V)

/-- The virtual dimension of the class of a representation. -/
theorem virtualDimension_mk (V : FDRep k G) :
    virtualDimension (GrothendieckRing.mk V) = Module.finrank k V :=
  (GrothendieckRing.liftRingHom_mk _ _ V).trans
    (congrArg Nat.cast (FDRep.isoToLinearEquiv (fromSkeletonToSkeletonIso V)).finrank_eq)

/-- The virtual dimension is a ring homomorphism. -/
theorem exists_ringHom_virtualDimension :
    ∃ φ : GrothendieckRing (FDRep k G) →+* ℤ, ∀ x, φ x = virtualDimension x :=
  ⟨_, fun _ => rfl⟩

/-- The virtual dimension of a difference of two representations. -/
theorem virtualDimension_sub (V W : FDRep k G) :
    virtualDimension (GrothendieckRing.mk V - GrothendieckRing.mk W) =
      Module.finrank k V - Module.finrank k W := by
  obtain ⟨φ, hφ⟩ := exists_ringHom_virtualDimension (k := k) (G := G)
  rw [← hφ, map_sub, hφ, hφ, virtualDimension_mk, virtualDimension_mk]

/-- The value of a virtual character at `1` is the virtual dimension. -/
theorem characterHom_one (x : GrothendieckRing (FDRep k G)) :
    characterHom k G x 1 = virtualDimension x := by
  obtain ⟨φ, hφ⟩ := exists_ringHom_virtualDimension (k := k) (G := G)
  have : (Pi.evalRingHom (fun _ => k) 1).comp (characterHom k G) = (Int.castRingHom k).comp φ :=
    GrothendieckRing.ringHom_ext fun V => by
      simp [characterHom_mk, hφ, virtualDimension_mk]
  rw [← hφ]
  exact DFunLike.congr_fun this x

/-- Virtual characters are class functions. -/
theorem characterHom_mul_comm (x : GrothendieckRing (FDRep k G)) (g h : G) :
    characterHom k G x (g * h) = characterHom k G x (h * g) := by
  have : (Pi.evalRingHom (fun _ => k) (g * h)).comp (characterHom k G) =
      (Pi.evalRingHom (fun _ => k) (h * g)).comp (characterHom k G) :=
    GrothendieckRing.ringHom_ext fun V => by simp [characterHom_mk, FDRep.char_mul_comm]
  exact DFunLike.congr_fun this x

/-- The sign representation of the group `{1, -1}` on the line. -/
noncomputable def signLine : FDRep ℚ ℤˣ :=
  FDRep.of (V := ℚ) ((algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom.comp
    ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ)))

/-- The difference of the trivial and the sign representation has virtual dimension zero, and its
virtual character at `-1` is `2`. -/
theorem one_sub_signLine : virtualDimension (1 - GrothendieckRing.mk signLine) = 0 ∧
    characterHom ℚ ℤˣ (1 - GrothendieckRing.mk signLine) (-1) = 2 := by
  obtain ⟨φ, hφ⟩ := exists_ringHom_virtualDimension (k := ℚ) (G := ℤˣ)
  have h1 : virtualDimension (GrothendieckRing.mk signLine) = 1 :=
    (virtualDimension_mk _).trans (congrArg Nat.cast (Module.finrank_self ℚ))
  have h2 : signLine.character (-1) = -1 := by
    have : signLine.ρ (-1) = (-1 : ℚ) • (1 : Module.End ℚ ℚ) := LinearMap.ext_ring (by
      change (((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ) = (-1 : ℚ) • (1 : ℚ)
      norm_num)
    change LinearMap.trace ℚ ℚ (signLine.ρ (-1)) = -1
    rw [this, map_smul, LinearMap.trace_one, Module.finrank_self, Nat.cast_one, smul_eq_mul,
      mul_one]
  constructor
  · rw [← hφ, map_sub, map_one, hφ, h1, sub_self]
  · rw [map_sub, map_one, characterHom_mk, Pi.sub_apply, Pi.one_apply, h2]
    norm_num

end Published3
