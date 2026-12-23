import Canon.RepresentationTheory.Soergel.Classical.Duality
import Mathlib.RingTheory.AdjoinRoot

open CategoryTheory Module TensorProduct LaurentPolynomial

namespace RT.Witnesses.RepresentationTheory.Soergel.Classical.Duality

/-- `X² - (v + v⁻¹) X`, the quadratic relation of the Kazhdan–Lusztig generator `b_s`. -/
noncomputable def heckeRelA1 : Polynomial ℤ[T;T⁻¹] :=
  Polynomial.X ^ 2 - Polynomial.C (T 1 + T (-1)) * Polynomial.X

/-- The Hecke algebra `H(S₂) = ℤ[v^{±1}][b_s] / (b_s² - (v + v⁻¹) b_s)`. -/
abbrev HeckeA1 : Type := AdjoinRoot heckeRelA1

/-- The Kazhdan–Lusztig generator `b_s` of `H(S₂)`. -/
noncomputable abbrev klGenA1 (_ : Fin 1) : HeckeA1 := AdjoinRoot.root heckeRelA1

theorem invert_bar : invert (T 1 + T (-1) : ℤ[T;T⁻¹]) = T 1 + T (-1) := by
  simp [add_comm]

theorem eval₂_heckeRelA1 {S : Type} [CommRing S] (i : ℤ[T;T⁻¹] →+* S) (x : S) :
    heckeRelA1.eval₂ (i.comp (invert (R := ℤ)).toRingEquiv.toRingHom) x =
      heckeRelA1.eval₂ i x := by
  simp only [heckeRelA1, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Polynomial.eval₂_X_pow, RingHom.comp_apply]
  rw [show (invert (R := ℤ)).toRingEquiv.toRingHom (T 1 + T (-1)) = T 1 + T (-1) from
    invert_bar]

/-- `ω` on `H(S₂)`: `v ↦ v⁻¹`, `b_s ↦ b_s`. -/
noncomputable def omegaA1 : HeckeA1 →+* HeckeA1 :=
  AdjoinRoot.lift ((AdjoinRoot.of heckeRelA1).comp (invert (R := ℤ)).toRingEquiv.toRingHom)
    (AdjoinRoot.root heckeRelA1) (by
      rw [eval₂_heckeRelA1]; exact AdjoinRoot.eval₂_root heckeRelA1)

theorem omegaA1_of (a : ℤ[T;T⁻¹]) :
    omegaA1 (AdjoinRoot.of heckeRelA1 a) = AdjoinRoot.of heckeRelA1 (invert a) :=
  AdjoinRoot.lift_of _

theorem omegaA1_root : omegaA1 (AdjoinRoot.root heckeRelA1) = AdjoinRoot.root heckeRelA1 :=
  AdjoinRoot.lift_root _

theorem omegaA1_omegaA1 (x : HeckeA1) : omegaA1 (omegaA1 x) = x := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have h : (omegaA1.comp omegaA1).comp (AdjoinRoot.mk heckeRelA1) = AdjoinRoot.mk heckeRelA1 := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, AdjoinRoot.mk_C, omegaA1_of, omegaA1_of]
      simpa using congrArg (AdjoinRoot.of heckeRelA1) ((invert (R := ℤ)).symm_apply_apply a)
    · rw [RingHom.comp_apply, RingHom.comp_apply, AdjoinRoot.mk_X, omegaA1_root, omegaA1_root]
  exact RingHom.congr_fun h p

/-- The anti-involution `ω` of the Hecke algebra of `S₂` (type `A₁`) over `ℤ[v^{±1}]`, fixing
the Kazhdan–Lusztig generator `b_s = H_s + v` (`b_s² = (v + v⁻¹) b_s`): the ring map `v ↦ v⁻¹`,
`b_s ↦ b_s`.
Catalogue: rt-def-antiinvolution-hecke-algebra. -/
noncomputable def barAntiInvolutionA1 : BarAntiInvolution ℤ HeckeA1 klGenA1 where
  toFun := omegaA1
  map_add := map_add omegaA1
  map_mul x y := by rw [map_mul, mul_comm]
  map_smul a x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, AdjoinRoot.algebraMap_eq, omegaA1_of]
  involutive := omegaA1_omegaA1
  map_generator _ := omegaA1_root

end RT.Witnesses.RepresentationTheory.Soergel.Classical.Duality
