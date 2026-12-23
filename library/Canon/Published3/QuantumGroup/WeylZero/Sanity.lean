/-
Tests of the isomorphism from the Weyl module of highest weight zero to the trivial module.
-/
import Canon.Published3.QuantumGroup.WeylVector
import Canon.Published3.QuantumGroup.WeylZero
import Canon.Lemmas.Tilting.General.WeylNontrivial

/-!
# The Weyl module of highest weight zero, tested

The isomorphism sends the highest weight vector to `1` and is the only homomorphism that does; the
divided powers `E_i^(r)`, `F_i^(r)`, `r ≥ 1`, act as zero on the Weyl module of highest weight `0`,
and the `K_μ` as the identity.  No other Weyl module of a dominant weight is trivial.
-/

namespace Published3

namespace WeylZeroSanity

open QuantumGroup

variable {I : Type*} (C : CartanDatum I)

section Ring

variable (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- The isomorphism sends the highest weight vector to `1`. -/
theorem apply_weylVector : weylZeroEquiv C B ζ (weylVector C B ζ 0) = 1 :=
  Tilting.weylZeroEquiv_highestWeightVector C B ζ

/-- The isomorphism sends the multiple `b • v` of the highest weight vector `v` to `b`. -/
theorem apply_smul_weylVector (b : B) : weylZeroEquiv C B ζ (b • weylVector C B ζ 0) = b :=
  ((Tilting.weylZeroEquiv C B ζ).map_smul b _).trans
    ((congrArg (b • ·) (apply_weylVector C B ζ)).trans (mul_one b))

/-- A homomorphism from the Weyl module of highest weight `0` to the trivial module is the
isomorphism times its value at the highest weight vector. -/
theorem eq_mul (f : Tilting.WeylModule C B ζ 0 →ₗ[B] B) (w : Tilting.WeylModule C B ζ 0) :
    f w = weylZeroEquiv C B ζ w * f (weylVector C B ζ 0) := by
  have h := Tilting.eq_smul_highestWeightVector C B ζ w
  calc f w = f (Tilting.weylZeroEquiv C B ζ w • weylVector C B ζ 0) := congrArg f h
    _ = weylZeroEquiv C B ζ w * f (weylVector C B ζ 0) := f.map_smul _ _

/-- The divided powers `E_i^(r)`, `r ≥ 1`, act as zero on the Weyl module of highest weight `0`. -/
theorem E_smul (i : I) {r : ℕ} (hr : r ≠ 0) (w : Tilting.WeylModule C B ζ 0) :
    weylZeroEquiv C B ζ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r • w) = 0 :=
  (Tilting.weylZeroEquiv_E_smul C B ζ i r w).trans (by rw [if_neg hr, zero_mul])

/-- The divided powers `F_i^(r)`, `r ≥ 1`, act as zero on the Weyl module of highest weight `0`. -/
theorem F_smul (i : I) {r : ℕ} (hr : r ≠ 0) (w : Tilting.WeylModule C B ζ 0) :
    weylZeroEquiv C B ζ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r • w) = 0 :=
  (Tilting.weylZeroEquiv_F_smul C B ζ i r w).trans (by rw [if_neg hr, zero_mul])

/-- The `K_μ` act as the identity on the Weyl module of highest weight `0`. -/
theorem K_smul (μ : I →₀ ℤ) (w : Tilting.WeylModule C B ζ 0) :
    weylZeroEquiv C B ζ (RestrictedUq.K (RootDatum.rootLattice C) B ζ μ • w) =
      weylZeroEquiv C B ζ w :=
  congrArg (weylZeroEquiv C B ζ) (Tilting.K_smul_weylZero C B ζ μ w)

end Ring

/-- For a Cartan datum of finite type over a field, the Weyl module of a dominant weight `x` is
isomorphic to the trivial module only when `x = 0`. -/
theorem eq_zero_of_equiv [Fintype I] {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)
    (hC : C.IsFiniteType) {x : I → ℤ} (hx : C.IsDominant x)
    (e : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) k :=
        Module.compHom k
          (Hopf.trivialRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)).toRingHom
      Tilting.WeylModule C k ζ x ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] k) : x = 0 := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) k :=
    Module.compHom k (Hopf.trivialRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)).toRingHom
  have hs (b : k) (w : Tilting.WeylModule C k ζ x) : e (b • w) = b • e w := by
    rw [← algebraMap_smul (RestrictedUq (RootDatum.rootLattice C) k ζ) b w, map_smul]
    exact LinearMap.congr_fun (AlgHom.commutes (Hopf.trivialRep k _) b) (e w)
  have hv := Tilting.WeylModule.highestWeightVector_mem_weightSpace C k ζ x
  have hne := Tilting.WeylModule.highestWeightVector_ne_zero_of_isDominant C ζ hC hx
  refine Tilting.eq_zero_of_weightSpace_trivialRep_ne_bot C ζ
    ((Submodule.ne_bot_iff _).2 ⟨e (Tilting.WeylModule.highestWeightVector C k ζ x), ?_, ?_⟩)
  · exact fun i => ⟨(e.map_smul _ _).symm.trans ((congrArg e (hv i).1).trans (hs _ _)), fun t =>
      (e.map_smul _ _).symm.trans ((congrArg e ((hv i).2 t)).trans (hs _ _))⟩
  · exact fun h => hne (e.injective (h.trans (map_zero e).symm))

end WeylZeroSanity

end Published3
