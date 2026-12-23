import Canon.Lemmas.KnotFloer.SurgeryFormula.RegionMaps
import Canon.Published3.KnotFloer.RegionMap

/-!
# Tests of the maps of subquotients

The differential and the variable `U` of a knot complex induce those of every subquotient, and the
identity induces the identity. A chain map that raises neither level induces a chain map.
-/

namespace Published3.RegionMapSanity

open Finsupp KnotFloer
open FloerAnalysis.Surgery (infinityMap infinityMap_single)

variable {G G' : Type} (C : KnotComplex G) (C' : KnotComplex G') {S : Set (ℤ × ℤ)}
  (hS : S.OrdConnected)

/-- The entries of the induced map. -/
theorem regionMap_apply (f : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G' →₀ MvPolynomial (Fin 1) (ZMod 2))) (p : (region C S hS).basis)
    (q : (region C' S hS).basis) :
    regionMap C C' hS f (single p 1) q = toInfinity p.1.2 (f (single p.1.1 1)) q.1 := by
  simp [regionMap]
  rfl

/-- The differential of the knot complex induces that of the subquotient. -/
theorem regionMap_differential :
    regionMap C C hS C.differential = (region C S hS).differential := by
  refine lhom_ext_one fun p => Finsupp.ext fun q => ?_
  rw [regionMap_apply, ← infinityDifferential_single]
  exact (projection_apply_single _ _ _ p q).symm

/-- The identity induces the identity. -/
theorem regionMap_id : regionMap C C hS LinearMap.id = LinearMap.id := by
  classical
  refine lhom_ext_one fun p => Finsupp.ext fun q => ?_
  have h := toInfinity_single_monomial p.1.2 p.1.1 0 (1 : ZMod 2)
  rw [MvPolynomial.monomial_zero', MvPolynomial.C_1, coe_zero, Pi.zero_apply, Nat.cast_zero,
    sub_zero] at h
  rw [regionMap_apply, LinearMap.id_apply, LinearMap.id_apply, h, single_apply, single_apply]
  exact if_congr Subtype.ext_iff.symm rfl rfl

/-- The variable induces the variable. -/
theorem regionMap_U : regionMap C C hS ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) •
    LinearMap.id) = (region C S hS).U := by
  refine lhom_ext_one fun p => Finsupp.ext fun q => ?_
  have h := toInfinity_single_monomial p.1.2 p.1.1 (single 0 1) (1 : ZMod 2)
  refine (regionMap_apply _ _ _ _ p q).trans (Eq.trans ?_ (projection_apply_single _ _ _ p q).symm)
  rw [LinearMap.smul_apply, LinearMap.id_apply, smul_single, smul_eq_mul, mul_one,
    MvPolynomial.X, h]
  simp [infinityShift]

/-- A chain map that raises neither level induces a chain map of the quotients `C{S}`. -/
theorem regionMap_comm {f : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G' →₀ MvPolynomial (Fin 1) (ZMod 2))} (hf : f ∘ₗ C.differential = C'.differential ∘ₗ f)
    (hM : ∀ x y, ∀ m ∈ (f (single x 1) y).support,
      C'.maslov y - 2 * (m 0 : ℤ) = C.maslov x ∧ C'.alexander y - (m 0 : ℤ) ≤ C.alexander x)
    (hS : IsUpperSet S) :
    regionMap C C' hS.ordConnected f ∘ₗ (region C S hS.ordConnected).differential =
      (region C' S hS.ordConnected).differential ∘ₗ regionMap C C' hS.ordConnected f := by
  have h : regionMap C C' hS.ordConnected f = SurgeryFormula.onRegion C C' S f := by
    refine lhom_ext_one fun p => Finsupp.ext fun q => ?_
    rw [regionMap_apply]
    refine Eq.trans ?_ (SurgeryFormula.block_apply_single p q).symm
    rw [infinityMap_single]
  rw [h]
  exact LinearMap.ext (SurgeryFormula.IsFilteredMap.isRegionMap (c := 0)
    (fun x y m hm => by simpa using hM x y m hm) hf hS).map_d

end Published3.RegionMapSanity
