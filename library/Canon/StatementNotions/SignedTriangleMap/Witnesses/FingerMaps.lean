/-
All signed maps of the finger moves.
-/
import Canon.Models.StatementNotions.SignedTriangleMap.LowerFinger
import Canon.StatementNotions.SignedTriangleMap.Witnesses.FingerCounts
import Canon.StatementNotions.SignedTriangleMap.Witnesses.FingerTop
import Canon.StatementNotions.SignedTriangleMap.Witnesses.OneGenerator

/-!
# All signed maps of the finger moves

The count of the holomorphic triangles of a finger move in genus one is odd for every regular
choice of the data.  So each signed map is an odd multiple of an isomorphism, and zero is none.

## Main results

* `StatementNotions.exists_forall_isSignedUpperMap`, `StatementNotions.exists_forall_isSignedLowerMap`:
  the maps.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.CliffordFinger FloerAnalysis.FingerSteps
open FloerTheory.FingerTriangle FloerTheory.CliffordMoves
open FarFloer.ContactIndependence
open StabilisationExample (baseSphere)
open TorusSphereMaps (lowerCircle upperCircle)

noncomputable section

namespace StatementNotions

/-- The circles before and after the move of the longitude do not separate the torus. -/
theorem isPreconnected_offCurves_upper :
    IsPreconnected (offCurves (range ∘ upperBase.lower) (range ∘ upperBase.upper)) ∧
      IsPreconnected (offCurves (range ∘ upperImage.lower) (range ∘ upperImage.upper)) := by
  have hoff : ∀ a b : Fin 1 → Circle → AngleTorus, offCurves (range ∘ a) (range ∘ b) =
      univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet b) := fun _ _ => compl_eq_univ_sdiff _
  refine ⟨(hoff lowerCircle upperCircle).symm ▸ isPreconnected_compl_standard, ?_⟩
  rw [← eq_of_range_eq ranges_upperImage.1, ← eq_of_range_eq ranges_upperImage.2]
  exact (congrArg IsPreconnected (hoff lowerCircle finger)).mpr isPreconnected_compl_finger

/-- The circles before and after the move of the meridian do not separate the torus. -/
theorem isPreconnected_offCurves_lower :
    IsPreconnected (offCurves (range ∘ lowerBase.lower) (range ∘ lowerBase.upper)) ∧
      IsPreconnected (offCurves (range ∘ lowerImage.lower) (range ∘ lowerImage.upper)) := by
  have hoff : ∀ a b : Fin 1 → Circle → AngleTorus, offCurves (range ∘ a) (range ∘ b) =
      univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet b) := fun _ _ => compl_eq_univ_sdiff _
  refine ⟨(hoff lowerCircle upperCircle).symm ▸ isPreconnected_compl_standard, ?_⟩
  rw [← eq_of_range_eq ranges_lowerImage.1, ← eq_of_range_eq ranges_lowerImage.2]
  exact (congrArg IsPreconnected (hoff finger' upperCircle)).mpr isPreconnected_compl_finger'

/-- **The signed maps of the finger of the longitude** are odd multiples of each isomorphism among
them. -/
theorem exists_odd_smul_of_isSignedUpperMap {s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier}
    {J : upperBase.StructurePath} {J' : upperImage.StructurePath}
    {σ : UpperTriangleStep (X := baseSphere) .hat s upperBase J upperImage J'}
    (hσ : σ.third = finger) {o : upperBase.Orientations} {o' : upperImage.Orientations}
    {e e' : upperBase.integralHomology o J .hat (upperBase.spinGenerators s) →ₗ[ℤ[X]]
      upperImage.integralHomology o' J' .hat (upperImage.spinGenerators s)}
    (he : IsSignedUpperMap σ o o' e) (hb : Function.Bijective e)
    (he' : IsSignedUpperMap σ o o' e') : ∃ k : ℤ, Odd k ∧ e' = k • e := by
  let : Unique (upperBase.spinGenerators s) := ⟨⟨upperSource s⟩, eq_upperSource⟩
  let : Unique (upperImage.spinGenerators s) := ⟨⟨upperTarget s⟩, eq_upperTarget⟩
  have key : ∀ e, IsSignedUpperMap σ o o' e →
      ∃ F : upperBase.spinGenerators s → upperImage.spinGenerators s → ℤ → ℤ,
        Odd (F default default 0) ∧ HasCoefficients F e := by
    rintro e ⟨J₂, oβ, oγ, θ, τ, K, Φ, hθ, hK, hreg, hΦ, ho, he⟩
    refine ⟨_, ?_, he⟩
    obtain ⟨p, hp, δ, rfl⟩ := exists_eq_single_upper hσ hθ
    obtain ⟨v, hv, hvy⟩ := ho.image_lower.ge (default : upperImage.spinGenerators s).1.2.1
    obtain ⟨w, hw, hwy⟩ := ho.image_upper.ge (default : upperImage.spinGenerators s).1.2.2
    obtain rfl := Φ.injective (hvy.trans hwy.symm)
    have hone : ∀ v' : ↥(torus (range ∘ upperBase.lower) ∩ torus (range ∘ σ.third)),
        v'.1 = vCorner := fun v' => eq_vCorner ⟨v'.2.1,
      (congrArg (fun c => torus (range ∘ c)) hσ).le v'.2.2⟩
    have h1 := odd_levelCount_upper hσ σ.isNearlySymmetric.1 hθ.1.1.1 σ.isNearlySymmetric.2 τ hK
      hreg (x := (default : upperBase.spinGenerators s).1)
      (FloerAnalysis.FingerSteps.eq_xCorner (default : upperBase.spinGenerators s).1.2) hp
      (v := ⟨v, hv, hw⟩) (hone _)
    have h2 : Odd (δ : ℤ) := by rcases Int.units_eq_one_or δ with rfl | rfl <;> decide
    refine Eq.mpr (congrArg Odd ?_) (h2.mul h1)
    unfold middleCoefficient
    refine (finsum_eq_single _ ⟨v, hv, hw⟩ fun v' hne => absurd (Subtype.ext ((hone v').trans
      (hone _).symm)) hne).trans ((if_pos (hvy ▸ hΦ v)).trans ((one_mul _).trans
        ((Finsupp.sum_single_index (zero_mul _)).trans ?_)))
    rw [add_zero]
  obtain ⟨F, hF, he⟩ := key e he
  obtain ⟨F', hF', he'⟩ := key e' he'
  obtain ⟨hc, hc'⟩ := isPreconnected_offCurves_upper
  obtain ⟨-, h⟩ := eq_smul_of_bijective
    (c := fun x y : upperBase.spinGenerators s => discCount (X := baseSphere) upperBase o J x.1 y.1)
    (c' := fun x y : upperImage.spinGenerators s =>
      discCount (X := baseSphere) upperImage o' J' x.1 y.1)
    (fun x y => discCount_eq_zero_of_isPreconnected (X := baseSphere) one_pos hc o _ x.1 y.1)
    (fun x y => discCount_eq_zero_of_isPreconnected (X := baseSphere) one_pos hc' o' _ x.1 y.1)
    he hb he'
  exact ⟨_, hF'.mul hF, h⟩

/-- **The finger move of the longitude** has an isomorphism as signed map, and the others are odd
multiples of it. -/
theorem exists_forall_isSignedUpperMap (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ σ : UpperTriangleStep (X := baseSphere) .hat s upperBase
        (complexStructurePath upperBase.SymProduct) upperImage
        (complexStructurePath upperImage.SymProduct),
      σ.third = finger ∧ ∀ (o : upperBase.Orientations) (o' : upperImage.Orientations),
        ∃ e : upperBase.integralHomology o (complexStructurePath upperBase.SymProduct) .hat
            (upperBase.spinGenerators s) →ₗ[ℤ[X]]
          upperImage.integralHomology o' (complexStructurePath upperImage.SymProduct) .hat
            (upperImage.spinGenerators s),
          IsSignedUpperMap σ o o' e ∧ Function.Bijective e ∧ (∀ k : ℤ, k • e = 0 → k = 0) ∧
            ∀ e', IsSignedUpperMap σ o o' e' → ∃ k : ℤ, Odd k ∧ e' = k • e := by
  obtain ⟨σ, hσ, h⟩ := exists_isSignedUpperMap_finger s
  refine ⟨σ, hσ, fun o o' => ?_⟩
  obtain ⟨e, he, hb, -⟩ := h o o'
  let : Unique (upperImage.spinGenerators s) := ⟨⟨upperTarget s⟩, eq_upperTarget⟩
  exact ⟨e, he, hb, fun k => eq_zero_of_smul_eq_zero
    (c' := fun x y : upperImage.spinGenerators s => discCount (X := baseSphere) upperImage o'
      (complexStructurePath upperImage.SymProduct) x.1 y.1)
    (fun x y => discCount_eq_zero_of_isPreconnected (X := baseSphere) one_pos
      isPreconnected_offCurves_upper.2 o' _ x.1 y.1) hb.2,
    fun _ he' => exists_odd_smul_of_isSignedUpperMap hσ he hb he'⟩

/-- **The signed maps of the finger of the meridian** likewise. -/
theorem exists_odd_smul_of_isSignedLowerMap {s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier}
    {J : lowerBase.StructurePath} {J' : lowerImage.StructurePath}
    {σ : LowerTriangleStep (X := baseSphere) .hat s lowerBase J lowerImage J'}
    (hσ : σ.third = finger') {o : lowerBase.Orientations} {o' : lowerImage.Orientations}
    {e e' : lowerBase.integralHomology o J .hat (lowerBase.spinGenerators s) →ₗ[ℤ[X]]
      lowerImage.integralHomology o' J' .hat (lowerImage.spinGenerators s)}
    (he : IsSignedLowerMap σ o o' e) (hb : Function.Bijective e)
    (he' : IsSignedLowerMap σ o o' e') : ∃ k : ℤ, Odd k ∧ e' = k • e := by
  let : Unique (lowerBase.spinGenerators s) := ⟨⟨lowerSource s⟩, eq_lowerSource⟩
  let : Unique (lowerImage.spinGenerators s) := ⟨⟨lowerTarget s⟩, eq_lowerTarget⟩
  have key : ∀ e, IsSignedLowerMap σ o o' e →
      ∃ F : lowerBase.spinGenerators s → lowerImage.spinGenerators s → ℤ → ℤ,
        Odd (F default default 0) ∧ HasCoefficients F e := by
    rintro e ⟨J₂, oα, oγ, θ, τ, K, Φ, hθ, hK, hreg, hΦ, ho, he⟩
    refine ⟨_, ?_, he⟩
    obtain ⟨p, hp, δ, hθp⟩ := exists_eq_single_lower hσ hθ
    obtain ⟨v, hv, hvy⟩ := ho.image_lower.ge (default : lowerImage.spinGenerators s).1.2.1
    obtain ⟨w, hw, hwy⟩ := ho.image_upper.ge (default : lowerImage.spinGenerators s).1.2.2
    obtain rfl := Φ.injective (hvy.trans hwy.symm)
    have hone : ∀ v' : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.upper)),
        v'.1 = lowerVCorner := fun v' => eq_lowerVCorner
      ⟨(congrArg (fun c => torus (range ∘ c)) hσ).le v'.2.1, v'.2.2⟩
    have h1 := odd_levelCount_lower hσ hθ.1.1.1 σ.isNearlySymmetric.1 σ.isNearlySymmetric.2 τ hK
      hreg hp (y := (default : lowerBase.spinGenerators s).1)
      (FloerAnalysis.FingerSteps.eq_xCorner (default : lowerBase.spinGenerators s).1.2)
      (v := ⟨v, hv, hw⟩) (hone _)
    have h2 : Odd (δ : ℤ) := by rcases Int.units_eq_one_or δ with rfl | rfl <;> decide
    refine Eq.mpr (congrArg Odd ?_) (h2.mul h1)
    unfold firstCoefficient
    refine (finsum_eq_single _ ⟨v, hv, hw⟩ fun v' hne => absurd (Subtype.ext ((hone v').trans
      (hone _).symm)) hne).trans ((if_pos (hvy ▸ hΦ v)).trans ((one_mul _).trans ?_))
    refine (congrArg (fun t => Finsupp.sum t _) hθp).trans
      ((Finsupp.sum_single_index (zero_mul _)).trans ?_)
    rw [add_zero]
  obtain ⟨F, hF, he⟩ := key e he
  obtain ⟨F', hF', he'⟩ := key e' he'
  obtain ⟨hc, hc'⟩ := isPreconnected_offCurves_lower
  obtain ⟨-, h⟩ := eq_smul_of_bijective
    (c := fun x y : lowerBase.spinGenerators s => discCount (X := baseSphere) lowerBase o J x.1 y.1)
    (c' := fun x y : lowerImage.spinGenerators s =>
      discCount (X := baseSphere) lowerImage o' J' x.1 y.1)
    (fun x y => discCount_eq_zero_of_isPreconnected (X := baseSphere) one_pos hc o _ x.1 y.1)
    (fun x y => discCount_eq_zero_of_isPreconnected (X := baseSphere) one_pos hc' o' _ x.1 y.1)
    he hb he'
  exact ⟨_, hF'.mul hF, h⟩

/-- **The finger move of the meridian** likewise. -/
theorem exists_forall_isSignedLowerMap (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ σ : LowerTriangleStep (X := baseSphere) .hat s lowerBase
        (complexStructurePath lowerBase.SymProduct) lowerImage
        (complexStructurePath lowerImage.SymProduct),
      σ.third = finger' ∧ ∀ (o : lowerBase.Orientations) (o' : lowerImage.Orientations),
        ∃ e : lowerBase.integralHomology o (complexStructurePath lowerBase.SymProduct) .hat
            (lowerBase.spinGenerators s) →ₗ[ℤ[X]]
          lowerImage.integralHomology o' (complexStructurePath lowerImage.SymProduct) .hat
            (lowerImage.spinGenerators s),
          IsSignedLowerMap σ o o' e ∧ Function.Bijective e ∧ (∀ k : ℤ, k • e = 0 → k = 0) ∧
            ∀ e', IsSignedLowerMap σ o o' e' → ∃ k : ℤ, Odd k ∧ e' = k • e := by
  obtain ⟨σ, hσ, h⟩ := exists_isSignedLowerMap_finger s
  refine ⟨σ, hσ, fun o o' => ?_⟩
  obtain ⟨e, he, hb, -⟩ := h o o'
  let : Unique (lowerImage.spinGenerators s) := ⟨⟨lowerTarget s⟩, eq_lowerTarget⟩
  exact ⟨e, he, hb, fun k => eq_zero_of_smul_eq_zero
    (c' := fun x y : lowerImage.spinGenerators s => discCount (X := baseSphere) lowerImage o'
      (complexStructurePath lowerImage.SymProduct) x.1 y.1)
    (fun x y => discCount_eq_zero_of_isPreconnected (X := baseSphere) one_pos
      isPreconnected_offCurves_lower.2 o' _ x.1 y.1) hb.2,
    fun _ he' => exists_odd_smul_of_isSignedLowerMap hσ he hb he'⟩

end StatementNotions

end
