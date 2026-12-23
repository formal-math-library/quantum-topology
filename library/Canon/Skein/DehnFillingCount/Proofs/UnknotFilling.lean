/-
Skein modules and characters of the fillings of the unknot `T(2,1)`.
-/
import Canon.Bridge.Proofs.Skein.TorusKnotFilling
import Canon.CharacterVariety.Character
import Canon.Lemmas.CharacterVariety.FiniteCyclic
import Canon.Lemmas.FloerApplications.LensSpace.UnknotSurgery
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Lemmas.Manifold3.LensSpace.OrientedModel
import Canon.Lemmas.Manifold3.LensSpace.Projection
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.TorusKnotSurgery.ZeroFramedSphere
import Canon.Lemmas.Skein.ModuleBaseChange
import Canon.Skein.LensSpaceKBSM.Proofs.FreeBasis
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The fillings of `T(2,1)`

The knot `T(2,1)` is unknotted, so its filling of slope `p/q`, `p ≠ 0`, is a surgery on the great
circle, that is, a lens space of order `|p|`: its skein module over `ℚ(A)` has dimension
`⌊|p|/2⌋ + 1` by Hoste and Przytycki, and a cyclic group of order `|p|` has as many characters.

## Main results

* `Skein.Filling.exists_isLensSpaceProjection`: the filling is a lens space.
* `Skein.Filling.finrank_skeinModule_unknot_surgery`: dimension and number of characters.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Filling

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

variable {p q : ℤ} {h : Int.gcd 2 1 = 1} {T : Knot.Tube (Knot.torusKnot 2 1 h)}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] in
/-- The filling `p/q`, `p ≠ 0`, of `T(2,1)` is a lens space of order `|p|`. -/
theorem exists_isLensSpaceProjection (hpq : IsCoprime p q) (hp : p ≠ 0) (hT : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) :
    ∃ (r : ℤ) (π : _), Manifold3.IsLensSpaceProjection (M := M) (𝓡 3) p.natAbs r π := by
  obtain ⟨U, hU, hMU⟩ := hM.exists_of_isotopicB hT
    ((Knot.torusKnot_isotopic_swap 2 1 h (by decide)).trans
      (Knot.SphereTube.greatCircle_isotopic_torusKnot_one 2 (by decide)).symm)
  have hs : p.sign = 1 ∧ (p.natAbs : ℤ) = p ∨ p.sign = -1 ∧ (p.natAbs : ℤ) = -p := by
    rcases lt_or_gt_of_ne hp with h0 | h0
    · exact Or.inr ⟨Int.sign_eq_neg_one_of_neg h0, by omega⟩
    · exact Or.inl ⟨Int.sign_eq_one_of_pos h0, by omega⟩
  obtain ⟨N, _, _, _, o, hN⟩ := Manifold3.exists_isOrientedLensSpace (p := p.natAbs)
    (q := -(p.sign * q)) (Int.natAbs_pos.2 hp) (by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simpa [h1, h2] using hpq.neg_right
      · simpa [h1, h2] using hpq.neg_left)
  obtain ⟨φ, -⟩ := ((FarFloer.LensSpace.isOrientedDehnSurgery_tube_zero hN).neg_coefficients
    (p' := ![p]) (q' := ![q]) (Fin.forall_fin_one.2 (by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]))).exists_diffeomorph
    (hMU.of_isZeroFramed_sphere hU ((Knot.SphereTube.tube_isZeroFramed_iff 0).2 rfl)
      (Knot.SphereTube.preservesOrientation_tube 0))
  exact ⟨_, _, hN.2.choose_spec.1.comp_diffeomorph φ⟩

/-- The filling `p/q`, `p ≠ 0`, of `T(2,1)` has `⌊|p|/2⌋ + 1` characters, and its skein module over
`ℚ(A)` has this dimension. -/
theorem finrank_skeinModule_unknot_surgery (hpq : IsCoprime p q) (hp : p ≠ 0)
    (hT : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) (x : M) :
    (CharacterVariety.characterSet (FundamentalGroup M x)).Finite ∧
      FiniteDimensional (RatFunc ℚ)
        (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
      Module.finrank (RatFunc ℚ)
          (SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
        (CharacterVariety.characterSet (FundamentalGroup M x)).ncard ∧
      (CharacterVariety.characterSet (FundamentalGroup M x)).ncard = p.natAbs / 2 + 1 := by
  obtain ⟨q', π, hπ⟩ := exists_isLensSpaceProjection hpq hp hT hM
  have hn : 0 < p.natAbs := Int.natAbs_pos.2 hp
  -- the characters
  obtain ⟨e⟩ := hπ.nonempty_fundamentalGroup_mulEquiv hn x
  have : NeZero p.natAbs := ⟨hn.ne'⟩
  have : IsCyclic (FundamentalGroup M x) := isCyclic_of_surjective e.symm e.symm.surjective
  have : Finite (FundamentalGroup M x) := Finite.of_equiv _ e.symm.toEquiv
  have hc : (CharacterVariety.characterSet (FundamentalGroup M x)).ncard = p.natAbs / 2 + 1 := by
    rw [CharacterVariety.ncard_characterSet_of_isCyclic, hπ.card_fundamentalGroup hn x]
  -- the skein module
  have hcop := hπ.isCoprime hn
  obtain ⟨A, hA⟩ : ∃ A : (LaurentPolynomial ℤ)ˣ,
      (A : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 :=
    ⟨(LaurentPolynomial.isUnit_T 1).unit, IsUnit.unit_spec _⟩
  obtain ⟨hfree, hrank, -⟩ :=
    skeinModule_lensSpace_free_basis_proved oM p.natAbs q' hn hcop π hπ A hA
  have : Module.Finite (LaurentPolynomial ℤ) (SkeinModule oM (LaurentPolynomial ℤ) A) :=
    Module.finite_of_finrank_pos (by omega)
  let : Algebra (LaurentPolynomial ℤ) (RatFunc ℚ) :=
    (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero)).toAlgebra
  have hA' : Units.map (algebraMap (LaurentPolynomial ℤ) (RatFunc ℚ) :
      LaurentPolynomial ℤ →* RatFunc ℚ) A = Units.mk0 RatFunc.X RatFunc.X_ne_zero := by
    ext
    simp [hA, RingHom.algebraMap_toAlgebra]
  let ε := SkeinModule.baseChangeEquiv oM (LaurentPolynomial ℤ) A (RatFunc ℚ)
  rw [← hA']
  refine ⟨Set.finite_of_ncard_pos (by omega), Module.Finite.equiv ε, ?_, hc⟩
  rw [← ε.finrank_eq, Module.finrank_baseChange, hrank, hc]

end Skein.Filling
