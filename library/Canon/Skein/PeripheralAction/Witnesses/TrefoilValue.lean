/-
The longitude of the left trefoil on the empty skein.
-/
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.Skein.PeripheralAction.EmptyValue
import Canon.Lemmas.WRT.BracketTools

/-!
# The left trefoil in colour two

The longitude of the left trefoil, applied to the empty skein and read in the 3-sphere, is the
bracket of the trefoil with the writhe of its diagram removed: `(A² + A⁻²) (A¹⁶ - A¹² - A⁴)`.

## Main results

* `Skein.multiBracketAt_trefoilCode_X`: the bracket of the standard code.
* `Skein.inclusion_collarAction_longitude_leftTrefoil`: the value.
-/

open Polynomial Metric
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace Skein

/-- The bracket of the standard code of the left trefoil, coloured by its core. -/
theorem multiBracketAt_trefoilCode_X {S : Type*} [CommRing S] [Nontrivial S] (a : Sˣ) :
    LinkPoly.multiBracketAt a (Diagram.Example.trefoilCode true) (fun _ => (X : S[X])) =
      (-(a : S) ^ 2 - ((a⁻¹ : Sˣ) : S) ^ 2) *
        ((a : S) ^ 7 - (a : S) ^ 3 - ((a⁻¹ : Sˣ) : S) ^ 5) := by
  obtain ⟨e, r, h⟩ := (Diagram.PD.iso_iff _ _).1 (Diagram.Example.trefoilCode true).cable_one_iso
  have h1 := LinkPoly.multiBracketAt_monomial a (Diagram.Example.trefoilCode true) (fun _ => 1)
  simp only [pow_one] at h1
  rw [h1, LinkPoly.bracketAt_eq_of_isIsoVia _ h, LinkPoly.bracketAt_eq_sum_stateProfile,
    show LinkPoly.stateProfile (Diagram.Example.trefoilCode true) =
        {(0, 3), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (3, 2)} from
      Diagram.PD.trefoilCode_profile,
    show (Diagram.Example.trefoilCode true).numCrossings = 3 from rfl]
  have hxy : (a : S) * ((a⁻¹ : Sˣ) : S) = 1 := by simp
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  linear_combination (3 * (a : S) * ((a⁻¹ : Sˣ) : S) ^ 4 - (a : S) ^ 2 * ((a⁻¹ : Sˣ) : S) ^ 5 +
    4 * (a : S) ^ 3 * ((a⁻¹ : Sˣ) : S) ^ 2 - 3 * (a : S) ^ 4 * ((a⁻¹ : Sˣ) : S) ^ 3 +
    (a : S) ^ 5 - 2 * (a : S) ^ 6 * ((a⁻¹ : Sˣ) : S)) * hxy

/-- The longitude of the left trefoil on the empty skein, read in the sphere. -/
theorem inclusion_collarAction_longitude_leftTrefoil {R : Type*} [CommRing R] {A : Rˣ}
    {T : Knot.Tube Knot.leftTrefoil.toSphere} (hT : T.IsZeroFramed)
    (h : IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens Knot.leftTrefoil.toSphere.complement)
      (tubeCollar T)) :
    inclusionToSphere Knot.leftTrefoil.toSphere R A
        (collarAction h R A (aeval (torusThreaded R A (0, 1)) (Chebyshev.S R ((1 : ℕ) : ℤ)))
          (KnotSkeinModule.empty Knot.leftTrefoil.toSphere R A)) =
      (((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) * ((A : R) ^ 16 - (A : R) ^ 12 - (A : R) ^ 4)) •
        SphereSkeinModule.empty R A := by
  obtain ⟨φ, ε, -, hφ, -⟩ :=
    SkeinModule.exists_linearEquiv_sphere (Manifold.sphereOrientation 3) A
  refine φ.injective ?_
  rw [map_smul, show φ (SphereSkeinModule.empty R A) = 1 from hφ, smul_eq_mul, mul_one]
  have hd := Diagram.PD.isDiagramOf_trefoilCode_leftTrefoil
  obtain ⟨D, ⟨comp, par, hP⟩, L', hL', hD⟩ := id hd
  let e₀ : (Diagram.Example.trefoilCode true).Component ≃ Fin 1 :=
    Fintype.equivFinOfCardEq (by decide)
  let f : ℤ[T;T⁻¹] →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) A
  set t : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
  have hf : f (t : ℤ[T;T⁻¹]) = (A : R) := by
    rw [IsUnit.unit_spec]
    show LaurentPolynomial.eval₂ (Int.castRingHom R) A (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  have hv := inclusion_collarAction_chebyshevS_empty h hT hL'.toSphere hP e₀ hD rfl f hf
    φ.toLinearMap hφ 1
  rw [Nat.cast_one, LinearEquiv.coe_coe] at hv
  rw [Nat.cast_one, hv]
  have hw : LinkPoly.KauffmanDescent.selfWrithe (Diagram.Example.trefoilCode true) = -3 := by
    have : Subsingleton (Diagram.Example.trefoilCode true).Component := e₀.subsingleton
    rw [LinkPoly.KauffmanDescent.selfWrithe_eq _ (Diagram.Example.trefoilCodeOrientation true),
      ← Diagram.Example.writhe_trefoilCode.1]
    exact Finset.sum_congr rfl fun c _ => if_pos (Subsingleton.elim _ _)
  have hX : (Chebyshev.S ℤ[T;T⁻¹] 1) = X := Chebyshev.S_one ..
  have hinv : f ((t⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = ((A⁻¹ : Rˣ) : R) := by
    have h1 : f ((t⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * A = 1 := by
      rw [← hf, ← map_mul, Units.inv_mul, map_one]
    calc f ((t⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
          f ((t⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * A * ((A⁻¹ : Rˣ) : R) := by
            rw [Units.mul_inv_cancel_right]
      _ = _ := by rw [h1, one_mul]
  rw [hw, hX, multiBracketAt_trefoilCode_X, neg_neg, zpow_ofNat]
  simp only [map_mul, map_sub, map_pow, map_neg, map_one, Units.val_pow_eq_pow_val, Units.val_mul,
    Units.val_neg, Units.val_one,
    show f ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = (A : R) from hf,
    show f (((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((A⁻¹ : Rˣ) : R) from hinv]
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  linear_combination (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) * (A : R) ^ 4) *
    (((A : R) * ((A⁻¹ : Rˣ) : R)) ^ 4 + ((A : R) * ((A⁻¹ : Rˣ) : R)) ^ 3 +
      ((A : R) * ((A⁻¹ : Rˣ) : R)) ^ 2 + ((A : R) * ((A⁻¹ : Rˣ) : R)) + 1) * hab

end Skein

end
