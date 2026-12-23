/-
Tests of the action of the symmetric quantum torus at the boundary of a knot complement.
-/
import Canon.Skein.PeripheralAction
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Skein.CharacterRing.Isomorphism
import Canon.Lemmas.Skein.CharacterRing.SignAssembly
import Canon.Lemmas.Skein.CollarSlopeCore
import Canon.Lemmas.Skein.CollarUnionHom
import Canon.Lemmas.CharacterVariety.GroupSkein
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.MeridianOperator.Existence
import Canon.Lemmas.Skein.MeridianOperator.TubeIndependence
import Canon.Lemmas.Skein.KnotPairing.Pairing
import Canon.Lemmas.Skein.PeripheralAction.Existence
import Canon.Lemmas.Skein.PeripheralAction.Reversal
import Canon.Skein.PeripheralAction.Witnesses.TrefoilValue
import Canon.Lemmas.Skein.TorusGenerators
import Canon.Lemmas.Skein.UnknotComplement.PositiveCollar

/-!
# Tests of the peripheral action

Every knot has exactly one peripheral action; it sends `e (m, l) + e (-m, -l)` to the curve
`(m, l)_T`, so the first coordinate adds a meridian, and for the great circle at `A = -1` the second
coordinate,
the null-homologous longitude, acts as the scalar `±2`. The action satisfies the relations of
Bullock and Przytycki, the cubic one included, and ignores the orientation of the knot. The skein
module of the 3-sphere is free on the empty link, which the inclusion of a knot complement reaches
from the empty link; it carries the meridian to `-(A² + A⁻²)` and the longitude of the left trefoil
to `(A² + A⁻²) (A¹⁶ - A¹² - A⁴)`.
-/

noncomputable section

namespace Skein

open scoped Manifold ContDiff
open Metric

namespace PeripheralActionTests

variable {R : Type*} [CommRing R] {A : Rˣ}

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {e : (Circle × Circle) × ℝ → M}

/-- A threaded element acts as its curve on the boundary torus. -/
theorem peripheralAction_threaded (h : IsCollarOfEnd Surface.torusOrientation o e) (p l : ℤ) :
    peripheralAction h R A (QuantumTorus.threaded A detForm (p, l)) =
      collarAction h R A (torusThreaded R A (p, l)) := by
  show collarAction h R A ((torusIdentification R A).symm _) = _
  rw [← torusIdentification_torusThreaded, AlgEquiv.symm_apply_apply]

/-- The values on the curves determine the action. -/
theorem eq_peripheralAction (h : IsCollarOfEnd Surface.torusOrientation o e)
    (φ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[R] Module.End R (SkeinModule o R A))
    (hφ : ∀ z, φ (torusIdentification R A z) = collarAction h R A z) :
    φ = peripheralAction h R A := AlgHom.ext fun w => by
  obtain ⟨z, rfl⟩ := (torusIdentification R A).surjective w
  rw [hφ]
  show _ = collarAction h R A ((torusIdentification R A).symm _)
  rw [AlgEquiv.symm_apply_apply]

/-- The hyperelliptic involution of the torus, which inverts both circles, induces the identity
of its skein algebra. -/
theorem mapAlgEquiv_inversion (hdet : (-1 : ℤ) * -1 - 0 * 0 = 1)
    (hΦ : Surface.torusOrientation.Preserves Surface.torusOrientation
      (Torus.linDiffeomorph hdet)) (x : SkeinAlgebra Surface.torusOrientation R A) :
    SkeinAlgebra.mapAlgEquiv (R := R) (A := A) (Torus.linDiffeomorph hdet) hΦ x = x := by
  have key : ∀ p q : ℤ, IsCoprime p q →
      SkeinAlgebra.mapAlgEquiv (R := R) (A := A) (Torus.linDiffeomorph hdet) hΦ
        (torusThreaded R A (p, q)) = torusThreaded R A (p, q) := fun p q hpq => by
    rw [SkeinAlgebra.mapAlgEquiv_apply,
      ← mk_ofSet_torusCurve_prod_Icc R A hpq (by norm_num : (-1 : ℝ) < 1)]
    refine SkeinModule.map_prodMap_id_mk_of_coe_eq (Torus.linDiffeomorph hdet).contMDiff
      (Torus.linDiffeomorph hdet).injective hΦ ?_
    rw [coe_ofSet_torusCurve_prod_Icc hpq (by norm_num : (-1 : ℝ) < 1), Set.prodMap_image_prod,
      Set.image_id]
    congr 1
    refine Eq.trans ?_ (Torus.linMap_image_range_slopeMap (-1) 0 0 (-1) p q).symm
    rw [show -1 * p + 0 * q = -p by ring, show 0 * p + -1 * q = -q by ring]
    exact (Torus.range_slopeMap_neg p q).symm
  have hx : x ∈ Algebra.adjoin R ({torusThreaded R A (0, 1), torusThreaded R A (1, 0),
      torusThreaded R A (1, 1)} : Set (SkeinAlgebra Surface.torusOrientation R A)) := by
    rw [adjoin_torusThreaded_eq_top]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl | rfl
    · exact key 0 1 isCoprime_one_right
    · exact key 1 0 isCoprime_one_left
    · exact key 1 1 isCoprime_one_left
  | algebraMap r => exact AlgEquiv.commutes _ r
  | add y z _ _ hy hz => rw [map_add, hy, hz]
  | mul y z _ _ hy hz => rw [map_mul, hy, hz]

/-- Reversing the knot turns both circles of the collar over; the action stays the same, so the
module does not depend on an orientation of the knot. -/
theorem peripheralAction_inversion (h : IsCollarOfEnd Surface.torusOrientation o e)
    (hdet : (-1 : ℤ) * -1 - 0 * 0 = 1) :
    ∃ h' : IsCollarOfEnd Surface.torusOrientation o
        (e ∘ Prod.map (Torus.linDiffeomorph hdet) (id : ℝ → ℝ)),
      peripheralAction h' R A = peripheralAction h R A := by
  have hΦ : Surface.torusOrientation.Preserves Surface.torusOrientation
      (Torus.linDiffeomorph hdet) :=
    Surface.preserves_torusOrientation_linMap (by norm_num)
  refine ⟨h.comp_prodMap _ hΦ, eq_peripheralAction h _ fun z => ?_⟩
  show collarAction (h.comp_prodMap _ hΦ) R A ((torusIdentification R A).symm _) = _
  rw [AlgEquiv.symm_apply_apply, h.collarAction_comp_prodMap R A (Torus.linDiffeomorph hdet) hΦ,
    mapAlgEquiv_inversion hdet hΦ]

end General

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Every knot has a peripheral action: some zero-framed tube gives a compatible collar. -/
theorem exists_isKnotPeripheralAction
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (R : Type*) [CommRing R]
    (A : Rˣ) : ∃ ρ, IsKnotPeripheralAction (R := R) K A ρ :=
  Skein.exists_isKnotPeripheralAction K R A

/-- For every peripheral action the first coordinate adds a meridian, whatever the tube. -/
theorem isMeridianOperator_of_isKnotPeripheralAction {ρ}
    (hρ : IsKnotPeripheralAction (R := R) K A ρ) :
    IsMeridianOperator K ((Manifold.sphereOrientation 3).restrictOpens K.complement) A
      (ρ (QuantumTorus.threaded A detForm (1, 0))) := by
  obtain ⟨T, -, h, rfl⟩ := hρ
  rw [peripheralAction_threaded]
  exact isMeridianOperator_collarAction h R A

/-- All peripheral actions of a knot act alike in the first coordinate. -/
theorem apply_meridian_eq {ρ ρ'} (hρ : IsKnotPeripheralAction (R := R) K A ρ)
    (hρ' : IsKnotPeripheralAction (R := R) K A ρ') :
    ρ (QuantumTorus.threaded A detForm (1, 0)) = ρ' (QuantumTorus.threaded A detForm (1, 0)) :=
  (isMeridianOperator_iff.1 (isMeridianOperator_of_isKnotPeripheralAction hρ)).trans
    (isMeridianOperator_iff.1 (isMeridianOperator_of_isKnotPeripheralAction hρ')).symm

/-- A knot has only one peripheral action: it does not depend on the zero-framed tube. -/
theorem eq_of_isKnotPeripheralAction {ρ ρ'} (hρ : IsKnotPeripheralAction (R := R) K A ρ)
    (hρ' : IsKnotPeripheralAction (R := R) K A ρ') : ρ = ρ' :=
  hρ.unique hρ'

/-- Every knot has exactly one peripheral action. -/
theorem existsUnique_isKnotPeripheralAction
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (R : Type*) [CommRing R]
    (A : Rˣ) : ∃! ρ, IsKnotPeripheralAction (R := R) K A ρ :=
  Skein.existsUnique_isKnotPeripheralAction K R A

/-- The meridian moves the empty link to a class other than zero and itself. -/
theorem meridian_empty_ne
    {ρ} (hρ : IsKnotPeripheralAction K (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit ρ) :
    ρ (QuantumTorus.threaded _ detForm (1, 0))
        (KnotSkeinModule.empty K (LaurentPolynomial ℂ) (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit)
        ≠ 0 ∧
      ρ (QuantumTorus.threaded _ detForm (1, 0))
        (KnotSkeinModule.empty K (LaurentPolynomial ℂ) (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit)
        ≠ KnotSkeinModule.empty K _ _ := by
  have hμ := isMeridianOperator_of_isKnotPeripheralAction hρ
  obtain ⟨T, hT⟩ := FramedLink.exists_tube_disjoint (K := K) (∅ : FramedLink (𝓡 3) K.complement)
  have hπ : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨L', hL', hn⟩ :=
    FramedLink.exists_union_meridianBand T 0 one_pos hπ (∅ : FramedLink (𝓡 3) K.complement) hT
  unfold KnotSkeinModule.empty
  rw [hμ T 1 ∅ L' one_pos hπ hT hL']
  exact ⟨SkeinModule.mk_ne_zero_laurent _ _ rfl L',
    SkeinModule.mk_ne_mk_laurent _ _ rfl (by omega)⟩

/-- An action in which the meridian acts by zero is no peripheral action. -/
theorem not_isKnotPeripheralAction_of_meridian_eq_zero {ρ}
    (h0 : ρ (QuantumTorus.threaded _ detForm (1, 0)) = 0) :
    ¬ IsKnotPeripheralAction (R := LaurentPolynomial ℂ) K
      (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit ρ := fun hρ =>
  (meridian_empty_ne hρ).1 (by rw [h0]; rfl)

theorem neg_two_mul_eq_smul {V : Type*} [CommRing V] [Algebra ℂ V] (v : V) :
    -2 * v = (-2 : ℂ) • v := by
  rw [Algebra.smul_def, map_neg, map_ofNat]

/-- For the great circle at `A = -1` the longitude is null-homologous: it acts as the value
`-2` of a trivial circle. A tube with another framing would give a nonconstant polynomial in the
meridian. -/
theorem longitude_greatCircle
    {ρ} (hρ : IsKnotPeripheralAction Knot.SphereTube.greatCircle (-1 : ℂˣ) ρ) :
    ∀ x, ρ (QuantumTorus.threaded (-1 : ℂˣ) detForm (0, 1)) x = (-2 : ℂ) • x := by
  obtain ⟨T, hT, h, rfl⟩ := hρ
  have : ConnectedSpace Knot.SphereTube.greatCircle.complement :=
    have := Knot.SphereTube.greatCircle.pathConnectedSpace_complement_knot
    inferInstance
  obtain ⟨L, c, hL, hcores, hc⟩ :=
    h.exists_hasCores_map_torusThreaded ℂ (-1 : ℂˣ) (p := 0) (q := 1) isCoprime_one_right
  obtain ⟨e, he⟩ := exists_linearEquiv_groupSkeinAlgebra
    ((Manifold.sphereOrientation 3).restrictOpens Knot.SphereTube.greatCircle.complement)
    finrank_euclideanSpace_fin (c 1)
  set g := FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c)) with hg
  have hg1 : g = 1 := by
    refine (Knot.SphereTube.groupEquiv (c 1)).injective ?_
    refine (Knot.SphereTube.groupEquiv_parallel_of_isZeroFramed T hT _ fun s => ?_).trans
      (MonoidHom.map_one (Knot.SphereTube.groupEquiv (c 1)).toMonoidHom).symm
    show ((c (Circle.exp (2 * Real.pi * s)) : Knot.SphereTube.greatCircle.complement) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
    rw [hc, coe_tubeCollar]
    simp only [zpow_zero, zpow_one, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
      Circle.coe_one]
    exact T.apply_arg_exp 0 _ _
  have hrep : FundamentalGroup.RepresentsLoop g c :=
    ⟨Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl g⟩
  have heL := he 1 L _ hcores (fun _ => g) fun _ => hrep
  rw [Fin.prod_univ_one, hg1, CharacterVariety.GroupSkeinAlgebra.of_one] at heL
  have hU := SkeinModule.isUnionAlgebra_of_forall_eq_prod (c 1)
    (fun γ => -CharacterVariety.GroupSkeinAlgebra.of ℂ γ) he
  intro x
  rw [peripheralAction_threaded]
  have key : ∀ m, collarAction h ℂ (-1 : ℂˣ) (torusThreaded ℂ (-1) (0, 1)) m = (-2 : ℂ) • m :=
    fun m => e.injective <| by
      have h1 := SkeinModule.IsUnionHom.map_collarAction hU h (torusThreaded ℂ (-1) (0, 1)) m
      rw [hL] at h1
      refine h1.trans ?_
      rw [LinearEquiv.coe_coe, heL, e.map_smul]
      exact neg_two_mul_eq_smul _
  exact key x

/-- Along the collar of any zero-framed tube of the great circle the longitude acts at `A = -1`
as `-2`, and over the Laurent polynomials the meridian moves the empty link to a class other than
zero and itself. -/
theorem peripheralAction_greatCircle (T : Knot.Tube Knot.SphereTube.greatCircle)
    (hT : T.IsZeroFramed)
    (h : IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens Knot.SphereTube.greatCircle.complement)
      (tubeCollar T)) :
    (∀ x, peripheralAction h ℂ (-1) (QuantumTorus.threaded (-1 : ℂˣ) detForm (0, 1)) x =
        (-2 : ℂ) • x) ∧
      let A := (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit
      peripheralAction h (LaurentPolynomial ℂ) A (QuantumTorus.threaded A detForm (1, 0))
          (KnotSkeinModule.empty _ _ A) ≠ 0 ∧
        peripheralAction h (LaurentPolynomial ℂ) A (QuantumTorus.threaded A detForm (1, 0))
          (KnotSkeinModule.empty _ _ A) ≠ KnotSkeinModule.empty _ _ A :=
  ⟨longitude_greatCircle ⟨T, hT, h, rfl⟩, meridian_empty_ne ⟨T, hT, h, rfl⟩⟩

/-- The unknot at every `A`, as the sign representation has it: the longitude sends the empty link
to `-(A² + A⁻²)` times itself, the curve `(1, 1)` to `-A⁻³` times the meridian, and the powers of
the meridian on the empty link are independent. -/
theorem greatCircle_values {ρ}
    (hρ : IsKnotPeripheralAction (R := R) Knot.SphereTube.greatCircle A ρ) :
    ρ (QuantumTorus.threaded A detForm (0, 1)) (KnotSkeinModule.empty _ R A) =
        -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • KnotSkeinModule.empty _ R A) ∧
      ρ (QuantumTorus.threaded A detForm (1, 1)) (KnotSkeinModule.empty _ R A) =
        (-((A⁻¹ : Rˣ) : R) ^ 3) •
          ρ (QuantumTorus.threaded A detForm (1, 0)) (KnotSkeinModule.empty _ R A) ∧
      LinearIndependent R fun k : ℕ =>
        (ρ (QuantumTorus.threaded A detForm (1, 0)) ^ k) (KnotSkeinModule.empty _ R A) := by
  obtain ⟨T, hT, h, hval⟩ := UnknotComplement.exists_positive_collar_values
  obtain rfl := hρ.unique ⟨T, hT, h, rfl⟩
  obtain ⟨h01, h11, hli⟩ := hval R A
  refine ⟨(LinearMap.congr_fun (peripheralAction_threaded h 0 1) _).trans h01, ?_, ?_⟩
  · refine (LinearMap.congr_fun (peripheralAction_threaded h 1 1) _).trans (h11.trans ?_)
    exact congrArg _ (LinearMap.congr_fun (peripheralAction_threaded h 1 0) _).symm
  · rw [peripheralAction_threaded h 1 0]
    exact hli

/-- The same values along a collar: for some zero-framed tube of the great circle the action
`peripheralAction` has them at every `A`. -/
theorem exists_peripheralAction_values :
    ∃ T : Knot.Tube Knot.SphereTube.greatCircle, T.IsZeroFramed ∧
      ∃ h : IsCollarOfEnd Surface.torusOrientation
          ((Manifold.sphereOrientation 3).restrictOpens Knot.SphereTube.greatCircle.complement)
          (tubeCollar T),
        ∀ (R : Type*) [CommRing R] (A : Rˣ),
          peripheralAction h R A (QuantumTorus.threaded A detForm (0, 1))
              (KnotSkeinModule.empty _ R A) =
              -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • KnotSkeinModule.empty _ R A) ∧
            peripheralAction h R A (QuantumTorus.threaded A detForm (1, 1))
              (KnotSkeinModule.empty _ R A) = (-((A⁻¹ : Rˣ) : R) ^ 3) •
                peripheralAction h R A (QuantumTorus.threaded A detForm (1, 0))
                  (KnotSkeinModule.empty _ R A) := by
  obtain ⟨T, hT, h, hval⟩ := UnknotComplement.exists_positive_collar_values
  refine ⟨T, hT, h, fun R _ A => ⟨?_, ?_⟩⟩
  · exact (LinearMap.congr_fun (peripheralAction_threaded h 0 1) _).trans (hval R A).1
  · refine (LinearMap.congr_fun (peripheralAction_threaded h 1 1) _).trans
      ((hval R A).2.1.trans ?_)
    exact congrArg _ (LinearMap.congr_fun (peripheralAction_threaded h 1 0) _).symm

/-- The mirrored convention fails: over `ℂ[A^{±1}]` the curve `(1, 1)` does not act on the empty
link of the unknot as `-A³` times the meridian. -/
theorem greatCircle_not_mirrored {ρ}
    (hρ : IsKnotPeripheralAction Knot.SphereTube.greatCircle
      (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit ρ) :
    ρ (QuantumTorus.threaded _ detForm (1, 1)) (KnotSkeinModule.empty _ (LaurentPolynomial ℂ) _) ≠
      (-(((LaurentPolynomial.isUnit_T (R := ℂ) 1).unit : (LaurentPolynomial ℂ)ˣ) :
          LaurentPolynomial ℂ) ^ 3) •
        ρ (QuantumTorus.threaded _ detForm (1, 0))
          (KnotSkeinModule.empty _ (LaurentPolynomial ℂ) _) := by
  intro e
  obtain ⟨-, h11, hli⟩ := greatCircle_values hρ
  set A := (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit
  rw [h11] at e
  have hinj := hli.smul_left_injective 1
  have h0 : (-((A⁻¹ : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) ^ 3) =
      -((A : LaurentPolynomial ℂ) ^ 3) := hinj (by simp only [pow_one]; exact e)
  have h6 := congrArg (fun r => LaurentPolynomial.eval₂ (RingHom.id ℂ)
    (Units.mk0 2 two_ne_zero) (r * (A : LaurentPolynomial ℂ) ^ 3)) h0
  simp only [neg_mul, ← mul_pow, Units.inv_mul, one_pow, map_neg, map_one, map_pow] at h6
  simp [A, LaurentPolynomial.eval₂_T] at h6
  norm_num at h6

/-- The longitude on the core of the complement of the unknot: `y x ∅ = -(A⁴ + A⁻⁴) x ∅`. -/
theorem greatCircle_longitude_meridian {ρ}
    (hρ : IsKnotPeripheralAction (R := R) Knot.SphereTube.greatCircle A ρ) :
    ρ (QuantumTorus.threaded A detForm (0, 1))
        (ρ (QuantumTorus.threaded A detForm (1, 0)) (KnotSkeinModule.empty _ R A)) =
      (-((A : R) ^ 4 + ((A⁻¹ : Rˣ) : R) ^ 4)) •
        ρ (QuantumTorus.threaded A detForm (1, 0)) (KnotSkeinModule.empty _ R A) := by
  obtain ⟨T, hT, h, hval⟩ := UnknotComplement.exists_positive_collar_values
  obtain rfl := hρ.unique ⟨T, hT, h, rfl⟩
  obtain ⟨h01, h11, -⟩ := hval R A
  rw [peripheralAction_threaded h 0 1, peripheralAction_threaded h 1 0]
  refine (UnknotComplement.torusAction_meridian_core R A (collarAction h R A) _ h01 h11).trans ?_
  congr 1
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  linear_combination ((A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 2 + (A : R) * ((A⁻¹ : Rˣ) : R) + 1) * hab
    - ((A : R) * ((A⁻¹ : Rˣ) : R) + 1) * hab

/-- The relations of Bullock and Przytycki, for any action of the symmetric part, of `x`, `y` and
`z` of slope `(1, 1)`: `[x, y] = (A² - A⁻²) z`, `[z, x] = (A² - A⁻²) y` and
`[y, z] = (A² - A⁻²) x`, where `[a, b] = A a b - A⁻¹ b a`. -/
theorem relations_of_algHom {N : Type*} [AddCommGroup N] [Module R N]
    (ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[R] Module.End R N) :
    let x := ρ (QuantumTorus.threaded A detForm (1, 0))
    let y := ρ (QuantumTorus.threaded A detForm (0, 1))
    let z := ρ (QuantumTorus.threaded A detForm (1, 1))
    (A : R) • (x * y) - ((A⁻¹ : Rˣ) : R) • (y * x) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • z ∧
      (A : R) • (z * x) - ((A⁻¹ : Rˣ) : R) • (x * z) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • y ∧
      (A : R) • (y * z) - ((A⁻¹ : Rˣ) : R) • (z * y) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • x := by
  have key : ∀ a b : ℤ × ℤ, a.1 * b.2 - a.2 * b.1 = 1 →
      (A : R) • (QuantumTorus.threaded A detForm a * QuantumTorus.threaded A detForm b) -
        ((A⁻¹ : Rˣ) : R) • (QuantumTorus.threaded A detForm b * QuantumTorus.threaded A detForm a) =
      ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • QuantumTorus.threaded A detForm (a + b) := by
    intro a b hab
    have h1 : detForm a b = 1 := hab
    have h2 : detForm b a = -1 := by
      show b.1 * a.2 - b.2 * a.1 = -1
      linear_combination -hab
    rw [QuantumTorus.threaded_mul_threaded, QuantumTorus.threaded_mul_threaded, h1, h2, neg_neg,
      zpow_one, zpow_neg, zpow_one, add_comm b a, ← neg_sub a b, QuantumTorus.threaded_neg]
    module
  have hm : ∀ a b : ℤ × ℤ, a.1 * b.2 - a.2 * b.1 = 1 →
      (A : R) • (ρ (QuantumTorus.threaded A detForm a) * ρ (QuantumTorus.threaded A detForm b)) -
        ((A⁻¹ : Rˣ) : R) •
          (ρ (QuantumTorus.threaded A detForm b) * ρ (QuantumTorus.threaded A detForm a)) =
      ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • ρ (QuantumTorus.threaded A detForm (a + b)) :=
    fun a b hab => by
      rw [← map_mul, ← map_mul, ← map_smul, ← map_smul, ← map_sub, ← map_smul, key a b hab]
  refine ⟨hm (1, 0) (0, 1) rfl, ?_, ?_⟩
  · have := hm (1, 1) (-1, 0) rfl
    rwa [show ((-1, 0) : ℤ × ℤ) = -(1, 0) from rfl, QuantumTorus.threaded_neg,
      show ((1, 1) + -(1, 0) : ℤ × ℤ) = (0, 1) from rfl] at this
  · have := hm (0, 1) (-1, -1) rfl
    rwa [show ((-1, -1) : ℤ × ℤ) = -(1, 1) from rfl, QuantumTorus.threaded_neg,
      show ((0, 1) + -(1, 1) : ℤ × ℤ) = -(1, 0) from rfl, QuantumTorus.threaded_neg] at this

/-- The relations of Bullock and Przytycki for the meridian `x`, the longitude `y` and the curve
`z` of slope `(1, 1)` of a knot. -/
theorem peripheralAction_relations {T : Knot.Tube K}
    (h : IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T)) :
    let ρ := peripheralAction h R A
    let x := ρ (QuantumTorus.threaded A detForm (1, 0))
    let y := ρ (QuantumTorus.threaded A detForm (0, 1))
    let z := ρ (QuantumTorus.threaded A detForm (1, 1))
    (A : R) • (x * y) - ((A⁻¹ : Rˣ) : R) • (y * x) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • z ∧
      (A : R) • (z * x) - ((A⁻¹ : Rˣ) : R) • (x * z) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • y ∧
      (A : R) • (y * z) - ((A⁻¹ : Rˣ) : R) • (z * y) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • x :=
  relations_of_algHom (peripheralAction h R A)

/-- The cubic relation of Bullock and Przytycki, for any action of the symmetric part:
`A² x² + A⁻² y² + A² z² - A x y z = 2 (A² + A⁻²)`. -/
theorem cubic_relation_of_algHom {N : Type*} [AddCommGroup N] [Module R N]
    (ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[R] Module.End R N) :
    let x := ρ (QuantumTorus.threaded A detForm (1, 0))
    let y := ρ (QuantumTorus.threaded A detForm (0, 1))
    let z := ρ (QuantumTorus.threaded A detForm (1, 1))
    (A : R) ^ 2 • (x * x) + ((A⁻¹ : Rˣ) : R) ^ 2 • (y * y) + (A : R) ^ 2 • (z * z) -
        (A : R) • (x * y * z) =
      algebraMap R (Module.End R N) (2 * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) := by
  let t := fun v : ℤ × ℤ => QuantumTorus.threaded A detForm v
  have key : (A : R) ^ 2 • (t (1, 0) * t (1, 0)) + ((A⁻¹ : Rˣ) : R) ^ 2 • (t (0, 1) * t (0, 1)) +
      (A : R) ^ 2 • (t (1, 1) * t (1, 1)) - (A : R) • (t (1, 0) * t (0, 1) * t (1, 1)) =
      algebraMap R _ (2 * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) := by
    simp only [t, QuantumTorus.threaded_mul_threaded, add_mul, smul_mul_assoc]
    simp only [show detForm ((1, 0) : ℤ × ℤ) (1, 0) = 0 from rfl,
      show detForm ((0, 1) : ℤ × ℤ) (0, 1) = 0 from rfl,
      show detForm ((1, 1) : ℤ × ℤ) (1, 1) = 0 from rfl,
      show detForm ((1, 0) : ℤ × ℤ) (0, 1) = 1 from rfl,
      show ((1, 0) : ℤ × ℤ) + (1, 0) = (2, 0) from rfl,
      show ((0, 1) : ℤ × ℤ) + (0, 1) = (0, 2) from rfl,
      show ((1, 1) : ℤ × ℤ) + (1, 1) = (2, 2) from rfl,
      show ((1, 0) : ℤ × ℤ) + (0, 1) = (1, 1) from rfl,
      show ((1, 0) : ℤ × ℤ) - (0, 1) = (1, -1) from rfl,
      show detForm ((1, -1) : ℤ × ℤ) (1, 1) = 2 from rfl,
      show ((1, -1) : ℤ × ℤ) + (1, 1) = (2, 0) from rfl,
      show ((1, -1) : ℤ × ℤ) - (1, 1) = -(0, 2) from rfl, sub_self, QuantumTorus.threaded_neg,
      QuantumTorus.threaded_zero, neg_zero, zpow_zero, zpow_one, zpow_neg, Units.val_one, one_smul]
    rw [Algebra.algebraMap_eq_smul_one, show ((A ^ (2 : ℤ) : Rˣ) : R) = (A : R) ^ 2 by
      rw [zpow_ofNat, Units.val_pow_eq_pow_val], show (((A ^ (2 : ℤ))⁻¹ : Rˣ) : R) =
      ((A⁻¹ : Rˣ) : R) ^ 2 by rw [zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val],
      show (2 : QuantumTorus.symmetricSubalgebra A detForm) = (2 : R) • 1 by
        rw [two_smul, one_add_one_eq_two]]
    have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
    match_scalars <;>
      first
        | ring1
        | linear_combination (-(A : R) ^ 2) * hab
        | linear_combination (-((A⁻¹ : Rˣ) : R) ^ 2) * hab
  have h := congrArg ρ key
  simpa only [t, map_sub, map_add, map_smul, map_mul, AlgHom.commutes] using h

/-- The cubic relation holds on every knot complement. -/
theorem peripheralAction_cubic_relation {T : Knot.Tube K}
    (h : IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T)) :
    let ρ := peripheralAction h R A
    let x := ρ (QuantumTorus.threaded A detForm (1, 0))
    let y := ρ (QuantumTorus.threaded A detForm (0, 1))
    let z := ρ (QuantumTorus.threaded A detForm (1, 1))
    (A : R) ^ 2 • (x * x) + ((A⁻¹ : Rˣ) : R) ^ 2 • (y * y) + (A : R) ^ 2 • (z * z) -
        (A : R) • (x * y * z) =
      algebraMap R _ (2 * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) :=
  cubic_relation_of_algHom (peripheralAction h R A)

/-- Read in the 3-sphere the meridian is a trivial circle beside the link. -/
theorem inclusionToSphere_meridian {ρ} (hρ : IsKnotPeripheralAction (R := R) K A ρ)
    (v : KnotSkeinModule K R A) :
    inclusionToSphere K R A (ρ (QuantumTorus.threaded A detForm (1, 0)) v) =
      -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • inclusionToSphere K R A v) := by
  obtain ⟨T, -, h, rfl⟩ := hρ
  have h0 := inclusion_peripheralAction_meridian h R A 0 v
  rw [Polynomial.Chebyshev.S_zero, map_one, map_one, Module.End.one_apply, Module.End.one_apply]
    at h0
  rw [h0, ← neg_smul, mul_zero, zero_add, zpow_neg, zpow_ofNat, ← inv_pow,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

/-- The reversed knot has the same action, read through the equality of the two complements. -/
theorem peripheralAction_reverse {ρ ρ'} (hρ : IsKnotPeripheralAction (R := R) K A ρ)
    (hρ' : IsKnotPeripheralAction (R := R) K.reverse A ρ')
    (hc : ∀ x, x ∈ K.reverse.complement → x ∈ K.complement)
    (w : QuantumTorus.symmetricSubalgebra A detForm) (v : KnotSkeinModule K.reverse R A) :
    SkeinModule.map ((Manifold.sphereOrientation 3).restrictOpens K.reverse.complement)
        ((Manifold.sphereOrientation 3).restrictOpens K.complement) R A
        (fun x => ⟨x.1, hc x.1 x.2⟩) (ρ' w v) =
      ρ w (SkeinModule.map ((Manifold.sphereOrientation 3).restrictOpens K.reverse.complement)
        ((Manifold.sphereOrientation 3).restrictOpens K.complement) R A
        (fun x => ⟨x.1, hc x.1 x.2⟩) v) :=
  hρ.map_reverse hρ' hc w v

/-- The trefoil: read in the 3-sphere its longitude is not that of the unknot. -/
theorem inclusionToSphere_longitude_leftTrefoil {ρ}
    (hρ : IsKnotPeripheralAction (R := R) Knot.leftTrefoil.toSphere A ρ) :
    inclusionToSphere Knot.leftTrefoil.toSphere R A
        (ρ (QuantumTorus.threaded A detForm (0, 1)) (KnotSkeinModule.empty _ R A)) =
      (((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) * ((A : R) ^ 16 - (A : R) ^ 12 - (A : R) ^ 4)) •
        SphereSkeinModule.empty R A := by
  obtain ⟨T, hT, h, rfl⟩ := hρ
  have h1 := inclusion_collarAction_longitude_leftTrefoil (R := R) (A := A) hT h
  rw [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.aeval_X] at h1
  rw [peripheralAction_threaded]
  exact h1

/-- The skein module of the 3-sphere is free on the empty link. -/
theorem exists_linearEquiv_sphereSkeinModule (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : SphereSkeinModule R A ≃ₗ[R] R, e (SphereSkeinModule.empty R A) = 1 := by
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (Manifold.sphereOrientation 3) A
  exact ⟨e, he⟩

/-- The inclusion sends the class of a framed link to that of its image. -/
theorem inclusionToSphere_mk (L : FramedLink (𝓡 3) K.complement)
    (L' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hL' : (L' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      Subtype.val '' (L : Set K.complement)) :
    inclusionToSphere K R A (SkeinModule.mk _ R A L) =
      SkeinModule.mk (Manifold.sphereOrientation 3) R A L' :=
  SkeinModule.map_mk_of_coe_eq contMDiff_subtype_val Subtype.val_injective
    (Manifold.Orientation.restrictOpens_preserves _ _) hL'

/-- The inclusion sends the empty link to the empty link, so it is onto and not zero. -/
theorem inclusionToSphere_empty :
    inclusionToSphere K R A (KnotSkeinModule.empty K R A) = SphereSkeinModule.empty R A :=
  inclusionToSphere_mk ∅ ∅ (by simp [FramedLink.coe_empty])

/-- Over a nontrivial ring the empty link is not zero in the module of a knot complement. -/
theorem empty_ne_zero [Nontrivial R] : KnotSkeinModule.empty K R A ≠ 0 := fun h => by
  obtain ⟨e, he⟩ := exists_linearEquiv_sphereSkeinModule R A
  have := congrArg (fun x => e (inclusionToSphere K R A x)) h
  simp only [inclusionToSphere_empty, he, map_zero] at this
  exact one_ne_zero this

end PeripheralActionTests

end Skein

end
