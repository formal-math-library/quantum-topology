/-
Tests for the invariant `θ_p` of a framed link.
-/
import Canon.Published3.WRT.Theta
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.FramedUnlink
import Canon.Lemmas.Inertia.Reindex
import Canon.Lemmas.WRT.ChebyshevSumOdd
import Canon.Lemmas.WRT.Crossingless
import Canon.Lemmas.WRT.LinkSumUnique
import Canon.Lemmas.WRT.LinkValue
import Canon.Lemmas.WRT.SO3PairTools
import Canon.Lemmas.WRT.WittenValue
import Canon.WRT.SO3Pair

/-!
# Tests for the invariant `θ_p`

* For even `p = 2r` it is the `SU(2)` invariant of the library at the level `r`, for odd `p` the
  `SO(3)` invariant.
* Values: the unknot with framing `±1`, a surgery link of the 3-sphere, has the value `1`, the
  unknot with framing `0`, a surgery link of `S¹ × S²`, the value `-p / (A² - A⁻²)²`.
* Every framed link has exactly one value for every `p ≥ 3`, and none has one for `p < 3`.
-/

noncomputable section

namespace Published3.WRT

open Diagram
open scoped Manifold ContDiff

/-! ### The two parities -/

/-- Property. For `p = 2r`, `r ≥ 2`, the number `θ_p` of a framed diagram is the invariant of
Reshetikhin and Turaev of level `r`. -/
theorem thetaValue_two_mul {K : Type*} [Field K] {r : ℕ} (hr : 2 ≤ r) (A : Kˣ) (D : PD)
    (o : D.Orientation) (f : D.Component → ℤ) :
    thetaValue (2 * r) A D o f = _root_.WRT.diagramInvariant A r D o f := by
  rw [thetaValue, _root_.WRT.diagramInvariant, if_neg (by omega),
    show (2 * r - 1) / 2 = r - 1 by omega]

/-- Property. For `p = 2r`, `r ≥ 2`, the values of `θ_p` on a framed link are those of the
invariant of Reshetikhin and Turaev of level `r`. -/
theorem isThetaValue_two_mul_iff {n r : ℕ} (hr : 2 ≤ r) (A : ℂˣ)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : ℂ) :
    IsThetaValue (2 * r) A L z ↔ _root_.WRT.IsLinkValue r A L z := by
  rw [_root_.WRT.isLinkValue_iff_of_two_le hr, IsThetaValue, and_iff_right (by omega)]
  simp only [thetaValue_two_mul hr]

/-- Property. For every `p` the number `θ_p` of a framed diagram is that of the `SO(3)` formula for
pairs when all components are surgery components; for odd `p` this is the `SO(3)` invariant. -/
theorem thetaValue_eq_so3PairDiagramValue (p : ℕ) (A : ℂˣ) (D : PD) (o : D.Orientation)
    (f : D.Component → ℤ) :
    thetaValue p A D o f = _root_.WRT.so3PairDiagramValue p A D o f fun _ => true := by
  rw [thetaValue, _root_.WRT.so3PairDiagramValue,
    Matrix.posInertia_map_intCast_eq_of_equiv (Equiv.subtypeUnivEquiv fun _ => rfl)
      ((_root_.WRT.framedLinkingMatrix D o f).submatrix
        (Subtype.val : {a : D.Component // (fun _ => true) a = true} → _) Subtype.val)
      (_root_.WRT.framedLinkingMatrix D o f) fun _ _ => rfl,
    Matrix.negInertia_map_intCast_eq_of_equiv (Equiv.subtypeUnivEquiv fun _ => rfl)
      ((_root_.WRT.framedLinkingMatrix D o f).submatrix
        (Subtype.val : {a : D.Component // (fun _ => true) a = true} → _) Subtype.val)
      (_root_.WRT.framedLinkingMatrix D o f) fun _ _ => rfl]
  simp only [if_true]
  rfl

/-! ### Values on framed unlinks -/

/-- Value. On a diagram without crossings, which draws an unlink, the number is the product over the
components `c` of `⟨Ω_p⟩` on the unknot with framing `f c`, divided by `⟨Ω_p⟩_{U₊}` for every
positive and by `⟨Ω_p⟩_{U₋}` for every negative framing. -/
theorem thetaValue_of_numCrossings_eq_zero {K : Type*} [Field K] (p : ℕ) (A : Kˣ) (D : PD)
    (o : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0) :
    thetaValue p A D o f =
      (∏ c, _root_.WRT.colouredStabilizer A (Finset.range ((p - 1) / 2)) (f c)) /
        (_root_.WRT.colouredStabilizer A (Finset.range ((p - 1) / 2)) 1 ^
            Fintype.card {c // 0 < f c} *
          _root_.WRT.colouredStabilizer A (Finset.range ((p - 1) / 2)) (-1) ^
            Fintype.card {c // f c < 0}) := by
  have hM : _root_.WRT.framedLinkingMatrix D o f =
      Matrix.of fun a b => if a = b then f a else 0 := by
    ext a b
    simp [_root_.WRT.framedLinkingMatrix, D.linking_of_numCrossings_eq_zero o h]
  rw [thetaValue, _root_.WRT.colouredSum_of_numCrossings_eq_zero A _ D o f h, hM,
    Matrix.posInertia_map_intCast_of_diag, Matrix.negInertia_map_intCast_of_diag]

/-- Value. The unknot with framing `n` has the number `⟨Ω_p⟩_{U_n}`, divided by `⟨Ω_p⟩_{U₊}` for
positive `n` and by `⟨Ω_p⟩_{U₋}` for negative `n`. -/
theorem thetaValue_unknot {K : Type*} [Field K] (p : ℕ) (A : Kˣ) (o : Example.unknot.Orientation)
    (n : ℤ) :
    thetaValue p A Example.unknot o (fun _ => n) =
      _root_.WRT.colouredStabilizer A (Finset.range ((p - 1) / 2)) n /
        (_root_.WRT.colouredStabilizer A (Finset.range ((p - 1) / 2)) 1 ^ (if 0 < n then 1 else 0) *
          _root_.WRT.colouredStabilizer A (Finset.range ((p - 1) / 2)) (-1) ^
            (if n < 0 then 1 else 0)) := by
  have hcard : Fintype.card Example.unknot.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  rw [thetaValue_of_numCrossings_eq_zero p A _ o _ rfl, Finset.prod_const, Finset.card_univ, hcard,
    pow_one]
  congr 3 <;> split_ifs with h0 <;> simp [h0, hcard]

/-- Property. At `A = exp(π i / p)`, `p ≥ 3`, the brackets of the unknots with framing `1` and `-1`
coloured by `Ω_p` are not zero. -/
theorem colouredStabilizer_ne_zero {p : ℕ} (h3 : 3 ≤ p) (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / p)) :
    _root_.WRT.colouredStabilizer A (Finset.range ((p - 1) / 2)) 1 ≠ 0 ∧
      _root_.WRT.colouredStabilizer A (Finset.range ((p - 1) / 2)) (-1) ≠ 0 := by
  rcases Nat.even_or_odd' p with ⟨r, rfl | rfl⟩
  · have hr : 2 ≤ r := by omega
    have h4 : IsPrimitiveRoot (A : ℂ) (4 * r) := by
      have h := Complex.isPrimitiveRoot_exp (4 * r) (by omega)
      have e : 2 * Real.pi * Complex.I / ((4 * r : ℕ) : ℂ) =
          Real.pi * Complex.I / ((2 * r : ℕ) : ℂ) := by
        have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        push_cast
        field_simp
        ring
      rwa [e, ← hA] at h
    rw [show (2 * r - 1) / 2 = r - 1 by omega]
    exact ⟨_root_.WRT.colouredStabilizer_one_ne_zero A hr h4,
      _root_.WRT.colouredStabilizer_neg_one_ne_zero A hr h4⟩
  · exact _root_.WRT.colouredStabilizer_half_ne_zero ⟨r, rfl⟩ h3 A hA

/-- Value. At `A = exp(π i / p)`, `p ≥ 3`, the unknots with framing `1` and `-1`, surgery links of
the 3-sphere, have the value `1`. -/
theorem isThetaValue_unknot_one {p : ℕ} (h3 : 3 ≤ p) (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / p)) :
    IsThetaValue p A ⟨(Knot.unlink 1).toSphere, fun _ => 1⟩ 1 ∧
      IsThetaValue p A ⟨(Knot.unlink 1).toSphere, fun _ => -1⟩ 1 := by
  obtain ⟨h1, h2⟩ := colouredStabilizer_ne_zero h3 A hA
  let o : Example.unknot.Orientation := Example.unlinkOrientation 1 fun _ => true
  refine ⟨⟨h3, Example.unknot, o, fun _ => 1, PD.isFramedDiagramOfSphere_unknot 1 o, ?_⟩,
    ⟨h3, Example.unknot, o, fun _ => -1, PD.isFramedDiagramOfSphere_unknot (-1) o, ?_⟩⟩
  · rw [thetaValue_unknot]
    simp [h1]
  · rw [thetaValue_unknot]
    simp [h2]

/-- Value. At a primitive `2p`-th root of unity `A`, `p ≥ 3`, the unknot with framing `0`, a surgery
link of `S¹ × S²`, has the value `-p / (A² - A⁻²)²`. -/
theorem isThetaValue_unknot_zero {p : ℕ} (h3 : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    IsThetaValue p A ⟨(Knot.unlink 1).toSphere, fun _ => 0⟩
      (-p / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2) := by
  let o : Example.unknot.Orientation := Example.unlinkOrientation 1 fun _ => true
  refine ⟨h3, Example.unknot, o, fun _ => 0, PD.isFramedDiagramOfSphere_unknot 0 o, ?_⟩
  have key : ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 *
      _root_.WRT.colouredStabilizer A (Finset.range ((p - 1) / 2)) 0 = -p := by
    rcases Nat.even_or_odd' p with ⟨r, rfl | rfl⟩
    · rw [show (2 * r - 1) / 2 = r - 1 by omega,
        _root_.WRT.sq_mul_colouredStabilizer_zero A (by omega) (by rwa [← mul_assoc] at hA)]
      push_cast
      ring
    · rw [_root_.WRT.colouredStabilizer_zero_eq_sum]
      exact _root_.WRT.sq_mul_sum_eval_S_sq_of_odd hA ⟨r, rfl⟩ h3 (Units.mul_inv A)
  have h0 : ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 ≠ 0 := by
    intro h
    rw [h, zero_mul, eq_comm, neg_eq_zero, Nat.cast_eq_zero] at key
    omega
  rw [thetaValue_unknot, div_eq_iff h0, ← key]
  simp [mul_comm]

/-! ### Existence of values -/

/-- Property. Every framed link of the 3-sphere has a value of `θ_p` for every `p ≥ 3`. -/
theorem exists_isThetaValue {n p : ℕ} (h3 : 3 ≤ p) (A : ℂˣ)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ z, IsThetaValue p A L z := by
  obtain ⟨D, o, f, h⟩ := _root_.WRT.exists_isFramedDiagramOfSphere L
  exact ⟨_, h3, D, o, f, h, rfl⟩

/-- Property. A framed link has at most one value: the number does not depend on the diagram. -/
theorem isThetaValue_unique {n p : ℕ} {A : ℂˣ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {z z' : ℂ}
    (h : IsThetaValue p A L z) (h' : IsThetaValue p A L z') : z = z' := by
  obtain ⟨-, D, o, f, hD, rfl⟩ := h
  obtain ⟨-, D', o', f', hD', rfl⟩ := h'
  obtain ⟨h1, h2⟩ := _root_.WRT.inertia_framedLinkingMatrix_eq hD hD'
  rw [thetaValue, thetaValue, h1, h2, _root_.WRT.colouredSum_eq_of_framedDiagrams A _ hD hD']

/-- Non-example. There is no value for `p < 3`. -/
theorem not_isThetaValue {n p : ℕ} (h3 : p < 3) (A : ℂˣ)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : ℂ) :
    ¬ IsThetaValue p A L z :=
  fun h => absurd h.1 (by omega)

end Published3.WRT

end
