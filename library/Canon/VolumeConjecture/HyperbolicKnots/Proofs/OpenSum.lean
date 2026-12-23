/-
Kashaev's invariants of a knot from the open vertex sum of a diagram.
-/
import Canon.Bridge.Proofs.KnotPolynomial.ColoredJones
import Canon.Bridge.Proofs.KnotPolynomial.DiagramOfLink
import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.Lemmas.ColoredJones.Tail.BracketVertexSum
import Canon.Lemmas.ColoredJones.Tail.CutArc
import Canon.Lemmas.ColoredJones.Tail.TailBracket
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.Links3.Proofs.ColoredJones.DownwardStateSum
import Canon.Lemmas.TwistKnots.TwistVector

/-!
# Kashaev's invariants from an open vertex sum

Let a knot have a diagram with a turning, and cut an arc of the diagram next to the outer face.  If
the sum of the weights of the states without strands on this arc is a Laurent polynomial in `q`, up
to a unit, then this is the coloured Jones polynomial of the knot, up to sign and a power of the
variable.  So Kashaev's invariant has the absolute value of the polynomial at a root of unity.

## Main results

* `KashaevVolumeConjecture.exists_eval₂_ofLink_eq`: the coloured Jones polynomial over Laurent
  series.
* `KashaevVolumeConjecture.exists_ofLink_eq_of_openSum`: the coloured Jones polynomial.
* `KashaevVolumeConjecture.norm_ofLink_eq_of_openSum`: Kashaev's invariant.
-/

open Finset LaurentPolynomial Diagram.PD CombinatorialMapB
open scoped Manifold

namespace KashaevVolumeConjecture

/-- The value of a circle is, up to sign, the quantum integer. -/
theorem loopWeight_eq_bracketQInt {K : Type*} [Field K] {η A : Kˣ} (hη : η ^ 4 = -A ^ 2) (N : ℕ) :
    (loopWeight η N : K) = (((-1) ^ (N : ℤ) : Kˣ) : K) *
      eval₂ (Int.castRingHom K) A (Canon.bracketQInt (N + 1 : ℕ)) := by
  rw [Published3.Links.DownwardStateSum.loopWeight_eq rfl hη,
    LinkPoly.bracketQInt_eq_coloredJones_roundCircle, LinkPoly.coloredJones_roundCircle, map_sum]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  rw [eval₂_T, ← zpow_mul]
  congr 2
  push_cast
  ring

/-- The sign and the power of the variable that correct the framing. -/
theorem framing_unit_eq {G : Type*} [CommGroup G] (a b : G) (N M c : ℕ) (w : ℤ) :
    (b ^ N * a⁻¹ ^ M) ^ w * b ^ (N * c) * b ^ (N : ℤ) =
      b ^ (N * w + N * c + N : ℤ) * a ^ (-(M * w) : ℤ) := by
  rw [mul_zpow, zpow_add, zpow_add, ← zpow_natCast b, ← zpow_natCast b, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, inv_zpow, zpow_neg, Nat.cast_mul]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- The quantum integers do not vanish. -/
theorem bracketQInt_succ_ne_zero (N : ℕ) : Canon.bracketQInt (N + 1 : ℕ) ≠ 0 := by
  intro h
  have h1 := congrArg (eval₂ (Int.castRingHom ℤ) 1) h
  rw [LinkPoly.bracketQInt_eq_coloredJones_roundCircle, LinkPoly.coloredJones_roundCircle, map_sum,
    map_zero] at h1
  simp only [eval₂_T, one_zpow, Units.val_one, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
  omega

variable {D : Diagram.PD} {o : D.Orientation}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {τ : D.Dart → ℤ}
  {v : D.Dart} {N : ℕ} {F : ℤ} {Z : ∀ (R : Type) [CommRing R], Rˣ → R}

/-- The open vertex sum may be cut at the other end of the arc. -/
theorem sum_vertexWeight_edge {L : Type*} [CommRing L] {η A : Lˣ} {φ : PowerSeries ℤ →+* L}
    (hη : (η : L) ^ 4 = -(A : L) ^ 2) (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Lˣ) : L))
    (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ)
    (hv : cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ) v = 4) :
    ∑ c ∈ (D.vertexStates N).filter (fun c => c v = 0), D.vertexWeight η A φ τ N c =
      ((η ^ (-8 * N : ℤ) : Lˣ) : L) * ∑ c ∈ (D.vertexStates N).filter (fun c => c (D.edge v) = 0),
        D.vertexWeight η A φ τ N c := by
  have h1 := D.sum_vertexWeight_fibre η A φ N hη hφ hτ hv le_rfl
  have h2 : (D.vertexStates N).filter (fun c => c (D.edge v) = 0) =
      (D.vertexStates N).filter fun c => c v = N := filter_congr fun c hc => by
    have := (D.mem_vertexStates.1 hc).1 v
    omega
  rw [h2, h1, ← mul_assoc, ← Units.val_mul, ← zpow_add, show -8 * (N : ℤ) + 8 * N = 0 by ring,
    zpow_zero, Units.val_one, one_mul]

/-- Laurent polynomials are determined by their value at a variable of the Laurent series. -/
theorem eval₂_laurentSeries_injective {A : (LaurentSeries ℂ)ˣ}
    (hA : ∀ n : ℤ, ((A ^ n : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
      HahnSeries.single (-2 * n) 1) :
    Function.Injective (eval₂ (Int.castRingHom (LaurentSeries ℂ)) A) := fun f g h => by
  ext k
  have h1 := LinkPoly.coeff_eval₂_single_neg_two A hA f k
  rw [h, LinkPoly.coeff_eval₂_single_neg_two A hA g k] at h1
  exact_mod_cast h1.symm

/-- The coloured Jones polynomial of a knot over Laurent series is the open vertex sum of a diagram,
up to a unit. -/
theorem exists_eval₂_ofLink_eq (hD : D.IsDiagramOfSphere o K) (hl : D.loops = 0)
    (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ)
    (hv : cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ) v = 4)
    {η A : (LaurentSeries ℂ)ˣ} {φ : PowerSeries ℤ →+* LaurentSeries ℂ} (hη : η ^ 4 = -A ^ 2)
    (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ))
    (hA : ∀ n : ℤ, ((A ^ n : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
      HahnSeries.single (-2 * n) 1) :
    ∃ s e : ℤ, eval₂ (Int.castRingHom (LaurentSeries ℂ)) A (ColoredJones.ofLink K (N + 1)) =
      (((-1) ^ s * A ^ e * η ^ (4 * N : ℤ) : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) *
        ∑ c ∈ (D.vertexStates N).filter (fun c => c v = 0), D.vertexWeight η A φ τ N c := by
  have h1 := LinkPoly.eval₂_coloredJones A D o (N + 1)
  have h0 := (map_ne_zero_iff _ (eval₂_laurentSeries_injective hA)).2 (bracketQInt_succ_ne_zero N)
  have hη' : (η : LaurentSeries ℂ) ^ 4 = -(A : LaurentSeries ℂ) ^ 2 := by
    simpa using congrArg Units.val hη
  have hb := multiBracketAt_chebyshevS_eq_vertexSum D hη hφ hτ N
  rw [D.vertexSum_eq_loopWeight_mul η A φ N hη' hφ hτ hv, hl, pow_zero, mul_one] at hb
  rw [LinkPoly.coloredJonesAt_eq_multiBracketAt,
    ColoredJones.coloredJones_eq_bracketQInt_mul_ofLink_of_isDiagramOfSphere hD, map_mul,
    show ((N + 1 : ℕ) : ℤ) - 1 = N by push_cast; ring, hb, loopWeight_eq_bracketQInt hη] at h1
  refine ⟨N * D.writhe o + N * Fintype.card D.Component + N,
    -(((N + 1) ^ 2 - 1 : ℕ) * D.writhe o), mul_left_cancel₀ h0 ?_⟩
  have h2 := congrArg Units.val (framing_unit_eq A (-1) N ((N + 1) ^ 2 - 1)
    (Fintype.card D.Component) (D.writhe o))
  have h3 : (((-1 : (LaurentSeries ℂ)ˣ) ^ (N * Fintype.card D.Component) : (LaurentSeries ℂ)ˣ) :
      LaurentSeries ℂ) = (-1) ^ (N * Fintype.card D.Component) := by
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [h1, Units.val_mul, ← h2]
  simp only [Units.val_mul, h3, Nat.add_sub_cancel]
  ring

/-- **The coloured Jones polynomial of a knot** is the open vertex sum of a diagram, up to sign and
a power of the variable. -/
theorem exists_ofLink_eq_of_openSum (hD : D.IsDiagramOfSphere o K) (hl : D.loops = 0)
    (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ)
    (hv : cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ) v = 4)
    (hZ : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : Rˣ),
      f (Z R q) = Z S (Units.map (f : R →* S) q))
    (h : ∀ {L : Type} [Field L] {η A : Lˣ} {φ : PowerSeries ℤ →+* L}, η ^ 4 = -A ^ 2 →
      φ PowerSeries.X = ((A ^ (-4 : ℤ) : Lˣ) : L) →
        ∑ c ∈ (D.vertexStates N).filter (fun c => c v = 0), D.vertexWeight η A φ τ N c =
          ((η ^ (-4 * N : ℤ) * A ^ F : Lˣ) : L) * Z L (A ^ (-4 : ℤ))) :
    ∃ s e : ℤ, ColoredJones.ofLink K (N + 1) =
      (((-1) ^ s * (isUnit_T (R := ℤ) 1).unit ^ e : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        Z ℤ[T;T⁻¹] ((isUnit_T (R := ℤ) 1).unit ^ (-4 : ℤ)) := by
  obtain ⟨η, A, φ, hη, hφ, hA, -⟩ := LinkPoly.exists_turn_data
  obtain ⟨s, e, h1⟩ := exists_eval₂_ofLink_eq (N := N) hD hl hτ hv hη hφ hA
  set E := eval₂ (Int.castRingHom (LaurentSeries ℂ)) A with hE
  have hAt : Units.map (E : ℤ[T;T⁻¹] →* LaurentSeries ℂ) (isUnit_T (R := ℤ) 1).unit = A :=
    Units.ext (by
      change E (T 1) = _
      rw [hE, eval₂_T, zpow_one])
  have h2 (u : ℤ[T;T⁻¹]ˣ) : E (u : ℤ[T;T⁻¹]) =
      (Units.map (E : ℤ[T;T⁻¹] →* LaurentSeries ℂ) u : LaurentSeries ℂ) := rfl
  have h3 : Units.map (E : ℤ[T;T⁻¹] →* LaurentSeries ℂ) (-1) = -1 := Units.ext (by simp)
  refine ⟨s, e + F, eval₂_laurentSeries_injective hA ?_⟩
  rw [← hE, h1, h hη hφ, map_mul E, hZ, h2, map_mul, map_zpow, map_zpow, map_zpow, hAt, h3,
    ← mul_assoc, ← Units.val_mul, neg_mul, zpow_neg, mul_assoc (_ * _), mul_inv_cancel_left,
    mul_assoc, ← zpow_add]

/-- **Kashaev's invariant of a knot** has the absolute value of the open vertex sum of a diagram at
the first root of unity. -/
theorem norm_ofLink_eq_of_openSum (hD : D.IsDiagramOfSphere o K) (hl : D.loops = 0)
    (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ)
    (hv : cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ) v = 4)
    (hZ : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q : Rˣ),
      f (Z R q) = Z S (Units.map (f : R →* S) q))
    (h : ∀ {L : Type} [Field L] {η A : Lˣ} {φ : PowerSeries ℤ →+* L}, η ^ 4 = -A ^ 2 →
      φ PowerSeries.X = ((A ^ (-4 : ℤ) : Lˣ) : L) →
        ∑ c ∈ (D.vertexStates N).filter (fun c => c v = 0), D.vertexWeight η A φ τ N c =
          ((η ^ (-4 * N : ℤ) * A ^ F : Lˣ) : L) * Z L (A ^ (-4 : ℤ)))
    {q : ℂˣ} (hq : (q : ℂ) = TwistKnots.unitRoot (N + 1)) :
    ‖Kashaev.ofLink K (N + 1)‖ = ‖Z ℂ q‖ := by
  obtain ⟨s, e, h3⟩ := exists_ofLink_eq_of_openSum hD hl hτ hv hZ h
  rw [Kashaev.ofLink_eq_eval₂_ofLink K N.succ_ne_zero, Nat.succ_eq_add_one, h3]
  set ζ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (N + 1 : ℕ) / 4))
    (Complex.exp_ne_zero _) with hζ
  set E := eval₂ (Int.castRingHom ℂ) ζ with hE
  have ht : Units.map (E : ℤ[T;T⁻¹] →* ℂ) (isUnit_T (R := ℤ) 1).unit = ζ :=
    Units.ext (by
      change E (T 1) = _
      rw [hE, eval₂_T, zpow_one])
  have hn1 : ‖(ζ : ℂ)‖ = 1 := by
    rw [hζ, Units.val_mk0, show 2 * Real.pi * Complex.I / (N + 1 : ℕ) / 4 =
      ((2 * Real.pi / (N + 1 : ℕ) / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h4 : ζ ^ (-4 : ℤ) = Units.map (starRingEnd ℂ : ℂ →* ℂ) q := by
    ext
    change _ = (starRingEnd ℂ) (q : ℂ)
    rw [hq, TwistKnots.unitRoot, ← Complex.exp_conj, Units.val_zpow_eq_zpow_val, hζ, Units.val_mk0,
      ← Complex.exp_int_mul]
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    push_cast
    ring_nf
  have h5 (u : ℤ[T;T⁻¹]ˣ) : E (u : ℤ[T;T⁻¹]) = (Units.map (E : ℤ[T;T⁻¹] →* ℂ) u : ℂ) := rfl
  rw [map_mul, hZ, h5, map_mul, map_zpow, map_zpow, map_zpow, ht, h4, ← hZ,
    norm_mul, Complex.norm_conj, Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, norm_zpow, norm_zpow, hn1]
  simp

end KashaevVolumeConjecture
