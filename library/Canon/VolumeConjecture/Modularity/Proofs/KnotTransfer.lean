import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TableCases
import Canon.VolumeConjecture.Modularity.Proofs.CuspClosure
import Canon.VolumeConjecture.Modularity.Proofs.StatementAssembly
import Canon.VolumeConjecture.Modularity.Proofs.SummandRoots

/-!
# From one braid word to the knots that it presents

The values at the rational numbers depend only on the isotopy class of the knot, not on its
direction, and those of the mirror image are the conjugates.  So if the closures of one braid word
have expansions at every cusp and no zero, so has every knot that this word or its mirror word
presents.

## Main results

* `VolumeConjecture.ModularityAux.hasModularValues_of_isClosureKnot`
* `VolumeConjecture.ModularityAux.hasModularValues_of_sumAt`, `hasModularValues_of_conj_sumAt`:
  values that are a monomial times a sum of `DilogData`.
-/

noncomputable section

open scoped Manifold Real ComplexConjugate

open Complex LaurentPolynomial Metric

namespace VolumeConjecture.ModularityAux

open Expansion (kashaevValue IsClosureKnot SignedWord kashaevValue_of_isotopicB kashaevValue_reverse)
open Expansion.SignedWord

variable {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Knots with the same Kashaev invariants have the same values at all rational numbers. -/
theorem jonesValue_eq_of_kashaevValue_eq
    (h : ∀ N : ℕ, 1 ≤ N → kashaevValue K' N = kashaevValue K N) (x : ℚ) :
    jonesValue K' x = jonesValue K x := by
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨K₀', hK₀'⟩ := Knot.Link.exists_isotopic_toSphere K'
  obtain ⟨R, hR, hval⟩ := exists_eval₂_ofLink_eq_mem_rootAlgebra (N := x.den) hK₀.symm x.pos
  have e : (exp (-(2 * π * I) / x.den / 4) ^ 4)⁻¹ = Canon.QuantumDilog.root x.den := by
    rw [Canon.QuantumDilog.root, ← exp_nat_mul, ← exp_neg]
    ring_nf
  have h4 : exp (2 * π * I * x / 4) ^ 4 = exp (2 * π * I * x) := by
    rw [← exp_nat_mul]
    ring_nf
  rw [jonesValue, jonesValue, eval₂_ofLink_eq_of_mem_rootAlgebra hK₀'.symm x.pos hR
    ((h x.den x.pos).trans (by rw [kashaevValue, hval, Units.val_mk0, e]))
    (by rw [Units.val_mk0, h4]; exact isPrimitiveRoot_exp_rat x), hval]

/-- The mirror image has the conjugate values. -/
theorem jonesValue_mirror (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x : ℚ) :
    jonesValue K₀.mirror.toSphere x = conj (jonesValue K₀.toSphere x) := by
  obtain ⟨m, w, w₂, L₂, heq, hL₂, hiso⟩ := ColoredJones.exists_isClosure_mk K₀
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
    have := ColoredJones.one_le_of_isClosure (⟨w₂, L₂, heq, hL₂, hiso⟩ :
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀)
    omega⟩
  have h1 : Braid.IsClosure
      (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk (w₂.map fun y => (y.1, !y.2)))) K₀.mirror :=
    ⟨_, L₂.mirror, rfl, hL₂.mirror, Knot.Link.IsotopicB.mirror hiso⟩
  have h2 : Braid.IsClosure (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w₂)) K₀ :=
    ⟨w₂, L₂, rfl, hL₂, hiso⟩
  have hu : (Units.mk0 (exp (2 * π * I * x / 4)) (exp_ne_zero _))⁻¹ =
      Units.map (starRingEnd ℂ : ℂ →* ℂ)
        (Units.mk0 (exp (2 * π * I * x / 4)) (exp_ne_zero _)) := by
    refine Units.ext ?_
    simp [← exp_neg, ← exp_conj, map_ofNat, neg_div, conj_ofReal, ← ofReal_ratCast]
  rw [jonesValue, jonesValue,
    ColoredJones.ofLink_eq_invert_normalized h1 (Knot.Link.IsotopicB.refl _),
    ColoredJones.ofLink_eq_invert_normalized h2 (Knot.Link.IsotopicB.refl _),
    ColoredJones.normalized_mirror, eval₂_invert, hu, ColoredJones.eval₂_conj]

/-- Knots with equal values share the property. -/
theorem HasModularValues.congr (hK : HasModularValues K)
    (h : ∀ x, jonesValue K' x = jonesValue K x) : HasModularValues K' := by
  rwa [HasModularValues, funext h]

/-- The property depends only on the isotopy class. -/
theorem HasModularValues.of_isotopicB (hK : HasModularValues K) (h : K.IsotopicB K') :
    HasModularValues K' :=
  hK.congr (jonesValue_eq_of_kashaevValue_eq fun N _ => kashaevValue_of_isotopicB h N)

/-- Values that are a monomial times the sum of the data at `exp (-2πix)`. -/
theorem hasModularValues_of_sumAt {n : ℕ} {D : Expansion.DilogData n} {p : ℤ} {r : ℂ}
    (hval : ∀ x : ℚ, jonesValue K x =
      exp (2 * π * I * x) ^ p * sumAt D x.den (exp (-(2 * π * I * x))))
    (hr : HasCuspExpansion (fun x : ℚ => sumAt D x.den (exp (-(2 * π * I * x)))) r)
    (hne : ∀ q, 1 ≤ q → ∀ z : ℂ, IsPrimitiveRoot z q → sumAt D q z ≠ 0) :
    HasModularValues K := by
  refine ⟨r - 2 * π * I * p, ?_, fun x => ?_⟩
  · rw [show jonesValue K = fun x : ℚ =>
      exp (2 * π * I * p * x) * sumAt D x.den (exp (-(2 * π * I * x))) from funext fun x => by
        rw [hval x, ← exp_int_mul]; ring_nf]
    exact hr.exp_mul p
  · rw [hval x, exp_neg]
    exact mul_ne_zero (zpow_ne_zero _ (exp_ne_zero _))
      (hne _ x.pos _ (isPrimitiveRoot_exp_rat x).inv)

/-- Values that are a monomial times the sum of the data at `exp (2πix)`. -/
theorem hasModularValues_of_conj_sumAt {n : ℕ} {D : Expansion.DilogData n} {p : ℤ} {r : ℂ}
    (hval : ∀ x : ℚ, jonesValue K x =
      exp (2 * π * I * x) ^ p * sumAt D x.den (exp (2 * π * I * x)))
    (hr : HasCuspExpansion (fun x : ℚ => sumAt D x.den (exp (-(2 * π * I * x)))) r)
    (hne : ∀ q, 1 ≤ q → ∀ z : ℂ, IsPrimitiveRoot z q → sumAt D q z ≠ 0) :
    HasModularValues K := by
  have hc : ∀ x : ℚ, sumAt D x.den (exp (2 * π * I * x)) =
      conj (sumAt D x.den (exp (-(2 * π * I * x)))) := fun x => by
    rw [conj_sumAt, ← exp_conj]
    simp [map_ofNat, ← ofReal_ratCast, conj_ofReal]
  refine ⟨conj r - 2 * π * I * p, ?_, fun x => ?_⟩
  · rw [show jonesValue K = fun x : ℚ =>
      exp (2 * π * I * p * x) * conj (sumAt D x.den (exp (-(2 * π * I * x)))) from funext fun x => by
        rw [hval x, hc x, ← exp_int_mul]; ring_nf]
    exact hr.conj.exp_mul p
  · rw [hval x]
    exact mul_ne_zero (zpow_ne_zero _ (exp_ne_zero _)) (hne _ x.pos _ (isPrimitiveRoot_exp_rat x))

variable {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The property of a knot run backwards. -/
theorem HasModularValues.reverse (hK : HasModularValues K₀.toSphere) :
    HasModularValues K₀.reverse.toSphere :=
  hK.congr (jonesValue_eq_of_kashaevValue_eq fun _ hN => kashaevValue_reverse K₀ hN)

/-- The property of the mirror image. -/
theorem HasModularValues.mirror (hK : HasModularValues K₀.toSphere) :
    HasModularValues K₀.mirror.toSphere := by
  obtain ⟨r, hr, hne⟩ := hK
  refine ⟨conj r, ?_, fun x => ?_⟩
  · rw [funext (jonesValue_mirror K₀)]
    exact hr.conj
  · rw [jonesValue_mirror]
    simpa using hne x

/-- **One word serves its mirror and both directions.** -/
theorem hasModularValues_of_closure {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (hw : ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀ →
        HasModularValues L₀.toSphere)
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀ ∨
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk (w.map fun x => (x.1, !x.2)))) L₀)
    (hiso : L₀.toSphere.IsotopicB K ∨ L₀.toSphere.reverse.IsotopicB K) :
    HasModularValues K := by
  have hL : HasModularValues L₀.toSphere := by
    rcases h with h | h
    · exact hw _ h
    · rw [← Knot.Link.mirror_mirror L₀]
      exact (hw _ (Expansion.isClosure_mirror h)).mirror
  rcases hiso with hiso | hiso
  · exact hL.of_isotopicB hiso
  · rw [← Knot.Link.toSphere_reverse] at hiso
    exact hL.reverse.of_isotopicB hiso

/-- **A word with the property serves a word of the table**, if the code of the one is carried
to the code of the other, or of its mirror word, by a checked chain. -/
theorem hasModularValues_of_isClosureKnot
    {m m' : ℕ} {x : List (Fin (m - 1) × Bool)} {w : List (Fin (m' - 1) × Bool)}
    (hw : ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk w)) L₀ →
        HasModularValues L₀.toSphere)
    {V V' : SignedWord} {ms : List Move} (hx : IsClosureTarget V x)
    (hms : chainEnd? V ms = some V' ∨ (⟨V.word.reverse, V.signs⟩ : SignedWord).IsPlanarWord ∧
      chainEnd? ⟨V.word.reverse, V.signs⟩ ms = some V')
    (hV' : IsClosureTarget V' w ∨ IsClosureTarget V' (w.map fun y => (y.1, !y.2)))
    (hK : IsClosureKnot ⟨m, x⟩ K) : HasModularValues K := by
  have key : ∀ {w' : List (Fin (m' - 1) × Bool)},
      IsClosureTarget V' w' → IsClosureKnot ⟨m', w'⟩ K :=
    fun h => hms.elim (fun c => isClosureKnot_of_chainEnd? hx h c hK)
      fun c => Expansion.isClosureKnot_of_reverse hx h c.1 c.2 hK
  rcases hV' with h | h
  · obtain ⟨L₀, hL, hdir⟩ := key h
    exact hasModularValues_of_closure hw (.inl hL) hdir
  · obtain ⟨L₀, hL, hdir⟩ := key h
    exact hasModularValues_of_closure hw (.inr hL) hdir

end VolumeConjecture.ModularityAux

end
