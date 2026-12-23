/-
Tests for the invariant of Witten, Reshetikhin and Turaev of integral homology spheres.
-/
import Canon.WRT.HomologySphereValue
import Canon.WRT.Witnesses.TrefoilSurgery
import Canon.WRT.Unified.Sanity
import Canon.WRT.Invariant.Sanity
import Canon.Kirby.Surgery.Sanity
import Canon.Manifold3.HomologySphere.Sanity
import Canon.Lemmas.WRT.HomologySphereValue
import Canon.Lemmas.Braid.ClosureSurgeryMirror
import Canon.Lemmas.WRT.KnotLevelThree

/-!
# Tests for `WRT.IsHomologySphereValue`

* the 3-sphere has the value `1` at every root of unity, in particular `τ_r(S³) = 1` at
  `ζ_r = exp(2πi/r)`; three surgery presentations of the 3-sphere, the link without components
  and the unknot with framing `1` or `-1`, give this value `1`, for every fourth root of `ζ`
  that is a primitive `4r`-th root of unity;
* the results of surgery on the left-handed trefoil with framing `-1` (classically a surgery
  presentation of the Poincaré homology sphere `Σ(2, 3, 5)`, a fact that is not used here): they
  are integral homology spheres, and at the roots of unity `ζ` of order at most `5` they have
  the value `1 + ζ (1 + ζ) (1 - ζ³)`, the value there of the series (16.1) that the source gives
  for `Σ(2, 3, 5)`; so the value is `-1` at `ζ = i` and `ζ + ζ² - ζ⁴` at the primitive fifth
  roots of unity; every fourth root of `ζ` that is a primitive `4r`-th root of unity gives this
  number, so on these manifolds the choice of the fourth root does not show: two such fourth
  roots give one number, the four fourth roots `A`, `iA`, `-A`, `-iA` of `i` all give `-1`, and
  at the level `3` the framed trefoil has the value `1` and no other, for each fourth root and
  whatever diagram is used;
* the opposite orientation: such a manifold with the opposite orientation is a result of surgery
  on the right-handed trefoil with framing `1`, and at the primitive fifth roots of unity it has
  the complex conjugate of `ζ + ζ² - ζ⁴` as a value, which is another number;
* the Poincaré homology sphere as an orbit space of the unit quaternions has the value `1` at
  `ζ = 1`, where no surgery presentation is needed;
* no value: Euclidean space, the empty manifold, real projective space and `S¹ × S²`, which are
  not integral homology spheres, although `S¹ × S²` has values of the invariant of closed
  3-manifolds; a number `ζ` that is no root of unity, such as `2`; a transcendental number is
  never a value;
* at `ζ = 1` the value is `1` and no other, without any surgery; at `ζ = -1` the value is `1`
  and no other, for the results of surgery;
* at a root of unity of order `r ≥ 2` the values are those of the invariant of level `r` of
  closed 3-manifolds formed with the fourth roots of `ζ` that are primitive `4r`-th roots of
  unity; the fourth root may be the source's `ζ^{1/4} = -A` in place of `A`; at
  `ζ_r = exp(2πi/r)` the fourth root `exp(2πi/(4r))` may be taken;
* the values are algebraic numbers, they pass along orientation-preserving diffeomorphisms, and
  away from `ζ = 1` only results of surgery on framed links have one;
* on a manifold with a unified invariant in the Habiro ring, `WRT.IsUnifiedInvariant`, the
  evaluation of the unified invariant at a root of unity `ζ` is a value of `τ_ζ`; so it is `1`
  at `ζ = 1` and at `ζ = -1`, where `τ_ζ` has one value only.
-/

namespace WRT.HomologySphereValueSanity

open scoped Manifold ContDiff
open Metric Diagram

/-! ### Examples -/

/-- Example. The 3-sphere with its standard orientation has the value `1` at every root of
unity. -/
theorem isHomologySphereValue_sphere :
    ∀ ζ : ℂ, IsOfFinOrder ζ →
      WRT.IsHomologySphereValue ζ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) 1 :=
  fun _ hζ => WRT.isHomologySphereValue_sphere hζ

/-- Example. `τ_r(S³) = 1` for every `r ≥ 1`: the 3-sphere has the value `1` at
`ζ_r = exp(2πi/r)`. -/
theorem isHomologySphereValue_sphere_exp :
    ∀ r : ℕ, 1 ≤ r →
      WRT.IsHomologySphereValue (Complex.exp (2 * Real.pi * Complex.I / r))
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 1 := by
  intro r hr
  have h := Complex.isPrimitiveRoot_exp r (by omega)
  exact WRT.isHomologySphereValue_sphere
    (isOfFinOrder_iff_pow_eq_one.2 ⟨r, by omega, h.pow_eq_one⟩)

/-- Example. Three surgery presentations of the 3-sphere, one value: the 3-sphere is a result of
surgery on the framed link without components, on the unknot with framing `1` and on the unknot
with framing `-1`, and at every level `r ≥ 2`, for every primitive `4r`-th root of unity `A`,
each of these framed links has the value `1` of the surgery formula, the value of `τ_ζ(S³)` at
`ζ = A⁴`.  So on the 3-sphere neither these surgery links nor the fourth root of `ζ` show. -/
theorem isHomologySphereValue_sphere_of_unknot :
    ∀ (r : ℕ) (A : ℂˣ) (ε : ℤ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) → ε = 1 ∨ ε = -1 →
      (Kirby.IsSurgery
          (⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
        WRT.IsLinkValue r A
          (⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) 1) ∧
      (Kirby.IsSurgery
          (⟨(Knot.unlink 1).toSphere, fun _ => ε⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
        WRT.IsLinkValue r A
          (⟨(Knot.unlink 1).toSphere, fun _ => ε⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 1) ∧
      WRT.IsHomologySphereValue ((A : ℂ) ^ 4) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) 1 := by
  intro r A ε hr hA hε
  obtain ⟨hS, hL, hV⟩ := InvariantSanity.isValue_sphere_of_unknot r A ε hr hA hε
  exact ⟨⟨Kirby.isSurgery_sphere_of_fin_zero _, (WRT.isLinkValue_fin_zero_iff (by omega)).2 rfl⟩,
    ⟨hS, hL⟩, (WRT.isHomologySphereValue_sphere (ζ := 1) IsOfFinOrder.one).1,
    Or.inr ⟨r, A, hr, hA, rfl, hV⟩⟩

/-- Value. On a result of surgery on the left-handed trefoil with framing `-1` the choice of the
fourth root does not show at the levels `2 ≤ r ≤ 5`: for every primitive `4r`-th root of unity
`A`, the number `1 + ζ (1 + ζ) (1 - ζ³)` with `ζ = A⁴` is a value of the invariant of level `r`
formed with this `A`, and so a value of `τ_ζ`.  The number is a polynomial in `ζ`, so all the
fourth roots of `ζ` that are primitive `4r`-th roots of unity give the same one. -/
theorem isValue_of_isSurgery_leftTrefoil :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
      Kirby.IsSurgery
          (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o →
        ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → r ≤ 5 → IsPrimitiveRoot (A : ℂ) (4 * r) →
          WRT.IsValue r A M o
              (1 + (A : ℂ) ^ 4 * (1 + (A : ℂ) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 3)) ∧
            WRT.IsHomologySphereValue ((A : ℂ) ^ 4) M o
              (1 + (A : ℂ) ^ 4 * (1 + (A : ℂ) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 3)) := by
  intro M _ _ _ o hM r A h2 h5 hA
  have hZ := Kirby.SurgerySanity.isIntegralHomologySphere_of_framing _ M o hM (Or.inr rfl)
  have hD := TrefoilSurgeryWitness.isSurgeryDiagram_trefoilLeft hM
  have hζ : IsPrimitiveRoot ((A : ℂ) ^ 4) r := WRT.isPrimitiveRoot_pow_four (by omega) hA
  have key : WRT.IsValue r A M o
      (1 + (A : ℂ) ^ 4 * (1 + (A : ℂ) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 3)) := by
    refine (WRT.isValue_iff_isSurgeryDiagram h2).2 ⟨_, _, _, hD, Eq.symm ?_⟩
    interval_cases r
    · rw [WRT.diagramInvariant_two, hζ.eq_neg_one_of_two_right]
      norm_num
    · rw [TrefoilSurgeryWitness.diagramInvariant_three_trefoilLeft ℂ A hA, hζ.pow_eq_one]
      ring
    · have h2 : ((A : ℂ) ^ 4) ^ 2 = -1 :=
        (hζ.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right
      rw [TrefoilSurgeryWitness.diagramInvariant_four_trefoilLeft ℂ A hA]
      linear_combination (((A : ℂ) ^ 4) ^ 3 + ((A : ℂ) ^ 4) ^ 2 - (A : ℂ) ^ 4 - 2) * h2
    · rw [WRT.diagramInvariant_five_trefoilLeft ℂ A hA]
      linear_combination (1 : ℂ) * hζ.pow_eq_one
  exact ⟨key, hZ, Or.inr ⟨r, A, h2, hA, rfl, key⟩⟩

/-- Value. Two fourth roots, one number: on a result of surgery on the left-handed trefoil with
framing `-1`, if `A` and `A'` are primitive `4r`-th roots of unity with the same fourth power,
`2 ≤ r ≤ 5`, then one and the same number is a value of the invariant of level `r` formed with
`A` and a value of it formed with `A'`, and it is a value of `τ_ζ` at `ζ = A⁴`. -/
theorem isValue_of_pow_four_eq_of_isSurgery_leftTrefoil :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
      Kirby.IsSurgery
          (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o →
        ∀ (r : ℕ) (A A' : ℂˣ), 2 ≤ r → r ≤ 5 → IsPrimitiveRoot (A : ℂ) (4 * r) →
          IsPrimitiveRoot (A' : ℂ) (4 * r) → (A : ℂ) ^ 4 = (A' : ℂ) ^ 4 →
            ∃ t : ℂ, WRT.IsValue r A M o t ∧ WRT.IsValue r A' M o t ∧
              WRT.IsHomologySphereValue ((A : ℂ) ^ 4) M o t := by
  intro M _ _ _ o hM r A A' h2 h5 hA hA' h4
  have h := isValue_of_isSurgery_leftTrefoil M o hM r A h2 h5 hA
  have h' := (isValue_of_isSurgery_leftTrefoil M o hM r A' h2 h5 hA').1
  rw [← h4] at h'
  exact ⟨_, h.1, h', h.2⟩

/-- Value. The four fourth roots of `ζ = i`: if `A⁴ = i`, each of the numbers `A`, `iA`, `-A`
and `-iA` is a primitive sixteenth root of unity with fourth power `i`, and on a result of
surgery on the left-handed trefoil with framing `-1` the invariant of level `4` formed with each
of them has the value `-1`, the value of `τ_ζ` at `ζ = i`. -/
theorem isValue_four_of_isSurgery_leftTrefoil :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
      Kirby.IsSurgery
          (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o →
        ∀ A B : ℂˣ, (A : ℂ) ^ 4 = Complex.I →
          (B : ℂ) = A ∨ (B : ℂ) = Complex.I * A ∨ (B : ℂ) = -A ∨ (B : ℂ) = -(Complex.I * A) →
            IsPrimitiveRoot (B : ℂ) 16 ∧ (B : ℂ) ^ 4 = Complex.I ∧ WRT.IsValue 4 B M o (-1) ∧
              WRT.IsHomologySphereValue Complex.I M o (-1) := by
  intro M _ _ _ o hM A B hA hB
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have hB4 : (B : ℂ) ^ 4 = Complex.I := by
    rcases hB with h | h | h | h <;> rw [h]
    · exact hA
    · rw [mul_pow, hI4, one_mul, hA]
    · rw [Even.neg_pow (by decide), hA]
    · rw [Even.neg_pow (by decide), mul_pow, hI4, one_mul, hA]
  have hprim : IsPrimitiveRoot (B : ℂ) 16 := by
    have h16 : (B : ℂ) ^ 2 ^ (3 + 1) = 1 := by
      rw [show (2 : ℕ) ^ (3 + 1) = 4 * 4 by norm_num, pow_mul, hB4, hI4]
    have h8 : ¬ (B : ℂ) ^ 2 ^ 3 = 1 := by
      rw [show (2 : ℕ) ^ 3 = 4 * 2 by norm_num, pow_mul, hB4, Complex.I_sq]
      norm_num
    have hord := orderOf_eq_prime_pow h8 h16
    have := IsPrimitiveRoot.orderOf (B : ℂ)
    rwa [hord] at this
  have h := (isValue_of_isSurgery_leftTrefoil M o hM 4 B (by norm_num) (by norm_num) hprim).1
  have e : 1 + (B : ℂ) ^ 4 * (1 + (B : ℂ) ^ 4) * (1 - ((B : ℂ) ^ 4) ^ 3) = -1 := by
    rw [hB4]
    have hI := Complex.I_sq
    linear_combination (-(Complex.I ^ 3 + Complex.I ^ 2 - Complex.I - 2)) * hI
  rw [e] at h
  exact ⟨hprim, hB4, h,
    Kirby.SurgerySanity.isIntegralHomologySphere_of_framing _ M o hM (Or.inr rfl),
    Or.inr ⟨4, B, by norm_num, hprim, hB4, h⟩⟩

/-- Value. One value only, at the level `3`, on the surgery presentation by the left-handed
trefoil with framing `-1`: for every primitive twelfth root of unity `A`, the surgery formula
has the value `1` on this framed knot and no other, whatever diagram of the knot is used; and
`1` is a value of `τ_ζ` at `ζ = A⁴` of every result of the surgery.  So on this presentation
the two fourth roots `A` and `-A` of a primitive cube root of unity give one number only. -/
theorem isLinkValue_three_leftTrefoil_iff :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
      Kirby.IsSurgery
          (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o →
        ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) 12 →
          (∀ t : ℂ, WRT.IsLinkValue 3 A
              (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
                Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) t ↔
            t = 1) ∧
          WRT.IsHomologySphereValue ((A : ℂ) ^ 4) M o 1 := by
  intro M _ _ _ o hM A hA
  refine ⟨fun t => ?_, ?_⟩
  · rw [WRT.isLinkValue_three_iff
      (PD.PresentsSanity.isDiagramOfSphere_leftTrefoil.isFramedDiagramOfSphere_knot (-1)),
      TrefoilSurgeryWitness.diagramInvariant_three_trefoilLeft ℂ A hA]
  · have h := (isValue_of_isSurgery_leftTrefoil M o hM 3 A (by norm_num) (by norm_num) hA).2
    have h3 : ((A : ℂ) ^ 4) ^ 3 = 1 := by
      rw [← pow_mul]
      exact hA.pow_eq_one
    have e : 1 + (A : ℂ) ^ 4 * (1 + (A : ℂ) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 3) = 1 := by
      rw [h3]
      ring
    rwa [e] at h

/-- Value. Every result of surgery on the left-handed trefoil with framing `-1` is an integral
homology sphere, and at every root of unity `ζ` of order at most `5` it has the value
`1 + ζ (1 + ζ) (1 - ζ³)`.  This is the value at `ζ` of the series
`∑ qⁿ (1 - qⁿ⁺¹) ⋯ (1 - q²ⁿ⁺¹) / (1 - q)` that the source gives for the Poincaré homology sphere,
which this surgery presents: the terms with `n ≥ 2` vanish at these roots. -/
theorem isHomologySphereValue_of_isSurgery_leftTrefoil :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
      Kirby.IsSurgery
          (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o →
        Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
          ∀ ζ : ℂ, 0 < orderOf ζ → orderOf ζ ≤ 5 →
            WRT.IsHomologySphereValue ζ M o (1 + ζ * (1 + ζ) * (1 - ζ ^ 3)) := by
  intro M _ _ _ o hM
  have hZ := Kirby.SurgerySanity.isIntegralHomologySphere_of_framing _ M o hM (Or.inr rfl)
  refine ⟨hZ, fun ζ h0 h5 => ?_⟩
  rcases Nat.lt_or_ge (orderOf ζ) 2 with h | h
  · obtain rfl : ζ = 1 := orderOf_eq_one_iff.1 (by omega)
    exact ⟨hZ, Or.inl ⟨rfl, by norm_num⟩⟩
  · obtain ⟨A, hA4, hA⟩ := WRT.exists_isPrimitiveRoot_pow_four_eq (orderOf_pos_iff.1 h0)
    have key := (isValue_of_isSurgery_leftTrefoil M o hM (orderOf ζ) A h h5 hA).2
    rwa [hA4] at key

/-- Example. There is an oriented integral homology sphere, a result of surgery on the
left-handed trefoil with framing `-1`, whose values are not all `1`: it has the value `1` at
`ζ = 1`, at `ζ = -1` and at the primitive cube roots of unity, the value `-1` at `ζ = i`, and the
value `ζ + ζ² - ζ⁴` at every primitive fifth root of unity `ζ`. -/
theorem exists_isHomologySphereValue_leftTrefoil :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      Kirby.IsSurgery
          (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        WRT.IsHomologySphereValue 1 M o 1 ∧ WRT.IsHomologySphereValue (-1) M o 1 ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ 3 → WRT.IsHomologySphereValue ζ M o 1) ∧
        WRT.IsHomologySphereValue Complex.I M o (-1) ∧
        ∀ ζ : ℂ, IsPrimitiveRoot ζ 5 → WRT.IsHomologySphereValue ζ M o (ζ + ζ ^ 2 - ζ ^ 4) := by
  obtain ⟨M, _, _, _, o, -, -, -, hM⟩ := Kirby.SurgerySanity.exists_isSurgery_framedLink
    (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  have h := (isHomologySphereValue_of_isSurgery_leftTrefoil M o hM).2
  have hord : ∀ (ζ : ℂ) (r : ℕ), IsPrimitiveRoot ζ r → orderOf ζ = r :=
    fun ζ r hζ => hζ.eq_orderOf.symm
  refine ⟨M, inferInstance, inferInstance, inferInstance, o, hM, ?_, ?_, fun ζ hζ => ?_, ?_,
    fun ζ hζ => ?_⟩
  · have h1 := h 1 (by rw [orderOf_one]; norm_num) (by rw [orderOf_one]; norm_num)
    norm_num at h1
    exact h1
  · have h2 := hord (-1 : ℂ) 2 (IsPrimitiveRoot.neg_one 0 (by norm_num))
    have h1 := h (-1) (by rw [h2]; norm_num) (by rw [h2]; norm_num)
    norm_num at h1
    exact h1
  · have h1 := h ζ (by rw [hord ζ 3 hζ]; norm_num) (by rw [hord ζ 3 hζ]; norm_num)
    rw [hζ.pow_eq_one] at h1
    norm_num at h1
    exact h1
  · have h4 := hord Complex.I 4 Complex.isPrimitiveRoot_I
    have h1 := h Complex.I (by rw [h4]; norm_num) (by rw [h4]; norm_num)
    have e : 1 + Complex.I * (1 + Complex.I) * (1 - Complex.I ^ 3) = -1 := by
      have hI := Complex.I_sq
      linear_combination (-(Complex.I ^ 3 + Complex.I ^ 2 - Complex.I - 2)) * hI
    rwa [e] at h1
  · have h1 := h ζ (by rw [hord ζ 5 hζ]; norm_num) (hord ζ 5 hζ).le
    have e : 1 + ζ * (1 + ζ) * (1 - ζ ^ 3) = ζ + ζ ^ 2 - ζ ^ 4 := by
      linear_combination (-1 : ℂ) * hζ.pow_eq_one
    rwa [e] at h1

/-- Value. The opposite orientation: the invariant changes to its complex conjugate.  If `(M, o)`
is a result of surgery on the left-handed trefoil with framing `-1`, then `M` with the opposite
orientation `-o` is a result of surgery on the right-handed trefoil with framing `1`, and at
every primitive fifth root of unity `ζ`, where `(M, o)` has the value `ζ + ζ² - ζ⁴`, it has the
complex conjugate of this number as a value, which is another number. -/
theorem isHomologySphereValue_neg_of_isSurgery_leftTrefoil :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
      Kirby.IsSurgery
          (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o →
        Kirby.IsSurgery
            (⟨Knot.rightTrefoil.toSphere, fun _ => 1⟩ :
              Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M (-o) ∧
          ∀ ζ : ℂ, IsPrimitiveRoot ζ 5 →
            WRT.IsHomologySphereValue ζ M o (ζ + ζ ^ 2 - ζ ^ 4) ∧
              WRT.IsHomologySphereValue ζ M (-o) ((starRingEnd ℂ) (ζ + ζ ^ 2 - ζ ^ 4)) ∧
              (starRingEnd ℂ) (ζ + ζ ^ 2 - ζ ^ 4) ≠ ζ + ζ ^ 2 - ζ ^ 4 := by
  intro M _ _ _ o hM
  have hR : Kirby.IsSurgery
      (⟨Knot.rightTrefoil.toSphere, fun _ => 1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M (-o) := by
    have h := hM.mapDiffeo_of_reverses Braid.reflectDiffeomorph Braid.reflectDiffeomorph_reverses
    have e : (⟨Knot.leftTrefoil.toSphere.mapDiffeo Braid.reflectDiffeomorph,
        fun _ => - (-1 : ℤ)⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) =
        ⟨Knot.rightTrefoil.toSphere, fun _ => 1⟩ := by
      rw [← Braid.mirror_toSphere_eq_mapDiffeo]
      simp [Knot.rightTrefoil]
    exact e ▸ h
  refine ⟨hR, fun ζ hζ => ?_⟩
  have hZ := Kirby.SurgerySanity.isIntegralHomologySphere_of_framing _ M o hM (Or.inr rfl)
  have h5 : ζ ^ 5 = 1 := hζ.pow_eq_one
  have hord : orderOf ζ = 5 := hζ.eq_orderOf.symm
  have hval : 1 + ζ * (1 + ζ) * (1 - ζ ^ 3) = ζ + ζ ^ 2 - ζ ^ 4 := by
    linear_combination (-1 : ℂ) * h5
  -- the conjugate of `ζ` is `ζ⁴`
  have hn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h5 (by norm_num)
  have hmul : ζ * (starRingEnd ℂ) ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  have hc : (starRingEnd ℂ) ζ = ζ ^ 4 := by
    linear_combination (ζ ^ 4) * hmul - (starRingEnd ℂ) ζ * h5
  have hconj : (starRingEnd ℂ) (ζ + ζ ^ 2 - ζ ^ 4) = ζ ^ 4 + ζ ^ 3 - ζ := by
    simp only [map_add, map_sub, map_pow, hc]
    linear_combination (ζ ^ 3 - ζ ^ 11 - ζ ^ 6 - ζ) * h5
  refine ⟨?_, ?_, ?_⟩
  · have h := (isHomologySphereValue_of_isSurgery_leftTrefoil M o hM).2 ζ
      (by rw [hord]; norm_num) hord.le
    rwa [hval] at h
  · obtain ⟨A, hA4, hA⟩ := WRT.exists_isPrimitiveRoot_pow_four_eq
      (isOfFinOrder_iff_pow_eq_one.2 ⟨5, by norm_num, h5⟩)
    rw [hord] at hA
    rw [hconj]
    refine ⟨hZ, Or.inr ⟨5, A, by norm_num, hA, hA4,
      (WRT.isValue_iff_isSurgeryDiagram (by norm_num)).2
        ⟨_, _, _, WRT.PoincareSphere.isSurgeryDiagram_trefoilRight hR, ?_⟩⟩⟩
    rw [WRT.diagramInvariant_five_trefoilRight ℂ A hA, ← hA4]
    ring
  · rw [hconj]
    intro h
    refine WRT.one_add_mul_ne_of_orderOf_eq_five hord ?_
    rw [hval, ← h]
    linear_combination (ζ ^ 5 + 1 + ζ - ζ ^ 3) * h5

/-- Example. At `ζ = 1` the value `1` is given without any surgery presentation: the Poincaré
homology sphere in its model as the orbit space of the unit quaternions under the binary
icosahedral group, which is not simply connected, has the value `1` and no other at `ζ = 1`,
whatever its orientation. -/
theorem isHomologySphereValue_one_poincareSphere :
    ∀ (o : Manifold.Orientation (𝓡 3) Manifold3.PoincareSphere) (τ : ℂ),
      (WRT.IsHomologySphereValue 1 Manifold3.PoincareSphere o τ ↔ τ = 1) ∧
        ¬ SimplyConnectedSpace Manifold3.PoincareSphere := fun _ _ =>
  ⟨WRT.isHomologySphereValue_one_iff.trans
    (and_iff_right Manifold3.isIntegralHomologySphere_poincareSphere),
    Manifold3.PoincareSphere.not_simplyConnectedSpace⟩

/-! ### Non-examples -/

/-- Non-example. The space `ℝ³` is not compact, so it is no integral homology sphere and has no
value at any `ζ`, not even the value `1` at `ζ = 1`. -/
theorem not_isHomologySphereValue_euclidean :
    ∀ ζ τ : ℂ, ¬ WRT.IsHomologySphereValue ζ (EuclideanSpace ℝ (Fin 3))
      (Manifold.Orientation.euclidean 3) τ :=
  fun _ _ h => Manifold3.not_isIntegralHomologySphere_euclideanSpace h.isIntegralHomologySphere

/-- Non-example. An empty manifold has no value at any `ζ`. -/
theorem not_isHomologySphereValue_of_isEmpty :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [IsEmpty M] (o : Manifold.Orientation (𝓡 3) M) (ζ τ : ℂ),
      ¬ WRT.IsHomologySphereValue ζ M o τ :=
  fun _ _ _ _ _ _ _ _ h =>
    (Manifold3.IsIntegralHomologySphere.pathConnectedSpace
      h.isIntegralHomologySphere).nonempty.elim isEmptyElim

/-- Non-example. Real projective 3-space, whose first homology group has two elements, has no
value at any `ζ`, whatever its orientation. -/
theorem not_isHomologySphereValue_projectiveSpace :
    ∀ (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup))
      (ζ τ : ℂ),
      ¬ WRT.IsHomologySphereValue ζ (Manifold3.SphereQuotient Quaternion.signSubgroup) o τ :=
  fun _ _ _ h =>
    Manifold3.not_isIntegralHomologySphere_projectiveSpace h.isIntegralHomologySphere

/-- Non-example. The product `S¹ × S²`, whose first homology group is infinite cyclic, has no
value at any `ζ`, whatever its orientation, although the invariant of closed oriented
3-manifolds has a value on it at every level `r ≥ 2`: the notion is restricted to integral
homology spheres. -/
theorem not_isHomologySphereValue_circle_prod_sphere :
    ∀ o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∀ ζ τ : ℂ, ¬ WRT.IsHomologySphereValue ζ
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o τ) ∧
      ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
        ∃ t : ℂ, WRT.IsValue r A (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o t := by
  intro o
  refine ⟨fun _ _ h =>
      Manifold3.not_isIntegralHomologySphere_circle_prod_sphere h.isIntegralHomologySphere,
    fun r A hr hA => ?_⟩
  obtain ⟨t, -, ht⟩ := InvariantSanity.isValue_circle_prod_sphere r A hr hA o
  exact ⟨t, ht⟩

/-- Non-example. A number `ζ` that is no root of unity has no value on any manifold. -/
theorem not_isHomologySphereValue_of_not_isOfFinOrder :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (ζ τ : ℂ),
      ¬ IsOfFinOrder ζ → ¬ WRT.IsHomologySphereValue ζ M o τ :=
  fun _ _ _ _ _ _ _ hζ h => hζ h.isOfFinOrder

/-- Non-example. The numbers `2` and `0` are no roots of unity: the 3-sphere has no value at
`ζ = 2` and none at `ζ = 0`. -/
theorem not_isHomologySphereValue_sphere_two :
    ∀ τ : ℂ,
      ¬ WRT.IsHomologySphereValue 2 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) τ ∧
        ¬ WRT.IsHomologySphereValue 0 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) τ := by
  refine fun τ => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, hn, h2⟩ := isOfFinOrder_iff_pow_eq_one.1 h.isOfFinOrder
    have h3 : (2 : ℕ) ^ n = 1 := by exact_mod_cast h2
    have h4 := Nat.one_lt_two_pow hn.ne'
    omega
  · obtain ⟨n, hn, h0⟩ := isOfFinOrder_iff_pow_eq_one.1 h.isOfFinOrder
    rw [zero_pow hn.ne'] at h0
    exact zero_ne_one h0

/-- Non-example. The values are algebraic numbers, so Liouville's number `∑ 2^(-n!)`, which is
transcendental, is not a value of any manifold at any `ζ`. -/
theorem not_isHomologySphereValue_liouvilleNumber :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (ζ : ℂ),
      ¬ WRT.IsHomologySphereValue ζ M o ((liouvilleNumber 2 : ℝ) : ℂ) :=
  fun _ _ _ _ _ _ h => WRT.not_isAlgebraic_liouvilleNumber h.isAlgebraic

/-! ### Properties -/

/-- Property. At `ζ = 1` an integral homology sphere has the value `1` and no other, and no
other manifold has a value: `τ_1(M) = 1` by convention. -/
theorem isHomologySphereValue_one_iff :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (τ : ℂ),
      WRT.IsHomologySphereValue 1 M o τ ↔ Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧ τ = 1 :=
  fun _ _ _ _ _ _ => WRT.isHomologySphereValue_one_iff

/-- Property. At `ζ = -1` an integral homology sphere obtained by surgery on a framed link in
the 3-sphere has the value `1` and no other. -/
theorem isHomologySphereValue_neg_one_iff :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (τ : ℂ),
      WRT.IsHomologySphereValue (-1) M o τ ↔ Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
        τ = 1 ∧
          ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
            Kirby.IsSurgery L M o :=
  fun _ _ _ _ _ _ => WRT.isHomologySphereValue_neg_one_iff

/-- Property. At a root of unity `ζ` of order `r ≥ 2` the values are those of the invariant of
level `r` of closed oriented 3-manifolds, formed with the fourth roots of `ζ` that are primitive
`4r`-th roots of unity. -/
theorem isHomologySphereValue_iff_isValue :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (ζ τ : ℂ) (r : ℕ),
      IsPrimitiveRoot ζ r → 2 ≤ r →
        (WRT.IsHomologySphereValue ζ M o τ ↔ Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
          ∃ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) ∧ (A : ℂ) ^ 4 = ζ ∧
            WRT.IsValue r A M o τ) :=
  fun _ _ _ _ _ _ _ _ hζ hr => WRT.isHomologySphereValue_iff_of_isPrimitiveRoot hζ hr

/-- Property. The fourth root of the source is `ζ^{1/4} = -A`, where `A` is the variable of the
Kauffman bracket: the values at a root of unity `ζ` of order `r ≥ 2` are those of the invariant
of level `r` at `A = -a` for the primitive `4r`-th roots of unity `a` with `a⁴ = ζ`. -/
theorem isHomologySphereValue_iff_isValue_neg :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (ζ τ : ℂ) (r : ℕ),
      IsPrimitiveRoot ζ r → 2 ≤ r →
        (WRT.IsHomologySphereValue ζ M o τ ↔ Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
          ∃ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (4 * r) ∧ (a : ℂ) ^ 4 = ζ ∧
            WRT.IsValue r (-a) M o τ) := by
  intro M _ _ _ o ζ τ r hζ hr
  rw [WRT.isHomologySphereValue_iff_of_isPrimitiveRoot hζ hr]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨A, hA, hA4, h⟩
    refine ⟨-A, ?_, ?_, by rwa [neg_neg]⟩
    · rw [Units.val_neg]
      exact WRT.isPrimitiveRoot_neg_of_four_mul (by omega) hA
    · rw [Units.val_neg, ← hA4]
      ring
  · rintro ⟨a, ha, ha4, h⟩
    refine ⟨-a, ?_, ?_, h⟩
    · rw [Units.val_neg]
      exact WRT.isPrimitiveRoot_neg_of_four_mul (by omega) ha
    · rw [Units.val_neg, ← ha4]
      ring

/-- Property. The invariant `τ_r(M)` of the sources: for `r ≥ 2` a value of the invariant of
level `r` of an integral homology sphere, formed with `A = exp(2πi/(4r))`, is a value at
`ζ_r = exp(2πi/r)`. -/
theorem isHomologySphereValue_exp_of_isValue :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (r : ℕ) (A : ℂˣ) (τ : ℂ),
      2 ≤ r → (A : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * r : ℕ)) →
        Manifold3.IsIntegralHomologySphere (𝓡 3) M → WRT.IsValue r A M o τ →
          WRT.IsHomologySphereValue (Complex.exp (2 * Real.pi * Complex.I / r)) M o τ := by
  intro M _ _ _ o r A τ hr hA hM h
  have hprim : IsPrimitiveRoot (A : ℂ) (4 * r) := by
    rw [hA]
    exact Complex.isPrimitiveRoot_exp (4 * r) (by omega)
  have h4 : (A : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r) := by
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [hA, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [← h4]
  exact WRT.isHomologySphereValue_of_isValue hM hr hprim h

/-- Property. The values pass along orientation-preserving diffeomorphisms: the invariant is an
invariant of oriented manifolds. -/
theorem isHomologySphereValue_of_diffeomorphic :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (M' : Type) [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
      [IsManifold (𝓡 3) ∞ M'] (o' : Manifold.Orientation (𝓡 3) M') (ζ τ : ℂ),
      o.Diffeomorphic o' → WRT.IsHomologySphereValue ζ M o τ →
        WRT.IsHomologySphereValue ζ M' o' τ := by
  rintro M _ _ _ o M' _ _ _ o' ζ τ hd ⟨hM, h⟩
  obtain ⟨f, -⟩ := id hd
  refine ⟨hM.of_homeomorph f.toHomeomorph (by simp), ?_⟩
  rcases h with h | ⟨r, A, hr, hA, hA4, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, A, hr, hA, hA4, h.of_diffeomorphic hd⟩

/-- Property. Away from `ζ = 1`, a manifold with a value is obtained by surgery on a framed link
in the 3-sphere. -/
theorem exists_isSurgery_of_isHomologySphereValue :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (ζ τ : ℂ),
      ζ ≠ 1 → WRT.IsHomologySphereValue ζ M o τ →
        ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          Kirby.IsSurgery L M o :=
  fun _ _ _ _ _ _ _ hζ h => h.exists_isSurgery hζ

/-- Property. The unified invariant: if an element `J` of the Habiro ring is a unified invariant
of `(M, o)`, `WRT.IsUnifiedInvariant`, then at every root of unity `ζ` the evaluation of `J` at
`ζ` is a value of `τ_ζ`.  At `ζ = 1` and at `ζ = -1`, where `τ_ζ` has one value only, the
evaluation is therefore `1`. -/
theorem isHomologySphereValue_eval_of_isUnifiedInvariant :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (J : HabiroRingB),
      WRT.IsUnifiedInvariant M o J → ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ),
        WRT.IsHomologySphereValue ζ M o (HabiroRingB.eval ζ hζ J) ∧
          (ζ = 1 ∨ ζ = -1 → HabiroRingB.eval ζ hζ J = 1) := by
  intro M _ _ _ o J hJ ζ hζ
  have key : WRT.IsHomologySphereValue ζ M o (HabiroRingB.eval ζ hζ J) := by
    refine ⟨hJ.1, ?_⟩
    by_cases h1 : ζ = 1
    · subst h1
      exact Or.inl ⟨rfl, hJ.eval_one⟩
    · obtain ⟨A, hA, hprim⟩ := WRT.exists_isPrimitiveRoot_pow_four_eq hζ
      have hpos : 0 < orderOf ζ := orderOf_pos_iff.mpr hζ
      have hne : orderOf ζ ≠ 1 := fun h => h1 (orderOf_eq_one_iff.mp h)
      exact Or.inr ⟨orderOf ζ, A, by omega, hprim, hA, hJ.2 ζ hζ A hA hprim⟩
  refine ⟨key, ?_⟩
  rintro (rfl | rfl)
  · exact (WRT.isHomologySphereValue_one_iff.1 key).2
  · exact (WRT.isHomologySphereValue_neg_one_iff.1 key).2.1

end WRT.HomologySphereValueSanity
