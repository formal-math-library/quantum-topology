/-
Tests for the quantum invariants θ_p.
-/
import Canon.Published3.QuantumInvariant.ThetaInvariant
import Canon.Published3.WRT.Theta
import Canon.WRT.Invariant.Sanity
import Canon.WRT.SO3Pair.Sanity

/-!
# Tests for the invariants `θ_p`

* For even `p` and for odd `p` the values are those of the `SU(2)` and of the `SO(3)` theory.
* The 3-sphere has the value `1` and `S¹ × S²` the value `-p / (A² - A⁻²)²`.
* What is no result of surgery has no value, nor is there one at a root of another order.
-/

namespace Published3.ThetaInvariantSanity

open scoped Manifold ContDiff
open Metric Diagram WRT.PairSanity

/-- Property. For `p = 2r`, `r ≥ 2`, and a primitive `4r`-th root of unity the values are those of
the invariant of Witten, Reshetikhin and Turaev of level `r`. -/
theorem isThetaValue_two_mul {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (oM : Manifold.Orientation (𝓡 3) M) (r : ℕ) (hr : 2 ≤ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot A (4 * r)) (z : ℂ) :
    IsThetaValue (2 * r) A M oM z ↔ WRT.IsValue r A M oM z := by
  have h : (2 * r + 1) / 2 = r := by omega
  have h' : 2 * (2 * r) = 4 * r := by ring
  unfold IsThetaValue
  rw [h, h']
  exact ⟨fun h => h.2.2, fun h => ⟨by omega, hA, h⟩⟩

/-- Property. The values are those of the invariant `θ_p` of the framed links in the 3-sphere on
which surgery gives the manifold. -/
theorem isThetaValue_iff_exists_link {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (oM : Manifold.Orientation (𝓡 3) M) (p : ℕ) (A : ℂˣ) (z : ℂ) :
    IsThetaValue p A M oM z ↔ IsPrimitiveRoot A (2 * p) ∧
      ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        Kirby.IsSurgery L M oM ∧ Published3.WRT.IsThetaValue p A L z := by
  have hval : 3 ≤ p → ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      _root_.WRT.diagramInvariant A ((p + 1) / 2) D o f = Published3.WRT.thetaValue p A D o f := by
    intro h3 D o f
    have h1 : (p + 1) / 2 - 1 = (p - 1) / 2 := by omega
    unfold _root_.WRT.diagramInvariant Published3.WRT.thetaValue
    rw [if_neg (by omega), h1]
  constructor
  · rintro ⟨h3, hA, n, L, hL, h | ⟨-, D, o, f, hD, rfl⟩⟩
    · omega
    · exact ⟨hA, n, L, hL, h3, D, o, f, hD, hval h3 D o f⟩
  · rintro ⟨hA, n, L, hL, h3, D, o, f, hD, rfl⟩
    exact ⟨h3, hA, n, L, hL, Or.inr ⟨by omega, D, o, f, hD, (hval h3 D o f).symm⟩⟩

/-- A surgery diagram presents the manifold with the empty link, every component being a surgery
component, and every presentation with the empty link is of this kind. -/
theorem isPairDiagram_empty_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] (oM : Manifold.Orientation I M) (D : PD)
    (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool) :
    WRT.IsPairDiagram D o f c M oM ∅ ↔ WRT.IsSurgeryDiagram D o f M oM ∧ c = fun _ => true := by
  constructor
  · rintro ⟨k, l, L, T, e, g, hfr, ⟨he, K, P, comp, par, h1, h2, h3, h4, h5⟩, hc,
      ⟨h, ha, hb, hcc⟩, hΛ⟩
    obtain rfl : l = 0 := by
      by_contra hl
      have hmem : g (T (Fin.natAdd k ⟨0, Nat.pos_of_ne_zero hl⟩) (0, ((0 : ℝ) : ℂ))) ∈
          g '' Skein.bandSet fun (j : Fin l) (q : ℝ × ℝ) =>
            T (Fin.natAdd k j) (q.1, (q.2 : ℂ)) :=
        Set.mem_image_of_mem g ⟨⟨0, Nat.pos_of_ne_zero hl⟩, 0, 0, by simp, rfl⟩
      rw [← hΛ] at hmem
      exact hmem
    exact ⟨⟨k, L, ⟨K, P, comp, par, Equiv.ofBijective e he, h1, h2, h3, h4, h5⟩, inferInstance, T,
      hfr, h, g, ha, hb, hcc⟩, funext fun a => (hc a).2 ⟨e a, rfl⟩⟩
  · rintro ⟨⟨n, L, ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩, -, T, hfr, h, g, ha, hb, hc⟩, rfl⟩
    refine ⟨n, 0, L, T, e, g, hfr, ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun _ => ⟨e a, rfl⟩, fun _ => rfl⟩, ⟨h, ha, hb, hc⟩, ?_⟩
    simp [Skein.bandSet]

/-- Property. For odd `p` the values are those of the `SO(3)` invariant without a link. -/
theorem isThetaValue_of_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] (oM : Manifold.Orientation I M) (p : ℕ)
    (hp : Odd p) (A : ℂˣ) (z : ℂ) :
    IsThetaValue p A M oM z ↔ WRT.IsSO3PairValue p A M oM ∅ z := by
  have hval : ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ), 3 ≤ p →
      WRT.so3PairDiagramValue p A D o f (fun _ => true) =
        WRT.diagramInvariant A ((p + 1) / 2) D o f := by
    intro D o f h3
    have h1 : (p + 1) / 2 - 1 = (p - 1) / 2 := by omega
    let u : {a : D.Component // (fun _ => true) a = true} ≃ D.Component :=
      Equiv.subtypeUnivEquiv fun _ => rfl
    have hu := Matrix.posInertia_submatrix_equiv u
      ((WRT.framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ))
    have hv := Matrix.negInertia_submatrix_equiv u
      ((WRT.framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ))
    unfold WRT.so3PairDiagramValue WRT.diagramInvariant WRT.colouredSum
    rw [if_neg (by omega), h1, ← hu, ← hv]
    rfl
  unfold IsThetaValue WRT.IsSO3PairValue
  constructor
  · rintro ⟨h3, hA, hz⟩
    obtain ⟨D, o, f, hD, rfl⟩ := (WRT.isValue_iff_isSurgeryDiagram (by omega)).1 hz
    exact ⟨hp, h3, hA.eq_orderOf.symm, D, o, f, fun _ => true,
      (isPairDiagram_empty_iff oM D o f _).2 ⟨hD, rfl⟩, (hval D o f h3).symm⟩
  · rintro ⟨-, h3, hA, D, o, f, c, hD, rfl⟩
    obtain ⟨hS, rfl⟩ := (isPairDiagram_empty_iff oM D o f c).1 hD
    exact ⟨h3, hA ▸ IsPrimitiveRoot.orderOf A,
      (WRT.isValue_iff_isSurgeryDiagram (by omega)).2 ⟨D, o, f, hS, hval D o f h3⟩⟩

/-- Example. The 3-sphere has the value `1`. -/
theorem isThetaValue_sphere (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ) (hA : IsPrimitiveRoot A (2 * p)) :
    IsThetaValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 1 :=
  ⟨hp, hA, WRT.InvariantSanity.isValue_sphere _ A (by omega)⟩

/-- Example. The manifold `S¹ × S²`, with any orientation, has the value `-p / (A² - A⁻²)²`. -/
theorem isThetaValue_circle_prod_sphere (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot A (2 * p)) (oM : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ z : ℂ, ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * z = -(p : ℂ) ∧
      IsThetaValue p A (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM z := by
  obtain ⟨r, rfl | rfl⟩ := p.even_or_odd'
  · have hA' : IsPrimitiveRoot (A : ℂ) (4 * r) := by
      rw [show 4 * r = 2 * (2 * r) by ring]
      exact IsPrimitiveRoot.coe_units_iff.2 hA
    obtain ⟨z, hz, hv⟩ := WRT.InvariantSanity.isValue_circle_prod_sphere r A (by omega) hA' oM
    refine ⟨z, by rw [hz]; push_cast; ring, hp, hA, ?_⟩
    rwa [show (2 * r + 1) / 2 = r by omega]
  · have hc : circle.Orientation :=
      ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
    obtain ⟨hz, hv⟩ := WRT.SO3PairSanity.isSO3PairValue_circle_prod_sphere (2 * r + 1) A
      (odd_two_mul_add_one r) hp hA.eq_orderOf.symm hc
    exact ⟨_, hz, (isThetaValue_of_odd oM _ (odd_two_mul_add_one r) A _).2 (hv oM)⟩

/-- Examples. The lens space `L(4, 1)` with its two orientations has the values `1 - A³` and
`1 + A³` at `p = 6`. -/
theorem isThetaValue_six_lens (A : ℂˣ) (hA : IsPrimitiveRoot A 12) :
    IsThetaValue 6 A (Manifold3.SphereQuotient Quaternion.quarterSubgroup)
        (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) (1 - (A : ℂ) ^ 3) ∧
      IsThetaValue 6 A (Manifold3.SphereQuotient Quaternion.quarterSubgroup)
        (-Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) (1 + (A : ℂ) ^ 3) := by
  obtain ⟨h, h', -⟩ := WRT.InvariantSanity.isValue_three_lens_and_neg A
    (IsPrimitiveRoot.coe_units_iff.2 hA)
  exact ⟨⟨by norm_num, hA, h⟩, by norm_num, hA, h'⟩

/-- Examples. The lens space `L(2, 1)` has the value `A² + A⁻²` at `p = 5` and the value
`-(A⁴ + 1 + A⁻⁴)` at `p = 7`. -/
theorem isThetaValue_lensSpace_two :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M),
      Nonempty (Manifold3.LensSpace 2 1 ≃ₜ M) ∧
        (∀ A : ℂˣ, IsPrimitiveRoot A 10 →
          IsThetaValue 5 A M oM ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ∧
        ∀ A : ℂˣ, IsPrimitiveRoot A 14 →
          IsThetaValue 7 A M oM (-((A : ℂ) ^ 4 + 1 + ((A⁻¹ : ℂˣ) : ℂ) ^ 4)) := by
  obtain ⟨M, _, _, _, _, oM, hM, h5, h7⟩ :=
    WRT.SO3PairSanity.isSO3PairValue_lensSpace_two 2 (Or.inl rfl)
  exact ⟨M, _, _, inferInstance, oM, hM,
    fun A hA => (isThetaValue_of_odd oM 5 (by decide) A _).2 (h5 A hA.eq_orderOf.symm),
    fun A hA => (isThetaValue_of_odd oM 7 (by decide) A _).2 (h7 A hA.eq_orderOf.symm)⟩

/-- Non-example. The space `ℝ³`, which is not compact, has no value. -/
theorem not_isThetaValue_euclidean (p : ℕ) (A : ℂˣ) (z : ℂ) :
    ¬ IsThetaValue p A (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) z :=
  fun h => WRT.InvariantSanity.not_isValue_euclidean _ A z h.2.2

/-- Non-example. The 3-sphere has no value at `p = 2`, and none at `p = 3` and `A = 1`, which is no
primitive sixth root of unity. -/
theorem not_isThetaValue_sphere (z : ℂ) :
    (∀ A : ℂˣ, ¬ IsThetaValue 2 A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) z) ∧
      ¬ IsThetaValue 3 1 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) z :=
  ⟨fun A h => absurd h.1 (by norm_num), fun h => by
    have h1 := h.2.1.eq_orderOf
    rw [orderOf_one] at h1
    omega⟩

end Published3.ThetaInvariantSanity
