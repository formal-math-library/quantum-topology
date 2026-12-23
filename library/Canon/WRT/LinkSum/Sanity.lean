/-
Tests for the sum of Reshetikhin and Turaev of framed links in the 3-sphere.
-/
import Canon.WRT.LinkSum
import Canon.WRT.LinkValue.Sanity
import Canon.Lemmas.Inertia.Reindex
import Canon.Lemmas.WRT.HopfLevelThree
import Canon.Lemmas.WRT.KnotLevelThree
import Canon.Lemmas.WRT.KnotSum
import Canon.Lemmas.Diagram.FramedUnlink
import Canon.Lemmas.WRT.LinkSum
import Canon.Lemmas.WRT.LinkSumUnique

namespace WRT.LinkSumSanity

open scoped Manifold ContDiff
open Metric Diagram Polynomial
open WRT.LinkValueSanity (circle circleOrientation)

/-- Value. From level `2` on, the bracket of the round circle with the integer `p` written on it,
coloured by the Kirby colour, is a sum of the unknot with framing `p`. -/
theorem isLinkSum_unknot_colouredStabilizer :
    ∀ (r : ℕ) (A : ℂˣ) (p : ℤ), 2 ≤ r →
      WRT.IsLinkSum r A
        (⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (WRT.colouredStabilizer A (Finset.range (r - 1)) p) := by
  intro r A p hr
  have h : WRT.IsLinkSum r A
      (⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (WRT.colouredSum A (Finset.range (r - 1)) circle circleOrientation fun _ => p) :=
    WRT.isLinkSum_of_isFramedDiagramOfSphere
      (FramedDiagramSanity.isFramedDiagramOfSphere_unknot p circleOrientation) hr
  rw [BracketSanity.colouredSum_of_numCrossings_eq_zero ℂ A _ circle circleOrientation _ rfl]
    at h
  have hprod : ∏ _c : circle.Component, WRT.colouredStabilizer A (Finset.range (r - 1)) p =
      WRT.colouredStabilizer A (Finset.range (r - 1)) p := by
    rw [Finset.prod_const, Finset.card_univ,
      PD.card_component_of_numCrossings_eq_zero circle rfl]
    exact pow_one _
  rw [← hprod]
  exact h

/-- Value. From level `2` on, the unknot with framing `p` has the sum
`∑_{i=0}^{r-2} ⟨e_i⟩² μ_i^p`, where `⟨e_i⟩` is the value of the `i`-th Chebyshev polynomial at
`-A² - A⁻²` and `μ_i = (-1)^i A^(i(i+2))` is the factor of a full twist. -/
theorem isLinkSum_unknot :
    ∀ (r : ℕ) (A : ℂˣ) (p : ℤ), 2 ≤ r →
      WRT.IsLinkSum r A
        (⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (∑ i ∈ Finset.range (r - 1),
          (Chebyshev.S ℂ i).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 *
            ((((-1) ^ i * A ^ (i * (i + 2))) ^ p : ℂˣ) : ℂ)) := by
  intro r A p hr
  have h := isLinkSum_unknot_colouredStabilizer r A p hr
  rw [BracketSanity.colouredStabilizer_eq_sum] at h
  exact h

/-- Non-example. Below level `2` a framed link has no sum. -/
theorem not_isLinkSum_of_lt_two :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (s : ℂ),
      r < 2 → ¬ WRT.IsLinkSum r A L s :=
  fun _ _ _ _ _ hr h => absurd h.two_le (by omega)

/-- Property. Every framed link in the 3-sphere has a sum at every level `r ≥ 2`, since it has a
diagram. -/
theorem exists_isLinkSum :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      2 ≤ r → ∃ s, WRT.IsLinkSum r A L s :=
  fun _ _ A L hr => WRT.exists_isLinkSum A L hr

/-- Value. At level `2`, where the Kirby colour is the trivial colour, the only sum of a framed
link is `1`. -/
theorem isLinkSum_two_iff :
    ∀ (n : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (s : ℂ),
      WRT.IsLinkSum 2 A L s ↔ s = 1 :=
  fun _ _ _ _ => WRT.isLinkSum_two_iff

/-- Value. The framed link without components has the sum `1` at every level `r ≥ 2`, and no
other. -/
theorem isLinkSum_fin_zero_iff :
    ∀ (r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (s : ℂ),
      2 ≤ r → (WRT.IsLinkSum r A L s ↔ s = 1) :=
  fun _ _ _ _ hr => WRT.isLinkSum_fin_zero_iff hr

/-- Property. At a primitive `4r`-th root of unity `A`, `r ≥ 2`, the unknots with framing `1` and
`-1` have sums `I(U₊)` and `I(U₋)` that are not zero: their product is a sum `I(U₀)` of the unknot
with framing `0`, and `(A² - A⁻²)² I(U₀) = -2r`. -/
theorem isLinkSum_unknot_one_ne_zero :
    ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
      ∃ s s' : ℂ,
        WRT.IsLinkSum r A
          (⟨(Knot.unlink 1).toSphere, fun _ => 1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) s ∧
        WRT.IsLinkSum r A
          (⟨(Knot.unlink 1).toSphere, fun _ => -1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) s' ∧
        WRT.IsLinkSum r A
          (⟨(Knot.unlink 1).toSphere, fun _ => 0⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (s * s') ∧
        s ≠ 0 ∧ s' ≠ 0 ∧
        ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * (s * s') = -2 * (r : ℂ) := by
  intro r A hr hA
  obtain ⟨hmul, hsq, hp, hn⟩ := BracketSanity.colouredStabilizer_mul ℂ A r hr hA
  refine ⟨_, _, isLinkSum_unknot_colouredStabilizer r A 1 hr,
    isLinkSum_unknot_colouredStabilizer r A (-1) hr, ?_, hp, hn, ?_⟩
  · rw [hmul]
    exact isLinkSum_unknot_colouredStabilizer r A 0 hr
  · rw [hmul]
    exact hsq

/-- Value. At level `3`, for every unit `A`, the unknot with framing `p` has the sum
`1 + (A² + A⁻²)² (-A³)^p` and no other: the sum depends on the framing of the link, through the
factor `-A³` of a full twist. -/
theorem isLinkSum_three_unknot_iff :
    ∀ (A : ℂˣ) (p : ℤ) (s : ℂ),
      WRT.IsLinkSum 3 A
          (⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) s ↔
        s = 1 + ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * (((-A ^ 3) ^ p : ℂˣ) : ℂ) :=
  WRT.isLinkSum_three_unknot_iff

/-- Value. At level `3` and a primitive twelfth root of unity `A`, the unknot with framing `p` has
the sum `1 + (-A³)^p` and no other: it is `2` for the framing `0`, `1 - A³` for the framing `1`
and `0` for the framing `2`. -/
theorem isLinkSum_three_unknot :
    ∀ (A : ℂˣ), IsPrimitiveRoot (A : ℂ) 12 → ∀ (p : ℤ) (s : ℂ),
      WRT.IsLinkSum 3 A
          (⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) s ↔
        s = 1 + (((-A ^ 3) ^ p : ℂˣ) : ℂ) := by
  intro A hA p s
  have h := isLinkSum_unknot_colouredStabilizer 3 A p (by norm_num)
  rw [BracketSanity.colouredStabilizer_three ℂ A hA] at h
  exact ⟨fun hs => hs.eq h, fun hs => hs ▸ h⟩

/-- Value on a diagram with a crossing. The circle drawn with one kink is a diagram with one
crossing and writhe `1`.  With the integer `p` written on it, it is a diagram of the unknot with
framing `p`, and its coloured bracket at level `3` is the sum `1 + (A² + A⁻²)² (-A³)^p` of that
unknot: the colour is twisted `p - 1` times, which makes up for the kink. -/
theorem colouredSum_three_kinkCode :
    ∀ (A : ℂˣ) (p : ℤ),
      (kinkCode 0).writhe (kinkOrientation 0) = 1 ∧
        (kinkCode 0).IsFramedDiagramOfSphere (kinkOrientation 0) (fun _ => p)
          (⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) ∧
        WRT.colouredSum A (Finset.range 2) (kinkCode 0) (kinkOrientation 0) (fun _ => p) =
          1 + ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * (((-A ^ 3) ^ p : ℂˣ) : ℂ) := by
  intro A p
  obtain ⟨-, hw, hD⟩ := FramedDiagramSanity.isFramedDiagramOfSphere_kinkCode_iff
  have hk := (hD p p).2 rfl
  exact ⟨hw, hk, (WRT.isLinkSum_three_unknot_iff A p _).1
    (WRT.isLinkSum_of_isFramedDiagramOfSphere hk (r := 3) (by norm_num))⟩

/-- Value. From level `2` on, the unknot with framing `p` has the sum
`∑_{i=0}^{r-2} ⟨e_i⟩² μ_i^p`, with `μ_i = (-1)^i A^(i(i+2))`, and no other, whatever diagram of
the unknot is used. -/
theorem isLinkSum_unknot_iff :
    ∀ (r : ℕ) (A : ℂˣ) (p : ℤ) (s : ℂ), 2 ≤ r →
      (WRT.IsLinkSum r A
          (⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) s ↔
        s = ∑ i ∈ Finset.range (r - 1),
          (Chebyshev.S ℂ i).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 *
            ((((-1) ^ i * A ^ (i * (i + 2))) ^ p : ℂˣ) : ℂ)) :=
  fun r A p _ hr => ⟨fun h => h.eq (isLinkSum_unknot r A p hr),
    fun h => h ▸ isLinkSum_unknot r A p hr⟩

/-- Property. At every level `r ≥ 2` and every unit `A` a framed link in the 3-sphere, with any
number of components, has exactly one sum: the number does not depend on the diagram, so the
twists that make up for the writhe of every component are the right ones for every colour. -/
theorem existsUnique_isLinkSum :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      2 ≤ r → ∃! s : ℂ, WRT.IsLinkSum r A L s :=
  fun _ _ A L hr => WRT.existsUnique_isLinkSum_of_two_le L A hr

/-- Value at every level on links with any number of components. The trivial link with the
framings `g i` has the sum `∏_i ∑_j ⟨e_j⟩² μ_j^(g i)` and no other: the sum is multiplicative
under split union. -/
theorem isLinkSum_unlink_iff :
    ∀ (k r : ℕ) (A : ℂˣ) (g : Fin k → ℤ) (s : ℂ), 2 ≤ r →
      (WRT.IsLinkSum r A
          (⟨(Knot.unlink k).toSphere, g⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) s ↔
        s = ∏ i, ∑ j ∈ Finset.range (r - 1),
          (Chebyshev.S ℂ j).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 *
            ((((-1) ^ j * A ^ (j * (j + 2))) ^ g i : ℂˣ) : ℂ)) := by
  intro k r A g s hr
  let o : (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, k⟩ : PD).Orientation :=
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => false⟩
  obtain ⟨e, he⟩ := PD.isFramedDiagramOfSphere_unlink k g o
  have h := WRT.isLinkSum_of_isFramedDiagramOfSphere (A := A) he hr
  rw [BracketSanity.colouredSum_of_numCrossings_eq_zero ℂ A _ _ o _ rfl,
    Fintype.prod_equiv e _ (fun i => WRT.colouredStabilizer A (Finset.range (r - 1)) (g i))
      fun _ => rfl] at h
  simp only [BracketSanity.colouredStabilizer_eq_sum] at h
  exact ⟨fun hs => hs.eq h, fun hs => hs ▸ h⟩

/-- Value. At level `4`, for every unit `A`, the unknot with framing `p` has the sum
`1 + δ² (-A³)^p + (δ² - 1)² A^(8p)`, where `δ = -A² - A⁻²`, and no other: the third colour
`e_2`, whose value on the circle is `δ² - 1`, is twisted by `A⁸` for each unit of framing. -/
theorem isLinkSum_four_unknot_iff :
    ∀ (A : ℂˣ) (p : ℤ) (s : ℂ),
      WRT.IsLinkSum 4 A
          (⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) s ↔
        s = 1 + ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * (((-A ^ 3) ^ p : ℂˣ) : ℂ) +
          (((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 - 1) ^ 2 * (((A ^ 8) ^ p : ℂˣ) : ℂ) := by
  intro A p s
  rw [isLinkSum_unknot_iff 4 A p s (by norm_num)]
  have e : (4 - 1 : ℕ) = 3 := rfl
  have h0 : ((-1 : ℂˣ) ^ 0 * A ^ (0 * (0 + 2))) ^ p = 1 := by simp
  have h1 : ((-1 : ℂˣ) ^ 1 * A ^ (1 * (1 + 2))) ^ p = (-A ^ 3) ^ p := by
    congr 1
    simp
  have h2 : ((-1 : ℂˣ) ^ 2 * A ^ (2 * (2 + 2))) ^ p = (A ^ 8) ^ p := by
    congr 1
    simp
  rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Chebyshev.S_zero, Chebyshev.S_one,
    Chebyshev.S_two, eval_one, eval_X, eval_sub, eval_pow, Units.val_one]
  constructor <;> intro h <;> rw [h] <;> ring

/-- Value on a diagram with a crossing, at a level where the third colour enters.  The circle
drawn with one kink, with the integer `p` written on it, is a diagram of the unknot with framing
`p`, and its coloured bracket at level `4` is the sum `1 + δ² (-A³)^p + (δ² - 1)² A^(8p)` of that
unknot: each colour `e_i` is twisted `p - 1` times, which makes up for the kink, where the
bracket of the kink coloured by `e_2` is `A⁸ (δ² - 1)`. -/
theorem colouredSum_four_kinkCode :
    ∀ (A : ℂˣ) (p : ℤ),
      (kinkCode 0).IsFramedDiagramOfSphere (kinkOrientation 0) (fun _ => p)
          (⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) ∧
        WRT.colouredSum A (Finset.range 3) (kinkCode 0) (kinkOrientation 0) (fun _ => p) =
          1 + ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * (((-A ^ 3) ^ p : ℂˣ) : ℂ) +
            (((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 - 1) ^ 2 * (((A ^ 8) ^ p : ℂˣ) : ℂ) := by
  intro A p
  obtain ⟨-, -, hD⟩ := FramedDiagramSanity.isFramedDiagramOfSphere_kinkCode_iff
  have hk := (hD p p).2 rfl
  exact ⟨hk, (isLinkSum_four_unknot_iff A p _).1
    (WRT.isLinkSum_of_isFramedDiagramOfSphere hk (r := 4) (by norm_num))⟩

/-- Value on a link with two linked components. At level `3`, for every unit `A`, the Hopf link
with the framings `p` and `q` has the sum `1 + δ² (μ^p + μ^q) - δ³ (A⁴ + A⁻⁴) μ^(p + q)`, where
`δ = -A² - A⁻²` is the value of a circle and `μ = -A³` is the factor of a full twist: the terms
are those of the empty sublink, of the two unknotted components, and of the Hopf link itself,
whose Kauffman bracket is `-δ (A⁴ + A⁻⁴)`.  The linking number of the two components does not
enter the twists.  For the framings `0` the sum is `1 + 2 δ² - δ³ (A⁴ + A⁻⁴)`, which is `2` at a
primitive twelfth root of unity. -/
theorem isLinkSum_three_hopfLink :
    ∀ (A : ℂˣ) (p q : ℤ),
      WRT.IsLinkSum 3 A
        (⟨Knot.hopfLink.toSphere, ![p, q]⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
        (1 + (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 *
            ((((-A ^ 3) ^ p : ℂˣ) : ℂ) + (((-A ^ 3) ^ q : ℂˣ) : ℂ)) -
          (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 3 * ((A : ℂ) ^ 4 + ((A⁻¹ : ℂˣ) : ℂ) ^ 4) *
            (((-A ^ 3) ^ (p + q) : ℂˣ) : ℂ)) := by
  intro A p q
  obtain ⟨f, hf⟩ := (PD.IsDiagramOf.toSphere
    PD.isDiagramOf_hopfCode_hopfLink).exists_isFramedDiagramOfSphere
    (L := (⟨Knot.hopfLink.toSphere, ![p, q]⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2))
  have h := WRT.isLinkSum_of_isFramedDiagramOfSphere hf (r := 3) (A := A) (by norm_num)
  have e3 : (3 - 1 : ℕ) = 2 := rfl
  rw [e3, WRT.colouredSum_three_hopfCode] at h
  obtain ⟨K, D, comp, par, e, -, -, -, -, h5⟩ := hf
  have hne : e (Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) ≠
      e (Example.hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) :=
    fun h => WRT.component_hopfCode.1 (e.injective h)
  rw [h5, h5] at h
  generalize e (Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) = i at h hne
  generalize e (Example.hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) = j at h hne
  fin_cases i <;> fin_cases j
  · exact absurd rfl hne
  · exact h
  · simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [add_comm q p, add_comm (((-A ^ 3) ^ q : ℂˣ) : ℂ)] at h
    exact h
  · exact absurd rfl hne

/-- Value on a link with two linked components, whatever diagram is used. At level `3` the Hopf
link with the framings `p` and `q` has the sum `1 + δ² (μ^p + μ^q) - δ³ (A⁴ + A⁻⁴) μ^(p + q)`
and no other. -/
theorem isLinkSum_three_hopfLink_iff :
    ∀ (A : ℂˣ) (p q : ℤ) (s : ℂ),
      WRT.IsLinkSum 3 A
          (⟨Knot.hopfLink.toSphere, ![p, q]⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) s ↔
        s = 1 + (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 *
            ((((-A ^ 3) ^ p : ℂˣ) : ℂ) + (((-A ^ 3) ^ q : ℂˣ) : ℂ)) -
          (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 3 * ((A : ℂ) ^ 4 + ((A⁻¹ : ℂˣ) : ℂ) ^ 4) *
            (((-A ^ 3) ^ (p + q) : ℂˣ) : ℂ) :=
  fun A p q _ => ⟨fun h => h.eq (isLinkSum_three_hopfLink A p q),
    fun h => h ▸ isLinkSum_three_hopfLink A p q⟩

/-- Property: the identity (11.3) of the source on the Hopf link. At level `3` and a primitive
twelfth root of unity, an unknot of framing `ε = ±1` around a strand can be blown down: the sum of
the Hopf link with the framings `ε` and `q` is the sum of the unknot with framing `ε` times that
of the unknot with framing `q - ε`. -/
theorem isLinkSum_three_hopfLink_blowDown :
    ∀ (A : ℂˣ), IsPrimitiveRoot (A : ℂ) 12 → ∀ (p q : ℤ), p = 1 ∨ p = -1 → ∀ (s u v : ℂ),
      WRT.IsLinkSum 3 A
          (⟨Knot.hopfLink.toSphere, ![p, q]⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) s →
      WRT.IsLinkSum 3 A
          (⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) u →
      WRT.IsLinkSum 3 A
          (⟨(Knot.unlink 1).toSphere, fun _ => q - p⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) v →
      s = u * v := by
  intro A hA p q hp s u v hs hu hv
  have hδ := WRT.loopValue_of_isPrimitiveRoot_twelve A hA
  have hAB : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv A
  have h4 : (A : ℂ) ^ 4 + ((A⁻¹ : ℂˣ) : ℂ) ^ 4 = -1 := by
    linear_combination (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 - 1) * hδ -
      (2 * ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) + 2) * hAB
  have hμ : ((-A ^ 3 : ℂˣ) : ℂ) ^ 2 = -1 := by
    rw [Units.val_neg, Units.val_pow_eq_pow_val]
    linear_combination WRT.pow_six_eq_neg_one hA
  rw [(isLinkSum_three_hopfLink_iff A p q s).1 hs, (isLinkSum_three_unknot A hA p u).1 hu,
    (isLinkSum_three_unknot A hA (q - p) v).1 hv, hδ, h4, zpow_add, zpow_sub]
  simp only [Units.val_mul]
  rcases hp with rfl | rfl
  · simp only [zpow_one]
    have hi : (((-A ^ 3)⁻¹ : ℂˣ) : ℂ) = -((-A ^ 3 : ℂˣ) : ℂ) := by
      rw [Units.val_inv_eq_inv_val, inv_eq_of_mul_eq_one_right]
      linear_combination -hμ
    rw [hi]
    linear_combination (((-A ^ 3) ^ q : ℂˣ) : ℂ) * hμ
  · simp only [zpow_neg, zpow_one, inv_inv]
    have hi : (((-A ^ 3)⁻¹ : ℂˣ) : ℂ) = -((-A ^ 3 : ℂˣ) : ℂ) := by
      rw [Units.val_inv_eq_inv_val, inv_eq_of_mul_eq_one_right]
      linear_combination -hμ
    rw [hi]
    linear_combination (((-A ^ 3) ^ q : ℂˣ) : ℂ) * hμ

/-- Property. The sums of a framed link are integer polynomials in `A` and `A⁻¹`: they lie in the
ring `ℤ[A, A⁻¹]`, the source's `ℤ[ζ^{1/4}, ζ^{-1/4}]`. -/
theorem isLinkSum_mem_closure :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (s : ℂ),
      WRT.IsLinkSum r A L s → s ∈ Subring.closure {(A : ℂ), ((A⁻¹ : ℂˣ) : ℂ)} :=
  fun _ _ _ _ _ h => h.mem_closure

/-- Non-example. At a primitive `4r`-th root of unity the sums of a framed link are algebraic
integers, so the number `1/2` is not a sum of any framed link at any level. -/
theorem not_isLinkSum_one_half :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      IsPrimitiveRoot (A : ℂ) (4 * r) → ¬ WRT.IsLinkSum r A L (1 / 2) := by
  intro n r A L hA h
  have hr := h.two_le
  exact WRT.not_isIntegral_one_half (h.isIntegral (N := 4 * r) (by omega) hA.pow_eq_one)

/-- Property. Sums pass to a framed link with the same framings whose link is isotopic to the
given one, the labels and directions of the components being kept. -/
theorem isLinkSum_of_isotopic :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (s : ℂ),
      L'.toLink.IsotopicB L.toLink → L'.framing = L.framing →
        WRT.IsLinkSum r A L s → WRT.IsLinkSum r A L' s :=
  fun _ _ _ _ _ _ hiso hfr h => h.of_isotopic hiso hfr

/-- Property. Isotopy invariance: the sums of a framed link are sums of every framed link isotopic
to it, where an isotopy of framed links, `Knot.IntFramedLink.IsotopicB`, may permute the
components and reverse some of them. -/
theorem isLinkSum_of_framedIsotopic :
    ∀ (m n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (s : ℂ),
      L.IsotopicB L' → WRT.IsLinkSum r A L s → WRT.IsLinkSum r A L' s :=
  fun _ _ _ _ _ _ _ hiso h => h.of_framedIsotopic hiso

/-- Property. The sums do not depend on the directions and on the numbering of the components,
which the framed links of the source do not have: reversing some components, or numbering the
components differently with the framings following them, does not change the sums. -/
theorem isLinkSum_reorient_reindex_iff :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (ε : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (s : ℂ),
      (WRT.IsLinkSum r A ⟨L.toLink.reorient ε, L.framing⟩ s ↔ WRT.IsLinkSum r A L s) ∧
        (WRT.IsLinkSum r A ⟨L.toLink.reindex σ, fun i => L.framing (σ i)⟩ s ↔
          WRT.IsLinkSum r A L s) :=
  fun _ _ _ _ ε σ _ => ⟨WRT.isLinkSum_reorient_iff ε, WRT.isLinkSum_reindex_iff σ⟩

/-- Property. The formula of the source.  From level `2` on, the values of the invariant `τ` of
a framed link `L` are the numbers `I(L) / (I(U₊)^σ₊ * I(U₋)^σ₋)`: here `I(L)` is a sum of `L`, the
numbers `I(U₊)` and `I(U₋)` are the brackets of the round circles with framing `1` and `-1`,
which are sums of the unknots with these framings, and `σ₊`, `σ₋` are the numbers of positive and
of negative eigenvalues of the linking matrix of `L`. -/
theorem isLinkValue_iff_exists_isLinkSum :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (t : ℂ),
      2 ≤ r →
        (WRT.IsLinkValue r A L t ↔ ∃ s : ℂ, WRT.IsLinkSum r A L s ∧
          t = s / (WRT.colouredStabilizer A (Finset.range (r - 1)) 1 ^
                ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
              WRT.colouredStabilizer A (Finset.range (r - 1)) (-1) ^
                ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia)) := by
  intro n r A L t hr
  have key : ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.IsFramedDiagramOfSphere o f L →
        WRT.diagramInvariant A r D o f = WRT.colouredSum A (Finset.range (r - 1)) D o f /
          (WRT.colouredStabilizer A (Finset.range (r - 1)) 1 ^
              ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
            WRT.colouredStabilizer A (Finset.range (r - 1)) (-1) ^
              ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia) := by
    intro D o f hD
    obtain ⟨e, he⟩ :=
      FramedDiagramSanity.exists_equiv_linkingMatrix_eq_of_isFramedDiagramOfSphere n D o f L hD
    have he' : ∀ a b, WRT.framedLinkingMatrix D o f a b =
        L.toLink.linkingMatrix L.framing (e a) (e b) := he
    rw [WRT.diagramInvariant_of_ne_one A (by omega),
      Matrix.posInertia_map_intCast_eq_of_equiv e _ _ he',
      Matrix.negInertia_map_intCast_eq_of_equiv e _ _ he']
  constructor
  · intro h
    obtain ⟨D, o, f, hD, rfl⟩ := (WRT.isLinkValue_iff_of_two_le hr).1 h
    exact ⟨_, WRT.isLinkSum_of_isFramedDiagramOfSphere hD hr, key D o f hD⟩
  · rintro ⟨s, ⟨-, D, o, f, hD, rfl⟩, rfl⟩
    rw [← key D o f hD]
    exact WRT.isLinkValue_of_isFramedDiagramOfSphere hD hr

/-- Value. At a primitive `4r`-th root of unity `A`, `r ≥ 2`, the unknot with framing `1` has a
sum `s ≠ 0` whose quotient `s / s = 1` by itself is a value of the invariant `τ`, as the formula
`τ(U₊) = I(U₊) / I(U₊)` of the source says. -/
theorem isLinkValue_unknot_one_of_isLinkSum :
    ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
      ∃ s : ℂ, s ≠ 0 ∧
        WRT.IsLinkSum r A
          (⟨(Knot.unlink 1).toSphere, fun _ => 1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) s ∧
        WRT.IsLinkValue r A
          (⟨(Knot.unlink 1).toSphere, fun _ => 1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (s / s) := by
  intro r A hr hA
  obtain ⟨s, s', hs, -, -, hp, -, -⟩ := isLinkSum_unknot_one_ne_zero r A hr hA
  refine ⟨s, hp, hs, ?_⟩
  rw [div_self hp]
  exact (LinkValueSanity.isLinkValue_unknot_one r A hr hA).1

end WRT.LinkSumSanity
