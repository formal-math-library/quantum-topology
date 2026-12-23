/-
Tests for the SO(3) Reshetikhin–Turaev invariant at odd levels.
-/
import Canon.WRT.SO3
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.WRT.OddLevelStabilizer
import Canon.Lemmas.WRT.Crossingless
import Canon.Lemmas.WRT.LinkValue
import Canon.Lemmas.WRT.KnotSurgery
import Canon.Lemmas.WRT.KnotSum
import Canon.Lemmas.WRT.OrientationChange
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.LinkPoly.BracketLoopOne
import Canon.Diagram.FramedDiagram.Sanity
import Canon.Kirby.Surgery.Sanity
import Canon.Lemmas.Braid.ClosureSurgeryMirror
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Kirby.SurgeryOriented
import Canon.Lemmas.WRT.HopfLevelThree
import Canon.Lemmas.WRT.LinkSumUnique

namespace WRT.SO3Sanity

open scoped Manifold ContDiff

open Complex Diagram WRT

/-! ### The root of unity and the constant -/

/-- Value. The root of unity `A` of level `r ≥ 1` is a primitive `2r`-th root of unity, with
`A² = exp(2π i / r)` and `A⁴ = exp(4π i / r)`, the variables `q` and `t` of the sources. -/
theorem root_isPrimitiveRoot :
    ∀ r : ℕ, 1 ≤ r → IsPrimitiveRoot ((IsSO3Value.root r : ℂˣ) : ℂ) (2 * r) ∧
      ((IsSO3Value.root r : ℂˣ) : ℂ) ^ 2 = cexp (2 * Real.pi * I / r) ∧
      ((IsSO3Value.root r : ℂˣ) : ℂ) ^ 4 = cexp (4 * Real.pi * I / r) := by
  intro r hr
  have hA : ((IsSO3Value.root r : ℂˣ) : ℂ) = cexp (Real.pi * I / r) := rfl
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  refine ⟨?_, ?_, ?_⟩
  · have h := Complex.isPrimitiveRoot_exp (2 * r) (by omega)
    have e : 2 * Real.pi * I / ((2 * r : ℕ) : ℂ) = Real.pi * I / r := by
      push_cast
      field_simp
    rwa [e] at h
  · rw [hA, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · rw [hA, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

/-- Value. The constant `η' = 2μ` in front is `(A² - A⁻²) / √(-r)`, as Detcherry, Kalfagianni
and Yang define it, with `√(-r) = i √r`. -/
theorem two_mu_eq :
    ∀ r : ℕ, 1 ≤ r → ((2 * IsSO3Value.mu r : ℝ) : ℂ) =
      (((IsSO3Value.root r : ℂˣ) : ℂ) ^ 2 - (((IsSO3Value.root r : ℂˣ) : ℂ)⁻¹) ^ 2) /
        (I * Real.sqrt r) := by
  intro r hr
  have hA : ((IsSO3Value.root r : ℂˣ) : ℂ) = cexp (Real.pi * I / r) := rfl
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hs : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr0).ne'
  have h2 : cexp (Real.pi * I / r) ^ 2 = cexp (((2 * Real.pi / r : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2' : (cexp (Real.pi * I / r))⁻¹ ^ 2 = cexp (-((2 * Real.pi / r : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold IsSO3Value.mu
  rw [hA, h2, h2', Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sin, Complex.sin,
    eq_div_iff (mul_ne_zero Complex.I_ne_zero hs)]
  push_cast
  field_simp
  linear_combination (cexp (-(2 * ↑Real.pi * I / ↑r)) - cexp (2 * ↑Real.pi * I / ↑r)) * Complex.I_sq

/-- Value. The values of `μω` on the framed unknots `U`, `U₋` and `U₊`, of framings `0`, `-1` and
`1`, as in Remark 4.2 of Chen and Yang: `⟨μω⟩_U⁻¹ = (2/√r) sin(2π/r)` and
`⟨μω⟩_{U₋} = exp((3/r + (r+1)/4) π i)`, and `κ = ⟨μω⟩_{U₊}` is the inverse of `⟨μω⟩_{U₋}`. -/
theorem mu_mul_colouredStabilizer :
    ∀ r : ℕ, Odd r → 3 ≤ r →
      ((IsSO3Value.mu r : ℂ) *
          colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) 0)⁻¹
        = ((2 / Real.sqrt r * Real.sin (2 * Real.pi / r) : ℝ) : ℂ) ∧
      (IsSO3Value.mu r : ℂ) * colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) (-1)
        = cexp ((3 / r + (r + 1) / 4) * Real.pi * I) ∧
      (IsSO3Value.mu r : ℂ) * colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) 1
        = cexp (-((3 / r + (r + 1) / 4) * Real.pi * I)) := by
  intro r hr h3
  unfold IsSO3Value.mu
  refine ⟨?_, mu_mul_colouredStabilizer_neg_one hr h3 _ rfl,
    mu_mul_colouredStabilizer_one hr h3 _ rfl⟩
  rw [mu_mul_colouredStabilizer_zero hr h3 _ rfl, ← Complex.ofReal_inv, inv_div]
  congr 1
  ring

/-! ### Values on diagrams -/

/-- Property. In Lickorish's form, as in Remark 4.2 of Chen and Yang: for odd `r ≥ 3` the value
on a framed diagram is `⟨μω⟩_U⁻¹ ⟨μω⟩_{U₋}^σ ⟨μω, …, μω⟩_D`, with the unknots `U` and `U₋` of
framings `0` and `-1`. -/
theorem diagramValue_eq_lickorish :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      IsSO3Value.diagramValue r D o f =
        ((IsSO3Value.mu r : ℂ) *
            colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) 0)⁻¹ *
          ((IsSO3Value.mu r : ℂ) *
              colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) (-1)) ^
            ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature *
          ((IsSO3Value.mu r : ℂ) ^ Fintype.card D.Component *
            colouredSum (IsSO3Value.root r) (Finset.range (r - 1)) D o f) := by
  intro r hr h3 D o f
  unfold IsSO3Value.diagramValue IsSO3Value.mu
  rw [two_mu_mul_zpow_neg hr h3 (IsSO3Value.root r) rfl]

/-- Property. The value on a framed diagram does not depend on the orientation of the diagram,
which the formula of the sources, for a framed link without orientation, does not mention:
reversing components keeps their writhes, hence the bracket, and conjugates the linking matrix
by a diagonal matrix of signs, which keeps its signature. -/
theorem diagramValue_orientation :
    ∀ (r : ℕ) (D : PD) (o o' : D.Orientation) (f : D.Component → ℤ),
      IsSO3Value.diagramValue r D o f = IsSO3Value.diagramValue r D o' f := by
  intro r D o o' f
  unfold IsSO3Value.diagramValue Matrix.signature Matrix.posInertia Matrix.negInertia
  rw [colouredSum_orientation _ _ D o o' f, charpoly_framedLinkingMatrix_orientation D o' o f]

/-- Property. On a diagram without crossings, a family of disjoint circles `c` with framings
`f c`, the value is a product over the circles: with `μ = sin(2π/r) / √r` and `⟨ω⟩_ε` the Kirby
colour on the unknot with framing `ε`, it is
`(μ ⟨ω⟩_0)⁻¹ ∏_c (μ ⟨ω⟩_{-1})^(sign (f c)) μ ⟨ω⟩_{f c}`. -/
theorem diagramValue_of_numCrossings_eq_zero :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.numCrossings = 0 →
      IsSO3Value.diagramValue r D o f =
        ((IsSO3Value.mu r : ℂ) *
            colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) 0)⁻¹ *
          ∏ c, (((IsSO3Value.mu r : ℂ) *
                colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) (-1)) ^
                  Int.sign (f c) *
              ((IsSO3Value.mu r : ℂ) *
                colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) (f c))) := by
  intro r hr h3 D o f h
  have hm : (IsSO3Value.mu r : ℂ) *
      colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) (-1) ≠ 0 := by
    have := mu_mul_colouredStabilizer_neg_one hr h3 (IsSO3Value.root r) rfl
    unfold IsSO3Value.mu
    rw [this]
    exact Complex.exp_ne_zero _
  rw [diagramValue_eq_lickorish r hr h3,
    signature_framedLinkingMatrix_of_numCrossings_eq_zero D o f h,
    colouredSum_of_numCrossings_eq_zero _ _ D o f h, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, prod_zpow_eq_zpow_sum hm, Finset.card_univ,
    mul_assoc]

/-- Value. On the empty diagram, a surgery diagram of the 3-sphere, the value is
`2 sin(2π/r) / √r`. -/
theorem diagramValue_empty :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (o : Example.empty.Orientation)
      (f : Example.empty.Component → ℤ),
      IsSO3Value.diagramValue r Example.empty o f
        = ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) := by
  intro r hr h3 o f
  have hE : IsEmpty Example.empty.Component :=
    Fintype.card_eq_zero_iff.mp (Example.empty.card_component_of_numCrossings_eq_zero rfl)
  have h0 := mu_mul_colouredStabilizer_zero hr h3 (IsSO3Value.root r) rfl
  rw [diagramValue_of_numCrossings_eq_zero r hr h3 _ o f rfl, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one]
  unfold IsSO3Value.mu
  rw [h0, ← Complex.ofReal_inv, inv_div]

/-- The value on the round circle with framing `p`, as a product of three numbers. -/
theorem diagramValue_unknot_eq :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (o : Example.unknot.Orientation) (p : ℤ),
      IsSO3Value.diagramValue r Example.unknot o (fun _ => p) =
        ((IsSO3Value.mu r : ℂ) *
            colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) 0)⁻¹ *
          (((IsSO3Value.mu r : ℂ) *
              colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) (-1)) ^ Int.sign p *
            ((IsSO3Value.mu r : ℂ) *
              colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) p)) := by
  intro r hr h3 o p
  have hc : Fintype.card Example.unknot.Component = 1 :=
    Example.unknot.card_component_of_numCrossings_eq_zero rfl
  rw [diagramValue_of_numCrossings_eq_zero r hr h3 _ o _ rfl, Finset.prod_const,
    Finset.card_univ, hc, pow_one]

/-- Value. On the round circle with framing `0`, a surgery diagram of `S² × S¹`, the value
is `1`. -/
theorem diagramValue_unknot_zero :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ o : Example.unknot.Orientation,
      IsSO3Value.diagramValue r Example.unknot o (fun _ => 0) = 1 := by
  intro r hr h3 o
  have hne := mu_mul_colouredStabilizer_zero_ne_zero hr h3 (IsSO3Value.root r) rfl
  rw [diagramValue_unknot_eq r hr h3 o 0, Int.sign_zero, zpow_zero, one_mul]
  exact inv_mul_cancel₀ hne

/-- Value. On the round circle with framing `1` or `-1`, which are surgery diagrams of the
3-sphere, the value is `2 sin(2π/r) / √r`, the value on the empty diagram. -/
theorem diagramValue_unknot_one :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ o : Example.unknot.Orientation,
      IsSO3Value.diagramValue r Example.unknot o (fun _ => 1)
          = ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ∧
        IsSO3Value.diagramValue r Example.unknot o (fun _ => -1)
          = ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) := by
  intro r hr h3 o
  have h0 := mu_mul_colouredStabilizer_zero hr h3 (IsSO3Value.root r) rfl
  have hm := mu_mul_colouredStabilizer_neg_one hr h3 (IsSO3Value.root r) rfl
  have hpm := mu_mul_colouredStabilizer_one_mul_neg_one hr h3 (IsSO3Value.root r) rfl
  have hmne : ((Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) *
      colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) (-1) ≠ 0 := by
    rw [hm]
    exact Complex.exp_ne_zero _
  constructor
  · rw [diagramValue_unknot_eq r hr h3 o 1, Int.sign_one, zpow_one]
    unfold IsSO3Value.mu
    rw [mul_comm (_ * colouredStabilizer _ _ (-1)), hpm, mul_one, h0, ← Complex.ofReal_inv,
      inv_div]
  · rw [diagramValue_unknot_eq r hr h3 o (-1), Int.sign_neg, Int.sign_one, zpow_neg, zpow_one]
    unfold IsSO3Value.mu
    rw [inv_mul_cancel₀ hmne, mul_one, h0, ← Complex.ofReal_inv, inv_div]

/-- Value. On the round circle with framing `p`, a surgery diagram of the lens space `L(p, 1)`,
the value is
`(2/r) exp(-sign(p) (-3/r - (r+1)/4) π i) ∑_n sin²(2(n+1)π/r) (-exp(π i/r))^(p(n²+2n))`, the sum
over `0 ≤ n ≤ r - 2`: the surgery formula (4.1) of Chen and Yang for the unknot, whose coloured
Jones polynomials are `1`. -/
theorem diagramValue_unknot :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (o : Example.unknot.Orientation) (p : ℤ),
      IsSO3Value.diagramValue r Example.unknot o (fun _ => p) =
        2 / r * cexp (-(Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) * Real.pi * I) *
          ∑ n ∈ Finset.range (r - 1), (Real.sin (2 * (n + 1) * Real.pi / r) : ℂ) ^ 2 *
            (-cexp (Real.pi * I / r)) ^ (p * ((n : ℤ) ^ 2 + 2 * n)) := by
  intro r hr h3 o p
  rw [diagramValue_unknot_eq r hr h3 o p, ← lickorish_unknot hr h3 (IsSO3Value.root r) rfl p,
    mul_assoc]
  rfl

/-- Property. On a diagram `P` with one component, a diagram of a knot with any number of
crossings, carrying the framing `p`, the value is given by the surgery formula (4.1) of Chen and
Yang: it is
`(2/r) exp(-sign(p) (-3/r - (r+1)/4) π i) ∑_n sin²(2(n+1)π/r) (-exp(π i/r))^(p(n²+2n)) J_(n+1)`,
the sum over `0 ≤ n ≤ r - 2`, where `J_(n+1)` is the value at `A = exp(π i / r)` of the coloured
Jones polynomial of colour `n + 1` of the diagram, normalised to be `1` on the unknot. -/
theorem diagramValue_knot :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (P : PD) (op : P.Orientation) (p : ℤ),
      Fintype.card P.Component = 1 →
      IsSO3Value.diagramValue r P op (fun _ => p) =
        2 / r * cexp (-(Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) * Real.pi * I) *
          ∑ n ∈ Finset.range (r - 1), (Real.sin (2 * (n + 1) * Real.pi / r) : ℂ) ^ 2 *
            (-cexp (Real.pi * I / r)) ^ (p * ((n : ℤ) ^ 2 + 2 * n)) *
            RatFunc.eval (algebraMap ℚ ℂ) (cexp (Real.pi * I / r))
              (LinkPoly.coloredJonesRatio P op (n + 1)) := by
  intro r hr h3 P op p hcard
  obtain ⟨s₀, hs₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have : Unique P.Component := ⟨⟨s₀⟩, hs₀⟩
  have hsig : ((framedLinkingMatrix P op fun _ => p).map (Int.cast : ℤ → ℝ)).signature
      = Int.sign p := by
    rw [Matrix.signature_map_intCast_of_subsingleton _ default]
    simp [framedLinkingMatrix]
  rw [diagramValue_eq_lickorish r hr h3, hcard, hsig, pow_one]
  unfold IsSO3Value.mu
  exact lickorish_knot hr h3 (IsSO3Value.root r) rfl P op hcard p

/-- Property. In the form of Detcherry, Kalfagianni and Yang, with the even colours only.  Write
`η' = 2 sin(2π/r) / √r`, let `ω' = ∑ ⟨e_i⟩ e_i` over the even `i ≤ r - 2`, and `κ' = η' ⟨ω'⟩_{U₊}`
with the unknot `U₊` of framing `1`.  On a diagram `D` without crossings, with `n` circles, the
value is `η'^(1 + n) κ'^(-σ) ⟨ω', …, ω'⟩_D`. -/
theorem diagramValue_eq_even_of_numCrossings_eq_zero :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.numCrossings = 0 →
      IsSO3Value.diagramValue r D o f =
        ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ^
            (1 + Fintype.card D.Component) *
          (((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) *
            colouredStabilizer (IsSO3Value.root r) ((Finset.range (r - 1)).filter Even) 1) ^
              (-((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature) *
          colouredSum (IsSO3Value.root r) ((Finset.range (r - 1)).filter Even) D o f := by
  intro r hr h3 D o f h
  have he := colouredStabilizer_range_eq_two_mul_even hr h3 (IsSO3Value.root r) rfl
  have hη : ((2 * (Real.sin (2 * Real.pi / r) / Real.sqrt r) : ℝ) : ℂ)
      = ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) := by
    congr 1
    ring
  have hμ : ((Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ)
      = ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) / 2 := by
    push_cast
    ring
  unfold IsSO3Value.diagramValue IsSO3Value.mu
  rw [colouredSum_of_numCrossings_eq_zero _ _ D o f h,
    colouredSum_of_numCrossings_eq_zero _ _ D o f h, hη, he 1]
  simp only [he]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hμ]
  generalize ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) = η
  rw [show η / 2 * (2 * colouredStabilizer (IsSO3Value.root r)
      ((Finset.range (r - 1)).filter Even) 1) = η * colouredStabilizer (IsSO3Value.root r)
      ((Finset.range (r - 1)).filter Even) 1 by ring, div_pow]
  field_simp
  ring

/-- Property. On `k` disjoint circles with framings `f c`, a surgery diagram of the connected sum
of the manifolds `M_c` of the circles, the value is `η' ∏_c (RT(M_c) / η')` with
`η' = 2 sin(2π/r) / √r` the value of the 3-sphere: the invariant of a connected sum of two
manifolds is the product of their invariants divided by `η'`. -/
theorem diagramValue_unlink :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (k : ℕ) (o : (Example.unlink k).Orientation)
      (f : (Example.unlink k).Component → ℤ) (o₁ : Example.unknot.Orientation),
      IsSO3Value.diagramValue r (Example.unlink k) o f =
        ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) *
          ∏ c, (IsSO3Value.diagramValue r Example.unknot o₁ (fun _ => f c) /
            ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ)) := by
  intro r hr h3 k o f o₁
  have h0 := mu_mul_colouredStabilizer_zero hr h3 (IsSO3Value.root r) rfl
  have hne : (IsSO3Value.mu r : ℂ) *
      colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) 0 ≠ 0 :=
    mu_mul_colouredStabilizer_zero_ne_zero hr h3 (IsSO3Value.root r) rfl
  have hη : ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ)
      = ((IsSO3Value.mu r : ℂ) *
        colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) 0)⁻¹ := by
    unfold IsSO3Value.mu
    rw [h0, ← Complex.ofReal_inv, inv_div]
  rw [diagramValue_of_numCrossings_eq_zero r hr h3 _ o f rfl, hη]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [diagramValue_unknot_eq r hr h3 o₁ (f c), div_eq_mul_inv, inv_inv, mul_comm (_)⁻¹,
    mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- Non-example. For `r ≥ 5` the value on the empty diagram is not `1`: the invariant is not
normalised to be `1` on the 3-sphere. -/
theorem diagramValue_empty_ne_one :
    ∀ (r : ℕ), Odd r → 5 ≤ r → ∀ (o : Example.empty.Orientation)
      (f : Example.empty.Component → ℤ), IsSO3Value.diagramValue r Example.empty o f ≠ 1 := by
  intro r hr h5 o f h
  rw [diagramValue_empty r hr (by omega) o f] at h
  have h1 : 2 * Real.sin (2 * Real.pi / r) / Real.sqrt r = 1 := by exact_mod_cast h
  have hr5 : (5 : ℝ) ≤ r := by exact_mod_cast h5
  have hs : (2 : ℝ) < Real.sqrt r := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have h2 : 2 * Real.sin (2 * Real.pi / r) = Real.sqrt r := by
    field_simp at h1
    exact h1
  have := Real.sin_le_one (2 * Real.pi / r)
  linarith

/-- Property. Comparison with the invariant `τ` of the same diagram that is normalised to be `1`
on the 3-sphere, `WRT.diagramInvariant` at `A = exp(π i / r)`: with `μ = sin(2π/r) / √r`, with
`n` the number of components and `σ₊`, `σ₋` the numbers of positive and negative eigenvalues of
the linking matrix, the value is `(2 sin(2π/r) / √r) μ^(n - σ₊ - σ₋) τ`. -/
theorem diagramValue_eq_diagramInvariant :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      IsSO3Value.diagramValue r D o f =
        ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) *
          ((Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ^
            ((Fintype.card D.Component : ℤ)
              - ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).posInertia
              - ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).negInertia) *
          diagramInvariant (IsSO3Value.root r) r D o f := by
  intro r hr h3 D o f
  have h0 := mu_mul_colouredStabilizer_zero hr h3 (IsSO3Value.root r) rfl
  have hm := mu_mul_colouredStabilizer_neg_one hr h3 (IsSO3Value.root r) rfl
  have hpm := mu_mul_colouredStabilizer_one_mul_neg_one hr h3 (IsSO3Value.root r) rfl
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hμ0 : ((Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (div_pos (sin_two_pi_div_pos h3) (Real.sqrt_pos.mpr hr0)).ne'
  rw [diagramValue_eq_lickorish r hr h3]
  set μ : ℂ := ((Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) with hμ
  set a : ℂ := μ * colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) (-1) with ha
  have ha0 : a ≠ 0 := by
    rw [hm]
    exact Complex.exp_ne_zero _
  have hu1 : colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) 1 = a⁻¹ / μ := by
    rw [eq_div_iff hμ0, mul_comm]
    exact eq_inv_of_mul_eq_one_left hpm
  have hu2 : colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) (-1) = a / μ := by
    rw [ha, mul_div_cancel_left₀ _ hμ0]
  unfold diagramInvariant Matrix.signature IsSO3Value.mu
  rw [if_neg (show ¬ r = 1 by omega), ← hμ, ← ha, hu1, hu2, h0, ← Complex.ofReal_inv, inv_div,
    zpow_sub₀ ha0, zpow_sub₀ hμ0, zpow_sub₀ hμ0, zpow_natCast, zpow_natCast, zpow_natCast,
    zpow_natCast, zpow_natCast, div_pow, div_pow, inv_pow]
  field_simp

/-- Value. At level `3` the invariant is trivial: every framed diagram, with any crossings, has
the value `1`. -/
theorem diagramValue_three :
    ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      IsSO3Value.diagramValue 3 D o f = 1 := by
  intro D o f
  have h3 : Odd 3 := by decide
  have h33 : 3 ≤ 3 := le_refl 3
  have hA : ((IsSO3Value.root 3 : ℂˣ) : ℂ) = cexp (Real.pi * I / (3 : ℕ)) := rfl
  have hAinv : (((IsSO3Value.root 3)⁻¹ : ℂˣ) : ℂ) = cexp (-(Real.pi * I / (3 : ℕ))) := by
    rw [Units.val_inv_eq_inv_val, hA, Complex.exp_neg]
  -- `A + A⁻¹ = 2 cos(π/3) = 1`
  have hsum : ((IsSO3Value.root 3 : ℂˣ) : ℂ) + (((IsSO3Value.root 3)⁻¹ : ℂˣ) : ℂ) = 1 := by
    have hc : Complex.cos ((Real.pi / 3 : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_three]
      norm_num
    have e1 : (Real.pi : ℂ) * I / ((3 : ℕ) : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [hA, hAinv, e1, ← neg_mul]
    unfold Complex.cos at hc
    linear_combination 2 * hc
  have hloop : -((IsSO3Value.root 3 ^ 2 : ℂˣ) : ℂ) - ((IsSO3Value.root 3 ^ 2)⁻¹ : ℂˣ) = 1 := by
    have h1 : ((IsSO3Value.root 3 : ℂˣ) : ℂ) * (((IsSO3Value.root 3)⁻¹ : ℂˣ) : ℂ) = 1 := by simp
    rw [neg_sq_sub_inv_sq]
    linear_combination (-((IsSO3Value.root 3 : ℂˣ) : ℂ) - (((IsSO3Value.root 3)⁻¹ : ℂˣ) : ℂ) - 1)
      * hsum + 2 * h1
  -- the twist factors of the colours `e_0` and `e_1` are `1`
  have hcube : ((IsSO3Value.root 3 : ℂˣ) : ℂ) ^ 3 = -1 := by
    rw [hA, ← Complex.exp_nat_mul]
    have e : ((3 : ℕ) : ℂ) * (Real.pi * I / (3 : ℕ)) = Real.pi * I := by
      push_cast
      ring
    rw [e, Complex.exp_pi_mul_I]
  have ht0 : twistFactor (IsSO3Value.root 3) 0 = 1 := by simp [twistFactor]
  have ht1 : twistFactor (IsSO3Value.root 3) 1 = 1 := by
    apply Units.ext
    simp [twistFactor, hcube]
  -- every twisted colour has the value `2` at `1`
  have hcol : ∀ k : ℤ, (twistedColor (IsSO3Value.root 3) (Finset.range (3 - 1)) k).eval 1
      = (2 : ℂ) := by
    intro k
    have e : (3 - 1 : ℕ) = 2 := rfl
    unfold twistedColor
    rw [e, Polynomial.eval_finsetSum, Finset.sum_range_succ, Finset.sum_range_one, hloop, ht0,
      ht1]
    simp
    norm_num
  have hS : colouredSum (IsSO3Value.root 3) (Finset.range (3 - 1)) D o f
      = 2 ^ Fintype.card D.Component := by
    unfold colouredSum
    rw [LinkPoly.multiBracketAt_eq_prod_eval_one _ hsum]
    simp only [hcol, Finset.prod_const, Finset.card_univ]
  -- the constants
  have hsin : Real.sin (2 * Real.pi / (3 : ℕ)) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hmu : IsSO3Value.mu 3 = 1 / 2 := by
    unfold IsSO3Value.mu
    rw [hsin, Nat.cast_ofNat]
    have : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
  have hk : (IsSO3Value.mu 3 : ℂ) *
      colouredStabilizer (IsSO3Value.root 3) (Finset.range (3 - 1)) 1 = 1 := by
    have h := mu_mul_colouredStabilizer_one h3 h33 (IsSO3Value.root 3) rfl
    have e : -((3 / ((3 : ℕ) : ℂ) + (((3 : ℕ) : ℂ) + 1) / 4) * Real.pi * I)
        = -(2 * Real.pi * I) := by
      push_cast
      ring
    unfold IsSO3Value.mu
    rw [h, e, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  unfold IsSO3Value.diagramValue
  rw [hk, one_zpow, hS, hmu, ← mul_pow]
  norm_num

/-! ### Diagrams with crossings -/

/-- Property. The value is the same on any two framed diagrams of one framed knot in the
3-sphere, whatever their crossings: the coloured brackets agree, since the coloured Jones
polynomials of a diagram depend only on the knot, and the linking matrix of either diagram is
the framing.  So the value computed for a surgery on a framed knot does not depend on the diagram
drawn for the knot. -/
theorem diagramValue_eq_of_isFramedDiagramOfSphere :
    ∀ (r : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D D' : PD) (o : D.Orientation) (o' : D'.Orientation) (f : D.Component → ℤ)
      (f' : D'.Component → ℤ),
      D.IsFramedDiagramOfSphere o f L → D'.IsFramedDiagramOfSphere o' f' L →
        IsSO3Value.diagramValue r D o f = IsSO3Value.diagramValue r D' o' f' := by
  intro r L D D' o o' f f' h h'
  obtain ⟨u⟩ := h.nonempty_unique
  obtain ⟨u'⟩ := h'.nonempty_unique
  have hsig : ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature
      = Int.sign (L.framing 0) := by
    rw [Matrix.signature_map_intCast_of_subsingleton _ default]
    simp [framedLinkingMatrix, h.apply_eq_framing]
  have hsig' : ((framedLinkingMatrix D' o' f').map (Int.cast : ℤ → ℝ)).signature
      = Int.sign (L.framing 0) := by
    rw [Matrix.signature_map_intCast_of_subsingleton _ default]
    simp [framedLinkingMatrix, h'.apply_eq_framing]
  unfold IsSO3Value.diagramValue
  rw [colouredSum_eq_of_isFramedDiagramOfSphere _ _ h h', hsig, hsig', Fintype.card_unique,
    Fintype.card_unique]

/-- Property. A surgery on a framed link gives one value, whatever diagram is drawn for the link:
any two framed diagrams of one framed link in the 3-sphere, with any number of components, have
the same coloured brackets and linking matrices with the same signature, hence the same value. -/
theorem existsUnique_diagramValue_of_framedLink :
    ∀ (r n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃! z : ℂ, ∃ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
        D.IsFramedDiagramOfSphere o f L ∧ z = IsSO3Value.diagramValue r D o f := by
  intro r n L
  obtain ⟨D, o, f, h⟩ := exists_isFramedDiagramOfSphere L
  refine ⟨_, ⟨D, o, f, h, rfl⟩, ?_⟩
  rintro z ⟨D', o', f', h', rfl⟩
  obtain ⟨hp, hn⟩ := inertia_framedLinkingMatrix_eq h' h
  have hc : Fintype.card D'.Component = Fintype.card D.Component := by
    obtain ⟨-, -, -, -, e, -⟩ := h
    obtain ⟨-, -, -, -, e', -⟩ := h'
    rw [Fintype.card_congr e, Fintype.card_congr e']
  unfold IsSO3Value.diagramValue Matrix.signature
  rw [hp, hn, hc, colouredSum_eq_of_framedDiagrams _ _ h' h]

/-- Value. A diagram with a crossing.  The circle with one positive curl has one crossing and the
writhe `1`; carrying the integer `p` it is a diagram of the unknot with framing `p`, and its value
is the value of the round circle carrying `p`, for every `p`: the `p - 1` full twists that are
put into the colours make up for the curl.  With `p = 1`, its blackboard framing, it is a surgery
diagram of the 3-sphere and has the value `2 sin(2π/r) / √r`; with `p = 0` it is a surgery diagram
of `S² × S¹` and has the value `1`. -/
theorem diagramValue_kinkCode :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ o : Example.unknot.Orientation,
      (kinkCode 0).numCrossings = 1 ∧ (kinkCode 0).writhe (kinkOrientation 0) = 1 ∧
        (∀ p : ℤ, IsSO3Value.diagramValue r (kinkCode 0) (kinkOrientation 0) (fun _ => p)
          = IsSO3Value.diagramValue r Example.unknot o (fun _ => p)) ∧
        IsSO3Value.diagramValue r (kinkCode 0) (kinkOrientation 0) (fun _ => 1)
          = ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ∧
        IsSO3Value.diagramValue r (kinkCode 0) (kinkOrientation 0) (fun _ => 0) = 1 := by
  intro r hr h3 o
  obtain ⟨hn, hw, hk⟩ := Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_kinkCode_iff
  have key : ∀ p : ℤ, IsSO3Value.diagramValue r (kinkCode 0) (kinkOrientation 0) (fun _ => p)
      = IsSO3Value.diagramValue r Example.unknot o (fun _ => p) := fun p =>
    diagramValue_eq_of_isFramedDiagramOfSphere r _ _ _ _ _ _ _ ((hk p p).2 rfl)
      (Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unknot p o)
  exact ⟨hn, hw, key, (key 1).trans (diagramValue_unknot_one r hr h3 o).1,
    (key 0).trans (diagramValue_unknot_zero r hr h3 o)⟩

/-- Value. The curl is a full twist, and the integer on a component is its framing.  The bracket of
the circle with one positive curl, coloured by the Kirby colour without any twist, is the value
of the colour on the unknot with framing `1`, the blackboard framing of the curl, and not the one
on the unknot with framing `0`; and yet this diagram carrying the integer `0` has the value `1`
of the round circle carrying `0`, since the colours are twisted by the integer less the writhe. -/
theorem diagramValue_kinkCode_zero :
    ∀ (r : ℕ), Odd r → 3 ≤ r →
      LinkPoly.multiBracketAt (IsSO3Value.root r) (kinkCode 0)
          (fun _ => twistedColor (IsSO3Value.root r) (Finset.range (r - 1)) 0)
        = colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) 1 ∧
      IsSO3Value.diagramValue r (kinkCode 0) (kinkOrientation 0) (fun _ => 0) = 1 := by
  intro r hr h3
  have o₁ : Example.unknot.Orientation := Example.unlinkOrientation 1 fun _ => true
  obtain ⟨-, -, hk⟩ := Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_kinkCode_iff
  have hcard : Fintype.card (kinkCode 0).Component = 1 := by
    rw [PD.card_component]
    decide
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have hlink : (kinkCode 0).linking (kinkOrientation 0) x x = 1 := by
    unfold PD.linking
    rw [Finset.sum_filter, Fin.sum_univ_one, if_pos ⟨(hx _), (hx _)⟩]
    exact sign_kinkCode 0
  have hc : Fintype.card Example.unknot.Component = 1 :=
    Example.unknot.card_component_of_numCrossings_eq_zero rfl
  refine ⟨?_, (diagramValue_kinkCode r hr h3 o₁).2.2.2.2⟩
  have h1 : colouredSum (IsSO3Value.root r) (Finset.range (r - 1)) (kinkCode 0)
      (kinkOrientation 0) (fun _ => 1)
      = LinkPoly.multiBracketAt (IsSO3Value.root r) (kinkCode 0) fun _ =>
        twistedColor (IsSO3Value.root r) (Finset.range (r - 1)) 0 := by
    unfold colouredSum
    congr 1
    funext c
    rw [hx c, hlink, sub_self]
  have hU : Example.unknot.IsFramedDiagramOfSphere o₁ (fun _ => 1)
      ⟨(Knot.unlink 1).toSphere, fun _ => 1⟩ :=
    Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unknot 1 o₁
  rw [← h1, colouredSum_eq_of_isFramedDiagramOfSphere _ _ ((hk 1 1).2 rfl) hU,
    colouredSum_of_numCrossings_eq_zero _ _ Example.unknot o₁ _ rfl, Finset.prod_const,
    Finset.card_univ, hc, pow_one]

/-- Property. The form of Detcherry, Kalfagianni and Yang, with the even colours only, on diagrams
with crossings.  Write `η' = 2 sin(2π/r) / √r`, let `ω' = ∑ ⟨e_i⟩ e_i` over the even `i ≤ r - 2`,
and `κ' = η' ⟨ω'⟩_{U₊}` with the unknot `U₊` of framing `1`.  On every framed diagram `(D, f)`,
with any number of crossings, of the unknot with framing `p` (a surgery diagram of the lens space
`L(p, 1)`), whose linking matrix has the signature `sign p`, the value is
`η'² κ'^(-sign p) ⟨ω'⟩_D`, the bracket being that of the framed diagram coloured by `ω'`. -/
theorem diagramValue_eq_even_of_isFramedDiagramOfSphere_unknot :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (p : ℤ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.IsFramedDiagramOfSphere o f ⟨(Knot.unlink 1).toSphere, fun _ => p⟩ →
      IsSO3Value.diagramValue r D o f =
        ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ^ (1 + 1) *
          (((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) *
            colouredStabilizer (IsSO3Value.root r) ((Finset.range (r - 1)).filter Even) 1) ^
              (-Int.sign p) *
          colouredSum (IsSO3Value.root r) ((Finset.range (r - 1)).filter Even) D o f := by
  intro r hr h3 p D o f h
  have o₁ : Example.unknot.Orientation := Example.unlinkOrientation 1 fun _ => true
  have hU : Example.unknot.IsFramedDiagramOfSphere o₁ (fun _ => p)
      ⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :=
    Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unknot p o₁
  have hc : Fintype.card Example.unknot.Component = 1 :=
    Example.unknot.card_component_of_numCrossings_eq_zero rfl
  rw [diagramValue_eq_of_isFramedDiagramOfSphere r _ D Example.unknot o o₁ f _ h hU,
    diagramValue_eq_even_of_numCrossings_eq_zero r hr h3 Example.unknot o₁ _ rfl,
    colouredSum_eq_of_isFramedDiagramOfSphere _ _ h hU,
    signature_framedLinkingMatrix_of_numCrossings_eq_zero _ _ _ rfl, Finset.sum_const,
    Finset.card_univ, hc, one_smul]

/-! ### Values of manifolds -/

/-- Example. The 3-sphere, with its orientation as the boundary of the 4-ball, has the value
`2 sin(2π/r) / √r` for every odd `r ≥ 3`: it is the result of surgery on the empty link, whose
diagram is the empty diagram. -/
theorem isSO3Value_sphere :
    ∀ (r : ℕ), Odd r → 3 ≤ r →
      IsSO3Value r (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
        ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) := by
  intro r hr h3
  obtain ⟨e, he⟩ := Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unlink 0
    (fun i : Fin 0 => i.elim0) (Example.unlinkOrientation 0 fun i => i.elim0)
  exact ⟨hr, h3, Example.unlink 0, Example.unlinkOrientation 0 fun i => i.elim0, _,
    ⟨0, _, he, Kirby.isSurgery_sphere_of_fin_zero _⟩,
    (diagramValue_empty r hr h3 _ _).symm⟩

/-- Example. The 3-sphere is also the result of surgery on the unknot with framing `1` or `-1`:
the round circle with this framing is a surgery diagram of it, and the value computed from this
diagram is again `2 sin(2π/r) / √r`, the value computed from the empty diagram. -/
theorem isSurgeryDiagram_unknot_sphere :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ ε : ℤ, ε = 1 ∨ ε = -1 → ∀ o : Example.unknot.Orientation,
      IsSurgeryDiagram Example.unknot o (fun _ => ε)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
        IsSO3Value.diagramValue r Example.unknot o (fun _ => ε)
          = ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) := by
  intro r hr h3 ε hε o
  refine ⟨⟨1, ⟨(Knot.unlink 1).toSphere, fun _ => ε⟩,
    Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unknot ε o,
    Kirby.isSurgery_unlink_one_toSphere hε⟩, ?_⟩
  rcases hε with rfl | rfl
  · exact (diagramValue_unknot_one r hr h3 o).1
  · exact (diagramValue_unknot_one r hr h3 o).2

/-- Example. `S¹ × S²`, with any orientation, is the result of surgery on the unknot with framing
`0`, and it has the value `1` at every odd level `r ≥ 3`. -/
theorem isSO3Value_circle_prod_sphere :
    ∀ (r : ℕ), Odd r → 3 ≤ r →
      ∀ o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
        (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        IsSO3Value r (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o 1 := by
  intro r hr h3 o
  have o₁ : Example.unknot.Orientation := Example.unlinkOrientation 1 fun _ => true
  exact ⟨hr, h3, Example.unknot, o₁, fun _ => 0,
    ⟨1, ⟨(Knot.unlink 1).toSphere, fun _ => 0⟩,
      Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unknot 0 o₁,
      Kirby.isSurgery_unlink_one_toSphere_zero o⟩,
    (diagramValue_unknot_zero r hr h3 o₁).symm⟩

/-- Property. A manifold presented by the round circle with framing `p`, the lens space
`L(p, 1)`, has the value given by the surgery formula for the unknot, in which all the coloured
Jones polynomials are `1`. -/
theorem isSO3Value_of_isSurgeryDiagram_unknot :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (p : ℤ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
      (oM : Manifold.Orientation (𝓡 3) M) (o : Example.unknot.Orientation),
      IsSurgeryDiagram Example.unknot o (fun _ => p) M oM →
        IsSO3Value r M oM
          (2 / r * cexp (-(Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) * Real.pi * I) *
            ∑ n ∈ Finset.range (r - 1), (Real.sin (2 * (n + 1) * Real.pi / r) : ℂ) ^ 2 *
              (-cexp (Real.pi * I / r)) ^ (p * ((n : ℤ) ^ 2 + 2 * n))) := by
  intro r hr h3 p M _ _ _ oM o h
  exact ⟨hr, h3, Example.unknot, o, _, h, (diagramValue_unknot r hr h3 o p).symm⟩

/-- Property. Every manifold obtained by surgery on a framed link in the 3-sphere has a value at
every odd level `r ≥ 3`: every framed link has a diagram. -/
theorem exists_isSO3Value_of_isSurgery :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
      (oM : Manifold.Orientation (𝓡 3) M) (n : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L M oM → ∃ z, IsSO3Value r M oM z := by
  intro r hr h3 M _ _ _ oM n L hL
  obtain ⟨D, o, f, h⟩ := exists_isFramedDiagramOfSphere L
  exact ⟨_, hr, h3, D, o, f, ⟨n, L, h, hL⟩, rfl⟩

/-- Value. At level `3` the invariant is trivial: the manifolds with a value are the results of
surgery on framed links in the 3-sphere, and their only value is `1`. -/
theorem isSO3Value_three_iff :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) 1 M] (oM : Manifold.Orientation (𝓡 3) M) (z : ℂ),
      IsSO3Value 3 M oM z ↔ z = 1 ∧
        ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          Kirby.IsSurgery L M oM := by
  intro M _ _ _ oM z
  constructor
  · rintro ⟨-, -, D, o, f, ⟨n, L, -, hL⟩, rfl⟩
    exact ⟨diagramValue_three D o f, n, L, hL⟩
  · rintro ⟨rfl, n, L, hL⟩
    obtain ⟨D, o, f, h⟩ := exists_isFramedDiagramOfSphere L
    exact ⟨by decide, le_refl 3, D, o, f, ⟨n, L, h, hL⟩, (diagramValue_three D o f).symm⟩

/-- Property. The values are invariants of oriented manifolds: they pass along
orientation-preserving diffeomorphisms. -/
theorem isSO3Value_of_diffeomorphic :
    ∀ (r : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (M' : Type) [TopologicalSpace M']
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
      (o : Manifold.Orientation (𝓡 3) M) (o' : Manifold.Orientation (𝓡 3) M') (z : ℂ),
      IsSO3Value r M o z → o.Diffeomorphic o' → IsSO3Value r M' o' z := by
  rintro r M _ _ _ M' _ _ _ o o' z ⟨hr, h3, D, oD, f, ⟨n, L, hD, hL⟩, hz⟩ hd
  exact ⟨hr, h3, D, oD, f, ⟨n, L, hD, hL.of_diffeomorphic hd⟩, hz⟩

/-- Property. A manifold with a value is the result of surgery on a framed link in the
3-sphere; so it is compact, connected and of dimension 3. -/
theorem exists_isSurgery_of_isSO3Value :
    ∀ (r : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (J : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold J 1 M] (oM : Manifold.Orientation J M) (z : ℂ), IsSO3Value r M oM z →
        (∃ (n : ℕ)
          (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          Kirby.IsSurgery L M oM) ∧
          CompactSpace M ∧ ConnectedSpace M ∧ Module.finrank ℝ E = 3 := by
  rintro r E _ _ H _ J M _ _ _ oM z ⟨-, -, D, o, f, ⟨n, L, -, hL⟩, -⟩
  exact ⟨⟨n, L, hL⟩, hL.compactSpace, hL.connectedSpace, hL.finrank_eq⟩

/-- Non-example. There is no value at an even level, nor at the levels `r < 3`. -/
theorem not_isSO3Value_of_even_or_lt :
    ∀ (r : ℕ), Even r ∨ r < 3 → ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
      (oM : Manifold.Orientation (𝓡 3) M) (z : ℂ), ¬ IsSO3Value r M oM z := by
  rintro r (h | h) M _ _ _ oM z ⟨hr, h3, -⟩
  · exact (Nat.not_even_iff_odd.mpr hr) h
  · omega

/-- Non-example. Euclidean 3-space, which is not compact, has no value at any level, whatever its
orientation. -/
theorem not_isSO3Value_euclideanSpace :
    ∀ (r : ℕ) (oM : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (z : ℂ),
      ¬ IsSO3Value r (EuclideanSpace ℝ (Fin 3)) oM z := by
  rintro r oM z ⟨-, -, D, o, f, ⟨n, L, -, hL⟩, -⟩
  exact Kirby.not_isSurgery_of_noncompactSpace hL

/-! ### The orientation: the lens space `L(4, 1)` -/

section Lens

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Surgery on one framed link does not give the lens space `L(4, 1)` with both of its
orientations: the two results of surgery on a framed link are related by a homeomorphism that
keeps the orientation where it is smooth, and the lens space has no homeomorphism onto itself
that reverses the orientation there. -/
theorem not_isSurgery_lens_neg_of_isSurgery :
    ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
          (SphereQuotient.orientation Quaternion.quarterSubgroup) →
        ¬ Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
          (-SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  intro n L h h'
  obtain ⟨e, U, hU, ⟨x, hx⟩, hsm, hor⟩ := h.exists_homeomorph_contMDiffOn_preservesAt h'
  exact Kirby.SurgerySanity.not_preservesAt_neg_lens e x
    ((hsm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (hor x hx)

/-- Example. The round circle with framing `-4` is a surgery diagram of the lens space `L(4, 1)`
with the orientation that comes from the 3-sphere. -/
theorem isSurgeryDiagram_unknot_neg_four_lens :
    ∀ o : Example.unknot.Orientation,
      IsSurgeryDiagram Example.unknot o (fun _ => -4)
        (SphereQuotient Quaternion.quarterSubgroup)
        (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  intro o
  refine ⟨1, ⟨(Knot.unlink 1).toSphere, fun _ => -4⟩,
    Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unknot (-4) o, ?_⟩
  rw [← Kirby.greatCircle_eq_unlink_one_toSphere]
  exact Kirby.SurgerySanity.isSurgery_greatCircle_neg_four_lens

/-- Example. The round circle with framing `4` is a surgery diagram of the lens space `L(4, 1)`
with the orientation opposite to the one that comes from the 3-sphere: the unknot with framing
`4` is the mirror image of the unknot with framing `-4`. -/
theorem isSurgeryDiagram_unknot_four_lens_neg :
    ∀ o : Example.unknot.Orientation,
      IsSurgeryDiagram Example.unknot o (fun _ => 4)
        (SphereQuotient Quaternion.quarterSubgroup)
        (-SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  intro o
  have h := Kirby.SurgerySanity.isSurgery_greatCircle_neg_four_lens
  rw [Kirby.greatCircle_eq_unlink_one_toSphere] at h
  have h' := h.mapDiffeo_of_reverses _ Braid.reflectDiffeomorph_reverses
  refine ⟨1, ⟨(Knot.unlink 1).toSphere, fun _ => 4⟩,
    Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unknot 4 o, ?_⟩
  have hm : (Knot.unlink 1).toSphere.mapDiffeo Braid.reflectDiffeomorph =
      (Knot.unlink 1).toSphere := by
    rw [← Braid.mirror_toSphere_eq_mapDiffeo, Diagram.mirror_unlink_eq]
  have hf : (fun _ : Fin 1 => -(-4 : ℤ)) = fun _ => 4 := funext fun _ => neg_neg 4
  change Kirby.IsSurgery ⟨(Knot.unlink 1).toSphere.mapDiffeo Braid.reflectDiffeomorph,
    fun _ : Fin 1 => -(-4 : ℤ)⟩ _ _ at h'
  rwa [hm, hf] at h'

/-- Orientation on a chiral manifold. The values of the lens space `L(4, 1)` with the
orientation that comes from the 3-sphere are the values of the diagrams of framed links on which
surgery gives the lens space with this orientation and does not give it with the opposite
orientation. -/
theorem isSO3Value_lens_iff :
    ∀ (r : ℕ) (z : ℂ),
      IsSO3Value r (SphereQuotient Quaternion.quarterSubgroup)
          (SphereQuotient.orientation Quaternion.quarterSubgroup) z ↔
        Odd r ∧ 3 ≤ r ∧ ∃ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
          (∃ (n : ℕ)
            (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
            D.IsFramedDiagramOfSphere o f L ∧
            Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
              (SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
            ¬ Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
              (-SphereQuotient.orientation Quaternion.quarterSubgroup)) ∧
          z = IsSO3Value.diagramValue r D o f := by
  intro r z
  constructor
  · rintro ⟨hr, h3, D, o, f, ⟨n, L, hD, hL⟩, hz⟩
    exact ⟨hr, h3, D, o, f, ⟨n, L, hD, hL, not_isSurgery_lens_neg_of_isSurgery n L hL⟩, hz⟩
  · rintro ⟨hr, h3, D, o, f, ⟨n, L, hD, hL, -⟩, hz⟩
    exact ⟨hr, h3, D, o, f, ⟨n, L, hD, hL⟩, hz⟩

/-- Orientation on a chiral manifold, reversed. The values of the lens space `L(4, 1)` with the
orientation opposite to the one that comes from the 3-sphere are the values of the diagrams of
framed links on which surgery gives the lens space with the opposite orientation and does not
give it with the orientation that comes from the 3-sphere. -/
theorem isSO3Value_lens_neg_iff :
    ∀ (r : ℕ) (z : ℂ),
      IsSO3Value r (SphereQuotient Quaternion.quarterSubgroup)
          (-SphereQuotient.orientation Quaternion.quarterSubgroup) z ↔
        Odd r ∧ 3 ≤ r ∧ ∃ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
          (∃ (n : ℕ)
            (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
            D.IsFramedDiagramOfSphere o f L ∧
            Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
              (-SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
            ¬ Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
              (SphereQuotient.orientation Quaternion.quarterSubgroup)) ∧
          z = IsSO3Value.diagramValue r D o f := by
  intro r z
  constructor
  · rintro ⟨hr, h3, D, o, f, ⟨n, L, hD, hL⟩, hz⟩
    exact ⟨hr, h3, D, o, f,
      ⟨n, L, hD, hL, fun hL' => not_isSurgery_lens_neg_of_isSurgery n L hL' hL⟩, hz⟩
  · rintro ⟨hr, h3, D, o, f, ⟨n, L, hD, hL, -⟩, hz⟩
    exact ⟨hr, h3, D, o, f, ⟨n, L, hD, hL⟩, hz⟩

/-- Value on a chiral manifold. At every odd level `r ≥ 3` the lens space `L(4, 1)` with the
orientation that comes from the 3-sphere has the value of the surgery formula for the unknot
with framing `-4`. -/
theorem isSO3Value_lens :
    ∀ (r : ℕ), Odd r → 3 ≤ r →
      IsSO3Value r (SphereQuotient Quaternion.quarterSubgroup)
        (SphereQuotient.orientation Quaternion.quarterSubgroup)
        (2 / r * cexp (-(Int.sign (-4) : ℂ) * (-3 / r - (r + 1) / 4) * Real.pi * I) *
          ∑ n ∈ Finset.range (r - 1), (Real.sin (2 * (n + 1) * Real.pi / r) : ℂ) ^ 2 *
            (-cexp (Real.pi * I / r)) ^ (-4 * ((n : ℤ) ^ 2 + 2 * n))) := by
  intro r hr h3
  have o : Example.unknot.Orientation := Example.unlinkOrientation 1 fun _ => true
  exact isSO3Value_of_isSurgeryDiagram_unknot r hr h3 (-4) _ _ o
    (isSurgeryDiagram_unknot_neg_four_lens o)

/-- Value on a chiral manifold, reversed. At every odd level `r ≥ 3` the lens space `L(4, 1)`
with the orientation opposite to the one that comes from the 3-sphere has the value of the
surgery formula for the unknot with framing `4`. -/
theorem isSO3Value_lens_neg :
    ∀ (r : ℕ), Odd r → 3 ≤ r →
      IsSO3Value r (SphereQuotient Quaternion.quarterSubgroup)
        (-SphereQuotient.orientation Quaternion.quarterSubgroup)
        (2 / r * cexp (-(Int.sign 4 : ℂ) * (-3 / r - (r + 1) / 4) * Real.pi * I) *
          ∑ n ∈ Finset.range (r - 1), (Real.sin (2 * (n + 1) * Real.pi / r) : ℂ) ^ 2 *
            (-cexp (Real.pi * I / r)) ^ (4 * ((n : ℤ) ^ 2 + 2 * n))) := by
  intro r hr h3
  have o : Example.unknot.Orientation := Example.unlinkOrientation 1 fun _ => true
  exact isSO3Value_of_isSurgeryDiagram_unknot r hr h3 4 _ _ o
    (isSurgeryDiagram_unknot_four_lens_neg o)

/-- The fifth power of `-exp(πi/5)` is `1`. -/
theorem neg_exp_pi_div_five_pow_five : (-cexp (Real.pi * I / 5)) ^ 5 = 1 := by
  rw [neg_pow, ← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (Real.pi * I / 5) = Real.pi * I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]
  norm_num

/-- The square of `-exp(πi/5)` is `exp(2πi/5)`. -/
theorem neg_exp_pi_div_five_sq :
    (-cexp (Real.pi * I / 5)) ^ 2 = cexp (((2 * Real.pi / 5 : ℝ) : ℂ) * I) := by
  rw [neg_pow, ← Complex.exp_nat_mul]
  have h : ((2 : ℕ) : ℂ) * (Real.pi * I / 5) = ((2 * Real.pi / 5 : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h]
  norm_num

/-- At the level `5` the surgery formula for the unknot with framing `4` has positive imaginary
part. -/
theorem im_unknot_five_four_pos :
    0 < (2 / ((5 : ℕ) : ℂ) *
      cexp (-(Int.sign 4 : ℂ) * (-3 / ((5 : ℕ) : ℂ) - (((5 : ℕ) : ℂ) + 1) / 4) * Real.pi * I) *
        ∑ n ∈ Finset.range (5 - 1), (Real.sin (2 * (n + 1) * Real.pi / (5 : ℕ)) : ℂ) ^ 2 *
          (-cexp (Real.pi * I / (5 : ℕ))) ^ (4 * ((n : ℤ) ^ 2 + 2 * n))).im := by
  have h5 := neg_exp_pi_div_five_pow_five
  have h2 := neg_exp_pi_div_five_sq
  have e12 : (-cexp (Real.pi * I / 5)) ^ (12 : ℤ) = cexp (((2 * Real.pi / 5 : ℝ) : ℂ) * I) := by
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast, pow_eq_pow_mod 12 h5]
    exact h2
  have e32 : (-cexp (Real.pi * I / 5)) ^ (32 : ℤ) = cexp (((2 * Real.pi / 5 : ℝ) : ℂ) * I) := by
    rw [show (32 : ℤ) = ((32 : ℕ) : ℤ) from rfl, zpow_natCast, pow_eq_pow_mod 32 h5]
    exact h2
  have e60 : (-cexp (Real.pi * I / 5)) ^ (60 : ℤ) = 1 := by
    rw [show (60 : ℤ) = ((60 : ℕ) : ℤ) from rfl, zpow_natCast, pow_eq_pow_mod 60 h5]
    norm_num
  have eθ : -(Int.sign 4 : ℂ) * (-3 / ((5 : ℕ) : ℂ) - (((5 : ℕ) : ℂ) + 1) / 4) * Real.pi * I =
      ((21 * Real.pi / 10 : ℝ) : ℂ) * I := by
    have : Int.sign 4 = 1 := rfl
    rw [this]
    push_cast
    ring
  have hF0 : (Real.sin (2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / (5 : ℕ)) : ℂ) ^ 2 *
      (-cexp (Real.pi * I / (5 : ℕ))) ^ (4 * ((((0 : ℕ) : ℤ)) ^ 2 + 2 * ((0 : ℕ) : ℤ))) =
      ((Real.sin (2 * Real.pi / 5) ^ 2 : ℝ) : ℂ) := by
    have hx : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / ((5 : ℕ) : ℝ) = 2 * Real.pi / 5 := by
      push_cast
      ring
    have hk : (4 : ℤ) * ((((0 : ℕ) : ℤ)) ^ 2 + 2 * ((0 : ℕ) : ℤ)) = 0 := by norm_num
    rw [hx, hk, zpow_zero, mul_one, Complex.ofReal_pow]
  have hF1 : (Real.sin (2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / (5 : ℕ)) : ℂ) ^ 2 *
      (-cexp (Real.pi * I / (5 : ℕ))) ^ (4 * ((((1 : ℕ) : ℤ)) ^ 2 + 2 * ((1 : ℕ) : ℤ))) =
      ((Real.sin (4 * Real.pi / 5) ^ 2 : ℝ) : ℂ) * cexp (((2 * Real.pi / 5 : ℝ) : ℂ) * I) := by
    have hx : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / ((5 : ℕ) : ℝ) = 4 * Real.pi / 5 := by
      push_cast
      ring
    have hk : (4 : ℤ) * ((((1 : ℕ) : ℤ)) ^ 2 + 2 * ((1 : ℕ) : ℤ)) = 12 := by norm_num
    rw [hx, hk, Nat.cast_ofNat, e12, Complex.ofReal_pow]
  have hF2 : (Real.sin (2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / (5 : ℕ)) : ℂ) ^ 2 *
      (-cexp (Real.pi * I / (5 : ℕ))) ^ (4 * ((((2 : ℕ) : ℤ)) ^ 2 + 2 * ((2 : ℕ) : ℤ))) =
      ((Real.sin (6 * Real.pi / 5) ^ 2 : ℝ) : ℂ) * cexp (((2 * Real.pi / 5 : ℝ) : ℂ) * I) := by
    have hx : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / ((5 : ℕ) : ℝ) = 6 * Real.pi / 5 := by
      push_cast
      ring
    have hk : (4 : ℤ) * ((((2 : ℕ) : ℤ)) ^ 2 + 2 * ((2 : ℕ) : ℤ)) = 32 := by norm_num
    rw [hx, hk, Nat.cast_ofNat, e32, Complex.ofReal_pow]
  have hF3 : (Real.sin (2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / (5 : ℕ)) : ℂ) ^ 2 *
      (-cexp (Real.pi * I / (5 : ℕ))) ^ (4 * ((((3 : ℕ) : ℤ)) ^ 2 + 2 * ((3 : ℕ) : ℤ))) =
      ((Real.sin (8 * Real.pi / 5) ^ 2 : ℝ) : ℂ) := by
    have hx : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / ((5 : ℕ) : ℝ) = 8 * Real.pi / 5 := by
      push_cast
      ring
    have hk : (4 : ℤ) * ((((3 : ℕ) : ℤ)) ^ 2 + 2 * ((3 : ℕ) : ℤ)) = 60 := by norm_num
    rw [hx, hk, Nat.cast_ofNat, e60, mul_one, Complex.ofReal_pow]
  have hsum : ∑ n ∈ Finset.range (5 - 1), (Real.sin (2 * (n + 1) * Real.pi / (5 : ℕ)) : ℂ) ^ 2 *
      (-cexp (Real.pi * I / (5 : ℕ))) ^ (4 * ((n : ℤ) ^ 2 + 2 * n)) =
      ((Real.sin (2 * Real.pi / 5) ^ 2 + Real.sin (8 * Real.pi / 5) ^ 2 : ℝ) : ℂ) +
        ((Real.sin (4 * Real.pi / 5) ^ 2 + Real.sin (6 * Real.pi / 5) ^ 2 : ℝ) : ℂ) *
          cexp (((2 * Real.pi / 5 : ℝ) : ℂ) * I) := by
    rw [show (5 - 1 : ℕ) = 4 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hF0, hF1,
      hF2, hF3]
    push_cast
    ring
  have key : 2 / ((5 : ℕ) : ℂ) * cexp (((21 * Real.pi / 10 : ℝ) : ℂ) * I) *
      (((Real.sin (2 * Real.pi / 5) ^ 2 + Real.sin (8 * Real.pi / 5) ^ 2 : ℝ) : ℂ) +
        ((Real.sin (4 * Real.pi / 5) ^ 2 + Real.sin (6 * Real.pi / 5) ^ 2 : ℝ) : ℂ) *
          cexp (((2 * Real.pi / 5 : ℝ) : ℂ) * I)) =
      ((2 / 5 * (Real.sin (2 * Real.pi / 5) ^ 2 + Real.sin (8 * Real.pi / 5) ^ 2) : ℝ) : ℂ) *
          cexp (((21 * Real.pi / 10 : ℝ) : ℂ) * I) +
        ((2 / 5 * (Real.sin (4 * Real.pi / 5) ^ 2 + Real.sin (6 * Real.pi / 5) ^ 2) : ℝ) : ℂ) *
          cexp (((21 * Real.pi / 10 + 2 * Real.pi / 5 : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_add (21 * Real.pi / 10) (2 * Real.pi / 5), add_mul, Complex.exp_add]
    push_cast
    ring
  rw [eθ, hsum, key, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
  have hp := Real.pi_pos
  have hs1 : Real.sin (21 * Real.pi / 10) = Real.sin (Real.pi / 10) := by
    rw [show 21 * Real.pi / 10 = Real.pi / 10 + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hs2 : Real.sin (21 * Real.pi / 10 + 2 * Real.pi / 5) = 1 := by
    rw [show 21 * Real.pi / 10 + 2 * Real.pi / 5 = Real.pi / 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two]
  have h10 : 0 < Real.sin (Real.pi / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have h45 : 0 < Real.sin (4 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  rw [hs1, hs2, mul_one]
  have ha : 0 ≤ 2 / 5 * (Real.sin (2 * Real.pi / 5) ^ 2 + Real.sin (8 * Real.pi / 5) ^ 2) *
      Real.sin (Real.pi / 10) := by positivity
  have hb : 0 < 2 / 5 * (Real.sin (4 * Real.pi / 5) ^ 2 + Real.sin (6 * Real.pi / 5) ^ 2) :=
    mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (pow_pos h45 2) (sq_nonneg _))
  linarith

/-- At the level `5` the surgery formula for the unknot with framing `-4` has negative
imaginary part. -/
theorem im_unknot_five_neg_four_neg :
    (2 / ((5 : ℕ) : ℂ) *
      cexp (-(Int.sign (-4) : ℂ) * (-3 / ((5 : ℕ) : ℂ) - (((5 : ℕ) : ℂ) + 1) / 4) *
        Real.pi * I) *
        ∑ n ∈ Finset.range (5 - 1), (Real.sin (2 * (n + 1) * Real.pi / (5 : ℕ)) : ℂ) ^ 2 *
          (-cexp (Real.pi * I / (5 : ℕ))) ^ (-4 * ((n : ℤ) ^ 2 + 2 * n))).im < 0 := by
  have h5 := neg_exp_pi_div_five_pow_five
  have h2 := neg_exp_pi_div_five_sq
  have hinv : (cexp (((2 * Real.pi / 5 : ℝ) : ℂ) * I))⁻¹ =
      cexp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have e12 : (-cexp (Real.pi * I / 5)) ^ (-12 : ℤ) =
      cexp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * I) := by
    rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      pow_eq_pow_mod 12 h5, ← hinv]
    exact congrArg _ h2
  have e32 : (-cexp (Real.pi * I / 5)) ^ (-32 : ℤ) =
      cexp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * I) := by
    rw [show (-32 : ℤ) = -((32 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      pow_eq_pow_mod 32 h5, ← hinv]
    exact congrArg _ h2
  have e60 : (-cexp (Real.pi * I / 5)) ^ (-60 : ℤ) = 1 := by
    rw [show (-60 : ℤ) = -((60 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      pow_eq_pow_mod 60 h5]
    norm_num
  have eθ : -(Int.sign (-4) : ℂ) * (-3 / ((5 : ℕ) : ℂ) - (((5 : ℕ) : ℂ) + 1) / 4) *
      Real.pi * I = ((-(21 * Real.pi / 10) : ℝ) : ℂ) * I := by
    have : Int.sign (-4) = -1 := rfl
    rw [this]
    push_cast
    ring
  have hF0 : (Real.sin (2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / (5 : ℕ)) : ℂ) ^ 2 *
      (-cexp (Real.pi * I / (5 : ℕ))) ^ (-4 * ((((0 : ℕ) : ℤ)) ^ 2 + 2 * ((0 : ℕ) : ℤ))) =
      ((Real.sin (2 * Real.pi / 5) ^ 2 : ℝ) : ℂ) := by
    have hx : 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / ((5 : ℕ) : ℝ) = 2 * Real.pi / 5 := by
      push_cast
      ring
    have hk : (-4 : ℤ) * ((((0 : ℕ) : ℤ)) ^ 2 + 2 * ((0 : ℕ) : ℤ)) = 0 := by norm_num
    rw [hx, hk, zpow_zero, mul_one, Complex.ofReal_pow]
  have hF1 : (Real.sin (2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / (5 : ℕ)) : ℂ) ^ 2 *
      (-cexp (Real.pi * I / (5 : ℕ))) ^ (-4 * ((((1 : ℕ) : ℤ)) ^ 2 + 2 * ((1 : ℕ) : ℤ))) =
      ((Real.sin (4 * Real.pi / 5) ^ 2 : ℝ) : ℂ) *
        cexp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * I) := by
    have hx : 2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / ((5 : ℕ) : ℝ) = 4 * Real.pi / 5 := by
      push_cast
      ring
    have hk : (-4 : ℤ) * ((((1 : ℕ) : ℤ)) ^ 2 + 2 * ((1 : ℕ) : ℤ)) = -12 := by norm_num
    rw [hx, hk, Nat.cast_ofNat, e12, Complex.ofReal_pow]
  have hF2 : (Real.sin (2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / (5 : ℕ)) : ℂ) ^ 2 *
      (-cexp (Real.pi * I / (5 : ℕ))) ^ (-4 * ((((2 : ℕ) : ℤ)) ^ 2 + 2 * ((2 : ℕ) : ℤ))) =
      ((Real.sin (6 * Real.pi / 5) ^ 2 : ℝ) : ℂ) *
        cexp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * I) := by
    have hx : 2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / ((5 : ℕ) : ℝ) = 6 * Real.pi / 5 := by
      push_cast
      ring
    have hk : (-4 : ℤ) * ((((2 : ℕ) : ℤ)) ^ 2 + 2 * ((2 : ℕ) : ℤ)) = -32 := by norm_num
    rw [hx, hk, Nat.cast_ofNat, e32, Complex.ofReal_pow]
  have hF3 : (Real.sin (2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / (5 : ℕ)) : ℂ) ^ 2 *
      (-cexp (Real.pi * I / (5 : ℕ))) ^ (-4 * ((((3 : ℕ) : ℤ)) ^ 2 + 2 * ((3 : ℕ) : ℤ))) =
      ((Real.sin (8 * Real.pi / 5) ^ 2 : ℝ) : ℂ) := by
    have hx : 2 * (((3 : ℕ) : ℝ) + 1) * Real.pi / ((5 : ℕ) : ℝ) = 8 * Real.pi / 5 := by
      push_cast
      ring
    have hk : (-4 : ℤ) * ((((3 : ℕ) : ℤ)) ^ 2 + 2 * ((3 : ℕ) : ℤ)) = -60 := by norm_num
    rw [hx, hk, Nat.cast_ofNat, e60, mul_one, Complex.ofReal_pow]
  have hsum : ∑ n ∈ Finset.range (5 - 1), (Real.sin (2 * (n + 1) * Real.pi / (5 : ℕ)) : ℂ) ^ 2 *
      (-cexp (Real.pi * I / (5 : ℕ))) ^ (-4 * ((n : ℤ) ^ 2 + 2 * n)) =
      ((Real.sin (2 * Real.pi / 5) ^ 2 + Real.sin (8 * Real.pi / 5) ^ 2 : ℝ) : ℂ) +
        ((Real.sin (4 * Real.pi / 5) ^ 2 + Real.sin (6 * Real.pi / 5) ^ 2 : ℝ) : ℂ) *
          cexp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * I) := by
    rw [show (5 - 1 : ℕ) = 4 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hF0, hF1,
      hF2, hF3]
    push_cast
    ring
  have key : 2 / ((5 : ℕ) : ℂ) * cexp (((-(21 * Real.pi / 10) : ℝ) : ℂ) * I) *
      (((Real.sin (2 * Real.pi / 5) ^ 2 + Real.sin (8 * Real.pi / 5) ^ 2 : ℝ) : ℂ) +
        ((Real.sin (4 * Real.pi / 5) ^ 2 + Real.sin (6 * Real.pi / 5) ^ 2 : ℝ) : ℂ) *
          cexp (((-(2 * Real.pi / 5) : ℝ) : ℂ) * I)) =
      ((2 / 5 * (Real.sin (2 * Real.pi / 5) ^ 2 + Real.sin (8 * Real.pi / 5) ^ 2) : ℝ) : ℂ) *
          cexp (((-(21 * Real.pi / 10) : ℝ) : ℂ) * I) +
        ((2 / 5 * (Real.sin (4 * Real.pi / 5) ^ 2 + Real.sin (6 * Real.pi / 5) ^ 2) : ℝ) : ℂ) *
          cexp (((-(21 * Real.pi / 10) + -(2 * Real.pi / 5) : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_add (-(21 * Real.pi / 10)) (-(2 * Real.pi / 5)), add_mul,
      Complex.exp_add]
    push_cast
    ring
  rw [eθ, hsum, key, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
  have hp := Real.pi_pos
  have hs1 : Real.sin (-(21 * Real.pi / 10)) = -Real.sin (Real.pi / 10) := by
    rw [Real.sin_neg, show 21 * Real.pi / 10 = Real.pi / 10 + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  have hs2 : Real.sin (-(21 * Real.pi / 10) + -(2 * Real.pi / 5)) = -1 := by
    rw [show -(21 * Real.pi / 10) + -(2 * Real.pi / 5) = -(Real.pi / 2 + 2 * Real.pi) by ring,
      Real.sin_neg, Real.sin_add_two_pi, Real.sin_pi_div_two]
  have h10 : 0 < Real.sin (Real.pi / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have h45 : 0 < Real.sin (4 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  rw [hs1, hs2]
  have ha : 0 ≤ 2 / 5 * (Real.sin (2 * Real.pi / 5) ^ 2 + Real.sin (8 * Real.pi / 5) ^ 2) *
      Real.sin (Real.pi / 10) := by positivity
  have hb : 0 < 2 / 5 * (Real.sin (4 * Real.pi / 5) ^ 2 + Real.sin (6 * Real.pi / 5) ^ 2) :=
    mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (pow_pos h45 2) (sq_nonneg _))
  linarith

/-- Values on a chiral manifold. At the level `5` the lens space `L(4, 1)` has, with the
orientation that comes from the 3-sphere, a value with negative imaginary part, and with the
opposite orientation a value with positive imaginary part: the values of the surgery formula for
the unknot with framing `-4` and with framing `4`, complex conjugates of each other. -/
theorem isSO3Value_five_lens_and_neg :
    ∃ z z' : ℂ,
      IsSO3Value 5 (SphereQuotient Quaternion.quarterSubgroup)
        (SphereQuotient.orientation Quaternion.quarterSubgroup) z ∧
      IsSO3Value 5 (SphereQuotient Quaternion.quarterSubgroup)
        (-SphereQuotient.orientation Quaternion.quarterSubgroup) z' ∧
      z.im < 0 ∧ 0 < z'.im :=
  ⟨_, _, isSO3Value_lens 5 (by decide) (by norm_num),
    isSO3Value_lens_neg 5 (by decide) (by norm_num), im_unknot_five_neg_four_neg,
    im_unknot_five_four_pos⟩

end Lens

/-! ### A diagram of two linked components: the Hopf diagram -/

section Hopf

open Diagram.Example

/-- A symmetric real matrix of size two with determinant `0` and positive trace has signature
`1`: one of its two eigenvalues is `0` and the other is positive. -/
theorem signature_of_card_two_of_det_eq_zero_of_trace_pos {n : Type*} [Fintype n]
    [DecidableEq n] {B : Matrix n n ℝ} (hB : B.IsHermitian) (hn : Fintype.card n = 2)
    (hd : B.det = 0) (ht : 0 < B.trace) : B.signature = 1 := by
  obtain ⟨a, b, hab, hu⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hn)
  have hdet : B.det = hB.eigenvalues a * hB.eigenvalues b := by
    rw [hB.det_eq_prod_eigenvalues, hu, Finset.prod_pair hab]
    simp
  have htr : B.trace = hB.eigenvalues a + hB.eigenvalues b := by
    have h := hB.trace_eq_sum_eigenvalues
    rw [hu, Finset.sum_pair hab] at h
    exact_mod_cast h
  rw [hdet] at hd
  rw [htr] at ht
  unfold Matrix.signature
  rw [Matrix.posInertia_eq_card_of_isHermitian hB, Matrix.negInertia_eq_card_of_isHermitian hB,
    Fintype.card_subtype, Fintype.card_subtype, hu]
  rcases mul_eq_zero.1 hd with h | h
  · have hb : 0 < hB.eigenvalues b := by linarith
    rw [Finset.filter_insert, Finset.filter_singleton, Finset.filter_insert,
      Finset.filter_singleton, if_neg (by rw [h]; exact lt_irrefl 0), if_pos hb,
      if_neg (by rw [h]; exact lt_irrefl 0), if_neg (not_lt.2 hb.le)]
    simp
  · have ha : 0 < hB.eigenvalues a := by linarith
    rw [Finset.filter_insert, Finset.filter_singleton, Finset.filter_insert,
      Finset.filter_singleton, if_pos ha, if_neg (by rw [h]; exact lt_irrefl 0),
      if_neg (not_lt.2 ha.le), if_neg (by rw [h]; exact lt_irrefl 0)]
    simp

/-- The linking matrix of the Hopf diagram with one framing `ε` on both components is symmetric,
with determinant `ε² - 1` and trace `2ε`: its entries off the diagonal are the linking number
`-1` of the two circles. -/
theorem framedLinkingMatrix_hopfCode_const (ε : ℤ) :
    ((framedLinkingMatrix hopfCode hopfCodeOrientation fun _ => ε).map
        (Int.cast : ℤ → ℝ)).IsHermitian ∧
      ((framedLinkingMatrix hopfCode hopfCodeOrientation fun _ => ε).map
        (Int.cast : ℤ → ℝ)).det = (ε : ℝ) ^ 2 - 1 ∧
      ((framedLinkingMatrix hopfCode hopfCodeOrientation fun _ => ε).map
        (Int.cast : ℤ → ℝ)).trace = 2 * (ε : ℝ) := by
  obtain ⟨hXY, hall⟩ := component_hopfCode
  refine ⟨Matrix.IsHermitian.ext fun a b => ?_, ?_, ?_⟩
  · by_cases hab : a = b
    · subst hab
      simp
    · simp [framedLinkingMatrix, linking_hopfCode, hab, Ne.symm hab]
  · rw [Matrix.det_of_two _ hXY hall]
    simp only [Matrix.map_apply, framedLinkingMatrix, Matrix.of_apply, if_true, if_neg hXY,
      if_neg (Ne.symm hXY), linking_hopfCode]
    push_cast
    ring
  · have hu : (Finset.univ : Finset hopfCode.Component) =
        {hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)),
          hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))} := by
      ext c
      simpa using hall c
    rw [Matrix.trace, hu, Finset.sum_pair hXY]
    simp only [Matrix.diag_apply, Matrix.map_apply, framedLinkingMatrix, Matrix.of_apply, if_true]
    ring

/-- The linking matrix of the Hopf diagram with the framing `1` on both components has signature
`1`; the diagonal of the framings alone has signature `2`. -/
theorem signature_framedLinkingMatrix_hopfCode_one :
    ((framedLinkingMatrix hopfCode hopfCodeOrientation fun _ => 1).map
      (Int.cast : ℤ → ℝ)).signature = 1 := by
  obtain ⟨hH, hd, ht⟩ := framedLinkingMatrix_hopfCode_const 1
  exact signature_of_card_two_of_det_eq_zero_of_trace_pos hH card_component_hopfCode
    (by rw [hd]; norm_num) (by rw [ht]; norm_num)

/-- The linking matrix of the Hopf diagram with the framing `-1` on both components has
signature `-1`. -/
theorem signature_framedLinkingMatrix_hopfCode_neg_one :
    ((framedLinkingMatrix hopfCode hopfCodeOrientation fun _ => -1).map
      (Int.cast : ℤ → ℝ)).signature = -1 := by
  obtain ⟨hH, hd, ht⟩ := framedLinkingMatrix_hopfCode_const (-1)
  have h := signature_of_card_two_of_det_eq_zero_of_trace_pos hH.neg card_component_hopfCode
    (by rw [Matrix.det_neg, card_component_hopfCode, hd]; norm_num)
    (by rw [Matrix.trace_neg, ht]; norm_num)
  rw [Matrix.signature_neg] at h
  linarith

/-- The linking matrix of the Hopf diagram with the framing `0` on both components has signature
`0`: it has one positive and one negative eigenvalue. -/
theorem signature_framedLinkingMatrix_hopfCode_zero :
    ((framedLinkingMatrix hopfCode hopfCodeOrientation fun _ => 0).map
      (Int.cast : ℤ → ℝ)).signature = 0 := by
  obtain ⟨hp, hn⟩ := inertia_framedLinkingMatrix_hopfCode (fun _ => 0) (by norm_num)
  unfold Matrix.signature
  rw [hp, hn]
  norm_num

/-- Value on a diagram of two linked components. On the diagram of the Hopf link with the framing
`1` on both components the linking matrix has signature `1`, so the number attached at level `r`
is `η' κ⁻¹ ⟨μω, μω⟩`, with one factor `κ⁻¹`.  The bracket `⟨μω, μω⟩ = μ² ⟨ω, ω⟩` of the coloured
diagram is not evaluated. -/
theorem diagramValue_hopfCode_one :
    ∀ r : ℕ, IsSO3Value.diagramValue r hopfCode hopfCodeOrientation (fun _ => 1) =
      ((2 * IsSO3Value.mu r : ℝ) : ℂ) *
          ((IsSO3Value.mu r : ℂ) *
            colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) 1)⁻¹ *
        ((IsSO3Value.mu r : ℂ) ^ 2 *
          colouredSum (IsSO3Value.root r) (Finset.range (r - 1)) hopfCode hopfCodeOrientation
            fun _ => 1) := by
  intro r
  unfold IsSO3Value.diagramValue
  rw [signature_framedLinkingMatrix_hopfCode_one, card_component_hopfCode, zpow_neg_one]

/-- Value on a diagram of two linked components. On the diagram of the Hopf link with the framing
`0` on both components the linking matrix has signature `0`, so the number attached at level `r`
is `η' ⟨μω, μω⟩`, without a factor `κ`.  The bracket of the coloured diagram is not evaluated. -/
theorem diagramValue_hopfCode_zero :
    ∀ r : ℕ, IsSO3Value.diagramValue r hopfCode hopfCodeOrientation (fun _ => 0) =
      ((2 * IsSO3Value.mu r : ℝ) : ℂ) *
        ((IsSO3Value.mu r : ℂ) ^ 2 *
          colouredSum (IsSO3Value.root r) (Finset.range (r - 1)) hopfCode hopfCodeOrientation
            fun _ => 0) := by
  intro r
  unfold IsSO3Value.diagramValue
  rw [signature_framedLinkingMatrix_hopfCode_zero, card_component_hopfCode, neg_zero, zpow_zero,
    mul_one]

/-- Value on a diagram of two linked components. On the diagram of the Hopf link with the framing
`-1` on both components the linking matrix has signature `-1`, so the number attached at level
`r` is `η' κ ⟨μω, μω⟩`, with one factor `κ`.  The bracket of the coloured diagram is not
evaluated. -/
theorem diagramValue_hopfCode_neg_one :
    ∀ r : ℕ, IsSO3Value.diagramValue r hopfCode hopfCodeOrientation (fun _ => -1) =
      ((2 * IsSO3Value.mu r : ℝ) : ℂ) *
          ((IsSO3Value.mu r : ℂ) *
            colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) 1) *
        ((IsSO3Value.mu r : ℂ) ^ 2 *
          colouredSum (IsSO3Value.root r) (Finset.range (r - 1)) hopfCode hopfCodeOrientation
            fun _ => -1) := by
  intro r
  unfold IsSO3Value.diagramValue
  rw [signature_framedLinkingMatrix_hopfCode_neg_one, card_component_hopfCode, neg_neg, zpow_one]

end Hopf

end WRT.SO3Sanity
