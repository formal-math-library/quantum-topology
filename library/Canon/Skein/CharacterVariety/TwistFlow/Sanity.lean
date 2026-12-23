import Canon.Skein.CharacterVariety.TwistFlow
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.PiTensorProduct

open CategoryTheory MeasureTheory PiTensorProduct Topology ComplexConjugate
open scoped Manifold TensorProduct

noncomputable section

local notation "E²" => EuclideanSpace ℝ (Fin 2)
local notation "SU₂" => Matrix.specialUnitaryGroup (Fin 2) ℂ

namespace Skein

/-- For `g = diag(i, −i)` (`a = π/2`, `E₊ = ℂ e₁`), `R_t = diag(e^{2πit}, e^{−2πit})`.
Catalogue: qt-def-goldman-twist-flow. -/
theorem twistRotation_diag_I (t : ℝ) :
    twistRotation !![Complex.I, 0; 0, -Complex.I] t =
      !![(Real.cos (2 * Real.pi * t) : ℂ) + Real.sin (2 * Real.pi * t) * Complex.I, 0;
        0, (Real.cos (2 * Real.pi * t) : ℂ) - Real.sin (2 * Real.pi * t) * Complex.I] := by
  have htr : (Matrix.trace !![Complex.I, 0; 0, -Complex.I]).re / 2 = 0 := by simp
  rw [twistRotation, htr]
  ext i j; fin_cases i <;> fin_cases j <;> (simp; try ring)

/-- For the rotation `g` with `cos a = 3/5`, `sin a = 4/5`, `R_{1/4} = (g − cos a)/sin a` is the
quarter turn `!![0, −1; 1, 0]`.
Catalogue: qt-def-goldman-twist-flow. -/
theorem twistRotation_quarter :
    twistRotation !![(3 / 5 : ℂ), -4 / 5; 4 / 5, 3 / 5] (1 / 4) = !![0, -1; 1, 0] := by
  have htr : (Matrix.trace !![(3 / 5 : ℂ), -4 / 5; 4 / 5, 3 / 5]).re / 2 = 3 / 5 := by
    norm_num
  have hs : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hπ : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  rw [twistRotation, htr, hs, hπ]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- `R_t` depends on `t` only modulo `1` (the circle is `ℝ/ℤ`).
Catalogue: qt-def-goldman-twist-flow. -/
theorem twistRotation_add_one (g : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    twistRotation g (t + 1) = twistRotation g t := by
  simp only [twistRotation, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- For `g ∈ SU(2)`, `g = !![a, b; −b̄, ā]` with `|a|² + |b|² = 1`. -/
theorem su2_entries (g : SU₂) :
    g.1 1 1 = conj (g.1 0 0) ∧ g.1 1 0 = -conj (g.1 0 1) ∧
      g.1 0 0 * conj (g.1 0 0) + g.1 0 1 * conj (g.1 0 1) = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1
  have hd := (Matrix.mem_specialUnitaryGroup_iff.1 g.2).2
  rw [Matrix.det_fin_two] at hd
  have h00 := congrFun (congrFun hu 0) 0
  have h10 := congrFun (congrFun hu 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), RCLike.star_def] at h00 h10
  refine ⟨?_, ?_, h00⟩
  · linear_combination (-g.1 1 1) * h00 + conj (g.1 0 0) * hd + g.1 0 1 * h10
  · linear_combination g.1 0 0 * h10 - g.1 1 0 * h00 - conj (g.1 0 1) * hd

/-- For `g ∈ SU(2)` and `τ = ½ Re tr g`: `(g − τ)² = −(1 − τ²)`. -/
theorem su2_sub_sq (g : SU₂) :
    (g.1 - ((g.1.trace.re / 2 : ℝ) : ℂ) • 1) * (g.1 - ((g.1.trace.re / 2 : ℝ) : ℂ) • 1) =
      -(((1 - (g.1.trace.re / 2) ^ 2 : ℝ) : ℂ) • 1) := by
  obtain ⟨hd, hc, h00⟩ := su2_entries g
  have hT : ((g.1.trace.re : ℝ) : ℂ) = g.1 0 0 + conj (g.1 0 0) := by
    rw [Matrix.trace_fin_two, hd, Complex.add_conj]
    apply Complex.ext <;> simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, hd, hc]
  · linear_combination (-g.1 0 0) * hT - h00
  · linear_combination (-g.1 0 1) * hT
  · linear_combination conj (g.1 0 1) * hT
  · linear_combination (-conj (g.1 0 0)) * hT - h00

/-- `(c + kN)(c − kN) = 1` when `N² = −s` and `c² + k²s = 1`. -/
theorem smul_one_add_smul_mul (N : Matrix (Fin 2) (Fin 2) ℂ) (s c k : ℝ)
    (hN : N * N = -((s : ℂ) • 1)) (h : c ^ 2 + k ^ 2 * s = 1) :
    ((c : ℂ) • 1 + (k : ℂ) • N) * ((c : ℂ) • 1 + ((-k : ℝ) : ℂ) • N) = 1 := by
  have hC : (c : ℂ) ^ 2 + (k : ℂ) ^ 2 * s = 1 := by exact_mod_cast h
  rw [add_mul, mul_add, mul_add, smul_mul_smul, smul_mul_smul, smul_mul_smul, smul_mul_smul,
    mul_one, one_mul, mul_one, hN, Complex.ofReal_neg]
  linear_combination (norm := module) hC • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- `R_t R_{−t} = 1` for `g ∈ SU(2)` with `|½ Re tr g| < 1`: `R_{−t}` is the inverse rotation.
Catalogue: qt-def-goldman-twist-flow. -/
theorem twistRotation_mul_neg (g : SU₂) (hs : 0 < 1 - (g.1.trace.re / 2) ^ 2) (t : ℝ) :
    twistRotation g.1 t * twistRotation g.1 (-t) = 1 := by
  have hθ : 2 * Real.pi * -t = -(2 * Real.pi * t) := by ring
  have hsq := Real.sq_sqrt hs.le
  simp only [twistRotation, hθ, Real.cos_neg, Real.sin_neg, neg_div]
  refine smul_one_add_smul_mul _ _ _ _ (su2_sub_sq g) ?_
  rw [div_pow, hsq, div_mul_cancel₀ _ hs.ne', Real.cos_sq_add_sin_sq]

/-- A non-central `g ∈ SU(2)` has `|½ Re tr g| < 1` (`g ≠ ±1`). -/
theorem one_sub_sq_half_trace_pos (g : SU₂) (hg : g ∉ Subgroup.center SU₂) :
    0 < 1 - (g.1.trace.re / 2) ^ 2 := by
  obtain ⟨hd, hc, h00⟩ := su2_entries g
  have hT : g.1.trace.re / 2 = (g.1 0 0).re := by
    rw [Matrix.trace_fin_two, hd, Complex.add_conj]; simp
  rw [hT]
  by_contra h
  rw [not_lt] at h
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, Complex.ofReal_eq_one,
    Complex.normSq_apply] at h00
  have hb := Complex.normSq_nonneg (g.1 0 1)
  have him : (g.1 0 0).im = 0 := by nlinarith
  have hb0 : g.1 0 1 = 0 := Complex.normSq_eq_zero.1 (by nlinarith)
  have hM : g.1 = (((g.1 0 0).re : ℝ) : ℂ) • 1 := by
    have ha : g.1 0 0 = ((g.1 0 0).re : ℂ) := Complex.ext (by simp) (by simp [him])
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd, hc, hb0]
    · exact ha
    · rw [ha]; simp
  refine hg (Subgroup.mem_center_iff.2 fun h => Subtype.ext ?_)
  show h.1 * g.1 = g.1 * h.1
  rw [hM, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

variable {S : Type} [TopologicalSpace S] [ChartedSpace E² S]

/-- Reversing a closed curve keeps its image, so a cut `σ` along `C` is one along `C.reverse`.
Catalogue: qt-def-goldman-twist-flow. -/
theorem _root_.ClosedCurve.range_reverse (C : ClosedCurve S) :
    Set.range C.reverse = Set.range C :=
  (Equiv.inv Circle).surjective.range_comp C

/-- The trivial flat bundle (holonomy `1`) is not in `M°_C`.
Catalogue: qt-def-goldman-twist-flow. -/
theorem trivial_not_mem_nonCentralLocus (C : ClosedCurve S) :
    (⟦(Functor.const (FundamentalGroupoid S)).obj (SingleObj.star SU₂)⟧ : FlatSU2Moduli S) ∉
      nonCentralLocus C := by
  intro h
  exact h _ rfl ⟨1, Subgroup.one_mem _, rfl⟩

/-- Membership of a class in `M°_C` is read off any representative.
Catalogue: qt-def-goldman-twist-flow. -/
theorem mk_mem_nonCentralLocus_iff (C : ClosedCurve S) (E : FlatSU2Bundle S) :
    (⟦E⟧ : FlatSU2Moduli S) ∈ nonCentralLocus C ↔
      E.holonomy (Canon.Skein.loopPath C) ∉ Subtype.val '' (Subgroup.center SU₂ : Set SU₂) := by
  refine ⟨fun h => h E rfl, fun hE F hF hFc => hE ?_⟩
  obtain ⟨z, hz, hzF⟩ := hFc
  obtain ⟨η⟩ := Quotient.exact hF
  have h := η.hom.naturality (FundamentalGroupoid.fromPath
    (Path.Homotopic.Quotient.mk (Canon.Skein.loopPath C)))
  simp only [SingleObj.comp_as_mul] at h
  have key : ∀ a b c : SU₂, c * b = a * c → b ∈ Subgroup.center SU₂ → a ∈ Subgroup.center SU₂ := by
    intro a b c hcb hb
    rw [Subgroup.mem_center_iff] at hb ⊢
    have hab : a = b := mul_right_cancel (hcb.symm.trans (hb c))
    intro g; rw [hab]; exact hb g
  rw [Subtype.val_injective (hzF.trans rfl)] at hz
  exact ⟨_, key _ _ _ h hz, rfl⟩

/-- Regluing by `R_0 = 1` returns the bundle: `0.(E, θ) = (E, θ)`.
Catalogue: qt-def-goldman-twist-flow. -/
theorem isGoldmanTwist_zero (C : ClosedCurve S) (hC : IsEmbedding C)
    (σ : SplitSurface S (Set.range C)) (E : FlatSU2Bundle S) : IsGoldmanTwist C σ 0 E E := by
  refine ⟨hC, Iso.refl _, fun _ _ _ _ _ _ => ?_⟩
  show (1 : Matrix (Fin 2) (Fin 2) ℂ) = twistRotation _ 0 * 1
  rw [mul_one]
  simp only [twistRotation, mul_zero, Real.cos_zero, Real.sin_zero, zero_div, Complex.ofReal_one,
    Complex.ofReal_zero, one_smul, zero_smul, add_zero]

/-- Regluing by `R_1 = 1` returns the bundle: the flow has period `1`.
Catalogue: qt-def-goldman-twist-flow. -/
theorem isGoldmanTwist_one (C : ClosedCurve S) (hC : IsEmbedding C)
    (σ : SplitSurface S (Set.range C)) (E : FlatSU2Bundle S) : IsGoldmanTwist C σ 1 E E := by
  refine ⟨hC, Iso.refl _, fun _ _ _ _ _ _ => ?_⟩
  show (1 : Matrix (Fin 2) (Fin 2) ℂ) = twistRotation _ 1 * 1
  simp only [twistRotation, mul_one, Real.cos_two_pi, Real.sin_two_pi, zero_div,
    Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero]

/-- Sign convention: exchanging the labels of the two sides of the cut (`σ.swap`) turns the
regluing by `R_t` into the regluing by `R_{−t}`, for non-central holonomy around `C`. The flow's
sign is therefore fixed by the labelling: `σ.plus` is the source's `C₊`.
Catalogue: qt-def-goldman-twist-flow. -/
theorem isGoldmanTwist_swap_iff {C : ClosedCurve S} (σ : SplitSurface S (Set.range C)) (t : ℝ)
    (E F : FlatSU2Bundle S) (hE : ⟦E⟧ ∈ nonCentralLocus C) :
    IsGoldmanTwist C σ.swap t E F ↔ IsGoldmanTwist C σ (-t) E F := by
  let g : SU₂ := E.map (FundamentalGroupoid.fromPath
    (Path.Homotopic.Quotient.mk (Canon.Skein.loopPath C)))
  have hg : g ∉ Subgroup.center SU₂ := fun h => hE E rfl ⟨g, h, rfl⟩
  have hR := twistRotation_mul_neg g (one_sub_sq_half_trace_pos g hg)
  have hR' : twistRotation g.1 (-t) * twistRotation g.1 t = 1 := by simpa using hR (-t)
  have key : ∀ s : ℝ, twistRotation g.1 (-s) * twistRotation g.1 s = 1 → ∀ a b,
      a = twistRotation g.1 s * b → b = twistRotation g.1 (-s) * a :=
    fun s hs a b h => by rw [h, ← mul_assoc, hs, one_mul]
  constructor
  · rintro ⟨hC, η, hη⟩
    exact ⟨hC, η, fun yp hyp ym hym hp hm => key t hR' _ _ (hη ym hym yp hyp hm hp)⟩
  · rintro ⟨hC, η, hη⟩
    refine ⟨hC, η, fun yp hyp ym hym hp hm => ?_⟩
    have h := key (-t) (by rw [neg_neg]; exact hR t) _ _ (hη ym hym yp hyp hm hp)
    rwa [neg_neg] at h

/-- The real time `1` acts trivially: the circle is `ℝ/ℤ`.
Catalogue: qt-def-goldman-twist-flow. -/
theorem GoldmanTwistFlow.act_one {C : ClosedCurve S} {σ : SplitSurface S (Set.range C)}
    (Φ : GoldmanTwistFlow C σ) (x : nonCentralLocus C) : Φ.act ↑(1 : ℝ) x = x := by
  rw [AddCircle.coe_period, Φ.act_zero]

/-- The circle action is an action of an abelian group: its times commute.
Catalogue: qt-def-goldman-twist-flow. -/
theorem GoldmanTwistFlow.act_comm {C : ClosedCurve S} {σ : SplitSurface S (Set.range C)}
    (Φ : GoldmanTwistFlow C σ) (s t : AddCircle (1 : ℝ)) (x : nonCentralLocus C) :
    Φ.act s (Φ.act t x) = Φ.act t (Φ.act s x) := by
  rw [← Φ.act_add, ← Φ.act_add, add_comm]

/-- The flows along two curves of the family commute.
Catalogue: qt-def-goldman-torus-action-action-angle-torus-for-the-su-2-moduli. -/
theorem GoldmanTorusAction.single_comm {ι : Type*} [DecidableEq ι] [Finite ι]
    {C : ι → ClosedCurve S} {σ : ∀ i, SplitSurface S (Set.range (C i))}
    {Φ : ∀ i, GoldmanTwistFlow (C i) (σ i)}
    (A : GoldmanTorusAction Φ) (i j : ι) (s t : AddCircle (1 : ℝ))
    (x : ⋂ i, nonCentralLocus (C i)) :
    A.act (Pi.single i s) (A.act (Pi.single j t) x) =
      A.act (Pi.single j t) (A.act (Pi.single i s) x) := by
  rw [← A.act_add, ← A.act_add, add_comm]

/-- For the empty family the torus is a point and acts trivially on all of `M(Σ)`.
Catalogue: qt-def-goldman-torus-action-action-angle-torus-for-the-su-2-moduli. -/
theorem GoldmanTorusAction.act_of_isEmpty {C : Empty → ClosedCurve S}
    {σ : ∀ i, SplitSurface S (Set.range (C i))} {Φ : ∀ i, GoldmanTwistFlow (C i) (σ i)}
    (A : GoldmanTorusAction Φ) (t : Empty → AddCircle (1 : ℝ))
    (x : ⋂ i, nonCentralLocus (C i)) : A.act t x = x := by
  rw [Subsingleton.elim t 0, A.act_zero]

/-- For a finite family the torus action is determined by the flows `Φ i`: the coordinate
circles generate `T^ι`, so `act t` is the composite of the `(Φ i).act (t i)` (`act_single`,
`act_add`), and there is at most one torus action given `Φ`.
Catalogue: qt-def-goldman-torus-action-action-angle-torus-for-the-su-2-moduli. -/
theorem GoldmanTorusAction.subsingleton {ι : Type*} [DecidableEq ι] [Finite ι]
    {C : ι → ClosedCurve S} {σ : ∀ i, SplitSurface S (Set.range (C i))}
    {Φ : ∀ i, GoldmanTwistFlow (C i) (σ i)} : Subsingleton (GoldmanTorusAction Φ) := by
  refine ⟨fun A B => ?_⟩
  have : Fintype ι := Fintype.ofFinite ι
  have key : ∀ (s : Finset ι) (t : ι → AddCircle (1 : ℝ)) x,
      A.act (∑ i ∈ s, Pi.single i (t i)) x = B.act (∑ i ∈ s, Pi.single i (t i)) x := by
    intro s t x
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, A.act_zero, B.act_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, A.act_add, B.act_add, ih]
      exact Subtype.ext ((A.act_single _ _ _).trans (B.act_single _ _ _).symm)
  have hact : A.act = B.act := by
    funext t x
    simpa only [Finset.univ_sum_single] using key Finset.univ t x
  cases A; cases B; cases hact; rfl

/-- Two distinct curves of the family that meet admit no torus action.
Catalogue: qt-def-goldman-torus-action-action-angle-torus-for-the-su-2-moduli. -/
theorem GoldmanTorusAction.isEmpty_of_not_disjoint {ι : Type*} [DecidableEq ι] [Finite ι]
    {C : ι → ClosedCurve S} {σ : ∀ i, SplitSurface S (Set.range (C i))}
    {Φ : ∀ i, GoldmanTwistFlow (C i) (σ i)} {i j : ι} (hij : i ≠ j)
    (h : (Set.range (C i) ∩ Set.range (C j)).Nonempty) : IsEmpty (GoldmanTorusAction Φ) :=
  ⟨fun A => Set.not_disjoint_iff_nonempty_inter.2 h (A.pairwise_disjoint hij)⟩

/-- The trivial bundle has every bending coordinate `0` (`arccos 1`).
Catalogue: qt-def-jeffrey-weitsman-bending-coordinates. -/
theorem bendingCoordinates_trivial {J : Type*} (C : J → ClosedCurve S) (j : J) :
    bendingCoordinates C ⟦(Functor.const (FundamentalGroupoid S)).obj (SingleObj.star SU₂)⟧ j =
      0 := by
  norm_num [bendingCoordinates, traceAngle, FlatSU2Bundle.holonomy, SingleObj.id_as_one]

/-- Bending coordinates are angles in `[0, π]`.
Catalogue: qt-def-jeffrey-weitsman-bending-coordinates. -/
theorem bendingCoordinates_mem_Icc {J : Type*} (C : J → ClosedCurve S) (x : FlatSU2Moduli S)
    (j : J) :
    0 ≤ bendingCoordinates C x j ∧ bendingCoordinates C x j ≤ Real.pi :=
  Quotient.inductionOn x fun _ => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Each bending coordinate is the library's trace angle `a_{C_j}` of `C_j`.
Catalogue: qt-def-jeffrey-weitsman-bending-coordinates. -/
theorem bendingCoordinates_eq_traceAngle {J : Type*} (C : J → ClosedCurve S)
    (x : FlatSU2Moduli S) (j : J) : bendingCoordinates C x j = traceAngle (C j) x :=
  rfl

end Skein

/-- For the translation action of `T¹` on itself, the `1`-isotype of `e^{2πix}` is itself:
`Π_1(e^{2πi·})(0) = 1`.
Catalogue: qt-def-isotypic-fourier-component-for-a-torus-action. -/
theorem AddCircle.torusIsotype_translate_fourier_one :
    AddCircle.torusIsotype (ι := Unit) (fun t x => t + x) (fun x => fourier (T := 1) 1 (x ()))
      (fun _ => 1) 0 = 1 := by
  have h : ∀ t : Unit → AddCircle (1 : ℝ),
      UnitAddTorus.mFourier (-fun _ => 1) t • fourier (T := 1) 1 ((t + 0) ()) = 1 := by
    intro t
    rw [UnitAddTorus.mFourier_neg, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      Fintype.prod_unique, add_zero, smul_eq_mul, ← fourier_neg, ← fourier_add,
      neg_add_cancel, fourier_zero]
  rw [AddCircle.torusIsotype, UnitAddTorus.mFourierCoeff]
  change ∫ t, _ ∂(Measure.pi fun _ => @AddCircle.haarAddCircle 1 ⟨one_pos⟩) = _
  simp only [h, integral_const, probReal_univ, one_smul]

/-- The `0`-isotype of a constant is the constant: the Haar measure has mass `1`.
Catalogue: qt-def-isotypic-fourier-component-for-a-torus-action. -/
theorem AddCircle.torusIsotype_const_zero {ι X : Type*} [Fintype ι]
    (act : (ι → AddCircle (1 : ℝ)) → X → X) (c : ℂ) (x : X) :
    AddCircle.torusIsotype act (fun _ => c) 0 x = c := by
  rw [AddCircle.torusIsotype, UnitAddTorus.mFourierCoeff]
  change ∫ t, _ ∂(Measure.pi fun _ => @AddCircle.haarAddCircle 1 ⟨one_pos⟩) = _
  simp [UnitAddTorus.mFourier_zero]

/-- `ω(u, v) = c` whenever `u ∧ v = c θ`.
Catalogue: qt-def-fiberwise-symplectic-form-determined-by-the-trivialized-dete. -/
theorem fibreSymplecticForm_eq_of_wedge {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hV : Module.finrank K V = 2) (θ : ⋀[K]^2 V) (hθ : θ ≠ 0) (u v : V) (c : K)
    (h : exteriorPower.ιMulti K 2 ![u, v] = c • θ) : fibreSymplecticForm hV θ hθ ![u, v] = c := by
  have hc : ∀ B : Module.Basis Unit K (⋀[K]^2 V), ⇑B = (fun _ => θ) → B.coord () θ = 1 := by
    intro B hB
    rw [show θ = B () from (congrFun hB ()).symm, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [fibreSymplecticForm, exteriorPower.alternatingMapLinearEquiv_symm_apply,
    LinearMap.compAlternatingMap_apply, h, map_smul,
    hc _ (coe_basisOfLinearIndependentOfCardEqFinrank _ _), smul_eq_mul, mul_one]

/-- The vector `e₁ ∧ e₂ ∈ ⋀²ℂ²`. -/
def wedgeStd : ⋀[ℂ]^2 (Fin 2 → ℂ) :=
  exteriorPower.ιMulti ℂ 2 fun i : Fin 2 => (Pi.single i 1 : Fin 2 → ℂ)

/-- `e₁ ∧ e₂ ≠ 0`: the determinant pairs it to `1`. -/
theorem wedgeStd_ne_zero : wedgeStd ≠ 0 := by
  intro h
  have h' := congrArg (exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating)) h
  rw [wedgeStd, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, map_zero] at h'
  have h1 : (fun i : Fin 2 => (Pi.single i 1 : Fin 2 → ℂ)) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext i j; exact Matrix.one_eq_pi_single.symm
  rw [h1] at h'
  have h2 : Matrix.det (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := h'
  rw [Matrix.det_one] at h2
  exact one_ne_zero h2

/-- `![e₁, e₂]` is the family `i ↦ e_i`. -/
theorem vec_std :
    (![Pi.single 0 1, Pi.single 1 1] : Fin 2 → Fin 2 → ℂ) = fun i => Pi.single i 1 := by
  funext i; fin_cases i <;> rfl

/-- On `ℂ²` with `θ = e₁ ∧ e₂`, `ω(e₁, e₂) = 1`.
Catalogue: qt-def-fiberwise-symplectic-form-determined-by-the-trivialized-dete. -/
theorem fibreSymplecticForm_std :
    fibreSymplecticForm (Module.finrank_fin_fun ℂ) wedgeStd wedgeStd_ne_zero
      ![Pi.single 0 1, Pi.single 1 1] = 1 :=
  fibreSymplecticForm_eq_of_wedge _ _ _ _ _ 1 (by rw [one_smul, wedgeStd, vec_std])

/-- `ω` depends on `θ`: for `θ = 2 e₁ ∧ e₂`, `ω(e₁, e₂) = 1/2`.
Catalogue: qt-def-fiberwise-symplectic-form-determined-by-the-trivialized-dete. -/
theorem fibreSymplecticForm_two_smul :
    fibreSymplecticForm (Module.finrank_fin_fun ℂ) ((2 : ℂ) • wedgeStd)
      (smul_ne_zero two_ne_zero wedgeStd_ne_zero) ![Pi.single 0 1, Pi.single 1 1] = 1 / 2 :=
  fibreSymplecticForm_eq_of_wedge _ _ _ _ _ _ (by
    rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, wedgeStd, vec_std])

namespace PiTensorProduct

/-- `c_{σ,σ} = id`.
Catalogue: qt-def-unordered-tensor-product-of-a-finite-family-of-superspaces. -/
theorem oddCommutation_self (R : Type*) [CommRing R] {I : Type*} [Fintype I] (V : I → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] (σ : Fin (Fintype.card I) ≃ I) :
    oddCommutation R V σ σ = LinearMap.id :=
  LinearMap.ext fun _ => by simp [oddCommutation]

/-- On `1 ⊗ ⋯ ⊗ 1 ∈ R^{⊗n}`, `c_{σ,σ'}` is multiplication by the sign of `σ'⁻¹σ`.
Catalogue: qt-def-unordered-tensor-product-of-a-finite-family-of-superspaces. -/
theorem oddCommutation_tprod_one (R : Type*) [CommRing R] {I : Type*} [Fintype I]
    (σ σ' : Fin (Fintype.card I) ≃ I) :
    oddCommutation R (fun _ : I => R) σ σ' (tprod R fun _ => 1) =
      ((Equiv.Perm.sign (σ.trans σ'.symm) : ℤ) : R) • tprod R fun _ => 1 := by
  simp [oddCommutation, reindex_symm, reindex_tprod]

/-- For `|I| = 1`, every family is coherent, the unordered product is the whole product over
the single ordering.
Catalogue: qt-def-unordered-tensor-product-of-a-finite-family-of-superspaces. -/
theorem oddUnordered_unit (R : Type*) [CommRing R] (V : Unit → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] : oddUnordered R V = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  simp only [oddUnordered, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  intro σ σ'
  obtain rfl : σ = σ' := Equiv.ext fun _ => Subsingleton.elim _ _
  rw [oddCommutation_self]; rfl

/-- First position of `Fin (card (Fin 2))`. -/
def posZero : Fin (Fintype.card (Fin 2)) := ⟨0, by simp⟩

/-- Second position of `Fin (card (Fin 2))`. -/
def posOne : Fin (Fintype.card (Fin 2)) := ⟨1, by simp⟩

/-- At `|I| = 2` (super swap `x ⊗ y ↦ −y ⊗ x`): the symmetric family `1 ⊗ 1` of odd lines
is not coherent.
Catalogue: qt-def-unordered-tensor-product-of-a-finite-family-of-superspaces. -/
theorem tprod_one_not_mem_oddUnordered :
    (fun _ => tprod ℚ fun _ => (1 : ℚ)) ∉ oddUnordered ℚ (fun _ : Fin 2 => ℚ) := by
  intro h
  simp only [oddUnordered, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.comp_apply,
    LinearMap.proj_apply] at h
  have hab : posZero ≠ posOne := by simp [posZero, posOne, Fin.ext_iff]
  set σ₀ : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
  have hα : σ₀.trans ((Equiv.swap posZero posOne).trans σ₀).symm =
      (Equiv.swap posZero posOne).symm := by
    ext x; simp
  have h1 := h σ₀ ((Equiv.swap posZero posOne).trans σ₀)
  rw [oddCommutation_tprod_one, hα, Equiv.Perm.sign_symm, Equiv.Perm.sign_swap hab] at h1
  have h2 := congrArg (constantBaseRingEquiv (Fin (Fintype.card (Fin 2))) ℚ).toLinearEquiv h1
  norm_num at h2

/-- The cocycle law `c_{σ,σ'} ∘ c_{σ₀,σ} = c_{σ₀,σ'}`. -/
theorem oddCommutation_comp (R : Type*) [CommRing R] {I : Type*} [Fintype I] (V : I → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] (σ₀ σ σ' : Fin (Fintype.card I) ≃ I) :
    oddCommutation R V σ σ' ∘ₗ oddCommutation R V σ₀ σ = oddCommutation R V σ₀ σ' := by
  have hs : ((Equiv.Perm.sign (σ.trans σ'.symm) : ℤ) : R) *
      ((Equiv.Perm.sign (σ₀.trans σ.symm) : ℤ) : R) =
      ((Equiv.Perm.sign (σ₀.trans σ'.symm) : ℤ) : R) := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Equiv.Perm.sign_trans]
    congr 4
    ext x; simp
  refine LinearMap.ext fun x => ?_
  simp only [oddCommutation, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, smul_smul]
  rw [mul_comm, hs]

/-- For every finite `I`: projecting the unordered product to
any one ordering `σ₀` is bijective, so `⊗_{i ∈ I} V_i ≅ V_{σ₀(1)} ⊗ ⋯ ⊗ V_{σ₀(n)}` (for
`I = {1, 2}`: `≅ V₁ ⊗ V₂`, the other component being the super swap of the first).
Catalogue: qt-def-unordered-tensor-product-of-a-finite-family-of-superspaces. -/
theorem oddUnordered_proj_bijective (R : Type*) [CommRing R] {I : Type*} [Fintype I]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (σ₀ : Fin (Fintype.card I) ≃ I) :
    Function.Bijective ((LinearMap.proj σ₀).comp (oddUnordered R V).subtype) := by
  have hmem : ∀ v, v ∈ oddUnordered R V ↔ ∀ σ σ', oddCommutation R V σ σ' (v σ) = v σ' := by
    intro v
    simp [oddUnordered, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  refine ⟨fun v w h => Subtype.ext (funext fun σ => ?_), fun x => ?_⟩
  · simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply] at h
    rw [← (hmem v).1 v.2 σ₀ σ, ← (hmem w).1 w.2 σ₀ σ, h]
  · refine ⟨⟨fun σ => oddCommutation R V σ₀ σ x, (hmem _).2 fun σ σ' => ?_⟩, ?_⟩
    · rw [← LinearMap.comp_apply, oddCommutation_comp]
    · simp [oddCommutation]

end PiTensorProduct

namespace Skein.TwistFlowCut

open Set Complex Topology

local notation "ℍ₂" => EuclideanHalfSpace 2

/-- The identification `ℂ ≃ ℝ²`, `z ↦ (Re z, Im z)`. -/
abbrev eP : ℂ ≃ₗᵢ[ℝ] E² := Complex.orthonormalBasisOneI.repr

/-- The closed unit disc. -/
abbrev disc : Set ℂ := Metric.closedBall 0 1

/-- The closed exterior of the unit disc. -/
abbrev outer : Set ℂ := {z | 1 ≤ ‖z‖}

/-- `Re((1 + z)/(1 − z)) = (1 − |z|²)/|1 − z|²`. -/
theorem re_cayley (z : ℂ) (hz : z ≠ 1) :
    ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  have h : (1 - z) ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← add_div, Complex.normSq_apply, Complex.normSq_apply]
  congr 1
  simp only [add_re, one_re, sub_re, add_im, one_im, sub_im]; ring

/-- The inverse Cayley transform maps `Re w ≥ 0` into the closed disc. -/
theorem norm_cayleyInv_le (w : ℂ) (hw : 0 ≤ w.re) : ‖(w - 1) / (w + 1)‖ ≤ 1 := by
  have h : w + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [norm_div, div_le_one (norm_pos_iff.2 h), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, add_re, add_im]; nlinarith

/-- The inverse Cayley transform misses `1`. -/
theorem cayleyInv_ne_one (w : ℂ) (hw : w + 1 ≠ 0) : (w - 1) / (w + 1) ≠ 1 := by
  rw [Ne, div_eq_one_iff_eq hw]; intro h
  have := congrArg Complex.re h; simp at this; linarith

/-- `w + 1 ≠ 0` on `Re w ≥ 0`. -/
theorem add_one_ne_zero' (w : ℂ) (hw : 0 ≤ w.re) : w + 1 ≠ 0 := fun h => by
  have := congrArg Complex.re h; simp at this; linarith

/-- The Cayley transform `ℍ₂ ≅ D̄ ∖ {1}`, `w ↦ (w − 1)/(w + 1)` for `w = x₀ + i x₁`. -/
def cayley : ℍ₂ ≃ₜ {z : disc // (z : ℂ) ≠ 1} where
  toFun x := ⟨⟨(eP.symm x.1 - 1) / (eP.symm x.1 + 1), by
      simpa using norm_cayleyInv_le _ (by simpa using x.2)⟩,
    cayleyInv_ne_one _ (add_one_ne_zero' _ (by simpa using x.2))⟩
  invFun z := ⟨eP ((1 + z.1.1) / (1 - z.1.1)), by
    show 0 ≤ (eP _) 0
    simp only [eP, Complex.orthonormalBasisOneI_repr_apply]
    rw [re_cayley _ z.2]
    have := z.1.2; simp only [Metric.mem_closedBall, dist_zero_right] at this
    exact div_nonneg (by nlinarith [norm_nonneg (z.1.1 : ℂ)]) (sq_nonneg _)⟩
  left_inv x := by
    have h := add_one_ne_zero' (eP.symm x.1) (by simpa using x.2)
    apply Subtype.ext
    simp only
    set w := eP.symm x.1
    rw [show (1 + (w - 1) / (w + 1)) / (1 - (w - 1) / (w + 1)) = w by field_simp; ring]
    exact LinearIsometryEquiv.apply_symm_apply _ _
  right_inv z := by
    have h : (1 : ℂ) - z.1.1 ≠ 0 := sub_ne_zero.2 (Ne.symm z.2)
    apply Subtype.ext; apply Subtype.ext
    simp only [LinearIsometryEquiv.symm_apply_apply]
    field_simp; ring
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact Continuous.div (by fun_prop) (by fun_prop)
      fun x => add_one_ne_zero' _ (by simpa using x.2)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact eP.continuous.comp (Continuous.div (by fun_prop) (by fun_prop)
      fun z => sub_ne_zero.2 (Ne.symm z.2))

/-- `{z ≠ c}` is open in a subspace of `ℂ`. -/
theorem isOpen_ne (c : ℂ) (s : Set ℂ) : IsOpen {z : s | (z : ℂ) ≠ c} :=
  isOpen_ne_fun continuous_subtype_val continuous_const

/-- The Cayley chart of the disc, defined off `1`. -/
def chartD0 : OpenPartialHomeomorph disc ℍ₂ :=
  (((isOpen_ne 1 disc).isOpenEmbedding_subtypeVal.comp
    cayley.isOpenEmbedding).toOpenPartialHomeomorph _).symm

theorem chartD0_source : chartD0.source = {z : disc | (z : ℂ) ≠ 1} := by
  ext z
  rw [chartD0, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]
  constructor
  · rintro ⟨x, -, rfl⟩; exact (cayley x).2
  · intro hz; exact ⟨cayley.symm ⟨z, hz⟩, by simp⟩

theorem chartD0_apply (z : disc) (hz : (z : ℂ) ≠ 1) : chartD0 z = cayley.symm ⟨z, hz⟩ := by
  have key : ∀ y, chartD0 (((↑) ∘ cayley) y) = y := fun y =>
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
  simpa using key (cayley.symm ⟨z, hz⟩)

theorem chartD0_apply_zero (z : disc) (hz : (z : ℂ) ≠ 1) :
    (chartD0 z).1 0 = (1 - ‖(z : ℂ)‖ ^ 2) / ‖1 - (z : ℂ)‖ ^ 2 := by
  rw [chartD0_apply z hz, ← re_cayley _ hz]; rfl

/-- Negation of the disc. -/
def negD : disc ≃ₜ disc where
  toFun z := ⟨-z, by rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.1 z.2⟩
  invFun z := ⟨-z, by rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.1 z.2⟩
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The Cayley chart of the disc, defined off `-1`. -/
def chartD1 : OpenPartialHomeomorph disc ℍ₂ := negD.toOpenPartialHomeomorph.trans chartD0

theorem chartD1_source : chartD1.source = {z : disc | (z : ℂ) ≠ -1} := by
  ext z
  rw [chartD1, OpenPartialHomeomorph.trans_source, chartD0_source]
  show z ∈ univ ∧ -(z : ℂ) ≠ 1 ↔ (z : ℂ) ≠ -1
  rw [Ne, Ne, neg_eq_iff_eq_neg]; simp

theorem chartD1_apply_zero (z : disc) (hz : (z : ℂ) ≠ -1) :
    (chartD1 z).1 0 = (1 - ‖(z : ℂ)‖ ^ 2) / ‖1 + (z : ℂ)‖ ^ 2 := by
  have : ((negD z : disc) : ℂ) ≠ 1 := by
    simp only [negD, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, ne_eq]
    rwa [neg_eq_iff_eq_neg]
  rw [chartD1, OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
    chartD0_apply_zero _ this]
  simp [negD, sub_neg_eq_add]

instance : ChartedSpace ℍ₂ disc where
  atlas := {chartD0, chartD1}
  chartAt z := if (z : ℂ) = 1 then chartD1 else chartD0
  mem_chart_source z := by
    split_ifs with h
    · rw [chartD1_source]; show (z : ℂ) ≠ -1; rw [h]; norm_num
    · rw [chartD0_source]; exact h
  chart_mem_atlas z := by split_ifs <;> simp

theorem chartAt_D_zero_pos (z : disc) : 0 < (chartAt ℍ₂ z z).1 0 ↔ ‖(z : ℂ)‖ < 1 := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  show 0 < ((if (z : ℂ) = 1 then chartD1 else chartD0) z).1 0 ↔ _
  split_ifs with h
  · rw [chartD1_apply_zero z (by rw [h]; norm_num), h]; norm_num
  · rw [chartD0_apply_zero z h]
    have : 0 < ‖1 - (z : ℂ)‖ ^ 2 := by
      have : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      positivity
    rw [div_pos_iff_of_pos_right this, sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]

/-- Inversion `z ↦ z⁻¹` of the closed exterior onto the punctured disc. -/
def invE : outer ≃ₜ {z : disc // (z : ℂ) ≠ 0} where
  toFun q := ⟨⟨(q : ℂ)⁻¹, mem_closedBall_zero_iff.2 (by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ q.2)⟩,
    inv_ne_zero (norm_pos_iff.1 (lt_of_lt_of_le one_pos q.2))⟩
  invFun z := ⟨(z : ℂ)⁻¹, by
    show 1 ≤ ‖((z : ℂ))⁻¹‖
    rw [norm_inv]
    exact one_le_inv₀ (norm_pos_iff.2 z.2) |>.2 (mem_closedBall_zero_iff.1 z.1.2)⟩
  left_inv q := by simp
  right_inv z := by simp
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact Continuous.inv₀ (by fun_prop)
      fun q => norm_pos_iff.1 (lt_of_lt_of_le one_pos q.2)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.inv₀ (by fun_prop) fun z => z.2

instance : Nonempty outer := ⟨⟨1, by simp⟩⟩

/-- `z ↦ z⁻¹` from the exterior into the disc. -/
def invPH : OpenPartialHomeomorph outer disc :=
  ((isOpen_ne 0 disc).isOpenEmbedding_subtypeVal.comp
    invE.isOpenEmbedding).toOpenPartialHomeomorph _

theorem invPH_apply (q : outer) : ((invPH q : disc) : ℂ) = (q : ℂ)⁻¹ := by
  simp [invPH, invE]

theorem mem_invPH_source (q : outer) : q ∈ invPH.source := by simp [invPH]

/-- The exterior chart defined off `1`. -/
def chartE0 : OpenPartialHomeomorph outer ℍ₂ := invPH.trans chartD0

/-- The exterior chart defined off `-1`. -/
def chartE1 : OpenPartialHomeomorph outer ℍ₂ := invPH.trans chartD1

theorem inv_ne_iff (q : ℂ) (c : ℂ) (hc : c⁻¹ = c) : q⁻¹ ≠ c ↔ q ≠ c := by
  rw [Ne, Ne, inv_eq_iff_eq_inv, hc]

instance : ChartedSpace ℍ₂ outer where
  atlas := {chartE0, chartE1}
  chartAt q := if (q : ℂ) = 1 then chartE1 else chartE0
  mem_chart_source q := by
    split_ifs with h
    · rw [chartE1, OpenPartialHomeomorph.trans_source, chartD1_source]
      refine ⟨mem_invPH_source q, ?_⟩
      show ((invPH q : disc) : ℂ) ≠ -1
      rw [invPH_apply, inv_ne_iff _ _ (by norm_num), h]; norm_num
    · rw [chartE0, OpenPartialHomeomorph.trans_source, chartD0_source]
      refine ⟨mem_invPH_source q, ?_⟩
      show ((invPH q : disc) : ℂ) ≠ 1
      rw [invPH_apply, inv_ne_iff _ _ (by norm_num)]; exact h
  chart_mem_atlas q := by split_ifs <;> simp

theorem chartAt_E_zero_pos (q : outer) : 0 < (chartAt ℍ₂ q q).1 0 ↔ 1 < ‖(q : ℂ)‖ := by
  have hq : 0 < ‖(q : ℂ)‖ := lt_of_lt_of_le one_pos q.2
  have key : 0 < (chartAt ℍ₂ (invPH q) (invPH q)).1 0 ↔ ‖(q : ℂ)⁻¹‖ < 1 :=
    chartAt_D_zero_pos _
  rw [norm_inv, inv_lt_one₀ hq] at key
  rw [← key]
  show 0 < ((if (q : ℂ) = 1 then chartE1 else chartE0) q).1 0 ↔
    0 < ((if ((invPH q : disc) : ℂ) = 1 then chartD1 else chartD0) (invPH q)).1 0
  by_cases h : (q : ℂ) = 1
  · rw [if_pos h, if_pos (by rw [invPH_apply, h, inv_one])]; rfl
  · rw [if_neg h, if_neg (by rw [invPH_apply, inv_eq_one]; exact h)]; rfl

/-- `Σ|C`: the closed disc and the closed exterior, the plane cut along the unit circle. -/
abbrev cutPlane : Type := disc ⊕ outer

/-- The interior points of the cut plane: off the two boundary circles. -/
def interiorPred : cutPlane → Prop
  | .inl z => ‖(z : ℂ)‖ < 1
  | .inr q => 1 < ‖(q : ℂ)‖

theorem mem_interior_iff (x : cutPlane) :
    x ∈ (𝓡∂ 2).interior cutPlane ↔ interiorPred x := by
  show extChartAt (𝓡∂ 2) x x ∈ interior (range (𝓡∂ 2)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace, extChartAt_coe, Function.comp_apply]
  show 0 < (chartAt ℍ₂ x x).1 0 ↔ _
  cases x with
  | inl z => rw [sum_chartAt_inl_apply]; exact chartAt_D_zero_pos z
  | inr q => rw [sum_chartAt_inr_apply]; exact chartAt_E_zero_pos q

theorem interior_eq : (𝓡∂ 2).interior cutPlane = {x | interiorPred x} :=
  Set.ext mem_interior_iff

attribute [local instance] finrank_real_complex_fact'

/-- The unit circle `z ↦ (Re z, Im z)` in the plane. -/
def unitCircle : ClosedCurve E² :=
  ⟨fun z => eP z, eP.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere⟩

theorem mem_range_unitCircle (y : E²) : y ∈ range unitCircle ↔ ‖eP.symm y‖ = 1 := by
  constructor
  · rintro ⟨z, rfl⟩
    show ‖eP.symm (eP z)‖ = 1
    rw [LinearIsometryEquiv.symm_apply_apply]; exact Circle.norm_coe z
  · intro h
    exact ⟨(⟨eP.symm y, mem_sphere_zero_iff_norm.2 h⟩ : Submonoid.unitSphere ℂ),
      LinearIsometryEquiv.apply_symm_apply _ _⟩

/-- The projection `Σ|C → ℝ²`. -/
def projCut : C(cutPlane, E²) :=
  ⟨Sum.elim (fun z => eP z) (fun q => eP q), by fun_prop⟩

theorem isOpen_image_val {s W : Set ℂ} (U : Set s) (hU : IsOpen U) (hW : IsOpen W)
    (hWs : W ⊆ s) :
    IsOpen (((↑) : s → ℂ) '' (U ∩ (↑) ⁻¹' W)) := by
  obtain ⟨G, hG, rfl⟩ := isOpen_induced_iff.1 hU
  rw [← preimage_inter, Subtype.image_preimage_coe,
    inter_eq_right.2 (inter_subset_right.trans hWs)]
  exact hG.inter hW

theorem isOpenMap_interior :
    IsOpenMap fun y : (𝓡∂ 2).interior cutPlane => projCut y := by
  intro O hO
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  have himg : (fun y : (𝓡∂ 2).interior cutPlane => projCut y) '' ((↑) ⁻¹' O') =
      eP '' ((Subtype.val : disc → ℂ) '' (Sum.inl ⁻¹' O' ∩
        (Subtype.val : disc → ℂ) ⁻¹' Metric.ball (0 : ℂ) 1)) ∪
      eP '' ((Subtype.val : outer → ℂ) '' (Sum.inr ⁻¹' O' ∩
        (Subtype.val : outer → ℂ) ⁻¹' {z : ℂ | 1 < ‖z‖})) := by
    ext y
    constructor
    · rintro ⟨⟨x, hxi⟩, hxO, rfl⟩
      rw [interior_eq] at hxi
      cases x with
      | inl z =>
        have h1 : ‖(z : ℂ)‖ < 1 := hxi
        exact Or.inl ⟨(z : ℂ), ⟨z, ⟨hxO, mem_ball_zero_iff.2 h1⟩, rfl⟩, rfl⟩
      | inr q =>
        have h1 : 1 < ‖(q : ℂ)‖ := hxi
        exact Or.inr ⟨(q : ℂ), ⟨q, ⟨hxO, h1⟩, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨z, ⟨hzO, hz⟩, rfl⟩, rfl⟩ | ⟨_, ⟨q, ⟨hqO, hq⟩, rfl⟩, rfl⟩)
      · exact ⟨⟨.inl z, by rw [interior_eq]; exact mem_ball_zero_iff.1 hz⟩, hzO, rfl⟩
      · exact ⟨⟨.inr q, by rw [interior_eq]; exact hq⟩, hqO, rfl⟩
  rw [himg]
  refine IsOpen.union (eP.toHomeomorph.isOpenMap _ ?_) (eP.toHomeomorph.isOpenMap _ ?_)
  · exact isOpen_image_val _ (hO'.preimage continuous_inl) Metric.isOpen_ball
      Metric.ball_subset_closedBall
  · exact isOpen_image_val _ (hO'.preimage continuous_inr)
      (isOpen_lt continuous_const continuous_norm)
      fun z (hz : 1 < ‖z‖) => (le_of_lt hz : 1 ≤ ‖z‖)

theorem injective_interior :
    Function.Injective fun y : (𝓡∂ 2).interior cutPlane => projCut y := by
  rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
  rw [interior_eq] at hx hx'
  have h' : eP (Sum.elim (fun z : disc => (z : ℂ)) (fun q : outer => (q : ℂ)) x) =
      eP (Sum.elim (fun z : disc => (z : ℂ)) (fun q : outer => (q : ℂ)) x') := by
    cases x <;> cases x' <;> exact h
  have h'' := eP.injective h'
  apply Subtype.ext
  cases x with
  | inl z => cases x' with
    | inl z' => exact congrArg Sum.inl (Subtype.ext h'')
    | inr q' =>
      simp only [Sum.elim_inl, Sum.elim_inr] at h''
      exact absurd (h'' ▸ hx : ‖(q' : ℂ)‖ < 1) (not_lt.2 (le_of_lt hx'))
  | inr q => cases x' with
    | inl z' =>
      simp only [Sum.elim_inl, Sum.elim_inr] at h''
      exact absurd (h'' ▸ hx' : ‖(q : ℂ)‖ < 1) (not_lt.2 (le_of_lt hx))
    | inr q' => exact congrArg Sum.inr (Subtype.ext h'')

theorem isClosedMap_projCut : IsClosedMap projCut := by
  refine IsClosedMap.sumElim ?_ ?_
  · exact eP.toHomeomorph.isClosedMap.comp (Metric.isClosed_closedBall.isClosedMap_subtype_val)
  · exact eP.toHomeomorph.isClosedMap.comp
      ((isClosed_le continuous_const continuous_norm).isClosedMap_subtype_val)

theorem surjective_projCut : Function.Surjective projCut := by
  intro y
  rcases le_or_gt ‖eP.symm y‖ 1 with h | h
  · exact ⟨.inl ⟨eP.symm y, mem_closedBall_zero_iff.2 h⟩,
      LinearIsometryEquiv.apply_symm_apply _ _⟩
  · exact ⟨.inr ⟨eP.symm y, le_of_lt h⟩, LinearIsometryEquiv.apply_symm_apply _ _⟩

/-- The side `C₊`: the boundary circle of the disc. -/
def plusMap (z : Metric.sphere (0 : ℂ) 1) : cutPlane :=
  .inl ⟨z, Metric.sphere_subset_closedBall z.2⟩

/-- The side `C₋`: the boundary circle of the exterior. -/
def minusMap (z : Metric.sphere (0 : ℂ) 1) : cutPlane :=
  .inr ⟨z, ge_of_eq (mem_sphere_zero_iff_norm.1 z.2)⟩

theorem continuous_plusMap : Continuous plusMap :=
  continuous_inl.comp (Continuous.subtype_mk continuous_subtype_val _)

theorem continuous_minusMap : Continuous minusMap :=
  continuous_inr.comp (Continuous.subtype_mk continuous_subtype_val _)

theorem isEmbedding_side (s : Set cutPlane) (hs : IsCompact s)
    (hinj : ∀ x ∈ s, ∀ x' ∈ s, projCut x = projCut x' → x = x') :
    IsEmbedding fun y : s => projCut y := by
  have := isCompact_iff_compactSpace.1 hs
  exact (Continuous.isClosedEmbedding (projCut.continuous.comp continuous_subtype_val)
    fun a b h => Subtype.ext (hinj a a.2 b b.2 h)).isEmbedding

theorem image_side (f : Metric.sphere (0 : ℂ) 1 → cutPlane) (hf : ∀ z, projCut (f z) = eP z) :
    projCut '' range f = range unitCircle := by
  ext y
  rw [mem_range_unitCircle]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    rw [hf, LinearIsometryEquiv.symm_apply_apply]; exact mem_sphere_zero_iff_norm.1 z.2
  · intro h
    exact ⟨f ⟨eP.symm y, mem_sphere_zero_iff_norm.2 h⟩, mem_range_self _,
      by rw [hf]; exact LinearIsometryEquiv.apply_symm_apply _ _⟩

/-- The plane cut along the unit circle: the closed disc and the closed exterior. -/
def cutSurface : SplitSurface E² (range unitCircle) where
  carrier := cutPlane
  proj := projCut
  isQuotientMap_proj :=
    isClosedMap_projCut.isQuotientMap projCut.continuous surjective_projCut
  isEmbedding_interior :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (projCut.continuous.comp continuous_subtype_val) injective_interior
      isOpenMap_interior).isEmbedding
  image_interior := by
    ext y
    rw [mem_compl_iff, mem_range_unitCircle, interior_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      cases x with
      | inl z =>
        have h1 : ‖(z : ℂ)‖ < 1 := hx
        show ‖eP.symm (eP z)‖ ≠ 1
        rw [LinearIsometryEquiv.symm_apply_apply]; exact ne_of_lt h1
      | inr q =>
        have h1 : 1 < ‖(q : ℂ)‖ := hx
        show ‖eP.symm (eP q)‖ ≠ 1
        rw [LinearIsometryEquiv.symm_apply_apply]; exact ne_of_gt h1
    · intro h
      rcases lt_or_gt_of_ne h with h | h
      · exact ⟨.inl ⟨eP.symm y, mem_closedBall_zero_iff.2 (le_of_lt h)⟩, h,
          LinearIsometryEquiv.apply_symm_apply _ _⟩
      · exact ⟨.inr ⟨eP.symm y, le_of_lt h⟩, h, LinearIsometryEquiv.apply_symm_apply _ _⟩
  plus := range plusMap
  minus := range minusMap
  disjoint_plus_minus := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', h⟩
    exact Sum.inr_ne_inl h
  plus_union_minus := by
    rw [← ModelWithCorners.compl_interior, interior_eq]
    ext x
    simp only [mem_union, mem_range, mem_compl_iff, mem_ofPred_eq]
    cases x with
    | inl z =>
      have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
      constructor
      · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
        · cases hw; show ¬ ‖(w : ℂ)‖ < 1
          rw [mem_sphere_zero_iff_norm.1 w.2]; exact lt_irrefl _
        · cases hw
      · intro h
        exact Or.inl ⟨⟨z, mem_sphere_zero_iff_norm.2 (le_antisymm hz (not_lt.1 h))⟩, rfl⟩
    | inr q =>
      constructor
      · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
        · cases hw
        · cases hw; show ¬ 1 < ‖(w : ℂ)‖
          rw [mem_sphere_zero_iff_norm.1 w.2]; exact lt_irrefl _
      · intro h
        exact Or.inr ⟨⟨q, mem_sphere_zero_iff_norm.2 (le_antisymm (not_lt.1 h) q.2)⟩, rfl⟩
  isEmbedding_plus := isEmbedding_side _ (isCompact_range continuous_plusMap) (by
    rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ h
    exact congrArg plusMap (Subtype.ext (eP.injective h)))
  image_plus := image_side _ fun _ => rfl
  isEmbedding_minus := isEmbedding_side _ (isCompact_range continuous_minusMap) (by
    rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ h
    exact congrArg minusMap (Subtype.ext (eP.injective h)))
  image_minus := image_side _ fun _ => rfl

end Skein.TwistFlowCut

namespace Skein

open TwistFlowCut in
/-- The plane is simply connected, so every holonomy around the unit circle is `1`: `M°_C = ∅`.
Catalogue: qt-def-goldman-twist-flow. -/
theorem nonCentralLocus_unitCircle : nonCentralLocus unitCircle = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨E, rfl⟩ := Quotient.exists_rep x
  refine hx E rfl ?_
  have h : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
      (Canon.Skein.loopPath (unitCircle : C(Circle, E²)))) = 𝟙 _ :=
    @Subsingleton.elim (Path.Homotopic.Quotient (unitCircle 1) (unitCircle 1)) _ _ _
  refine ⟨1, Subgroup.one_mem _, ?_⟩
  simp only [FlatSU2Bundle.holonomy, h, E.map_id]
  rfl

open TwistFlowCut in
/-- DEGENERATE witness: the twist flow along the unit circle of the plane cut into disc and
exterior, the (empty) action on `M°_C = ∅`. Its fields are jointly satisfiable; it is no model.
Catalogue: qt-def-goldman-twist-flow. -/
def unitCircleTwistFlow : GoldmanTwistFlow unitCircle cutSurface where
  isEmbedding := eP.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  act _ x := x
  act_zero _ := rfl
  act_add _ _ _ := rfl
  isGoldmanTwist _ _ _ h := absurd h (by rw [nonCentralLocus_unitCircle]; exact Set.notMem_empty _)

/-- DEGENERATE witness: the torus action of the empty family of curves on the plane, the
one-point torus `T^∅` acting trivially on `M(ℝ²)`; it is no model.
Catalogue: qt-def-goldman-torus-action-action-angle-torus-for-the-su-2-moduli. -/
def emptyTorusAction :
    GoldmanTorusAction (S := E²) (ι := Empty) (C := fun i => i.elim) (σ := fun i => i.elim)
      (fun i => i.elim) where
  pairwise_disjoint i := i.elim
  act _ x := x
  act_zero _ := rfl
  act_add _ _ _ := rfl
  act_single i := i.elim

end Skein

namespace Skein

variable {S : Type} [TopologicalSpace S] [ChartedSpace E² S]

/-- `M°_C`, stated by asking every representative of a class, equals the set of classes that
have some representative whose holonomy around `C` is not central.
Catalogue: qt-def-goldman-twist-flow. -/
theorem nonCentralLocus_eq_setOf_exists (C : ClosedCurve S) :
    nonCentralLocus C = {x | ∃ E : FlatSU2Bundle S, ⟦E⟧ = x ∧
      E.holonomy (Canon.Skein.loopPath C) ∉ Subtype.val '' (Subgroup.center SU₂ : Set SU₂)} := by
  ext x
  obtain ⟨E, rfl⟩ := Quotient.exists_rep x
  constructor
  · intro h
    exact ⟨E, rfl, (mk_mem_nonCentralLocus_iff C E).1 h⟩
  · rintro ⟨F, hF, hFc⟩
    rw [← hF]
    exact (mk_mem_nonCentralLocus_iff C F).2 hFc

end Skein

