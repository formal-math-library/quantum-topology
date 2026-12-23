/-
The orientation of a flag at a triangle from the turnings of the squares of a positive chart.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.Blocks
import Canon.Lemmas.HandleCalculus.LineField.ConvexTurning
import Canon.Lemmas.HandleCalculus.LineField.PlaneTransition
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.FlagVolume
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.TriangleCharts
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.CellTree

/-!
# Signs of flags in positive charts

A flag through the centre of a triangle gives a triangle in the square inside and one in the
square around.  In a positive product chart of the block the sign of the flag times the turnings
of the two squares round points of these triangles is minus the square of a full turn: the
centres of the flag split as the products of their parts, and near such a pair of points the
chart is affine.

## Main definitions and results

* `ShadowSignature.squareCoord`: the coordinate of a square.
* `ShadowSignature.turn3`: the turning of a function round a point along a triangle.
* `ShadowSignature.exists_signed_flag`: the sign.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Canon Canon.Ends
open Canon.GluingSpines (chainSet)
open SimplicialCochain (isOrderedFace_comp_perm)
open Canon.MarkedSphere (toComplex)
open HandleCalculus
open scoped Real

namespace ShadowSignature

section Turning

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coordinate of a point of a square. -/
def squareCoord (α : (Fin 2 → ℝ) → V) (y : V) : ℂ :=
  toComplex (Function.invFunOn α (plBall 2) y)

/-- The turning of `F` round its value at `y₀` along the sides of the triangle `p`, `q`, `r`. -/
def turn3 (F : V → ℂ) (y₀ p q r : V) : ℝ :=
  Complex.segTurn (fun y => F y - F y₀) p q + Complex.segTurn (fun y => F y - F y₀) q r +
    Complex.segTurn (fun y => F y - F y₀) r p

variable {F : V → ℂ} {a : V →ᵃ[ℝ] ℂ} {L : Fin 3 → V} {μ : Fin 3 → ℝ} {y₀ : V}

/-- An injective function that is affine near an inner point of a triangle turns round it there as
the affine map does. -/
theorem sign_mul_turn3 (hL : AffineIndependent ℝ L) (hμ : μ ∈ _root_.stdSimplex ℝ (Fin 3))
    (hpos : ∀ i, 0 < μ i) (hy : ∑ i, μ i • L i = y₀)
    (hF : ContinuousOn F (convexHull ℝ (range L))) (hinj : InjOn F (convexHull ℝ (range L)))
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hval : F y₀ = a y₀)
    (hgerm : ∀ y ∈ convexHull ℝ (range L),
      F ((1 - τ) • y₀ + τ • y) = a ((1 - τ) • y₀ + τ • y)) :
    Complex.triangleDet (a (L 0)) (a (L 1)) (a (L 2)) ≠ 0 ∧
      Real.sign (Complex.triangleDet (a (L 0)) (a (L 1)) (a (L 2))) *
        turn3 F y₀ (L 0) (L 1) (L 2) = 2 * π := by
  set T := convexHull ℝ (range L)
  have hy₀ : y₀ ∈ T := hy ▸ combination_mem (convex_convexHull ℝ _)
    (fun i => subset_convexHull ℝ _ (mem_range_self i)) hμ
  set h := AffineMap.homothety y₀ τ with hhdef
  have hh : ∀ z, h z = (1 - τ) • y₀ + τ • z := fun z => by
    rw [hhdef, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    module
  have hhT : ∀ z ∈ T, h z ∈ T := fun z hz => hh z ▸
    (convex_convexHull ℝ _) hy₀ hz (by linarith) hτ.le (by ring)
  have hhi : Function.Injective h := fun p q e => by
    rw [hh, hh, add_right_inj] at e
    exact smul_right_injective V hτ.ne' e
  set G : V → ℂ := fun z => F z - F y₀ with hGdef
  set a' : V →ᵃ[ℝ] ℂ := a - AffineMap.const ℝ V (a y₀) with ha'def
  have ha'app : ∀ z, a' z = a z - a y₀ := fun z => by simp [ha'def]
  have hGa : ∀ z ∈ T, G (h z) = a' (h z) := fun z hz => by
    simp only [hGdef, ha'app, hh, hgerm z hz, hval]
  have ha'h : ∀ z, a' (h z) = τ • a' z := fun z => by
    have he : a' (h z) = (1 - τ) • a' y₀ + τ • a' z :=
      hh z ▸ Convex.combo_affine_apply (by ring)
    simpa [ha'app] using he
  have hind : AffineIndependent ℝ ![L 0, L 1, L 2] := by
    convert hL using 1
    funext i; fin_cases i <;> rfl
  have hrange : ({L 0, L 1, L 2} : Set V) = range L := by
    ext z
    simp [Fin.exists_fin_succ, eq_comm]
  set D := Complex.triangleDet (a (L 0)) (a (L 1)) (a (L 2))
  have hDb : Complex.triangleDet (a' (h (L 0))) (a' (h (L 1))) (a' (h (L 2))) = τ ^ 2 * D := by
    simp [ha'h, ha'app, D, Complex.triangleDet_eq]
    ring
  have hD : D ≠ 0 := by
    intro hD0
    refine Complex.triangleDet_ne_zero_of_injOn (a := a'.comp h) hind (fun p hp q hq e => ?_)
      (by simpa [hD0] using hDb)
    rw [hrange] at hp hq
    refine hhi (hinj (hhT p hp) (hhT q hq) ?_)
    have := (hGa p hp).trans (e.trans (hGa q hq).symm)
    simpa [hGdef] using this
  refine ⟨hD, ?_⟩
  -- the turning round the small triangle
  have hsmall : ∀ i j, Complex.segTurn G (h (L i)) (h (L j)) =
      Complex.segTurn (a'.comp h) (L i) (L j) := fun i j => by
    rw [Complex.segTurn_congr (G := a') fun z hz => ?_, Complex.segTurn_affine,
      Complex.segTurn_affine]
    · rfl
    · rw [← image_segment ℝ h] at hz
      obtain ⟨z, hz, rfl⟩ := hz
      exact hGa z ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_range_self i))
        (subset_convexHull ℝ _ (mem_range_self j)) hz)
  have hzero : μ 0 • (a'.comp h) (L 0) + μ 1 • (a'.comp h) (L 1) + μ 2 • (a'.comp h) (L 2) = 0 := by
    have h1 : μ 0 + μ 1 + μ 2 = 1 := by simpa [Fin.sum_univ_three] using hμ.2
    have hay : a y₀ = ∑ i, μ i • a (L i) := by
      rw [← hy, ← Finset.affineCombination_eq_linear_combination _ _ _ hμ.2,
        Finset.map_affineCombination _ _ _ hμ.2,
        Finset.affineCombination_eq_linear_combination _ _ _ hμ.2]
      rfl
    rw [Fin.sum_univ_three] at hay
    simp only [AffineMap.comp_apply, ha'h, ha'app]
    rw [show μ 0 = 1 - μ 1 - μ 2 by linarith] at hay ⊢
    linear_combination (norm := module) (-τ) • hay
  have hsign := Complex.sign_mul_segTurn_triangle (a := a'.comp h) (u := L 0) (v := L 1) (w := L 2)
    (hpos 0) (hpos 1) (hpos 2) (by simpa [Fin.sum_univ_three] using hμ.2) hzero
    (by simp only [AffineMap.comp_apply, hDb]; exact mul_ne_zero (pow_ne_zero 2 hτ.ne') hD)
  simp only [AffineMap.comp_apply, hDb] at hsign
  have hs2 : Real.sign (τ ^ 2 * D) = Real.sign D := by
    rcases hD.lt_or_gt with h' | h' <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, h', mul_neg_of_pos_of_neg, pow_pos hτ 2]
  rw [hs2, ← hsmall, ← hsmall, ← hsmall] at hsign
  rw [← hsign]
  congr 1
  -- the three bands between the triangles do not turn
  have hband : ∀ i j k : Fin 3, k ≠ i → k ≠ j →
      Complex.segTurn G (L i) (L j) + Complex.segTurn G (L j) (h (L j)) =
        Complex.segTurn G (L i) (h (L i)) + Complex.segTurn G (h (L i)) (h (L j)) := by
    intro i j k hki hkj
    set Q := convexHull ℝ ({L i, L j, h (L i), h (L j)} : Set V)
    set S := {w ∈ _root_.stdSimplex ℝ (Fin 3) | w k ≤ (1 - τ) * μ k}
    have hSc : Convex ℝ S := (convex_stdSimplex ℝ _).inter
      (convex_halfSpace_le (LinearMap.proj k).isLinear _)
    have hSQ : Q ⊆ Fintype.linearCombination ℝ L '' S := by
      refine convexHull_min ?_ (hSc.linear_image _)
      have hv : ∀ l, k ≠ l → L l ∈ Fintype.linearCombination ℝ L '' S := fun l hl =>
        ⟨Pi.single l 1, ⟨single_mem_stdSimplex ℝ l, by
          simpa [hl] using mul_nonneg (sub_nonneg.2 hτ1.le) (hpos k).le⟩,
          by simp [Fintype.linearCombination_apply, Pi.single_apply]⟩
      have hv' : ∀ l, k ≠ l → h (L l) ∈ Fintype.linearCombination ℝ L '' S := fun l hl =>
        ⟨(1 - τ) • μ + τ • Pi.single l 1,
          ⟨(convex_stdSimplex ℝ _) hμ (single_mem_stdSimplex ℝ l) (by linarith) hτ.le (by ring),
            by simp [hl]⟩,
          by
            rw [map_add, map_smul, map_smul, hh, ← hy]
            simp [Fintype.linearCombination_apply, Pi.single_apply]⟩
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨hv i hki, hv j hkj, hv' i hki, hv' j hkj⟩
    have hQT : Q ⊆ T := convexHull_min (by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨subset_convexHull ℝ _ (mem_range_self i), subset_convexHull ℝ _ (mem_range_self j),
        hhT _ (subset_convexHull ℝ _ (mem_range_self i)),
        hhT _ (subset_convexHull ℝ _ (mem_range_self j))⟩) (convex_convexHull ℝ _)
    have hne : ∀ z ∈ Q, G z ≠ 0 := fun z hz hz0 => by
      obtain ⟨w, ⟨hw, hwk⟩, rfl⟩ := hSQ hz
      have e := hinj (hQT hz) hy₀ (sub_eq_zero.1 hz0)
      rw [Fintype.linearCombination_apply, ← hy] at e
      rw [weights_eq hL (hw.2.trans hμ.2.symm) e] at hwk
      nlinarith [hpos k]
    have hGc : ContinuousOn G Q := (hF.sub continuousOn_const).mono hQT
    obtain ⟨l, -, -, hl⟩ := Complex.exists_log_segTurn (convex_convexHull ℝ _) hGc hne
    have hm : ∀ {z}, z ∈ ({L i, L j, h (L i), h (L j)} : Set V) → z ∈ Q :=
      fun hz => subset_convexHull ℝ _ hz
    rw [hl _ (hm (by simp)) _ (hm (by simp)), hl _ (hm (by simp)) _ (hm (by simp)),
      hl _ (hm (by simp)) _ (hm (by simp)), hl _ (hm (by simp)) _ (hm (by simp))]
    ring
  have h0 := hband 0 1 2 (by decide) (by decide)
  have h1 := hband 1 2 0 (by decide) (by decide)
  have h2 := hband 2 0 1 (by decide) (by decide)
  show Complex.segTurn G _ _ + Complex.segTurn G _ _ + Complex.segTurn G _ _ = _
  linarith

variable [FiniteDimensional ℝ V]

/-- A triangle at the middle of a square has an inner point near the middle round which the
coordinate turns as an affine map. -/
theorem exists_turn_point {α : (Fin 2 → ℝ) → V} {A : Set V}
    (hα : IsPiecewiseAffineBijOn α (plBall 2) A) (hL : AffineIndependent ℝ L)
    (hLA : convexHull ℝ (range L) ⊆ A) (h0 : α 0 = L 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ _root_.stdSimplex ℝ (Fin 3), (∀ i, 0 < μ i) ∧ μ 1 + μ 2 < ε ∧
      ‖Function.invFunOn α (plBall 2) (∑ i, μ i • L i)‖ < 1 / 2 ∧
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ ∃ a : V →ᵃ[ℝ] ℂ,
        (∀ τ ∈ Icc 0 τ₀, ∀ y ∈ convexHull ℝ (range L),
          squareCoord α ((1 - τ) • ∑ i, μ i • L i + τ • y) =
            a ((1 - τ) • ∑ i, μ i • L i + τ • y)) ∧
        Complex.triangleDet (a (L 0)) (a (L 1)) (a (L 2)) ≠ 0 ∧
        Real.sign (Complex.triangleDet (a (L 0)) (a (L 1)) (a (L 2))) *
          turn3 (squareCoord α) (∑ i, μ i • L i) (L 0) (L 1) (L 2) = 2 * π := by
  classical
  set T := convexHull ℝ (range L)
  have hTc : IsCompact T := (finite_range L).isCompact_convexHull ℝ
  have hcube : IsCompactPolyhedron (plBall 2) :=
    (show plBall 2 = Icc (-1) 1 from Set.ext fun x => by
      simp [plBall, abs_le, Pi.le_def, forall_and]) ▸ Shadow.isCompactPolyhedron_cube 2
  have hinv : IsPiecewiseAffineOn (Function.invFunOn α (plBall 2)) A := hα.bijOn.image_eq ▸
    Shadow.isPiecewiseAffineOn_invFunOn hcube hα.isPiecewiseAffineOn hα.bijOn.injOn
  have hF : IsPiecewiseAffineOn (squareCoord α) T :=
    ((isPiecewiseAffineOn_continuousAffineMap
      (toComplex : (Fin 2 → ℝ) →L[ℝ] ℂ).toContinuousAffineMap univ).comp hinv
        (mapsTo_univ _ _)).mono hLA
  have hFi : InjOn (squareCoord α) T := fun p hp q hq e =>
    hα.bijOn.surjOn.rightInvOn_invFunOn.injOn (hLA hp) (hLA hq) (toComplex.injective e)
  have hL0 : L 0 ∈ T := subset_convexHull ℝ _ (mem_range_self 0)
  -- near the middle
  have hzero : Function.invFunOn α (plBall 2) (L 0) = 0 :=
    h0 ▸ hα.bijOn.injOn.leftInvOn_invFunOn (zero_mem_plBall_sdiff 1).1
  obtain ⟨δ, hδ, hδT⟩ := Metric.continuousWithinAt_iff.1 (hinv.1 _ (hLA hL0)) (1 / 2) one_half_pos
  set N := ‖L 1 - L 0‖ + ‖L 2 - L 0‖ + 1
  set ε' := min (min ε 1) (δ / N)
  have hN : 0 < N := by positivity
  have hε' : 0 < ε' := lt_min (lt_min hε one_pos) (div_pos hδ hN)
  -- a piece with an inner point
  obtain ⟨P, hP, hcov, haff⟩ := hF.exists_polyhedral_cover (convex_convexHull ℝ _) hTc
  let par : (Fin 2 → ℝ) →ᵃ[ℝ] V :=
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (L 1 - L 0) +
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight (L 2 - L 0)).toAffineMap +
        AffineMap.const ℝ _ (L 0)
  have hpar : ∀ x, par x = L 0 + (x 0 • (L 1 - L 0) + x 1 • (L 2 - L 0)) := fun x => by
    simp [par, add_comm]
  set U : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < ε'}
  have hUo : IsOpen U := (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
  have hwt : ∀ x : Fin 2 → ℝ, ∑ i, ![1 - x 0 - x 1, x 0, x 1] i • L i = par x := fun x => by
    simp [Fin.sum_univ_three, hpar]
    module
  have hUs : ∀ x ∈ U, ![1 - x 0 - x 1, x 0, x 1] ∈ _root_.stdSimplex ℝ (Fin 3) := fun x hx => by
    have : ε' ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_three]; ring⟩
    fin_cases i <;> simp <;> linarith [hx.1, hx.2.1, hx.2.2]
  obtain ⟨H, hH, x₀, hx₀⟩ := Complex.exists_interior_inter_nonempty
    (Q := fun H => par ⁻¹' halfSpaceInter H)
    (fun H => IsClosed.preimage par.continuous_of_finiteDimensional (by
      simp only [halfSpaceInter, ofPred_forall]
      exact isClosed_biInter fun l _ => isClosed_le continuous_const l.continuous))
    hP.toFinset hUo
    ⟨![ε' / 3, ε' / 3], by simp [U]; exact ⟨hε', by linarith⟩⟩
    fun x hx => by
      obtain ⟨H, hH, hxH⟩ := hcov _ (show par x ∈ T from hwt x ▸ combination_mem
        (convex_convexHull ℝ _) (fun i => subset_convexHull ℝ _ (mem_range_self i)) (hUs x hx))
      exact ⟨H, hP.mem_toFinset.2 hH, hxH⟩
  obtain ⟨hx₀U, hx₀H⟩ := interior_subset hx₀
  obtain ⟨g, hg⟩ := haff H (hP.mem_toFinset.1 hH)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hx₀
  set μ : Fin 3 → ℝ := ![1 - x₀ 0 - x₀ 1, x₀ 0, x₀ 1]
  have hμs := hUs x₀ hx₀U
  have hμpos : ∀ i, 0 < μ i := fun i => by
    have : ε' ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    fin_cases i <;> simp [μ] <;> linarith [hx₀U.1, hx₀U.2.1, hx₀U.2.2]
  set y₀ := ∑ i, μ i • L i
  have hy₀T : y₀ ∈ T := combination_mem (convex_convexHull ℝ _)
    (fun i => subset_convexHull ℝ _ (mem_range_self i)) hμs
  set τ₀ := min (1 / 2) (r / 4)
  have hτ₀ : 0 < τ₀ := lt_min one_half_pos (by linarith)
  have hgerm : ∀ τ ∈ Icc 0 τ₀, ∀ y ∈ T, squareCoord α ((1 - τ) • y₀ + τ • y) =
      (g : V →ᵃ[ℝ] ℂ) ((1 - τ) • y₀ + τ • y) := fun τ hτ y hy => by
    have hτ1 : τ ≤ 1 / 2 := hτ.2.trans (min_le_left _ _)
    refine hg ⟨(convex_convexHull ℝ _) hy₀T hy (by linarith) hτ.1 (by ring), ?_⟩
    obtain ⟨w, hw, rfl⟩ := exists_weights hy
    have hw1 : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw.2
    set x : Fin 2 → ℝ := (1 - τ) • x₀ + τ • ![w 1, w 2]
    have hw0 : w 0 = 1 - w 1 - w 2 := by linarith
    have hx : par x = (1 - τ) • y₀ + τ • ∑ i, w i • L i := by
      have hxi : ∀ i, x i = (1 - τ) * x₀ i + τ * ![w 1, w 2] i := fun i => rfl
      simp [hpar, hxi, y₀, μ, Fin.sum_univ_three, hw0]
      module
    rw [← hx]
    refine (interior_subset (hball (Metric.mem_ball.2 ?_))).2
    rw [dist_eq_norm, show x - x₀ = τ • (![w 1, w 2] - x₀) by simp only [x]; module, norm_smul,
      Real.norm_of_nonneg hτ.1]
    have hb : ‖![w 1, w 2] - x₀‖ ≤ 2 := (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i => by
      have := hμs.1 0; have := hμs.1 1; have := hμs.1 2
      have := hw.1 0; have := hw.1 1; have := hw.1 2
      simp [μ] at *
      fin_cases i <;> simp [abs_le] <;> constructor <;> linarith
    calc τ * ‖![w 1, w 2] - x₀‖ ≤ r / 4 * 2 := mul_le_mul (hτ.2.trans (min_le_right _ _)) hb
          (norm_nonneg _) (by linarith)
      _ < r := by linarith
  refine ⟨μ, hμs, hμpos, ?_, ?_, τ₀, hτ₀, (min_le_left _ _).trans_lt (by norm_num), g, hgerm,
    sign_mul_turn3 hL hμs hμpos rfl hF.1 hFi hτ₀ ((min_le_left _ _).trans_lt (by norm_num))
      ?_ fun y hy => hgerm τ₀ ⟨hτ₀.le, le_rfl⟩ y hy⟩
  · exact hx₀U.2.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · have hd := hδT (hLA hy₀T) ?_
    · rwa [hzero, dist_zero_right] at hd
    rw [dist_eq_norm, show y₀ - L 0 = x₀ 0 • (L 1 - L 0) + x₀ 1 • (L 2 - L 0) by
      rw [show y₀ = par x₀ from hwt x₀, hpar]; abel]
    have hn := norm_add_le (x₀ 0 • (L 1 - L 0)) (x₀ 1 • (L 2 - L 0))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hx₀U.1.le,
      Real.norm_of_nonneg hx₀U.2.1.le] at hn
    have hN' : (x₀ 0 + x₀ 1) * N < δ :=
      (lt_div_iff₀ hN).1 (hx₀U.2.2.trans_le (min_le_right _ _))
    nlinarith [norm_nonneg (L 1 - L 0), norm_nonneg (L 2 - L 0), hx₀U.1, hx₀U.2.1]
  · simpa using hgerm 0 ⟨le_rfl, hτ₀.le⟩ y₀ hy₀T

end Turning

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {X : Set E}

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- The initial parts of a triple. -/
theorem image_Iic_triple (u : Fin 3 → E) : (Finset.Iic 0).image u = {u 0} ∧
    (Finset.Iic 1).image u = {u 0, u 1} ∧ (Finset.Iic 2).image u = {u 0, u 1, u 2} := by
  rw [show Finset.Iic (0 : Fin 3) = {0} by decide, show Finset.Iic (1 : Fin 3) = {0, 1} by decide,
    show Finset.Iic (2 : Fin 3) = {0, 1, 2} by decide]
  simp [Finset.image_insert]

/-- The initial parts of a listing form a chain. -/
theorem isFaceChain_prefixes {n : ℕ} {x : Fin (n + 1) → E} (hx : K.IsOrderedFace x) :
    IsFaceChain K (Finset.univ.image fun i => (Finset.Iic i).image x) := by
  refine ⟨Finset.forall_mem_image.2 fun i _ => image_Iic_mem hx i, ?_⟩
  simp only [Finset.forall_mem_image]
  exact fun i _ j _ => (le_total i j).imp
    (fun h => Finset.image_subset_image (Finset.Iic_subset_Iic.2 h))
    fun h => Finset.image_subset_image (Finset.Iic_subset_Iic.2 h)

/-- A point with positive weights at the corners lies in the open triangle. -/
theorem sum_mem_openFace {L : Fin 3 → E} (hL : Function.Injective L) {μ : Fin 3 → ℝ}
    (hμ : μ ∈ _root_.stdSimplex ℝ (Fin 3)) (hpos : ∀ i, 0 < μ i) :
    ∑ i, μ i • L i ∈ openFace ({L 0, L 1, L 2} : Finset E) := by
  classical
  rw [show ({L 0, L 1, L 2} : Finset E) = Finset.univ.image L by
    ext z; simp [Fin.exists_fin_succ, eq_comm]]
  refine ⟨Function.extend L μ 0, ?_, ?_, ?_⟩
  · simpa [hL.extend_apply] using hpos
  · rw [Finset.sum_image hL.injOn]
    simpa [hL.extend_apply] using hμ.2
  · rw [Finset.sum_image hL.injOn]
    simp [hL.extend_apply]

/-- Combinations of combinations that are weighted towards fixed weights. -/
theorem sum_smul_mix {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]
    (ζ : ι → ℝ) {w : ι → ℝ} (hw : ∑ i, w i = 1) (τ : ℝ) (p : ι → W) :
    ∑ i, w i • ∑ j, ((1 - τ) • ζ + τ • (Pi.single i 1 : ι → ℝ)) j • p j =
      ∑ j, ((1 - τ) • ζ + τ • w) j • p j := by
  have h : ∀ i, ∑ j, ((1 - τ) • ζ + τ • (Pi.single i 1 : ι → ℝ)) j • p j =
      (1 - τ) • ∑ j, ζ j • p j + τ • p i := fun i => by
    simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum, Pi.single_apply]
  simp_rw [h, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul]
  simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- Combinations weighted towards fixed weights are independent. -/
theorem det_mix_ne_zero {ζ : Fin 5 → ℝ} (hζ : ∑ j, ζ j = 1) {τ : ℝ} (hτ : τ ≠ 0) :
    (Matrix.of fun i => (1 - τ) • ζ + τ • (Pi.single i 1 : Fin 5 → ℝ)).det ≠ 0 := fun h0 => by
  obtain ⟨b, hb, hbQ⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hj : ∀ j, (1 - τ) * ζ j * ∑ i, b i + τ * b j = 0 := fun j => by
    refine Eq.trans ?_ (congrFun hbQ j)
    simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_add, Finset.sum_add_distrib,
      Pi.single_apply]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  have hs : ∑ i, b i = 0 := by
    have := Finset.sum_eq_zero (s := Finset.univ) fun j _ => hj j
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, hζ] at this
    linarith
  refine hb (funext fun j => ?_)
  simpa [hs, hτ] using hj j

/-- Exchanging two points reverses a signed volume. -/
theorem hasSignedVolume_comp_swap {n : ℕ} {ω : K.Orientation n} {p : Fin (n + 1) → E} {a : ℝ}
    (h : ω.HasSignedVolume p a) {i j : Fin (n + 1)} (hij : i ≠ j) :
    ω.HasSignedVolume (p ∘ Equiv.swap i j) (-1 * a) := by
  have h' := h.combination (Q := (Equiv.swap i j).permMatrix ℝ) fun k => by
    convert single_mem_stdSimplex ℝ (Equiv.swap i j k) using 1
    funext l
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Pi.single_apply, eq_comm]
  convert h' using 1
  · funext k
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  · rw [Matrix.det_permutation, Equiv.Perm.sign_swap hij]
    simp

/-- The sign of a pair of turnings. -/
theorem mul_turns_eq {e Dl Du Tl Tu : ℝ} (he : e = 1 ∨ e = -1) (hl : Dl ≠ 0) (hu : Du ≠ 0)
    (hle : e * (Dl * Du) ≤ 0) (hTl : Real.sign Dl * Tl = 2 * π)
    (hTu : Real.sign Du * Tu = 2 * π) :
    e * Tl * Tu = -(2 * π) ^ 2 ∧ Tu ^ 2 = (2 * π) ^ 2 := by
  have key : ∀ {D T : ℝ}, D ≠ 0 → Real.sign D * T = 2 * π →
      T = Real.sign D * (2 * π) := fun {D T} hD h => by
    rw [← h, ← mul_assoc]
    rcases hD.lt_or_gt with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
  rw [key hl hTl, key hu hTu]
  rcases he with rfl | rfl <;> rcases hl.lt_or_gt with hl | hl <;>
    rcases hu.lt_or_gt with hu | hu <;>
    simp only [Real.sign_of_neg, Real.sign_of_pos, hl, hu] <;>
    refine ⟨?_, by ring⟩ <;> first | (exfalso; nlinarith) | ring

/-- The volume of the staircase of the product of two triangles. -/
theorem standardVolume_staircase (l u : Fin 3 → ℂ) :
    standardVolume (fun i => LineField.sheetCoord.symm
      (l (![0, 1, 2, 2, 2] i), u (![0, 0, 0, 1, 2] i))) =
      Complex.triangleDet (l 0) (l 1) (l 2) * Complex.triangleDet (u 0) (u 1) (u 2) := by
  set p : Fin 5 → Fin 4 → ℝ := fun i => LineField.sheetCoord.symm
    (l (![0, 1, 2, 2, 2] i) - l 0, u (![0, 0, 0, 1, 2] i) - u 0)
  have h := rowsDet_homothety (LineField.sheetCoord.symm (l 0, u 0)) 1 p
  rw [one_pow, one_mul] at h
  rw [show standardVolume = rowsDet from rfl]
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    funext i
    rw [one_smul, ← map_add]
    simp
  · simp [p, rowsDet, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
      LineField.sheetCoord, Complex.triangleDet_eq]
    ring

variable [FiniteDimensional ℝ E] {hc₁ : IsCentreMap (derived K c hc) c₁} {σ : Finset E}

/-- The split of a combination of the centres of a staircase. -/
theorem splitMap_staircase (hσ : σ ∈ K.faces) {lo up : Fin 3 → Finset E}
    (hlo : ∀ k, lo k ∈ (derived K c hc).faces ∧ lo k ∈ lowChains K c σ)
    (hup : ∀ k, up k ∈ (derived K c hc).faces ∧ up k ∈ upChains K c σ) {r : Fin 5 → Finset E}
    {sa sb : Fin 5 → Fin 3} (hr : ∀ i, r i = lo (sa i) ∪ up (sb i))
    (hchain : IsFaceChain (derived K c hc) (Finset.univ.image r)) {l : Fin 5 → ℝ}
    (hl : l ∈ _root_.stdSimplex ℝ (Fin 5)) :
    splitMap σ hc₁ (∑ i, l i • c₁ (r i)) =
      (∑ i, l i • c₁ (lo (sa i)), ∑ i, l i • c₁ (up (sb i))) := by
  refine (vertexMap_sum_smul hc₁ hchain (fun i _ => hl.1 i) hl.2 _).trans ?_
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
  constructor <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
    rw [hc₁.injOn.leftInvOn_invFunOn (hchain.1 _ (Finset.mem_image_of_mem r (Finset.mem_univ i))),
      hr i]
  · rw [lowPart_union hc hσ (hlo _).1 (hlo _).2 (hup _).1 (hup _).2]
  · rw [upPart_union hc hσ (hlo _).1 (hlo _).2 (hup _).1 (hup _).2]

/-- A flag of the complex through a given triangle. -/
theorem exists_listing_through (hK : K.IsCombinatorialManifoldWithBoundary 4) (hσ : σ ∈ K.faces)
    (hσ3 : σ.card = 3) :
    ∃ x : Fin 5 → E, K.IsOrderedFace x ∧ (Finset.Iic 2).image x = σ := by
  classical
  obtain ⟨t, ht, hσt, htc⟩ := exists_topFace (m := 3) hK hσ
  obtain ⟨p, q, r, -, -, -, hpqr⟩ := Finset.card_eq_three.1 hσ3
  obtain ⟨d, e, -, hde⟩ := Finset.card_eq_two.1 (show (t \ σ).card = 2 by
    rw [Finset.card_sdiff_of_subset hσt, htc, hσ3])
  have himg : Finset.univ.image ![p, q, r, d, e] = t := by
    rw [← Finset.union_sdiff_of_subset hσt, hde, hpqr]
    ext z
    simp [Fin.exists_fin_succ, eq_comm]
    tauto
  refine ⟨![p, q, r, d, e], ⟨fun i j h => Finset.injOn_of_card_image_eq
    (by rw [himg, htc]; simp) (Finset.mem_univ i) (Finset.mem_univ j) h, himg.symm ▸ ht⟩, ?_⟩
  rw [show Finset.Iic (2 : Fin 5) = {0, 1, 2} by decide, hpqr]
  simp [Finset.image_insert]

variable {g : (Fin 4 → ℝ) → E} {α β : (Fin 2 → ℝ) → E}

/-- **The sign of a flag in a positive chart.**  Some flag through the centre of the triangle has
points in its triangles inside and around near the middle, round which the squares turn so that
the product of its sign with the turnings is minus the square of a full turn. -/
theorem exists_signed_flag (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 5) (ω : K.Orientation 4) (hσ : σ ∈ K.faces) (hσ3 : σ.card = 3)
    (hchart : IsTriangleChart hc₁ X σ g α β) (hg : ω.IsPositiveCube g) :
    ∃ v : Fin 5 → E, (derived K c hc).IsOrderedFace v ∧ centreColour K c ∘ v = id ∧ v 2 = c σ ∧
      ∃ y₀ ∈ openFace ({c σ, c₁ {c σ, v 1}, c₁ {c σ, v 1, v 0}} : Finset E),
      ∃ y₁ ∈ openFace ({c σ, c₁ {c σ, v 3}, c₁ {c σ, v 3, v 4}} : Finset E),
        ‖Function.invFunOn α (plBall 2) y₀‖ < 1 / 2 ∧
        ‖Function.invFunOn β (plBall 2) y₁‖ < 1 / 2 ∧
        ((derivedOrientation hc hdim ω).toFun v : ℝ) *
            turn3 (squareCoord α) y₀ (c σ) (c₁ {c σ, v 1}) (c₁ {c σ, v 1, v 0}) *
            turn3 (squareCoord β) y₁ (c σ) (c₁ {c σ, v 3}) (c₁ {c σ, v 3, v 4}) = -(2 * π) ^ 2 ∧
        turn3 (squareCoord β) y₁ (c σ) (c₁ {c σ, v 3}) (c₁ {c σ, v 3, v 4}) ^ 2 =
          (2 * π) ^ 2 := by
  classical
  obtain ⟨x, hx, hxσ⟩ := exists_listing_through hK hσ hσ3
  set v := flag c x
  have hv : (derived K c hc).IsOrderedFace v := isOrderedFace_flag hx
  have hv2 : v 2 = c σ := congrArg c hxσ
  -- the faces of the staircase
  set ia : Fin 3 → Fin 5 := ![2, 1, 0]
  set ib : Fin 3 → Fin 5 := ![2, 3, 4]
  set sa : Fin 5 → Fin 3 := ![0, 1, 2, 2, 2] with hsa
  set sb : Fin 5 → Fin 3 := ![0, 0, 0, 1, 2] with hsb
  set π' : Equiv.Perm (Fin 5) := Equiv.swap 0 2
  have hsub : ∀ {u : Fin 3 → Fin 5}, Function.Injective u →
      (derived K c hc).IsOrderedFace (v ∘ u) := fun {u} hu =>
    ⟨hv.1.comp hu, (derived K c hc).down_closed hv.2 (by
      rw [← Finset.image_image]
      exact Finset.image_subset_image (Finset.subset_univ _)) (Finset.univ_nonempty.image _)⟩
  have hva := hsub (u := ia) (by decide)
  have hvb := hsub (u := ib) (by decide)
  have hy : (derived K c hc).IsOrderedFace (v ∘ π') := (isOrderedFace_comp_perm v π').2 hv
  set lo : Fin 3 → Finset E := fun k => (Finset.Iic k).image (v ∘ ia)
  set up : Fin 3 → Finset E := fun k => (Finset.Iic k).image (v ∘ ib)
  set r : Fin 5 → Finset E := fun i => (Finset.Iic i).image (v ∘ π')
  have hr : ∀ i, r i = lo (sa i) ∪ up (sb i) := by
    have key : ∀ i, (Finset.Iic i).image π' =
        (Finset.Iic (sa i)).image ia ∪ (Finset.Iic (sb i)).image ib := by decide
    intro i
    simp only [r, lo, up, ← Finset.image_image, ← Finset.image_union, key]
  have hmem : ∀ (u : Fin 3 → Fin 5) (k : Fin 3), u 0 = 2 →
      c σ ∈ (Finset.Iic k).image (v ∘ u) := fun u k hu =>
    Finset.mem_image.2 ⟨0, Finset.mem_Iic.2 (Fin.zero_le k), by rw [Function.comp_apply, hu, hv2]⟩
  have hpre : ∀ (u : Fin 3 → Fin 5) (k : Fin 3) (τ : Finset E), τ ∈ K.faces →
      c τ ∈ (Finset.Iic k).image (v ∘ u) → ∃ l, τ = (Finset.Iic (u l)).image x :=
      fun u k τ hτ h => by
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h
    exact ⟨l, hc.injOn hτ (image_Iic_mem hx _) hl.symm⟩
  have hlo : ∀ k, lo k ∈ (derived K c hc).faces ∧ lo k ∈ lowChains K c σ := fun k =>
    ⟨image_Iic_mem hva k, hmem ia k rfl, fun τ hτ h => by
      obtain ⟨l, rfl⟩ := hpre ia k τ hτ h
      exact hxσ ▸ Finset.image_subset_image (Finset.Iic_subset_Iic.2
        ((by decide : ∀ l, ia l ≤ 2) l))⟩
  have hup : ∀ k, up k ∈ (derived K c hc).faces ∧ up k ∈ upChains K c σ := fun k =>
    ⟨image_Iic_mem hvb k, hmem ib k rfl, fun τ hτ h => by
      obtain ⟨l, rfl⟩ := hpre ib k τ hτ h
      exact hxσ ▸ Finset.image_subset_image (Finset.Iic_subset_Iic.2
        ((by decide : ∀ l, 2 ≤ ib l) l))⟩
  set L := flag c₁ (v ∘ ia) with hLdef
  set U := flag c₁ (v ∘ ib) with hUdef
  have hLf : (derived (derived K c hc) c₁ hc₁).IsOrderedFace L := isOrderedFace_flag hva
  have hUf : (derived (derived K c hc) c₁ hc₁).IsOrderedFace U := isOrderedFace_flag hvb
  have hcs : c₁ {c σ} = c σ := hc₁.apply_singleton (singleton_mem_derived.2 ⟨σ, hσ, rfl⟩)
  obtain ⟨hL0, hL1, hL2⟩ : L 0 = c σ ∧ L 1 = c₁ {c σ, v 1} ∧ L 2 = c₁ {c σ, v 1, v 0} := by
    obtain ⟨e0, e1, e2⟩ := image_Iic_triple (v ∘ ia)
    simp [hLdef, flag, e0, e1, e2, ia, hv2, hcs]
  obtain ⟨hU0, hU1, hU2⟩ : U 0 = c σ ∧ U 1 = c₁ {c σ, v 3} ∧ U 2 = c₁ {c σ, v 3, v 4} := by
    obtain ⟨e0, e1, e2⟩ := image_Iic_triple (v ∘ ib)
    simp [hUdef, flag, e0, e1, e2, ib, hv2, hcs]
  have hLA : convexHull ℝ (range L) ⊆ chainSet (derived K c hc) c₁ (lowChains K c σ) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := exists_weights hz
    exact sum_smul_mem_chainSet (isFaceChain_prefixes hva) (fun k _ => (hlo k).2)
      (fun k _ => hw.1 k) hw.2
  have hUA : convexHull ℝ (range U) ⊆ chainSet (derived K c hc) c₁ (upChains K c σ) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := exists_weights hz
    exact sum_smul_mem_chainSet (isFaceChain_prefixes hvb) (fun k _ => (hup k).2)
      (fun k _ => hw.1 k) hw.2
  -- the two points
  obtain ⟨μ, hμ, hμpos, -, hμn, τl, hτl, hτl1, al, hal, hDl, hTl⟩ :=
    exists_turn_point hchart.bijOn_low (affineIndependent_of_isOrderedFace' hLf) hLA
      (hchart.low_zero.trans hL0.symm) one_pos
  obtain ⟨ν, hν, hνpos, hνμ, hνn, τu, hτu, -, au, hau, hDu, hTu⟩ :=
    exists_turn_point hchart.bijOn_up (affineIndependent_of_isOrderedFace' hUf) hUA
      (hchart.up_zero.trans hU0.symm) (hμpos 2)
  have hmemL := sum_mem_openFace hLf.1 hμ hμpos
  have hmemU := sum_mem_openFace hUf.1 hν hνpos
  rw [hL0, hL1, hL2] at hmemL
  rw [hU0, hU1, hU2] at hmemU
  refine ⟨v, hv, funext fun i => centreColour_flag hc hx i, hv2, _, hmemL, _, hmemU, hμn, hνn, ?_⟩
  set Dl := Complex.triangleDet (al (L 0)) (al (L 1)) (al (L 2))
  set Du := Complex.triangleDet (au (U 0)) (au (U 1)) (au (U 2))
  rw [hL0, hL1, hL2] at hTl
  rw [hU0, hU1, hU2] at hTu
  set y₀ := ∑ i, μ i • L i with hy₀
  set y₁ := ∑ i, ν i • U i with hy₁
  -- weights over the pair of points
  set ζ : Fin 5 → ℝ := ![μ 0, μ 1, μ 2 - ν 1 - ν 2, ν 1, ν 2] with hζdef
  have hμ1 : μ 0 + μ 1 + μ 2 = 1 := by simpa [Fin.sum_univ_three] using hμ.2
  have hν1 : ν 0 + ν 1 + ν 2 = 1 := by simpa [Fin.sum_univ_three] using hν.2
  have hζ : ζ ∈ _root_.stdSimplex ℝ (Fin 5) := by
    refine ⟨fun i => ?_, by simp [hζdef, Fin.sum_univ_five]; linarith⟩
    fin_cases i <;> simp [hζdef] <;> linarith [hμ.1 0, hμ.1 1, hν.1 1, hν.1 2]
  have hζL : ∑ i, ζ i • L (sa i) = y₀ := by
    simp [hζdef, hsa, hy₀, Fin.sum_univ_five, Fin.sum_univ_three]
    module
  have hζU : ∑ i, ζ i • U (sb i) = y₁ := by
    simp [hζdef, hsb, hy₁, Fin.sum_univ_five, Fin.sum_univ_three]
    rw [show ν 0 = 1 - ν 1 - ν 2 by linarith, show μ 0 = 1 - μ 1 - μ 2 by linarith]
    module
  set τ := min τl τu
  have hτ : 0 < τ := lt_min hτl hτu
  have hτ1 : τ < 1 := (min_le_left _ _).trans_lt hτl1
  let Z : (Fin 5 → ℝ) → Fin 5 → ℝ := fun w => (1 - τ) • ζ + τ • w
  have hZ : ∀ w ∈ _root_.stdSimplex ℝ (Fin 5), Z w ∈ _root_.stdSimplex ℝ (Fin 5) := fun w hw =>
    (convex_stdSimplex ℝ _) hζ hw (by linarith) hτ.le (by ring)
  have hZsum : ∀ {W : Type _} [AddCommGroup W] [Module ℝ W] (w : Fin 5 → ℝ) (p : Fin 5 → W),
      ∑ i, Z w i • p i = (1 - τ) • (∑ i, ζ i • p i) + τ • ∑ i, w i • p i := by
    intro W _ _ w p
    simp [Z, Finset.smul_sum, ← Finset.sum_add_distrib, add_smul, mul_smul]
  -- the points of the cube
  set p0 : Fin 5 → Fin 4 → ℝ := fun i =>
    LineField.sheetCoord.symm (al (L (sa i)), au (U (sb i)))
  have hgp : ∀ w ∈ _root_.stdSimplex ℝ (Fin 5),
      ∑ i, Z w i • p0 i ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧
        g (∑ i, Z w i • p0 i) = ∑ i, Z w i • c₁ (r i) := by
    intro w hw
    have hab : ∀ {W : Type _} [AddCommGroup W] [Module ℝ W] (f : E →ᵃ[ℝ] W) (p : Fin 5 → E),
        ∑ i, Z w i • f (p i) = f (∑ i, Z w i • p i) := by
      intro W _ _ f p
      rw [← Finset.affineCombination_eq_linear_combination _ _ _ (hZ w hw).2,
        ← Finset.affineCombination_eq_linear_combination _ _ _ (hZ w hw).2,
        Finset.map_affineCombination _ _ _ (hZ w hw).2]
      rfl
    set P := ∑ i, Z w i • L (sa i) with hPdef
    set P' := ∑ i, Z w i • U (sb i) with hP'def
    have hP : squareCoord α P = al P ∧ P ∈ convexHull ℝ (range L) := by
      rw [hPdef, hZsum, hζL]
      have hm := combination_mem (convex_convexHull ℝ (range L))
        (fun i => subset_convexHull ℝ _ (mem_range_self (sa i))) hw
      exact ⟨hal τ ⟨hτ.le, min_le_left _ _⟩ _ hm, (convex_convexHull ℝ _) (combination_mem
        (convex_convexHull ℝ _) (fun i => subset_convexHull ℝ _ (mem_range_self i)) hμ) hm
        (by linarith) hτ.le (by ring)⟩
    have hP' : squareCoord β P' = au P' ∧ P' ∈ convexHull ℝ (range U) := by
      rw [hP'def, hZsum, hζU]
      have hm := combination_mem (convex_convexHull ℝ (range U))
        (fun i => subset_convexHull ℝ _ (mem_range_self (sb i))) hw
      exact ⟨hau τ ⟨hτ.le, min_le_right _ _⟩ _ hm, (convex_convexHull ℝ _) (combination_mem
        (convex_convexHull ℝ _) (fun i => subset_convexHull ℝ _ (mem_range_self i)) hν) hm
        (by linarith) hτ.le (by ring)⟩
    have hb := hchart.bijOn_low.bijOn.surjOn (hLA hP.2)
    have hb' := hchart.bijOn_up.bijOn.surjOn (hUA hP'.2)
    obtain ⟨q, hq, hqe⟩ := isPiecewiseAffineBijOn_coordPair.bijOn.surjOn
      (mk_mem_prod (Function.invFunOn_mem hb) (Function.invFunOn_mem hb'))
    obtain ⟨hq1, hq2⟩ := Prod.mk.injEq .. ▸ hqe
    have hsheet : LineField.sheetCoord q = LineField.sheetCoord (∑ i, Z w i • p0 i) := by
      rw [map_sum]
      simp only [map_smul, p0, LinearEquiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        simp only [Prod.smul_fst]
        rw [hab al, ← hPdef, ← hP.1]
        exact (toComplex.symm_apply_eq.1 hq1)
      · rw [Prod.snd_sum]
        simp only [Prod.smul_snd]
        rw [hab au, ← hP'def, ← hP'.1]
        exact (toComplex.symm_apply_eq.1 hq2)
    rw [← LineField.sheetCoord.injective hsheet]
    refine ⟨hq, (isPiecewiseAffineBijOn_splitMap_dualCell hσ hK.1 hc₁).bijOn.injOn
      (hchart.bijOn.bijOn.mapsTo hq) ?_ ?_⟩
    · rw [dualCell_eq_chainSet]
      refine sum_smul_mem_chainSet (isFaceChain_prefixes hy)
        (fun i _ => Finset.singleton_subset_iff.2 ?_) (fun i _ => (hZ w hw).1 i) (hZ w hw).2
      show c σ ∈ r i
      rw [hr i]
      exact Finset.mem_union_left _ (hlo _).2.1
    · rw [splitMap_staircase hσ hlo hup hr (isFaceChain_prefixes hy) (hZ w hw), hchart.split q hq,
        hq1, hq2, Function.invFunOn_eq hb, Function.invFunOn_eq hb']
      rfl
  -- the volumes
  set Q : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i => Z (Pi.single i 1)
  have hQ : ∀ i, Q i ∈ _root_.stdSimplex ℝ (Fin 5) := fun i => hZ _ (single_mem_stdSimplex ℝ i)
  have hQdet : Q.det ≠ 0 := det_mix_ne_zero hζ.2 hτ.ne'
  have hvx : ω.HasSignedVolume x (ω.toFun x) :=
    ⟨x, 1, hx, fun i j => by rw [Matrix.one_apply]; split_ifs <;> norm_num,
      fun i => by simp [Matrix.one_apply], fun i => by simp [Matrix.one_apply], by simp⟩
  obtain ⟨d, hd, hvol⟩ := exists_hasSignedVolume_flag hc hx hvx
  have hperm : ω.HasSignedVolume (v ∘ π') (-1 * (d * ω.toFun x)) :=
    hasSignedVolume_comp_swap hvol (by decide)
  obtain ⟨d', hd', hvol'⟩ := exists_hasSignedVolume_flag hc₁ hy hperm
  have hp := fun i => hgp _ (single_mem_stdSimplex ℝ i)
  have hpos := hg.2.2 (fun i => ∑ j, Q i j • p0 j)
    (Q.det * (d' * (-1 * (d * ω.toFun x)))) (fun i => (hp i).1)
    (fun w hw => by
      refine (congrArg g (sum_smul_mix ζ hw.2 τ p0)).trans ((hgp w hw).2.trans ?_)
      rw [← sum_smul_mix ζ hw.2 τ]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (hp i).2.symm)
    (by
      convert hvol'.combination hQ using 1
      exact funext fun i => (hp i).2)
  rw [show standardVolume = rowsDet from rfl,
    rowsDet_combination p0 _ Q (fun i => (hQ i).2) fun _ => rfl,
    show rowsDet p0 = Dl * Du from standardVolume_staircase (fun k => al (L k)) fun k => au (U k)]
    at hpos
  have hle : (ω.toFun x : ℝ) * (Dl * Du) ≤ 0 := by
    have hpp : 0 < Q.det ^ 2 * d * d' := by positivity
    nlinarith
  rw [show (derivedOrientation hc hdim ω).toFun v = ω.toFun x from
    derivedOrientation_flag hc hdim ω hx]
  exact mul_turns_eq (by exact_mod_cast ω.toFun_eq_one_or x hx) hDl hDu hle hTl hTu

end ShadowSignature
