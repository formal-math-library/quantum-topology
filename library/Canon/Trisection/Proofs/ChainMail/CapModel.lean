/-
The coordinates in a box at the barycentre of a triangle.
-/
import Canon.Trisection.Proofs.ChainMail.CapGauge
import Canon.Trisection.Proofs.ChainMail.CapRoot
import Canon.Trisection.Proofs.ChainMail.StarModel
import Canon.Trisection.Proofs.ChainMail.TriangleChart

/-!
# The coordinates in a box at the barycentre of a triangle

In the linear coordinates at a triangle the model of the coordinates depends on the second plane
only by the vector in the plane of the triangle, and a size of the coordinates off the triangle
is positive in the first plane.  A change of small Lipschitz constant is a small shift of the box.

## Main results

* `HandleCalculus.ChainMail.IsTriangleChart.apply_split`, `exists_size_bounds`;
* `HandleCalculus.ChainMail.IsTriangleChart.functions_eq`;
* `HandleCalculus.ChainMail.isSmallShift_of_lipschitz`.
-/

open Set Metric Function Topology AbstractSimplicialComplex
open Canon.CraneYetter (height triangleVector)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.ChainMail

/-- The model of four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The vector in the plane is additive and homogeneous. -/
theorem triangleVector_add_smul {ι : Type*} (p : Fin 3 → ι) (x d : ι → ℝ) (t : ℝ) :
    triangleVector p (x + t • d) = triangleVector p x + t • triangleVector p d := by
  simp only [triangleVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ext_iff,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im]
  constructor <;> ring

/-- The vector in the plane is Lipschitz. -/
theorem norm_triangleVector_sub_le {ι : Type*} [Fintype ι] (p : Fin 3 → ι) (x y : ι → ℝ) :
    ‖triangleVector p x - triangleVector p y‖ ≤ 4 * ‖x - y‖ := by
  have h := fun i => abs_le.1 ((Real.norm_eq_abs ((x - y) (p i))).symm.trans_le
    (norm_le_pi_norm _ (p i)))
  simp only [Pi.sub_apply] at h
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hre : |(triangleVector p x - triangleVector p y).re| ≤ 2 * ‖x - y‖ := by
    simp only [triangleVector, Complex.sub_re]
    exact abs_le.2 ⟨by linarith [h 0, h 1, h 2], by linarith [h 0, h 1, h 2]⟩
  have him : |(triangleVector p x - triangleVector p y).im| ≤ 2 * ‖x - y‖ := by
    simp only [triangleVector, Complex.sub_im]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √3 / 2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
      (abs_le.2 ⟨by linarith [h 1, h 2], by linarith [h 1, h 2]⟩)
  linarith

/-- Coordinates of a given size off the triangle and a short vector are near its barycentre. -/
theorem norm_sub_le_of_outsideSize {ι : Type*} [Fintype ι] {p : Fin 3 → ι} (hp : Injective p)
    {x a : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) (ha : ∀ i, a (p i) = 1 / 3)
    (ha' : ∀ v, v ∉ range p → a v = 0) {s L : ℝ} (h1 : outsideSize p x = s)
    (h2 : ‖triangleVector p x‖ ≤ L) : ‖x - a‖ ≤ 3 * (s + L) := by
  classical
  have : Nonempty ι := ⟨p 0⟩
  have hre := abs_le.1 ((Complex.abs_re_le_norm (triangleVector p x)).trans h2)
  have him := (Complex.abs_im_le_norm (triangleVector p x)).trans h2
  simp only [triangleVector] at hre him
  have hs3 : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have hd : |x (p 1) - x (p 2)| ≤ 2 * L := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ √3 / 2)] at him
    have := mul_le_mul_of_nonneg_right hs3 (abs_nonneg (x (p 1) - x (p 2)))
    linarith
  rw [abs_le] at hd
  have hsum := sum_outsidePart hp x
  rw [hx.2] at hsum
  have hpos : ∀ v, 0 ≤ outsidePart p x v := fun v => by
    unfold outsidePart
    split_ifs
    exacts [le_rfl, hx.1 v]
  have h0 : 0 ≤ ∑ v, outsidePart p x v := Finset.sum_nonneg fun v _ => hpos v
  have hs : 0 ≤ s ∧ ∑ v, outsidePart p x v ≤ 3 * s := by
    have hr := ranked_zero_spec (outsidePart p x)
    have := (hpos (p 0)).trans (hr.1 (p 0))
    rw [outsideSize] at h1
    constructor <;> linarith
  have hL : 0 ≤ L := (norm_nonneg _).trans h2
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun v => abs_le.2 ?_
  rw [Pi.sub_apply]
  by_cases hv : v ∈ range p
  · obtain ⟨i, rfl⟩ := hv
    rw [ha]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      constructor <;> linarith
  · have := (le_outsideSize (fun u _ => hx.1 u) hv).1
    rw [ha' v hv]
    constructor <;> linarith [hx.1 v]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {T : TriangulationB M}
  {W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ)}
  {p : Fin 3 → Fin T.numVertices} {q : M} {ψ : (ℂ × ℂ) ≃L[ℝ] E4}
  {Λ : E4 → Fin T.numVertices → ℝ}

/-- There are at least four vertices. -/
theorem IsStarModel.four_le_card (hΛ : IsStarModel W q Λ) :
    4 ≤ Fintype.card (Fin T.numVertices) := by
  obtain ⟨j, hj, -⟩ := hΛ.exists_top 0
  have := Finset.card_le_univ j
  rw [hj.2] at this
  omega

/-- The model vanishes at zero. -/
theorem IsStarModel.map_zero (hΛ : IsStarModel W q Λ) : Λ 0 = 0 := by
  have := hΛ.map_smul le_rfl (0 : E4)
  simpa using this

/-- **The model in the two planes**: the second adds its vector in the plane of the triangle. -/
theorem IsTriangleChart.apply_split (hW : IsVelocity T W) (hχ : IsTriangleChart T W p q ψ)
    (hΛ : IsStarModel W q Λ) (v w : ℂ) :
    (∀ i, i ∉ range p → Λ (ψ (v, w)) i = Λ (ψ (v, 0)) i) ∧
      triangleVector p (Λ (ψ (v, w))) = triangleVector p (Λ (ψ (v, 0))) + w := by
  obtain ⟨j₀, hj₀, hq₀, -⟩ := hΛ.exists_top 0
  set d := W j₀ q (ψ (0, w))
  obtain ⟨hd, hdw⟩ := hχ.velocity w j₀ hj₀ hq₀
  have hzero : ∀ i, coord T q i = 0 → i ∉ range p := by
    rintro i h0 ⟨k, rfl⟩
    rw [hχ.coord_apply] at h0
    norm_num at h0
  have hall : ∀ j, IsTop T j → coord T q ∈ closedFace j → W j q (ψ (0, w)) = d := fun j hj hy => by
    obtain ⟨h1, h2⟩ := hχ.velocity w j hj hy
    refine sub_eq_zero.1 (eq_zero_of_triangleVector hχ.injective (fun i hi => ?_) ?_ ?_)
    · simp [h1 i hi, d, hd i hi]
    · simp [Finset.sum_sub_distrib, d, ((hW.bijective q j hj hy).2.1 _).2,
        ((hW.bijective q j₀ hj₀ hq₀).2.1 _).2]
    · rw [show W j q (ψ (0, w)) - d = W j q (ψ (0, w)) + (-1 : ℝ) • d by module,
        triangleVector_add_smul, h2, hdw]
      module
  have he : Λ (ψ (v, w)) = Λ (ψ (v, 0)) + (1 : ℝ) • d := by
    rw [show ((v, w) : ℂ × ℂ) = (v, 0) + (0, w) by simp, map_add, one_smul]
    exact hΛ.map_add_carrier (fun i hi => hd i (hzero i hi))
      ((hW.bijective q j₀ hj₀ hq₀).2.1 _).2 hall _
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [he]
    simp [d, hd i hi]
  · rw [he, triangleVector_add_smul, hdw, one_smul]

/-- **The sizes in the first plane.** The size off the triangle is positive and with the vector in
the plane it is Lipschitz. -/
theorem IsTriangleChart.exists_size_bounds (hW : IsVelocity T W) (hχ : IsTriangleChart T W p q ψ)
    (hΛ : IsStarModel W q Λ) :
    ∃ m > (0 : ℝ), ∃ C : ℝ, (∀ v, m * ‖v‖ ≤ outsideSize p (Λ (ψ (v, 0)))) ∧
      (∀ v v' : ℂ, |outsideSize p (Λ (ψ (v, 0))) - outsideSize p (Λ (ψ (v', 0)))| ≤
        C * ‖v - v'‖) ∧
      ∀ v v' : ℂ, ‖triangleVector p (Λ (ψ (v, 0))) - triangleVector p (Λ (ψ (v', 0)))‖ ≤
        C * ‖v - v'‖ := by
  classical
  have : Nonempty (Fin T.numVertices) := ⟨p 0⟩
  set a₀ := coord T q
  obtain ⟨CΛ, hCΛ, hlip⟩ := hΛ.lipschitz
  set n : ℂ → Fin T.numVertices → ℝ := fun v => Λ (ψ (v, 0))
  set Cn := CΛ * ‖(ψ : ℂ × ℂ →L[ℝ] E4)‖
  have hn : ∀ v v', ‖n v - n v'‖ ≤ Cn * ‖v - v'‖ := fun v v' => by
    refine (hlip _ _).trans ?_
    rw [← map_sub, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((ψ : ℂ × ℂ →L[ℝ] E4).le_opNorm _).trans ?_) hCΛ.le
    simp [Prod.norm_def]
  set N : ℝ := (Fintype.card (Fin T.numVertices) : ℝ) + 5
  have hC : ∀ v v', |outsideSize p (n v) - outsideSize p (n v')| ≤ N * Cn * ‖v - v'‖ :=
    fun v v' => by
      rw [mul_assoc]
      exact (abs_outsideSize_sub_le _ _).trans (mul_le_mul (by simp [N]) (hn v v')
        (norm_nonneg _) (by positivity))
  have hnonneg : ∀ v, ∀ i, i ∉ range p → 0 ≤ n v i := fun v i hi => by
    obtain ⟨j, -, -, -, hcone⟩ := hΛ.exists_top (ψ (v, 0))
    exact hcone.nonneg i (hχ.coord_eq_zero i hi)
  have hpos : ∀ v : ℂ, v ≠ 0 → 0 < outsideSize p (n v) := fun v hv => by
    by_contra hle
    obtain ⟨j, hj, hy, -, hcone⟩ := hΛ.exists_top (ψ (v, 0))
    have hz : ∀ i, i ∉ range p → n v i = 0 := fun i hi =>
      le_antisymm ((le_outsideSize (hnonneg v) hi).1.trans (not_lt.1 hle)) (hnonneg v i hi)
    set w := triangleVector p (n v)
    have he : Λ (ψ (0, w)) = n v := by
      obtain ⟨h1, h2⟩ := hχ.apply_split hW hΛ 0 w
      have h00 : Λ (ψ ((0 : ℂ), (0 : ℂ))) = 0 := by
        rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, _root_.map_zero, hΛ.map_zero]
      rw [h00] at h1 h2
      have hsum : ∀ u, ∑ i, Λ u i = 0 := fun u => by
        obtain ⟨k, -, -, -, hc⟩ := hΛ.exists_top u
        exact hc.sum_eq
      have h0 : ∀ i, i ∉ range p → Λ (ψ (0, w)) i = 0 := fun i hi => by
        rw [h1 i hi]
        rfl
      refine sub_eq_zero.1 (eq_zero_of_triangleVector hχ.injective (fun i hi => ?_) ?_ ?_)
      · simp [h0 i hi, hz i hi]
      · simp [Finset.sum_sub_distrib, n, hsum]
      · rw [show Λ (ψ (0, w)) - n v = Λ (ψ (0, w)) + (-1 : ℝ) • n v by module,
          triangleVector_add_smul, h2]
        simp [triangleVector, Complex.ext_iff, w]
    exact hv (congrArg Prod.fst (ψ.injective (hΛ.injective he.symm)))
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (LipschitzWith.of_dist_le' (K := N * Cn) fun v w => by
      rw [Real.dist_eq, dist_eq_norm]; exact hC v w).continuous.continuousOn
  refine ⟨outsideSize p (n u), hpos u (ne_of_mem_sphere hu one_ne_zero), N * Cn, fun v => ?_, hC,
    fun v v' => ?_⟩
  · rcases eq_or_ne v 0 with rfl | hv
    · simp only [norm_zero, mul_zero, show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl,
        map_zero, hΛ.map_zero]
      have := outsideSize_smul (p := p) (le_refl (0 : ℝ)) (0 : Fin T.numVertices → ℝ)
      simp only [zero_smul, zero_mul] at this
      exact this.ge
    · have hn0 : 0 < ‖v‖ := norm_pos_iff.2 hv
      have h := hmin (mem_sphere_zero_iff_norm.2 (show ‖‖v‖⁻¹ • v‖ = 1 by simp [hn0.ne']))
      have he : n (‖v‖⁻¹ • v) = ‖v‖⁻¹ • n v := by
        show Λ (ψ (‖v‖⁻¹ • v, 0)) = _
        rw [← hΛ.map_smul (by positivity), ← map_smul, Prod.smul_mk, smul_zero]
      simp only [mem_ofPred_eq, he, outsideSize_smul (inv_nonneg.2 hn0.le)] at h
      rwa [le_inv_mul_iff₀ hn0, mul_comm] at h
  · refine (norm_triangleVector_sub_le p _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul ?_ (hn v v') (norm_nonneg _) (by positivity)
    simp only [N]
    linarith [(Fintype.card (Fin T.numVertices)).cast_nonneg (α := ℝ)]

/-- **The functions in the box.** -/
theorem IsTriangleChart.functions_eq (hW : IsVelocity T W) (hχ : IsTriangleChart T W p q ψ)
    (hΛ : IsStarModel W q Λ) {y : M} {s : ℝ} (hs : 0 ≤ s) {z : ℂ × ℂ}
    (hy : coord T y = coord T q + s • Λ (ψ z))
    (hlead : ∀ i, ∀ v, v ∉ range p → coord T y v < coord T y (p i)) :
    topMean (coord T y) = 1 / 3 - s * outsideSize p (Λ (ψ (z.1, 0))) ∧
      height (coord T y) = s * triangleGauge (triangleVector p (Λ (ψ (z.1, 0))) + z.2) ∧
      triangleVector p (coord T y) = s • (triangleVector p (Λ (ψ (z.1, 0))) + z.2) := by
  have : Nonempty (Fin T.numVertices) := ⟨p 0⟩
  obtain ⟨h1, h2⟩ := hχ.apply_split hW hΛ z.1 z.2
  have hv : triangleVector p (coord T y) =
      s • (triangleVector p (Λ (ψ (z.1, 0))) + z.2) := by
    rw [hy, triangleVector_add_smul, ← h2,
      show triangleVector p (coord T q) = 0 from
        Canon.CraneYetter.triangleVector_eq_zero_iff.2 (by simp [hχ.coord_apply]), zero_add]
  refine ⟨?_, ?_, hv⟩
  · rw [topMean_eq_sub_outsideSize hχ.injective hΛ.four_le_card hlead (coord_mem_stdSimplex T y),
      outsideSize_congr (y := s • Λ (ψ (z.1, 0))) fun v hvp => by
        rw [hy, Pi.add_apply, Pi.smul_apply, hχ.coord_eq_zero v hvp, zero_add, Pi.smul_apply,
          h1 v hvp], outsideSize_smul hs]
  · rw [height_eq_triangleGauge hχ.injective hΛ.four_le_card hlead, hv, triangleGauge_smul _ _ hs]

/-- A smaller shift is small. -/
theorem IsSmallShift.mono {lo ε ε' : ℝ} {f : Circle → ℝ → ℂ → ℂ × ℂ} (h : IsSmallShift lo ε f)
    (hε : ε ≤ ε') : IsSmallShift lo ε' f :=
  ⟨h.continuousOn, fun θ ρ hρ q hq => (h.norm_le θ ρ hρ q hq).trans hε,
    fun θ ρ hρ ρ' hρ' q q' hq hq' => (h.lipschitz θ ρ hρ ρ' hρ' q q' hq hq').trans
      (mul_le_mul_of_nonneg_right hε (by positivity))⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- A change of small Lipschitz constant in the box of a small scale is a small shift. -/
theorem isSmallShift_of_lipschitz {f₀ : E4 → E4} {u₀ : E4} {r η α b s lo ε : ℝ} (hα : 0 ≤ α)
    (hb : 0 ≤ b) (hlo : 0 < lo) (hs : 0 < s) (hη : 0 ≤ η) (h0 : f₀ u₀ = 0)
    (hf : ∀ u ∈ closedBall u₀ r, ∀ u' ∈ closedBall u₀ r, ‖f₀ u - f₀ u'‖ ≤ η * ‖u - u'‖)
    (hr : ‖(ψ : ℂ × ℂ →L[ℝ] E4)‖ * (s * (α + b / lo)) ≤ r)
    (hε : ‖(ψ.symm : E4 →L[ℝ] ℂ × ℂ)‖ * η * ‖(ψ : ℂ × ℂ →L[ℝ] E4)‖ * (α + b / lo) ≤ ε) :
    IsSmallShift lo ε fun θ ρ x =>
      s⁻¹ • ψ.symm (f₀ (u₀ + ψ (s • ((α * ρ) • (θ : ℂ), (b / ρ) • x)))) := by
  set z : Circle → ℝ → ℂ → ℂ × ℂ := fun θ ρ x => ((α * ρ) • (θ : ℂ), (b / ρ) • x)
  set A := α + b / lo
  have hA : 0 ≤ A := by positivity
  have hz : ∀ θ, ∀ ρ ∈ Icc lo 1, ∀ x : ℂ, ‖x‖ ≤ lo → ‖z θ ρ x‖ ≤ A := fun θ ρ hρ x hx => by
    have hρ0 : 0 < ρ := hlo.trans_le hρ.1
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by positivity)]
      have : 0 ≤ b / lo := by positivity
      linarith [mul_le_of_le_one_right hα hρ.2]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc b / ρ * ‖x‖ ≤ b / lo * 1 := mul_le_mul (by gcongr; exact hρ.1)
            (hx.trans (hρ.1.trans hρ.2)) (norm_nonneg _) (by positivity)
        _ ≤ A := by simp only [A]; linarith
  have hball : ∀ θ, ∀ ρ ∈ Icc lo 1, ∀ x : ℂ, ‖x‖ ≤ lo → u₀ + ψ (s • z θ ρ x) ∈ closedBall u₀ r :=
    fun θ ρ hρ x hx => by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      refine (((ψ : ℂ × ℂ →L[ℝ] E4).le_opNorm _).trans ?_).trans hr
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hz θ ρ hρ x hx) hs.le)
        (norm_nonneg _)
  have key : ∀ z z' : ℂ × ℂ, u₀ + ψ (s • z) ∈ closedBall u₀ r →
      u₀ + ψ (s • z') ∈ closedBall u₀ r → ∀ L, 0 ≤ L → ‖z - z'‖ ≤ A * L →
      ‖s⁻¹ • ψ.symm (f₀ (u₀ + ψ (s • z))) - s⁻¹ • ψ.symm (f₀ (u₀ + ψ (s • z')))‖ ≤ ε * L := by
    intro z z' hz hz' L hL0 hL
    have h1 : ‖f₀ (u₀ + ψ (s • z)) - f₀ (u₀ + ψ (s • z'))‖ ≤
        η * (‖(ψ : ℂ × ℂ →L[ℝ] E4)‖ * (s * (A * L))) := by
      refine (hf _ hz _ hz').trans (mul_le_mul_of_nonneg_left ?_ hη)
      rw [add_sub_add_left_eq_sub, ← map_sub, ← smul_sub]
      refine ((ψ : ℂ × ℂ →L[ℝ] E4).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left hL hs.le
    rw [← smul_sub, ← map_sub, norm_smul, norm_inv, Real.norm_of_nonneg hs.le,
      inv_mul_le_iff₀ hs]
    refine (((ψ.symm : E4 →L[ℝ] ℂ × ℂ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))).trans ?_
    calc _ = ‖(ψ.symm : E4 →L[ℝ] ℂ × ℂ)‖ * η * ‖(ψ : ℂ × ℂ →L[ℝ] E4)‖ * A * (s * L) := by ring
      _ ≤ ε * (s * L) := mul_le_mul_of_nonneg_right hε (by positivity)
      _ = s * (ε * L) := by ring
  refine ⟨?_, fun θ ρ hρ x hx => ?_, fun θ ρ hρ ρ' hρ' x x' hx hx' =>
    key _ _ (hball θ ρ hρ x hx) (hball θ ρ' hρ' x' hx') _ (by positivity) ?_⟩
  · have hf₀ : ContinuousOn f₀ (closedBall u₀ r) := (LipschitzOnWith.of_dist_le' (K := η)
      fun u hu u' hu' => by rw [dist_eq_norm, dist_eq_norm]; exact hf u hu u' hu').continuousOn
    set S : Set ((Circle × ℂ) × ℝ) := {x | ‖x.2‖ ≤ lo} ×ˢ Icc lo 1
    have hzc : ContinuousOn (fun w : (Circle × ℂ) × ℝ => z w.1.1 w.2 w.1.2) S :=
      ContinuousOn.prodMk (by fun_prop) ((continuousOn_const.div continuousOn_snd
        fun w hw => (hlo.trans_le hw.2.1).ne').smul (by fun_prop))
    have hpt : ContinuousOn (fun w : (Circle × ℂ) × ℝ => u₀ + ψ (s • z w.1.1 w.2 w.1.2)) S :=
      continuousOn_const.add (ψ.continuous.comp_continuousOn (hzc.const_smul s))
    have hcomp : ContinuousOn
        (fun w : (Circle × ℂ) × ℝ => f₀ (u₀ + ψ (s • z w.1.1 w.2 w.1.2))) S :=
      ContinuousOn.comp (g := f₀) hf₀ hpt fun w hw => hball w.1.1 w.2 hw.2 w.1.2 hw.1
    exact (ψ.symm.continuous.comp_continuousOn hcomp).const_smul s⁻¹
  · have h := key (z θ ρ x) 0 (hball θ ρ hρ x hx)
      (by simpa using le_trans (by positivity) hr) 1 zero_le_one (by simpa using hz θ ρ hρ x hx)
    rw [smul_zero, _root_.map_zero, add_zero, h0, _root_.map_zero, smul_zero, sub_zero,
      mul_one] at h
    exact h
  · have hρ0 : 0 < ρ := hlo.trans_le hρ.1
    have hρ0' : 0 < ρ' := hlo.trans_le hρ'.1
    have hb' : 0 ≤ b / lo := by positivity
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · rw [Prod.fst_sub, ← sub_smul, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        ← mul_sub, abs_mul, abs_of_nonneg hα]
      refine mul_le_mul (by simp only [A]; linarith) ?_ (abs_nonneg _) hA
      linarith [norm_nonneg (x - x')]
    · rw [Prod.snd_sub, show (b / ρ) • x - (b / ρ') • x' =
        (b / ρ) • (x - x') + (b / ρ - b / ρ') • x' by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      have h1 : b / ρ * ‖x - x'‖ ≤ b / lo * ‖x - x'‖ := by gcongr; exact hρ.1
      have h2 : |b / ρ - b / ρ'| * ‖x'‖ ≤ b / lo * |ρ - ρ'| := by
        rw [show b / ρ - b / ρ' = b * (ρ' - ρ) / (ρ * ρ') by field_simp, abs_div, abs_mul,
          abs_of_nonneg hb, abs_sub_comm, abs_of_pos (mul_pos hρ0 hρ0')]
        calc b * |ρ - ρ'| / (ρ * ρ') * ‖x'‖ ≤ b * |ρ - ρ'| / (lo * lo) * lo :=
              mul_le_mul (by gcongr <;> [exact hρ.1; exact hρ'.1]) hx' (norm_nonneg _)
                (by positivity)
          _ = b / lo * |ρ - ρ'| := by field_simp
      have h3 : 0 ≤ α * (|ρ - ρ'| + ‖x - x'‖) := by positivity
      simp only [A]
      linarith

end HandleCalculus.ChainMail

end
