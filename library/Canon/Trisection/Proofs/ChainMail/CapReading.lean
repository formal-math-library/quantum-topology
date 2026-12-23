/-
The points of a box at the barycentre of a triangle.
-/
import Canon.Trisection.Proofs.ChainMail.CapModel

/-!
# The points of a box at a triangle

A point on an orbit in a small box has as coordinates those of the barycentre and the scaled
model of the pair less the shift; conversely a point where the triangle leads, the mean falls
short of a third by the scale and the height is bounded comes from such a pair.  The forms of a
simplex on the triangle then tell where the points of a family of orbits lie in it.

## Main definitions

* `HandleCalculus.ChainMail.boxShift`: the shift of the box;
* `HandleCalculus.ChainMail.IsBoxReading`: the reading of the coordinates.

## Main results

* `HandleCalculus.ChainMail.isBoxReading`, `exists_eq_boxPoint`;
* `HandleCalculus.ChainMail.IsBoxReading.exists_sector`.
-/

open Set Metric Filter Function Topology AbstractSimplicialComplex
open Canon.CraneYetter (height triangleVector)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.ChainMail

/-- The model of four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {T : TriangulationB M}
  {W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ)}
  {p : Fin 3 → Fin T.numVertices} {q : M} {ψ : (ℂ × ℂ) ≃L[ℝ] E4}
  {Λ : E4 → Fin T.numVertices → ℝ}

/-- The coordinate of the velocity of a vector of the first plane. -/
def planeForm (W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ)) (q : M)
    (ψ : (ℂ × ℂ) ≃L[ℝ] E4) (j : Finset (Fin T.numVertices)) (i : Fin T.numVertices) :
    ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ((W j q).comp
    ((ψ : ℂ × ℂ →L[ℝ] E4).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)))

/-- Where the two forms of a simplex on the triangle are not negative the model points into it,
with these forms at the two further vertices. -/
theorem IsTriangleChart.model_eq_of_nonneg (hW : IsVelocity T W)
    (hχ : IsTriangleChart T W p q ψ) (hΛ : IsStarModel W q Λ) {j : Finset (Fin T.numVertices)}
    {va vb : Fin T.numVertices} (hj : IsTop T j) (hq : coord T q ∈ closedFace j) (ha : va ∈ j)
    (hb : vb ∈ j) (hap : va ∉ range p) (hbp : vb ∉ range p) (hne : va ≠ vb) (z : ℂ × ℂ)
    (hza : 0 ≤ planeForm W q ψ j va z.1) (hzb : 0 ≤ planeForm W q ψ j vb z.1) :
    (∀ i, i ∉ j → Λ (ψ z) i = 0) ∧ Λ (ψ z) va = planeForm W q ψ j va z.1 ∧
      Λ (ψ z) vb = planeForm W q ψ j vb z.1 := by
  classical
  have hpj : ∀ k, p k ∈ j := fun k => by
    by_contra h
    have := hq.2 (p k) h
    rw [hχ.coord_apply] at this
    norm_num at this
  have hj5 : insert va (insert vb (Finset.univ.image p)) = j := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · simp only [Finset.insert_subset_iff, Finset.image_subset_iff]
      exact ⟨ha, hb, fun k _ => hpj k⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_image_of_injective _ hχ.injective, Finset.card_univ, Fintype.card_fin, hj.2]
      · simpa using hbp
      · simpa using ⟨hne, fun k e => hap ⟨k, e⟩⟩
  obtain ⟨hvj, hsum⟩ := (hW.bijective q j hj hq).2.1 (ψ (z.1, 0))
  have hΛe : Λ (ψ (z.1, 0)) = W j q (ψ (z.1, 0)) := by
    refine hΛ.eq_of_cone j hj hq _ ⟨hvj, hsum, fun i hi => ?_⟩
    by_cases hij : i ∈ j
    · rw [← hj5] at hij
      rcases Finset.mem_insert.1 hij with rfl | hij
      · exact hza
      · rcases Finset.mem_insert.1 hij with rfl | hij
        · exact hzb
        · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hij
          rw [hχ.coord_apply] at hi
          norm_num at hi
    · exact (hvj i hij).ge
  obtain ⟨h1, -⟩ := hχ.apply_split hW hΛ z.1 z.2
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · rw [h1 i (by rintro ⟨k, rfl⟩; exact hi (hpj k)), hΛe, hvj i hi]
  · rw [h1 va hap, hΛe]
    rfl
  · rw [h1 vb hbp, hΛe]
    rfl

/-- The point of an orbit in a box as a point of the chart. -/
theorem triangleBox_smul (q : M) (ψ : (ℂ × ℂ) ≃L[ℝ] E4) (α b s ρ : ℝ) (θ : Circle) (x : ℂ) :
    triangleBox q ψ (α * s) (b * s) (ρ • (θ : ℂ), ρ⁻¹ • x) = (extChartAt (𝓡 4) q).symm
      (extChartAt (𝓡 4) q q + ψ (s • ((α * ρ) • (θ : ℂ), (b / ρ) • x))) := by
  rw [triangleBox, Prod.smul_mk, smul_smul, smul_smul, smul_smul, smul_smul, div_eq_mul_inv,
    show α * s * ρ = s * (α * ρ) by ring, show b * s * ρ⁻¹ = s * (b * ρ⁻¹) by ring]

/-- The shift of the box of the scales `α * s` and `b * s` for a change `f₀` of the chart. -/
def boxShift (ψ : (ℂ × ℂ) ≃L[ℝ] E4) (f₀ : E4 → E4) (u₀ : E4) (α b s : ℝ) (θ : Circle) (ρ : ℝ)
    (x : ℂ) : ℂ × ℂ :=
  s⁻¹ • ψ.symm (f₀ (u₀ + ψ (s • ((α * ρ) • (θ : ℂ), (b / ρ) • x))))

/-- The point at the distance `ρ` on the orbit of `(θ, x)` in the box. -/
def boxPoint (q : M) (ψ : (ℂ × ℂ) ≃L[ℝ] E4) (α b s : ℝ) (θ : Circle) (ρ : ℝ) (x : ℂ) : M :=
  triangleBox q ψ (α * s) (b * s) (ρ • (θ : ℂ), ρ⁻¹ • x)

/-- The shift `f` reads the coordinates in the box, and there the triangle leads. -/
structure IsBoxReading (T : TriangulationB M) (p : Fin 3 → Fin T.numVertices) (q : M)
    (ψ : (ℂ × ℂ) ≃L[ℝ] E4) (Λ : E4 → Fin T.numVertices → ℝ) (α b s lo : ℝ)
    (f : Circle → ℝ → ℂ → ℂ × ℂ) : Prop where
  /-- The coordinates. -/
  coord_eq : ∀ θ, ∀ ρ ∈ Icc lo 1, ∀ x : ℂ, ‖x‖ ≤ lo →
    coord T (boxPoint q ψ α b s θ ρ x) = coord T q + s • Λ (ψ (capReading α b f θ ρ x))
  /-- The triangle leads. -/
  lead : ∀ θ, ∀ ρ ∈ Icc lo 1, ∀ x : ℂ, ‖x‖ ≤ lo → ∀ i, ∀ v, v ∉ range p →
    coord T (boxPoint q ψ α b s θ ρ x) v < coord T (boxPoint q ψ α b s θ ρ x) (p i)

/-- **The reading of a small box.** -/
theorem isBoxReading (hχ : IsTriangleChart T W p q ψ) (hΛ : IsStarModel W q Λ) {f₀ : E4 → E4}
    {r α b s lo CΛ : ℝ}
    (hcoord : ∀ u ∈ closedBall (extChartAt (𝓡 4) q q) r,
      chartCoord T q u = coord T q + Λ (u - extChartAt (𝓡 4) q q - f₀ u))
    (hΛlip : ∀ v w, ‖Λ v - Λ w‖ ≤ CΛ * ‖v - w‖) (hCΛ : 0 ≤ CΛ) (hα : 0 ≤ α) (hb : 0 ≤ b)
    (hlo : 0 < lo) (hs : 0 < s) (hsr : ‖(ψ : ℂ × ℂ →L[ℝ] E4)‖ * (s * (α + b / lo)) ≤ r)
    (hsl : s * (CΛ * (‖(ψ : ℂ × ℂ →L[ℝ] E4)‖ * (α + b / lo + 1))) < 1 / 6)
    (hsh : IsSmallShift lo 1 (boxShift ψ f₀ (extChartAt (𝓡 4) q q) α b s)) :
    IsBoxReading T p q ψ Λ α b s lo (boxShift ψ f₀ (extChartAt (𝓡 4) q q) α b s) := by
  set u₀ := extChartAt (𝓡 4) q q with hu₀
  set f := boxShift ψ f₀ u₀ α b s with hf
  set A := α + b / lo
  have key : ∀ θ, ∀ ρ ∈ Icc lo 1, ∀ x : ℂ, ‖x‖ ≤ lo →
      coord T (boxPoint q ψ α b s θ ρ x) = coord T q + s • Λ (ψ (capReading α b f θ ρ x)) ∧
      ∀ i, |s * Λ (ψ (capReading α b f θ ρ x)) i| < 1 / 6 := by
    intro θ ρ hρ x hx
    set z : ℂ × ℂ := ((α * ρ) • (θ : ℂ), (b / ρ) • x) with hz
    have hzA : ‖z‖ ≤ A := by
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · rw [norm_smul, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (mul_nonneg hα (hlo.le.trans hρ.1))]
        have : 0 ≤ b / lo := by positivity
        linarith [mul_le_of_le_one_right hα hρ.2]
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hb (hlo.le.trans hρ.1))]
        calc b / ρ * ‖x‖ ≤ b / lo * 1 := mul_le_mul (by gcongr; exact hρ.1)
              (hx.trans (hρ.1.trans hρ.2)) (norm_nonneg _) (by positivity)
          _ ≤ A := by simp only [A]; linarith
    set u := u₀ + ψ (s • z) with hu
    have hub : u ∈ closedBall u₀ r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      refine (((ψ : ℂ × ℂ →L[ℝ] E4).le_opNorm _).trans ?_).trans hsr
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzA hs.le) (norm_nonneg _)
    refine ⟨?_, fun i => ?_⟩
    · rw [boxPoint, triangleBox_smul, ← hu₀, ← hz, ← hu]
      show chartCoord T q u = _
      rw [hcoord u hub, ← hΛ.map_smul hs.le, ← map_smul, capReading, smul_sub, ← hz, hf, boxShift,
        ← hz, ← hu, smul_inv_smul₀ hs.ne', map_sub, ContinuousLinearEquiv.apply_symm_apply, hu,
        add_sub_cancel_left]
    · have h := hΛlip (ψ (capReading α b f θ ρ x)) 0
      rw [hΛ.map_zero, sub_zero, sub_zero] at h
      have hn : ‖Λ (ψ (capReading α b f θ ρ x))‖ ≤
          CΛ * (‖(ψ : ℂ × ℂ →L[ℝ] E4)‖ * (A + 1)) :=
        h.trans (mul_le_mul_of_nonneg_left (((ψ : ℂ × ℂ →L[ℝ] E4).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
            (add_le_add hzA (hsh.norm_le θ ρ hρ x hx))) (norm_nonneg _))) hCΛ)
      rw [abs_mul, abs_of_pos hs]
      exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans hn) hs.le).trans_lt hsl
  refine ⟨fun θ ρ hρ x hx => (key θ ρ hρ x hx).1, fun θ ρ hρ x hx i v hv => ?_⟩
  obtain ⟨e, hsm⟩ := key θ ρ hρ x hx
  rw [e]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hχ.coord_eq_zero v hv, hχ.coord_apply]
  linarith [(abs_lt.1 (hsm v)).2, (abs_lt.1 (hsm (p i))).1]

/-- **Every point of the cap comes from the box.** -/
theorem exists_eq_boxPoint (hW : IsVelocity T W) (hχ : IsTriangleChart T W p q ψ)
    (hΛ : IsStarModel W q Λ) {f₀ : E4 → E4} {r η α β b K s lo m C ε ε₁ : ℝ} (hm : 0 < m)
    (hC : 0 ≤ C) (hτm : ∀ v, m * ‖v‖ ≤ outsideSize p (Λ (ψ (v, 0))))
    (hσC : ∀ v w : ℂ, ‖triangleVector p (Λ (ψ (v, 0))) - triangleVector p (Λ (ψ (w, 0)))‖ ≤
      C * ‖v - w‖)
    (hσ0 : triangleVector p (Λ (ψ (0, 0))) = 0) (hα : 0 < α) (hlo : 0 < lo) (hb : 0 < b)
    (hbK : b = β * K) (hβlo : β * lo = 4) (hKp : 0 < K) (hKC : C / m + 1 ≤ K) (hεε : ε₁ ≤ ε)
    (hε₁1 : ε₁ ≤ 1)
    (hrange : ∀ v v' : ℂ, outsideSize p (Λ (ψ (v - v', 0))) = 1 → ‖v'‖ ≤ ε → ‖v‖ / α ∈ Icc lo 1)
    (hr : 0 < r) (hη : 0 ≤ η) (hf₀0 : f₀ (extChartAt (𝓡 4) q q) = 0)
    (hflip : ∀ u ∈ closedBall (extChartAt (𝓡 4) q q) r, ∀ u' ∈ closedBall (extChartAt (𝓡 4) q q) r,
      ‖f₀ u - f₀ u'‖ ≤ η * ‖u - u'‖)
    (hcoord : ∀ u ∈ closedBall (extChartAt (𝓡 4) q q) r,
      chartCoord T q u = coord T q + Λ (u - extChartAt (𝓡 4) q q - f₀ u))
    (hηB : ‖(ψ.symm : E4 →L[ℝ] ℂ × ℂ)‖ * ‖(ψ : ℂ × ℂ →L[ℝ] E4)‖ * η *
      (2 * (1 / m + C / m + K)) ≤ ε₁)
    (hη1 : ‖(ψ.symm : E4 →L[ℝ] ℂ × ℂ)‖ * ‖(ψ : ℂ × ℂ →L[ℝ] E4)‖ * η ≤ 1 / 2)
    (hs : 0 < s) {y : M} (hys : y ∈ (extChartAt (𝓡 4) q).source)
    (hyb : extChartAt (𝓡 4) q y ∈ closedBall (extChartAt (𝓡 4) q q) r)
    (hy1 : topMean (coord T y) = 1 / 3 - s) (hy2 : height (coord T y) ≤ K * s)
    (hy3 : ∀ i, ∀ v, v ∉ range p → coord T y v < coord T y (p i)) :
    ∃ (θ : Circle), ∃ ρ ∈ Icc lo 1, ∃ x : ℂ, ‖x‖ ≤ lo ∧
      outsideSize p (Λ (ψ ((capReading α b
        (boxShift ψ f₀ (extChartAt (𝓡 4) q q) α b s) θ ρ x).1, 0))) = 1 ∧
      triangleGauge (capValue (fun v => triangleVector p (Λ (ψ (v, 0)))) α β K
        (boxShift ψ f₀ (extChartAt (𝓡 4) q q) α b s) θ ρ x) ≤ 1 ∧
      boxPoint q ψ α b s θ ρ x = y := by
  set φ := extChartAt (𝓡 4) q with hφ
  set u₀ := φ q with hu₀
  set a₀ := coord T q with ha₀
  set τ : ℂ → ℝ := fun v => outsideSize p (Λ (ψ (v, 0))) with hτdef
  set σ : ℂ → ℂ := fun v => triangleVector p (Λ (ψ (v, 0))) with hσdef
  set cψ := ‖(ψ.symm : E4 →L[ℝ] ℂ × ℂ)‖ * ‖(ψ : ℂ × ℂ →L[ℝ] E4)‖
  set B := 1 / m + C / m + K
  set z : ℂ × ℂ := s⁻¹ • ψ.symm (φ y - u₀) with hz
  set z' : ℂ × ℂ := s⁻¹ • ψ.symm (f₀ (φ y)) with hz'
  have hzu : ψ (s • z) = φ y - u₀ := by
    rw [smul_inv_smul₀ hs.ne', ContinuousLinearEquiv.apply_symm_apply]
  have he : coord T y = a₀ + s • Λ (ψ (z - z')) := by
    rw [← hΛ.map_smul hs.le, ← map_smul, smul_sub, smul_inv_smul₀ hs.ne',
      smul_inv_smul₀ hs.ne', map_sub, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, ← hcoord (φ y) hyb, chartCoord, φ.left_inv hys]
  obtain ⟨h1, h2, -⟩ := hχ.functions_eq hW hΛ hs.le he hy3
  have hτ1 : τ (z - z').1 = 1 := by
    refine mul_left_cancel₀ hs.ne' ?_
    rw [mul_one]
    show s * outsideSize p _ = s
    linarith
  have hg : triangleGauge (σ (z - z').1 + (z - z').2) ≤ K := by
    refine le_of_mul_le_mul_left ?_ hs
    rw [mul_comm s K]
    exact h2.symm.trans_le hy2
  -- the point is in the domain
  have hv : ‖(z - z').1‖ ≤ 1 / m := by
    rw [le_div_iff₀ hm, mul_comm]
    exact (hτm _).trans_eq hτ1
  have hw : ‖(z - z').2‖ ≤ K + C / m := by
    have h4 := hσC (z - z').1 0
    rw [hσ0, sub_zero, sub_zero] at h4
    have h5 := norm_add_le (σ (z - z').1 + (z - z').2) (-σ (z - z').1)
    rw [add_neg_cancel_comm, norm_neg] at h5
    have h6 := (triangleGauge_mem _).1.trans hg
    have h7 := mul_le_mul_of_nonneg_left hv hC
    rw [mul_one_div] at h7
    simp only [σ] at h5 h6
    linarith
  have hzz' : ‖z'‖ ≤ cψ * η * ‖z‖ := by
    have h := hflip _ hyb u₀ (mem_closedBall_self hr.le)
    rw [hf₀0, sub_zero, ← hzu] at h
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs]
    refine ((ψ.symm : E4 →L[ℝ] ℂ × ℂ).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left ((ψ : ℂ × ℂ →L[ℝ] E4).le_opNorm _) hη))
      (norm_nonneg _)).trans_eq ?_)
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    ring
  have hzB : ‖z‖ ≤ 2 * B := by
    have h4 : ‖z - z'‖ ≤ B := norm_prod_le_iff.2 ⟨hv.trans (by
      simp only [B]; linarith [div_nonneg hC hm.le]), hw.trans (by
      simp only [B]; linarith [one_div_pos.2 hm])⟩
    have h5 := norm_le_norm_add_norm_sub' z z'
    nlinarith [mul_le_mul_of_nonneg_right hη1 (norm_nonneg z)]
  have hz'ε : ‖z'‖ ≤ ε₁ := hzz'.trans ((mul_le_mul_of_nonneg_left hzB (by positivity)).trans hηB)
  set ρ := ‖z.1‖ / α
  have hρ : ρ ∈ Icc lo 1 := hrange z.1 z'.1 hτ1
    ((norm_fst_le _).trans (hz'ε.trans hεε))
  have hρ0 : 0 < ρ := hlo.trans_le hρ.1
  set θ : Circle := Circle.exp (z.1).arg
  set x : ℂ := (ρ / b) • z.2
  have hx1 : (α * ρ) • (θ : ℂ) = z.1 := by
    simp only [ρ, θ]
    rw [mul_div_cancel₀ _ hα.ne', Circle.coe_exp, Complex.real_smul]
    exact Complex.norm_mul_exp_arg_mul_I _
  have hx2 : (b / ρ) • x = z.2 := by
    simp only [x, smul_smul]
    rw [show b / ρ * (ρ / b) = 1 by field_simp, one_smul]
  have hxn : ‖x‖ ≤ lo := by
    have h4 : ‖z.2‖ ≤ K + C / m + 1 := by
      have h5 := norm_le_norm_add_norm_sub' z.2 z'.2
      have h6 := (norm_snd_le z').trans (hz'ε.trans hε₁1)
      rw [← Prod.snd_sub] at h5
      linarith
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hb,
      show lo * b = β * lo * K by rw [hbK]; ring, hβlo]
    nlinarith [mul_le_mul hρ.2 h4 (norm_nonneg _) zero_le_one]
  have hfz : boxShift ψ f₀ u₀ α b s θ ρ x = z' := by
    rw [boxShift, hx1, hx2, Prod.mk.eta, hzu, add_sub_cancel]
  have hPz : capReading α b (boxShift ψ f₀ u₀ α b s) θ ρ x = z - z' := by
    rw [capReading, hfz, hx1, hx2]
  refine ⟨θ, ρ, hρ, x, hxn, by rw [hPz]; exact hτ1, ?_, ?_⟩
  · rw [capValue, triangleGauge_smul _ _ (inv_nonneg.2 hKp.le), ← hbK, hPz, inv_mul_le_iff₀ hKp,
      mul_one]
    exact hg
  · rw [boxPoint, triangleBox_smul, hx1, hx2, Prod.mk.eta, ← hu₀, hzu, add_sub_cancel]
    exact φ.left_inv hys

/-- **The points of a family of orbits over a simplex on the triangle.** Where its forms are not
negative at the perturbed angles they lie in it, and a zero form is a vanishing coordinate. -/
theorem IsBoxReading.exists_sector {α b s lo ε e₀ : ℝ} {f : Circle → ℝ → ℂ → ℂ × ℂ}
    (hread : IsBoxReading T p q ψ Λ α b s lo f) (hW : IsVelocity T W)
    (hχ : IsTriangleChart T W p q ψ) (hΛ : IsStarModel W q Λ) (hsh : IsSmallShift lo ε f)
    (hα : 0 < α) (hlo : 0 < lo) (he₀ : 0 < e₀) (hε₁ : ε ≤ e₀ * (α * lo))
    {j : Finset (Fin T.numVertices)} {va vb : Fin T.numVertices} (hj : IsTop T j)
    (hq : coord T q ∈ closedFace j) (ha : va ∈ j) (hb' : vb ∈ j) (hap : va ∉ range p)
    (hbp : vb ∉ range p) (hne : va ≠ vb) {t : ℝ}
    (hpoint : ∀ z : ℂ, ‖z‖ ≤ e₀ → 0 ≤ planeForm W q ψ j va ((Circle.exp t : ℂ) - z) ∧
      0 ≤ planeForm W q ψ j vb ((Circle.exp t : ℂ) - z))
    (hpath : ∀ y : ℝ → ℂ, Continuous y → (∀ u, ‖y u‖ ≤ e₀) → ∃ t₀ t₁, t₀ < t ∧ t < t₁ ∧
      t₁ < t₀ + 2 * Real.pi ∧
      (∀ u ∈ Icc t₀ t₁, 0 ≤ planeForm W q ψ j va ((Circle.exp u : ℂ) - y u) ∧
        0 ≤ planeForm W q ψ j vb ((Circle.exp u : ℂ) - y u)) ∧
      planeForm W q ψ j vb ((Circle.exp t₀ : ℂ) - y t₀) = 0 ∧
      planeForm W q ψ j va ((Circle.exp t₁ : ℂ) - y t₁) = 0)
    {F : Circle × ℂ → ℂ} {R : Circle × ℂ → ℝ} (hFc : ContinuousOn F {z | ‖z.2‖ ≤ 1})
    (hRc : ContinuousOn R {z | ‖z.2‖ ≤ 1})
    (hdom : ∀ z : Circle × ℂ, ‖z.2‖ ≤ 1 → ‖F z‖ ≤ lo ∧ R z ∈ Icc lo 1) :
    ∃ t₀ t₁ : ℝ, t₀ < t ∧ t < t₁ ∧ t₁ < t₀ + 2 * Real.pi ∧
      (∀ w, ‖w‖ = 1 → coord T (boxPoint q ψ α b s (Circle.exp t) (R (Circle.exp t, w))
        (F (Circle.exp t, w))) ∈ closedFace j) ∧
      (∀ u ∈ Icc t₀ t₁, coord T (boxPoint q ψ α b s (Circle.exp u) (R (Circle.exp u, 1))
        (F (Circle.exp u, 1))) ∈ closedFace j) ∧
      coord T (boxPoint q ψ α b s (Circle.exp t₀) (R (Circle.exp t₀, 1))
        (F (Circle.exp t₀, 1))) vb = 0 ∧
      coord T (boxPoint q ψ α b s (Circle.exp t₁) (R (Circle.exp t₁, 1))
        (F (Circle.exp t₁, 1))) va = 0 := by
  set y₁ : Circle × ℂ → ℂ := fun z => (α * R z)⁻¹ • (f z.1 (R z) (F z)).1 with hy₁def
  have hy₁ : ∀ z : Circle × ℂ, ‖z.2‖ ≤ 1 → ‖y₁ z‖ ≤ e₀ ∧
      (capReading α b f z.1 (R z) (F z)).1 = (α * R z) • ((z.1 : ℂ) - y₁ z) := fun z hz => by
    obtain ⟨hl, hρ⟩ := hdom z hz
    have hpos : 0 < α * R z := mul_pos hα (hlo.trans_le hρ.1)
    refine ⟨?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos]
      calc _ ≤ ε := (norm_fst_le _).trans (hsh.norm_le _ _ hρ _ hl)
        _ ≤ e₀ * (α * lo) := hε₁
        _ ≤ α * R z * e₀ := by
          rw [mul_comm _ e₀]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ.1 hα.le) he₀.le
    · rw [smul_sub, smul_inv_smul₀ hpos.ne']
      rfl
  have hmem : ∀ z : Circle × ℂ, ‖z.2‖ ≤ 1 →
      0 ≤ planeForm W q ψ j va ((z.1 : ℂ) - y₁ z) →
      0 ≤ planeForm W q ψ j vb ((z.1 : ℂ) - y₁ z) →
      coord T (boxPoint q ψ α b s z.1 (R z) (F z)) ∈ closedFace j ∧
      coord T (boxPoint q ψ α b s z.1 (R z) (F z)) va =
        s * ((α * R z) * planeForm W q ψ j va ((z.1 : ℂ) - y₁ z)) ∧
      coord T (boxPoint q ψ α b s z.1 (R z) (F z)) vb =
        s * ((α * R z) * planeForm W q ψ j vb ((z.1 : ℂ) - y₁ z)) := fun z hz hza hzb => by
    obtain ⟨hl, hρ⟩ := hdom z hz
    have hpos : 0 < α * R z := mul_pos hα (hlo.trans_le hρ.1)
    have e := hread.coord_eq z.1 (R z) hρ (F z) hl
    have hf : ∀ i, planeForm W q ψ j i (capReading α b f z.1 (R z) (F z)).1 =
        (α * R z) * planeForm W q ψ j i ((z.1 : ℂ) - y₁ z) := fun i => by
      rw [(hy₁ z hz).2, map_smul, smul_eq_mul]
    obtain ⟨h1, h2, h3⟩ := hχ.model_eq_of_nonneg hW hΛ hj hq ha hb' hap hbp hne
      (capReading α b f z.1 (R z) (F z)) (by rw [hf]; positivity) (by rw [hf]; positivity)
    refine ⟨⟨coord_mem_stdSimplex T _, fun i hi => ?_⟩, ?_, ?_⟩
    · rw [e]
      simp [hq.2 i hi, h1 i hi]
    · rw [e]
      simp [hχ.coord_eq_zero va hap, h2, hf]
    · rw [e]
      simp [hχ.coord_eq_zero vb hbp, h3, hf]
  have hy₁c : ContinuousOn y₁ {z | ‖z.2‖ ≤ 1} := by
    have hne : ∀ z ∈ {z : Circle × ℂ | ‖z.2‖ ≤ 1}, α * R z ≠ 0 := fun z hz =>
      (mul_pos hα (hlo.trans_le (hdom z hz).2.1)).ne'
    have hfc : ContinuousOn (fun z : Circle × ℂ => f z.1 (R z) (F z)) {z | ‖z.2‖ ≤ 1} :=
      ContinuousOn.comp (g := fun w : (Circle × ℂ) × ℝ => f w.1.1 w.2 w.1.2)
        (f := fun z : Circle × ℂ => ((z.1, F z), R z)) hsh.continuousOn
        ((continuousOn_fst.prodMk hFc).prodMk hRc)
        fun z hz => hdom z hz
    exact ((continuousOn_const.mul hRc).inv₀ hne).smul (continuous_fst.comp_continuousOn hfc)
  have hone : ‖(1 : ℂ)‖ ≤ 1 := by simp
  obtain ⟨t₀, t₁, ht₀, ht₁, hturn, hIcc, hzb, hza⟩ := hpath (fun u => y₁ (Circle.exp u, 1))
    (hy₁c.comp_continuous (by fun_prop) fun _ => hone)
    fun u => (hy₁ (Circle.exp u, 1) hone).1
  refine ⟨t₀, t₁, ht₀, ht₁, hturn, fun w hw => ?_, fun u hu => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hpoint (y₁ (Circle.exp t, w)) (hy₁ (Circle.exp t, w) hw.le).1
    exact (hmem (Circle.exp t, w) hw.le h1 h2).1
  · exact (hmem (Circle.exp u, 1) hone (hIcc u hu).1 (hIcc u hu).2).1
  · have hu := hIcc t₀ ⟨le_rfl, by linarith⟩
    refine (hmem (Circle.exp t₀, 1) hone hu.1 hu.2).2.2.trans ?_
    rw [hzb, mul_zero, mul_zero]
  · have hu := hIcc t₁ ⟨by linarith, le_rfl⟩
    refine (hmem (Circle.exp t₁, 1) hone hu.1 hu.2).2.1.trans ?_
    rw [hza, mul_zero, mul_zero]

end HandleCalculus.ChainMail

end
