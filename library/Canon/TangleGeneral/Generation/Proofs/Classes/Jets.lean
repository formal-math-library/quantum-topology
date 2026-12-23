import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Lemmas.TangleGeneral.VerticalGraph
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# Horizontal points of families of curves

The height of a point of a family of curves in `k + 1` box coordinates is its last coordinate. At
a point with horizontal tangent, the sign of the second derivative of the height along the member
does not depend on the parameter, and, when it vanishes, neither does the sign of the product of
the third derivative with the value of a covector on the velocity. These signs define the minima,
the maxima with a label that does not vanish on the tangent, and the births whose label orients
the tangent as the cubic term.

## Main definitions

* `TangleGeneral.Generation.IsHorizontal`, `IsCurveAt`, `heightDeriv`.
* `TangleGeneral.Generation.IsMinimum`, `IsMaximum`, `IsBirth`: the allowed horizontal points.

## Main results

* `TangleGeneral.Generation.exists_isCurveAt_factor`: all parameters factor through one.
* `TangleGeneral.Generation.IsCurveAt.exists_scale`: the derivatives in two parameters.
-/

open Set Filter HigherBord
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ}

/-- The tangent of the member through the point is horizontal. -/
def IsHorizontal (M : Set (Total 0 (k + 1) l)) (x : Total 0 (k + 1) l) : Prop :=
  ∀ u ∈ verticalSpace M x, u.2 (Fin.last k) = 0

/-- A smooth parameter of the member through a point, with nonzero velocity there. -/
structure IsCurveAt (M : Set (Total 0 (k + 1) l)) (x : Total 0 (k + 1) l)
    (c : ℝ → Fin (k + 1) → ℝ) : Prop where
  /-- It is smooth at the point. -/
  contDiffAt : ContDiffAt ℝ ∞ c 0
  /-- It starts at the point. -/
  apply_zero : c 0 = x.2.1
  /-- Its velocity does not vanish. -/
  deriv_ne_zero : deriv c 0 ≠ 0
  /-- It runs in the member. -/
  eventually_mem : ∀ᶠ t in 𝓝 0, ((x.1, c t, x.2.2) : Total 0 (k + 1) l) ∈ M

/-- A derivative at `0` of the height along a curve. -/
def heightDeriv (c : ℝ → Fin (k + 1) → ℝ) (j : ℕ) : ℝ :=
  iteratedDeriv j (fun t ↦ c t (Fin.last k)) 0

/-- The height has a nondegenerate minimum at the point of the member. -/
def IsMinimum (M : Set (Total 0 (k + 1) l)) (x : Total 0 (k + 1) l) : Prop :=
  IsHorizontal M x ∧ ∃ c, IsCurveAt M x c ∧ 0 < heightDeriv c 2

/-- The height has a nondegenerate maximum at the point of the member, and the label does not
vanish on the tangent. -/
def IsMaximum (M : Set (Total 0 (k + 1) l)) (x : Total 0 (k + 1) l) (w : Fin (k + 1) → ℝ) : Prop :=
  IsHorizontal M x ∧ ∃ c, IsCurveAt M x c ∧ heightDeriv c 2 < 0 ∧ w ⬝ᵥ deriv c 0 ≠ 0

/-- The height has a cubic point at the point of the member, and the label is positive on the
direction in which the cubic term rises. -/
def IsBirth (M : Set (Total 0 (k + 1) l)) (x : Total 0 (k + 1) l) (w : Fin (k + 1) → ℝ) : Prop :=
  IsHorizontal M x ∧
    ∃ c, IsCurveAt M x c ∧ heightDeriv c 2 = 0 ∧ 0 < heightDeriv c 3 * (w ⬝ᵥ deriv c 0)

variable {M : Set (Total 0 (k + 1) l)} {x : Total 0 (k + 1) l} {c : ℝ → Fin (k + 1) → ℝ}

/-- The velocity of a parameter is a vertical tangent vector. -/
theorem IsCurveAt.mem_verticalSpace (hc : IsCurveAt M x c) :
    ((0, deriv c 0) : (Fin 0 → ℝ) × (Fin (k + 1) → ℝ)) ∈ verticalSpace M x := by
  refine mem_tangentSpace_of_hasDerivAt (γ := fun t ↦ (x.1, c t, x.2.2.1))
    ((hasDerivAt_const (0 : ℝ) x.1).prodMk
      ((hc.contDiffAt.differentiableAt (by simp)).hasDerivAt.prodMk
        (hasDerivAt_const (0 : ℝ) x.2.2.1))) ?_ ?_
  · rw [hc.apply_zero]
    rfl
  · exact hc.eventually_mem.mono fun t ht ↦ ⟨_, ht, rfl⟩

/-- At a horizontal point the first derivative of the height vanishes. -/
theorem IsHorizontal.deriv_height (h : IsHorizontal M x) (hc : IsCurveAt M x c) :
    deriv (fun t ↦ c t (Fin.last k)) 0 = 0 := by
  have hd := (hasDerivAt_pi.1 (hc.contDiffAt.differentiableAt (by simp)).hasDerivAt) (Fin.last k)
  rw [hd.deriv]
  exact h _ hc.mem_verticalSpace

variable {kk : Fin (k + 1) → ℕ} (σ : PBordSimplex 0 1 (k + 1) kk l)

/-- At every point of a family there is a parameter through which all parameters factor. -/
theorem exists_isCurveAt_factor (hx : x ∈ σ.M) :
    ∃ G, IsCurveAt σ.M x G ∧ ∀ c, IsCurveAt σ.M x c →
      ∃ α : ℝ → ℝ, ContDiffAt ℝ ∞ α 0 ∧ α 0 = 0 ∧ deriv α 0 ≠ 0 ∧ c =ᶠ[𝓝 0] G ∘ α := by
  obtain ⟨u, hu0, husp⟩ := (finrank_eq_one_iff' (K := ℝ)).1 (σ.finrank_verticalSpace hx)
  have hu2 : u.1.2 ≠ 0 := fun h ↦ hu0 (Subtype.ext (Prod.ext (funext fun i ↦ i.elim0) h))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu2
  let q : (Fin 0 → ℝ) × (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have hq : Function.Bijective (q.toLinearMap.domRestrict (verticalSpace σ.M x)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun a ↦ ⟨(a / u.1.2 i) • u, ?_⟩⟩
    · obtain ⟨a, rfl⟩ := husp v
      have ha : a * u.1.2 i = 0 := hv
      rw [(mul_eq_zero.1 ha).resolve_right hi, zero_smul]
    · change a / u.1.2 i * u.1.2 i = a
      exact div_mul_cancel₀ a hi
  obtain ⟨δ, ε, g, hε, hεδ, hg, hgx, hgb, hgM, hgiff⟩ := exists_verticalGraph σ hx q hq
  let a₀ : ℝ := x.2.1 i
  let G : ℝ → Fin (k + 1) → ℝ := fun t ↦ (g (a₀ + t, x.2.2.1)).2
  have hball : Metric.ball (q (x.1, x.2.1), x.2.2.1) ε ∈
      𝓝 ((a₀ + 0, x.2.2.1) : ℝ × (Fin (l + 1) → ℝ)) := by
    rw [add_zero]
    exact Metric.ball_mem_nhds _ hε
  have hj : ContDiff ℝ ∞ fun t : ℝ ↦ ((a₀ + t, x.2.2.1) : ℝ × (Fin (l + 1) → ℝ)) :=
    (contDiff_const.add contDiff_id).prodMk contDiff_const
  have hG : ContDiffAt ℝ ∞ G 0 :=
    contDiffAt_snd.comp (0 : ℝ)
      ((hg.contDiffAt hball).comp (0 : ℝ) hj.contDiffAt)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      ((a₀ + t, x.2.2.1) : ℝ × (Fin (l + 1) → ℝ)) ∈
        Metric.ball (q (x.1, x.2.1), x.2.2.1) ε :=
    hj.continuous.continuousAt.eventually hball
  have hGi : deriv G 0 i = 1 := by
    have hd := (hasDerivAt_pi.1 (hG.differentiableAt (by simp)).hasDerivAt) i
    have he : (fun t ↦ G t i) =ᶠ[𝓝 0] fun t ↦ a₀ + t := hev.mono fun t ht ↦ (hgb _ ht).2
    rw [← hd.deriv, he.deriv_eq]
    simp
  have hGc : IsCurveAt σ.M x G := by
    refine ⟨hG, ?_, fun h ↦ ?_, hev.mono fun t ht ↦ ?_⟩
    · change (g (a₀ + 0, x.2.2.1)).2 = x.2.1
      rw [add_zero]
      exact congrArg Prod.snd hgx
    · simp [h] at hGi
    · have := hgM _ x.2.2 ht
      rwa [Subsingleton.elim (g (a₀ + t, x.2.2.1)).1 x.1] at this
  refine ⟨G, hGc, fun c hc ↦ ?_⟩
  have hci : ContDiffAt ℝ ∞ (fun t ↦ c t i) 0 := contDiffAt_pi.1 hc.contDiffAt i
  have hα : ContDiffAt ℝ ∞ (fun t ↦ c t i - a₀) 0 := hci.sub contDiffAt_const
  have hα0 : c 0 i - a₀ = 0 := by rw [hc.apply_zero, sub_self]
  have hcG : c =ᶠ[𝓝 0] G ∘ fun t ↦ c t i - a₀ := by
    have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), dist ((x.1, c t) : (Fin 0 → ℝ) × (Fin (k + 1) → ℝ))
        (x.1, x.2.1) < δ := by
      have h : ContinuousAt (fun t ↦ ((x.1, c t) : (Fin 0 → ℝ) × (Fin (k + 1) → ℝ))) 0 :=
        continuousAt_const.prodMk hc.contDiffAt.continuousAt
      have h' := Metric.tendsto_nhds.1 h δ (hε.trans_le hεδ)
      simpa only [hc.apply_zero] using h'
    have hpar : ∀ᶠ t in 𝓝 (0 : ℝ), ((c t i, x.2.2.1) : ℝ × (Fin (l + 1) → ℝ)) ∈
        Metric.ball (q (x.1, x.2.1), x.2.2.1) ε := by
      refine (hci.continuousAt.prodMk continuousAt_const).eventually ?_
      simp only [hc.apply_zero]
      exact Metric.ball_mem_nhds _ hε
    filter_upwards [hc.eventually_mem, hpos, hpar] with t hM hd hb
    have h := congrArg Prod.snd ((hgiff (x.1, c t, x.2.2) hb hd).1 hM)
    simpa [G, q] using h
  refine ⟨_, hα, hα0, fun h0 ↦ hc.deriv_ne_zero ?_, hcG⟩
  have hd := ((hG.differentiableAt (by simp)).hasDerivAt.scomp_of_eq (0 : ℝ)
    (hα.differentiableAt (by simp)).hasDerivAt hα0.symm)
  rw [hcG.deriv_eq, hd.deriv, h0, zero_smul]

/-- Two parameters at a horizontal point: the velocities differ by a factor, the second
derivatives of the height by its square, and the third ones by its cube where the second
vanishes. -/
theorem IsCurveAt.exists_scale {c' : ℝ → Fin (k + 1) → ℝ} (hx : x ∈ σ.M)
    (h : IsHorizontal σ.M x) (hc : IsCurveAt σ.M x c) (hc' : IsCurveAt σ.M x c') :
    ∃ a : ℝ, a ≠ 0 ∧ deriv c' 0 = a • deriv c 0 ∧
      heightDeriv c' 2 = a ^ 2 * heightDeriv c 2 ∧
        (heightDeriv c 2 = 0 → heightDeriv c' 3 = a ^ 3 * heightDeriv c 3) := by
  obtain ⟨G, hG, hfac⟩ := exists_isCurveAt_factor σ hx
  have hH : ContDiffAt ℝ ∞ (fun t ↦ G t (Fin.last k)) 0 := contDiffAt_pi.1 hG.contDiffAt _
  have hH1 := h.deriv_height hG
  have key : ∀ c₁, IsCurveAt σ.M x c₁ → ∃ a : ℝ, a ≠ 0 ∧ deriv c₁ 0 = a • deriv G 0 ∧
      heightDeriv c₁ 2 = a ^ 2 * heightDeriv G 2 ∧
        (heightDeriv G 2 = 0 → heightDeriv c₁ 3 = a ^ 3 * heightDeriv G 3) := fun c₁ h₁ ↦ by
    obtain ⟨α, hα, hα0, hα1, he⟩ := hfac c₁ h₁
    have hHe : (fun t ↦ c₁ t (Fin.last k)) =ᶠ[𝓝 0] (fun t ↦ G t (Fin.last k)) ∘ α :=
      he.mono fun t ht ↦ congrFun ht (Fin.last k)
    have hH' : ContDiffAt ℝ ∞ (fun t ↦ G t (Fin.last k)) (α 0) := by rwa [hα0]
    refine ⟨deriv α 0, hα1, ?_, ?_, fun h2 ↦ ?_⟩
    · rw [he.deriv_eq, ((hG.contDiffAt.differentiableAt (by simp)).hasDerivAt.scomp_of_eq
        (0 : ℝ) (hα.differentiableAt (by simp)).hasDerivAt hα0.symm).deriv]
    · rw [heightDeriv, heightDeriv, hHe.iteratedDeriv_eq 2, iteratedDeriv_comp_two
        (hH'.of_le (by norm_cast)) (hα.of_le (by norm_cast)), hα0, hH1]
      ring
    · rw [heightDeriv] at h2
      rw [heightDeriv, heightDeriv, hHe.iteratedDeriv_eq 3, iteratedDeriv_comp_three
        (hH'.of_le (by norm_cast)) (hα.of_le (by norm_cast)), hα0, hH1, h2]
      ring
  obtain ⟨a, ha, hav, ha2, ha3⟩ := key c hc
  obtain ⟨b, hb, hbv, hb2, hb3⟩ := key c' hc'
  refine ⟨b / a, div_ne_zero hb ha, ?_, ?_, fun h2 ↦ ?_⟩
  · rw [hav, hbv, smul_smul, div_mul_cancel₀ b ha]
  · rw [ha2, hb2]
    field_simp
  · rw [ha2] at h2
    have hG2 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 ha)
    rw [ha3 hG2, hb3 hG2]
    field_simp

/-- At a minimum the second derivative of the height is positive in every parameter. -/
theorem IsMinimum.pos (hx : x ∈ σ.M) (h : IsMinimum σ.M x) (hc : IsCurveAt σ.M x c) :
    0 < heightDeriv c 2 := by
  obtain ⟨hh, c₀, hc₀, h₀⟩ := h
  obtain ⟨a, ha, -, h2, -⟩ := hc₀.exists_scale σ hx hh hc
  rw [h2]
  positivity

/-- At a labelled maximum, in every parameter the second derivative of the height is negative and
the label does not vanish on the velocity. -/
theorem IsMaximum.neg (hx : x ∈ σ.M) {w : Fin (k + 1) → ℝ} (h : IsMaximum σ.M x w)
    (hc : IsCurveAt σ.M x c) : heightDeriv c 2 < 0 ∧ w ⬝ᵥ deriv c 0 ≠ 0 := by
  obtain ⟨hh, c₀, hc₀, h₀, hw⟩ := h
  obtain ⟨a, ha, hv, h2, -⟩ := hc₀.exists_scale σ hx hh hc
  rw [h2, hv, dotProduct_smul, smul_eq_mul]
  exact ⟨mul_neg_of_pos_of_neg (by positivity) h₀, mul_ne_zero ha hw⟩

/-- At a labelled birth, in every parameter the second derivative of the height vanishes and the
label orients the velocity as the third one. -/
theorem IsBirth.pos (hx : x ∈ σ.M) {w : Fin (k + 1) → ℝ} (h : IsBirth σ.M x w)
    (hc : IsCurveAt σ.M x c) :
    heightDeriv c 2 = 0 ∧ 0 < heightDeriv c 3 * (w ⬝ᵥ deriv c 0) := by
  obtain ⟨hh, c₀, hc₀, h₀, hw⟩ := h
  obtain ⟨a, ha, hv, h2, h3⟩ := hc₀.exists_scale σ hx hh hc
  refine ⟨by rw [h2, h₀, mul_zero], ?_⟩
  rw [h3 h₀, hv, dotProduct_smul, smul_eq_mul]
  have h4 : 0 < a ^ 4 := by positivity
  nlinarith [mul_pos h4 hw]

/-! ### Invariance -/

variable {m : ℕ}

/-- Parameters of a pulled back family are parameters of the family. -/
theorem isCurveAt_preimage_iff (f : Fin (m + 1) → Fin (l + 1)) (y : Total 0 (k + 1) m) :
    IsCurveAt (Total.map f ⁻¹' M) y c ↔ IsCurveAt M (Total.map f y) c :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4⟩⟩

/-- Horizontal points of a pulled back family. -/
theorem isHorizontal_preimage_iff (f : Fin (m + 1) → Fin (l + 1)) {y : Total 0 (k + 1) m}
    (hy : Total.map f y ∈ σ.M) :
    IsHorizontal (Total.map f ⁻¹' σ.M) y ↔ IsHorizontal σ.M (Total.map f y) := by
  rw [IsHorizontal, IsHorizontal, σ.verticalSpace_spatial f y hy]

/-- Parameters in a smaller box are parameters of the family, at the points over it. -/
theorem isCurveAt_inter_iff {k' : Fin (k + 1) → ℕ} (I : ∀ i, IntSimplex (k' i) l)
    (hx : x.2 ∈ boxFamily I) :
    IsCurveAt (M ∩ Prod.snd ⁻¹' boxFamily I) x c ↔ IsCurveAt M x c := by
  refine ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4.mono fun _ ht ↦ ht.1⟩,
    fun h ↦ ⟨h.1, h.2, h.3, h.4.and ?_⟩⟩
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box 0 I
  have hcont : ContinuousAt (fun t ↦ ((x.1, c t, x.2.2.1) : Ambient 0 (k + 1) l)) 0 :=
    continuousAt_const.prodMk (h.1.continuousAt.prodMk continuousAt_const)
  have hmem : ((x.1, c 0, x.2.2.1) : Ambient 0 (k + 1) l) ∈ W := by
    rw [h.2]
    exact (hWI x).2 hx
  exact (hcont.eventually (hW.mem_nhds hmem)).mono fun t ht ↦ (hWI (x.1, c t, x.2.2)).1 ht

/-- Horizontal points in a smaller box. -/
theorem isHorizontal_inter_iff {k' : Fin (k + 1) → ℕ} (I : ∀ i, IntSimplex (k' i) l)
    (hx : x.2 ∈ boxFamily I) :
    IsHorizontal (M ∩ Prod.snd ⁻¹' boxFamily I) x ↔ IsHorizontal M x := by
  rw [IsHorizontal, IsHorizontal, verticalSpace_inter_box M I hx]

end TangleGeneral.Generation
