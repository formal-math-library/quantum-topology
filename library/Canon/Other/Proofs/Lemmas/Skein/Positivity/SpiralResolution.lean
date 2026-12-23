import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PlaneModel
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Spanning
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.WindowCore
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SpiralCap
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash

/-!
# The resolution of a double point of a symmetric loop

A double point of a symmetric loop with increasing ordinate is made linear by an isotopy and then
resolved in a window of the band: one smoothing is the loop reflected at the crossing, the other
the union of its two capped halves.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- Loops with disjoint points are in general position. -/
lemma CurveDiagram.isInGeneralPosition_of_disjoint {A B : CurveDiagram S}
    (hA : ∀ i, A.isArc i = false) (hB : ∀ j, B.isArc j = false)
    (h : Disjoint A.image B.image) : A.IsInGeneralPosition B := by
  have harc : ∀ i, Fin.append A.isArc B.isArc i = false := fun i => by
    induction i using Fin.addCases <;> simp [hA, hB]
  have hne : ∀ {i j s t}, A.curve i s ≠ B.curve j t := fun {i j s t} e =>
    disjoint_left.1 h (A.apply_mem_image i (by simp [hA, paramDomain]))
      (e ▸ B.apply_mem_image j (by simp [hB, paramDomain]))
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := A.isTransverse
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := B.isTransverse
  refine ⟨fun i hi => ?_, fun i => ?_, fun i => ?_, fun i hi => absurd hi (by simp [harc]),
    fun i => ?_, fun i j s hs t ht e hd => ?_, fun i j k r hr s hs t ht e e' => ?_,
    fun i j hi => absurd hi (by simp [harc])⟩
  · induction i using Fin.addCases with
    | left i => simpa using a1 i (hA i)
    | right i => simpa using b1 i (hB i)
  · induction i using Fin.addCases with
    | left i => simpa using a2 i
    | right i => simpa using b2 i
  · induction i using Fin.addCases with
    | left i => simpa using a3 i
    | right i => simpa using b3 i
  · induction i using Fin.addCases with
    | left i => simpa using a5 i
    | right i => simpa using b5 i
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at hs ht e ⊢
    · exact a6 _ _ s hs t ht e fun h => hd ⟨congrArg _ h.1, h.2⟩
    · exact absurd e hne
    · exact absurd e.symm hne
    · exact b6 _ _ s hs t ht e fun h => hd ⟨congrArg _ h.1, h.2⟩
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      induction k using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at hr hs ht e e' ⊢
    case left.left.left =>
      exact (a7 _ _ _ r hr s hs t ht e e').imp (fun h => ⟨congrArg _ h.1, h.2⟩)
        (Or.imp (fun h => ⟨congrArg _ h.1, h.2⟩) fun h => ⟨congrArg _ h.1, h.2⟩)
    case right.right.right =>
      exact (b7 _ _ _ r hr s hs t ht e e').imp (fun h => ⟨congrArg _ h.1, h.2⟩)
        (Or.imp (fun h => ⟨congrArg _ h.1, h.2⟩) fun h => ⟨congrArg _ h.1, h.2⟩)
    all_goals first
      | exact absurd e hne | exact absurd e.symm hne
      | exact absurd e' hne | exact absurd e'.symm hne

lemma squash_neg (x : ℝ) : Skein.Torus.squash (-x) = -Skein.Torus.squash x := by
  simp only [Skein.Torus.squash, Skein.Torus.squashWeight, Skein.Torus.squashTail, neg_sq]
  ring

lemma strictMono_squash : StrictMono Skein.Torus.squash :=
  strictMono_of_deriv_pos Skein.Torus.deriv_squash_pos

lemma abs_squash (x : ℝ) : |Skein.Torus.squash x| = Skein.Torus.squash |x| := by
  have h0 : Skein.Torus.squash 0 = 0 := Skein.Torus.squash_eq_self (by simp)
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (h0 ▸ strictMono_squash.monotone h)]
  · rw [abs_of_neg h, abs_of_neg (h0 ▸ strictMono_squash h), squash_neg]

/-- An injective immersion of the plane in the free points gives coordinates onto the plane. -/
lemma exists_coords_of_immersion {ψ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ) (hinj : Function.Injective ψ)
    (himm : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) ψ z))
    (hfree : ∀ z, ψ z ∈ S.freePoints) :
    ∃ κ : PlaneCoords S, κ.target = univ ∧ κ.invFun = ψ ∧ κ.source = range ψ := by
  rcases isPlanarWindow_or_swap hψ hinj himm hfree with h | h
  · exact ⟨h.coords, rfl, rfl, rfl⟩
  · refine ⟨h.coords.involute rfl swapPlane contDiff_swapPlane swapPlane_swapPlane, rfl,
      funext fun z => congrArg ψ (swapPlane_swapPlane z), ?_⟩
    show range (ψ ∘ swapPlane) = _
    exact (Function.Involutive.surjective swapPlane_swapPlane).range_comp ψ

namespace SymmetricLoop

/-- Membership of a point of the band in a loop, by the distance of the abscissa from any
integer. -/
lemma mem_image_diagram_iff (M : SymmetricLoop) (B : LoopBand S) (m : ℤ) {X Y : ℝ} :
    B.toFun (planePoint X Y) ∈ (M.diagram B).image ↔
      ∃ u ∈ Icc (0 : ℝ) 1, M.y u = Y ∧ ∃ k : ℤ, |X - m + 2 * k| = |M.x u - m| := by
  rw [mem_image_diagram]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  simp only [point, B.toFun_eq_iff]
  constructor
  · rintro (⟨hy, k, hk⟩ | ⟨hy, k, hk⟩)
    · exact ⟨hy, -k, congrArg abs (by push_cast; linarith)⟩
    · exact ⟨hy, m - k - M.first, by rw [← abs_neg (M.x u - m)]; congr 1; push_cast; linarith⟩
  · rintro ⟨hy, k, hk⟩
    rcases abs_eq_abs.1 hk with h | h
    · exact .inl ⟨hy, -k, by push_cast; linarith⟩
    · exact .inr ⟨hy, m - k - M.first, by push_cast; linarith⟩

/-- A loop may be made linear near one of its double points. -/
theorem exists_linear_near {P : SymmetricLoop} (hP : P.IsIncreasing) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) {m : ℤ} (hm : P.x v₀ = m) :
    ∃ (Q : SymmetricLoop) (r : ℝ), Alike P Q ∧ Q.IsIncreasing ∧
      Q.IsLinearAt v₀ r (deriv P.x v₀) m := by
  set a := deriv P.x v₀ with ha
  have hne : a ≠ 0 := (P.crossing v₀ hv₀ m hm).1
  have hder := (P.contDiff_x.differentiable (by simp) v₀).hasDerivAt
  have hev : ∀ᶠ v in 𝓝 v₀, |P.x v - m| < 1 ∧ |a * (v - v₀)| < 1 ∧ v ∈ Ioo (0 : ℝ) 1 ∧
      (v ≠ v₀ → 0 < (P.x v - m) * (a * (v - v₀))) := by
    refine ((P.contDiff_x.continuous.continuousAt.sub continuousAt_const).abs.eventually
        (gt_mem_nhds (by simp [hm]))).and
      (((by fun_prop : Continuous fun v : ℝ => |a * (v - v₀)|).continuousAt.eventually
        (gt_mem_nhds (by simp))).and
      (Filter.Eventually.and (Ioo_mem_nhds hv₀.1 hv₀.2) ?_))
    have hd := (hasDerivAt_iff_isLittleO.1 hder).bound (half_pos (abs_pos.2 hne))
    filter_upwards [hd] with v hv hvne
    have hs : 0 < |v - v₀| := abs_pos.2 (sub_ne_zero.2 hvne)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hm, smul_eq_mul, ← ha] at hv
    set d := v - v₀
    have hlt : |P.x v - m - d * a| < |d * a| := by
      rw [abs_mul]; nlinarith [abs_pos.2 hne]
    rcases lt_or_gt_of_ne (mul_ne_zero hne (sub_ne_zero.2 hvne) : a * d ≠ 0) with h | h
    · rw [abs_lt, abs_of_neg (by linarith [mul_comm a d] : d * a < 0)] at hlt
      exact mul_pos_of_neg_of_neg (by linarith [mul_comm a d]) h
    · rw [abs_lt, abs_of_pos (by linarith [mul_comm a d] : 0 < d * a)] at hlt
      exact mul_pos (by linarith [mul_comm a d]) h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨r, hr, hrδ, hra⟩ : ∃ r : ℝ, 0 < r ∧ 4 * r ≤ δ ∧ |a| * r < 1 / 2 := by
    refine ⟨min (δ / 4) (1 / (4 * |a|)), lt_min (by positivity)
      (div_pos one_pos (by positivity)), by linarith [min_le_left (δ / 4) (1 / (4 * |a|))], ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg a)).trans_lt ?_
    field_simp
    norm_num
  have hgood : ∀ v, |v - v₀| < 4 * r → |P.x v - m| < 1 ∧ |a * (v - v₀)| < 1 ∧
      v ∈ Ioo (0 : ℝ) 1 ∧ (v ≠ v₀ → 0 < (P.x v - m) * (a * (v - v₀))) := fun v hv =>
    hball (by rw [Real.dist_eq]; linarith)
  set χ : ℝ → ℝ := fun v => Real.smoothTransition ((4 * r ^ 2 - (v - v₀) ^ 2) / (3 * r ^ 2))
  have hχone : ∀ v, |v - v₀| ≤ r → χ v = 1 := fun v hv => Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_abs (v - v₀), abs_nonneg (v - v₀)])
  have hχzero : ∀ v, 2 * r ≤ |v - v₀| → χ v = 0 := fun v hv =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [sq_abs (v - v₀)]) (by positivity))
  set f : ℝ → ℝ := fun v => P.x v + χ v * (m + a * (v - v₀) - P.x v)
  have hf : ContDiff ℝ ∞ f := P.contDiff_x.add
      ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    ((contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub P.contDiff_x))
  have hfar : ∀ v, 2 * r < |v - v₀| → f =ᶠ[𝓝 v] P.x := fun v hv => by
    filter_upwards [(show Continuous fun u : ℝ => |u - v₀| by fun_prop).continuousAt.eventually
      (lt_mem_nhds hv)] with u hu
    simp [f, hχzero u hu.le]
  have hlin : ∀ v, |v - v₀| < r → f =ᶠ[𝓝 v] fun u => m + a * (u - v₀) := fun v hv => by
    filter_upwards [(show Continuous fun u : ℝ => |u - v₀| by fun_prop).continuousAt.eventually
      (gt_mem_nhds hv)] with u hu
    simp [f, hχone u hu.le]
  have hside : ∀ v, |v - v₀| < 4 * r → |f v - m| < 1 ∧
      (v ≠ v₀ → 0 < (f v - m) * (a * (v - v₀))) := by
    intro v hv
    obtain ⟨h1, h2, -, h3⟩ := hgood v hv
    have e0 : 0 ≤ χ v := Real.smoothTransition.nonneg _
    have e1 : χ v ≤ 1 := Real.smoothTransition.le_one _
    have hfe : f v - m = (1 - χ v) * (P.x v - m) + χ v * (a * (v - v₀)) := by simp only [f]; ring
    rw [hfe]
    constructor
    · rw [abs_lt] at h1 h2 ⊢
      rcases e0.eq_or_lt with h | h
      · rw [← h]; constructor <;> linarith
      · constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1.le (sub_nonneg.2 e1),
          mul_le_mul_of_nonneg_left h1.2.le (sub_nonneg.2 e1),
          mul_lt_mul_of_pos_left h2.1 h, mul_lt_mul_of_pos_left h2.2 h]
    · intro hne'
      have h4 := h3 hne'
      have h5 : 0 < a * (v - v₀) * (a * (v - v₀)) :=
        mul_self_pos.2 (mul_ne_zero hne (sub_ne_zero.2 hne'))
      rcases e0.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [mul_pos h h5, mul_nonneg (sub_nonneg.2 e1) h4.le]
  have hcont : ∀ v, |v - v₀| < 4 * r → ∀ k : ℤ, (f v < k ↔ P.x v < k) ∧ (k < f v ↔ k < P.x v) := by
    intro v hv k
    obtain ⟨h1, h2⟩ := hside v hv
    obtain ⟨g1, -, -, g2⟩ := hgood v hv
    rw [abs_lt] at h1 g1
    rcases lt_trichotomy k m with hk | rfl | hk
    · have : (k : ℝ) ≤ ((m - 1 : ℤ) : ℝ) := by exact_mod_cast (show k ≤ m - 1 by omega)
      push_cast at this
      constructor <;> constructor <;> intro <;> linarith
    · by_cases hne' : v = v₀
      · subst hne'; simp [f, hm]
      have h4 := h2 hne'
      have h5 := g2 hne'
      constructor <;> constructor <;> intro <;> nlinarith
    · have : ((m + 1 : ℤ) : ℝ) ≤ k := by exact_mod_cast (show m + 1 ≤ k by omega)
      push_cast at this
      constructor <;> constructor <;> intro <;> linarith
  have hiff : ∀ v, ∀ k : ℤ, (f v < k ↔ P.x v < k) ∧ (k < f v ↔ k < P.x v) := fun v k => by
    rcases lt_or_ge |v - v₀| (4 * r) with h | h
    · exact hcont v h k
    · rw [(hfar v (by linarith)).self_of_nhds]; exact ⟨Iff.rfl, Iff.rfl⟩
  have hout : ∀ v, v ∉ Ioo (0 : ℝ) 1 → 4 * r ≤ |v - v₀| := fun v hv => by
    by_contra h; exact hv (hgood v (not_le.1 h)).2.2.1
  have hcross : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ, P.x v = k → 0 < deriv P.x v * deriv f v := by
    intro v hv k hk
    rcases lt_or_ge |v - v₀| (4 * r) with h | h
    · have hkm : k = m := by
        have h1 := (hgood v h).1
        rw [hk, ← Int.cast_sub, ← Int.cast_abs] at h1
        have : |k - m| < 1 := by exact_mod_cast h1
        linarith [Int.abs_lt_one_iff.1 this]
      subst hkm
      obtain rfl : v = v₀ := by
        by_contra hne'
        have := (hgood v h).2.2.2 hne'
        rw [hk] at this; simp at this
      rw [(hlin v (by simpa using hr)).deriv_eq]
      have : deriv (fun u => (k : ℝ) + a * (u - v)) v = a :=
        ((((hasDerivAt_id v).sub_const v).const_mul a).const_add _).deriv.trans (mul_one a)
      rw [this]
      exact mul_self_pos.2 hne
    · rw [(hfar v (by linarith)).deriv_eq]
      exact mul_self_pos.2 (P.crossing v hv k hk).1
  have h0e : f =ᶠ[𝓝 0] P.x := hfar 0 (by linarith [hout 0 (by simp)])
  have h1e : f =ᶠ[𝓝 1] P.x := hfar 1 (by linarith [hout 1 (by simp)])
  have htend : ∀ c e : ℝ, Tendsto (fun τ : ℝ => c + e * τ) (𝓝 0) (𝓝 c) := fun c e =>
    Continuous.tendsto' (by fun_prop) 0 c (by simp)
  obtain ⟨Q, hQ1, hQ2, hQ⟩ := exists_of_half (a := P.first) (b := P.last) (f := f) (g := P.y)
    (fun v _ => hf.contDiffAt) (fun v _ => P.contDiff_y.contDiffAt) (by
      filter_upwards [(htend 0 1).eventually h0e, (htend 0 (-1)).eventually h0e] with τ h1 h2
      rw [zero_add, one_mul] at h1; rw [zero_add, neg_one_mul] at h2
      rw [h1, h2, P.x_neg]) (by
      filter_upwards [(htend 1 1).eventually h1e, (htend 1 (-1)).eventually h1e] with τ h1 h2
      rw [one_mul] at h1; rw [neg_one_mul, ← sub_eq_add_neg] at h2
      rw [h1, h2]
      have e1 := P.x_neg (1 - τ)
      have e2 := P.x_add_two (-(1 - τ))
      rw [show -(1 - τ) + 2 = 1 + τ by ring, e1] at e2
      linarith)
    (Eventually.of_forall P.y_neg) (Eventually.of_forall fun τ => by
      rw [← P.y_neg (1 - τ), ← P.y_periodic (-(1 - τ))]; ring_nf)
    (fun v hv => .inr (hP v hv).ne') (by rw [h0e.deriv_eq]; exact P.deriv_zero)
    (by rw [h1e.deriv_eq]; exact P.deriv_one)
    (fun v hv k hk => ⟨right_ne_zero_of_mul (hcross v hv k (le_antisymm
        (not_lt.1 fun h => ((hiff v k).2.2 h).ne' hk)
          (not_lt.1 fun h => ((hiff v k).1.2 h).ne hk))).ne',
      (hP v hv).ne'⟩)
    (fun v hv v' hv' he _ _ => hP.strictMonoOn.injOn hv hv' he)
  refine ⟨Q, r, ⟨hQ1.symm, hQ2.symm, ?_, ?_, fun v hv k => ?_, fun v hv k hk => ?_⟩,
    fun v hv => ?_, ⟨hr, ?_, ?_, hne, hra, fun v hv => ?_⟩⟩
  · rw [(hQ 0 (by simp)).1.deriv_eq, h0e.deriv_eq]; exact mul_self_pos.2 P.deriv_zero
  · rw [(hQ 1 (by simp)).1.deriv_eq, h1e.deriv_eq]; exact mul_self_pos.2 P.deriv_one
  · rw [(hQ v (Ioo_subset_Icc_self hv)).1.self_of_nhds]
    exact ⟨(hiff v k).1.symm, (hiff v k).2.symm⟩
  · rw [(hQ v (Ioo_subset_Icc_self hv)).1.deriv_eq]; exact hcross v hv k hk
  · rw [(hQ v (Ioo_subset_Icc_self hv)).2.deriv_eq]; exact hP v hv
  · by_contra h
    have := hout 0 (by simp)
    rw [zero_sub, abs_neg, abs_of_pos hv₀.1] at this; linarith
  · by_contra h
    have := hout 1 (by simp)
    rw [abs_of_pos (sub_pos.2 hv₀.2)] at this; linarith
  · rw [(hQ v (Ioo_subset_Icc_self (hgood v (by linarith)).2.2.1)).1.self_of_nhds,
      (hlin v hv).self_of_nhds]

end SymmetricLoop

end Canon.MarkedSurface

end
