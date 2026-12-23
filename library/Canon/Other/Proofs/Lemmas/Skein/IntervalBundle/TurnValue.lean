import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TurnForms
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.VerticalLine
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The angle of a framing against the fibre, doubled

A framing vector and a velocity with nonzero shadow have an angle against the fibre, measured in
the plane normal to the velocity. Doubled, it is a point of the circle that does not depend on a
direction of the fibre. It is continuous, is `1` on framings in the plane of the velocity and the
fibre, and is inverted when the velocity is reversed.
-/

noncomputable section

open Bundle Filter Function Module Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The point of the circle at twice the argument of a complex number. -/
def doubledAngle (z : ℂ) : Circle := Circle.exp (2 * z.arg)

/-- The doubled angle as the square of the unit complex number. -/
lemma coe_doubledAngle {z : ℂ} (hz : z ≠ 0) : (doubledAngle z : ℂ) = (z / ‖z‖) ^ 2 := by
  have h : z / ‖z‖ = Complex.exp (z.arg * Complex.I) :=
    (div_eq_iff (by simpa using hz)).2 (by rw [mul_comm, Complex.norm_mul_exp_arg_mul_I])
  rw [h, doubledAngle, Circle.coe_exp, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- A real number has doubled angle one. -/
@[simp] lemma doubledAngle_ofReal (x : ℝ) : doubledAngle x = 1 := by
  rcases le_or_gt 0 x with h | h
  · simp [doubledAngle, Complex.arg_ofReal_of_nonneg h]
  · simp [doubledAngle, Complex.arg_ofReal_of_neg h]

/-- A nonzero real factor keeps the doubled angle. -/
lemma doubledAngle_ofReal_mul {k : ℝ} (hk : k ≠ 0) (z : ℂ) :
    doubledAngle (k * z) = doubledAngle z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  refine Subtype.ext ?_
  rw [coe_doubledAngle (by simp [hk, hz]), coe_doubledAngle hz, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.ofReal_mul, mul_div_mul_comm, mul_pow, div_pow,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs, div_self (by simp [hk]), one_mul]

/-- Conjugation inverts the doubled angle. -/
lemma doubledAngle_conj (z : ℂ) :
    doubledAngle (starRingEnd ℂ z) = (doubledAngle z)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [doubledAngle]
  refine Subtype.ext ?_
  rw [Circle.coe_inv_eq_conj, coe_doubledAngle hz, coe_doubledAngle (by simpa using hz)]
  simp

/-- The point at twice the argument of a product is the product. -/
lemma doubledAngle_mul {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0) :
    doubledAngle (z * z') = doubledAngle z * doubledAngle z' := by
  refine Subtype.ext ?_
  rw [Circle.coe_mul, coe_doubledAngle hz, coe_doubledAngle hz',
    coe_doubledAngle (mul_ne_zero hz hz'), norm_mul, Complex.ofReal_mul, ← mul_pow,
    mul_div_mul_comm]

/-- On the unit circle it is twice the angle. -/
lemma doubledAngle_cos_add_sin (x : ℝ) :
    doubledAngle (Real.cos x + Real.sin x * Complex.I) = Circle.exp (2 * x) := by
  have h : (Real.cos x : ℂ) + Real.sin x * Complex.I = Circle.exp x := by
    rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h1 : ‖(Circle.exp x : ℂ)‖ = 1 := Circle.norm_coe _
  refine Subtype.ext ?_
  rw [h, coe_doubledAngle (Circle.coe_ne_zero _), h1, Complex.ofReal_one, div_one,
    Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- The doubled angle is continuous away from zero. -/
lemma continuousAt_doubledAngle {X : Type*} [TopologicalSpace X] {f : X → ℂ} {x : X}
    (hf : ContinuousAt f x) (h0 : f x ≠ 0) : ContinuousAt (fun y => doubledAngle (f y)) x := by
  have hc : ContinuousAt (fun y => (f y / (‖f y‖ : ℂ)) ^ 2) x :=
    (hf.div₀ (Complex.continuous_ofReal.continuousAt.comp hf.norm) (by simpa using h0)).pow 2
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hc.congr ?_)
  filter_upwards [hf.eventually_ne h0] with y hy
  exact (coe_doubledAngle hy).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

section Vector

variable [IsManifold J 1 M] {o : ManifoldOrientation J M} (w : TurnForms o) (x : M)
  {ξ v u : E'} {k : ℝ}

namespace TurnForms

/-- The components of `v`, up to a common factor, along the part of `u` normal to `ξ` and along
the normal to both. -/
def turnVector (ξ v u : E') : ℂ :=
  ⟨(w.gram x v u * w.gram x ξ ξ - w.gram x v ξ * w.gram x ξ u) / √(w.gram x ξ ξ),
    w.vol x ![ξ, u, v]⟩

/-- The volume is homogeneous in the first vector. -/
lemma vol_smul_fst (a b c : E') : w.vol x ![k • a, b, c] = k * w.vol x ![a, b, c] := by
  rw [show ![k • a, b, c] = update ![a, b, c] 0 (k • a) by funext i; fin_cases i <;> simp,
    (w.vol x).map_update_smul, show update ![a, b, c] 0 a = ![a, b, c] from update_eq_self 0 _,
    smul_eq_mul]

/-- The volume is homogeneous in the second vector. -/
lemma vol_smul_snd (a b c : E') : w.vol x ![a, k • b, c] = k * w.vol x ![a, b, c] := by
  rw [show ![a, k • b, c] = update ![a, b, c] 1 (k • b) by funext i; fin_cases i <;> simp,
    (w.vol x).map_update_smul, show update ![a, b, c] 1 b = ![a, b, c] from update_eq_self 1 _,
    smul_eq_mul]

/-- The turn vector is homogeneous in the fibre direction. -/
lemma turnVector_smul_fibre : w.turnVector x ξ v (k • u) = k * w.turnVector x ξ v u := by
  apply Complex.ext <;> simp [turnVector, vol_smul_snd]
  ring

/-- Reversing the velocity conjugates the turn vector. -/
lemma turnVector_neg : w.turnVector x (-ξ) v u = starRingEnd ℂ (w.turnVector x ξ v u) := by
  have h := w.vol_smul_fst x (k := -1) ξ u v
  simp only [neg_smul, one_smul] at h
  apply Complex.ext <;> simp [turnVector, h]

/-- A positive factor of the velocity scales the turn vector. -/
lemma turnVector_smul_velocity (hk : 0 < k) :
    w.turnVector x (k • ξ) v u = k * w.turnVector x ξ v u := by
  apply Complex.ext <;> simp [turnVector, vol_smul_fst]
  rw [← mul_assoc k k, Real.sqrt_mul (mul_self_nonneg k), Real.sqrt_mul_self hk.le]
  field_simp

/-- A vector in the plane of the velocity and the fibre has no component along the normal. -/
lemma turnVector_plane (a b : ℝ) : (w.turnVector x ξ (a • ξ + b • u) u).im = 0 := by
  simp only [turnVector]
  refine (w.vol x).map_linearDependent _ fun h => ?_
  have := Fintype.linearIndependent_iff.1 h ![a, b, -1]
    (by simp [Fin.sum_univ_three]; abel) 2
  simp at this

/-- The inner product is strictly below the product of the lengths of independent vectors. -/
lemma gram_sq_lt (h : LinearIndependent ℝ ![ξ, u]) :
    0 < w.gram x u u * w.gram x ξ ξ - w.gram x ξ u * w.gram x ξ u := by
  have hg := w.gram_pos x ξ (h.ne_zero (0 : Fin 2))
  set c := w.gram x ξ u / w.gram x ξ ξ
  have hne : u - c • ξ ≠ 0 := fun h0 => by
    have := LinearIndependent.pair_iff.1 h (-c) 1 (by rw [← h0]; module)
    simp at this
  have e : w.gram x (u - c • ξ) (u - c • ξ) * w.gram x ξ ξ =
      w.gram x u u * w.gram x ξ ξ - w.gram x ξ u * w.gram x ξ u := by
    simp [w.gram_comm x u ξ, c]
    field_simp
    ring
  exact e ▸ mul_pos (w.gram_pos x _ hne) hg

/-- Where velocity and framing are independent and the velocity is off the fibre, the vector is
nonzero. -/
lemma turnVector_ne_zero (hξu : LinearIndependent ℝ ![ξ, u]) (hξv : LinearIndependent ℝ ![ξ, v]) :
    w.turnVector x ξ v u ≠ 0 := by
  intro h0
  have hre : (w.turnVector x ξ v u).re = 0 := by rw [h0]; rfl
  have him : (w.turnVector x ξ v u).im = 0 := by rw [h0]; rfl
  simp only [turnVector] at hre him
  have hd : ¬LinearIndependent ℝ ![ξ, u, v] := fun h => w.vol_ne_zero x h him
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, a • ξ + b • u = v := by
    rw [← Submodule.mem_span_pair]
    by_contra hn
    refine hd ?_
    have := linearIndependent_finSnoc.2 ⟨hξu, (show v ∉ Submodule.span ℝ (range ![ξ, u]) by
      rwa [Matrix.range_cons_cons_empty])⟩
    rwa [show ![ξ, u, v] = Fin.snoc ![ξ, u] v by funext j; fin_cases j <;> rfl]
  have hg := w.gram_pos x ξ (hξu.ne_zero (0 : Fin 2))
  have hb : b = 0 := by
    rw [div_eq_zero_iff, or_iff_left (Real.sqrt_pos.2 hg).ne'] at hre
    simp [w.gram_comm x u ξ] at hre
    have hpos := w.gram_sq_lt x hξu
    have : b * (w.gram x u u * w.gram x ξ ξ - w.gram x ξ u * w.gram x ξ u) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  subst hb
  have := LinearIndependent.pair_iff.1 hξv a (-1) (by simp)
  simp at this

end TurnForms

end Vector

variable [IsManifold J ∞ M] {o : ManifoldOrientation J M} {w : TurnForms o} {p : M → F}
  {x : M} {ξ v : E'} {k : ℝ}

variable (I) in
/-- Twice the angle of `v` against the fibre in the plane normal to `ξ`. -/
def turnValue (w : TurnForms o) (p : M → F) (x : M) (ξ v : E') : Circle :=
  doubledAngle (w.turnVector x ξ v (verticalVector I J p x))

/-- A positive factor of the velocity keeps the doubled angle. -/
lemma turnValue_smul_velocity (hk : 0 < k) :
    turnValue I w p x (k • ξ) v = turnValue I w p x ξ v := by
  rw [turnValue, turnValue, w.turnVector_smul_velocity x hk, doubledAngle_ofReal_mul hk.ne']

/-- Reversing the velocity inverts the doubled angle. -/
lemma turnValue_neg : turnValue I w p x (-ξ) v = (turnValue I w p x ξ v)⁻¹ := by
  rw [turnValue, turnValue, w.turnVector_neg x, doubledAngle_conj]

variable [FiniteDimensional ℝ E]

/-- A framing whose shadow is along that of the velocity is at the angle zero. -/
lemma turnValue_eq_one (hp : IsLineFibred I J p) {a : ℝ}
    (hv : differential J I p x v = a • differential J I p x ξ) :
    turnValue I w p x ξ v = 1 := by
  obtain ⟨b, hb⟩ := hp.exists_smul_eq (hp.verticalVector_ne_zero x)
    (hp.differential_verticalVector x) (v := v - a • ξ) (by simp [hv])
  have hv' : v = a • ξ + b • verticalVector I J p x := by rw [hb]; abel
  rw [turnValue, hv']
  set z := w.turnVector x ξ (a • ξ + b • verticalVector I J p x) (verticalVector I J p x) with hz
  rw [show z = (z.re : ℂ) from Complex.ext rfl (by simpa [hz] using w.turnVector_plane x a b)]
  exact doubledAngle_ofReal _

/-- A framing independent of a velocity with moving shadow has a nonzero turn vector. -/
lemma turnVector_verticalVector_ne_zero (hp : IsLineFibred I J p)
    (hξ : differential J I p x ξ ≠ 0) (hv : LinearIndependent ℝ ![ξ, v]) :
    w.turnVector x ξ v (verticalVector I J p x) ≠ 0 := by
  refine w.turnVector_ne_zero x (LinearIndependent.pair_iff.2 fun a b h => ?_) hv
  have h1 := congrArg (differential J I p x) h
  rw [map_add, map_smul, map_smul, hp.differential_verticalVector, smul_zero, add_zero,
    map_zero] at h1
  obtain rfl := (smul_eq_zero.1 h1).resolve_right hξ
  exact ⟨rfl, (smul_eq_zero.1 (by simpa using h)).resolve_right (hp.verticalVector_ne_zero x)⟩

section Continuity

variable {X : Type*} [TopologicalSpace X] {q₀ : X} {b : X → M} {a c d : X → E'}

/-- The Gram form of moving vectors at moving points is continuous. -/
lemma continuousAt_gram (w : TurnForms o) (hb : ContinuousAt b q₀) (ha : ContinuousAt a q₀)
    (hc : ContinuousAt c q₀) : ContinuousAt (fun q => w.gram (b q)
      (tangentCoordChange J (b q₀) (b q) (b q) (a q))
      (tangentCoordChange J (b q₀) (b q) (b q) (c q))) q₀ := by
  let e := finBasis ℝ E'
  have h : ∀ q, w.gram (b q) (tangentCoordChange J (b q₀) (b q) (b q) (a q))
      (tangentCoordChange J (b q₀) (b q) (b q) (c q)) =
      ∑ i, ∑ j, e.coord i (a q) * (e.coord j (c q) *
        w.gram (b q) (tangentCoordChange J (b q₀) (b q) (b q) (e i))
          (tangentCoordChange J (b q₀) (b q) (b q) (e j))) := fun q => by
    generalize tangentCoordChange J (b q₀) (b q) (b q) = T
    conv_lhs => rw [← e.sum_repr (a q), ← e.sum_repr (c q)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, Basis.coord_apply]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      ring)
  simp only [h]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact ((e.coord i).continuous_of_finiteDimensional.continuousAt.comp ha).mul
    (((e.coord j).continuous_of_finiteDimensional.continuousAt.comp hc).mul
      ((w.continuousAt_gram (b q₀) (e i) (e j)).comp hb))

/-- The volume of moving vectors at moving points is continuous. -/
lemma continuousAt_vol (w : TurnForms o) (hb : ContinuousAt b q₀) (ha : ContinuousAt a q₀)
    (hc : ContinuousAt c q₀) (hd : ContinuousAt d q₀) : ContinuousAt (fun q => w.vol (b q)
      ![tangentCoordChange J (b q₀) (b q) (b q) (a q),
        tangentCoordChange J (b q₀) (b q) (b q) (c q),
        tangentCoordChange J (b q₀) (b q) (b q) (d q)]) q₀ := by
  let e := finBasisOfFinrankEq ℝ E' w.finrank_eq
  let T : X → E' →ₗ[ℝ] E' := fun q => (tangentCoordChange J (b q₀) (b q) (b q)).toLinearMap
  have h : ∀ q, w.vol (b q) ![T q (a q), T q (c q), T q (d q)] =
      e.det ![a q, c q, d q] * w.vol (b q) fun i => T q (e i) := fun q => by
    have h1 := congrArg (fun f : E' [⋀^Fin 3]→ₗ[ℝ] ℝ => f ![a q, c q, d q])
      (((w.vol (b q)).compLinearMap (T q)).eq_smul_basis_det e)
    simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at h1
    rw [mul_comm]
    refine Eq.trans ?_ h1
    congr 1; funext i; fin_cases i <;> rfl
  refine (ContinuousAt.congr (f := fun q => e.det ![a q, c q, d q] *
    w.vol (b q) fun i => T q (e i)) ?_ (.of_forall fun q => (h q).symm))
  refine ContinuousAt.mul ?_ ((w.continuousAt_vol (b q₀) e).comp hb)
  simp only [Basis.det_apply]
  have hm : ∀ i j, ContinuousAt (fun q => e.coord i (![a q, c q, d q] j)) q₀ := fun i j =>
    (e.coord i).continuous_of_finiteDimensional.continuousAt.comp (by fin_cases j <;> assumption)
  exact (Continuous.matrix_det continuous_id).continuousAt.comp
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hm i j)

variable [IsManifold I ∞ F] {P Q : X → TangentBundle J M}

/-- Near a parameter some real multiples, nowhere zero and common to all framings, make the
vectors continuous in the velocity and the framing. -/
theorem exists_continuousAt_smul_turnVector (hp : IsLineFibred I J p) (w : TurnForms o)
    (hP : ContinuousAt P q₀)
    (hξ : differential J I p (P q₀).proj (P q₀).2 ≠ 0) :
    ∃ k : X → ℝ, (∀ᶠ q in 𝓝 q₀, k q ≠ 0) ∧ ∀ Q : X → TangentBundle J M, ContinuousAt Q q₀ →
      (∀ q, (Q q).proj = (P q).proj) → ContinuousAt (fun q => (k q : ℂ) *
        w.turnVector (P q).proj (P q).2 (Q q).2
          (verticalVector I J p (P q).proj)) q₀ := by
  obtain ⟨hb, ha⟩ := (FiberBundle.continuousAt_totalSpace E' P).1 hP
  set b : X → M := fun q => (P q).proj
  set a : X → E' := fun q => tangentCoordChange J (b q) (b q₀) (b q) (P q).2
  have ha' : ContinuousAt a q₀ := ha
  obtain ⟨d, hd, hdy⟩ := hp.exists_continuousAt_vertical (b q₀)
  have hd' : ContinuousAt (fun q => d (b q)) q₀ := hd.comp hb
  let T : X → E' →L[ℝ] E' := fun q => tangentCoordChange J (b q₀) (b q) (b q)
  have hex : ∀ᶠ q in 𝓝 q₀, ∃ k : ℝ, k ≠ 0 ∧ T q (d (b q)) = k • verticalVector I J p (b q) :=
    (hb.eventually hdy).mono fun q hq => hq.2
  classical
  let k : X → ℝ := fun q =>
    if h : ∃ k : ℝ, k ≠ 0 ∧ T q (d (b q)) = k • verticalVector I J p (b q) then h.choose else 1
  have hk : ∀ᶠ q in 𝓝 q₀, k q ≠ 0 ∧ T q (d (b q)) = k q • verticalVector I J p (b q) :=
    hex.mono fun q hq => by simpa only [k, dif_pos hq] using hq.choose_spec
  refine ⟨k, hk.mono fun q hq => hq.1, fun Q hQ hPQ => ?_⟩
  set c : X → E' := fun q => tangentCoordChange J (b q) (b q₀) (b q) (Q q).2
  have hc' : ContinuousAt c q₀ :=
    ((FiberBundle.continuousAt_totalSpace E' Q).1 hQ).2.congr (.of_forall fun q => by
      show tangentCoordChange J (Q q).proj (Q q₀).proj (Q q).proj (Q q).2 = _
      rw [hPQ, hPQ])
  have hsrc : ∀ᶠ q in 𝓝 q₀, b q ∈ (chartAt H' (b q₀)).source :=
    hb.preimage_mem_nhds ((chartAt H' _).open_source.mem_nhds (mem_chart_source H' _))
  have hT : ∀ᶠ q in 𝓝 q₀, T q (a q) = (P q).2 ∧ T q (c q) = (Q q).2 :=
    hsrc.mono fun q hq => ⟨tangentCoordChange_symm hq (mem_chart_source H' _) _,
      tangentCoordChange_symm hq (mem_chart_source H' _) _⟩
  have hg : ∀ {f g : X → E'}, ContinuousAt f q₀ → ContinuousAt g q₀ → ContinuousAt (fun q =>
      w.gram (b q) (T q (f q)) (T q (g q))) q₀ := fun hf hg =>
    continuousAt_gram w hb hf hg
  refine ContinuousAt.congr (f := fun q => w.turnVector (b q) (T q (a q))
    (T q (c q)) (T q (d (b q)))) ?_ ?_
  · refine Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (f := fun q =>
      ((_ : ℝ), (_ : ℝ))) (ContinuousAt.prodMk ?_ ?_)
    · refine (((hg hc' hd').mul (hg ha' ha')).sub ((hg hc' ha').mul (hg ha' hd'))).div
        (Real.continuous_sqrt.continuousAt.comp (hg ha' ha')) ?_
      refine (Real.sqrt_pos.2 (w.gram_pos _ _ ?_)).ne'
      intro h0
      rw [show T q₀ (a q₀) = (P q₀).2 from hT.self_of_nhds.1] at h0
      exact hξ (by rw [h0, map_zero])
    · exact continuousAt_vol w hb ha' hd' hc'
  · filter_upwards [hT, hk] with q hq hkq
    rw [hkq.2]
    erw [TurnForms.turnVector_smul_fibre]
    rw [hq.1, hq.2]

/-- The doubled angle is continuous in the velocity and the framing. -/
theorem continuousAt_turnValue (hp : IsLineFibred I J p) (w : TurnForms o)
    (hP : ContinuousAt P q₀)
    (hQ : ContinuousAt Q q₀) (hPQ : ∀ q, (Q q).proj = (P q).proj)
    (hξ : differential J I p (P q₀).proj (P q₀).2 ≠ 0)
    (hv : LinearIndependent ℝ (M := E') ![((P q₀).2 : E'), ((Q q₀).2 : E')]) :
    ContinuousAt (fun q => turnValue I w p (P q).proj (P q).2 (Q q).2)
      q₀ := by
  obtain ⟨k, hk, hz⟩ := exists_continuousAt_smul_turnVector hp w hP hξ
  refine (continuousAt_doubledAngle (hz Q hQ hPQ)
    (mul_ne_zero (Complex.ofReal_ne_zero.2 hk.self_of_nhds)
      (turnVector_verticalVector_ne_zero hp hξ hv))).congr ?_
  filter_upwards [hk] with q hq
  exact doubledAngle_ofReal_mul hq _

end Continuity

end Canon.Skein
