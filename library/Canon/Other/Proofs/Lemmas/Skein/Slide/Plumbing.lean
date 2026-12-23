import Canon.Other.Proofs.Lemmas.Skein.Tubular.Radius
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Plumbing two tubes

Two tubes whose middles meet in one point, where the tubes are one map with the length of each
across the other, give together a map of coordinates `((a, c), b)`, of two lengths and a height,
defined near the two axes modulo the integers. On a thin cross it is smooth with positive
determinant, injective modulo the integers, and within any given neighbourhood of the middles.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Slide

/-- The signed distance to the nearest integer. -/
def nearInt (x : ℝ) : ℝ := x - round x

/-- The signed distance is at most a half. -/
lemma abs_nearInt_le (x : ℝ) : |nearInt x| ≤ 1 / 2 := abs_sub_round x

/-- The signed distance has period one. -/
lemma nearInt_add_intCast (x : ℝ) (k : ℤ) : nearInt (x + k) = nearInt x := by
  simp [nearInt]

/-- Near an integer the signed distance is the difference with it. -/
lemma nearInt_of_abs_sub_lt {x : ℝ} {k : ℤ} (h : |x - k| < 1 / 2) : nearInt x = x - k := by
  rw [nearInt, show round x = k from round_eq_iff.2 ⟨by linarith [(abs_lt.1 h).1],
    by linarith [(abs_lt.1 h).2]⟩]

/-- An integer has signed distance zero. -/
lemma nearInt_eq_zero_of_sub {x : ℝ} {k : ℤ} (h : x = k) : nearInt x = 0 := by
  simp [nearInt, h]

/-- The negative of an integer has signed distance zero. -/
lemma nearInt_neg_eq_zero {x : ℝ} (h : nearInt x = 0) : nearInt (-x) = 0 :=
  nearInt_eq_zero_of_sub (k := -round x) (by rw [nearInt] at h; push_cast; linarith)

/-- Off the half integers the signed distance is locally a translation. -/
lemma eventually_nearInt_eq {x : ℝ} (h : |nearInt x| < 1 / 2) :
    ∀ᶠ y in 𝓝 x, nearInt y = y - round x := by
  filter_upwards [(isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
    continuous_const).mem_nhds (show |x - (round x : ℝ)| < 1 / 2 from h)] with y hy
  exact nearInt_of_abs_sub_lt hy

/-- The determinant of the images of the three coordinate vectors. -/
def coordDet (D : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Matrix.det !![D ((1, 0), 0) 0, D ((0, 1), 0) 0, D ((0, 0), 1) 0;
    D ((1, 0), 0) 1, D ((0, 1), 0) 1, D ((0, 0), 1) 1;
    D ((1, 0), 0) 2, D ((0, 1), 0) 2, D ((0, 0), 1) 2]

/-- The determinant of the frame of a tube: along, across along the framing, and third. -/
def tubeDet (D : ℝ × (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Matrix.det !![D (1, 0) 0, D (0, ![1, 0]) 0, D (0, ![0, 1]) 0;
    D (1, 0) 1, D (0, ![1, 0]) 1, D (0, ![0, 1]) 1;
    D (1, 0) 2, D (0, ![1, 0]) 2, D (0, ![0, 1]) 2]

/-- The first arm: length, then height along the framing, then the other length turned back. -/
def armFst (k : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ × (Fin 2 → ℝ) := (p.1.1, ![p.2, -(p.1.2 - k)])

/-- The second arm: length, then height along the framing, then the other length. -/
def armSnd (k : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ × (Fin 2 → ℝ) := (p.1.2, ![p.2, p.1.1 - k])

/-- The first arm is smooth. -/
lemma contDiff_armFst (k : ℝ) : ContDiff ℝ ∞ (armFst k) :=
  (contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_snd
    · exact ((contDiff_snd.comp contDiff_fst).sub contDiff_const).neg)

/-- The second arm is smooth. -/
lemma contDiff_armSnd (k : ℝ) : ContDiff ℝ ∞ (armSnd k) :=
  (contDiff_snd.comp contDiff_fst).prodMk (contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_snd
    · exact (contDiff_fst.comp contDiff_fst).sub contDiff_const)

/-- Two tubes that meet in one square, where each is the other turned. -/
structure IsPlumbed (ψ₁ ψ₂ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth₁ : ContDiff ℝ ∞ ψ₁
  smooth₂ : ContDiff ℝ ∞ ψ₂
  periodic₁ : ∀ t w, ψ₁ (t + 1, w) = ψ₁ (t, w)
  periodic₂ : ∀ t w, ψ₂ (t + 1, w) = ψ₂ (t, w)
  pos₁ : ∀ t, 0 < tubeDet (fderiv ℝ ψ₁ (t, 0))
  pos₂ : ∀ t, 0 < tubeDet (fderiv ℝ ψ₂ (t, 0))
  injective₁ : ∀ s t, ψ₁ (s, 0) = ψ₁ (t, 0) → ∃ k : ℤ, t = s + k
  injective₂ : ∀ s t, ψ₂ (s, 0) = ψ₂ (t, 0) → ∃ k : ℤ, t = s + k
  meet : ∀ s t, ψ₁ (s, 0) = ψ₂ (t, 0) → nearInt s = 0 ∧ nearInt t = 0
  agree : ∃ δ > 0, ∀ a c b : ℝ, |a| < δ → |c| < δ → |b| < δ →
    ψ₁ (a, ![b, -c]) = ψ₂ (c, ![b, a])

/-- The plumbing of two tubes on the coordinates near the axes. -/
def plumb (ψ₁ ψ₂ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)) (δ : ℝ) (p : (ℝ × ℝ) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  if |nearInt p.1.2| < δ then ψ₁ (p.1.1, ![p.2, -nearInt p.1.2])
  else ψ₂ (p.1.2, ![p.2, nearInt p.1.1])

/-- The thin cross about the axes modulo the integers. -/
def plumbDomain (δ : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | (|nearInt p.1.1| < δ ∨ |nearInt p.1.2| < δ) ∧ |p.2| < δ}

/-- A continuous positive periodic quantity of the middle is positive on a thin tube. -/
lemma exists_pos_near {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × W → ℝ} (hf : Continuous f) (hp : ∀ t w, f (t + 1, w) = f (t, w))
    (h : ∀ t, 0 < f (t, 0)) : ∃ ε > 0, ∀ t w, ‖w‖ ≤ ε → 0 < f (t, w) := by
  have hev : ∀ᶠ w in 𝓝 (0 : W), ∀ t ∈ Icc (0 : ℝ) 1, 0 < f (t, w) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (hf.comp (continuous_snd.prodMk continuous_fst)).continuousAt.eventually_const_lt (h t)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r / 2, half_pos hr, fun t w hw => ?_⟩
  obtain ⟨t', ht, e⟩ := (show Function.Periodic (fun t => f (t, w)) 1 from fun t => hp t w)
    |>.exists_mem_Ico₀ one_pos t
  exact e ▸ hr' (by rw [dist_zero_right]; linarith) t' (Ico_subset_Icc_self ht)

/-- The derivative of a periodic tube is periodic. -/
lemma periodic_fderiv_tube {ψ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hp : ∀ t w, ψ (t + 1, w) = ψ (t, w))
    (t : ℝ) (w : Fin 2 → ℝ) : fderiv ℝ ψ (t + 1, w) = fderiv ℝ ψ (t, w) := by
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := ψ) (x := (t, w)) ((1 : ℝ), (0 : Fin 2 → ℝ))
  rw [show (fun x : ℝ × (Fin 2 → ℝ) => ψ (x + (1, 0))) = ψ from
    funext fun x => by
      show ψ (x.1 + 1, x.2 + 0) = ψ x
      rw [add_zero]
      exact hp x.1 x.2] at h
  simpa using h.symm

/-- The frame determinant of a smooth tube is continuous. -/
lemma continuous_tubeDet {ψ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous fun z => tubeDet (fderiv ℝ ψ z) := by
  have h : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  simp only [tubeDet, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.cons_val_fin_one]
  fun_prop

/-- A linear map with positive frame determinant is injective. -/
lemma injective_of_tubeDet {D : ℝ × (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h : tubeDet D ≠ 0) :
    Function.Injective D := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : v = v.1 • ((1 : ℝ), (0 : Fin 2 → ℝ)) + v.2 0 • ((0 : ℝ), ![1, 0]) +
      v.2 1 • ((0 : ℝ), ![0, 1]) := by
    refine Prod.ext (by simp) (funext fun i => ?_)
    fin_cases i <;> simp
  rw [hv', map_add, map_add, map_smul, map_smul, map_smul] at hv
  have hc : Matrix.mulVec !![D (1, 0) 0, D (0, ![1, 0]) 0, D (0, ![0, 1]) 0;
      D (1, 0) 1, D (0, ![1, 0]) 1, D (0, ![0, 1]) 1;
      D (1, 0) 2, D (0, ![1, 0]) 2, D (0, ![0, 1]) 2] ![v.1, v.2 0, v.2 1] = 0 := by
    funext i
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) hv
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] at this ⊢ <;> linarith
  have := Matrix.eq_zero_of_mulVec_eq_zero h hc
  refine Prod.ext (by simpa using congrFun this 0) (funext fun i => ?_)
  fin_cases i
  · simpa using congrFun this 1
  · simpa using congrFun this 2

/-- The first arm keeps the determinant of the frames. -/
lemma coordDet_comp_armFst {ψ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiff ℝ ∞ ψ) (k : ℝ)
    (p : (ℝ × ℝ) × ℝ) :
    coordDet (fderiv ℝ (ψ ∘ armFst k) p) = tubeDet (fderiv ℝ ψ (armFst k p)) := by
  have hd : HasFDerivAt (armFst k)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        (ContinuousLinearMap.pi ![ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ,
          -((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))])) p :=
    (hasFDerivAt_fst.fst).prodMk (hasFDerivAt_pi.2 fun i => by
      fin_cases i
      · exact hasFDerivAt_snd
      · exact (hasFDerivAt_fst.snd.sub_const _).neg)
  rw [((hψ.differentiable (by simp) _).hasFDerivAt.comp p hd).fderiv]
  have hvec : ∀ v : (ℝ × ℝ) × ℝ, (ContinuousLinearMap.pi ![ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ,
      -((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))]) v =
      ![v.2, -v.1.2] := fun v => funext fun i => by fin_cases i <;> simp
  have h00 : (![0, 0] : Fin 2 → ℝ) = 0 := funext fun i => by fin_cases i <;> rfl
  have hneg : fderiv ℝ ψ (armFst k p) (0, ![0, -1]) =
      -fderiv ℝ ψ (armFst k p) (0, ![0, 1]) := by
    rw [← map_neg]; simp
  simp [coordDet, tubeDet, Matrix.det_fin_three, hvec, h00, hneg]
  ring

/-- The second arm keeps the determinant of the frames. -/
lemma coordDet_comp_armSnd {ψ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiff ℝ ∞ ψ) (k : ℝ)
    (p : (ℝ × ℝ) × ℝ) :
    coordDet (fderiv ℝ (ψ ∘ armSnd k) p) = tubeDet (fderiv ℝ ψ (armSnd k p)) := by
  have hd : HasFDerivAt (armSnd k)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        (ContinuousLinearMap.pi ![ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ,
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)])) p :=
    (hasFDerivAt_fst.snd).prodMk (hasFDerivAt_pi.2 fun i => by
      fin_cases i
      · exact hasFDerivAt_snd
      · exact hasFDerivAt_fst.fst.sub_const _)
  rw [((hψ.differentiable (by simp) _).hasFDerivAt.comp p hd).fderiv]
  have hvec : ∀ v : (ℝ × ℝ) × ℝ, (ContinuousLinearMap.pi ![ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ,
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)]) v =
      ![v.2, v.1.1] := fun v => funext fun i => by fin_cases i <;> simp
  have h00 : (![0, 0] : Fin 2 → ℝ) = 0 := funext fun i => by fin_cases i <;> rfl
  simp [coordDet, tubeDet, Matrix.det_fin_three, hvec, h00]
  ring

/-- A tube is injective and immersed with positive frames on some radius. -/
lemma exists_tubeRadius {ψ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)} (hψ : ContDiff ℝ ∞ ψ)
    (hp : ∀ t w, ψ (t + 1, w) = ψ (t, w)) (hi : ∀ s t, ψ (s, 0) = ψ (t, 0) → ∃ k : ℤ, t = s + k)
    (hd : ∀ t, 0 < tubeDet (fderiv ℝ ψ (t, 0))) :
    ∃ ε > 0, (∀ t w, ‖w‖ ≤ ε → 0 < tubeDet (fderiv ℝ ψ (t, w))) ∧
      ∀ t t' w w', ‖w‖ ≤ ε → ‖w'‖ ≤ ε → ψ (t, w) = ψ (t', w') →
        w = w' ∧ ∃ k : ℤ, t' = t + k := by
  obtain ⟨ε₀, hε₀, hdet⟩ := exists_pos_near (f := fun z => tubeDet (fderiv ℝ ψ z))
    (continuous_tubeDet hψ) (fun t w => by rw [periodic_fderiv_tube hp]) hd
  obtain ⟨ε, hε, h⟩ := exists_radius (I := 𝓡 3) (n := 1) (W := Fin 2 → ℝ)
    (G := fun _ z => ψ (z.1.2, z.2))
    (fun _ => (hψ.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contMDiff)
    (fun _ p w => hp p.2 w) (fun u _ i j s t e => ⟨Subsingleton.elim _ _, hi s t e⟩)
    (fun u _ _ t => by
      rw [differential, mfderiv_eq_fderiv]
      exact injective_of_tubeDet (hdet t 0 (by simp [hε₀.le])).ne')
  refine ⟨min ε ε₀, lt_min hε hε₀, fun t w hw => hdet t w (hw.trans (min_le_right _ _)),
    fun t t' w w' hw hw' e => ((h 0 (left_mem_Icc.2 zero_le_one)).2 0 0 t t' w w'
      (hw.trans (min_le_left _ _)) (hw'.trans (min_le_left _ _)) e).2⟩

/-- The norm of a pair is bounded by those of its entries. -/
lemma norm_pair_le {b c δ : ℝ} (hb : |b| ≤ δ) (hc : |c| ≤ δ) : ‖(![b, c] : Fin 2 → ℝ)‖ ≤ δ :=
  (pi_norm_le_iff_of_nonneg ((abs_nonneg b).trans hb)).2 fun i => by fin_cases i <;> simp [hb, hc]

namespace IsPlumbed

variable {ψ₁ ψ₂ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)} (h : IsPlumbed ψ₁ ψ₂)
include h

/-- The first tube has every integer as a period. -/
lemma periodic₁_int (t : ℝ) (k : ℤ) (w : Fin 2 → ℝ) : ψ₁ (t + k, w) = ψ₁ (t, w) := by
  simpa using (show Function.Periodic (fun t => ψ₁ (t, w)) 1 from fun t => h.periodic₁ t w).int_mul
    k t

/-- The second tube has every integer as a period. -/
lemma periodic₂_int (t : ℝ) (k : ℤ) (w : Fin 2 → ℝ) : ψ₂ (t + k, w) = ψ₂ (t, w) := by
  simpa using (show Function.Periodic (fun t => ψ₂ (t, w)) 1 from fun t => h.periodic₂ t w).int_mul
    k t

/-- Thin tubes meet only near the meeting point of the middles. -/
lemma exists_meet {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > 0, ∀ s t w w', ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ →
    ψ₁ (s, w) = ψ₂ (t, w') → |nearInt s| < δ ∧ |nearInt t| < δ := by
  have hev : ∀ᶠ σ in 𝓝 ((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)),
      ∀ q ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2),
        δ ≤ max |q.1| |q.2| → ψ₁ (q.1, σ.1) ≠ ψ₂ (q.2, σ.2) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq => ?_
    by_cases hq' : δ / 2 < max |q.1| |q.2|
    · have hne : ψ₁ (q.1, 0) ≠ ψ₂ (q.2, 0) := fun e => by
        obtain ⟨a, b⟩ := h.meet _ _ e
        have key : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), nearInt x = 0 → x = 0 := by
          intro x hx h0
          have hr : (round x : ℝ) = x := by rw [nearInt] at h0; linarith
          obtain ⟨x1, x2⟩ := hx
          have e1 : ((-1 : ℤ) : ℝ) < (round x : ℝ) := by push_cast; linarith
          have e2 : (round x : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
          have := Int.cast_lt.1 e1
          have := Int.cast_lt.1 e2
          rw [← hr, show round x = 0 by omega, Int.cast_zero]
        rw [key _ hq.1 a, key _ hq.2 b] at hq'
        simp at hq'
        linarith
      have ho : IsOpen {z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ × ℝ |
          ψ₁ (z.2.1, z.1.1) ≠ ψ₂ (z.2.2, z.1.2)} :=
        isOpen_ne_fun (h.smooth₁.continuous.comp (by fun_prop))
          (h.smooth₂.continuous.comp (by fun_prop))
      filter_upwards [ho.mem_nhds (show (((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)), q) ∈ _ from hne)]
        with z hz _ using hz
    · have ho : IsOpen {z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ × ℝ | max |z.2.1| |z.2.2| < δ} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhds (show (((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)), q) ∈ _ from
        (not_lt.1 hq').trans_lt (by linarith))] with z hz hle using absurd hle (not_le.2 hz)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r / 2, half_pos hr, fun s t w w' hw hw' e => ?_⟩
  by_contra hc
  refine hr' (y := (w, w')) ?_ (nearInt s, nearInt t)
    ⟨abs_le.1 (abs_nearInt_le s), abs_le.1 (abs_nearInt_le t)⟩ ?_ ?_
  · rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact (max_le hw hw').trans_lt (by linarith)
  · by_contra hm
    exact hc (max_lt_iff.1 (not_le.1 hm))
  · have e1 := h.periodic₁_int (nearInt s) (round s) w
    have e2 := h.periodic₂_int (nearInt t) (round t) w'
    rw [nearInt, sub_add_cancel] at e1 e2
    exact e1.symm.trans (e.trans e2)

/-- The facts of the plumbing on a thin cross, within a given open neighbourhood of the middles. -/
theorem exists_plumb {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hU₁ : ∀ t, ψ₁ (t, 0) ∈ U)
    (hU₂ : ∀ t, ψ₂ (t, 0) ∈ U) :
    ∃ δ₀ > 0, δ₀ ≤ 1 / 4 ∧ ∀ δ ∈ Ioc 0 δ₀,
      ContDiffOn ℝ ∞ (plumb ψ₁ ψ₂ δ) (plumbDomain δ) ∧
      (∀ p ∈ plumbDomain δ, 0 < coordDet (fderiv ℝ (plumb ψ₁ ψ₂ δ) p)) ∧
      (∀ p ∈ plumbDomain δ, plumb ψ₁ ψ₂ δ p ∈ U) ∧
      (∀ p ∈ plumbDomain δ, ∀ p' ∈ plumbDomain δ, plumb ψ₁ ψ₂ δ p = plumb ψ₁ ψ₂ δ p' →
        p.2 = p'.2 ∧ nearInt (p'.1.1 - p.1.1) = 0 ∧ nearInt (p'.1.2 - p.1.2) = 0) ∧
      ∀ p : (ℝ × ℝ) × ℝ, |p.2| < δ →
        (|nearInt p.1.2| < δ → plumb ψ₁ ψ₂ δ p = ψ₁ (p.1.1, ![p.2, -nearInt p.1.2])) ∧
        (|nearInt p.1.1| < δ → plumb ψ₁ ψ₂ δ p = ψ₂ (p.1.2, ![p.2, nearInt p.1.1])) := by
  obtain ⟨ε₁, hε₁, hd₁, hi₁⟩ := exists_tubeRadius h.smooth₁ h.periodic₁ h.injective₁ h.pos₁
  obtain ⟨ε₂, hε₂, hd₂, hi₂⟩ := exists_tubeRadius h.smooth₂ h.periodic₂ h.injective₂ h.pos₂
  obtain ⟨δa, hδa, hag⟩ := h.agree
  have near : ∀ {ψ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ ψ →
      (∀ t w, ψ (t + 1, w) = ψ (t, w)) → (∀ t, ψ (t, 0) ∈ U) →
      ∃ ε > 0, ∀ t w, ‖w‖ ≤ ε → ψ (t, w) ∈ U := by
    intro ψ hψ hp hm
    have hev : ∀ᶠ w in 𝓝 (0 : Fin 2 → ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ψ (t, w) ∈ U :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
        ((hψ.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt).eventually_mem
          (hU.mem_nhds (hm t))
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨r / 2, half_pos hr, fun t w hw => ?_⟩
    obtain ⟨t', ht, e⟩ := (show Function.Periodic (fun t => ψ (t, w)) 1 from fun t => hp t w)
      |>.exists_mem_Ico₀ one_pos t
    exact e ▸ hr' (by rw [dist_zero_right]; linarith) t' (Ico_subset_Icc_self ht)
  obtain ⟨η₁, hη₁, hn₁⟩ := near h.smooth₁ h.periodic₁ hU₁
  obtain ⟨η₂, hη₂, hn₂⟩ := near h.smooth₂ h.periodic₂ hU₂
  set δ₁ := min δa (min ε₁ ε₂)
  obtain ⟨ρ, hρ, hmeet⟩ := h.exists_meet (δ := δ₁) (lt_min hδa (lt_min hε₁ hε₂))
  refine ⟨min (1 / 4) (min ρ (min δ₁ (min η₁ η₂))), by positivity, min_le_left _ _,
    fun δ ⟨hδ, hle⟩ => ?_⟩
  simp only [δ₁, le_min_iff] at hle
  obtain ⟨h4, hρ', ⟨hA, hE₁, hE₂⟩, hN₁, hN₂⟩ := hle
  have hlocA : ∀ p : (ℝ × ℝ) × ℝ, |p.2| < δ → |nearInt p.1.2| < δ →
      plumb ψ₁ ψ₂ δ =ᶠ[𝓝 p] ψ₁ ∘ armFst (round p.1.2) := by
    intro p _ hp
    filter_upwards [(continuous_snd.comp continuous_fst).continuousAt.eventually
        (eventually_nearInt_eq (hp.trans (by linarith))),
      (isOpen_lt (continuous_abs.comp ((continuous_snd.comp continuous_fst).sub continuous_const))
        continuous_const).mem_nhds (show |p.1.2 - (round p.1.2 : ℝ)| < δ from hp)] with q e hq
    simp only [Function.comp_apply] at e
    rw [plumb, e, if_pos (show |q.1.2 - (round p.1.2 : ℝ)| < δ from hq)]
    rfl
  have hB : ∀ p : (ℝ × ℝ) × ℝ, |p.2| < δ → |nearInt p.1.1| < δ →
      plumb ψ₁ ψ₂ δ p = ψ₂ (p.1.2, ![p.2, nearInt p.1.1]) := by
    intro p hb hp
    rw [plumb]
    split_ifs with hc
    · have e := hag (nearInt p.1.1) (nearInt p.1.2) p.2 (by linarith) (by linarith) (by linarith)
      have e1 := h.periodic₁_int (nearInt p.1.1) (round p.1.1) ![p.2, -nearInt p.1.2]
      have e2 := h.periodic₂_int (nearInt p.1.2) (round p.1.2) ![p.2, nearInt p.1.1]
      rw [← e1, ← e2] at e
      simpa [nearInt] using e
    · rfl
  have hlocB : ∀ p : (ℝ × ℝ) × ℝ, |p.2| < δ → |nearInt p.1.1| < δ →
      plumb ψ₁ ψ₂ δ =ᶠ[𝓝 p] ψ₂ ∘ armSnd (round p.1.1) := by
    intro p hb hp
    filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.eventually
        (eventually_nearInt_eq (hp.trans (by linarith))),
      (isOpen_lt (continuous_abs.comp ((continuous_fst.comp continuous_fst).sub continuous_const))
        continuous_const).mem_nhds (show |p.1.1 - (round p.1.1 : ℝ)| < δ from hp),
      (isOpen_lt continuous_snd.abs continuous_const).mem_nhds
        (show |p.2| < δ from hb)] with q e hq hqb
    simp only [Function.comp_apply] at e
    rw [hB q hqb (by rw [e]; exact hq), e]
    rfl
  refine ⟨?_, ?_, ?_, ?_, fun p hb => ⟨fun hp => if_pos hp, hB p hb⟩⟩
  · rintro p ⟨hp | hp, hb⟩
    · exact ((h.smooth₂.comp (contDiff_armSnd _)).contDiffAt.congr_of_eventuallyEq
        (hlocB p hb hp)).contDiffWithinAt
    · exact ((h.smooth₁.comp (contDiff_armFst _)).contDiffAt.congr_of_eventuallyEq
        (hlocA p hb hp)).contDiffWithinAt
  · rintro p ⟨hp | hp, hb⟩
    · rw [(hlocB p hb hp).fderiv_eq]
      rw [coordDet_comp_armSnd h.smooth₂]
      exact hd₂ _ _ ((norm_pair_le hb.le hp.le).trans hE₂)
    · rw [(hlocA p hb hp).fderiv_eq, coordDet_comp_armFst h.smooth₁]
      exact hd₁ _ _ ((norm_pair_le hb.le (by rw [abs_neg]; exact hp.le)).trans hE₁)
  · rintro p ⟨hp | hp, hb⟩
    · rw [hB p hb hp]
      exact hn₂ _ _ ((norm_pair_le hb.le hp.le).trans hN₂)
    · rw [plumb, if_pos hp]
      exact hn₁ _ _ ((norm_pair_le hb.le (by rw [abs_neg]; exact hp.le)).trans hN₁)
  · have hnorm₁ : ∀ p : (ℝ × ℝ) × ℝ, |p.2| < δ → |nearInt p.1.2| < δ →
        ‖(![p.2, -nearInt p.1.2] : Fin 2 → ℝ)‖ ≤ δ := fun p hb hp =>
      norm_pair_le hb.le (by rw [abs_neg]; exact hp.le)
    have mixed : ∀ p p' : (ℝ × ℝ) × ℝ, |p.2| < δ → |p'.2| < δ → |nearInt p.1.2| < δ →
        |nearInt p'.1.1| < δ → plumb ψ₁ ψ₂ δ p = plumb ψ₁ ψ₂ δ p' →
        p.2 = p'.2 ∧ nearInt (p'.1.1 - p.1.1) = 0 ∧ nearInt (p'.1.2 - p.1.2) = 0 := by
      intro p p' hb hb' hp hp' e
      rw [plumb, if_pos hp, hB p' hb' hp'] at e
      obtain ⟨m₁, -⟩ := hmeet _ _ _ _ ((hnorm₁ p hb hp).trans hρ')
        ((norm_pair_le hb'.le hp'.le).trans hρ') e
      have e1 := h.periodic₁_int (nearInt p.1.1) (round p.1.1) ![p.2, -nearInt p.1.2]
      rw [nearInt, sub_add_cancel] at e1
      have hm : |nearInt p.1.1| < δa ∧ |nearInt p.1.1| ≤ ε₂ := by
        simp only [δ₁, lt_min_iff] at m₁
        exact ⟨m₁.1, m₁.2.2.le⟩
      rw [e1, show p.1.1 - (round p.1.1 : ℝ) = nearInt p.1.1 from rfl,
        hag _ _ _ hm.1 (by linarith) (by linarith)] at e
      obtain ⟨hw, k, hk⟩ := hi₂ _ _ _ _ (norm_pair_le (hb.le.trans hE₂) hm.2)
        ((norm_pair_le hb'.le hp'.le).trans hE₂) e
      have h0 : p.2 = p'.2 := by simpa using congrFun hw 0
      have h1 : nearInt p.1.1 = nearInt p'.1.1 := by simpa using congrFun hw 1
      refine ⟨h0, nearInt_eq_zero_of_sub (k := round p'.1.1 - round p.1.1) ?_,
        nearInt_eq_zero_of_sub (k := k - round p.1.2) ?_⟩
      · simp only [nearInt] at h1; push_cast; linarith
      · simp only [nearInt] at hk; push_cast; linarith
    rintro p ⟨hp | hp, hb⟩ p' ⟨hp' | hp', hb'⟩ e
    · rw [hB p hb hp, hB p' hb' hp'] at e
      obtain ⟨hw, k, hk⟩ := hi₂ _ _ _ _ ((norm_pair_le hb.le hp.le).trans hE₂)
        ((norm_pair_le hb'.le hp'.le).trans hE₂) e
      refine ⟨by simpa using congrFun hw 0,
        nearInt_eq_zero_of_sub (k := round p'.1.1 - round p.1.1) ?_,
        nearInt_eq_zero_of_sub (k := k) (by linarith)⟩
      have h1 : nearInt p.1.1 = nearInt p'.1.1 := by simpa using congrFun hw 1
      simp only [nearInt] at h1; push_cast; linarith
    · obtain ⟨a, b, c⟩ := mixed p' p hb' hb hp' hp e.symm
      refine ⟨a.symm, ?_, ?_⟩
      · rw [← neg_sub]; exact nearInt_neg_eq_zero b
      · rw [← neg_sub]; exact nearInt_neg_eq_zero c
    · exact mixed p p' hb hb' hp hp' e
    · rw [plumb, if_pos hp, plumb, if_pos hp'] at e
      obtain ⟨hw, k, hk⟩ := hi₁ _ _ _ _ ((hnorm₁ p hb hp).trans hE₁)
        ((hnorm₁ p' hb' hp').trans hE₁) e
      refine ⟨by simpa using congrFun hw 0, nearInt_eq_zero_of_sub (k := k) (by linarith),
        nearInt_eq_zero_of_sub (k := round p'.1.2 - round p.1.2) ?_⟩
      have h1 : nearInt p.1.2 = nearInt p'.1.2 := by
        have := congrFun hw 1
        simpa using this
      simp only [nearInt] at h1; push_cast; linarith

end IsPlumbed

end Canon.Skein.Slide
