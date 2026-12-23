import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingFree
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramedCrossing
import Canon.Other.Proofs.Lemmas.Skein.LineKink.ChartWindow
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Turn

/-!
# One more turn multiplies the class by a power of `-A³`

At an interior point of a component a chart that follows the curve, its framing and a second
normal field gives a straight window, in which a full turn multiplies the class by `-A³`. So up to
powers of this unit the class of a link only depends on its curves, and at `A = -1` it does so
exactly.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

open LineKink (Space axis framed windowCoord oneTurn twistFrame)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {L : FramedLink I M} {i : Fin L.numComponents}
  {u : ℝ → TangentBundle I M}

/-- The angle of one turn in each window about the translates of `t₀`. -/
def turnAngle (t₀ δ t : ℝ) : ℝ := oneTurn (windowCoord t₀ δ t) + round (t - t₀) * (2 * π)

lemma turnAngle_eq {t₀ δ t : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) {k : ℤ}
    (h : |t - t₀ - k| < 3 / 4) :
    turnAngle t₀ δ t = oneTurn ((t - t₀ - k) / δ) + k * (2 * π) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_sub_round (t - t₀))
  have hk : round (t - t₀) = k ∨ round (t - t₀) = k + 1 ∨ round (t - t₀) = k - 1 := by
    have l1 : ((k - 2 : ℤ) : ℝ) < (round (t - t₀) : ℝ) := by push_cast; linarith
    have l2 : (round (t - t₀) : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
    have m1 : k - 2 < round (t - t₀) := Int.cast_lt.1 l1
    have m2 : round (t - t₀) < k + 2 := Int.cast_lt.1 l2
    omega
  rw [turnAngle, windowCoord]
  rcases hk with e | e | e <;> rw [e] at a1 a2 ⊢ <;> push_cast at a1 a2 ⊢
  · rw [LineKink.oneTurn_of_le, LineKink.oneTurn_of_ge] <;>
      [ring; rw [le_div_iff₀ hδ]; rw [div_le_iff₀ hδ]] <;> linarith
  · rw [LineKink.oneTurn_of_ge, LineKink.oneTurn_of_le] <;>
      [ring; rw [div_le_iff₀ hδ]; rw [le_div_iff₀ hδ]] <;> linarith

lemma exists_turnAngle_eq {t₀ δ t : ℝ} (h : 1 / 2 ≤ |windowCoord t₀ δ t|) :
    ∃ k : ℤ, turnAngle t₀ δ t = k * (2 * π) := by
  rcases le_abs'.1 h with h | h
  · exact ⟨round (t - t₀), by rw [turnAngle, LineKink.oneTurn_of_le h]; ring⟩
  · refine ⟨round (t - t₀) + 1, ?_⟩
    rw [turnAngle, LineKink.oneTurn_of_ge h]
    push_cast; ring

lemma isAngle_turnAngle {t₀ δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    IsAngle (turnAngle t₀ δ) 1 := by
  refine ⟨contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_⟩
  · have hm : ContDiff ℝ ∞ fun s : ℝ =>
        oneTurn ((s - t₀ - round (t - t₀)) / δ) + round (t - t₀) * (2 * π) :=
      (LineKink.contDiff_oneTurn.comp (((contDiff_id.sub contDiff_const).sub
        contDiff_const).div_const δ)).add contDiff_const
    refine hm.contDiffAt.congr_of_eventuallyEq ?_
    have ho : IsOpen {s : ℝ | |s - t₀ - round (t - t₀)| < 3 / 4} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds (show |t - t₀ - round (t - t₀)| < 3 / 4 by
      linarith [abs_sub_round (t - t₀)])] with s hs
    exact turnAngle_eq hδ hδ4 hs
  · rw [turnAngle, turnAngle, LineKink.IsLineWindow.windowCoord_add_one,
      show t + 1 - t₀ = t - t₀ + 1 by ring, round_add_one]
    push_cast; ring

omit [FiniteDimensional ℝ E] in
lemma contMDiff_scaled (hu : IsNormalField L i u) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {r θ τ : P → ℝ} (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ)
    (hτ : ContDiff ℝ ∞ τ) :
    ContMDiff 𝓘(ℝ, P) I.tangent ∞
      fun p => scaledPoint (r p) (L.band i (τ p)) (u (τ p)) (θ p) :=
  contMDiff_combination (X := fun p => L.band i (τ p)) (Y := fun p => u (τ p))
    ((L.isFramedLinkBand.smooth i).comp hτ.contMDiff) (hu.smooth.comp hτ.contMDiff)
    (fun p => hu.proj (τ p)) (hr.mul (Real.contDiff_cos.comp hθ))
    (hr.mul (Real.contDiff_sin.comp hθ))

omit [FiniteDimensional ℝ E] in
lemma periodic_scaled (hu : IsNormalField L i u) {θ : ℝ → ℝ} {n : ℤ} (hθ : IsAngle θ n) (ρ : ℝ) :
    Periodic (fun t => scaledPoint ρ (L.band i t) (u t) (θ t)) 1 := fun t => by
  simp only [L.isFramedLinkBand.periodic i t, hu.periodic t, hθ.2 t]
  simp only [scaledPoint, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

omit [FiniteDimensional ℝ E] in
lemma linearIndependent_scaled (hu : IsNormalField L i u) {ρ : ℝ} (hρ : 0 < ρ) (φ t : ℝ) :
    LinearIndependent ℝ (M := E)
      ![modelVec (I := I) (curveVelocity I (fun s => (L.band i s).proj) t),
        modelVec (I := I) (scaledPoint ρ (L.band i t) (u t) φ).2] := by
  have h := linearIndependent_pair_combination (hu.independent t) (a := 0) (b := ρ * Real.cos φ)
    (c := ρ * Real.sin φ) (by
      by_contra hh
      simp [hρ.ne'] at hh
      simpa [hh.1, hh.2] using Real.cos_sq_add_sin_sq φ)
  rwa [zero_smul, zero_add] at h

/-- The link with the framing of one component turned by an angle and scaled by a constant. -/
def scaledLink (hu : IsNormalField L i u) {θ : ℝ → ℝ} {n : ℤ} (hθ : IsAngle θ n) {ρ : ℝ}
    (hρ : 0 < ρ) : FramedLink I M :=
  ⟨L.numComponents, _, isFramedLinkBand_update (L := L) (i := i)
    (g := fun t => scaledPoint ρ (L.band i t) (u t) (θ t))
    (contMDiff_scaled hu contDiff_const hθ.1 contDiff_id) (periodic_scaled hu hθ ρ)
    (fun _ => rfl) fun t => linearIndependent_scaled hu hρ _ t⟩

omit [FiniteDimensional ℝ E] in
lemma curve_scaledLink (hu : IsNormalField L i u) {θ : ℝ → ℝ} {n : ℤ} (hθ : IsAngle θ n)
    {ρ : ℝ} (hρ : 0 < ρ) (j : Fin L.numComponents) (t : ℝ) :
    (scaledLink hu hθ hρ).curve j t = L.curve j t := by
  rcases eq_or_ne j i with rfl | hj <;>
    simp [scaledLink, FramedLink.curve, scaledPoint, *]

omit [FiniteDimensional ℝ E] in
/-- Scaling a framing by a positive constant is an isotopy. -/
lemma rotatedLink_isIsotopic_scaledLink (hu : IsNormalField L i u) {θ : ℝ → ℝ} {n : ℤ}
    (hθ : IsAngle θ n) {ρ : ℝ} (hρ : 0 < ρ) :
    (rotatedLink hu hθ).IsIsotopic (scaledLink hu hθ hρ) := by
  have hpos : ∀ s, 0 < (1 - Real.smoothTransition s) * 1 + Real.smoothTransition s * ρ :=
    fun s => by
      rcases (Real.smoothTransition.nonneg s).eq_or_lt with e | e
      · simp [← e]
      · nlinarith [Real.smoothTransition.le_one s, mul_pos e hρ]
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine isIsotopic_update (L := L) (i := i) (G := fun p => scaledPoint
      ((1 - Real.smoothTransition p.1) * 1 + Real.smoothTransition p.1 * ρ)
      (L.band i p.2) (u p.2) (θ p.2))
    (contMDiff_scaled hu (((contDiff_const.sub hs).mul contDiff_const).add
      (hs.mul contDiff_const)) (hθ.1.comp contDiff_snd) contDiff_snd)
    (fun s => periodic_scaled hu hθ
      ((1 - Real.smoothTransition s) * 1 + Real.smoothTransition s * ρ)) (fun _ _ => rfl)
    (fun s t => linearIndependent_scaled hu (hpos s) _ t) _ _ (fun t => ?_) fun t => ?_
  · simp [Real.smoothTransition.zero, scaledPoint, rotatedPoint]
  · simp [Real.smoothTransition.one]

variable [T2Space M] (o : ManifoldOrientation I M) (R : Type*) [CommRing R] {A : Rˣ}

/-- About an interior point a positive window follows the curve, carries the framing to the third
axis and the second normal field to the first axis up to a sign, and misses the rest of the
link. -/
lemma exists_turnWindow (hE : finrank ℝ E = 3) (hu : IsNormalField L i u) {t₀ : ℝ}
    (hint : I.IsInteriorPoint (L.curve i t₀)) :
    ∃ (ν δ : ℝ) (φ : Space → M), (ν = 1 ∨ ν = -1) ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧ IsPositiveEmbedding o φ ∧
      (∀ σ, |σ| ≤ 1 → ∀ (a b : ℝ) (φ' : ℝ),
        δ * Real.cos φ' = δ * b → δ * Real.sin φ' = δ * ν * a →
        scaledPoint δ (L.band i (t₀ + δ * σ)) (u (t₀ + δ * σ)) φ' =
          framed I φ (axis σ, !₂[a, 0, b])) ∧
      ∀ j t, L.curve j t ∈ φ '' modelBox → j = i ∧ ∃ k : ℤ, |t - t₀ - k| < δ := by
  classical
  have hw : IsWindowFrame (L.band i) u t₀ :=
    ⟨L.isFramedLinkBand.smooth i, hu.smooth, hu.proj, hu.independent t₀⟩
  obtain ⟨r, hr, hr4, hwin⟩ := exists_bandWindow o hE hw hint
  set far : Set M := ⋃ j, L.curve j '' awayFrom i i t₀ t₀ r j
  have hfar : IsClosed far := isClosed_iUnion_of_finite fun j =>
    ((isCompact_awayFrom _ _ _ _ _ _).image (L.contMDiff_curve j).continuous).isClosed
  have hxfar : L.curve i t₀ ∉ far := fun h => by
    obtain ⟨j, b, ⟨-, hb⟩, he⟩ := mem_iUnion.1 h
    obtain ⟨rfl, k, hk⟩ := L.isFramedLinkBand.injective j i b t₀ he
    have := (mem_iInter.1 hb (-k)).1 rfl
    rw [show b - t₀ - ((-k : ℤ) : ℝ) = 0 by push_cast; linarith, abs_zero] at this
    linarith
  obtain ⟨ν, δ, φ, hν, hδ, hδ8, -, hφ, -, heq, hdisj, honly⟩ :=
    hwin univ far isOpen_univ hfar (mem_univ _) hxfar
  refine ⟨ν, δ, φ, hν, hδ, hδ8, hφ, heq, fun j t hmem => ?_⟩
  rcases near_or_fract_mem_awayFrom i i t₀ t₀ r j t with ⟨b, k, hbr, hcase⟩ | hfarm
  swap
  · refine absurd (mem_iUnion.2 ⟨j, Int.fract t, hfarm, ?_⟩ :
      L.curve j t ∈ far) (disjoint_left.1 hdisj hmem)
    exact (congrArg (L.curve j) (by rw [Int.fract, mul_one])).trans
      ((L.periodic_curve j).sub_int_mul_eq ⌊t⌋ (x := t))
  obtain ⟨hji, ht⟩ : j = i ∧ t = t₀ + b + k := by tauto
  have hcj : L.curve j t = L.curve j (t₀ + b) := by
    rw [ht]
    simpa using (L.periodic_curve j).int_mul k (t₀ + b)
  subst j
  refine ⟨rfl, k, ?_⟩
  rw [show t - t₀ - k = b by rw [ht]; ring]
  exact honly b hbr (show L.curve i (t₀ + b) ∈ _ from hcj ▸ hmem)

omit [T2Space M] in
/-- A positive window that follows the curve has the sign `1` if the velocity, the framing and the
second field form a positive frame. -/
lemma sign_eq_one_of_window (hE : finrank ℝ E = 3) {t₀ ν δ : ℝ} (hν : ν = 1 ∨ ν = -1) (hδ : 0 < δ)
    {φ : Space → M} (hφ : IsPositiveEmbedding o φ)
    (heq : ∀ σ, |σ| ≤ 1 → ∀ (a b : ℝ) (φ' : ℝ),
      δ * Real.cos φ' = δ * b → δ * Real.sin φ' = δ * ν * a →
      scaledPoint δ (L.band i (t₀ + δ * σ)) (u (t₀ + δ * σ)) φ' =
        framed I φ (axis σ, !₂[a, 0, b]))
    (hpos : IsPositiveFrame (o.orient (L.band i t₀).proj)
      (triple hE (curveVelocity I (fun s => (L.band i s).proj) t₀ : E) ((L.band i t₀).2 : E)
        ((u t₀).2 : E))) : ν = 1 := by
  refine hν.resolve_right fun hν' => ?_
  set x := (L.band i t₀).proj
  have haxis : axis (0 : ℝ) = 0 := by simp [LineKink.axis]
  let D : Space →L[ℝ] E := differential (𝓡 3) I φ 0
  have hpt : φ 0 = x := by
    have := congrArg TotalSpace.proj (heq 0 (by simp) 0 1 0 (by simp) (by simp))
    simpa [scaledPoint, haxis] using this.symm
  have hb : D !₂[0, 0, 1] = δ • modelVec (I := I) (L.band i t₀).2 := by
    have h := heq 0 (by simp) 0 1 0 (by simp) (by simp)
    rw [mul_zero, add_zero, haxis] at h
    have h' := congrArg (fun p : TangentBundle I M => modelVec (I := I) p.2) h
    simp only [scaledPoint, Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at h'
    refine Eq.trans h'.symm ?_
    show δ • modelVec (I := I) (L.band i t₀).2 + (0 : ℝ) • modelVec (I := I) (u t₀).2 = _
    rw [zero_smul, add_zero]
  have hu' : D !₂[1, 0, 0] = (-δ) • modelVec (I := I) (u t₀).2 := by
    have h := heq 0 (by simp) 1 0 (-(π / 2)) (by simp) (by simp [hν'])
    rw [mul_zero, add_zero, haxis] at h
    have h' := congrArg (fun p : TangentBundle I M => modelVec (I := I) p.2) h
    simp only [scaledPoint, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_neg, mul_one, mul_zero] at h'
    refine Eq.trans h'.symm ?_
    show (0 : ℝ) • modelVec (I := I) (L.band i t₀).2 + (-δ) • modelVec (I := I) (u t₀).2 = _
    rw [zero_smul, zero_add]
  have hT : D !₂[0, 1, 0] = δ • (curveVelocity I (fun s => (L.band i s).proj) t₀ : E) := by
    have hax : ∀ σ : ℝ, axis σ = σ • (!₂[0, 1, 0] : Space) := fun σ => by
      ext k; fin_cases k <;> simp [LineKink.axis]
    have h1 : HasMFDerivAt 𝓘(ℝ) I (φ ∘ fun σ : ℝ => σ • (!₂[0, 1, 0] : Space)) 0
        (D.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (!₂[0, 1, 0] : Space))) := by
      have hd := ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (!₂[0, 1, 0] : Space)).hasMFDerivAt
      have hφd : HasMFDerivAt (𝓡 3) I φ ((0 : ℝ) • (!₂[0, 1, 0] : Space)) D := by
        rw [zero_smul]
        exact (hφ.2.1.mdifferentiableAt (by simp)).hasMFDerivAt
      exact hφd.comp (0 : ℝ) hd
    let γ : ℝ → M := fun s => (L.band i s).proj
    have h2 : HasMFDerivAt 𝓘(ℝ) I (γ ∘ fun σ => t₀ + δ * σ) 0
        ((differential 𝓘(ℝ) I γ t₀).comp (δ • ContinuousLinearMap.id ℝ ℝ)) := by
      have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun σ => t₀ + δ * σ) (0 : ℝ)
          (δ • ContinuousLinearMap.id ℝ ℝ) :=
        (((hasFDerivAt_id (0 : ℝ)).const_mul δ).const_add t₀).hasMFDerivAt
      have hc := ((L.isFramedLinkBand.contMDiff_proj i).mdifferentiableAt (by simp)
        (x := t₀ + δ * 0)).hasMFDerivAt
      have h := HasMFDerivAt.comp (0 : ℝ) hc hd
      have e : differential 𝓘(ℝ) I γ (t₀ + δ * 0) = differential 𝓘(ℝ) I γ t₀ := by
        rw [mul_zero, add_zero]
      rw [← e]
      exact h
    have hev : (φ ∘ fun σ : ℝ => σ • (!₂[0, 1, 0] : Space)) =ᶠ[𝓝 0]
        ((fun s => (L.band i s).proj) ∘ fun σ => t₀ + δ * σ) := by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with σ hσ
      have := congrArg TotalSpace.proj (heq σ (abs_le.2 hσ) 0 1 0 (by simp) (by simp))
      simpa [scaledPoint, hax] using this.symm
    have he := (h1.congr_of_eventuallyEq hev.symm).mfderiv.symm.trans h2.mfderiv
    have := DFunLike.congr_fun he (1 : ℝ)
    refine Eq.trans (congrArg D (one_smul ℝ _).symm) (this.trans ?_)
    exact (differential 𝓘(ℝ) I (fun s => (L.band i s).proj) t₀).map_smul δ 1
  obtain ⟨-, -, h3, hfr⟩ := hφ
  have h := hfr 0
  rw [hpt] at h
  set f := fun k : Fin (finrank ℝ E) => D (EuclideanSpace.single (Fin.cast h3 k) (1 : ℝ))
  have hf : f = fun k => (![-δ, δ, δ] (Fin.cast hE k)) • triple hE ((u t₀).2 : E)
      (curveVelocity I (fun s => (L.band i s).proj) t₀ : E) ((L.band i t₀).2 : E) k := by
    funext k
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast hE.symm j = k := ⟨Fin.cast hE k, by simp⟩
    have hs : (EuclideanSpace.single (Fin.cast h3 (Fin.cast hE.symm j)) (1 : ℝ) : Space) =
        ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] j := by
      ext l; fin_cases j <;> fin_cases l <;> simp
    simp only [f, hs]
    fin_cases j
    · exact hu'
    · exact hT
    · exact hb
  replace h : IsPositiveFrame (o.orient x) f := h
  rw [hf] at h
  induction ho : o.orient x using Module.Ray.ind with | h g hg =>
  rw [ho, isPositiveFrame_rayOfNeZero] at h hpos
  rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_smul_univ,
    AlternatingMap.coe_multilinearMap, smul_eq_mul,
    Fintype.prod_equiv (finCongr hE) (fun k => ![-δ, δ, δ] (Fin.cast hE k)) ![-δ, δ, δ]
      (fun _ => rfl), Fin.prod_univ_three] at h
  set w : Fin 3 → Fin (finrank ℝ E) := Fin.cast hE.symm
  have hw : ∀ a b c : Fin 3, a ≠ b → w a ≠ w b := fun a b c hab e => hab (Fin.cast_injective _ e)
  have hp : g (triple hE ((u t₀).2 : E) (curveVelocity I (fun s => (L.band i s).proj) t₀ : E)
      ((L.band i t₀).2 : E)) = g (triple hE
        (curveVelocity I (fun s => (L.band i s).proj) t₀ : E) ((L.band i t₀).2 : E)
        ((u t₀).2 : E)) := by
    have e : triple hE ((u t₀).2 : E) (curveVelocity I (fun s => (L.band i s).proj) t₀ : E)
        ((L.band i t₀).2 : E) = (triple hE
          (curveVelocity I (fun s => (L.band i s).proj) t₀ : E) ((L.band i t₀).2 : E)
          ((u t₀).2 : E) ∘ Equiv.swap (w 0) (w 2)) ∘ Equiv.swap (w 1) (w 2) := by
      funext k
      obtain ⟨j, rfl⟩ : ∃ j : Fin 3, w j = k := ⟨Fin.cast hE k, by simp [w]⟩
      fin_cases j <;> simp [triple, w, Equiv.swap_apply_def, Fin.ext_iff] <;> rfl
    rw [e, g.map_swap _ (hw 1 2 0 (by decide)), g.map_swap _ (hw 0 2 0 (by decide)), neg_neg]
  rw [hp] at h
  simp at h
  nlinarith [mul_pos (mul_pos hδ hδ) (mul_pos hδ hpos)]

/-- In a suitable direction one more turn multiplies the class by `-A³`, and this is the positive
direction if the velocity, the framing and the second field form a positive frame. -/
lemma exists_sign_turn (hE : finrank ℝ E = 3) (hu : IsNormalField L i u) {t₀ : ℝ}
    (hint : I.IsInteriorPoint (L.curve i t₀)) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (IsPositiveFrame (o.orient (L.band i t₀).proj)
      (triple hE (curveVelocity I (fun s => (L.band i s).proj) t₀ : E) ((L.band i t₀).2 : E)
        ((u t₀).2 : E)) → e = 1) ∧ ∀ m : ℤ,
      ∃ (θ θ' : ℝ → ℝ) (hθ : IsAngle θ m) (hθ' : IsAngle θ' (m + e)),
        SkeinModule.mk o R A (rotatedLink hu hθ') =
          (-(A : R) ^ 3) • SkeinModule.mk o R A (rotatedLink hu hθ) := by
  classical
  obtain ⟨ν, δ, φ, hν, hδ, hδ8, hφ, heq, honly⟩ := exists_turnWindow o hE hu hint
  obtain ⟨e, he, hνe⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (e : ℝ) = ν := by
    rcases hν with h | h
    · exact ⟨1, .inl rfl, by simp [h]⟩
    · exact ⟨-1, .inr rfl, by simp [h]⟩
  refine ⟨e, he, fun hpos => ?_, fun m => ?_⟩
  · exact_mod_cast hνe.trans (sign_eq_one_of_window o hE hν hδ hφ heq hpos)
  have h4 : IsAngle (turnAngle t₀ δ) 1 := isAngle_turnAngle hδ (by linarith)
  have h2 : IsAngle (turnAngle (t₀ + 1 / 2) (1 / 4)) 1 := isAngle_turnAngle (by norm_num) le_rfl
  set θ : ℝ → ℝ := fun t => m * turnAngle (t₀ + 1 / 2) (1 / 4) t with hθdef
  have hθ : IsAngle θ m := ⟨contDiff_const.mul h2.1, fun t => by
    simp only [θ, h2.2 t]; push_cast; ring⟩
  have hθ' : IsAngle (fun t => θ t + e * turnAngle t₀ δ t) (m + e) :=
    ⟨hθ.1.add (contDiff_const.mul h4.1), fun t => by
      simp only [hθ.2 t, h4.2 t]; push_cast; ring⟩
  have hbase : ∀ t, |windowCoord t₀ δ t| ≤ 1 → ∃ j : ℤ, θ t = j * (2 * π) := fun t ht => by
    obtain ⟨k, hk⟩ := exists_turnAngle_eq (t₀ := t₀ + 1 / 2) (δ := 1 / 4) (t := t) (by
      rw [windowCoord, abs_div, abs_of_pos hδ, div_le_one hδ] at ht
      rw [windowCoord, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        le_div_iff₀ (by norm_num)]
      obtain ⟨a1, a2⟩ := abs_le.1 ht
      by_contra hn
      obtain ⟨b1, b2⟩ := abs_lt.1 (not_le.1 hn)
      have l1 : (round (t - t₀) : ℝ) - 1 < (round (t - (t₀ + 1 / 2)) : ℝ) := by linarith
      have l2 : (round (t - (t₀ + 1 / 2)) : ℝ) < (round (t - t₀) : ℝ) := by linarith
      have m1 : round (t - t₀) - 1 < round (t - (t₀ + 1 / 2)) := by exact_mod_cast l1
      have m2 : round (t - (t₀ + 1 / 2)) < round (t - t₀) := by exact_mod_cast l2
      omega)
    exact ⟨m * k, by simp only [θ, hk]; push_cast; ring⟩
  refine ⟨θ, _, hθ, hθ', ?_⟩
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (rotatedLink_isIsotopic_scaledLink hu hθ hδ),
    SkeinModule.mk_eq_mk_of_isIsotopic (rotatedLink_isIsotopic_scaledLink hu hθ' hδ)]
  have hwc : ∀ σ, |σ| ≤ 1 → windowCoord t₀ δ (t₀ + δ * σ) = σ := fun σ hσ => by
    have h0 : round (δ * σ) = 0 := by
      obtain ⟨s1, s2⟩ := abs_le.1 hσ
      rw [round_eq_zero_iff]
      constructor <;> nlinarith
    rw [windowCoord, show t₀ + δ * σ - t₀ = δ * σ by ring, h0]
    field_simp
    simp
  have hwin : LineKink.IsLineWindow φ (scaledLink hu hθ hδ) i t₀ δ := by
    refine ⟨hφ.1, hφ.2.1, fun p => (hφ.bijective_mfderiv p).injective, hδ, by linarith,
      fun σ hσ => ?_, fun j t hmem => honly j t ((curve_scaledLink hu hθ hδ j t) ▸ hmem)⟩
    obtain ⟨j, hj⟩ := hbase (t₀ + δ * σ) (by rwa [hwc σ hσ])
    have ev : (!₂[(0 : ℝ), 0, 1] : Space) = vertical := by
      ext k; fin_cases k <;> simp [vertical]
    show update L.band i _ i _ = _
    rw [update_self, ← ev]
    refine heq σ hσ 0 1 _ ?_ ?_
    · rw [hj, Real.cos_int_mul_two_pi]
    · rw [hj, show (j : ℝ) * (2 * π) = 0 + j * (2 * π) by ring, Real.sin_add_int_mul_two_pi]
      simp
  rw [← hwin.mk_turned hφ A, eq_comm]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_band_eq (Equiv.refl _)
    fun j => funext fun t => ?_)
  show update L.band i (fun t => scaledPoint δ (L.band i t) (u t)
      (θ t + e * turnAngle t₀ δ t)) j t =
    LineKink.splicedBand φ (scaledLink hu hθ hδ) i t₀ δ LineKink.turned j (0, t)
  unfold LineKink.splicedBand
  split_ifs with hjt
  · obtain ⟨hji, hc⟩ := hjt
    subst j
    set σ := windowCoord t₀ δ t with hσdef
    have htk : L.band i t = L.band i (t₀ + δ * σ) ∧ u t = u (t₀ + δ * σ) := by
      have et : t₀ + δ * σ = t - round (t - t₀) := by
        rw [hσdef, windowCoord, mul_div_cancel₀ _ hδ.ne']; ring
      rw [et]
      exact ⟨((L.isFramedLinkBand.periodic i).sub_int_mul_eq (round (t - t₀)) (x := t)).symm.trans
        (by rw [mul_one]), (hu.periodic.sub_int_mul_eq (round (t - t₀)) (x := t)).symm.trans
        (by rw [mul_one])⟩
    obtain ⟨m', hm'⟩ := hbase t hc.le
    have htw : twistFrame (oneTurn σ) =
        !₂[Real.sin (oneTurn σ), 0, Real.cos (oneTurn σ)] := rfl
    rw [update_self, htk.1, htk.2]
    simp only [LineKink.turned, LineKink.retwist, ← add_mul, sub_add_cancel, one_mul, htw]
    have ea : θ t + e * turnAngle t₀ δ t =
        ν * oneTurn σ + (m' + e * round (t - t₀) : ℤ) * (2 * π) := by
      rw [hm', turnAngle, hνe]; push_cast; rw [hνe]; ring
    refine heq σ hc.le _ _ _ ?_ ?_
    · rw [ea, Real.cos_add_int_mul_two_pi]
      rcases hν with h | h <;> simp [h]
    · rw [ea, Real.sin_add_int_mul_two_pi]
      rcases hν with h | h <;> simp [h]
  · rcases eq_or_ne j i with hji | hj
    · subst j
      obtain ⟨k, hk⟩ := exists_turnAngle_eq (t₀ := t₀) (δ := δ) (t := t)
        (by linarith [not_lt.1 fun hlt => hjt ⟨rfl, hlt⟩])
      have ea : θ t + e * turnAngle t₀ δ t = θ t + (e * k : ℤ) * (2 * π) := by
        rw [hk]; push_cast; ring
      show _ = update L.band i _ i t
      rw [update_self, update_self]
      simp only [scaledPoint, ea, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · show _ = update L.band i _ j t
      exact (congrFun (update_of_ne hj _ _) t).trans (congrFun (update_of_ne hj _ _).symm t)

/-- One more turn at an interior point multiplies the class by a power of `-A³`. -/
theorem turnScalesClass (hE : finrank ℝ E = 3) : TurnScalesClass o R A := by
  intro L i u hu t₀ hint n
  have hval : ((-(A ^ 3) : Rˣ) : R) = -(A : R) ^ 3 := by simp
  obtain ⟨e, rfl | rfl, -, h⟩ := exists_sign_turn o R (A := A) hE hu hint
  · obtain ⟨θ, θ', hθ, hθ', he⟩ := h n
    exact ⟨θ, θ', hθ, hθ', .symm ⟨1, by rwa [zpow_one, hval]⟩⟩
  · obtain ⟨θ, θ', hθ, hθ', he⟩ := h (n + 1)
    exact ⟨θ', θ, by simpa using hθ', hθ, 1, by rwa [zpow_one, hval]⟩

/-- Where the velocity, the framing and the second field form a positive frame, one more full
turn towards the second field multiplies the class by `-A³`. -/
theorem mk_rotatedLink_add_one (hE : finrank ℝ E = 3) (hu : IsNormalField L i u) {t₀ : ℝ}
    (hint : I.IsInteriorPoint (L.curve i t₀))
    (hpos : IsPositiveFrame (o.orient (L.band i t₀).proj)
      (triple hE (curveVelocity I (fun s => (L.band i s).proj) t₀ : E) ((L.band i t₀).2 : E)
        ((u t₀).2 : E))) {θ θ' : ℝ → ℝ} {n : ℤ} (hθ : IsAngle θ n) (hθ' : IsAngle θ' (n + 1)) :
    SkeinModule.mk o R A (rotatedLink hu hθ') =
      (-(A : R) ^ 3) • SkeinModule.mk o R A (rotatedLink hu hθ) := by
  obtain ⟨e, -, he, h⟩ := exists_sign_turn o R (A := A) hE hu hint
  obtain rfl := he hpos
  obtain ⟨α, α', hα, hα', hm⟩ := h n
  rw [mk_rotatedLink_eq hu hθ' hα', mk_rotatedLink_eq hu hθ hα, hm]

/-- Links with the same curves have classes that differ by a power of `-A³`. -/
theorem mk_isFramingMultiple_of_curve_eq (hE : finrank ℝ E = 3) (L L' : FramedLink I M)
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (h : ∀ i t, L'.curve (e i) t = L.curve i t) :
    IsFramingMultiple o R A (SkeinModule.mk o R A L) (SkeinModule.mk o R A L') :=
  mk_isFramingMultiple_of_turn hE (turnScalesClass o R hE) L L' e h

/-- At `A = -1` the class of a link only depends on its curves. -/
theorem mk_eq_of_curve_eq (hE : finrank ℝ E = 3) (L L' : FramedLink I M)
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (h : ∀ i t, L'.curve (e i) t = L.curve i t) :
    SkeinModule.mk o R (-1) L = SkeinModule.mk o R (-1) L' :=
  (mk_isFramingMultiple_of_curve_eq o R hE L L' e h).eq_of_neg_one

end Canon.Skein
