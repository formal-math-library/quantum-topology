import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftTangle
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Unslide
import Canon.Other.Proofs.Skein.Marked.Lamination

/-!
# Undoing the slide of a family of curves

A smooth family of immersed curves in the surface which meet each other nowhere, stay off the
boundary except that their ends lie transversely on the intervals of landing places of marked
points, is with the slide undone a smooth family of crossingless diagrams with ends at these
marked points, and slid these diagrams give back the curves.

## Main definitions

* `Canon.MarkedSurface.ShiftBoxes.IsSlidFamily`
* `Canon.MarkedSurface.ShiftBoxes.IsSlidFamily.diagram`

## Main results

* `Canon.MarkedSurface.ShiftBoxes.IsSlidFamily.slideCurve_diagram`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.MarkedSurface.ShiftBoxes

open Skein Skein.Shift

variable {S : MarkedSurface} (B : ShiftBoxes S)

/-- The interval on the edge before a marked point in which slid ends land. -/
def landing (p : S.marked) : Set S.carrier :=
  range fun r => (B.box p).point !₂[0, shiftAngle r]

lemma edgePlace_mem_landing (p : S.marked) (u : EuclideanSpace ℝ (Fin 2)) :
    B.edgePlace p u ∈ B.landing p :=
  ⟨_, rfl⟩

lemma mem_landing {p : S.marked} {x : S.carrier} (hx : x ∈ B.landing p) :
    x ∈ (B.box p).nbhd ∧ ∃ r, (B.box p).coord x = !₂[0, shiftAngle r] := by
  obtain ⟨r, rfl⟩ := hx
  have h := (B.box p).point_mem ((B.box p).mem_image !₂[0, shiftAngle r] (by simp) fun i => by
    obtain ⟨h1, h2⟩ := shiftAngle_mem r
    fin_cases i
    · simp
    · simpa [abs_of_pos h1] using h2.le.trans (by norm_num))
  exact ⟨h.1, r, h.2⟩

lemma eq_of_mem_landing {p q : S.marked} {x : S.carrier} (hp : x ∈ B.landing p)
    (hq : x ∈ B.landing q) : p = q :=
  B.eq_of_mem_nbhd (B.mem_landing hp).1 (B.mem_landing hq).1

open Classical in
/-- A curve with the slide undone inside and with given ends. -/
def unslideCurve (a : Bool) (P : Bool → S.carrier) (γ : ℝ → S.carrier) (t : ℝ) : S.carrier :=
  if t ∈ innerDomain a then B.unslide (γ t) else P (decide (1 / 2 < t))

lemma unslideCurve_end {a : Bool} (ha : a = true) (b : Bool) (P : Bool → S.carrier)
    (γ : ℝ → S.carrier) : B.unslideCurve a P γ (endParam b) = P b := by
  rw [unslideCurve, if_neg]
  · cases b <;> norm_num [endParam]
  · cases b <;> simp [ha, innerDomain, endParam]

/-- A smooth family of immersed curves that meet nowhere and are off the boundary except that the
arcs end transversely on the landing intervals of the marked points `P`. -/
structure IsSlidFamily {n : ℕ} (a : Fin n → Bool) (P : Fin n → Bool → S.carrier)
    (m : Fin n → ℝ → ℝ → S.carrier) : Prop where
  contMDiffOn : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
    (fun q : ℝ × ℝ => m i q.1 q.2) (univ ×ˢ paramDomain (a i))
  periodic : ∀ i, a i = false → ∀ s, Periodic (m i s) 1
  notMem_boundary : ∀ i t, t ∈ innerDomain (a i) → ∀ s, m i s t ∉ S.boundary
  velocity_ne_zero : ∀ i, ∀ t ∈ paramDomain (a i), ∀ s,
    curveVelocityWithin S (a i) (m i s) t ≠ 0
  transverse : ∀ i, a i = true → ∀ b s, curveVelocityWithin S true (m i s) (endParam b) 0 ≠ 0
  landing : ∀ i, a i = true → ∀ b s, ∃ hP : P i b ∈ S.marked,
    m i s (endParam b) ∈ B.landing ⟨_, hP⟩
  meet : ∀ i j, ∀ u ∈ paramDomain (a i), ∀ t ∈ paramDomain (a j), ∀ s, m i s u = m j s t →
    i = j ∧ (∃ k : ℤ, t = u + k) ∧ (a i = true → t = u)

variable {n : ℕ} {a : Fin n → Bool} {P : Fin n → Bool → S.carrier}
  {m : Fin n → ℝ → ℝ → S.carrier}

variable {B} (h : B.IsSlidFamily a P m)

include h in
lemma IsSlidFamily.unslideCurve_notMem_boundary {i : Fin n} {t : ℝ} (ht : t ∈ innerDomain (a i))
    (s : ℝ) : (B.unslideCurve (a i) (P i) (m i s)) t ∉ S.boundary := by
  simp only [unslideCurve, if_pos ht]
  exact B.unslide_notMem_boundary (h.notMem_boundary i t ht s)

include h in
lemma IsSlidFamily.slide_unslideCurve {i : Fin n} {t : ℝ} (ht : t ∈ innerDomain (a i)) (s : ℝ) :
    B.slide ((B.unslideCurve (a i) (P i) (m i s)) t) = m i s t := by
  simp only [unslideCurve, if_pos ht]
  exact B.slide_unslide (h.notMem_boundary i t ht s)

include h in
/-- Near an end the curves with the slide undone are smooth, and their direction there is that of
the slope of the landing place. -/
theorem IsSlidFamily.end_germ {i : Fin n} (hi : a i = true) (b : Bool) (s₀ : ℝ)
    {p : S.marked} (hp : P i b = p) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun q : ℝ × ℝ => (B.unslideCurve (a i) (P i) (m i q.1)) q.2)
      (univ ×ˢ paramDomain (a i)) (s₀, endParam b) ∧
    ∃ r ρ : ℝ, m i s₀ (endParam b) = (B.box p).point !₂[0, shiftAngle r] ∧ ρ ≠ 0 ∧
      differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p
        (endVelocity S ((B.unslideCurve (a i) (P i) (m i s₀))) b) = ρ • !₂[1, r] := by
  set K := B.box p
  set e := endParam b
  set D : Set (ℝ × ℝ) := univ ×ˢ paramDomain (a i)
  have he : e ∈ paramDomain (a i) := by cases b <;> simp [e, hi, paramDomain, endParam]
  have hD : ((s₀, e) : ℝ × ℝ) ∈ D := ⟨mem_univ _, he⟩
  have hz : ∀ s, m i s (endParam b) ∈ B.landing p := fun s => by
    obtain ⟨hP, hl⟩ := h.landing i hi b s
    rwa [show (⟨_, hP⟩ : S.marked) = p from Subtype.ext hp] at hl
  obtain ⟨r, hr⟩ := hz s₀
  obtain ⟨hz₀, r', hr'⟩ := B.mem_landing (hz s₀)
  obtain rfl : r' = r := by
    have hm : !₂[0, shiftAngle r] ∈ K.coord '' K.nbhd := by
      refine K.mem_image _ (by simp) fun j => ?_
      obtain ⟨h1, h2⟩ := shiftAngle_mem r
      fin_cases j
      · simp
      · simpa [abs_of_pos h1] using h2.le.trans (by norm_num)
    have h := hr'.symm.trans ((congrArg K.coord hr.symm).trans (K.point_mem hm).2)
    exact shiftAngle_strictMono.injective
      (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h)
  obtain ⟨R, hR, hR₀, hRev⟩ := exists_unshear r'
  let V : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => K.coord (m i q.1 q.2)
  let W : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => !₂[V q 0, V q 0 * R (V q)]
  have hsm := h.contMDiffOn i (s₀, e) hD
  have hVs : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ V D (s₀, e) :=
    (K.contMDiffOn_coord.contMDiffAt (K.isOpen_nbhd.mem_nhds hz₀)).comp_contMDiffWithinAt
      (s₀, e) hsm
  have hV0 : V (s₀, e) = !₂[0, shiftAngle r'] := hr'
  have hWs : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ W D (s₀, e) := by
    have h : ContDiffAt ℝ ∞
        (fun v : EuclideanSpace ℝ (Fin 2) => (!₂[v 0, v 0 * R v] : EuclideanSpace ℝ (Fin 2)))
        (V (s₀, e)) := by
      rw [hV0]
      refine contDiffAt_euclidean.2 fun j => ?_
      have h0 := (contDiff_piLp_apply (𝕜 := ℝ) (E := fun _ : Fin 2 => ℝ) (n := ∞) (i := 0)
        (p := 2)).contDiffAt (x := !₂[0, shiftAngle r'])
      fin_cases j
      · simpa using h0
      · simpa using h0.mul hR
    exact h.contMDiffAt.comp_contMDiffWithinAt (s₀, e) hVs
  have hin : ∀ᶠ q in 𝓝[D] (s₀, e),
      (B.unslideCurve (a i) (P i) (m i q.1)) q.2 = K.point (W q) ∧ W q ∈ K.coord '' K.nbhd := by
    have h1 := hVs.continuousWithinAt.eventually
      (show ∀ᶠ v in 𝓝 (V (s₀, e)), _ from hV0.symm ▸ hRev)
    have h2 := hsm.continuousWithinAt.eventually (K.isOpen_nbhd.eventually_mem hz₀)
    have h3 : ∀ᶠ q in 𝓝[D] ((s₀, e) : ℝ × ℝ), |q.2 - e| < 1 :=
      nhdsWithin_le_nhds (((continuous_snd.sub continuous_const).abs.tendsto _).eventually
        (eventually_lt_nhds (by simp [e])))
    filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with q ⟨hRe, hx1, hy1⟩ hn hq3 hqD
    have hWi : W q ∈ K.coord '' K.nbhd := by
      refine K.mem_image _ (by simpa [W] using K.coord_nonneg _ hn) fun j => ?_
      fin_cases j
      · simpa [W] using hx1.le.trans one_le_two
      · simpa [W] using hy1.le.trans one_le_two
    refine ⟨?_, hWi⟩
    rcases mem_innerDomain_or_eq_endParam hqD.2 with hq | ⟨-, c, hc⟩
    · have hb := h.notMem_boundary i q.2 hq q.1
      have hx : 0 < V q 0 := B.coord_pos hn hb
      obtain ⟨hpn, hpc⟩ := K.point_mem hWi
      have hpb : K.point (W q) ∉ S.boundary := fun h => hx.ne' <| by
        simpa [hpc, W] using (K.coord_zero_iff _ hpn).2 h
      rw [unslideCurve, if_pos hq, B.unslide_eq_of_slide_eq hpb ?_]
      rw [B.slide_eq hpn hpb, hpc]
      show K.point (shiftPlane !₂[V q 0, V q 0 * R (V q)]) = _
      rw [shiftPlane_slopePoint hx.ne' hx1.le hy1.le, hRe]
      refine Eq.trans (congrArg K.point ?_) (K.point_coord _ hn)
      ext j
      fin_cases j <;> simp [V]
    · obtain rfl : c = b := by
        rw [hc] at hq3
        cases b <;> cases c <;> simp [e, endParam] at hq3 ⊢
      have hV : V q 0 = 0 := by
        obtain ⟨hn', rr, hrr⟩ := B.mem_landing (hz q.1)
        simp only [V, hc]
        rw [hrr]
        simp
      have hW : W q = 0 := by
        ext j
        fin_cases j <;> simp [W, hV]
      rw [hW, hc, B.unslideCurve_end hi, hp, ← K.coord_self, K.point_coord _ K.mem_nbhd]
  have hsmooth : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun q : ℝ × ℝ => (B.unslideCurve (a i) (P i) (m i q.1)) q.2) D (s₀, e) := by
    have hK := hin.self_of_nhdsWithin hD
    refine (ContMDiffWithinAt.congr_of_eventuallyEq ?_ (hin.mono fun q h => h.1) hK.1)
    exact ((K.contMDiffOn_point _ hK.2).comp' (s₀, e) hWs).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (hin.mono fun q h => h.2))
  refine ⟨hsmooth, ?_⟩
  -- the derivative at the end
  set J := paramDomain (a i)
  have hline : Tendsto (fun t : ℝ => (s₀, t)) (𝓝[J] e) (𝓝[D] (s₀, e)) :=
    (Continuous.prodMk_right s₀).continuousWithinAt.tendsto_nhdsWithin fun t ht => ⟨mem_univ _, ht⟩
  have hslice : ∀ {f : ℝ × ℝ → S.carrier},
      ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ f D (s₀, e) →
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => f (s₀, t)) J e := fun {f} hf =>
    (hf.comp e (contMDiffWithinAt_const.prodMk contMDiffWithinAt_id)
      fun t ht => ⟨mem_univ _, ht⟩).mdifferentiableWithinAt (by simp)
  have hu : UniqueDiffWithinAt ℝ J e := uniqueDiffOn_paramDomain _ e he
  have hd1 := K.hasDerivWithinAt_coord (hslice hsm) hz₀
  have hd2 := K.hasDerivWithinAt_coord (hslice hsmooth)
    (by rw [B.unslideCurve_end hi, hp]; exact K.mem_nbhd)
  set u := differential (𝓡∂ 2) (𝓡 2) K.coord (m i s₀ e)
    (curveVelocityWithin S (a i) (m i s₀) e)
  set w := differential (𝓡∂ 2) (𝓡 2) K.coord ((B.unslideCurve (a i) (P i) (m i s₀)) e)
    (curveVelocityWithin S (a i) ((B.unslideCurve (a i) (P i) (m i s₀))) e)
  have hev : ∀ᶠ t in 𝓝[J] e, K.coord ((B.unslideCurve (a i) (P i) (m i s₀)) t) = W (s₀, t) := by
    filter_upwards [hline.eventually hin] with t ht
    rw [ht.1, (K.point_mem ht.2).2]
  have pr := fun (j : Fin 2) (f : ℝ → EuclideanSpace ℝ (Fin 2)) {f' : EuclideanSpace ℝ (Fin 2)}
      (h : HasDerivWithinAt f f' J e) =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt e h
  have hu0 : HasDerivWithinAt (fun t => V (s₀, t) 0) (u 0) J e := pr 0 _ hd1
  have hW1 : HasDerivWithinAt (fun t => V (s₀, t) 0 * R (V (s₀, t))) (u 0 * r') J e := by
    have hRd : DifferentiableWithinAt ℝ (fun t => R (V (s₀, t))) J e :=
      ((show ContDiffAt ℝ ∞ R (V (s₀, e)) from hV0.symm ▸ hR).differentiableAt
        (by simp)).comp_differentiableWithinAt e hd1.differentiableWithinAt
    refine (hu0.mul hRd.hasDerivWithinAt).congr_deriv ?_
    rw [hV0, hR₀]
    simp
  have hw0 : w 0 = u 0 := hu.eq_deriv _ (pr 0 _ hd2) (hu0.congr_of_eventuallyEq
    (hev.mono fun t ht => by simp [ht, W]) (by simp [hev.self_of_nhdsWithin he, W]))
  have hw1 : w 1 = u 0 * r' := hu.eq_deriv _ (pr 1 _ hd2) (hW1.congr_of_eventuallyEq
    (hev.mono fun t ht => by simp [ht, W]) (by simp [hev.self_of_nhdsWithin he, W]))
  have hu0ne : u 0 ≠ 0 := by
    rw [ne_eq, K.differential_zero_iff hz₀
      (((K.coord_zero_iff _ hz₀).1) (by rw [hr']; simp))]
    rw [hi]
    exact h.transverse i hi b s₀
  have hwp : w = differential (𝓡∂ 2) (𝓡 2) K.coord p
      (curveVelocityWithin S true ((B.unslideCurve (a i) (P i) (m i s₀))) e) := by
    simp only [w, hi, B.unslideCurve_end rfl, hp, e]
  refine ⟨r', (bif b then -1 else 1) * u 0, hr.symm, mul_ne_zero (by cases b <;> norm_num) hu0ne,
    ?_⟩
  rw [endVelocity, map_smul, ← hwp, mul_smul]
  congr 1
  ext j
  fin_cases j <;> simp [hw0, hw1]


/-- With the slide undone the curves form a smooth family. -/
theorem IsSlidFamily.contMDiffOn_unslideCurve (h : B.IsSlidFamily a P m) (i : Fin n) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
        (fun q : ℝ × ℝ => (B.unslideCurve (a i) (P i) (m i q.1)) q.2)
      (univ ×ˢ paramDomain (a i)) := by
  rintro ⟨s, t⟩ ⟨-, ht⟩
  rcases mem_innerDomain_or_eq_endParam ht with hin | ⟨hi, b, rfl⟩
  · refine ((B.contMDiffAt_unslide (h.notMem_boundary i t hin s)).comp_contMDiffWithinAt (s, t)
      (h.contMDiffOn i (s, t) ⟨mem_univ _, ht⟩)).congr_of_eventuallyEq ?_
      (by simp [unslideCurve, hin])
    filter_upwards [nhdsWithin_le_nhds ((continuous_snd.tendsto ((s, t) : ℝ × ℝ)).eventually
      ((isOpen_innerDomain _).eventually_mem hin))] with q hq
    simp [unslideCurve, hq]
  · obtain ⟨hP, -⟩ := h.landing i hi b s
    exact (h.end_germ hi b s (p := ⟨_, hP⟩) rfl).1

/-- With the slide undone the curves form diagrams. -/
theorem IsSlidFamily.isTransverse (h : B.IsSlidFamily a P m) (s : ℝ) :
    IsTransverseMulticurve S a fun i => (B.unslideCurve (a i) (P i) (m i s)) := by
  have hsm : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ ((B.unslideCurve (a i) (P i) (m i s)))
      (paramDomain (a i)) :=
    fun i => (h.contMDiffOn_unslideCurve i).comp
      ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn fun t ht => ⟨mem_univ _, ht⟩
  have hinner : ∀ i j, ∀ u ∈ innerDomain (a i), ∀ t ∈ innerDomain (a j),
      (B.unslideCurve (a i) (P i) (m i s)) u = (B.unslideCurve (a j) (P j) (m j s)) t → i = j ∧ ∃ k
          : ℤ, t = u + k := fun i j u hu t ht e =>
    have h' := h.meet i j u (innerDomain_subset _ hu) t (innerDomain_subset _ ht) s
      (by rw [← h.slide_unslideCurve hu s, ← h.slide_unslideCurve ht s]; exact congrArg B.slide e)
    ⟨h'.1, h'.2.1⟩
  refine ⟨fun i hi t => ?_, hsm, fun i t ht => ?_, fun i hi b => ⟨?_, fun _ => ?_⟩,
    fun i t ht => ⟨((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2
      (h.unslideCurve_notMem_boundary ht s),
      fun hm => h.unslideCurve_notMem_boundary ht s (B.mem_boundary hm)⟩,
    fun i j u hu t ht e hne => absurd (hinner i j u hu t ht e) hne,
    fun i j k u hu t ht v _ e _ => .inl (hinner i j u hu t ht e),
    fun i j hi hj c d e hne ρ hρ hv => ?_⟩
  · have hu : ∀ u, u ∈ innerDomain (a i) := fun u => by simp [hi, innerDomain]
    simp [unslideCurve, hu, h.periodic i hi s t]
  · rcases mem_innerDomain_or_eq_endParam ht with hin | ⟨hi, b, rfl⟩
    · intro h0
      refine h.velocity_ne_zero i t ht s ?_
      rw [B.curveVelocityWithin_slide ht ((hsm i t ht).mdifferentiableWithinAt (by simp))
        (h.unslideCurve_notMem_boundary hin s) (eventually_of_mem (mem_nhdsWithin_of_mem_nhds
          ((isOpen_innerDomain _).mem_nhds hin)) fun u hu => (h.slide_unslideCurve hu s).symm),
        h0, map_zero]
    · intro h0
      obtain ⟨hP, -⟩ := h.landing i hi b s
      obtain ⟨r, ρ, -, hρ, hd⟩ := (h.end_germ hi b s (p := ⟨_, hP⟩) rfl).2
      rw [hi] at h0
      rw [endVelocity, h0, smul_zero, map_zero] at hd
      exact hρ (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hd.symm)
  · simp only
    rw [B.unslideCurve_end hi]
    exact (h.landing i hi b s).1
  · obtain ⟨hP, -⟩ := h.landing i hi b s
    set p : S.marked := ⟨_, hP⟩
    obtain ⟨r, ρ, -, hρ, hd⟩ := (h.end_germ hi b s (p := p) rfl).2
    rw [ne_eq, ← (B.box p).differential_zero_iff (B.box p).mem_nbhd (B.mem_boundary p.2), hd]
    simpa using hρ
  · simp only [B.unslideCurve_end hi, B.unslideCurve_end hj] at e
    obtain ⟨hP, -⟩ := h.landing i hi c s
    set p : S.marked := ⟨_, hP⟩
    obtain ⟨r, ρ₁, h1, hρ₁, hd1⟩ := (h.end_germ hi c s (p := p) rfl).2
    obtain ⟨r', ρ₂, h2, hρ₂, hd2⟩ := (h.end_germ hj d s (p := p) e.symm).2
    have hd := hd1.symm.trans (by rw [hv, map_smul, hd2, smul_smul])
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hd
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hd
    simp at e0 e1
    rw [← e0] at e1
    obtain rfl : r = r' := mul_left_cancel₀ hρ₁ e1
    obtain ⟨rfl, -, hcd⟩ := h.meet i j (endParam c)
      (by cases c <;> simp [hi, paramDomain, endParam]) (endParam d)
      (by cases d <;> simp [hj, paramDomain, endParam]) s (h1.trans h2.symm)
    refine hne ⟨rfl, ?_⟩
    have := hcd hi
    cases c <;> cases d <;> simp [endParam] at this ⊢

/-- The diagram at time `s` of the family with the slide undone. -/
def IsSlidFamily.diagram (h : B.IsSlidFamily a P m) (s : ℝ) : CurveDiagram S :=
  ⟨n, a, fun i => (B.unslideCurve (a i) (P i) (m i s)), h.isTransverse s⟩

/-- The diagram with the slide undone is crossingless. -/
theorem IsSlidFamily.isCrossingless_diagram (h : B.IsSlidFamily a P m) (s : ℝ) :
    (h.diagram s).IsCrossingless := fun i j u hu t ht e =>
  have h' := h.meet i j u (innerDomain_subset _ hu) t (innerDomain_subset _ ht) s
    ((h.slide_unslideCurve hu s).symm.trans
      ((congrArg B.slide e).trans (h.slide_unslideCurve ht s)))
  ⟨h'.1, h'.2.1⟩

/-- Slid, the diagram with the slide undone gives back the curves. -/
theorem IsSlidFamily.slideCurve_diagram (h : B.IsSlidFamily a P m) (s : ℝ) (i : Fin n) {t : ℝ}
    (ht : t ∈ paramDomain (a i)) : B.slideCurve (h.diagram s) i t = m i s t := by
  rcases mem_innerDomain_or_eq_endParam ht with hin | ⟨hi, b, rfl⟩
  · rw [B.slideCurve_inner (h.diagram s) hin]
    exact h.slide_unslideCurve hin s
  · obtain ⟨hP, -⟩ := h.landing i hi b s
    set p : S.marked := ⟨_, hP⟩
    obtain ⟨r, ρ, hr, hρ, hd⟩ := (h.end_germ hi b s (p := p) rfl).2
    rw [B.slideCurve_end (h.diagram s) hi, hr,
      show (⟨_, (h.diagram s).isTransverse.end_mem_marked hi b⟩ : S.marked) = p from
        Subtype.ext (B.unslideCurve_end hi b (P i) (m i s))]
    show B.edgePlace p (endVelocity S ((B.unslideCurve (a i) (P i) (m i s))) b) = _
    rw [edgePlace, hd]
    simp [mul_div_cancel_left₀ r hρ]

end Canon.MarkedSurface.ShiftBoxes

end
