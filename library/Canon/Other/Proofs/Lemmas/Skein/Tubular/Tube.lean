import Canon.Other.Proofs.Lemmas.Skein.Tubular.Frame
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Radius
import Canon.Other.Proofs.Skein.Threading

/-!
# Tubes about the components of a framed link

A framed link in an oriented three-manifold has thin tubes about its components: smooth periodic
maps of the parameter and two normal coordinates that follow the components, have the framing as
first derivative across, carry the standard frame to positive frames, and are jointly injective
modulo the period. The bands of a tube along its first coordinate are bands of the link.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The images of the standard frame by the differential of a map of a tube. -/
def tubeFrame (hE : finrank ℝ E = 3) (ψ : ℝ × (Fin 2 → ℝ) → M) (z : ℝ × (Fin 2 → ℝ)) :
    Fin (finrank ℝ E) → E :=
  triple hE (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ψ z (1, 0))
    (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ψ z (0, ![1, 0]))
    (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ψ z (0, ![0, 1]))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- At the middle, the frame is the velocity and the two derivatives across. -/
theorem tubeFrame_middle (hE : finrank ℝ E = 3) {ψ : ℝ × (Fin 2 → ℝ) → M}
    (hψ : ContMDiff 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ∞ ψ) (t : ℝ) :
    tubeFrame (I := I) hE ψ (t, 0) =
      triple hE (curveVelocity I (fun t => ψ (t, 0)) t : E)
        (differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => ψ (t, w)) 0 ![1, 0])
        (differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => ψ (t, w)) 0 ![0, 1]) := by
  have hd := fun v => differential_member_middle (G := fun z : (ℝ × ℝ) × (Fin 2 → ℝ) =>
    ψ (z.1.2, z.2)) (hψ.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contMDiff)
    0 t v
  unfold tubeFrame
  rw [hd (1, 0), hd (0, ![1, 0]), hd (0, ![0, 1])]
  simp
  rfl

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- A map of a tube with a positive frame at a point has injective differential there. -/
theorem injective_of_isPositiveFrame (hE : finrank ℝ E = 3) {ψ : ℝ × (Fin 2 → ℝ) → M}
    {z : ℝ × (Fin 2 → ℝ)} {o : Orientation ℝ E (Fin (finrank ℝ E))}
    (h : IsPositiveFrame o (tubeFrame (I := I) hE ψ z)) :
    Injective (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ψ z) := by
  have hind : LinearIndependent ℝ (tubeFrame (I := I) hE ψ z) := by
    obtain ⟨f, -, -, hf⟩ := h
    by_contra hn
    rw [f.map_linearDependent _ hn] at hf
    exact lt_irrefl 0 hf
  have hli := (linearIndependent_triple_iff hE).1 hind
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : v = v.1 • ((1 : ℝ), (0 : Fin 2 → ℝ)) +
      (v.2 0 • ((0 : ℝ), ![1, 0]) + v.2 1 • ((0 : ℝ), ![0, 1])) := by
    refine Prod.ext (by simp) ?_
    ext j
    fin_cases j <;> simp
  rw [hv', map_add, map_add, map_smul, map_smul, map_smul] at hv
  have h0 := Fintype.linearIndependent_iff.1 hli ![v.1, v.2 0, v.2 1] (by
    rw [Fin.sum_univ_three]
    simpa [add_assoc] using hv)
  refine Prod.ext (h0 0) (funext fun j => ?_)
  fin_cases j
  exacts [h0 1, h0 2]

/-- Positivity of the frame of a tube is an open condition. -/
theorem eventually_isPositiveFrame_tubeFrame (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M)
    {ψ : ℝ × (Fin 2 → ℝ) → M} (hψ : ContMDiff 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ∞ ψ)
    {z₀ : ℝ × (Fin 2 → ℝ)} (h : IsPositiveFrame (o.orient (ψ z₀)) (tubeFrame (I := I) hE ψ z₀)) :
    ∀ᶠ z in 𝓝 z₀, IsPositiveFrame (o.orient (ψ z)) (tubeFrame (I := I) hE ψ z) := by
  obtain ⟨D, hD, -, -, hev⟩ := exists_chart_det hE o (ψ z₀)
  set φ := extChartAt I (ψ z₀)
  have hF : ContDiffAt ℝ ∞ (φ ∘ ψ) z₀ :=
    ((contMDiffAt_extChartAt (n := ∞)).comp z₀ (hψ z₀)).contDiffAt
  let L : (ℝ × (Fin 2 → ℝ)) → ℝ × (Fin 2 → ℝ) → E := fun z v => fderiv ℝ (φ ∘ ψ) z v
  have hL : ∀ v, ContinuousAt (fun z => L z v) z₀ := fun v =>
    ((hF.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
  have hc : ContinuousAt
      (fun z => D (L z (1, 0)) (L z (0, ![1, 0])) (L z (0, ![0, 1]))) z₀ :=
    hD.continuousAt.comp_of_eq (f := fun z => (L z (1, 0), L z (0, ![1, 0]), L z (0, ![0, 1])))
      ((hL _).prodMk ((hL _).prodMk (hL _))) rfl
  have hiff : ∀ᶠ z in 𝓝 z₀, IsPositiveFrame (o.orient (ψ z)) (tubeFrame (I := I) hE ψ z) ↔
      0 < D (L z (1, 0)) (L z (0, ![1, 0])) (L z (0, ![0, 1])) := by
    filter_upwards [hψ.continuous.continuousAt.eventually hev] with z hz
    have hφ : MDifferentiableAt I 𝓘(ℝ, E) φ (ψ z) :=
      mdifferentiableAt_extChartAt (by rw [← extChartAt_source I]; exact hz.1)
    let D₀ : ℝ × (Fin 2 → ℝ) →L[ℝ] E :=
      (differential I 𝓘(ℝ, E) φ (ψ z)).comp (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ψ z)
    have h' : HasFDerivAt (φ ∘ ψ) D₀ z := hasMFDerivAt_iff_hasFDerivAt.1
      (hφ.hasMFDerivAt.comp z (hψ.mdifferentiableAt (by simp)).hasMFDerivAt)
    refine (hz.2 _ _ _).trans ?_
    simp only [L, h'.fderiv]
    rfl
  have h₀ := (Eventually.self_of_nhds hiff).1 h
  filter_upwards [hiff, hc.eventually_const_lt h₀] with z hz hpos using hz.2 hpos

variable [BoundarylessManifold I M] [T2Space M]

omit [BoundarylessManifold I M] in
/-- Maps along the components with positive frames in the middle are tubes on a common radius. -/
theorem exists_tube_radius (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M)
    (K : FramedLink I M) {ψ : Fin K.numComponents → ℝ × (Fin 2 → ℝ) → M}
    (hψ : ∀ c, ContMDiff 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ∞ (ψ c))
    (hper : ∀ c t w, ψ c (t + 1, w) = ψ c (t, w)) (hmid : ∀ c t, ψ c (t, 0) = K.curve c t)
    (hpos : ∀ c t, IsPositiveFrame (o.orient (K.curve c t)) (tubeFrame (I := I) hE (ψ c) (t, 0))) :
    ∃ ε > 0,
      (∀ c t w, ‖w‖ ≤ ε →
        IsPositiveFrame (o.orient (ψ c (t, w))) (tubeFrame (I := I) hE (ψ c) (t, w)) ∧
          Injective (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I (ψ c) (t, w))) ∧
      ∀ c c' t t' w w', ‖w‖ ≤ ε → ‖w'‖ ≤ ε → ψ c (t, w) = ψ c' (t', w') →
        c = c' ∧ w = w' ∧ ∃ k : ℤ, t' = t + k := by
  have hk : ∀ c t (k : ℤ) w, ψ c (t + k, w) = ψ c (t, w) := fun c t k w => by
    simpa using (show Periodic (fun t => ψ c (t, w)) 1 from fun t => hper c t w).int_mul k t
  obtain ⟨ε, hε, hε'⟩ := exists_radius (G := fun c z => ψ c (z.1.2, z.2))
    (fun c => (hψ c).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contMDiff)
    (fun c p w => hper c p.2 w)
    (fun u _ i j s t h => by
      simp only [hmid] at h
      exact K.isFramedLinkBand.injective i j s t h)
    (fun u _ c t => injective_of_isPositiveFrame hE (hpos c t))
  obtain ⟨hinj, hjoint⟩ := hε' 0 (left_mem_Icc.2 zero_le_one)
  have hev : ∀ᶠ w in 𝓝 (0 : Fin 2 → ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ c,
      IsPositiveFrame (o.orient (ψ c (t, w))) (tubeFrame (I := I) hE (ψ c) (t, w)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    rw [eventually_all]
    exact fun c => (Continuous.tendsto' (f := fun z : (Fin 2 → ℝ) × ℝ => (z.2, z.1)) (by fun_prop)
      (0, t) _ rfl).eventually (eventually_isPositiveFrame_tubeFrame hE o (hψ c)
        (by rw [hmid]; exact hpos c t))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε (r / 2), by positivity, fun c t w hw => ⟨?_, hinj c t w
    (hw.trans (min_le_left _ _))⟩, fun c c' t t' w w' hw hw' h => hjoint c c' t t' w w'
      (hw.trans (min_le_left _ _)) (hw'.trans (min_le_left _ _)) h⟩
  have h := hr' (show dist w 0 < r by rw [dist_zero_right]; linarith [min_le_right ε (r / 2)])
    (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ c
  have hs : differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I (ψ c) (t, w) =
      differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I (ψ c) (Int.fract t, w) := by
    have hsh := ((hasFDerivAt_id (𝕜 := ℝ) (t, w)).add_const
      ((-⌊t⌋ : ℝ), (0 : Fin 2 → ℝ))).hasMFDerivAt
    have e : id (t, w) + ((-⌊t⌋ : ℝ), (0 : Fin 2 → ℝ)) = (Int.fract t, w) := by
      simp [Int.fract, sub_eq_add_neg]
    have hd := ((hψ c).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      (f := fun x : ℝ × (Fin 2 → ℝ) => id x + ((-⌊t⌋ : ℝ), (0 : Fin 2 → ℝ))) (t, w) hsh
    rw [e] at hd
    have heq : (ψ c ∘ fun x : ℝ × (Fin 2 → ℝ) => id x + ((-⌊t⌋ : ℝ), (0 : Fin 2 → ℝ))) = ψ c :=
      funext fun x => by
        show ψ c (x.1 + (-⌊t⌋ : ℝ), x.2 + 0) = ψ c x
        simpa using hk c x.1 (-⌊t⌋) x.2
    rw [heq] at hd
    exact hd.mfderiv.trans (ContinuousLinearMap.comp_id _)
  have hfr : tubeFrame (I := I) hE (ψ c) (t, w) = tubeFrame (I := I) hE (ψ c) (Int.fract t, w) := by
    unfold tubeFrame
    rw [hs]
  have hpt : ψ c (Int.fract t, w) = ψ c (t, w) := by
    rw [← hk c (Int.fract t) ⌊t⌋ w, Int.fract_add_floor]
  rw [hfr, ← hpt]
  exact h

/-- A framed link in an oriented three-manifold has tubes about its components. -/
theorem exists_tubes (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M) (K : FramedLink I M) :
    ∃ (ψ : Fin K.numComponents → ℝ × (Fin 2 → ℝ) → M),
      (∀ c, ContMDiff 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ∞ (ψ c)) ∧
      (∀ c t w, ψ c (t + 1, w) = ψ c (t, w)) ∧ (∀ c t, ψ c (t, 0) = K.curve c t) ∧
      (∀ c t, differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => ψ c (t, w)) 0 ![1, 0] =
        ((K.band c t).2 : E)) ∧
      ∃ ε > 0,
        (∀ c t w, ‖w‖ ≤ ε →
          IsPositiveFrame (o.orient (ψ c (t, w))) (tubeFrame (I := I) hE (ψ c) (t, w)) ∧
            Injective (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I (ψ c) (t, w))) ∧
        ∀ c c' t t' w w', ‖w‖ ≤ ε → ‖w'‖ ≤ ε → ψ c (t, w) = ψ c' (t', w') →
          c = c' ∧ w = w' ∧ ∃ k : ℤ, t' = t + k := by
  have h : ∀ c, ∃ ψ : ℝ × (Fin 2 → ℝ) → M, ContMDiff 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ∞ ψ ∧
      (∀ t w, ψ (t + 1, w) = ψ (t, w)) ∧ (∀ t, ψ (t, 0) = (K.band c t).proj) ∧
      (∀ t, differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => ψ (t, w)) 0 ![1, 0] =
        ((K.band c t).2 : E)) ∧
      ∀ t, IsPositiveFrame (o.orient (K.band c t).proj)
        (triple hE (curveVelocity I (fun u => (K.band c u).proj) t : E) ((K.band c t).2 : E)
          (differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => ψ (t, w)) 0 ![0, 1])) := by
    intro c
    have h0 : tsupport (fun _ : ℝ => (0 : ℝ)) = ∅ := tsupport_eq_empty_iff.2 rfl
    obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅, -⟩ := exists_tube hE o (K.isFramedLinkBand.smooth c)
      (K.isFramedLinkBand.periodic c) (K.isFramedLinkBand.independent c)
      (β := fun _ => 0) contDiff_const (fun _ => rfl) (fun _ => ⟨le_rfl, zero_le_one⟩)
      (Θ := ∅) isOpen_empty (θ := fun z => (K.band c z.1).proj) (by simp [h0])
      (contMDiffOn_empty) (fun t w => congrArg TotalSpace.proj (K.isFramedLinkBand.periodic c t))
      (by simp) (by simp [h0]) (by simp [h0])
    exact ⟨ψ, h₁, h₂, h₃, h₄, h₅⟩
  choose ψ h₁ h₂ h₃ h₄ h₅ using h
  refine ⟨ψ, h₁, h₂, h₃, h₄, exists_tube_radius hE o K h₁ h₂ h₃ fun c t => ?_⟩
  rw [tubeFrame_middle hE (h₁ c), h₄, show (fun t => ψ c (t, 0)) = fun u => (K.band c u).proj from
    funext (h₃ c)]
  exact h₅ c t

end Canon.Skein

end
