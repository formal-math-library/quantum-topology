import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.PositiveNormal
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Family

/-!
# One periodic tube with a positive frame

Along a framed closed curve in an oriented three-manifold there is a smooth periodic map of the
parameter and two normal coordinates with the curve in the middle, the framing as the first
derivative across and a positive frame at the middle. It can be made to agree, near the middle
and where a periodic cut off function is one, with any such map given locally.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth multiple of a smooth field of tangent vectors along a map is smooth. -/
theorem contMDiff_smul_field {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → TangentBundle I M} (hF : ContMDiff 𝓘(ℝ, P) I.tangent ∞ F) {a : P → ℝ}
    (ha : ContDiff ℝ ∞ a) :
    ContMDiff 𝓘(ℝ, P) I.tangent ∞ fun p => (⟨(F p).proj, a p • (F p).2⟩ : TangentBundle I M) := by
  intro p
  set x := (F p).proj
  set U := (fun q => (F q).proj) ⁻¹' (extChartAt I x).source
  have hproj : Continuous fun q => (F q).proj :=
    ((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp hF).continuous
  have hU : IsOpen U := (isOpen_extChartAt_source x).preimage hproj
  have hp : p ∈ U := mem_extChartAt_source x
  have hc : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E × E) ∞ (fun q => tangentCoord I x (F q)) U :=
    (contMDiffOn_tangentCoord x).comp hF.contMDiffOn fun q hq => hq
  have hg : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E × E) ∞
      (fun q => ((tangentCoord I x (F q)).1, a q • (tangentCoord I x (F q)).2)) U :=
    (contDiff_fst.contMDiff.comp_contMDiffOn hc).prodMk_space
      (ha.contMDiff.contMDiffOn.smul (contDiff_snd.contMDiff.comp_contMDiffOn hc))
  refine (((contMDiffOn_tangentPoint x).comp hg fun q hq => ⟨(extChartAt I x).map_source hq,
    mem_univ _⟩).contMDiffAt (hU.mem_nhds hp)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hp] with q hq
  refine (tangentPoint_tangentCoord (p := ⟨(F q).proj, a q • (F q).2⟩) hq).symm.trans ?_
  refine congrArg (tangentPoint I x) (Prod.ext rfl ?_)
  show mfderiv I 𝓘(ℝ, E) (extChartAt I x) (F q).proj (a q • (F q).2) = _
  exact map_smul _ _ _

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Third vectors completing two given ones to a positive frame form a convex set. -/
theorem isPositiveFrame_triple_convex (hE : finrank ℝ E = 3)
    {o : Orientation ℝ E (Fin (finrank ℝ E))} {a b c c' : E} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (hc : s ≠ 0 → IsPositiveFrame o (triple hE a b c))
    (hc' : t ≠ 0 → IsPositiveFrame o (triple hE a b c')) :
    IsPositiveFrame o (triple hE a b (s • c + t • c')) := by
  induction o using Module.Ray.ind with | h f hf =>
  simp only [isPositiveFrame_rayOfNeZero] at hc hc' ⊢
  rw [← triple_update hE a b c, AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
    AlternatingMap.map_update_smul, triple_update, triple_update, smul_eq_mul, smul_eq_mul]
  rcases hs.eq_or_lt with rfl | hs'
  · rw [zero_mul, zero_add]
    obtain rfl : t = 1 := by linarith
    linarith [hc' one_ne_zero]
  · have h₁ := mul_pos hs' (hc hs'.ne')
    rcases ht.eq_or_lt with rfl | ht'
    · linarith
    · linarith [mul_pos ht' (hc' ht'.ne')]

variable [BoundarylessManifold I M]

/-- A tube about one framed closed curve with a positive frame in the middle, agreeing with a
given local one where the cut off function is one. -/
theorem exists_tube (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M)
    {b : ℝ → TangentBundle I M} (hb : ContMDiff 𝓘(ℝ) I.tangent ∞ b) (hper : Periodic b 1)
    (hind : ∀ t, LinearIndependent ℝ ![curveVelocity I (fun u => (b u).proj) t, (b t).2])
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβper : Periodic β 1) (hβ01 : ∀ t, β t ∈ Icc (0 : ℝ) 1)
    {Θ : Set (ℝ × (Fin 2 → ℝ))} (hΘ : IsOpen Θ) (hΘ0 : ∀ t ∈ tsupport β, (t, 0) ∈ Θ)
    {θ : ℝ × (Fin 2 → ℝ) → M} (hθ : ContMDiffOn 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ∞ θ Θ)
    (hθper : ∀ t w, θ (t + 1, w) = θ (t, w))
    (hθ0 : ∀ t, (t, 0) ∈ Θ → θ (t, 0) = (b t).proj)
    (hθ1 : ∀ t ∈ tsupport β, differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => θ (t, w)) 0 ![1, 0] =
      ((b t).2 : E))
    (hθpos : ∀ t ∈ tsupport β, IsPositiveFrame (o.orient (b t).proj)
      (triple hE (curveVelocity I (fun u => (b u).proj) t : E) ((b t).2 : E)
        (differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => θ (t, w)) 0 ![0, 1]))) :
    ∃ ψ : ℝ × (Fin 2 → ℝ) → M, ContMDiff 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ∞ ψ ∧
      (∀ t w, ψ (t + 1, w) = ψ (t, w)) ∧ (∀ t, ψ (t, 0) = (b t).proj) ∧
      (∀ t, differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => ψ (t, w)) 0 ![1, 0] = ((b t).2 : E)) ∧
      (∀ t, IsPositiveFrame (o.orient (b t).proj)
        (triple hE (curveVelocity I (fun u => (b u).proj) t : E) ((b t).2 : E)
          (differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => ψ (t, w)) 0 ![0, 1]))) ∧
      ∃ η > 0, ∀ t w, ‖w‖ < η → β t = 1 → ψ (t, w) = θ (t, w) := by
  classical
  obtain ⟨q, hq, hqper, hqp, hqpos⟩ := exists_positive_normal hE o hb hper hind
  set γ : ℝ → M := fun t => (b t).proj
  have hγ : ContMDiff 𝓘(ℝ) I ∞ γ :=
    (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp hb
  set G₀ : (ℝ × ℝ) × (Fin 2 → ℝ) → M := fun z =>
    if β z.1.2 = 0 then γ z.1.2 else θ (z.1.2, β z.1.2 • z.2)
  set S : ((ℝ × ℝ) × (Fin 2 → ℝ)) → ℝ × (Fin 2 → ℝ) := fun z => (z.1.2, β z.1.2 • z.2)
  have hS : ContDiff ℝ ∞ S := (contDiff_snd.comp contDiff_fst).prodMk
    ((hβ.comp (contDiff_snd.comp contDiff_fst)).smul contDiff_snd)
  set A : Set ((ℝ × ℝ) × (Fin 2 → ℝ)) := (fun z => z.1.2) ⁻¹' (tsupport β)ᶜ
  -- near the middle over the support the formula with the local map holds
  set B : Set ((ℝ × ℝ) × (Fin 2 → ℝ)) := S ⁻¹' Θ ∩
    (fun z => (z.1.2, (0 : Fin 2 → ℝ))) ⁻¹' Θ
  have hA : IsOpen A := (isClosed_tsupport β).isOpen_compl.preimage (by fun_prop)
  have hB : IsOpen B :=
    (hΘ.preimage hS.continuous).inter (hΘ.preimage (by fun_prop))
  have hA0 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin 2 → ℝ)) I ∞ G₀ A :=
    (hγ.comp (contDiff_snd.comp contDiff_fst).contMDiff).contMDiffOn.congr fun z hz =>
      if_pos (image_eq_zero_of_notMem_tsupport hz)
  have hB0 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin 2 → ℝ)) I ∞ G₀ B := by
    refine (hθ.comp hS.contMDiff.contMDiffOn fun z hz => hz.1).congr fun z hz => ?_
    by_cases h : β z.1.2 = 0
    · simp only [G₀, if_pos h, S, comp_apply, h, zero_smul]
      exact (hθ0 _ hz.2).symm
    · simp only [G₀, if_neg h, S, comp_apply]
  have h0 : ∀ p : ℝ × ℝ, (p, (0 : Fin 2 → ℝ)) ∈ A ∪ B := fun p => by
    by_cases hp : p.2 ∈ tsupport β
    · refine Or.inr ⟨?_, hΘ0 _ hp⟩
      show (p.2, β p.2 • (0 : Fin 2 → ℝ)) ∈ Θ
      rw [smul_zero]
      exact hΘ0 _ hp
    · exact Or.inl hp
  let R : Fin 2 → ℝ × ℝ → TangentBundle I M :=
    ![fun p => ⟨(b p.2).proj, (1 - β p.2) • (b p.2).2⟩,
      fun p => ⟨(q p.2).proj, (1 - β p.2) • (q p.2).2⟩]
  have hR : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (R i) := fun i => by
    fin_cases i
    · exact contMDiff_smul_field (hb.comp contDiff_snd.contMDiff)
        (contDiff_const.sub (hβ.comp contDiff_snd))
    · exact contMDiff_smul_field (hq.comp contDiff_snd.contMDiff)
        (contDiff_const.sub (hβ.comp contDiff_snd))
  have hγper : ∀ t, γ (t + 1) = γ t := fun t => congrArg TotalSpace.proj (hper t)
  have hRper : ∀ i p, R i (p + ((0, 1) : ℝ × ℝ)) = R i p := fun i p => by
    have hscale : ∀ {x y : TangentBundle I M}, x = y → ∀ c : ℝ,
        (⟨x.proj, c • x.2⟩ : TangentBundle I M) = ⟨y.proj, c • y.2⟩ := fun h _ => h ▸ rfl
    fin_cases i
    · simpa [R, hβper p.2] using hscale (hper p.2) (1 - β p.2)
    · simpa [R, hβper p.2] using hscale (hqper p.2) (1 - β p.2)
  obtain ⟨G, hG, hGp, hGm, hGd, η, hη, hGe⟩ := exists_add_linear_family (hA.union hB) h0
    (hA0.union_of_isOpen hB0 hA hB) (fun p w => by simp [G₀, hβper p.2, hγper, hθper])
    hR hRper
    (fun i p => by
      have e : G₀ (p, 0) = γ p.2 := by
        by_cases h : β p.2 = 0
        · exact if_pos h
        · simp only [G₀, if_neg h, smul_zero]
          exact hθ0 _ (hΘ0 _ (subset_tsupport β h))
      rw [e]
      fin_cases i <;> simp [R, γ, hqp])
  have hd₀ : ∀ t (w : Fin 2 → ℝ), differential 𝓘(ℝ, Fin 2 → ℝ) I
      (fun w => G₀ ((Real.smoothTransition 1, t), w)) 0 w =
      β t • differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => θ (t, w)) 0 w := by
    intro t w
    by_cases h : β t = 0
    · rw [show (fun w => G₀ ((Real.smoothTransition 1, t), w)) = fun _ => γ t from
        funext fun w => if_pos h, h, zero_smul,
        show differential 𝓘(ℝ, Fin 2 → ℝ) I (fun _ : Fin 2 → ℝ => γ t) 0 = 0 from mfderiv_const]
      rfl
    · let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := β t • ContinuousLinearMap.id ℝ _
      have hd : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) I (fun w => θ (t, w)) (L 0) := by
        rw [map_zero]
        exact mdifferentiableAt_slice hΘ hθ (hΘ0 t (subset_tsupport β h))
      have hc := hd.hasMFDerivAt.comp (0 : Fin 2 → ℝ) L.hasFDerivAt.hasMFDerivAt
      have e : (fun w => G₀ ((Real.smoothTransition 1, t), w)) = (fun w => θ (t, w)) ∘ L :=
        funext fun w => by simp [G₀, L, h]
      show mfderiv 𝓘(ℝ, Fin 2 → ℝ) I _ 0 w = _
      rw [e, hc.mfderiv, map_zero]
      exact map_smul (differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => θ (t, w)) 0) (β t) w
  let bv : ℝ → E := fun t => (b t).2
  let qv : ℝ → E := fun t => (q t).2
  have hd : ∀ t w, differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => G ((1, t), w)) 0 w =
      β t • differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => θ (t, w)) 0 w +
        (w 0 • (1 - β t) • bv t + w 1 • (1 - β t) • qv t) := fun t w =>
    (hGd 1 t w).trans (congrArg₂ (fun x y : E => x + y) (hd₀ t w) (Fin.sum_univ_two _))
  refine ⟨fun z => G ((1, z.1), z.2),
    hG.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contMDiff,
    fun t w => by simpa using hGp (1, t) w, fun t => (hGm 1 t).trans ?_, fun t => ?_, fun t => ?_,
    η, hη, fun t w hw ht => ?_⟩
  · by_cases h : β t = 0
    · exact if_pos h
    · simp only [G₀, if_neg h, smul_zero]
      exact hθ0 _ (hΘ0 _ (subset_tsupport β h))
  · rw [hd]
    show _ = bv t
    by_cases h : β t = 0
    · simp [h]
    · rw [hθ1 t (subset_tsupport β h)]
      show β t • bv t + _ = _
      simp [← add_smul]
  · have e : differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => G ((1, t), w)) 0 ![0, 1] =
        β t • differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => θ (t, w)) 0 ![0, 1] +
          (1 - β t) • qv t := by
      rw [hd]
      simp
    show IsPositiveFrame _ (triple hE _ _
      (differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => G ((1, t), w)) 0 ![0, 1]))
    rw [e]
    exact isPositiveFrame_triple_convex hE (hβ01 t).1 (by linarith [(hβ01 t).2]) (by ring)
      (fun h => hθpos t (subset_tsupport β h)) fun _ => hqpos t
  · refine (hGe 1 t w hw fun i => ?_).trans ?_
    · fin_cases i <;> simp [R, ht] <;> rfl
    · simp [G₀, ht]

end Canon.Skein

end
