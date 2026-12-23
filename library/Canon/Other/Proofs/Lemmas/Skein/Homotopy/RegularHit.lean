import Canon.Other.Proofs.Lemmas.Skein.Homotopy.EmbeddedFamily
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Regular hits of a moving curve and a fixed one

A family of curves meets a fixed curve regularly when it does so at interior points and the
velocity in the parameter, that along the moving curve and that of the fixed curve are
independent. In a chart this says that the derivative of the difference of the coordinates is
injective, so regular hits are isolated and stay regular under small changes.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (I) in
/-- At `q = (s, t, u)`: if the point `(s, t)` of the family is the point `u` of the curve, then it
is interior and the three velocities there are independent. -/
def IsRegularHit (Φ : ℝ × ℝ → TangentBundle I M) (k : ℝ → M) (q : ℝ × ℝ × ℝ) : Prop :=
  (Φ (q.1, q.2.1)).proj = k q.2.2 → I.IsInteriorPoint (k q.2.2) ∧
    LinearIndependent ℝ (M := E) ![curveVelocity I (fun s => (Φ (s, q.2.1)).proj) q.1,
      curveVelocity I (fun t => (Φ (q.1, t)).proj) q.2.1, curveVelocity I k q.2.2]

variable (I) in
/-- The difference of the coordinates of the fixed and of the moving point. -/
def hitCoord (x : M) (Φ : ℝ × ℝ → TangentBundle I M) (k : ℝ → M) (q : ℝ × ℝ × ℝ) : E :=
  extChartAt I x (k q.2.2) - (tangentCoord I x (Φ (q.1, q.2.1))).1

lemma hasDerivAt_slice' (s t : ℝ) : HasDerivAt (fun u => (u, t)) ((1 : ℝ), (0 : ℝ)) s :=
  (hasDerivAt_id s).prodMk (hasDerivAt_const s t)

variable {Φ : ℝ × ℝ → TangentBundle I M} {k : ℝ → M} {q : ℝ × ℝ × ℝ} {x : M}

lemma hasFDerivAt_hitCoord (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ (q.1, q.2.1))
    (hk : ContMDiffAt 𝓘(ℝ) I ∞ k q.2.2) (hxΦ : (Φ (q.1, q.2.1)).proj ∈ (extChartAt I x).source)
    (hxk : k q.2.2 ∈ (extChartAt I x).source) :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] E, HasFDerivAt (hitCoord I x Φ k) L q ∧ ∀ h : ℝ × ℝ × ℝ,
      L h = h.2.2 • deriv (extChartAt I x ∘ k) q.2.2 -
        (h.1 • fderiv ℝ (fun r => (tangentCoord I x (Φ r)).1) (q.1, q.2.1) (1, 0) +
          h.2.1 • fderiv ℝ (fun r => (tangentCoord I x (Φ r)).1) (q.1, q.2.1) (0, 1)) := by
  have hxk' : k q.2.2 ∈ (chartAt H x).source := by rwa [← extChartAt_source I]
  have hK : DifferentiableAt ℝ (extChartAt I x ∘ k) q.2.2 :=
    (contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' hxk').comp q.2.2 hk)).differentiableAt (by simp)
  have hC := ((contDiffAt_tangentCoord hΦ hxΦ).fst.differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ (fun r => (tangentCoord I x (Φ r)).1) (q.1, q.2.1)
  let p : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let p₃ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  refine ⟨_, (hK.hasDerivAt.hasFDerivAt.comp q p₃.hasFDerivAt).sub (hC.comp q p.hasFDerivAt),
    fun h => ?_⟩
  have hp : p h = h.1 • ((1 : ℝ), (0 : ℝ)) + h.2.1 • ((0 : ℝ), (1 : ℝ)) := by simp [p]
  show h.2.2 • deriv (extChartAt I x ∘ k) q.2.2 - D (p h) = _
  rw [hp, map_add, map_smul, map_smul]

/-- At a hit, independence of the three velocities is injectivity of the derivative. -/
lemma injective_fderiv_hitCoord_iff (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ (q.1, q.2.1))
    (hk : ContMDiffAt 𝓘(ℝ) I ∞ k q.2.2) (hxk : k q.2.2 ∈ (extChartAt I x).source)
    (hhit : (Φ (q.1, q.2.1)).proj = k q.2.2) :
    Injective (fderiv ℝ (hitCoord I x Φ k) q) ↔
      LinearIndependent ℝ (M := E) ![curveVelocity I (fun s => (Φ (s, q.2.1)).proj) q.1,
        curveVelocity I (fun t => (Φ (q.1, t)).proj) q.2.1, curveVelocity I k q.2.2] := by
  obtain ⟨L, hL, hLe⟩ := hasFDerivAt_hitCoord hΦ hk (hhit ▸ hxk) hxk
  set m : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I x) (k q.2.2)
  set a : E := curveVelocity I (fun s => (Φ (s, q.2.1)).proj) q.1
  set b : E := curveVelocity I (fun t => (Φ (q.1, t)).proj) q.2.1
  set c : E := curveVelocity I k q.2.2
  have hxΦ : (Φ (q.1, q.2.1)).proj ∈ (extChartAt I x).source := hhit ▸ hxk
  have e₁ := mfderiv_extChartAt_curveVelocity_comp (γ := fun s => (s, q.2.1)) (r := q.1) hΦ
    (hasDerivAt_slice' q.1 q.2.1) hxΦ
  have e₂ := mfderiv_extChartAt_curveVelocity_comp (γ := fun t => (q.1, t)) (r := q.2.1) hΦ
    (hasDerivAt_slice q.1 q.2.1) hxΦ
  have e₃ := mfderiv_extChartAt_curveVelocity (I := I) (hk.mdifferentiableAt (by simp)) hxk
  rw [hhit] at e₁ e₂
  have hLe' : ∀ h : ℝ × ℝ × ℝ, L h = m (h.2.2 • c - (h.1 • a + h.2.1 • b)) := fun h => by
    rw [hLe h, map_sub, map_add, map_smul, map_smul, map_smul, ← e₁, ← e₂, ← e₃]
    rfl
  have hm : Injective m := injective_mfderiv_extChartAt hxk
  rw [hL.fderiv, injective_iff_map_eq_zero]
  constructor
  · intro h
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have := h (-g 0, -g 1, g 2) (by
      rw [hLe', ← map_zero m]
      refine congrArg m ?_
      rw [← hg, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      module)
    simp only [Prod.mk_eq_zero, neg_eq_zero] at this
    intro i; fin_cases i
    exacts [this.1, this.2.1, this.2.2]
  · intro h v hv
    rw [hLe', ← map_zero m] at hv
    have := Fintype.linearIndependent_iff.1 h ![-v.1, -v.2.1, v.2.2] (by
      rw [Fin.sum_univ_three, ← hm hv]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      module)
    exact Prod.ext (by simpa using this 0) (Prod.ext (by simpa using this 1)
        (by simpa using this 2))

/-- Regular hits are isolated. -/
lemma eventually_not_hit [FiniteDimensional ℝ E]
    (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ (q.1, q.2.1))
    (hk : ContMDiffAt 𝓘(ℝ) I ∞ k q.2.2) (hreg : IsRegularHit I Φ k q)
    (hhit : (Φ (q.1, q.2.1)).proj = k q.2.2) :
    ∀ᶠ q' in 𝓝[≠] q, (Φ (q'.1, q'.2.1)).proj ≠ k q'.2.2 := by
  set x := k q.2.2
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hd : DifferentiableAt ℝ (hitCoord I x Φ k) q := by
    obtain ⟨L, hL, -⟩ := hasFDerivAt_hitCoord hΦ hk (hhit ▸ hx) hx
    exact hL.differentiableAt
  have hinj := (injective_fderiv_hitCoord_iff hΦ hk hx hhit).2 (hreg hhit).2
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith
    (fderiv ℝ (hitCoord I x Φ k) q).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  refine (hd.hasFDerivAt.eventually_ne ⟨K, hK⟩ (c := 0)).mono fun q' hq' he => hq' ?_
  have hzero : ∀ r : ℝ × ℝ × ℝ, (Φ (r.1, r.2.1)).proj = k r.2.2 → hitCoord I x Φ k r = 0 :=
    fun r h => sub_eq_zero.2 (congrArg (extChartAt I x) h.symm)
  exact hzero q' he

section Open

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [T2Space M]
  {U : Set Θ} {G : Θ × ℝ × ℝ → TangentBundle I M} {θ₀ : Θ}

/-- Regular hits stay regular when the family changes slightly. -/
lemma eventually_isRegularHit (hU : IsOpen U)
    (hG : ContMDiffOn 𝓘(ℝ, Θ × ℝ × ℝ) I.tangent ∞ G (U ×ˢ univ)) (hk : ContMDiff 𝓘(ℝ) I ∞ k)
    (h0 : θ₀ ∈ U) (hreg : IsRegularHit I (fun p => G (θ₀, p)) k q) :
    ∀ᶠ r in 𝓝 (θ₀, q), IsRegularHit I (fun p => G (r.1, p)) k r.2 := by
  have hS : ∀ r ∈ U ×ˢ (univ : Set (ℝ × ℝ)), ContMDiffAt 𝓘(ℝ, Θ × ℝ × ℝ) I.tangent ∞ G r :=
    fun r hr => hG.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hr)
  have hproj : ContinuousAt (fun r : Θ × ℝ × ℝ × ℝ => (G (r.1, r.2.1, r.2.2.1)).proj) (θ₀, q) :=
    (contMDiffAt_proj_comp (hS (θ₀, q.1, q.2.1) ⟨h0, trivial⟩)).continuousAt.comp_of_eq
      (f := fun r : Θ × ℝ × ℝ × ℝ => (r.1, r.2.1, r.2.2.1)) (by fun_prop) rfl
  have hkc : ContinuousAt (fun r : Θ × ℝ × ℝ × ℝ => k r.2.2.2) (θ₀, q) :=
    hk.continuous.continuousAt.comp' (by fun_prop)
  by_cases hhit : (G (θ₀, q.1, q.2.1)).proj = k q.2.2
  swap
  · filter_upwards [(hproj.prodMk hkc).eventually_mem
      (isClosed_diagonal.isOpen_compl.mem_nhds hhit)] with r hr h using absurd h hr
  set x := k q.2.2
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hx' : (G (θ₀, q.1, q.2.1)).proj ∈ (extChartAt I x).source := hhit ▸ hx
  obtain ⟨hint, hli⟩ := hreg hhit
  let A : Θ × ℝ × ℝ × ℝ → Fin 3 → E := fun r =>
    ![fderiv ℝ (fun r' => (tangentCoord I x (G r')).1) (r.1, r.2.1, r.2.2.1) (0, 1, 0),
      fderiv ℝ (fun r' => (tangentCoord I x (G r')).1) (r.1, r.2.1, r.2.2.1) (0, 0, 1),
      deriv (extChartAt I x ∘ k) r.2.2.2]
  have hA : ∀ r : Θ × ℝ × ℝ × ℝ, r.1 ∈ U →
      (G (r.1, r.2.1, r.2.2.1)).proj ∈ (extChartAt I x).source →
      k r.2.2.2 ∈ (extChartAt I x).source → (G (r.1, r.2.1, r.2.2.1)).proj = k r.2.2.2 →
      (LinearIndependent ℝ (A r) ↔
        LinearIndependent ℝ (M := E) ![curveVelocity I (fun s => (G (r.1, s, r.2.2.1)).proj) r.2.1,
          curveVelocity I (fun t => (G (r.1, r.2.1, t)).proj) r.2.2.1,
          curveVelocity I k r.2.2.2]) := by
    intro r hrU hr1 hr2 hh
    have e₁ := mfderiv_extChartAt_curveVelocity_comp (γ := fun s => (r.1, s, r.2.2.1))
      (r := r.2.1) (hS (r.1, r.2.1, r.2.2.1) ⟨hrU, trivial⟩)
      (show HasDerivAt _ ((0 : Θ), (1 : ℝ), (0 : ℝ)) r.2.1 from
        (hasDerivAt_const r.2.1 r.1).prodMk (hasDerivAt_slice' r.2.1 r.2.2.1)) hr1
    have e₂ := mfderiv_extChartAt_curveVelocity_comp (γ := fun t => (r.1, r.2.1, t))
      (r := r.2.2.1) (hS (r.1, r.2.1, r.2.2.1) ⟨hrU, trivial⟩)
      (show HasDerivAt _ ((0 : Θ), (0 : ℝ), (1 : ℝ)) r.2.2.1 from
        (hasDerivAt_const r.2.2.1 r.1).prodMk (hasDerivAt_slice r.2.1 r.2.2.1)) hr1
    rw [hh] at e₁ e₂
    have e₃ := mfderiv_extChartAt_curveVelocity (I := I) (hk.mdifferentiableAt (by simp)) hr2
    have : A r = fun i => mfderiv I 𝓘(ℝ, E) (extChartAt I x) (k r.2.2.2)
        ((![curveVelocity I (fun s => (G (r.1, s, r.2.2.1)).proj) r.2.1,
          curveVelocity I (fun t => (G (r.1, r.2.1, t)).proj) r.2.2.1,
          curveVelocity I k r.2.2.2] : Fin 3 → E) i) := by
      funext i; fin_cases i
      exacts [e₁.symm, e₂.symm, e₃.symm]
    rw [this]
    exact linearIndependent_extChartAt_iff hr2 _
  have hA0 : LinearIndependent ℝ (A (θ₀, q)) := (hA (θ₀, q) h0 hx' hx hhit).2 hli
  have hkx : ContDiffAt ℝ ∞ (extChartAt I x ∘ k) q.2.2 := by
    have hx'' : x ∈ (chartAt H x).source := mem_chart_source H x
    exact contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' hx'').comp q.2.2 (hk _))
  have hAc : ContinuousAt A (θ₀, q) := by
    have hD : ∀ v : Θ × ℝ × ℝ, ContinuousAt (fun r : Θ × ℝ × ℝ × ℝ =>
        fderiv ℝ (fun r' => (tangentCoord I x (G r')).1) (r.1, r.2.1, r.2.2.1) v)
          (θ₀, q) := fun v =>
      ContinuousAt.comp_of_eq (f := fun r : Θ × ℝ × ℝ × ℝ => (r.1, r.2.1, r.2.2.1))
        (g := fun r' => fderiv ℝ (fun r'' => (tangentCoord I x (G r'')).1) r' v)
        (((contDiffAt_tangentCoord (hS (θ₀, q.1, q.2.1) ⟨h0, trivial⟩) hx').fst.fderiv_right
          (m := ∞) le_rfl).clm_apply contDiffAt_const).continuousAt (by fun_prop) rfl
    refine continuousAt_pi.2 fun i => ?_
    fin_cases i
    · exact hD (0, 1, 0)
    · exact hD (0, 0, 1)
    · have hd : ContinuousAt (deriv (extChartAt I x ∘ k)) q.2.2 := by
        rw [show deriv (extChartAt I x ∘ k) = fun u => fderiv ℝ (extChartAt I x ∘ k) u 1 from
          funext fun u => fderiv_apply_one_eq_deriv.symm]
        exact ((hkx.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).continuousAt
      exact hd.comp_of_eq (f := fun r : Θ × ℝ × ℝ × ℝ => r.2.2.2) (by fun_prop) rfl
  filter_upwards [continuous_fst.continuousAt.eventually_mem (hU.mem_nhds h0),
    hproj.eventually_mem ((isOpen_extChartAt_source x).mem_nhds hx'),
    hkc.eventually_mem ((isOpen_extChartAt_source x).mem_nhds hx),
    hkc.eventually_mem ((I.isOpen_interior (n := ∞) (by simp)).mem_nhds hint),
    hAc.eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds hA0)]
    with r hrU hr1 hr2 hr3 hr4 hh
  exact ⟨hr3, (hA r hrU hr1 hr2 hh).1 hr4⟩

end Open

end Canon.Skein
