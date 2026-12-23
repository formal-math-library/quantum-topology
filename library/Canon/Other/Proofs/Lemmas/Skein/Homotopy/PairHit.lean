import Canon.Other.Proofs.Lemmas.Skein.Homotopy.EmbeddedFamily
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.RegularHit

/-!
# Coincidences of two moving curves

Two families of curves meet regularly at a time when they do so at an interior point where the
difference of the two velocities in the time and the two velocities along the curves are
independent. In a chart the derivative of the difference of the coordinates is then injective.
So regular coincidences stay regular in nearby families, and nearby each of them has at most one.
-/

noncomputable section

open Set Filter Bundle Function Asymptotics
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (I) in
/-- At `q = (s, t, u)`: if the point `(s, t)` of the first family is the point `(s, u)` of the
second, then it is interior, and the difference of the two velocities in `s` and the velocities in
`t` and in `u` are independent there. -/
def IsRegularPair (Φ Ψ : ℝ × ℝ → TangentBundle I M) (q : ℝ × ℝ × ℝ) : Prop :=
  (Φ (q.1, q.2.1)).proj = (Ψ (q.1, q.2.2)).proj → I.IsInteriorPoint (Φ (q.1, q.2.1)).proj ∧
    LinearIndependent ℝ (M := E)
      ![HSub.hSub (α := E) (β := E) (curveVelocity I (fun s => (Φ (s, q.2.1)).proj) q.1)
          (curveVelocity I (fun s => (Ψ (s, q.2.2)).proj) q.1),
        curveVelocity I (fun t => (Φ (q.1, t)).proj) q.2.1,
        curveVelocity I (fun u => (Ψ (q.1, u)).proj) q.2.2]

variable (I) in
/-- The difference of the coordinates of the two moving points. -/
def pairCoord (x : M) (Φ Ψ : ℝ × ℝ → TangentBundle I M) (q : ℝ × ℝ × ℝ) : E :=
  (tangentCoord I x (Ψ (q.1, q.2.2))).1 - (tangentCoord I x (Φ (q.1, q.2.1))).1

variable {Φ Ψ : ℝ × ℝ → TangentBundle I M} {q : ℝ × ℝ × ℝ} {x : M}

lemma hasFDerivAt_pairCoord (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ (q.1, q.2.1))
    (hΨ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Ψ (q.1, q.2.2))
    (hxΦ : (Φ (q.1, q.2.1)).proj ∈ (extChartAt I x).source)
    (hxΨ : (Ψ (q.1, q.2.2)).proj ∈ (extChartAt I x).source) :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] E, HasFDerivAt (pairCoord I x Φ Ψ) L q ∧ ∀ h : ℝ × ℝ × ℝ,
      L h = (h.1 • fderiv ℝ (fun r => (tangentCoord I x (Ψ r)).1) (q.1, q.2.2) (1, 0) +
          h.2.2 • fderiv ℝ (fun r => (tangentCoord I x (Ψ r)).1) (q.1, q.2.2) (0, 1)) -
        (h.1 • fderiv ℝ (fun r => (tangentCoord I x (Φ r)).1) (q.1, q.2.1) (1, 0) +
          h.2.1 • fderiv ℝ (fun r => (tangentCoord I x (Φ r)).1) (q.1, q.2.1) (0, 1)) := by
  have hC := ((contDiffAt_tangentCoord hΦ hxΦ).fst.differentiableAt (by simp)).hasFDerivAt
  have hD := ((contDiffAt_tangentCoord hΨ hxΨ).fst.differentiableAt (by simp)).hasFDerivAt
  let p : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let p' : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  refine ⟨_, (hD.comp q (p'.hasFDerivAt (x := q))).sub (hC.comp q (p.hasFDerivAt (x := q))),
      fun h => ?_⟩
  have hp : p h = h.1 • ((1 : ℝ), (0 : ℝ)) + h.2.1 • ((0 : ℝ), (1 : ℝ)) := by simp [p]
  have hp' : p' h = h.1 • ((1 : ℝ), (0 : ℝ)) + h.2.2 • ((0 : ℝ), (1 : ℝ)) := by simp [p']
  simp only [sub_apply, ContinuousLinearMap.comp_apply, hp, hp', map_add, map_smul]

/-- At a coincidence, independence of the velocities is injectivity of the derivative in a chart. -/
lemma injective_fderiv_pairCoord_iff (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ (q.1, q.2.1))
    (hΨ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Ψ (q.1, q.2.2))
    (hx : (Φ (q.1, q.2.1)).proj ∈ (extChartAt I x).source)
    (hhit : (Φ (q.1, q.2.1)).proj = (Ψ (q.1, q.2.2)).proj) :
    Injective (fderiv ℝ (pairCoord I x Φ Ψ) q) ↔
      LinearIndependent ℝ (M := E)
        ![HSub.hSub (α := E) (β := E) (curveVelocity I (fun s => (Φ (s, q.2.1)).proj) q.1)
            (curveVelocity I (fun s => (Ψ (s, q.2.2)).proj) q.1),
          curveVelocity I (fun t => (Φ (q.1, t)).proj) q.2.1,
          curveVelocity I (fun u => (Ψ (q.1, u)).proj) q.2.2] := by
  obtain ⟨L, hL, hLe⟩ := hasFDerivAt_pairCoord hΦ hΨ hx (hhit ▸ hx)
  set m : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I x) (Φ (q.1, q.2.1)).proj
  set a : E := curveVelocity I (fun s => (Φ (s, q.2.1)).proj) q.1
  set a' : E := curveVelocity I (fun s => (Ψ (s, q.2.2)).proj) q.1
  set b : E := curveVelocity I (fun t => (Φ (q.1, t)).proj) q.2.1
  set b' : E := curveVelocity I (fun u => (Ψ (q.1, u)).proj) q.2.2
  have e₁ := mfderiv_extChartAt_curveVelocity_comp (γ := fun s => (s, q.2.1)) (r := q.1) hΦ
    (hasDerivAt_slice' q.1 q.2.1) hx
  have e₂ := mfderiv_extChartAt_curveVelocity_comp (γ := fun t => (q.1, t)) (r := q.2.1) hΦ
    (hasDerivAt_slice q.1 q.2.1) hx
  have e₃ := mfderiv_extChartAt_curveVelocity_comp (γ := fun s => (s, q.2.2)) (r := q.1) hΨ
    (hasDerivAt_slice' q.1 q.2.2) (hhit ▸ hx)
  have e₄ := mfderiv_extChartAt_curveVelocity_comp (γ := fun u => (q.1, u)) (r := q.2.2) hΨ
    (hasDerivAt_slice q.1 q.2.2) (hhit ▸ hx)
  rw [← hhit] at e₃ e₄
  have hLe' : ∀ h : ℝ × ℝ × ℝ, L h = m (h.2.2 • b' - (h.1 • (a - a') + h.2.1 • b)) := fun h => by
    rw [hLe h, ← e₁, ← e₂, ← e₃, ← e₄]
    show _ = m _
    simp only [map_sub, map_add, map_smul, smul_sub]
    show (h.1 • m a' + h.2.2 • m b') - (h.1 • m a + h.2.1 • m b) = _
    abel
  have hm : Injective m := injective_mfderiv_extChartAt hx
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

omit [IsManifold I ∞ M] in
/-- A regular coincidence with the second family at rest is a regular hit. -/
lemma IsRegularPair.isRegularHit {k : ℝ → M} (h : IsRegularPair I Φ Ψ q)
    (hk : ∀ᶠ p in 𝓝 (q.1, q.2.2), (Ψ p).proj = k p.2) : IsRegularHit I Φ k q := by
  intro hhit
  have hs : (fun s => (Ψ (s, q.2.2)).proj) =ᶠ[𝓝 q.1] fun _ => k q.2.2 :=
    ((continuous_id.prodMk continuous_const).tendsto q.1).eventually hk
  have hu : (fun u => (Ψ (q.1, u)).proj) =ᶠ[𝓝 q.2.2] k :=
    ((continuous_const.prodMk continuous_id).tendsto q.2.2).eventually hk
  have hv : (curveVelocity I (fun s => (Ψ (s, q.2.2)).proj) q.1 : E) = 0 := by
    unfold curveVelocity
    rw [hs.mfderiv_eq, mfderiv_const]
    rfl
  have hw : (curveVelocity I (fun u => (Ψ (q.1, u)).proj) q.2.2 : E) = curveVelocity I k q.2.2 := by
    unfold curveVelocity
    rw [hu.mfderiv_eq]
    rfl
  have hP : (Ψ (q.1, q.2.2)).proj = k q.2.2 := hk.self_of_nhds
  obtain ⟨hint, hli⟩ := h (hhit.trans hP.symm)
  rw [hv, hw] at hli
  refine ⟨hhit ▸ hint, ?_⟩
  convert hli using 2
  exact (congrArg (fun a : E => (![a, curveVelocity I (fun t => (Φ (q.1, t)).proj) q.2.1,
    curveVelocity I k q.2.2] : Fin 3 → E)) (sub_zero _)).symm

section Family

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {U : Set Θ}
  {G G' : Θ × ℝ × ℝ → TangentBundle I M} {θ₀ : Θ}
  (hU : IsOpen U) (hG : ContMDiffOn 𝓘(ℝ, Θ × ℝ × ℝ) I.tangent ∞ G (U ×ˢ univ))
  (hG' : ContMDiffOn 𝓘(ℝ, Θ × ℝ × ℝ) I.tangent ∞ G' (U ×ˢ univ))
  (h0 : θ₀ ∈ U)

/-- The coordinate difference as a function of the parameter of two families as well. -/
private def familyCoord (x : M) (G G' : Θ × ℝ × ℝ → TangentBundle I M)
    (r : Θ × ℝ × ℝ × ℝ) : E :=
  pairCoord I x (fun p => G (r.1, p)) (fun p => G' (r.1, p)) r.2

include hU hG hG' in
private lemma contDiffAt_familyCoord {r : Θ × ℝ × ℝ × ℝ} (hr : r.1 ∈ U)
    (h1 : (G (r.1, r.2.1, r.2.2.1)).proj ∈ (extChartAt I x).source)
    (h2 : (G' (r.1, r.2.1, r.2.2.2)).proj ∈ (extChartAt I x).source) :
    ContDiffAt ℝ ∞ (familyCoord x G G') r := by
  have hS : ∀ {K : Θ × ℝ × ℝ → TangentBundle I M},
      ContMDiffOn 𝓘(ℝ, Θ × ℝ × ℝ) I.tangent ∞ K (U ×ˢ univ) → ∀ p : ℝ × ℝ,
      ContMDiffAt 𝓘(ℝ, Θ × ℝ × ℝ) I.tangent ∞ K (r.1, p) := fun hK p =>
    hK.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hr, trivial⟩)
  exact (((contDiffAt_tangentCoord (hS hG' _) h2).fst).comp r
    (f := fun r : Θ × ℝ × ℝ × ℝ => (r.1, r.2.1, r.2.2.2)) (by fun_prop)).sub
    (((contDiffAt_tangentCoord (hS hG _) h1).fst).comp r
      (f := fun r : Θ × ℝ × ℝ × ℝ => (r.1, r.2.1, r.2.2.1)) (by fun_prop))

omit [IsManifold I ∞ M] in
private lemma fderiv_familyCoord_comp_inr {r : Θ × ℝ × ℝ × ℝ}
    (h : DifferentiableAt ℝ (familyCoord x G G') r) :
    fderiv ℝ (pairCoord I x (fun p => G (r.1, p)) (fun p => G' (r.1, p))) r.2 =
      (fderiv ℝ (familyCoord x G G') r).comp (ContinuousLinearMap.inr ℝ Θ (ℝ × ℝ × ℝ)) :=
  (h.hasFDerivAt.comp (f := fun p => (r.1, p)) r.2 (hasFDerivAt_prodMk_right r.1 r.2) :
    HasFDerivAt (familyCoord x G G' ∘ fun p => (r.1, p)) _ r.2).fderiv

include hU hG hG' h0 in
/-- Regular coincidences stay regular when the families change slightly. -/
lemma eventually_isRegularPair [T2Space M] {q : ℝ × ℝ × ℝ}
    (hreg : IsRegularPair I (fun p => G (θ₀, p)) (fun p => G' (θ₀, p)) q) :
    ∀ᶠ r in 𝓝 (θ₀, q), IsRegularPair I (fun p => G (r.1, p)) (fun p => G' (r.1, p)) r.2 := by
  have hS : ∀ {K : Θ × ℝ × ℝ → TangentBundle I M},
      ContMDiffOn 𝓘(ℝ, Θ × ℝ × ℝ) I.tangent ∞ K (U ×ˢ univ) → ∀ θ ∈ U, ∀ p : ℝ × ℝ,
      ContMDiffAt 𝓘(ℝ, Θ × ℝ × ℝ) I.tangent ∞ K (θ, p) := fun hK θ hθ p =>
    hK.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hθ, trivial⟩)
  have hP1 : ContinuousAt (fun r : Θ × ℝ × ℝ × ℝ => (G (r.1, r.2.1, r.2.2.1)).proj) (θ₀, q) :=
    (contMDiffAt_proj_comp (hS hG θ₀ h0 _)).continuousAt.comp_of_eq
      (f := fun r : Θ × ℝ × ℝ × ℝ => (r.1, r.2.1, r.2.2.1)) (by fun_prop) rfl
  have hP2 : ContinuousAt (fun r : Θ × ℝ × ℝ × ℝ => (G' (r.1, r.2.1, r.2.2.2)).proj) (θ₀, q) :=
    (contMDiffAt_proj_comp (hS hG' θ₀ h0 _)).continuousAt.comp_of_eq
      (f := fun r : Θ × ℝ × ℝ × ℝ => (r.1, r.2.1, r.2.2.2)) (by fun_prop) rfl
  by_cases hhit : (G (θ₀, q.1, q.2.1)).proj = (G' (θ₀, q.1, q.2.2)).proj
  swap
  · filter_upwards [(hP1.prodMk hP2).eventually_mem
      (isClosed_diagonal.isOpen_compl.mem_nhds hhit)] with r hr h using absurd h hr
  set x := (G (θ₀, q.1, q.2.1)).proj
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hx' : (G' (θ₀, q.1, q.2.2)).proj ∈ (extChartAt I x).source := by rw [← hhit]; exact hx
  obtain ⟨hint, hli⟩ := hreg hhit
  have hslice : ∀ {K : Θ × ℝ × ℝ → TangentBundle I M},
      ContMDiffOn 𝓘(ℝ, Θ × ℝ × ℝ) I.tangent ∞ K (U ×ˢ univ) → ∀ θ ∈ U, ∀ p : ℝ × ℝ,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (fun p => K (θ, p)) p := fun hK θ hθ p =>
    (hS hK θ hθ p).comp p (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have hF := contDiffAt_familyCoord (x := x) hU hG hG' (r := (θ₀, q)) h0 hx hx'
  have hinj : Injective ((fderiv ℝ (familyCoord x G G') (θ₀, q)).comp
      (ContinuousLinearMap.inr ℝ Θ (ℝ × ℝ × ℝ))) := by
    rw [← fderiv_familyCoord_comp_inr (hF.differentiableAt (by simp))]
    exact (injective_fderiv_pairCoord_iff (hslice hG θ₀ h0 _) (hslice hG' θ₀ h0 _) hx hhit).2 hli
  let b := Module.finBasis ℝ (ℝ × ℝ × ℝ)
  let A : Θ × ℝ × ℝ × ℝ → Fin _ → E := fun r l => fderiv ℝ (familyCoord x G G') r (0, b l)
  have hAc : ContinuousAt A (θ₀, q) := continuousAt_pi.2 fun l =>
    ((hF.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).continuousAt
  have hA0 : LinearIndependent ℝ (A (θ₀, q)) := by
    have := b.linearIndependent.map' ((fderiv ℝ (familyCoord x G G') (θ₀, q)).comp
      (ContinuousLinearMap.inr ℝ Θ (ℝ × ℝ × ℝ))).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
    simpa [A, Function.comp_def] using this
  filter_upwards [continuous_fst.continuousAt.eventually_mem (hU.mem_nhds h0),
    hP1.eventually_mem ((isOpen_extChartAt_source x).mem_nhds hx),
    hP2.eventually_mem ((isOpen_extChartAt_source x).mem_nhds hx'),
    hP1.eventually_mem ((I.isOpen_interior (n := ∞) (by simp)).mem_nhds hint),
    hAc.eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds hA0)]
    with r hr hr1 hr2 hr3 hr4 hh
  refine ⟨hr3, (injective_fderiv_pairCoord_iff (x := x) (hslice hG r.1 hr _) (hslice hG' r.1 hr _)
    hr1 hh).1 ?_⟩
  rw [fderiv_familyCoord_comp_inr
    ((contDiffAt_familyCoord hU hG hG' hr hr1 hr2).differentiableAt (by simp))]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [← b.sum_repr v, map_sum] at hv
  simp only [map_smul] at hv
  have := Fintype.linearIndependent_iff.1 hr4 (b.repr v) (by simpa [A] using hv)
  exact (b.forall_coord_eq_zero_iff).1 this

include hU hG hG' h0 in
/-- Near a regular coincidence nearby families have at most one. -/
lemma eventually_pair_unique {q : ℝ × ℝ × ℝ}
    (hreg : IsRegularPair I (fun p => G (θ₀, p)) (fun p => G' (θ₀, p)) q)
    (hhit : (G (θ₀, q.1, q.2.1)).proj = (G' (θ₀, q.1, q.2.2)).proj) :
    ∀ᶠ r : Θ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) in 𝓝 (θ₀, q, q),
      (G (r.1, r.2.1.1, r.2.1.2.1)).proj = (G' (r.1, r.2.1.1, r.2.1.2.2)).proj →
      (G (r.1, r.2.2.1, r.2.2.2.1)).proj = (G' (r.1, r.2.2.1, r.2.2.2.2)).proj →
      r.2.1 = r.2.2 := by
  set x := (G (θ₀, q.1, q.2.1)).proj
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hx' : (G' (θ₀, q.1, q.2.2)).proj ∈ (extChartAt I x).source := by rw [← hhit]; exact hx
  have hslice : ∀ {K : Θ × ℝ × ℝ → TangentBundle I M},
      ContMDiffOn 𝓘(ℝ, Θ × ℝ × ℝ) I.tangent ∞ K (U ×ˢ univ) → ∀ p : ℝ × ℝ,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (fun p => K (θ₀, p)) p := fun hK p =>
    (hK.contMDiffAt ((hU.prod isOpen_univ).mem_nhds
      (show (θ₀, p) ∈ U ×ˢ univ from ⟨h0, trivial⟩))).comp p
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have hF := contDiffAt_familyCoord (x := x) hU hG hG' (r := (θ₀, q)) h0 hx hx'
  set D := fderiv ℝ (familyCoord x G G') (θ₀, q)
  have hinj : Injective (D.comp (ContinuousLinearMap.inr ℝ Θ (ℝ × ℝ × ℝ))) := by
    rw [← fderiv_familyCoord_comp_inr (hF.differentiableAt (by simp))]
    exact (injective_fderiv_pairCoord_iff (hslice hG _) (hslice hG' _) hx hhit).2 (hreg hhit).2
  obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith
    (D.comp (ContinuousLinearMap.inr ℝ Θ (ℝ × ℝ × ℝ))).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  have hc : (0 : ℝ) < 1 / (2 * K) := by positivity
  have h := ((hF.hasStrictFDerivAt (by simp)).isLittleO).def hc
  have hl : Continuous fun r : Θ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => ((r.1, r.2.1), r.1, r.2.2) := by
    fun_prop
  filter_upwards [(hl.tendsto (θ₀, q, q)).eventually h] with r hr e1 e2
  have hz : ∀ p : ℝ × ℝ × ℝ, (G (r.1, p.1, p.2.1)).proj = (G' (r.1, p.1, p.2.2)).proj →
      familyCoord x G G' (r.1, p) = 0 := fun p h => by
    simp [familyCoord, pairCoord, tangentCoord, h]
  simp only [hz _ e1, hz _ e2, sub_self, zero_sub, norm_neg, Prod.mk_sub_mk, Prod.norm_mk,
    norm_zero] at hr
  have hb := hK.le_mul_norm (map_zero _) (r.2.1 - r.2.2)
  by_contra hne
  have hpos : 0 < ‖r.2.1 - r.2.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hr' : ‖(D.comp (ContinuousLinearMap.inr ℝ Θ (ℝ × ℝ × ℝ))) (r.2.1 - r.2.2)‖ ≤
      1 / (2 * K) * ‖r.2.1 - r.2.2‖ := by
    simpa [max_eq_right (norm_nonneg _)] using hr
  have hb' : ‖r.2.1 - r.2.2‖ ≤ (K : ℝ) * (1 / (2 * K) * ‖r.2.1 - r.2.2‖) :=
    hb.trans (mul_le_mul_of_nonneg_left hr' K.2)
  have : (K : ℝ) * (1 / (2 * K) * ‖r.2.1 - r.2.2‖) = ‖r.2.1 - r.2.2‖ / 2 := by
    field_simp
  linarith

end Family

end Canon.Skein
