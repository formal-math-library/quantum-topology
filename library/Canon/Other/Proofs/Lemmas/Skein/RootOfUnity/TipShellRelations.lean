import Canon.Other.Proofs.Lemmas.Skein.MeridianAction.CoreOperator
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipArcs
import Canon.Other.Proofs.Lemmas.Skein.Torus.Threaded

/-!
# The relations on a thin shell about the core of a filled tube

A linear functional on the skeins off the core of a tube that takes a meridian next to the core
for a trivial circle, and a parallel of the core with one twist for one without, satisfies the
relations of filling on every thin shell about the core.

## Main results

* `Canon.SolidTorus.coreUnion_threaded_shellLine`
* `Canon.SolidTorus.shellRelations_coreShift`
-/

noncomputable section

open Set Function Real
open Canon.Skein.ShellTip (cap shellFramed shellLine)
open Canon.Skein.Torus (angleLink framedPoint)
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Circle × ℂ → M}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving orientation o τ) {R : Type*} [CommRing R] {A : Rˣ}
  {ε : ℝ} (hε : 0 < ε)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The upper half of a shell is the shell of the tube at the same scale. -/
lemma coreShift_const_mul_comp_raise :
    coreShift hτ hi (isRadialProfile_id.const_mul hε) ∘ Skein.raise =
      coreShift hτ hi (isRadialProfile_tubeProfile.const_mul hε) := by
  funext q
  refine Subtype.ext (congrArg τ ?_)
  rw [show shell (Skein.raise q) = tube (shell q) from congrFun shell_comp_raise q,
    tube_eq_radialShift (shell_snd_ne_zero q),
    radialShift_comp isRadialProfile_tubeProfile _ (shell_snd_ne_zero q)]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
include hτ hi hε in
/-- A link off the upper half of a thin shell lies outside that tube. -/
lemma notMem_image_of_disjoint_cap {L : FramedLink I (coreComplement τ)}
    (hL : Disjoint L.image (cap (coreShift hτ hi (isRadialProfile_id.const_mul hε)) 1))
    {p : Circle × ℂ} (hp : ‖p.2‖ < ε) : τ p ∉ Subtype.val '' L.image := by
  rintro ⟨x, hx, e⟩
  have hp0 : p.2 ≠ 0 := fun h =>
    (mem_coreComplement hτ.continuous).1 x.2 ⟨p.1, by rw [e, ← h]⟩
  obtain ⟨q, hq⟩ : (p.1, ε⁻¹ • p.2) ∈ range shell := by
    rw [range_shell]
    exact smul_ne_zero (inv_ne_zero hε.ne') hp0
  have hr : shellRadius q.2 < 1 := by
    rw [← norm_shell_snd, hq, norm_smul, norm_inv, Real.norm_of_nonneg hε.le,
      inv_mul_eq_div, div_lt_one hε]
    exact hp
  refine disjoint_left.1 hL hx ⟨q, ?_, Subtype.ext ?_⟩
  · show Skein.Torus.Window.height (-(1 - 1) / 4) < (q.2 : ℝ)
    have h0 := q.2.2.1
    rw [shellRadius, Real.sqrt_lt' one_pos, one_pow, div_lt_one h0] at hr
    simp [Skein.Torus.Window.height]
    linarith
  · rw [e]
    show τ (radialShift (fun r => ε * id r) (shell q)) = τ p
    rw [hq]
    refine congrArg τ (Prod.ext rfl ?_)
    show (ε * ‖ε⁻¹ • p.2‖ / ‖ε⁻¹ • p.2‖) • ε⁻¹ • p.2 = p.2
    rw [mul_div_assoc, div_self (norm_ne_zero_iff.2 (smul_ne_zero (inv_ne_zero hε.ne') hp0)),
      mul_one, smul_inv_smul₀ hε.ne']

/-- Next to a link off a thin shell about the core the threaded element of a slope adds the line of
that slope at the middle level of the shell. -/
theorem coreUnion_threaded_shellLine {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (c : ℝ × ℝ)
    {L L' : FramedLink I (coreComplement τ)}
    (hL : Disjoint L.image (cap (coreShift hτ hi (isRadialProfile_id.const_mul hε)) 1))
    (hL' : L'.support = L.support ∪
      range (fun t => shellFramed I (coreShift hτ hi (isRadialProfile_id.const_mul hε))
        (shellLine u c t))) :
    coreUnion hτ hi ho R A (Skein.Torus.threaded A u.1 u.2) (SkeinModule.mk _ R A L) =
      SkeinModule.mk _ R A L' := by
  have h := Skein.Torus.isAngleLink_line hu ((2 * π) • c) (z := 1 / 8) (by norm_num)
  have hK : SkeinAlgebra.mk Skein.Torus.orientation R A (angleLink (1 / 4) (by norm_num) h) =
      Skein.Torus.threaded A u.1 u.2 := by
    rw [Skein.Torus.threaded_of_isCoprime A u.1 u.2 hu, Skein.Torus.flatLift_curve]
    refine SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ (Skein.Torus.isIsotopic_angleLink
      (fun s => (1 - s) / 4 + s)
      (fun _ p => (1 - p.1) • (2 * π) • c + p.2 • ((2 * π * u.1, 2 * π * u.2) : ℝ × ℝ))
      (fun _ p => (1 - p.1) / 8 + p.1 / 2) (by fun_prop) (fun _ => by fun_prop)
      (fun _ => by fun_prop) (fun s hs => ?_) (fun s hs => ?_) ?_ ?_)
    · linarith [hs.1, hs.2]
    · exact Skein.Torus.isAngleLink_line hu ((1 - s) • (2 * π) • c) (z := (1 - s) / 8 + s / 2)
        ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
    · exact ⟨by norm_num, fun _ t => ⟨by simp, by norm_num⟩⟩
    · exact ⟨by norm_num, fun _ t => ⟨by simp, by norm_num⟩⟩
  rw [← hK]
  refine coreUnion_mk hτ hi ho R A _ hε (fun p => notMem_image_of_disjoint_cap hτ hi hε hL) ?_
  rw [hL', union_comm, FramedLink.support_map, Skein.Torus.support_angleLink,
    Skein.Torus.iUnion_fin_one, ← range_comp]
  refine congrArg (fun f => range f ∪ L.support) (funext fun t => ?_)
  rw [Skein.ShellTip.shellFramed_eq (contMDiff_coreShift hτ hi _), shellLine,
    Skein.ShellTip.framed_shellPoint_vertical (by simp; norm_num), comp_apply,
    ← coreShift_const_mul_comp_raise hτ hi hε,
    tangentMap_comp_at _ ((contMDiff_coreShift hτ hi _).mdifferentiableAt (by simp))
      (Skein.contMDiff_raise.mdifferentiableAt (by simp)), Skein.raise_eq_vmap,
    Skein.Torus.tangentMap_vmap_framedPoint _ _ _ (by norm_num)]
  congr 1
  simp [Skein.Torus.Window.height, Skein.upperHalf]
  norm_num
  congr 1
  ext <;> simp <;> ring

/-- A functional that takes the relations of filling next to the core takes them on every thin
shell about it. -/
theorem shellRelations_coreShift {W : Type*} [AddCommGroup W] [Module R W]
    (G : SkeinModule (o.restrict (coreComplement τ)) R A →ₗ[R] W)
    (hdisc : ∀ x, G (coreUnion hτ hi ho R A (Skein.Torus.threaded A 0 1) x) =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • G x)
    (hframed : ∀ x, G (coreUnion hτ hi ho R A (Skein.Torus.threaded A 1 1) x) =
      (-(A : R) ^ 3) • G (coreUnion hτ hi ho R A (Skein.Torus.threaded A 1 0) x)) :
    Skein.ShellTip.ShellRelations (coreShift hτ hi (isRadialProfile_id.const_mul hε)) G where
  disc c L L' hL hL' := by
    rw [← hdisc, coreUnion_threaded_shellLine hτ hi ho hε (u := (0, 1)) isCoprime_one_right c hL
        hL']
  framed c L L₁ L₀ hL h₁ h₀ := by
    rw [← coreUnion_threaded_shellLine hτ hi ho hε (u := (1, 1)) isCoprime_one_left c hL h₁,
      ← coreUnion_threaded_shellLine hτ hi ho hε (u := (1, 0)) isCoprime_one_left c hL h₀, hframed]

end Canon.SolidTorus

end
