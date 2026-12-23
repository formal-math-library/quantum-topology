import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpectatorMap
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Faithful

/-!
# A threaded link far from a link in space

A link in space can be moved as far as one likes, and beside a threaded link far from it the skein
is that of the link times the bracket of the threaded link.

## Main results

* `Canon.Skein.exists_isIsotopic_far`
* `Canon.Skein.threadBeside_eq_smul_of_far`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open SkeinModule (threadEach threadEach_X threadBeside threadBeside_comm
  threadEach_eq_of_support_eq)

/-- The dilated window: the identity on a large cube, with values in a larger one. -/
def largeBox (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  r • boxMap 1 1 (r⁻¹ • p)

lemma contDiff_largeBox (r : ℝ) : ContDiff ℝ ∞ (largeBox r) :=
  ((contDiff_boxMap 1 1).comp (contDiff_id.const_smul _)).const_smul _

lemma injective_largeBox {r : ℝ} (hr : 0 < r) : Injective (largeBox r) := fun _ _ e =>
  smul_right_injective _ (inv_ne_zero hr.ne')
    (injective_boxMap one_ne_zero one_ne_zero (smul_right_injective _ hr.ne' e))

lemma largeBox_eventuallyEq_id {r : ℝ} (hr : 0 < r) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : r⁻¹ • p ∈ modelBox) : largeBox r =ᶠ[𝓝 p] id := by
  have hop : IsOpen modelBox := by
    simp only [modelBox, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  filter_upwards [(hop.preimage (continuous_const_smul r⁻¹)).mem_nhds hp] with q hq
  have e : boxMap 1 1 (r⁻¹ • q) = r⁻¹ • q := by
    rw [boxMap_of_mem hq]
    ext i
    fin_cases i <;> simp
  rw [largeBox, e, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, id]

lemma isOrientationPreserving_largeBox {r : ℝ} (hr : 0 < r) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (largeBox r) := by
  have hd : ∀ y, Bijective (differential (𝓡 3) (𝓡 3) (largeBox r) y) := fun y => by
    rw [Closure.differential_eq_fderiv]
    have h := (((contDiff_boxMap 1 1).differentiable (by simp) (r⁻¹ • y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_smul r⁻¹)).const_smul r
    rw [show fderiv ℝ (largeBox r) y = _ from h.fderiv]
    exact ((MulAction.bijective (Units.mk0 r hr.ne')).comp
      (bijective_fderiv_boxMap one_ne_zero one_ne_zero _)).comp
        (MulAction.bijective (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
  have h0 : r⁻¹ • (0 : EuclideanSpace ℝ (Fin 3)) ∈ modelBox := by simp [modelBox]
  exact fun p => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (contDiff_largeBox r).contMDiff.of_le (by simp) y) (fun y _ => hd y) (mem_univ 0)
    ((preservesOrientationAt_id 0).congr (largeBox_eventuallyEq_id hr h0)) (mem_univ p)

/-- A link in space is isotopic to one beyond any given plane. -/
theorem exists_isIsotopic_far (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    ∃ L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), L.IsIsotopic L' ∧
      ∀ x ∈ L'.image, c < x 0 := by
  obtain ⟨R₀, hR₀⟩ := L.isCompact_image.isBounded.subset_closedBall 0
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (c + R₀ + 1)
  let g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s q => q + s • v
  have hgd : ∀ s x, HasFDerivAt (g s) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
    fun s x => (hasFDerivAt_id x).add_const _
  have hgs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × EuclideanSpace ℝ (Fin 3) => g q.1 q.2 := by
    have h : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => g q.1 q.2 :=
      contDiff_snd.add (contDiff_fst.smul contDiff_const)
    exact (contMDiff_iff_contDiff.2 h).comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have hfam := FramedLink.isSmoothFamily_map (J := 𝓡 3) L hgs (fun s => add_left_injective _)
    fun s x => by rw [(hgd s x).hasMFDerivAt.mfderiv]; exact injective_id
  refine ⟨hfam.member 1, .trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_) hfam.isIsotopic,
    fun x hx => ?_⟩
  · have hg0 : g 0 = id := funext fun q => by simp [g]
    simp only [FramedLink.support, FramedLink.IsSmoothFamily.member, hg0, tangentMap_id, id_eq]
  · obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    have h := mem_closedBall_zero_iff.1 (hR₀ (L.proj_band_mem_image i t))
    have h0 := abs_le.1 ((Real.norm_eq_abs _).ge.trans
      ((PiLp.norm_apply_le (L.band i t).proj 0).trans h))
    show c < ((L.band i t).proj + (1 : ℝ) • v) 0
    simp only [one_smul, PiLp.add_apply, v, PiLp.single_apply, if_true]
    linarith

variable {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}

/-- Beside a link threaded with `T` inside a cube, a link beyond it has the skein of the link
times the bracket of the threaded link. -/
theorem threadBeside_eq_smul_of_far (T : R[X])
    (L' K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hd' : Disjoint L'.image K.image) {r : ℝ}
    (hr : 0 < r) (hfar : ∀ x ∈ L'.image, 4 * r < x 0) (hsmall : ∀ x ∈ K.image, ∀ i, |x i| < r) :
    threadBeside (standardOrientation 3) A T L' K hd' =
      SpaceBracket.spaceBracket A (threadEach (standardOrientation 3) A K fun _ => T) •
        SkeinModule.mk (standardOrientation 3) R A L' := by
  rw [← threadBeside_comm _ _ _ hd'.symm]
  -- the threaded knot inside a large cube
  have hf := contDiff_largeBox r |>.contMDiff
  have hfi := injective_largeBox hr
  have hfo := isOrientationPreserving_largeBox hr
  have hC : Disjoint L'.image (closure (range (largeBox r))) := by
    have hc : IsClosed {x : EuclideanSpace ℝ (Fin 3) | x 0 ≤ 3 * r} :=
      isClosed_le (by fun_prop) continuous_const
    refine Disjoint.mono_right (closure_minimal ?_ hc) (disjoint_left.2 fun x hx h => ?_)
    · rintro _ ⟨p, rfl⟩
      have h := (abs_lt.1 (abs_boxMap_lt one_ne_zero one_ne_zero (r⁻¹ • p)).1).2
      simp only [abs_one, mul_one] at h
      show r * boxMap 1 1 (r⁻¹ • p) 0 ≤ 3 * r
      nlinarith
    · linarith [hfar x hx, show x 0 ≤ 3 * r from h]
  obtain ⟨Ψ, hΨ⟩ := SkeinModule.exists_linearMap_threadEach_union (A := A) (X : R[X]) hf hfi hfo
    L' hC
  have hband : ∀ i t, (K.map hf hfi hfo.injective_mfderiv).band i t = K.band i t := fun i t => by
    have hmem : r⁻¹ • (K.band i t).proj ∈ modelBox := fun j => by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hr), inv_mul_lt_iff₀ hr,
        mul_one]
      exact hsmall _ (K.proj_band_mem_image i t) j
    have he := largeBox_eventuallyEq_id hr hmem
    refine Bundle.TotalSpace.ext he.eq_of_nhds (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (largeBox r) _ (K.band i t).2 = _
    rw [he.mfderiv_eq, mfderiv_id]
    rfl
  set e₀ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := FramedLink.emptyLink _ _
  have : IsEmpty (Fin e₀.numComponents) := Fin.isEmpty'
  have hk : threadEach (standardOrientation 3) A K (fun _ => T) =
      SpaceBracket.spaceBracket A (threadEach (standardOrientation 3) A K fun _ => T) •
        SkeinModule.mk (standardOrientation 3) R A e₀ := by
    refine sub_eq_zero.1 (SpaceBracket.eq_zero_of_spaceBracket_eq_zero ?_)
    rw [map_sub, map_smul, SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one, sub_self]
  have hd₁ : Disjoint (K.map hf hfi hfo.injective_mfderiv).image L'.image := by
    rw [FramedLink.image_map]
    exact (hC.mono_right ((image_subset_range _ _).trans subset_closure)).symm
  have hd₀ : Disjoint (e₀.map hf hfi hfo.injective_mfderiv).image L'.image := by
    rw [FramedLink.image_map]
    exact (hC.mono_right ((image_subset_range _ _).trans subset_closure)).symm
  have hsK := threadEach_eq_of_support_eq (o := standardOrientation 3) (A := A)
    (K := K.union L' hd'.symm) (K' := (K.map hf hfi hfo.injective_mfderiv).union L' hd₁)
    (by
      rw [FramedLink.support_union, FramedLink.support_union]
      congr 1
      exact iUnion_congr fun i => congrArg range (funext fun t => (hband i t).symm))
    (Fin.append (fun _ => T) fun _ => X)
    (Fin.append (fun _ => T) fun _ => X) (fun i j t e => by
      refine congrArg _ ((K.union L' hd'.symm).isFramedLinkBand.injective i j 0 t ?_).1
      refine e.trans ?_
      induction j using Fin.addCases with
      | left j =>
        exact (congrArg Bundle.TotalSpace.proj (congrFun (Fin.append_left _ L'.band j) t)).trans
          ((congrArg Bundle.TotalSpace.proj (hband j t)).trans
            (congrArg Bundle.TotalSpace.proj (congrFun (Fin.append_left K.band L'.band j) t)).symm)
      | right j =>
        exact (congrArg Bundle.TotalSpace.proj (congrFun (Fin.append_right _ L'.band j) t)).trans
          (congrArg Bundle.TotalSpace.proj (congrFun (Fin.append_right K.band L'.band j) t)).symm)
  refine (hsK.trans (hΨ K hd₁ fun _ => T)).trans ?_
  conv_lhs => rw [hk, map_smul]
  congr 1
  rw [← threadEach_X (o := standardOrientation 3) (A := A) e₀, ← hΨ e₀ hd₀,
    ← threadEach_X (o := standardOrientation 3) (A := A) L']
  refine threadEach_eq_of_support_eq ?_ _ _ fun i j t _ => ?_
  · rw [FramedLink.support_union]
    simp [FramedLink.support, e₀, FramedLink.map, FramedLink.emptyLink]
  · induction i using Fin.addCases with
    | left i => exact isEmptyElim (α := Fin e₀.numComponents) i
    | right i => exact Fin.append_right (fun _ : Fin e₀.numComponents => (X : R[X])) _ i

end Canon.Skein

end
