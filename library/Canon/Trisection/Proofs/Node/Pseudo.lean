/-
The Morse function of a fitted field.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Steps
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Trisection.Proofs.Node.Dynamics
import Canon.Trisection.Proofs.Node.FieldData
import Canon.Trisection.Proofs.Node.LocalFields
import Canon.Trisection.Proofs.Node.NormalLine
import Canon.Trisection.Proofs.Node.Reach

/-!
# The Morse function of a fitted field

Deep inside the pieces the barriers, on the face the rising function of the face and at its zeros
this function plus the square of the normal coordinate fit into one smooth function.  Every other
point lies on a level crossed upwards or, above the band of the cut, on an orbit which reaches
such a level, so the function becomes a Morse function with the field as a pseudo-gradient.

## Main results

* `HandleCalculus.exists_levelFunction`: a level of a function of an open set made global.
* `HandleCalculus.IsFittedField.exists_pseudoGradient`: the Morse function.
-/

open Set Filter Metric Topology Function
open Canon (IsFlowCut IsFlowOf IsLinearChart IsNondegenerateCriticalPoint IsMorseFunction
  IsPseudoGradient linField differential)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The glueing function increases strictly where it is positive. -/
theorem expNegInvGlue_lt {s t : ℝ} (ht : 0 < t) (hst : s < t) :
    expNegInvGlue s < expNegInvGlue t :=
  (expNegInvGlue.monotone (le_max_left s 0)).trans_lt
    (Canon.DehnLemma.strictMonoOn_expNegInvGlue (le_max_right s 0 : (0 : ℝ) ≤ max s 0) ht.le
      (max_lt hst ht))

section Level

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

omit [IsManifold (𝓡 n) ∞ M] in
/-- **The levels above `b` of a function of an open set are levels of a global function**, which
rises with it, provided the points at or above `b` form a closed set. -/
theorem exists_levelFunction {P : Set M} (hP : IsOpen P) {u : M → ℝ}
    (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u P) {b : ℝ} (hcl : IsClosed {y | y ∈ P ∧ b ≤ u y}) :
    ∃ w : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w ∧
      (∀ y ∈ P, w y = expNegInvGlue (u y - b)) ∧
      (∀ a, b < a → ∀ y, expNegInvGlue (a - b) ≤ w y → y ∈ P ∧ a ≤ u y) ∧
      ∀ y ∈ P, b < u y → ∃ k > (0 : ℝ), ∀ v,
        differential (𝓡 n) 𝓘(ℝ, ℝ) w y v = k * differential (𝓡 n) 𝓘(ℝ, ℝ) u y v := by
  classical
  set w : M → ℝ := fun y => if y ∈ P then expNegInvGlue (u y - b) else 0
  have hwP : ∀ y ∈ P, w y = expNegInvGlue (u y - b) := fun y hy => if_pos hy
  have hev : ∀ y ∈ P, w =ᶠ[𝓝 y] (fun s => expNegInvGlue (s - b)) ∘ u := fun y hy =>
    eventuallyEq_of_mem (hP.mem_nhds hy) hwP
  have hG : ContDiff ℝ ∞ fun s : ℝ => expNegInvGlue (s - b) :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨w, fun y => ?_, hwP, fun a ha y hy => ?_, fun y hy hb => ?_⟩
  · by_cases hy : y ∈ P
    · exact (hG.contMDiff.contMDiffAt.comp y
        (hu.contMDiffAt (hP.mem_nhds hy))).congr_of_eventuallyEq (hev y hy)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds fun h' => hy h'.1] with z hz
      by_cases hzP : z ∈ P
      · rw [hwP z hzP]
        exact expNegInvGlue.zero_of_nonpos (by linarith [not_le.1 fun h' => hz ⟨hzP, h'⟩])
      · exact if_neg hzP
  · have hyP : y ∈ P := by_contra fun h' => (expNegInvGlue.pos_of_pos (sub_pos.2 ha)).not_ge
      (hy.trans (if_neg h').le)
    rw [hwP y hyP] at hy
    exact ⟨hyP, not_lt.1 fun h' =>
      (expNegInvGlue_lt (sub_pos.2 ha) (sub_lt_sub_right h' b)).not_ge hy⟩
  · have hd : HasDerivAt (fun s : ℝ => expNegInvGlue (s - b))
        ((u y - b)⁻¹ ^ 2 * expNegInvGlue (u y - b)) (u y) := by
      have h1 : HasDerivAt expNegInvGlue ((u y - b)⁻¹ ^ 2 * expNegInvGlue (u y - b)) (u y - b) := by
        simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (u y - b)
      exact (h1.comp (u y) ((hasDerivAt_id (u y)).sub_const b)).congr_deriv (mul_one _)
    have hs : (0 : ℝ) < u y - b := sub_pos.2 hb
    refine ⟨_, mul_pos (pow_pos (inv_pos.2 hs) 2) (expNegInvGlue.pos_of_pos hs), fun v => ?_⟩
    have h2 := (hd.hasFDerivAt.hasMFDerivAt.comp y
      ((hu.contMDiffAt (hP.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt)
    have h3 := DFunLike.congr_fun ((hev y hy).mfderiv_eq.trans h2.mfderiv) v
    refine h3.trans ?_
    exact mul_comm (differential (𝓡 n) 𝓘(ℝ, ℝ) u y v) ((u y - b)⁻¹ ^ 2 * expNegInvGlue (u y - b))

end Level

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}
  {τ : X.carrier → ℝ} {δ : ℝ} {u B : Fin 3 → X.carrier → ℝ}
  {ε : Fin 3 → ℝ} {S : Fin 3 → Finset X.carrier}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k 1)).carrier}
  {A U : Set (PieceSplitting.boundary (T.k 1)).carrier}
  {J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier}
  {ψ : (PieceSplitting.boundary (T.k 1)).carrier → ℝ}
  {V : (PieceSplitting.boundary (T.k 1)).carrier → EuclideanSpace ℝ (Fin 3)}
  {φ : ℝ → (PieceSplitting.boundary (T.k 1)).carrier → (PieceSplitting.boundary (T.k 1)).carrier}
  {p : Fin T.genus → (PieceSplitting.boundary (T.k 1)).carrier}
  {Z : X.carrier → EuclideanSpace ℝ (Fin 4)}

/-- Near an inner point of the face a smooth function takes given smooth values on the face. -/
theorem IsFaceMap.exists_faceFunction (hJ : IsFaceMap T Φ piece c A U J)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ) {y : (PieceSplitting.boundary (T.k 1)).carrier}
    (hy : y ∈ interior A) :
    ∃ (O : Set X.carrier) (g : X.carrier → ℝ), IsOpen O ∧ J y ∈ O ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ g O ∧ ∀ y' ∈ A, J y' ∈ O → g (J y') = ψ y' := by
  obtain ⟨θ, ⟨Ψ, hΨ, heq⟩, hflat, hside⟩ := hJ.exists_chart y hy
  have hfst : ∀ᶠ z in 𝓝 (y, (0 : ℝ)), θ (z.1, 0) = J z.1 ∧ z.1 ∈ interior A :=
    (continuous_fst.tendsto' (y, (0 : ℝ)) y rfl).eventually
      (hflat.and (isOpen_interior.mem_nhds hy))
  obtain ⟨N, hN, hNo, hyN⟩ := _root_.eventually_nhds_iff.1
    ((hside.and hfst).and (Ψ.open_source.mem_nhds hΨ))
  refine ⟨Ψ.toPartialEquiv '' N, fun z => ψ (Ψ.symm z).1,
    Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hNo fun z hz => (hN z hz).2,
    ⟨(y, 0), hyN, ?_⟩, ?_, fun y' hy' hmem => ?_⟩
  · exact (heq hΨ).symm.trans hflat.self_of_nhds
  · refine ((hψ.comp contMDiff_fst).comp_contMDiffOn Ψ.symm.contMDiffOn_toFun).mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact Ψ.map_source (hN z hz).2
  obtain ⟨z, hz, hzy⟩ := hmem
  obtain ⟨⟨⟨h1, h2, -⟩, hzJ, hzA⟩, hzs⟩ := hN z hz
  have hθ : θ z = J y' := (heq hzs).trans hzy
  have hf : θ z ∈ openedPart Φ piece 1 ∩ openedPart Φ piece 2 :=
    hJ.image_eq ▸ ⟨y', hy', hθ.symm⟩
  have hz2 : z.2 = 0 := le_antisymm (h1.1 hf.1) (h2.1 hf.2)
  have he : z.1 = y' := hJ.injOn (hJ.subset (interior_subset hzA)) (hJ.subset hy')
    (hzJ.symm.trans ((congrArg θ (show (z.1, (0 : ℝ)) = z from Prod.ext rfl hz2.symm)).trans hθ))
  show ψ (Ψ.symm (J y')).1 = ψ y'
  rw [← hzy, ← he]
  exact congrArg (fun q => ψ q.1) (Ψ.left_inv hzs)

/-- At a zero of the face the rising function plus the square of the normal coordinate is
non-degenerate, rises near it and takes the values of the rising function on the face. -/
theorem IsFittedField.exists_saddleFunction (hZ : IsFittedField T Φ piece τ δ u B ε S A J V Z)
    (hJ : IsFaceMap T Φ piece c A U J) (hV : IsFaceField T c A ψ V φ p)
    {y : (PieceSplitting.boundary (T.k 1)).carrier} (hy : y ∈ A) (hy0 : V y = 0) :
    ∃ (O : Set X.carrier) (g : X.carrier → ℝ), IsOpen O ∧ J y ∈ O ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ g O ∧ (∀ y' ∈ A, J y' ∈ O → g (J y') = ψ y') ∧
      IsNondegenerateCriticalPoint (𝓡 4) g (J y) ∧
      ∀ᶠ x in 𝓝[≠] (J y), 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) g x (Z x) := by
  obtain ⟨-, i, e, -, he, θ, hθ, h0, hflat, hiff, hfield⟩ := hZ.saddle y hy hy0
  obtain ⟨-, -, -, -, hnd, hrise⟩ := hV.zero y hy hy0
  have h0t : (0 : EuclideanSpace ℝ (Fin 3)) ∈ e.target := he.map_center ▸ e.map_source he.mem_source
  have hes : e.symm 0 = y := by rw [← he.map_center, e.left_inv he.mem_source]
  have hsl := Canon.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas he.mem_atlas h0t
  set f : EuclideanSpace ℝ (Fin 3) → ℝ := ψ ∘ e.symm
  have hfs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f e.target :=
    hV.contMDiff_height.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he.mem_atlas)
  have hfn : IsNondegenerateCriticalPoint (𝓡 3) f 0 :=
    IsNondegenerateCriticalPoint.comp_isLocalDiffeomorphAt hsl (hes.symm ▸ hnd)
  -- along the linear field it rises off the centre
  have hfpos : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), v ≠ 0 →
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f v (linField i v) := by
    have ht : Tendsto e.symm (𝓝 0) (𝓝 y) := hes ▸ (e.continuousAt_symm h0t).tendsto
    filter_upwards [e.open_target.mem_nhds h0t,
      ht.eventually (eventually_nhdsWithin_iff.1 hrise)] with v hv hpos hne
    have hx : e.symm v ∈ e.source := e.map_target hv
    have hne' : e.symm v ≠ y := fun h' => hne (by rw [← e.right_inv hv, h', he.map_center])
    have hlin : differential (𝓡 3) (𝓡 3) e (e.symm v) (V (e.symm v)) = linField i v := by
      ext l
      rw [he.differential_apply _ hx l, e.right_inv hv, Canon.linField_apply]
    have hback : mfderiv (𝓡 3) (𝓡 3) e.symm v (linField i v) = V (e.symm v) := by
      have h1 := Canon.MorseDynamics.mfderiv_symm_differential he.mem_atlas hx (V (e.symm v))
      rwa [hlin, e.right_inv hv] at h1
    refine lt_of_lt_of_eq (hpos hne') (Eq.trans ?_ (DFunLike.congr_fun (mfderiv_comp v
      (hV.contMDiff_height.mdifferentiable (by simp) _)
      ((Canon.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas he.mem_atlas hv).mdifferentiableAt
        (by simp))) (linField i v)).symm)
    exact congrArg (differential (𝓡 3) 𝓘(ℝ, ℝ) ψ (e.symm v)) hback.symm
  have hθ' := hθ
  obtain ⟨Ψ, hΨ, heq⟩ := hθ
  have hfst : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3) × ℝ), z.1 ∈ e.target ∧
      θ (z.1, 0) = J (e.symm z.1) ∧
      (z.1 ≠ 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f z.1 (linField i z.1)) :=
    (continuous_fst.tendsto' (0 : EuclideanSpace ℝ (Fin 3) × ℝ) 0 rfl).eventually
      (Filter.Eventually.and (e.open_target.mem_nhds h0t) (hflat.and hfpos))
  obtain ⟨N, hN, hNo, h0N⟩ := _root_.eventually_nhds_iff.1
    (((hiff.and hfield).and hfst).and (Ψ.open_source.mem_nhds hΨ))
  set G : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun z => f z.1 + z.2 ^ 2
  set g : X.carrier → ℝ := fun x => G (Ψ.symm x) with hg
  have hgθ : ∀ z ∈ N, g (θ z) = G z := fun z hz => by
    show G (Ψ.toPartialEquiv.symm (θ z)) = _
    rw [heq (hN z hz).2]
    exact congrArg G (Ψ.left_inv (hN z hz).2)
  have hO : IsOpen (Ψ.toPartialEquiv '' N) :=
    Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hNo fun z hz => (hN z hz).2
  have hJO : J y ∈ Ψ.toPartialEquiv '' N := ⟨0, h0N, (heq hΨ).symm.trans h0⟩
  have hGd : ∀ z, z.1 ∈ e.target → DifferentiableAt ℝ G z := fun z hz =>
    (((contMDiffAt_iff_contDiffAt.1 (hfs.contMDiffAt (e.open_target.mem_nhds hz))).differentiableAt
      (by simp)).comp z differentiableAt_fst).add (differentiableAt_snd.pow 2)
  refine ⟨_, g, hO, hJO, ?_, fun y' hy' hmem => ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hzs := (hN z hz).2
    have hsym : ContMDiffAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ∞ Ψ.symm
        (Ψ.toPartialEquiv z) :=
      Ψ.symm.contMDiffOn_toFun.contMDiffAt (Ψ.open_target.mem_nhds (Ψ.map_source hzs))
    have hG : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) 𝓘(ℝ, ℝ) ∞ G
        (Ψ.symm (Ψ.toPartialEquiv z)) := by
      rw [show Ψ.symm (Ψ.toPartialEquiv z) = z from Ψ.left_inv hzs]
      refine contMDiffAt_iff_contDiffAt.2 (ContDiffAt.add ?_ (contDiffAt_snd.pow 2))
      exact (contMDiffAt_iff_contDiffAt.1
        (hfs.contMDiffAt (e.open_target.mem_nhds (hN z hz).1.2.1))).comp z contDiffAt_fst
    exact (hG.comp _ hsym).contMDiffWithinAt
  · obtain ⟨z, hz, hzy⟩ := hmem
    obtain ⟨⟨⟨hzi, -⟩, -, hzJ, -⟩, hzs⟩ := hN z hz
    have hθz : θ z = J y' := (heq hzs).trans hzy
    obtain ⟨hz2, hzA⟩ := hzi.1 (hθz ▸ mem_image_of_mem J hy')
    have he' : e.symm z.1 = y' := hJ.injOn (hJ.subset hzA) (hJ.subset hy')
      (hzJ.symm.trans
        ((congrArg θ (show (z.1, (0 : ℝ)) = z from Prod.ext rfl hz2.symm)).trans hθz))
    rw [← hθz, hgθ z hz, ← he']
    simp [G, f, hz2]
  · rw [← h0]
    exact isNondegenerateCriticalPoint_joinLine hfn hθ'
      (eventually_of_mem (hNo.mem_nhds h0N) hgθ)
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [hO.mem_nhds hJO] with x ⟨z, hz, hzx⟩ hne
    obtain ⟨⟨⟨-, hZz⟩, hzt, -, hpos⟩, hzs⟩ := hN z hz
    have hθz : θ z = x := (heq hzs).trans hzx
    have hz0 : z ≠ 0 := fun h' => hne (hθz.symm.trans (h' ▸ h0))
    have hlz : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 4) ∞ θ z := ⟨Ψ, hzs, heq⟩
    have hgd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) g (θ z) := by
      have hsz : Ψ.symm (θ z) = z := (congrArg Ψ.toPartialEquiv.symm (heq hzs)).trans
        (Ψ.left_inv hzs)
      have hG : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) 𝓘(ℝ, ℝ) G (Ψ.symm (θ z)) :=
        hsz.symm ▸ (hGd z hzt).mdifferentiableAt
      exact hG.comp (θ z) ((Ψ.symm.contMDiffOn_toFun.contMDiffAt
        (Ψ.open_target.mem_nhds (heq hzs ▸ Ψ.map_source hzs))).mdifferentiableAt (by simp))
    have hchain : differential (𝓡 4) 𝓘(ℝ, ℝ) g (θ z) (Z (θ z)) =
        fderiv ℝ G z (linField i z.1, z.2) := by
      rw [hZz, ← mfderiv_eq_fderiv,
        ← Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ))
          (I' := 𝓘(ℝ, ℝ)) (show g ∘ θ =ᶠ[𝓝 z] G from eventually_of_mem (hNo.mem_nhds hz) hgθ),
        mfderiv_comp z hgd (hlz.mdifferentiableAt (by simp))]
      rfl
    have hval : fderiv ℝ G z (linField i z.1, z.2) =
        differential (𝓡 3) 𝓘(ℝ, ℝ) f z.1 (linField i z.1) + 2 * z.2 ^ 2 := by
      have hfd : DifferentiableAt ℝ f z.1 := (contMDiffAt_iff_contDiffAt.1
        (hfs.contMDiffAt (e.open_target.mem_nhds hzt))).differentiableAt (by simp)
      have hG : HasFDerivAt G _ z :=
        (hfd.hasFDerivAt.comp z hasFDerivAt_fst).add ((hasFDerivAt_snd (p := z)).pow 2)
      rw [hG.fderiv]
      simp only [Canon.differential, mfderiv_eq_fderiv, add_apply, smul_apply,
        ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    rw [← hθz, hchain, hval]
    rcases eq_or_ne z.1 0 with hv | hv
    · have hz2 : z.2 ≠ 0 := fun h' => hz0 (Prod.ext hv h')
      have h1 : differential (𝓡 3) 𝓘(ℝ, ℝ) f z.1 (linField i z.1) = (0 : ℝ) := by
        rw [show linField i z.1 = 0 by ext l; simp [Canon.linField_apply, hv]]
        exact map_zero _
      rw [h1, zero_add]
      positivity
    · linarith [hpos hv, sq_nonneg z.2]

/-- **A fitted field is the pseudo-gradient of a Morse function.** -/
theorem IsFittedField.exists_pseudoGradient (hZ : IsFittedField T Φ piece τ δ u B ε S A J V Z)
    (hB : IsBarrierSystem T Φ piece τ δ u B ε S) (hJ : IsFaceMap T Φ piece c A U J)
    (hV : IsFaceField T c A ψ V φ p) (h : IsDiagramTube T X Φ piece)
    (hτ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ) (hle : ∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0)
    (hlt : ∀ y, τ y < 0 ↔ y ∈ interior (openedPart Φ piece 0))
    {χ : ℝ → X.carrier → X.carrier} (hχ : IsFlowOf χ Z) :
    ∃ f : X.carrier → ℝ, IsMorseFunction (𝓡 4) f ∧ IsPseudoGradient f Z := by
  classical
  have := h.compactSpace
  set P : Fin 3 → Set X.carrier := fun d => interior (openedPart Φ piece d) with hP
  have hPd : ∀ {d d' : Fin 3} {y}, y ∈ P d → d ≠ d' → y ∉ openedPart Φ piece d' :=
    fun {d d' y} hy hne hy' => disjoint_left.1 (h.disjoint_interior_openedPart hne) hy hy'
  have hPF : ∀ {d y}, y ∈ P d → y ∉ J '' A := fun {d y} hy hyJ => by
    rw [hJ.image_eq] at hyJ
    fin_cases d
    exacts [hPd hy (by decide) hyJ.1, hPd hy (by decide) hyJ.2, hPd hy (by decide) hyJ.1]
  -- the deep sets and the part of the face past the band
  set D : Fin 3 → Set X.carrier := fun d => {y | y ∈ P d ∧ ε d / 4 ≤ u d y}
  have hD : ∀ d, IsClosed (D d) := fun d =>
    hB.isClosed_deep d _ (by linarith [hB.pos_width d])
  set F : Set X.carrier := J '' A ∩ {y | δ / 2 ≤ τ y}
  have hF : IsClosed F := by
    refine IsClosed.inter ?_ (isClosed_le continuous_const hτ.continuous)
    rw [hJ.image_eq]
    exact (h.isClosed_openedPart 1).inter (h.isClosed_openedPart 2)
  have hFA : ∀ y ∈ A, 0 < τ (J y) → y ∈ interior A := fun y hy hpos => by
    by_contra hi
    obtain ⟨x, hx : c (x, 0) = y⟩ := hJ.frontier_eq.subset (hJ.isClosed.frontier_eq.ge ⟨hy, hi⟩)
    subst hx
    rw [hJ.apply_center] at hpos
    obtain ⟨h01, -⟩ := h.iInter_openedPart.ge
      (⟨(x, 0), ⟨mem_univ _, rfl⟩, rfl⟩ : Φ (x, 0) ∈ Φ '' (univ ×ˢ {0}))
    exact ((hle _).2 h01.1).not_gt hpos
  -- the functions at the saddles of the face
  have hfin := hV.finite_zeros
  have := hfin.to_subtype
  choose O g hO hyO hgs hgA hgn hgr using fun s : {y ∈ A | V y = 0} =>
    hZ.exists_saddleFunction hJ hV s.2.1 s.2.2
  obtain ⟨W, hW, hWd⟩ := (hfin.image J).t2_separation
  choose K hK hyK hKO using fun s : {y ∈ A | V y = 0} => exists_compact_subset
    (((hO s).inter (hW (J s.1)).2).inter (isClosed_iUnion_of_finite hD).isOpen_compl)
    (⟨⟨hyO s, (hW (J s.1)).1⟩, fun hs => by
      obtain ⟨d, hd⟩ := mem_iUnion.1 hs
      exact hPF hd.1 ⟨s.1, s.2.1, rfl⟩⟩)
  have huniq : ∀ s s' y, y ∈ W (J (s : {y ∈ A | V y = 0}).1) → y ∈ K s' → s' = s :=
    fun s s' y h1 h2 => Subtype.ext <| hJ.injOn (hJ.subset s'.2.1) (hJ.subset s.2.1) <|
      by_contra fun hne => (hWd ⟨s'.1, s'.2, rfl⟩ ⟨s.1, s.2, rfl⟩ hne).le_bot
        ⟨(hKO s' h2).1.2, h1⟩
  have hKD : ∀ s y, y ∈ K s → ∀ d, y ∉ D d := fun s y hy d hd =>
    (hKO s hy).2 (mem_iUnion.2 ⟨d, hd⟩)
  set sgn : Fin 3 → ℝ := fun d => if d = 0 then 1 else -1
  set t : X.carrier → Set ℝ := fun y =>
    {r | (∀ d, y ∈ D d → r = sgn d * B d y) ∧
      (∀ y' ∈ A, J y' = y → δ / 2 ≤ τ y → r = ψ y') ∧ ∀ s, y ∈ K s → r = g s y}
  have ht : ∀ y, Convex ℝ (t y) := fun y r hr r' hr' a b _ _ hab =>
    ⟨fun d hd => by rw [hr.1 d hd, hr'.1 d hd, Convex.combo_self hab],
      fun y' hy' he hτy => by rw [hr.2.1 y' hy' he hτy, hr'.2.1 y' hy' he hτy,
        Convex.combo_self hab],
      fun s hs => by rw [hr.2.2 s hs, hr'.2.2 s hs, Convex.combo_self hab]⟩
  obtain ⟨f₀, hf₀, hf⟩ := exists_function_of_local t ht fun x => by
    by_cases hxK : ∃ s, x ∈ K s
    · obtain ⟨s, hs⟩ := hxK
      refine ⟨(O s ∩ W (J s.1)) ∩ (⋃ d, D d)ᶜ,
        (((hO s).inter (hW _).2).inter (isClosed_iUnion_of_finite hD).isOpen_compl).mem_nhds
          (hKO s hs), g s, (hgs s).mono fun y hy => hy.1.1, fun y hy => ⟨fun d hd =>
            absurd (mem_iUnion.2 ⟨d, hd⟩) hy.2, ?_, fun s' hs' => by rw [huniq s s' y hy.1.2 hs']⟩⟩
      rintro y' hy' rfl -
      exact hgA s y' hy' hy.1.1
    push Not at hxK
    have hKn : ∀ᶠ y in 𝓝 x, ∀ s, y ∉ K s :=
      eventually_all.2 fun s => (hK s).isClosed.isOpen_compl.mem_nhds (hxK s)
    by_cases hxD : ∃ d, x ∈ D d
    · obtain ⟨d, hd⟩ := hxD
      refine ⟨_, inter_mem (isOpen_interior.mem_nhds hd.1) hKn, fun y => sgn d * B d y,
        (contMDiffOn_const.mul (hB.contMDiffOn_barrier d)).mono inter_subset_left,
        fun y hy => ⟨fun d' hd' => ?_, fun y' hy' he _ => absurd ⟨y', hy', he⟩ (hPF hy.1),
          fun s hs => absurd hs (hy.2 s)⟩⟩
      rcases eq_or_ne d d' with rfl | hne
      · rfl
      · exact absurd (interior_subset hd'.1) (hPd hy.1 hne)
    push Not at hxD
    have hDn : ∀ᶠ y in 𝓝 x, ∀ d, y ∉ D d :=
      eventually_all.2 fun d => (hD d).isOpen_compl.mem_nhds (hxD d)
    by_cases hxF : x ∈ F
    · obtain ⟨⟨y, hy, rfl⟩, hτy⟩ := hxF
      obtain ⟨Q, q, hQ, hyQ, hqs, hqA⟩ := hJ.exists_faceFunction hV.contMDiff_height
        (hFA y hy (by linarith [hB.pos, show δ / 2 ≤ τ (J y) from hτy]))
      refine ⟨_, inter_mem (hQ.mem_nhds hyQ) (hKn.and hDn), q, hqs.mono inter_subset_left,
        fun z hz => ⟨fun d hd => absurd hd (hz.2.2 d), ?_, fun s hs => absurd hs (hz.2.1 s)⟩⟩
      rintro y' hy' rfl -
      exact hqA y' hy' hz.1
    · refine ⟨_, inter_mem (hF.isOpen_compl.mem_nhds hxF) (hKn.and hDn), fun _ => 0,
        contMDiffOn_const, fun z hz => ⟨fun d hd => absurd hd (hz.2.2 d), ?_,
          fun s hs => absurd hs (hz.2.1 s)⟩⟩
      rintro y' hy' rfl hτy
      exact absurd ⟨⟨y', hy', rfl⟩, hτy⟩ hz.1
  -- deep inside it is the barrier with a sign
  have hdeep : ∀ d y, y ∈ P d → ε d / 4 < u d y → f₀ =ᶠ[𝓝 y] fun z => sgn d * B d z :=
    fun d y hy hlt => by
      filter_upwards [isOpen_interior.mem_nhds hy,
        (hB.contMDiffOn_depth d).continuousOn.continuousAt (isOpen_interior.mem_nhds hy)
          |>.eventually_const_lt hlt] with z hz hzu
      exact (hf z).1 d ⟨hz, hzu.le⟩
  have hrate : ∀ d y, y ∈ P d → ε d / 2 ≤ u d y → y ∉ S d →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f₀ y (Z y) := fun d y hy hu hyS => by
    have hBd : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (B d) y (differential (𝓡 4) 𝓘(ℝ, ℝ) (B d) y) :=
      (((hB.contMDiffOn_barrier d).contMDiffAt (isOpen_interior.mem_nhds hy)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have hev := (hdeep d y hy (by linarith [hB.pos_width d])).mfderiv_eq (I := 𝓡 4)
      (I' := 𝓘(ℝ, ℝ))
    rcases eq_or_ne d 0 with rfl | hd
    · rw [show (fun z => sgn 0 * B 0 z) = B 0 from funext fun z => by simp [sgn]] at hev
      exact lt_of_lt_of_eq (hZ.rise y hy hu hyS) (DFunLike.congr_fun hev (Z y)).symm
    · have he : (fun z => sgn d * B d z) = -B d := funext fun z => by simp [sgn, hd]
      rw [he, hBd.neg.mfderiv] at hev
      exact lt_of_lt_of_eq (neg_pos.2 (hZ.fall d hd y hy hu hyS))
        (DFunLike.congr_fun hev (Z y)).symm
  -- on the face it is the rising function
  have hface : ∀ y ∈ A, δ / 2 < τ (J y) → V y ≠ 0 →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f₀ (J y) (Z (J y)) := fun y hy hτy hV0 => by
    have hi := hFA y hy (by linarith [hB.pos])
    have hev : f₀ ∘ J =ᶠ[𝓝 y] ψ := by
      filter_upwards [isOpen_interior.mem_nhds hi,
        (hτ.continuous.continuousAt.comp (hJ.contMDiffAt hy).continuousAt).eventually_const_lt hτy]
        with z hz hzτ
      exact (hf (J z)).2.1 z (interior_subset hz) rfl hzτ.le
    refine lt_of_lt_of_eq (hV.rise y hy hV0) ?_
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ψ y (V y) = mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f₀ (J y) (Z (J y))
    rw [← hev.mfderiv_eq, mfderiv_comp y (hf₀.mdifferentiable (by simp) _)
      ((hJ.contMDiffAt hy).mdifferentiableAt (by simp)), hZ.apply_face y hy]
    rfl
  refine exists_isPseudoGradient_of_cuts hZ.contMDiff_field hχ
    (ι := {l : X.carrier → ℝ // IsFlowCut Z l}) (h := Subtype.val) (fun l => l.2) hf₀
    (fun x hx => ?_) fun x hx hfall => ?_
  · rcases hZ.eq_zero_cases hB hJ h hle hlt hx with ⟨d, hd⟩ | ⟨y, hy, rfl, hy0⟩
    · obtain ⟨hxP, hxu, hxn, -⟩ := hB.saddle d x hd
      refine ⟨?_, ?_⟩
      · refine IsNondegenerateCriticalPoint.congr_of_eventuallyEq ?_
          (hdeep d x hxP (by linarith [hB.pos_width d]))
        rcases eq_or_ne d 0 with rfl | hd0
        · simpa [sgn] using hxn
        · simpa [sgn, hd0] using hxn.neg
      · have hfinS : ((S d : Set X.carrier) \ {x}).Finite := (S d).finite_toSet.sdiff
        filter_upwards [nhdsWithin_le_nhds
            (hfinS.isClosed.isOpen_compl.mem_nhds fun h' => h'.2 rfl),
          nhdsWithin_le_nhds (isOpen_interior.mem_nhds hxP),
          nhdsWithin_le_nhds (((hB.contMDiffOn_depth d).continuousOn.continuousAt
            (isOpen_interior.mem_nhds hxP)).eventually_const_lt
              (show ε d / 2 < u d x by linarith [hB.pos_width d])), self_mem_nhdsWithin]
          with z hz hzP hzu hne
        exact hrate d z hzP hzu.le fun hS => hz ⟨hS, hne⟩
    · set s : {y ∈ A | V y = 0} := ⟨y, hy, hy0⟩
      have hev : f₀ =ᶠ[𝓝 (J y)] g s :=
        eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 (hyK s)) fun z hz => (hf z).2.2 s hz
      refine ⟨(hgn s).congr_of_eventuallyEq hev, ?_⟩
      filter_upwards [hgr s, nhdsWithin_le_nhds hev.eventuallyEq_nhds] with z hz hze
      exact lt_of_lt_of_eq hz (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => L (Z z))
        (Filter.EventuallyEq.mfderiv_eq hze).symm)
  -- the levels
  rcases lt_or_ge (τ x) 0 with hneg | hnn
  · have hxP : x ∈ P 0 := (hlt x).1 hneg
    have hS0 : x ∉ S 0 := fun hS => by
      obtain ⟨i, -, hi⟩ := hZ.low x hS
      exact hx hi.field_eq_zero
    have hu : u 0 x < ε 0 / 2 := not_le.1 fun hu => (hrate 0 x hxP hu hS0).not_ge hfall
    have hpos := hB.depth_pos 0 x hxP
    obtain ⟨w, hw, hwP, hwle, hwd⟩ := exists_levelFunction isOpen_interior
      (hB.contMDiffOn_depth 0) (hB.isClosed_deep 0 (u 0 x / 2) (half_pos hpos))
    refine ⟨⟨fun y => expNegInvGlue (u 0 x - u 0 x / 2) - w y, contMDiff_const.sub hw,
      fun y hy => ?_⟩, 0, ?_⟩
    · obtain ⟨hyP, hyu⟩ := hwle (u 0 x) (by linarith) y (sub_eq_zero.1 hy).le
      have hyu' : u 0 y ≤ u 0 x := not_lt.1 fun h' => by
        rw [hwP y hyP] at hy
        exact (expNegInvGlue_lt (by linarith) (sub_lt_sub_right h' _)).ne (sub_eq_zero.1 hy)
      obtain ⟨k, hk, hkd⟩ := hwd y hyP (by linarith)
      have hd := (hasMFDerivAt_const (I := 𝓡 4) (expNegInvGlue (u 0 x - u 0 x / 2)) y).sub
        (hw.mdifferentiable (by simp) y).hasMFDerivAt
      refine lt_of_lt_of_eq ?_ (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => L (Z y))
        hd.mfderiv).symm
      refine lt_of_lt_of_eq (neg_pos.2 (mul_neg_of_pos_of_neg hk
        (hZ.leave y hyP (by linarith [hB.pos_width 0])))) ?_
      rw [← hkd]
      exact (zero_sub _).symm
    · rw [hχ.map_zero]
      show expNegInvGlue _ - w x = 0
      rw [hwP x hxP, sub_self]
  by_cases hband : τ x ≤ δ
  · refine ⟨⟨fun y => τ y - τ x, hτ.sub contMDiff_const, fun y hy => ?_⟩, 0, ?_⟩
    · have hd := ((hτ.mdifferentiable (by simp) y).hasMFDerivAt).sub
        (hasMFDerivAt_const (I := 𝓡 4) (τ x) y)
      refine lt_of_lt_of_eq (hZ.level y ?_ ?_) ?_
      · linarith [sub_eq_zero.1 hy]
      · linarith [sub_eq_zero.1 hy]
      refine Eq.trans (sub_zero _).symm ?_
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => L (Z y)) hd.mfderiv).symm
    · rw [hχ.map_zero]
      exact sub_self _
  rw [not_le] at hband
  rcases hJ.cases_of_cut_pos h hle (hB.pos.trans hband) with ⟨d, hd, hxP⟩ | ⟨y, hy, rfl⟩
  · have hSd : x ∉ S d := fun hS => by
      obtain ⟨i, -, hi⟩ := hZ.high d hd x hS
      exact hx hi.field_eq_zero
    have hu : u d x < ε d / 2 := not_le.1 fun hu => (hrate d x hxP hu hSd).not_ge hfall
    have hpos := hB.depth_pos d x hxP
    obtain ⟨w, hw, hwP, hwle, hwd⟩ := exists_levelFunction isOpen_interior
      (hB.contMDiffOn_depth d) (hB.isClosed_deep d (u d x / 2) (half_pos hpos))
    set a : ℝ := expNegInvGlue (ε d / 2 - u d x / 2)
    have hup : ∀ z, w z ≤ a → z ∈ P d → u d z ≤ ε d / 2 := fun z hz hzP => not_lt.1 fun h' => by
      rw [hwP z hzP] at hz
      exact (expNegInvGlue_lt (by linarith) (sub_lt_sub_right h' _)).not_ge hz
    have hR : ∀ t', 0 ≤ t' → χ t' x ∈ {z | δ ≤ τ z} := fun t' ht' =>
      le_flow_of_le hχ hτ (fun z hz => hZ.level z (by linarith [hB.pos]) hz.le) hband.le ht'
    have hwx : w x = expNegInvGlue (u d x - u d x / 2) := hwP x hxP
    obtain ⟨t', -, ht'⟩ := exists_flow_eq_of_pos hχ hZ.contMDiff_field hw
      (isClosed_le continuous_const hτ.continuous) hR (a := a)
      (hwx ▸ (expNegInvGlue_lt (by linarith) (sub_lt_sub_right hu _)).le) fun z hzR hz hza => by
        obtain ⟨hzP, hzu⟩ := hwle (u d x) (by linarith) z (hwx ▸ hz)
        obtain ⟨k, hk, hkd⟩ := hwd z hzP (by linarith)
        rw [hkd]
        exact mul_pos hk (hZ.enter d hd z hzP
          (by linarith [hup z hza hzP, hB.pos_width d]) hzR)
    refine ⟨⟨fun z => w z - a, hw.sub contMDiff_const, fun z hz => ?_⟩, t', sub_eq_zero.2 ht'⟩
    obtain ⟨hzP, hzu⟩ := hwle (ε d / 2) (by linarith) z (sub_eq_zero.1 hz).ge
    obtain ⟨k, hk, hkd⟩ := hwd z hzP (by linarith)
    have hd' := ((hw.mdifferentiable (by simp) z).hasMFDerivAt).sub
      (hasMFDerivAt_const (I := 𝓡 4) a z)
    refine lt_of_lt_of_eq (mul_pos hk (hZ.enter d hd z hzP
      (by linarith [hup z (sub_eq_zero.1 hz).le hzP, hB.pos_width d])
      (hB.lt_cut d hd z hzP hzu).le)) ?_
    rw [← hkd]
    refine Eq.trans (sub_zero _).symm ?_
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => L (Z z)) hd'.mfderiv).symm
  · have hV0 : V y ≠ 0 := fun h0 => hx (by
      rw [hZ.apply_face y hy, h0]
      exact map_zero _)
    exact absurd hfall (hface y hy (by linarith [hB.pos]) hV0).not_ge

end HandleCalculus

end
