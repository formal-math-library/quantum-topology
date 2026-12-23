import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.Slide.SolidShell
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Tube

/-!
# A solid torus about one component of a framed link

A component of a framed link in an oriented three-manifold is the core of a positively embedded
open solid torus, the framing a positive multiple of the first direction across, the closure of
which meets no other component.

## Main results

* `Canon.SolidTorus.exists_coreTube`
-/

noncomputable section

open Module Real Set Function Filter
open Canon.Skein (exists_tubes tubeFrame tubeFrame_middle triple IsNormalField modelVec)
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

/-- The real and imaginary parts as coordinates of the plane. -/
def toPlane : ℂ →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM]

lemma toPlane_apply (z : ℂ) : toPlane z = ![z.re, z.im] := by
  funext i
  fin_cases i <;> simp [toPlane]

lemma toPlane_injective : Injective toPlane := fun z w h => by
  rw [toPlane_apply, toPlane_apply] at h
  exact Complex.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1)

lemma norm_toPlane_le (z : ℂ) : ‖toPlane z‖ ≤ ‖z‖ := by
  rw [toPlane_apply, pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro i
  fin_cases i
  · simpa using Complex.abs_re_le_norm z
  · simpa using Complex.abs_im_le_norm z

lemma norm_tubeFactor_lt_one (z : ℂ) : ‖tubeFactor z‖ < 1 :=
  norm_tube_snd_lt_one (1, z)

lemma finrank_parameters : finrank ℝ (ℝ × (Fin 2 → ℝ)) = 3 := by simp

/-- The standard basis of the parameters of a tube. -/
def parameterBasis : Basis (Fin (finrank ℝ (ℝ × (Fin 2 → ℝ)))) ℝ (ℝ × (Fin 2 → ℝ)) :=
  (Basis.ofEquivFun
    ({ toFun := fun x => ![x.1, x.2 0, x.2 1]
       map_add' := fun x y => by funext i; fin_cases i <;> simp
       map_smul' := fun c x => by funext i; fin_cases i <;> simp
       invFun := fun y => (y 0, ![y 1, y 2])
       left_inv := fun x => Prod.ext rfl (by funext i; fin_cases i <;> rfl)
       right_inv := fun y => by funext i; fin_cases i <;> rfl } :
      (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] (Fin 3 → ℝ))).reindex (finCongr finrank_parameters.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

omit [BoundarylessManifold I M] [IsManifold I ∞ M] [T2Space M] in
/-- A linear map of the cover to the parameters with positive determinant, followed by a tube
with a positive frame, preserves the orientation. -/
lemma preservesOrientation_comp_tube (hE : finrank ℝ E = 3)
    {o : Orientation ℝ E (Fin (finrank ℝ E))} {ψ : ℝ × (Fin 2 → ℝ) → M} {z : ℝ × (Fin 2 → ℝ)}
    (h : IsPositiveFrame o (tubeFrame (I := I) hE ψ z)) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {T : ℂ →L[ℝ] ℂ} (hT : 0 < LinearMap.det T.toLinearMap) :
    PreservesOrientation
      ((differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ψ z).comp
        ((c • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((d • toPlane).comp (T.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))))).toLinearMap
      coverOrientation o := by
  refine PreservesOrientation.comp (o' := parameterBasis.orientation) ?_ ?_
  · rw [coverOrientation, Basis.orientation, Basis.orientation,
      preservesOrientation_rayOfNeZero_iff _ _ (finrank_parameters.trans finrank_cover.symm)
        (coverBasis.reindex (finCongr finrank_cover.symm)), Basis.det_self, one_mul, parameterBasis,
      Basis.det_reindex, Basis.det_apply, Matrix.det_fin_three]
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two] at hT
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr] at hT
    simp [Basis.toMatrix_apply, frameMap, coverBasis, toPlane_apply]
    rw [show ({ re := 1, im := 0 } : ℂ) = 1 from rfl, show ({ re := 0, im := 1 } : ℂ) = Complex.I
      from rfl]
    nlinarith [mul_pos (mul_pos hc (mul_pos hd hd)) (sub_pos.2 hT)]
  · induction o using Module.Ray.ind with | h g hg =>
    rw [isPositiveFrame_rayOfNeZero] at h
    rw [Basis.orientation, preservesOrientation_rayOfNeZero_iff _ _
      (hE.trans finrank_parameters.symm) parameterBasis, Basis.det_self, one_mul]
    refine lt_of_lt_of_eq h (congrArg g ?_)
    funext k
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast hE.symm j = k := ⟨Fin.cast hE k, by simp⟩
    fin_cases j <;>
      simp [tubeFrame, triple, frameMap, parameterBasis] <;>
      first | rfl | (congr 1; exact Prod.ext rfl (by funext q; fin_cases q <;> rfl))

/-- A component of a framed link is the framed core of a positively embedded solid torus whose
closure misses the other components. -/
theorem exists_coreTube (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M) (L : FramedLink I M)
    (i : Fin L.numComponents) :
    ∃ (τ : Circle × ℂ → M) (a : ℝ) (u : ℝ → TangentBundle I M),
      0 < a ∧ ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ ∧ Injective τ ∧
      IsOrientationPreserving orientation o τ ∧
      (∀ j, j ≠ i → ∀ t, L.curve j t ∉ closure (range τ)) ∧
      IsNormalField L i u ∧
      (∀ t, IsPositiveFrame (o.orient (L.band i t).proj)
        (triple hE (curveVelocity I (fun s => (L.band i s).proj) t : E) ((L.band i t).2 : E)
          ((u t).2 : E))) ∧
      ∀ t (x y : ℝ), tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ
          (coverPoint (2 * π * t, 0) (0, ⟨x, y⟩)) =
        ⟨(L.band i t).proj, ((a * x) • modelVec (I := I) (L.band i t).2 +
          (a * y) • modelVec (I := I) (u t).2 : E)⟩ := by
  obtain ⟨ψs, hψs, hper, hmid, hd, ε, hε, hpos, hjoint⟩ := exists_tubes hE o L
  set ψ := ψs i with hψ_def
  have hψ : ContMDiff 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ∞ ψ := hψs i
  set δ := ε / 2 with hδ_def
  have hδ : 0 < δ := half_pos hε
  have hδε : δ < ε := half_lt_self hε
  -- the tube in the cover
  let l : ℝ × ℂ → ℝ × (Fin 2 → ℝ) := fun x => ((2 * π)⁻¹ * x.1, δ • toPlane (tubeFactor x.2))
  have hl : ContDiff ℝ ∞ l := (contDiff_const.mul contDiff_fst).prodMk
    ((toPlane.contDiff.comp (contDiff_tubeFactor.comp contDiff_snd)).const_smul δ)
  have hln : ∀ x, ‖(l x).2‖ ≤ δ := fun x => by
    show ‖δ • toPlane (tubeFactor x.2)‖ ≤ δ
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_le_of_le_one_right hδ.le
      ((norm_toPlane_le _).trans (norm_tubeFactor_lt_one _).le)
  have hk : ∀ t w (k : ℤ), ψ (t + k, w) = ψ (t, w) := fun t w k => by
    simpa using (show Periodic (fun t => ψ (t, w)) 1 from fun t => hper i t w).int_mul k t
  let G : ℝ × ℂ → M := ψ ∘ l
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ G := hψ.comp hl.contMDiff
  have hGcover : ∀ x x', cover x = cover x' → G x = G x' := fun x x' h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h₁
    have e : l x = ((l x').1 + m, (l x').2) := Prod.ext
      (by show (2 * π)⁻¹ * x.1 = (2 * π)⁻¹ * x'.1 + m; rw [hm]; field_simp)
      (by show δ • toPlane (tubeFactor x.2) = δ • toPlane (tubeFactor x'.2)
          rw [show x.2 = x'.2 from h₂])
    show ψ (l x) = ψ (l x')
    rw [e, hk]
  let τ : Circle × ℂ → M := fun y => G (surjInv surjective_cover y)
  have hτc : ∀ x, τ (cover x) = G x := fun x =>
    hGcover _ _ (surjInv_eq surjective_cover (cover x))
  have hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ := fun y => by
    obtain ⟨x₀, rfl⟩ := surjective_cover y
    set U : Set (ℝ × ℂ) := {x | |x.1 - x₀.1| < π}
    have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hinj : InjOn cover U := fun x hx x' hx' h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h₁
      have hb : |(m : ℝ) * (2 * π)| < 2 * π := by
        rw [show (m : ℝ) * (2 * π) = (x.1 - x₀.1) - (x'.1 - x₀.1) by linarith]
        obtain ⟨a₁, a₂⟩ := abs_lt.1 (show |x.1 - x₀.1| < π from hx)
        obtain ⟨b₁, b₂⟩ := abs_lt.1 (show |x'.1 - x₀.1| < π from hx')
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
        mul_lt_iff_lt_one_left (by positivity)] at hb
      obtain rfl : m = 0 := by
        rw [← Int.cast_abs] at hb
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast hb)
      exact Prod.ext (by simpa using hm) h₂
    have hx₀ : x₀ ∈ U := by simp [U, pi_pos]
    obtain ⟨hnhds, hs⟩ := map_nhds_and_contMDiffAt_invFunOn hU contMDiff_cover.contMDiffOn hinj
      hx₀ (bijective_differential_cover x₀)
    refine (((hG _).comp (cover x₀) hs)).congr_of_eventuallyEq ?_
    rw [← hnhds]
    filter_upwards [image_mem_map (hU.mem_nhds hx₀)] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hτc, Function.comp_apply, hinj.leftInvOn_invFunOn hx]
  have hinj : Injective τ := fun y y' h => by
    obtain ⟨x, rfl⟩ := surjective_cover y
    obtain ⟨x', rfl⟩ := surjective_cover y'
    rw [hτc, hτc] at h
    obtain ⟨-, hw, k, hk'⟩ := hjoint i i _ _ _ _ ((hln x).trans hδε.le) ((hln x').trans hδε.le) h
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨-k, ?_⟩) (tubeFactor_injective (toPlane_injective
      (smul_right_injective _ hδ.ne' hw)))
    have : (2 * π)⁻¹ * x'.1 = (2 * π)⁻¹ * x.1 + k := hk'
    field_simp at this
    push_cast
    linarith
  have hdl : ∀ x, HasFDerivAt l (((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((δ • toPlane).comp ((fderiv ℝ tubeFactor x.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) x :=
    fun x => (hasFDerivAt_fst.const_mul ((2 * π)⁻¹)).prodMk
      ((δ • toPlane).hasFDerivAt.comp x
        ((contDiff_tubeFactor.differentiable (by simp) x.2).hasFDerivAt.comp x hasFDerivAt_snd))
  have hdG : ∀ x, differential 𝓘(ℝ, ℝ × ℂ) I G x =
      (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ψ (l x)).comp
        (((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((δ • toPlane).comp
            ((fderiv ℝ tubeFactor x.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) := fun x => by
    rw [differential_comp (hψ.mdifferentiableAt (by simp))
      (hl.contMDiff.mdifferentiableAt (by simp))]
    congr 1
    exact (hdl x).hasMFDerivAt.mfderiv
  have hτo : IsOrientationPreserving orientation o τ := fun y => by
    obtain ⟨x, rfl⟩ := surjective_cover y
    refine PreservesOrientationAt.of_comp_right (f := cover) (o := coverManifoldOrientation)
      (preserves_orientation_cover x) ?_ (hτ.mdifferentiableAt (by simp))
      (contMDiff_cover.mdifferentiableAt (by simp))
    rw [show τ ∘ cover = G from funext hτc]
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) I G x).toLinearMap coverOrientation
      (o.orient (G x))
    rw [hdG]
    exact preservesOrientation_comp_tube hE (hpos i _ _ ((hln x).trans hδε.le)).1
      (inv_pos.2 two_pi_pos) hδ (det_fderiv_tubeFactor_pos _)
  -- the other components avoid the closed tube
  have hfar : ∀ j, j ≠ i → ∀ t, L.curve j t ∉ closure (range τ) := fun j hj t hmem => by
    set K := ψ '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Fin 2 → ℝ) δ)
    have hK : IsClosed K :=
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image hψ.continuous).isClosed
    have hsub : range τ ⊆ K := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := surjective_cover y
      refine ⟨(Int.fract (l x).1, (l x).2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        mem_closedBall_zero_iff.2 (hln x)⟩, ?_⟩
      rw [hτc, ← hk (Int.fract (l x).1) (l x).2 ⌊(l x).1⌋, Int.fract_add_floor]
      rfl
    obtain ⟨⟨s, w⟩, ⟨-, hw⟩, hsw⟩ := closure_minimal hsub hK hmem
    rw [← hmid j t] at hsw
    exact hj (hjoint i j s t w 0 ((mem_closedBall_zero_iff.1 hw).trans hδε.le)
      (by rw [norm_zero]; exact hε.le) hsw).1.symm
  -- the second field
  let u : ℝ → TangentBundle I M := fun t =>
    tangentMap 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ψ ⟨(t, 0), ((0 : ℝ), ![0, 1])⟩
  have hu : ContMDiff 𝓘(ℝ) I.tangent ∞ u := by
    have h : ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ × (Fin 2 → ℝ)).prod 𝓘(ℝ, ℝ × (Fin 2 → ℝ))) ∞
        (fun t : ℝ => (((t, 0), ((0 : ℝ), ![0, 1])) :
          ModelProd (ℝ × (Fin 2 → ℝ)) (ℝ × (Fin 2 → ℝ)))) :=
      (contDiff_id.prodMk contDiff_const).contMDiff.prodMk contMDiff_const
    erw [chartedSpaceSelf_prod] at h
    exact (hψ.contMDiff_tangentMap (by simp)).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h)
  have hslice : ∀ t (v : Fin 2 → ℝ), differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ψ (t, 0) (0, v) =
      differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => ψ (t, w)) 0 v := fun t v => by
    have h := Skein.differential_member_middle (G := fun z : (ℝ × ℝ) × (Fin 2 → ℝ) =>
      ψ (z.1.2, z.2)) (hψ.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contMDiff)
      0 t ((0 : ℝ), v)
    simpa using h
  have hband : ∀ t, differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ψ (t, 0) (0, ![1, 0]) =
      modelVec (I := I) (L.band i t).2 := fun t => (hslice t _).trans (hd i t)
  have huproj : ∀ t, (u t).proj = (L.band i t).proj := fun t => hmid i t
  have huper : Periodic u 1 := fun t => by
    have hsh := ((hasFDerivAt_id (𝕜 := ℝ) ((t, 0) : ℝ × (Fin 2 → ℝ))).add_const
      ((1 : ℝ), (0 : Fin 2 → ℝ))).hasMFDerivAt
    have e : id ((t, 0) : ℝ × (Fin 2 → ℝ)) + ((1 : ℝ), (0 : Fin 2 → ℝ)) = (t + 1, 0) := by simp
    have hd' := (hψ.mdifferentiableAt (by simp)).hasMFDerivAt.comp
      (f := fun x : ℝ × (Fin 2 → ℝ) => id x + ((1 : ℝ), (0 : Fin 2 → ℝ))) (t, 0) hsh
    have heq : (ψ ∘ fun x : ℝ × (Fin 2 → ℝ) => id x + ((1 : ℝ), (0 : Fin 2 → ℝ))) = ψ :=
      funext fun x => by
        show ψ (x.1 + 1, x.2 + 0) = ψ x
        rw [add_zero]; exact hper i x.1 x.2
    rw [heq, e] at hd'
    refine Bundle.TotalSpace.ext (hper i t 0) (heq_of_eq ?_)
    exact (DFunLike.congr_fun hd'.mfderiv ((0 : ℝ), ![0, 1])).symm
  have hframe : ∀ t, IsPositiveFrame (o.orient (L.band i t).proj)
      (triple hE (curveVelocity I (fun s => (L.band i s).proj) t : E) ((L.band i t).2 : E)
        ((u t).2 : E)) := fun t => by
    have h := (hpos i t 0 (by rw [norm_zero]; exact hε.le)).1
    rw [tubeFrame_middle hE hψ, hd i t, ← hslice] at h
    rw [show (fun s => (L.band i s).proj) = fun s => ψ (s, 0) from (funext (hmid i)).symm,
      show (L.band i t).proj = ψ (t, 0) from (hmid i t).symm]
    exact h
  have hnormal : IsNormalField L i u := ⟨hu, huper, huproj, fun t => by
    obtain ⟨f, -, -, hf⟩ := hframe t
    classical
    refine (Skein.linearIndependent_triple_iff hE).1 (Decidable.by_contra fun hdep => hf.ne' ?_)
    exact f.map_linearDependent _ hdep⟩
  have h0 : HasFDerivAt tubeFactor ((√2)⁻¹ • ContinuousLinearMap.id ℝ ℂ) (0 : ℂ) := by
    have h1 : DifferentiableAt ℝ (fun z : ℂ => (√(‖z‖ ^ 2 + 2))⁻¹) 0 :=
      (((contDiff_norm_sq ℝ (E := ℂ) (n := ∞)).add contDiff_const).sqrt fun z => by positivity).inv
        (fun z => by positivity) |>.differentiable (by simp) 0
    exact (h1.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv (by simp)
  refine ⟨τ, δ * (√2)⁻¹, u, by positivity, hτ, hinj, hτo, hfar, hnormal, hframe, fun t x y => ?_⟩
  rw [coverPoint, ← tangentMap_comp_at _ (hτ.mdifferentiableAt (by simp))
    (contMDiff_cover.mdifferentiableAt (by simp)), show τ ∘ cover = G from funext hτc]
  have hl0 : l (2 * π * t, 0) = (t, 0) := by
    refine Prod.ext ?_ ?_
    · show (2 * π)⁻¹ * (2 * π * t) = t
      field_simp
    · show δ • toPlane (tubeFactor 0) = 0
      simp [tubeFactor]
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show ψ (l (2 * π * t, 0)) = _
    rw [hl0]
    exact hmid i t
  · show differential 𝓘(ℝ, ℝ × ℂ) I G (2 * π * t, 0) ((0 : ℝ), ⟨x, y⟩) = _
    rw [hdG, hl0, h0.fderiv]
    have e : (((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((δ • toPlane).comp
        (((√2)⁻¹ • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))))
          ((0 : ℝ), (⟨x, y⟩ : ℂ)) =
        (δ * (√2)⁻¹ * x) • ((0 : ℝ), ![(1 : ℝ), 0]) + (δ * (√2)⁻¹ * y) • ((0 : ℝ), ![(0 : ℝ), 1]) :=
            by
      refine Prod.ext (by simp) ?_
      funext k
      fin_cases k <;> simp [toPlane_apply] <;> ring
    refine Eq.trans (congrArg (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ψ (t, 0)) e) ?_
    rw [map_add, map_smul, map_smul, hband]
    rfl

end Canon.SolidTorus
