import Canon.RepresentationTheory.Lie.Localization.HarishChandraCharacter
import Canon.Geometry.Manifold.VectorBundle.Connection.LeviCivita.Sanity
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

open Bundle CategoryTheory
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace HarishChandraCharacterSanity

section Trivial

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a normed space, `mvfderiv` is the Fréchet derivative. -/
theorem mvfderiv_modelSpace {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : E → G)
    (x : E) : mvfderiv 𝓘(ℝ, E) g x = fderiv ℝ g x := by
  ext v
  show NormedSpace.fromTangentSpace (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) g x v) = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- A section of `E × F` differentiable as a section is differentiable as a map. -/
theorem differentiableAt_of_mdiff {σ : Π x : E, Trivial E F x} {x : E}
    (h : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (σ y)) x) :
    DifferentiableAt ℝ (σ : E → F) x := by
  have h' := (mdifferentiableAt_section _ σ).1 h
  exact mdifferentiableAt_iff_differentiableAt.1 h'

/-- A smooth section of `E × F` is a smooth map `E → F`. -/
theorem contDiffAt_of_contMDiff {σ : Π x : E, Trivial E F x}
    (h : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (fun y => TotalSpace.mk' F y (σ y)))
    (x : E) : ContDiffAt ℝ ∞ (σ : E → F) x := by
  have h' := (contMDiffAt_section x).1 (h x)
  exact contMDiffAt_iff_contDiffAt.1 h'

/-- The trivial connection `d` on the product bundle `E × F`, `(∇ s)(x) = Ds(x)`. -/
def trivialCov : CovariantDerivative 𝓘(ℝ, E) F (Trivial E F) where
  toFun σ x := (fderiv ℝ (σ : E → F) x : E →L[ℝ] F)
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ => by
        have h := fderiv_add (differentiableAt_of_mdiff hσ) (differentiableAt_of_mdiff hσ')
        exact h
      leibniz := fun hσ hg _ => by
        rw [mvfderiv_modelSpace]
        have h := fderiv_smul (mdifferentiableAt_iff_differentiableAt.1 hg)
          (differentiableAt_of_mdiff hσ)
        exact h }

/-- Membership in `flatSections` unfolded. -/
theorem mem_flatSections_iff (cov : CovariantDerivative 𝓘(ℝ, E) F (Trivial E F))
    (σ : Π x : E, Trivial E F x) :
    σ ∈ cov.flatSections ↔ CMDiff ∞ (T% σ) ∧ cov σ = 0 := Iff.rfl

/-- The step function `1_{(0, ∞)}` on `ℝ`. -/
def step : ℝ → ℝ := fun x => if 0 < x then 1 else 0

/-- The step function is discontinuous at `0`. -/
theorem step_not_continuousAt : ¬ ContinuousAt step 0 := by
  intro hc
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, h⟩ := hc (1 / 2) (by norm_num)
  have := h (x := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  norm_num [step, half_pos hδ, Real.dist_eq] at this

/-- `d` kills the step section at every point (it is locally constant off `0`, and not
differentiable at `0`). -/
theorem trivialCov_step : (trivialCov (E := ℝ) (F := ℝ)) (step : Π x : ℝ, Trivial ℝ ℝ x) = 0 := by
  funext x
  show fderiv ℝ step x = 0
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have : step =ᶠ[nhds x] fun _ => 0 :=
      (gt_mem_nhds hx).mono fun y hy => by simp [step, not_lt.2 hy.le]
    rw [this.fderiv_eq]; simp
  · exact fderiv_zero_of_not_differentiableAt fun hd => step_not_continuousAt hd.continuousAt
  · have : step =ᶠ[nhds x] fun _ => 1 := (lt_mem_nhds hx).mono fun y hy => by simp [step, hy]
    rw [this.fderiv_eq]; simp

/-- A constant section of `ℝ × ℝ` is a flat section of `d`. -/
theorem const_mem_flatSections (c : ℝ) :
    (fun _ => c : Π x : ℝ, Trivial ℝ ℝ x) ∈ (trivialCov (E := ℝ) (F := ℝ)).flatSections := by
  refine (mem_flatSections_iff _ _).2 ⟨fun x => (contMDiffAt_section x).2 contMDiffAt_const, ?_⟩
  funext x
  show fderiv ℝ (fun _ : ℝ => c) x = 0
  simp

/-- Non-instance: the section `x ↦ x` of `ℝ × ℝ` is smooth but not flat for `d`. -/
theorem id_not_mem_flatSections :
    (fun x => x : Π x : ℝ, Trivial ℝ ℝ x) ∉ (trivialCov (E := ℝ) (F := ℝ)).flatSections := by
  rw [mem_flatSections_iff]
  rintro ⟨-, h⟩
  have h1 := congrArg (fun f => f 0 (1 : ℝ)) h
  change fderiv ℝ (fun x : ℝ => x) 0 1 = 0 at h1
  simp at h1

/-- Non-instance: the step section has `∇ = 0` everywhere for `d` but is not a flat section (it is
not smooth). -/
theorem step_not_mem_flatSections :
    (trivialCov (E := ℝ) (F := ℝ)) (step : Π x : ℝ, Trivial ℝ ℝ x) = 0 ∧
      (step : Π x : ℝ, Trivial ℝ ℝ x) ∉ (trivialCov (E := ℝ) (F := ℝ)).flatSections :=
  ⟨trivialCov_step, fun h => step_not_continuousAt
    (contDiffAt_of_contMDiff ((mem_flatSections_iff _ _).1 h).1 0).continuousAt⟩

/-- The fibre coordinate `(x, ξ) ↦ ξ` of the product bundle `E × F` is differentiable. -/
theorem mdifferentiableAt_fibreCoord (q : TotalSpace F (Trivial E F)) :
    MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, F)
      (fun q : TotalSpace F (Trivial E F) => (q.2 : F)) q := by
  have he := ((trivializationAt F (Trivial E F) q.proj).contMDiffOn (n := 1)
    (IB := 𝓘(ℝ, E))).contMDiffAt
    ((trivializationAt F (Trivial E F) q.proj).open_source.mem_nhds
      (FiberBundle.mem_trivializationAt_proj_source))
  exact (contMDiffAt_snd.comp q he).mdifferentiableAt one_ne_zero

/-- Read through the fibre coordinate, the velocity `dσ_x(v)` of a section of `E × F` is
`Dσ(x) v`. -/
theorem mfderiv_fibreCoord_section {σ : Π x : E, Trivial E F x} {x : E}
    {q : TotalSpace F (Trivial E F)} (hq : TotalSpace.mk' F x (σ x) = q)
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (σ y)) x) (v : E) :
    mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) (fun q : TotalSpace F (Trivial E F) => (q.2 : F))
        q (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
          (fun y => TotalSpace.mk' F y (σ y)) x v) = fderiv ℝ (σ : E → F) x v := by
  subst hq
  rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp x (mdifferentiableAt_fibreCoord _) hσ]
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (σ : E → F) x v = _
  rw [mfderiv_eq_fderiv]; rfl

/-- Non-instance: for `d` on `ℝ × ℝ`, at `(0, 0)` the velocity `(1, 1)` of the section `x ↦ x`,
which is not parallel at `0`, is not horizontal. The sections parallel at `0` have velocities
`(v, 0)`, so `T_b` lies in the kernel of the fibre coordinate. -/
theorem idVelocity_not_mem_horizontalSpace :
    mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (fun y : ℝ => TotalSpace.mk' ℝ y ((fun x => x : Π x : ℝ, Trivial ℝ ℝ x) y)) 0 1 ∉
      (trivialCov (E := ℝ) (F := ℝ)).horizontalSpace
        (⟨0, 0⟩ : TotalSpace ℝ (Trivial ℝ ℝ)) := by
  let Φ := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
    (fun q : TotalSpace ℝ (Trivial ℝ ℝ) => (q.2 : ℝ)) (⟨0, 0⟩ : TotalSpace ℝ (Trivial ℝ ℝ))
  have hle : (trivialCov (E := ℝ) (F := ℝ)).horizontalSpace
      (⟨0, 0⟩ : TotalSpace ℝ (Trivial ℝ ℝ)) ≤ LinearMap.ker Φ.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨σ, v, hσ0, hσ, hcov, rfl⟩
    have h0 : TotalSpace.mk' ℝ (0 : ℝ) (σ 0) = ⟨0, 0⟩ := by rw [show σ 0 = 0 from hσ0]
    have hd : fderiv ℝ (σ : ℝ → ℝ) 0 = 0 := hcov
    change Φ _ = 0
    rw [mfderiv_fibreCoord_section h0 hσ, hd, zero_apply]
  intro hmem
  have h := hle hmem
  change Φ _ = 0 at h
  have hid : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (fun y : ℝ => TotalSpace.mk' ℝ y ((fun x => x : Π x : ℝ, Trivial ℝ ℝ x) y)) 0 :=
    (mdifferentiableAt_section _ _).2 mdifferentiableAt_id
  rw [mfderiv_fibreCoord_section rfl hid, fderiv_fun_id, ContinuousLinearMap.id_apply] at h
  exact one_ne_zero (α := ℝ) h

end Trivial

/-- Degenerate case: over a zero-dimensional base every tangent vector of the total space is
vertical, `T_f = T_p(V)`. -/
theorem verticalSpace_eq_top_of_subsingleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] (p : TotalSpace F V) :
    verticalSpace I F V p = ⊤ :=
  eq_top_iff.2 fun _ _ => LinearMap.mem_ker.2 (Subsingleton.elim (α := E) _ _)

/-- Characterisation: the velocity `dσ_x(v)` of a section differentiable at `x` is vertical iff
`v = 0` (`dπ ∘ dσ_x = id`). In particular on `ℝ × ℝ` the horizontal velocity of a constant section
is not vertical. -/
theorem mfderiv_section_mem_verticalSpace_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] (σ : Π x : M, V x) (x : M)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y => TotalSpace.mk' F y (σ y)) x)
    (v : TangentSpace I x) :
    mfderiv I (I.prod 𝓘(ℝ, F)) (fun y => TotalSpace.mk' F y (σ y)) x v ∈
      verticalSpace I F V ⟨x, σ x⟩ ↔ v = 0 := by
  rw [verticalSpace, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ← ContinuousLinearMap.comp_apply, ← mfderiv_comp x (mdifferentiableAt_proj _) hσ]
  exact Iff.of_eq (congrArg (· = (0 : TangentSpace I x)) (congrArg (fun f => f v) (mfderiv_id)))

/-- Degenerate case: over a zero-dimensional base there is no nonzero horizontal vector,
`T_b = ⊥`. -/
theorem horizontalSpace_eq_bot_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
    (cov : CovariantDerivative I F V) (p : TotalSpace F V) : cov.horizontalSpace p = ⊥ := by
  unfold CovariantDerivative.horizontalSpace
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨σ, v, -, -, -, rfl⟩
  have hv : v = 0 := Subsingleton.elim (α := E) _ _
  rw [hv, map_zero]
  exact zero_mem _

section LeviCivita

set_option backward.isDefEq.respectTransparency false

/-- Levi-Civita case: `d` on `T*F` is the Levi-Civita connection of the standard metric of an
inner product space `F ≠ 0`, and its horizontal space is not contained in the vertical one: the
velocity of the constant covector field through `p` in a direction `v ≠ 0` is horizontal and not
vertical. -/
theorem flatCov_isLeviCivita_and_not_horizontalSpace_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Nontrivial F]
    (p : TotalSpace (F →L[ℝ] ℝ) (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x)) :
    (LeviCivitaSanity.flatCov (E := F)).IsLeviCivita ∧
      ¬ (LeviCivitaSanity.flatCov (E := F)).horizontalSpace p ≤
        verticalSpace 𝓘(ℝ, F) (F →L[ℝ] ℝ)
          (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x) p := by
  refine ⟨LeviCivitaSanity.flatCov_isLeviCivita, fun hle => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let σ : Π x : F, TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x := fun _ => p.2
  have hσ : MDifferentiableAt 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun y => TotalSpace.mk' (F →L[ℝ] ℝ) y (σ y)) p.proj :=
    (LeviCivitaSanity.contMDiff_const_oneForm p.2 p.proj).mdifferentiableAt (by simp)
  have hpar : LeviCivitaSanity.flatCov σ p.proj = 0 := by
    show fderiv ℝ (fun _ : F => p.2) p.proj = 0
    exact fderiv_const_apply _
  have hmem := hle (Submodule.subset_span ⟨σ, v, rfl, hσ, hpar, rfl⟩)
  exact hv ((mfderiv_section_mem_verticalSpace_iff σ p.proj hσ v).1 hmem)

/-- On `T*F`, the inclusion `η ↦ (x, η)` of the fibre over `x` is differentiable. -/
theorem mdifferentiableAt_cotangentFibreIncl {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x : F) (ξ : F →L[ℝ] ℝ) :
    MDifferentiableAt 𝓘(ℝ, F →L[ℝ] ℝ) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun η : F →L[ℝ] ℝ => (⟨x, η⟩ : TotalSpace (F →L[ℝ] ℝ)
        (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x))) ξ := by
  rw [mdifferentiableAt_totalSpace]
  refine ⟨mdifferentiableAt_const, ?_⟩
  simp only [LeviCivitaSanity.triv_oneForm]
  exact mdifferentiableAt_id

/-- On `T*F`, the fibre coordinate of the trivialisation at `q` is differentiable at
`q`. -/
theorem mdifferentiableAt_cotangentFibreCoord {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (q : TotalSpace (F →L[ℝ] ℝ) (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x)) :
    MDifferentiableAt (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, F →L[ℝ] ℝ)
      (fun q' => ((trivializationAt (F →L[ℝ] ℝ)
        (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x) q.proj q').2 : F →L[ℝ] ℝ)) q := by
  have he := ((trivializationAt (F →L[ℝ] ℝ)
    (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x) q.proj).contMDiffOn (n := 1)
      (IB := 𝓘(ℝ, F))).contMDiffAt
    ((trivializationAt (F →L[ℝ] ℝ)
      (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x) q.proj).open_source.mem_nhds
      (FiberBundle.mem_trivializationAt_proj_source))
  exact (contMDiffAt_snd.comp q he).mdifferentiableAt one_ne_zero

/-- On `T*F`, the derivative of the fibre inclusion `η ↦ (x, η)` is injective (the fibre
coordinate of the model trivialisation is a left inverse of the inclusion). -/
theorem eq_zero_of_mfderiv_cotangentFibreIncl {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x : F) (ξ a : F →L[ℝ] ℝ)
    (h : mfderiv 𝓘(ℝ, F →L[ℝ] ℝ) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun η : F →L[ℝ] ℝ => (⟨x, η⟩ : TotalSpace (F →L[ℝ] ℝ)
        (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x))) ξ a = 0) :
    a = 0 := by
  let ι : (F →L[ℝ] ℝ) → TotalSpace (F →L[ℝ] ℝ)
    (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x) := fun η => ⟨x, η⟩
  let Φ : TotalSpace (F →L[ℝ] ℝ) (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x) →
    (F →L[ℝ] ℝ) := fun q => (trivializationAt (F →L[ℝ] ℝ)
      (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x) x q).2
  have hΦι : Φ ∘ ι = id := funext fun η => by
    simp only [Φ, ι, Function.comp_apply, LeviCivitaSanity.triv_oneForm, id]
  have hΦ : MDifferentiableAt (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, F →L[ℝ] ℝ) Φ (ι ξ) :=
    mdifferentiableAt_cotangentFibreCoord (ι ξ)
  have hid := mfderiv_id (I := 𝓘(ℝ, F →L[ℝ] ℝ)) (x := ξ)
  have hcomp := mfderiv_comp ξ hΦ (mdifferentiableAt_cotangentFibreIncl x ξ)
  rw [hΦι, hid] at hcomp
  have h1 := DFunLike.congr_fun hcomp a
  exact h1.trans ((congrArg (mfderiv (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, F →L[ℝ] ℝ) Φ (ι ξ))
    h).trans (map_zero _))

/-- Test (Levi-Civita case): at the flat connection `d` on `T*F` (`F ≠ 0` an inner product space),
which is `IsLeviCivita` for the standard metric, `j0 ≠ 0`: the horizontal velocity of the constant
covector field through `p` in a direction `v ≠ 0` goes to `dι(⟪v, ·⟫) ≠ 0`. -/
theorem flatCov_cotangentJ0_ne_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Nontrivial F]
    (p : TotalSpace (F →L[ℝ] ℝ) (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x)) :
    (LeviCivitaSanity.flatCov (E := F)).cotangentJ0 p ≠ 0 := by
  intro h0
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let σ : Π x : F, TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x := fun _ => p.2
  have hσ : MDifferentiableAt 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun y => TotalSpace.mk' (F →L[ℝ] ℝ) y (σ y)) p.proj :=
    (LeviCivitaSanity.contMDiff_const_oneForm p.2 p.proj).mdifferentiableAt (by simp)
  have hpar : LeviCivitaSanity.flatCov σ p.proj = 0 := by
    show fderiv ℝ (fun _ : F => p.2) p.proj = 0
    exact fderiv_const_apply _
  let dσv := mfderiv 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ))
    (fun y => TotalSpace.mk' (F →L[ℝ] ℝ) y (σ y)) p.proj v
  let w : (LeviCivitaSanity.flatCov (E := F)).horizontalSpace p :=
    ⟨dσv, Submodule.subset_span ⟨σ, v, rfl, hσ, hpar, rfl⟩⟩
  have h1 := congrArg Subtype.val (LinearMap.congr_fun h0 w)
  have hπ : mfderiv (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, F)
      (TotalSpace.proj : TotalSpace (F →L[ℝ] ℝ)
        (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x) → F) p dσv = v := by
    simp only [dσv]
    rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp p.proj (mdifferentiableAt_proj _) hσ]
    exact congrArg (fun f => f v) (mfderiv_id : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) id p.proj = _)
  let ξ : F →L[ℝ] ℝ := p.2
  change mfderiv 𝓘(ℝ, F →L[ℝ] ℝ) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ))
    (fun η : F →L[ℝ] ℝ => (⟨p.proj, η⟩ : TotalSpace (F →L[ℝ] ℝ)
      (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x))) ξ
    (innerSL ℝ (mfderiv (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, F) TotalSpace.proj p dσv)) = 0 at h1
  rw [hπ] at h1
  have h2 := eq_zero_of_mfderiv_cotangentFibreIncl p.proj ξ _ h1
  have h3 : innerSL ℝ v v = 0 := by rw [h2]; rfl
  rw [innerSL_apply_apply] at h3
  exact hv (inner_self_eq_zero.1 h3)

/-- Test (Levi-Civita case): at the flat connection `d` on `T*F`, which is `IsLeviCivita` for the
standard metric, `j0` is injective. `T_b` consists of the velocities `(v, 0)` in the model
trivialisation, so `dπ` is injective on `T_b`, and `j0 w = dι(⟪dπ w, ·⟫)` with `dι` injective. -/
theorem flatCov_isLeviCivita_and_cotangentJ0_injective {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (p : TotalSpace (F →L[ℝ] ℝ) (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x)) :
    (LeviCivitaSanity.flatCov (E := F)).IsLeviCivita ∧
      Function.Injective ((LeviCivitaSanity.flatCov (E := F)).cotangentJ0 p) := by
  refine ⟨LeviCivitaSanity.flatCov_isLeviCivita, ?_⟩
  obtain ⟨x, ξ⟩ := p
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  let Φ : TotalSpace (F →L[ℝ] ℝ) (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x) →
      (F →L[ℝ] ℝ) := fun q => (trivializationAt (F →L[ℝ] ℝ)
    (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x) x q).2
  have hΦq (q : TotalSpace (F →L[ℝ] ℝ) (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x)) :
      Φ q = q.2 := LeviCivitaSanity.triv_oneForm x q.proj q.2
  have hker : ∀ w' ∈ (LeviCivitaSanity.flatCov (E := F)).horizontalSpace ⟨x, ξ⟩,
      mfderiv (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, F →L[ℝ] ℝ) Φ ⟨x, ξ⟩ w' = 0 := by
    intro w' hw'
    refine (Submodule.span_le (p := LinearMap.ker (mfderiv (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ))
      𝓘(ℝ, F →L[ℝ] ℝ) Φ ⟨x, ξ⟩).toLinearMap)).2 ?_ hw'
    rintro _ ⟨σ, v, hσx, hσ, hpar, rfl⟩
    change σ x = ξ at hσx
    subst hσx
    have hΦ := mdifferentiableAt_cotangentFibreCoord (TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x) x (σ x))
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp x hΦ hσ]
    have hcomp : Φ ∘ (fun y => TotalSpace.mk' (F →L[ℝ] ℝ)
        (E := fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x) y (σ y)) =
        LeviCivitaSanity.oneFormFun σ := funext fun y => hΦq _
    rw [hcomp, mfderiv_eq_fderiv]
    exact congrArg (fun f => f v) hpar
  let P : TotalSpace (F →L[ℝ] ℝ) (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x) →
      F × (F →L[ℝ] ℝ) := fun q => (q.proj, Φ q)
  let J : F × (F →L[ℝ] ℝ) →
      TotalSpace (F →L[ℝ] ℝ) (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x) :=
    fun y => ⟨y.1, y.2⟩
  have hJP : J ∘ P = id := funext fun q => by
    simp only [Function.comp_apply, J, P, hΦq, id]
  have hΦ : MDifferentiableAt (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, F →L[ℝ] ℝ) Φ ⟨x, ξ⟩ :=
    mdifferentiableAt_cotangentFibreCoord _
  have hP : MDifferentiableAt (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) P
      ⟨x, ξ⟩ := (mdifferentiableAt_proj _).prodMk hΦ
  have hJ : MDifferentiableAt (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) J
      (P ⟨x, ξ⟩) := by
    rw [mdifferentiableAt_totalSpace]
    refine ⟨mdifferentiableAt_fst, ?_⟩
    simp only [J, LeviCivitaSanity.triv_oneForm]
    exact mdifferentiableAt_snd
  have hπw : mfderiv (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, F) TotalSpace.proj
      (⟨x, ξ⟩ : TotalSpace (F →L[ℝ] ℝ)
        (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x)) w.1 = 0 := by
    have h1 := congrArg Subtype.val hw
    change mfderiv 𝓘(ℝ, F →L[ℝ] ℝ) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun η : F →L[ℝ] ℝ => (⟨x, η⟩ : TotalSpace (F →L[ℝ] ℝ)
        (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x))) ξ
      (innerSL ℝ (mfderiv (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, F) TotalSpace.proj
        (⟨x, ξ⟩ : TotalSpace (F →L[ℝ] ℝ)
          (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x)) w.1)) = 0 at h1
    have h2 := eq_zero_of_mfderiv_cotangentFibreIncl x ξ _ h1
    have h3 := congrArg (fun f : F →L[ℝ] ℝ =>
      f (mfderiv (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, F) TotalSpace.proj
        (⟨x, ξ⟩ : TotalSpace (F →L[ℝ] ℝ)
          (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x)) w.1)) h2
    simp only [innerSL_apply_apply, zero_apply] at h3
    exact inner_self_eq_zero.1 h3
  have hPw : mfderiv (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) P ⟨x, ξ⟩
      w.1 = 0 := by
    rw [mfderiv_prodMk (mdifferentiableAt_proj _) hΦ]
    exact Prod.ext hπw (hker w.1 w.2)
  have hid := mfderiv_comp (I' := 𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) (⟨x, ξ⟩ : TotalSpace (F →L[ℝ] ℝ)
    (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] Trivial F ℝ x)) hJ hP
  rw [hJP, mfderiv_id] at hid
  refine Subtype.ext ?_
  have h4 := DFunLike.congr_fun hid w.1
  change w.1 = mfderiv (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) J
    (P ⟨x, ξ⟩) (mfderiv (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) P
      ⟨x, ξ⟩ w.1) at h4
  rw [hPw, map_zero] at h4
  exact h4

end LeviCivita

/-- Characterisation: the velocity `dσ_x(v)` of a section parallel at `x` is horizontal at
`σ(x)` (parallel at `x` only, not everywhere). -/
theorem mfderiv_mem_horizontalSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
    (cov : CovariantDerivative I F V) (σ : Π x : M, V x) (x : M)
    (hσ : MDiffAt (T% σ) x) (hcov : cov σ x = 0) (v : TangentSpace I x) :
    mfderiv I (I.prod 𝓘(ℝ, F)) (fun y => TotalSpace.mk' F y (σ y)) x v ∈
      cov.horizontalSpace ⟨x, σ x⟩ :=
  Submodule.subset_span ⟨σ, v, rfl, hσ, hcov, rfl⟩

section Cotangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Characterisation: read through any left inverse `K` of the fibre inclusion `dι`, `j0 w` is the
covector `g(dπ w, ·)` (no sign, no other normalisation). -/
theorem cotangentJ0_leftInverse
    (cov : CovariantDerivative I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x))
    (p : TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x))
    (K : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p →L[ℝ] (E →L[ℝ] ℝ))
    (hK : ∀ a : E →L[ℝ] ℝ, K (mfderiv 𝓘(ℝ, E →L[ℝ] ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun η : E →L[ℝ] ℝ => (⟨p.proj, η⟩ :
        TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)))
      (@id (E →L[ℝ] ℝ) p.2) a) = a)
    (w : cov.horizontalSpace p) :
    K (cov.cotangentJ0 p w) = innerSL ℝ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj p w) :=
  hK _

/-- Degenerate case: over a zero-dimensional base `j0 = 0` (its domain `T_b` is `⊥`). -/
theorem cotangentJ0_eq_zero_of_subsingleton [Subsingleton E]
    (cov : CovariantDerivative I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x))
    (p : TotalSpace (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)) :
    cov.cotangentJ0 p = 0 := by
  refine LinearMap.ext fun w => ?_
  have hw : w = 0 := Subtype.ext ((Submodule.mem_bot ℝ).1
    (horizontalSpace_eq_bot_of_subsingleton cov p ▸ w.2))
  rw [hw, map_zero, LinearMap.zero_apply]

end Cotangent

section Induction

universe v

/-- Tensor induction along `φ : U → D` sends the regular module `U` to `D`. -/
theorem tensorInduction_regular {U D : Type v} [Ring U] [Ring D] (φ : U →+* D) :
    Nonempty ((ModuleCat.tensorInduction φ).obj (ModuleCat.of U U) ≅ ModuleCat.of D D) := by
  unfold ModuleCat.tensorInduction
  dsimp
  set N := Submodule.span D (Set.range fun p : U × U ↦
    φ p.1 ⊗ₜ[ℤ] p.2 - (1 : D) ⊗ₜ[ℤ] (p.1 • p.2))
  let g0 : TensorProduct ℤ D U →ₗ[ℤ] D :=
    TensorProduct.lift ((LinearMap.mul ℤ D).compl₂ φ.toAddMonoidHom.toIntLinearMap)
  have hg0 : ∀ (a : D) (u : U), g0 (a ⊗ₜ u) = a * φ u := fun _ _ ↦ rfl
  let g : TensorProduct ℤ D U →ₗ[D] D :=
    { toFun := g0
      map_add' := map_add g0
      map_smul' := fun d t ↦ by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a u => simp only [TensorProduct.smul_tmul', hg0, smul_eq_mul, mul_assoc,
            RingHom.id_apply]
        | add s t hs ht => simp only [smul_add, map_add, hs, ht, RingHom.id_apply] }
  have hN : N ≤ LinearMap.ker g := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨u, v⟩, rfl⟩
    change g0 _ = 0
    simp [hg0, map_sub, smul_eq_mul, map_mul]
  let e : (TensorProduct ℤ D U ⧸ N) ≃ₗ[D] D :=
    LinearEquiv.ofLinearMap (N.liftQ g hN)
      (LinearMap.toSpanSingleton D _ (N.mkQ ((1 : D) ⊗ₜ (1 : U))))
      (LinearMap.ext_ring (by simp [g, hg0]))
      (by
        refine Submodule.linearMap_qext N (LinearMap.ext fun t ↦ ?_)
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a u =>
          simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
            Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, LinearMap.id_comp]
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
          have hmem :
              a • (φ u ⊗ₜ[ℤ] (1 : U) - (1 : D) ⊗ₜ[ℤ] (u • (1 : U))) ∈ N :=
            N.smul_mem a (Submodule.subset_span ⟨(u, 1), rfl⟩)
          convert hmem using 1
          simp only [smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rfl
        | add s t hs ht => simp only [map_add, hs, ht])
  exact ⟨e.toModuleIso⟩

/-- Tensor induction sends the zero module to zero. -/
theorem tensorInduction_isZero {U D : Type v} [Ring U] [Ring D] (φ : U →+* D) :
    Limits.IsZero ((ModuleCat.tensorInduction φ).obj (ModuleCat.of U PUnit)) := by
  unfold ModuleCat.tensorInduction
  dsimp
  have hT : Subsingleton (TensorProduct ℤ D PUnit.{v + 1}) := by
    refine ⟨fun s t ↦ ?_⟩
    have h0 : ∀ x : TensorProduct ℤ D PUnit.{v + 1}, x = 0 := fun x ↦ by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul a u => rw [Subsingleton.elim u 0, TensorProduct.tmul_zero]
      | add s t hs ht => rw [hs, ht, add_zero]
    rw [h0 s, h0 t]
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
  rw [Subsingleton.elim a b]

end Induction

end HarishChandraCharacterSanity

namespace LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k A L : Type} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A] [LieRing L]
  [LieAlgebra k L] (α : L →ₗ⁅k⁆ Derivation k A A)
  (η : abstractCartan k L →ₗ[k] A ⊗[k] L) (l : Module.Dual k (abstractCartan k L))

/-- `η(h) - λ(h)` maps to `0` in BMR's `D^λ = D̃ ⊗_{S(𝔥)} k_λ` (no `ρ`), so every
`D^λ`-module restricted to `D̃` has generalized character `λ`. -/
theorem cartanShift_map_cartanDiffOpAt (h : abstractCartan k L) :
    (RingQuot.mkAlgHom k _ : CartanDiffOp α →ₐ[k] CartanDiffOpAt α η l) (cartanShift α η l h) =
      0 := by
  rw [cartanShift, map_sub, sub_eq_zero]
  exact RingQuot.mkAlgHom_rel k ⟨h, rfl, rfl⟩

/-- Non-instance: in `D^μ`, `η(h) - λ(h)` is the scalar `μ(h) - λ(h)`, invertible when
`μ(h) ≠ λ(h)`, so a `D^μ`-module has no nonzero vector of generalized character `λ`. -/
theorem cartanShift_map_cartanDiffOpAt_other (μ : Module.Dual k (abstractCartan k L))
    (h : abstractCartan k L) :
    (RingQuot.mkAlgHom k _ : CartanDiffOp α →ₐ[k] CartanDiffOpAt α η μ) (cartanShift α η l h) =
      algebraMap k _ (μ h - l h) := by
  rw [cartanShift, map_sub, RingQuot.mkAlgHom_rel k ⟨h, rfl, rfl⟩, AlgHom.commutes,
    AlgHom.commutes, ← map_sub]

section Milicic

variable [CharZero k] [FiniteDimensional k L]

/-- Agreement (characteristic `0`): BMR's `D^λ` is Miličić's `D_{λ - ρ}`: `η(h) - λ(h)` maps to `0`
in `TwistedDiffOpAt α η (λ - ρ)`. -/
theorem cartanShift_map_twistedDiffOpAt (h : abstractCartan k L) :
    (RingQuot.mkAlgHom k _ : CartanDiffOp α →ₐ[k] TwistedDiffOpAt α η (l - abstractRho k L))
      (cartanShift α η l h) = 0 := by
  rw [cartanShift, map_sub, sub_eq_zero, RingQuot.mkAlgHom_rel k ⟨h, rfl, rfl⟩, AlgHom.commutes,
    AlgHom.commutes, sub_add_cancel]

/-- Non-instance (characteristic `0`): in Miličić's `D_μ`, `η(h) - λ(h)` is the scalar
`(μ + ρ)(h) - λ(h)`; in particular it is not killed in `D_λ` when `ρ(h) ≠ 0`. -/
theorem cartanShift_map_twistedDiffOpAt_other (μ : Module.Dual k (abstractCartan k L))
    (h : abstractCartan k L) :
    (RingQuot.mkAlgHom k _ : CartanDiffOp α →ₐ[k] TwistedDiffOpAt α η μ) (cartanShift α η l h) =
      algebraMap k _ ((μ + abstractRho k L) h - l h) := by
  rw [cartanShift, map_sub, RingQuot.mkAlgHom_rel k ⟨h, rfl, rfl⟩, AlgHom.commutes,
    AlgHom.commutes, ← map_sub]

/-- Agreement (characteristic `0`): `U(𝔤) → D̃` followed by `D̃ → D_μ` is the upstream
`envelopingToTwistedDiffOpAt` (`Loc` and Miličić's `Δ_μ` use the same `ξ ↦ ξ`). -/
theorem envelopingToCartanDiffOp_comp_mk (μ : Module.Dual k (abstractCartan k L)) :
    ((RingQuot.mkAlgHom k _ : CartanDiffOp α →ₐ[k] TwistedDiffOpAt α η μ).comp
      (envelopingToCartanDiffOp α)) = envelopingToTwistedDiffOpAt α η μ :=
  UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => by
    simp only [envelopingToCartanDiffOp, envelopingToTwistedDiffOpAt, LieHom.coe_comp,
      Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply])

end Milicic

/-- Membership in `Γ_λ(N)` unfolded. -/
theorem mem_genCharSubmodule (N : ModuleCat.{0} (CartanDiffOp α)) (n : N) :
    n ∈ genCharSubmodule α η l N ↔
      ∀ (d : CartanDiffOp α) (h : abstractCartan k L), ∃ j : ℕ,
        cartanShift α η l h ^ j • d • n = 0 := Iff.rfl

/-- Characterisation: `Γ_λ(N)` is the largest submodule on which every `η(h) - λ(h)` is locally
nilpotent. -/
theorem le_genCharSubmodule_iff (N : ModuleCat.{0} (CartanDiffOp α))
    (P : Submodule (CartanDiffOp α) N) :
    P ≤ genCharSubmodule α η l N ↔
      ∀ n ∈ P, ∀ h, ∃ j : ℕ, cartanShift α η l h ^ j • n = 0 := by
  constructor
  · intro hP n hn h
    obtain ⟨j, hj⟩ := hP hn 1 h
    exact ⟨j, by simpa using hj⟩
  · intro hP n hn d h
    exact hP _ (P.smul_mem d hn) h

/-- Non-instance: a nonzero vector fixed by some `η(h) - λ(h)` is not in `Γ_λ(N)`. -/
theorem not_mem_genCharSubmodule_of_fixed (N : ModuleCat.{0} (CartanDiffOp α)) (n : N)
    (h : abstractCartan k L) (hfix : cartanShift α η l h • n = n) (hn : n ≠ 0) :
    n ∉ genCharSubmodule α η l N := by
  intro hmem
  obtain ⟨j, hj⟩ := (le_genCharSubmodule_iff α η l N _).1
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 hmem)) n
    (Submodule.subset_span rfl) h
  have hpow : ∀ i : ℕ, cartanShift α η l h ^ i • n = n := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_smul, hfix, ih]
  exact hn ((hpow j).symm.trans hj)

/-- If every `η(h) - λ(h)` acts by `0` on `N` (as on a `D^λ`-module restricted to `D̃`),
then `Γ_λ(N) = N`. -/
theorem genCharSubmodule_eq_top_of_smul_eq_zero (N : ModuleCat.{0} (CartanDiffOp α))
    (hN : ∀ (h : abstractCartan k L) (n : N), cartanShift α η l h • n = 0) :
    genCharSubmodule α η l N = ⊤ :=
  eq_top_iff.2 fun n _ => (mem_genCharSubmodule α η l N n).2 fun d h =>
    ⟨1, by rw [pow_one, hN]⟩

/-- Agreement with `ModuleCat.genChar` (BMR §3.1.8): for a map `ι : S(𝔥) → D̃` through `η`
(`h ↦ η(h)`) and the character `ζ_λ : S(𝔥) → k` of `λ`, a `D̃`-module of generalized character
`ζ_λ` in the sense of `ModuleCat.genChar` is all of `Γ_λ(N)`. -/
theorem genCharSubmodule_eq_top_of_genChar
    (ι : SymmetricAlgebra k (abstractCartan k L) →ₐ[k] CartanDiffOp α)
    (hι : ∀ h, ι (SymmetricAlgebra.ι k _ h) =
      RingQuot.mkAlgHom k _ (ActionEnveloping.ofSection α (η h)))
    (N : ModuleCat.{0} (CartanDiffOp α))
    (hN : ModuleCat.genChar.{0} ι (SymmetricAlgebra.lift l) N) :
    genCharSubmodule α η l N = ⊤ := by
  obtain ⟨-, n, hn⟩ := hN
  refine eq_top_iff.2 fun m _ d h => ⟨n, ?_⟩
  have hz : SymmetricAlgebra.ι k _ h - algebraMap k _ (l h) ∈
      RingHom.ker (SymmetricAlgebra.lift l : SymmetricAlgebra k (abstractCartan k L) →ₐ[k] k) := by
    rw [RingHom.mem_ker]
    simp [SymmetricAlgebra.lift_ι_apply]
  have hs : cartanShift α η l h = ι (SymmetricAlgebra.ι k _ h - algebraMap k _ (l h)) := by
    rw [map_sub, hι, AlgHom.commutes]
    rfl
  rw [hs, ← map_pow]
  exact hn _ (Ideal.pow_mem_pow hz n) _

/-- If some `η(h) - λ(h)` acts on `N` by a nonzero scalar `c` (as on a `D^μ`-module
restricted to `D̃`, `c = μ(h) - λ(h)`), then `Γ_λ(N) = 0`. -/
theorem genCharSubmodule_eq_bot_of_smul_eq_algebraMap (N : ModuleCat.{0} (CartanDiffOp α))
    (h : abstractCartan k L) (c : k) (hc : c ≠ 0)
    (hN : ∀ n : N, cartanShift α η l h • n = algebraMap k (CartanDiffOp α) c • n) :
    genCharSubmodule α η l N = ⊥ := by
  refine eq_bot_iff.2 fun n hn => (Submodule.mem_bot _).2 ?_
  obtain ⟨j, hj⟩ := (mem_genCharSubmodule α η l N n).1 hn 1 h
  have hpow : ∀ i : ℕ, cartanShift α η l h ^ i • n = algebraMap k (CartanDiffOp α) (c ^ i) • n :=
    fun i => by
      induction i with
      | zero => rw [pow_zero, pow_zero, map_one]
      | succ i ih => rw [pow_succ, mul_smul, hN, ← mul_smul, ← Algebra.commutes, mul_smul, ih,
          ← mul_smul, ← map_mul, ← pow_succ']
  rw [one_smul, hpow] at hj
  have h1 := congrArg (algebraMap k (CartanDiffOp α) (c ^ j)⁻¹ • ·) hj
  rwa [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ (pow_ne_zero j hc), map_one, one_smul]
    at h1

/-- The functor `Γ_λ` kills a `D̃`-module on which some `η(h) - λ(h)` acts by a nonzero
scalar. -/
theorem genCharFunctor_obj_isZero_of_smul_eq_algebraMap (N : ModuleCat.{0} (CartanDiffOp α))
    (h : abstractCartan k L) (c : k) (hc : c ≠ 0)
    (hN : ∀ n : N, cartanShift α η l h • n = algebraMap k (CartanDiffOp α) c • n) :
    Limits.IsZero ((genCharFunctor α η l).obj N) := by
  have hbot := genCharSubmodule_eq_bot_of_smul_eq_algebraMap α η l N h c hc hN
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ?_
  change Subsingleton (genCharSubmodule α η l N)
  rw [hbot]
  infer_instance

omit [IsAlgClosed k] in
/-- `Loc(U(𝔤)) = D̃ ⊗_U U ≅ D̃`. -/
theorem cartanDiffOpLocalization_regular :
    Nonempty ((cartanDiffOpLocalization α).obj
        (ModuleCat.of _ (UniversalEnvelopingAlgebra k L)) ≅
      ModuleCat.of _ (CartanDiffOp α)) := by
  unfold cartanDiffOpLocalization
  exact HarishChandraCharacterSanity.tensorInduction_regular _

omit [IsAlgClosed k] in
/-- Characterisation: on generators `U(𝔤) → D̃` is `x ↦ x` (the image of `x` in `U° ⊂ D̃`). -/
theorem envelopingToCartanDiffOp_ι (x : L) :
    envelopingToCartanDiffOp α (UniversalEnvelopingAlgebra.ι k x) =
      RingQuot.mkAlgHom k _ (ActionEnveloping.ofLieHom α x) :=
  UniversalEnvelopingAlgebra.lift_ι_apply k _ x

omit [IsAlgClosed k] in
/-- Agreement: `L` is a left derived functor of `Loc = D̃ ⊗_U -` (Mathlib's
`IsLeftDerivedFunctor`), not a right derived one. -/
theorem cartanDiffOpLocalizationLeftDerived_isLeftDerived
    [HasDerivedCategory.{0} (ModuleCat.{0} (CartanDiffOp α))]
    [(cartanDiffOpLocalization α).mapMinusQ.HasLeftDerivedFunctor
      (CochainComplex.Minus.quasiIso (ModuleCat.{0} (UniversalEnvelopingAlgebra k L)))] :
    (cartanDiffOpLocalizationLeftDerived α).IsLeftDerivedFunctor
      ((cartanDiffOpLocalization α).mapMinusQ.totalLeftDerivedCounit
        (CochainComplex.Minus.quasiIso _).Q (CochainComplex.Minus.quasiIso _))
      (CochainComplex.Minus.quasiIso _) := by
  unfold cartanDiffOpLocalizationLeftDerived
  infer_instance

section RightDerived

/-- The single complex `N[0]` of an injective object has injective terms. -/
instance single_X_injective {C : Type*} [Category C] [Abelian C] (N : C) [Injective N] (n : ℤ) :
    Injective (((HomotopyCategory.Plus.singleFunctor C 0).obj N).obj.as.X n) := by
  by_cases hn : n = 0
  · subst hn
    exact Injective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).symm
      inferInstance
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N n hn).injective

/-- An additive functor applied termwise to `N[0]` is `F(N)[0]` in `K^+`. -/
def mapSingleIso {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    (F : C ⥤ D) [F.Additive] (N : C) :
    F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C 0).obj N) ≅
      (HomotopyCategory.Plus.singleFunctor D 0).obj (F.obj N) :=
  (HomotopyCategory.plus D).fullyFaithfulι.preimageIso
    ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app N))

variable [HasDerivedCategory.{0} (ModuleCat.{0} (CartanDiffOp α))]

/-- On an injective `N`, `RΓ_λ(N[0]) ≅ Γ_λ(N)[0]` (the unit of the right derived functor is
an isomorphism on complexes of injectives). -/
def genCharRightDerivedSingleIso (N : ModuleCat.{0} (CartanDiffOp α)) [Injective N] :
    (genCharRightDerived α η l).obj (DerivedCategory.Plus.Qh.obj
        ((HomotopyCategory.Plus.singleFunctor _ 0).obj N)) ≅
      DerivedCategory.Plus.Qh.obj
        ((HomotopyCategory.Plus.singleFunctor _ 0).obj ((genCharFunctor α η l).obj N)) :=
  (asIso ((genCharFunctor α η l).rightDerivedFunctorPlusUnit.app
    ((HomotopyCategory.Plus.singleFunctor _ 0).obj N))).symm ≪≫
      DerivedCategory.Plus.Qh.mapIso (mapSingleIso (genCharFunctor α η l) N)

/-- `RΓ_λ(N[0]) ≅ 0` for an injective `D̃`-module `N` on which some `η(h) - λ(h)` acts by
a nonzero scalar (as on a `D^μ`-module, `μ(h) ≠ λ(h)`). -/
theorem genCharRightDerived_obj_single_isZero (N : ModuleCat.{0} (CartanDiffOp α)) [Injective N]
    (h : abstractCartan k L) (c : k) (hc : c ≠ 0)
    (hN : ∀ n : N, cartanShift α η l h • n = algebraMap k (CartanDiffOp α) c • n) :
    Limits.IsZero ((genCharRightDerived α η l).obj (DerivedCategory.Plus.Qh.obj
      ((HomotopyCategory.Plus.singleFunctor _ 0).obj N))) :=
  Limits.IsZero.of_iso (DerivedCategory.Plus.Qh.map_isZero
    ((HomotopyCategory.Plus.singleFunctor _ 0).map_isZero
      (genCharFunctor_obj_isZero_of_smul_eq_algebraMap α η l N h c hc hN)))
    (genCharRightDerivedSingleIso α η l N)

/-- `RΓ_λ(N[0]) ≅ N[0]` for an injective `D̃`-module `N` on which every `η(h) - λ(h)` acts
by `0` (as on a `D^λ`-module). -/
theorem genCharRightDerived_obj_single_iso (N : ModuleCat.{0} (CartanDiffOp α)) [Injective N]
    (hN : ∀ (h : abstractCartan k L) (n : N), cartanShift α η l h • n = 0) :
    Nonempty ((genCharRightDerived α η l).obj (DerivedCategory.Plus.Qh.obj
        ((HomotopyCategory.Plus.singleFunctor _ 0).obj N)) ≅
      DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.singleFunctor _ 0).obj N)) :=
  ⟨genCharRightDerivedSingleIso α η l N ≪≫ DerivedCategory.Plus.Qh.mapIso
    ((HomotopyCategory.Plus.singleFunctor _ 0).mapIso
      (LinearEquiv.ofTop _ (genCharSubmodule_eq_top_of_smul_eq_zero α η l N hN)).toModuleIso)⟩

/-- Agreement: `RΓ_λ` is a right derived functor of `Γ_λ` on `D^+(D̃)` (Mathlib's
`IsRightDerivedFunctor`), not a left derived one. -/
theorem genCharRightDerived_isRightDerived :
    (genCharRightDerived α η l).IsRightDerivedFunctor
      (genCharFunctor α η l).rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso _) := by
  unfold genCharRightDerived
  infer_instance

end RightDerived

section FixedCharacter

variable {Z G : Type} [CommRing Z] [Algebra k Z] {Ad : G → L →ₗ⁅k⁆ L}
  (ι : Z →ₐ[k] UniversalEnvelopingAlgebra.harishChandraPart Ad) (ζ : Z →ₐ[k] k)
  (hζ : ∀ z ∈ RingHom.ker ζ, (RingQuot.mkAlgHom k _ : CartanDiffOp α →ₐ[k] CartanDiffOpAt α η l)
    (envelopingToCartanDiffOp α ((UniversalEnvelopingAlgebra.harishChandraPart Ad).val (ι z))) = 0)

/-- Characterisation: `U^λ → D^λ` is induced by `U(𝔤) → D̃ → D^λ`, `ξ ↦ ξ`. -/
theorem specializationToCartanDiffOpAt_mk (u : UniversalEnvelopingAlgebra k L) :
    specializationToCartanDiffOpAt α η l ι ζ hζ (RingQuot.mkAlgHom k _ u) =
      RingQuot.mkAlgHom k _ (envelopingToCartanDiffOp α u) :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ u

/-- Characterisation: in `Loc_λ(M) = D^λ ⊗_{U^λ} M` the tensor is balanced,
`1 ⊗ u m = φ(u) (1 ⊗ m)` for `φ : U^λ → D^λ`. -/
theorem fixedCharLocalization_balanced
    (M : ModuleCat.{0} (Algebra.Specialization
      ((UniversalEnvelopingAlgebra.harishChandraPart Ad).val.comp ι) ζ))
    (u : Algebra.Specialization ((UniversalEnvelopingAlgebra.harishChandraPart Ad).val.comp ι) ζ)
    (m : M) :
    (Submodule.Quotient.mk ((1 : CartanDiffOpAt α η l) ⊗ₜ[ℤ] (u • m)) :
      (fixedCharLocalization α η l ι ζ hζ).obj M) =
      specializationToCartanDiffOpAt α η l ι ζ hζ u •
        (Submodule.Quotient.mk ((1 : CartanDiffOpAt α η l) ⊗ₜ[ℤ] m) :
          (fixedCharLocalization α η l ι ζ hζ).obj M) := by
  rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine (Submodule.Quotient.eq _).2 ?_
  rw [← neg_sub]
  exact Submodule.neg_mem _ (Submodule.subset_span ⟨(u, m), rfl⟩)

/-- `Loc_λ(U^λ) = D^λ ⊗_{U^λ} U^λ ≅ D^λ`. -/
theorem fixedCharLocalization_regular :
    Nonempty ((fixedCharLocalization α η l ι ζ hζ).obj
        (ModuleCat.of _ (Algebra.Specialization
          ((UniversalEnvelopingAlgebra.harishChandraPart Ad).val.comp ι) ζ)) ≅
      ModuleCat.of _ (CartanDiffOpAt α η l)) := by
  unfold fixedCharLocalization
  exact HarishChandraCharacterSanity.tensorInduction_regular _

/-- Degenerate case: `Loc_λ(0) = 0`. -/
theorem fixedCharLocalization_isZero :
    Limits.IsZero ((fixedCharLocalization α η l ι ζ hζ).obj
        (ModuleCat.of (Algebra.Specialization
          ((UniversalEnvelopingAlgebra.harishChandraPart Ad).val.comp ι) ζ) PUnit)) := by
  unfold fixedCharLocalization
  exact HarishChandraCharacterSanity.tensorInduction_isZero _

/-- Agreement: `L_λ` is a left derived functor of `Loc_λ` on `D^-` (Mathlib's
`IsLeftDerivedFunctor`), not a right derived one. -/
theorem fixedCharLocalizationLeftDerived_isLeftDerived
    [((fixedCharLocalization α η l ι ζ hζ).mapMinus ⋙ (CochainComplex.Minus.quasiIso
      (ModuleCat.{0} (CartanDiffOpAt α η l))).Q).HasLeftDerivedFunctor
        (CochainComplex.Minus.quasiIso (ModuleCat.{0} (Algebra.Specialization
          ((UniversalEnvelopingAlgebra.harishChandraPart Ad).val.comp ι) ζ)))] :
    (fixedCharLocalizationLeftDerived α η l ι ζ hζ).IsLeftDerivedFunctor
      (((fixedCharLocalization α η l ι ζ hζ).mapMinus ⋙
        (CochainComplex.Minus.quasiIso _).Q).totalLeftDerivedCounit
          (CochainComplex.Minus.quasiIso _).Q (CochainComplex.Minus.quasiIso _))
      (CochainComplex.Minus.quasiIso _) := by
  unfold fixedCharLocalizationLeftDerived
  infer_instance

end FixedCharacter

end LieAlgebra
