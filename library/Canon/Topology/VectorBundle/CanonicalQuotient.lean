/-
The canonical bundle over the deleted total space of a complex vector bundle.
-/
import Canon.AlgebraicTopology.CharacteristicClass.Euler
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.VectorBundle.Basic

open Bundle Set Topology

noncomputable section

universe u

namespace Bundle

variable {B : Type u} (F : Type u) (E : B → Type u) [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℂ (E b)]

/-- The fibre of the canonical bundle over a nonzero vector `v` of the fibre `E b`: the quotient
`E b ⧸ ℂ v` of the fibre through `v` by the complex line spanned by `v`. -/
def canonicalQuotient.Fiber (v : nonzeroVectors F E) : Type _ :=
  E v.1.proj ⧸ (ℂ ∙ v.1.snd)

namespace canonicalQuotient

instance Fiber.addCommGroup (v : nonzeroVectors F E) : AddCommGroup (Fiber F E v) :=
  inferInstanceAs (AddCommGroup (E v.1.proj ⧸ (ℂ ∙ v.1.snd)))

instance Fiber.module (v : nonzeroVectors F E) : Module ℂ (Fiber F E v) :=
  inferInstanceAs (Module ℂ (E v.1.proj ⧸ (ℂ ∙ v.1.snd)))

/-- The fibre of the canonical bundle has the quotient topology. -/
instance Fiber.topologicalSpace [∀ b, TopologicalSpace (E b)] (v : nonzeroVectors F E) :
    TopologicalSpace (Fiber F E v) :=
  inferInstanceAs (TopologicalSpace (E v.1.proj ⧸ (ℂ ∙ v.1.snd)))

variable {F E} in
/-- The quotient map of the fibre through `v` onto the fibre of the canonical bundle over `v`:
it sends `u` to its class modulo the line `ℂ v`. -/
def mkQ (v : nonzeroVectors F E) : E v.1.proj →ₗ[ℂ] Fiber F E v :=
  (ℂ ∙ v.1.snd).mkQ

variable {F E} in
theorem mkQ_surjective (v : nonzeroVectors F E) : Function.Surjective (mkQ v) :=
  Submodule.mkQ_surjective _

variable {F E} in
theorem mkQ_eq_zero_iff (v : nonzeroVectors F E) (u : E v.1.proj) :
    mkQ v u = 0 ↔ u ∈ ℂ ∙ v.1.snd :=
  Submodule.Quotient.mk_eq_zero _

section Model

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The model fibre of the canonical bundle: `ℂ^(n - 1)` for a bundle with model fibre `F` of
dimension `n`. -/
abbrev ModelFiber : Type := EuclideanSpace ℂ (Fin (Module.finrank ℂ F - 1))

variable {F}

/-- The coordinate of a vector `u` of `F` transverse to `w`, read in a splitting
`Ψ : F ≃ ℂ × ℂ^(n - 1)`: the vector `(Ψ w).1 • (Ψ u).2 - (Ψ u).1 • (Ψ w).2`. It is linear in `u`
and vanishes at `u = w`. -/
def coord (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) (w : F) : F →L[ℂ] ModelFiber F :=
  (Ψ w).1 • (ContinuousLinearMap.snd ℂ ℂ (ModelFiber F)).comp (Ψ : F →L[ℂ] ℂ × ModelFiber F) -
    ((ContinuousLinearMap.fst ℂ ℂ (ModelFiber F)).comp
      (Ψ : F →L[ℂ] ℂ × ModelFiber F)).smulRight (Ψ w).2

theorem coord_apply (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) (w u : F) :
    coord Ψ w u = (Ψ w).1 • (Ψ u).2 - (Ψ u).1 • (Ψ w).2 :=
  rfl

theorem coord_self (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) (w : F) : coord Ψ w w = 0 := by
  rw [coord_apply, sub_self]

theorem continuous_coord (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) : Continuous (coord Ψ) := by
  unfold coord
  refine Continuous.sub ?_ ?_
  · exact (continuous_fst.comp Ψ.continuous).smul continuous_const
  · exact (ContinuousLinearMap.smulRightL ℂ F (ModelFiber F)
      ((ContinuousLinearMap.fst ℂ ℂ (ModelFiber F)).comp
        (Ψ : F →L[ℂ] ℂ × ModelFiber F))).continuous.comp (continuous_snd.comp Ψ.continuous)

/-- The vector of `F` with transverse coordinate `y` with respect to `w`, in the splitting
`Ψ`. -/
def lift (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) (w : F) (y : ModelFiber F) : F :=
  Ψ.symm (0, ((Ψ w).1)⁻¹ • y)

theorem coord_lift (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) {w : F} (h : (Ψ w).1 ≠ 0)
    (y : ModelFiber F) : coord Ψ w (lift Ψ w y) = y := by
  rw [coord_apply, lift, Ψ.apply_symm_apply, zero_smul, sub_zero, smul_smul,
    mul_inv_cancel₀ h, one_smul]

theorem lift_coord (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) {w : F} (h : (Ψ w).1 ≠ 0) (u : F) :
    lift Ψ w (coord Ψ w u) = u - ((Ψ u).1 / (Ψ w).1) • w := by
  apply Ψ.injective
  rw [lift, Ψ.apply_symm_apply, map_sub, map_smul, coord_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    rw [div_mul_cancel₀ _ h, sub_self]
  · simp only [Prod.snd_sub, Prod.smul_snd]
    rw [smul_sub, smul_smul, inv_mul_cancel₀ h, one_smul, smul_smul, div_eq_inv_mul]

theorem continuous_lift (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) (w : F) : Continuous (lift Ψ w) :=
  Ψ.symm.continuous.comp (continuous_const.prodMk (continuous_const_smul _))

end Model

section Chart

variable {F E} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B]
  [TopologicalSpace (TotalSpace F E)]

/-- The coordinates in `F`, in the trivialization `e`, of a nonzero vector `v` (zero when `v`
does not lie over the base set of `e`). -/
def chartVec (e : Trivialization F (π F E)) [e.IsLinear ℂ] (v : nonzeroVectors F E) : F :=
  e.linearMapAt ℂ v.1.proj v.1.snd

/-- The set of nonzero vectors over which a trivialization `e` of the bundle and a splitting
`Ψ` of the model fibre give a chart of the canonical bundle: the `v` over the base set of `e`
whose coordinates have nonzero first component in `Ψ`. -/
def chartBase (e : Trivialization F (π F E)) [e.IsLinear ℂ] (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) :
    Set (nonzeroVectors F E) :=
  {v | v.1.proj ∈ e.baseSet ∧ (Ψ (chartVec e v)).1 ≠ 0}

/-- The chart of the canonical bundle given by a trivialization `e` and a splitting `Ψ`: the
class of `u` over `v` goes to the transverse coordinate of `e u` with respect to `e v`. -/
def chartFun (e : Trivialization F (π F E)) [e.IsLinear ℂ] (Ψ : F ≃L[ℂ] ℂ × ModelFiber F)
    (p : TotalSpace (ModelFiber F) (Fiber F E)) :
    nonzeroVectors F E × ModelFiber F :=
  (p.proj, (ℂ ∙ p.proj.1.snd).liftQ
    ((coord Ψ (chartVec e p.proj) : F →ₗ[ℂ] ModelFiber F) ∘ₗ e.linearMapAt ℂ p.proj.1.proj)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (coord_self Ψ _)) p.snd)

/-- The inverse of the chart `chartFun e Ψ`. -/
def chartInv (e : Trivialization F (π F E)) [e.IsLinear ℂ] (Ψ : F ≃L[ℂ] ℂ × ModelFiber F)
    (q : nonzeroVectors F E × ModelFiber F) :
    TotalSpace (ModelFiber F) (Fiber F E) :=
  ⟨q.1, mkQ q.1 (e.symmₗ ℂ q.1.1.proj (lift Ψ (chartVec e q.1) q.2))⟩

theorem chartVec_eq (e : Trivialization F (π F E)) [e.IsLinear ℂ] {v : nonzeroVectors F E}
    (hv : v.1.proj ∈ e.baseSet) : chartVec e v = (e v.1).2 := by
  rw [chartVec, e.coe_linearMapAt_of_mem hv]

theorem isOpen_chartBase (e : Trivialization F (π F E)) [e.IsLinear ℂ]
    (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) : IsOpen (chartBase e Ψ) := by
  have h : chartBase e Ψ =
      Subtype.val ⁻¹' (e.source ∩ e ⁻¹' ((fun q : B × F => (Ψ q.2).1) ⁻¹' {0}ᶜ)) := by
    ext v
    simp only [chartBase, mem_ofPred_eq, mem_preimage, mem_inter_iff, e.mem_source,
      mem_compl_iff, mem_singleton_iff]
    exact and_congr_right fun hv => by rw [chartVec_eq e hv]
  rw [h]
  exact (e.continuousOn.isOpen_inter_preimage e.open_source
    (isOpen_compl_singleton.preimage
      (continuous_fst.comp (Ψ.continuous.comp continuous_snd)))).preimage continuous_subtype_val

theorem chartFun_mk (e : Trivialization F (π F E)) [e.IsLinear ℂ]
    (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) (v : nonzeroVectors F E) (u : E v.1.proj) :
    chartFun e Ψ ⟨v, mkQ v u⟩ =
      (v, coord Ψ (chartVec e v) (e.linearMapAt ℂ v.1.proj u)) :=
  rfl

theorem chartInv_chartFun (e : Trivialization F (π F E)) [e.IsLinear ℂ]
    (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) {p : TotalSpace (ModelFiber F) (Fiber F E)}
    (hp : p.proj ∈ chartBase e Ψ) : chartInv e Ψ (chartFun e Ψ p) = p := by
  obtain ⟨v, q⟩ := p
  obtain ⟨u, rfl⟩ := mkQ_surjective v q
  rw [chartFun_mk, chartInv]
  refine congrArg (TotalSpace.mk v) ?_
  rw [lift_coord Ψ hp.2, map_sub, map_smul, e.symmₗ_linearMapAt hp.1, chartVec,
    e.symmₗ_linearMapAt hp.1, map_sub, sub_eq_self, mkQ_eq_zero_iff]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem chartFun_chartInv (e : Trivialization F (π F E)) [e.IsLinear ℂ]
    (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) {q : nonzeroVectors F E × ModelFiber F}
    (hq : q.1 ∈ chartBase e Ψ) : chartFun e Ψ (chartInv e Ψ q) = q := by
  obtain ⟨v, y⟩ := q
  rw [chartInv, chartFun_mk, e.linearMapAt_symmₗ hq.1, coord_lift Ψ hq.2]

/-- The chart of the canonical bundle given by a trivialization `e` of the bundle and a
splitting `Ψ` of its model fibre, as a pretrivialization over `chartBase e Ψ`. -/
def pretrivialization (e : Trivialization F (π F E)) [e.IsLinear ℂ]
    (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) :
    Pretrivialization (ModelFiber F) (π (ModelFiber F) (Fiber F E)) where
  toFun := chartFun e Ψ
  invFun := chartInv e Ψ
  source := TotalSpace.proj ⁻¹' chartBase e Ψ
  target := chartBase e Ψ ×ˢ univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' _ hq := hq.1
  left_inv' _ hp := chartInv_chartFun e Ψ hp
  right_inv' _ hq := chartFun_chartInv e Ψ hq.1
  open_target := (isOpen_chartBase e Ψ).prod isOpen_univ
  baseSet := chartBase e Ψ
  open_baseSet := isOpen_chartBase e Ψ
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem pretrivialization_isLinear (e : Trivialization F (π F E)) [e.IsLinear ℂ]
    (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) : (pretrivialization e Ψ).IsLinear ℂ where
  linear v _ := LinearMap.isLinear ((ℂ ∙ v.1.snd).liftQ
    ((coord Ψ (chartVec e v) : F →ₗ[ℂ] ModelFiber F) ∘ₗ e.linearMapAt ℂ v.1.proj)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (coord_self Ψ _)))

theorem pretrivialization_symm (e : Trivialization F (π F E)) [e.IsLinear ℂ]
    (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) {v : nonzeroVectors F E} (hv : v ∈ chartBase e Ψ)
    (y : ModelFiber F) :
    (pretrivialization e Ψ).symm v y =
      mkQ v (e.symmₗ ℂ v.1.proj (lift Ψ (chartVec e v) y)) := by
  rw [Pretrivialization.symm_apply _ hv]
  rfl

/-- The change of coordinates of the canonical bundle from the chart of `(e, Ψ)` to the chart
of `(e', Ψ')`, at the nonzero vector `v`. -/
def coordChange (e e' : Trivialization F (π F E)) [e.IsLinear ℂ] [e'.IsLinear ℂ]
    (Ψ Ψ' : F ≃L[ℂ] ℂ × ModelFiber F) (v : nonzeroVectors F E) :
    ModelFiber F →L[ℂ] ModelFiber F :=
  ((Ψ (chartVec e v)).1)⁻¹ • (coord Ψ' (chartVec e' v)).comp
    (((e.coordChangeL ℂ e' v.1.proj : F ≃L[ℂ] F) : F →L[ℂ] F).comp
      ((Ψ.symm : ℂ × ModelFiber F →L[ℂ] F).comp (ContinuousLinearMap.inr ℂ ℂ (ModelFiber F))))

theorem coordChange_apply (e e' : Trivialization F (π F E)) [e.IsLinear ℂ] [e'.IsLinear ℂ]
    (Ψ Ψ' : F ≃L[ℂ] ℂ × ModelFiber F) {v : nonzeroVectors F E}
    (hv : v ∈ chartBase e Ψ ∩ chartBase e' Ψ') (y : ModelFiber F) :
    coordChange e e' Ψ Ψ' v y =
      (pretrivialization e' Ψ' ⟨v, (pretrivialization e Ψ).symm v y⟩).2 := by
  rw [pretrivialization_symm e Ψ hv.1]
  change _ = (chartFun e' Ψ' ⟨v, _⟩).2
  have h : e'.linearMapAt ℂ v.1.proj (e.symmₗ ℂ v.1.proj (lift Ψ (chartVec e v) y)) =
      e.coordChangeL ℂ e' v.1.proj (lift Ψ (chartVec e v) y) := by
    rw [e.coordChangeL_apply e' ⟨hv.1.1, hv.2.1⟩, e'.coe_linearMapAt_of_mem hv.2.1,
      e.coe_symmₗ hv.1.1]
  rw [chartFun_mk, h, lift]
  simp only [coordChange, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.inr_apply]
  rw [← map_smul, ← map_smul, ← map_smul, Prod.smul_mk, smul_zero]

theorem continuousOn_chartVec (e : Trivialization F (π F E)) [e.IsLinear ℂ] :
    ContinuousOn (chartVec e) {v : nonzeroVectors F E | v.1.proj ∈ e.baseSet} := by
  have h : ContinuousOn (fun v : nonzeroVectors F E => (e v.1).2)
      {v : nonzeroVectors F E | v.1.proj ∈ e.baseSet} :=
    continuous_snd.comp_continuousOn (e.continuousOn.comp continuous_subtype_val.continuousOn
      fun v hv => e.mem_source.2 hv)
  exact h.congr fun v hv => chartVec_eq e hv

theorem continuousOn_coordChange [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [VectorBundle ℂ F E] (e e' : Trivialization F (π F E)) [MemTrivializationAtlas e]
    [MemTrivializationAtlas e'] (Ψ Ψ' : F ≃L[ℂ] ℂ × ModelFiber F) :
    ContinuousOn (coordChange e e' Ψ Ψ') (chartBase e Ψ ∩ chartBase e' Ψ') := by
  unfold coordChange
  have h₁ : ContinuousOn (fun v : nonzeroVectors F E => ((Ψ (chartVec e v)).1)⁻¹)
      (chartBase e Ψ ∩ chartBase e' Ψ') :=
    ((continuous_fst.comp Ψ.continuous).comp_continuousOn
      ((continuousOn_chartVec e).mono fun v hv => hv.1.1)).inv₀ fun v hv => hv.1.2
  have h₂ : ContinuousOn (fun v : nonzeroVectors F E => coord Ψ' (chartVec e' v))
      (chartBase e Ψ ∩ chartBase e' Ψ') :=
    (continuous_coord Ψ').comp_continuousOn
      ((continuousOn_chartVec e').mono fun v hv => hv.2.1)
  have h₃ : ContinuousOn
      (fun v : nonzeroVectors F E => ((e.coordChangeL ℂ e' v.1.proj : F ≃L[ℂ] F) : F →L[ℂ] F))
      (chartBase e Ψ ∩ chartBase e' Ψ') :=
    (_root_.continuousOn_coordChange ℂ e e').comp
      ((FiberBundle.continuous_proj F E).comp continuous_subtype_val).continuousOn
      fun v hv => ⟨hv.1.1, hv.2.1⟩
  exact h₁.smul (h₂.clm_comp (h₃.clm_comp continuousOn_const))

theorem exists_splitting [FiniteDimensional ℂ F] {w : F} (hw : w ≠ 0) :
    ∃ Ψ : F ≃L[ℂ] ℂ × ModelFiber F, (Ψ w).1 ≠ 0 := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (ℂ ∙ w)
  have hdim : Module.finrank ℂ W = Module.finrank ℂ (ModelFiber F) := by
    have h := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_singleton hw] at h
    rw [finrank_euclideanSpace_fin]
    omega
  let Ψ₀ : F ≃ₗ[ℂ] ℂ × ModelFiber F :=
    (Submodule.prodEquivOfIsCompl _ _ hW).symm.trans
      ((LinearEquiv.toSpanNonzeroSingleton ℂ F w hw).symm.prodCongr
        (LinearEquiv.ofFinrankEq _ _ hdim))
  refine ⟨Ψ₀.toContinuousLinearEquiv, ?_⟩
  have h1 : (Ψ₀ w).1 = 1 := by
    have hw' : (Submodule.prodEquivOfIsCompl _ _ hW).symm w =
        ((⟨w, Submodule.mem_span_singleton_self w⟩ : ↥(ℂ ∙ w)), 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hW
        (⟨w, Submodule.mem_span_singleton_self w⟩ : ↥(ℂ ∙ w))
    simp only [Ψ₀, LinearEquiv.trans_apply, hw', LinearEquiv.prodCongr_apply]
    exact LinearEquiv.coord_self ℂ F w hw
  change (Ψ₀ w).1 ≠ 0
  rw [h1]
  exact one_ne_zero

theorem chartVec_ne_zero (e : Trivialization F (π F E)) [e.IsLinear ℂ]
    {v : nonzeroVectors F E} (hv : v.1.proj ∈ e.baseSet) : chartVec e v ≠ 0 := by
  intro h
  apply v.2
  have h2 := e.symmₗ_linearMapAt (R := ℂ) hv v.1.snd
  rw [show e.linearMapAt ℂ v.1.proj v.1.snd = 0 from h, map_zero] at h2
  exact h2.symm

theorem isInducing_pretrivialization_mk [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    (e : Trivialization F (π F E)) [e.IsLinear ℂ] (Ψ : F ≃L[ℂ] ℂ × ModelFiber F)
    {v : nonzeroVectors F E} (hv : v ∈ chartBase e Ψ) :
    IsInducing (pretrivialization e Ψ ∘ TotalSpace.mk v) := by
  let f : Fiber F E v → ModelFiber F := (ℂ ∙ v.1.snd).liftQ
    ((coord Ψ (chartVec e v) : F →ₗ[ℂ] ModelFiber F) ∘ₗ e.linearMapAt ℂ v.1.proj)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (coord_self Ψ _))
  let g : ModelFiber F → Fiber F E v := fun y =>
    mkQ v (e.symmL ℂ v.1.proj (lift Ψ (chartVec e v) y))
  have hf : Continuous f := by
    refine (Submodule.isQuotientMap_mkQ _).continuous_iff.2 ?_
    exact (coord Ψ (chartVec e v)).continuous.comp (e.continuousLinearMapAt ℂ v.1.proj).continuous
  have hg : Continuous g :=
    (Submodule.continuous_mkQ _).comp
      ((e.symmL ℂ v.1.proj).continuous.comp (continuous_lift Ψ _))
  have hgf : Function.LeftInverse g f := by
    intro q
    exact TotalSpace.mk_inj.1 (chartInv_chartFun e Ψ (p := ⟨v, q⟩) hv)
  exact isInducing_const_prod.2 (hgf.isEmbedding hg hf).isInducing

end Chart

end canonicalQuotient

open canonicalQuotient

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [TopologicalSpace B]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℂ F E]

/-- The canonical bundle `ω₀` over the deleted total space `E₀(ω)` of a complex vector bundle
`ω` with fibres `E b` and finite-dimensional model fibre `F`: the complex vector bundle whose
fibre over a nonzero vector `v` of `E b` is the quotient `E b ⧸ ℂ v`, of dimension `dim F - 1`.
It is given as a vector prebundle with model fibre `ℂ^(dim F - 1)`: a trivialization `e` of `ω`
and a splitting `Ψ : F ≃ ℂ × ℂ^(dim F - 1)` give a chart over the open set of the `v` with
`(Ψ (e v)).1 ≠ 0`, which sends the class of `u` to
`(Ψ (e v)).1 • (Ψ (e u)).2 - (Ψ (e u)).1 • (Ψ (e v)).2`. The instances
`canonicalQuotient.topologicalSpace`, `canonicalQuotient.fiberBundle` and
`canonicalQuotient.vectorBundle` make the family `canonicalQuotient.Fiber F E` of the quotients
a vector bundle.

See more: standard textbooks
Convention: the fibre over `v` is taken as the quotient by the line `ℂ v` (the second description of the page); for a Hermitian metric the orthogonal complement of `v` maps isomorphically onto it. -/
def canonicalQuotient : VectorPrebundle ℂ (ModelFiber F) (Fiber F E) where
  pretrivializationAtlas := {P | ∃ (e : Trivialization F (π F E)) (_ : MemTrivializationAtlas e)
    (Ψ : F ≃L[ℂ] ℂ × ModelFiber F), P = pretrivialization e Ψ}
  pretrivialization_linear' := by
    rintro _ ⟨e, he, Ψ, rfl⟩
    exact pretrivialization_isLinear e Ψ
  pretrivializationAt v := pretrivialization (trivializationAt F E v.1.proj)
    (exists_splitting (chartVec_ne_zero (trivializationAt F E v.1.proj)
      (mem_baseSet_trivializationAt F E v.1.proj))).choose
  mem_base_pretrivializationAt v := ⟨mem_baseSet_trivializationAt F E v.1.proj,
    (exists_splitting (chartVec_ne_zero (trivializationAt F E v.1.proj)
      (mem_baseSet_trivializationAt F E v.1.proj))).choose_spec⟩
  pretrivialization_mem_atlas v := ⟨trivializationAt F E v.1.proj, inferInstance, _, rfl⟩
  exists_coordChange := by
    rintro _ ⟨e, he, Ψ, rfl⟩ _ ⟨e', he', Ψ', rfl⟩
    exact ⟨coordChange e e' Ψ Ψ', continuousOn_coordChange e e' Ψ Ψ',
      fun v hv y => coordChange_apply e e' Ψ Ψ' hv y⟩
  totalSpaceMk_isInducing v := isInducing_pretrivialization_mk _ _
    ⟨mem_baseSet_trivializationAt F E v.1.proj,
      (exists_splitting (chartVec_ne_zero (trivializationAt F E v.1.proj)
        (mem_baseSet_trivializationAt F E v.1.proj))).choose_spec⟩

/-- The topology of the total space of the canonical bundle. -/
instance canonicalQuotient.topologicalSpace :
    TopologicalSpace (TotalSpace (ModelFiber F) (Fiber F E)) :=
  (canonicalQuotient F E).totalSpaceTopology

/-- The canonical bundle is a fibre bundle over the deleted total space. -/
instance canonicalQuotient.fiberBundle : FiberBundle (ModelFiber F) (Fiber F E) :=
  (canonicalQuotient F E).toFiberBundle

/-- The canonical bundle is a complex vector bundle over the deleted total space. -/
instance canonicalQuotient.vectorBundle : VectorBundle ℂ (ModelFiber F) (Fiber F E) :=
  (canonicalQuotient F E).toVectorBundle

end Bundle
