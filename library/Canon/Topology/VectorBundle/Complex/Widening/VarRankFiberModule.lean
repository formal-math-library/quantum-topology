import Canon.Topology.VectorBundle.Complex
import Mathlib.Analysis.InnerProductSpace.PiL2

open Bundle Complex

namespace FiberModuleWidening

/-- The family of fibres over `Bool` with `E false = ℂ⁰` and `E true = ℂ¹`. -/
abbrev steps (b : Bool) : Type := EuclideanSpace ℂ (Fin (cond b 1 0))

/-- The disjoint-union topology on the total space of `steps` (the topology of `Σ b, E b`). -/
noncomputable instance topologicalSpaceSteps : TopologicalSpace (TotalSpace ℂ steps) :=
  TopologicalSpace.induced (fun x => (⟨x.proj, x.snd⟩ : Σ b, steps b)) inferInstance

/-- The fibre of `steps` over `false` is a point. -/
instance subsingleton_steps_false : Subsingleton (steps false) :=
  show Subsingleton (EuclideanSpace ℂ (Fin 0)) from inferInstance

/-- The unit vector of `ℂ¹`, a nonzero vector of the fibre of `steps` over `true`. -/
noncomputable abbrev unitTrue : steps true :=
  (EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : EuclideanSpace ℂ (Fin 1))

/-- `unitTrue` is not zero. -/
theorem unitTrue_ne_zero : unitTrue ≠ 0 :=
  show (EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : EuclideanSpace ℂ (Fin 1)) ≠ 0 by simp

/-- Multiplication by `i` in each fibre of `steps`: a complex structure on a family of fibres that
is no vector bundle of constant rank. -/
noncomputable def stepJ : ComplexStructure ℂ steps where
  toFun b := (LinearMap.lsmul ℂ (steps b) I).restrictScalars ℝ
  toFun_toFun b v := by simp [smul_smul]
  continuous_totalSpace := by
    refine (continuous_induced_rng (g := fun x : TotalSpace ℂ steps =>
        TotalSpace.mk' ℂ x.proj ((LinearMap.lsmul ℂ (steps x.proj) I).restrictScalars ℝ x.snd))
      (f := fun x : TotalSpace ℂ steps => (⟨x.proj, x.snd⟩ : Σ b, steps b))).2 ?_
    have h : Continuous (Sigma.map (id : Bool → Bool) fun b (v : steps b) => (I : ℂ) • v) :=
      Continuous.sigma_map fun b =>
        (continuous_const_smul (I : ℂ) : Continuous fun v : steps b => (I : ℂ) • v)
    exact h.comp (continuous_induced_dom (t := inferInstance)
      (f := fun x : TotalSpace ℂ steps => (⟨x.proj, x.snd⟩ : Σ b, steps b)))

/-- Fact (1): the declaration evaluated at `stepJ`: the complex multiplication that
`stepJ.fiberModule b` induces on the fibre over `b` is the given one of `ℂ⁰`, `ℂ¹`. -/
theorem stepJ_fiberModule_smul (b : Bool) (z : ℂ) (v : steps b) :
    (stepJ.fiberModule b).toDistribMulAction.toDistribSMul.toSMul.smul z v = z • v := by
  have hJ : stepJ.toFun b * stepJ.toFun b = -1 :=
    LinearMap.ext fun w => by simpa using stepJ.toFun_toFun b w
  show Complex.liftAux (stepJ.toFun b) hJ z v = z • v
  rw [Complex.liftAux_apply]
  conv_rhs => rw [← Complex.re_add_im z]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  simp [stepJ]

/-- With the induced complex multiplication, `i` carries the unit vector of the fibre over `true` to
a nonzero vector:
the induced complex vector space over `true` is not the zero space. -/
theorem stepJ_fiberModule_I_smul_ne_zero :
    (stepJ.fiberModule true).toDistribMulAction.toDistribSMul.toSMul.smul I unitTrue ≠ 0 := by
  rw [stepJ_fiberModule_smul, smul_ne_zero_iff]
  exact ⟨I_ne_zero, unitTrue_ne_zero⟩

/-- Fact (2): the assumption of one rank `2n` fails at `steps`: for every model fibre `F` and every
topology on the total space, `steps` is no fibre bundle, hence no real vector bundle, and the
fibres of `stepJ.fiberModule` form no complex `n`-plane bundle; a locally constant rank is not
refuted. -/
theorem isEmpty_fiberBundle (F : Type*) [TopologicalSpace F]
    [TopologicalSpace (TotalSpace F steps)] :
    IsEmpty (FiberBundle F steps) := by
  refine ⟨fun h => ?_⟩
  have h0 := FiberBundle.mem_baseSet_trivializationAt F steps false
  have h1 := FiberBundle.mem_baseSet_trivializationAt F steps true
  have hF : ∀ y z : F, y = z := by
    intro y z
    have hy := (trivializationAt F steps false).apply_mk_symm h0 y
    have hz := (trivializationAt F steps false).apply_mk_symm h0 z
    have hyz : (trivializationAt F steps false).symm false y =
        (trivializationAt F steps false).symm false z := Subsingleton.elim _ _
    rw [hyz, hz] at hy
    exact (Prod.ext_iff.1 hy).2.symm
  apply unitTrue_ne_zero
  rw [← (trivializationAt F steps true).symm_apply_apply_mk h1 unitTrue,
    ← (trivializationAt F steps true).symm_apply_apply_mk h1 (0 : steps true),
    hF ((trivializationAt F steps true) ⟨true, unitTrue⟩).2
      ((trivializationAt F steps true) ⟨true, (0 : steps true)⟩).2]

/-- One instance of the printed case (`n = 1`): on the trivial real plane bundle `ℝ × ℂ`,
the complex structure `J = i·` induces the given complex multiplication of `ℂ`, and `ℝ × ℂ` with
the given multiplication of `ℂ` (Mathlib's instance, in which `J` does not occur) is a complex
vector bundle; by the first conjunct the induced multiplication agrees with the given one. -/
theorem printed_case :
    ∃ J : ComplexStructure ℂ (Bundle.Trivial ℝ ℂ),
      (∀ b (z v : ℂ), (J.fiberModule b).toDistribMulAction.toDistribSMul.toSMul.smul z v =
        z * v) ∧ Nonempty (VectorBundle ℂ ℂ (Bundle.Trivial ℝ ℂ)) := by
  have hR : Continuous (LinearMap.mulLeft ℝ I : ℂ → ℂ) :=
    LinearMap.continuous_of_finiteDimensional _
  have hP : Continuous fun p : ℝ × ℂ => (p.1, LinearMap.mulLeft ℝ I p.2) :=
    continuous_fst.prodMk (hR.comp continuous_snd)
  let J : ComplexStructure ℂ (Bundle.Trivial ℝ ℂ) :=
    ⟨fun _ => LinearMap.mulLeft ℝ I, fun b v => by simp [← mul_assoc],
      (Trivial.homeomorphProd ℝ ℂ).isInducing.continuous_iff.2
        ((hP.comp (Trivial.homeomorphProd ℝ ℂ).continuous).congr fun _ => rfl)⟩
  refine ⟨J, fun b z v => ?_, ⟨inferInstance⟩⟩
  have hJ : J.toFun b * J.toFun b = -1 :=
    LinearMap.ext fun w => by simpa using J.toFun_toFun b w
  show Complex.liftAux (J.toFun b) hJ z v = z * v
  rw [Complex.liftAux_apply]
  simp [J]
  conv_rhs => rw [← Complex.re_add_im z]
  ring

end FiberModuleWidening
