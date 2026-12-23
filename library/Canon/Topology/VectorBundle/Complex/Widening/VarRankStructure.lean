import Canon.Topology.VectorBundle.Complex
import Mathlib.Analysis.InnerProductSpace.PiL2

open Bundle Complex

namespace ComplexStructureWidening

/-- The family of fibres over `Bool` with `E false = ℂ⁰` and `E true = ℂ¹`: the fibre dimension
jumps, so no rank is constant. -/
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

/-- Fact (1): the declaration holds of `steps`: `stepJ` is a complex structure there, with
`J v = i v`, and it is not the zero map (`J` of the unit vector of `ℂ¹` is `i ≠ 0`). -/
theorem stepJ_apply_and_ne_zero :
    (∀ b (v : steps b), stepJ.toFun b v = (I : ℂ) • v) ∧
      stepJ.toFun true unitTrue ≠ 0 := by
  refine ⟨fun _ _ => rfl, ?_⟩
  show (I : ℂ) • unitTrue ≠ 0
  rw [smul_ne_zero_iff]
  exact ⟨I_ne_zero, unitTrue_ne_zero⟩

/-- The fibres of `steps` are a point over `false` and not over `true`. -/
theorem subsingleton_false_nontrivial_true :
    Subsingleton (steps false) ∧ Nontrivial (steps true) :=
  ⟨inferInstance, ⟨unitTrue, 0, unitTrue_ne_zero⟩⟩

/-- Fact (2): the source's assumption fails at `steps`: for every model fibre `F` and every
topology on the total space, `steps` is no fibre bundle, hence no real `2n`-plane bundle. -/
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

/-- The printed case given back: on the trivial real plane bundle `ℝ × ℂ = ℝ × ℝ²`, a real
vector bundle of rank `2`, a complex structure exists (multiplication by `i`). -/
theorem printed_case :
    Nonempty (ComplexStructure ℂ (Bundle.Trivial ℝ ℂ)) ∧
      Nonempty (VectorBundle ℝ ℂ (Bundle.Trivial ℝ ℂ)) := by
  refine ⟨⟨⟨fun _ => LinearMap.mulLeft ℝ I, fun b v => by simp [← mul_assoc], ?_⟩⟩,
    ⟨inferInstance⟩⟩
  have hR : Continuous (LinearMap.mulLeft ℝ I : ℂ → ℂ) :=
    LinearMap.continuous_of_finiteDimensional _
  have hP : Continuous fun p : ℝ × ℂ => (p.1, LinearMap.mulLeft ℝ I p.2) :=
    continuous_fst.prodMk (hR.comp continuous_snd)
  exact (Trivial.homeomorphProd ℝ ℂ).isInducing.continuous_iff.2
    ((hP.comp (Trivial.homeomorphProd ℝ ℂ).continuous).congr fun _ => rfl)

end ComplexStructureWidening
