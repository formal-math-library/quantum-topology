/-
Tests for the highest weight generator of the module of a dominant weight.
-/
import Canon.Published3.QuantumGroup.DominantGenerator
import Canon.Lemmas.QuantumGroup.HighestWeight.Integrable
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.QuantumGroup.WeylModule

/-!
# Tests for `Canon.Published3.QuantumGroup.DominantGenerator`

The generator is a highest weight vector of weight `λ`, it generates the module, and it is not
zero, for every `q`.  It is the image of `v_λ` for quantum `𝔰𝔩₂` at `q = 2`.
-/

namespace Published3.QuantumGroup.DominantGeneratorSanity

open _root_.QuantumGroup Sl2Weyl

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)
variable (wt : Λ →+ ℤ) (hwt : R.IsDominant wt)

/-- The generator is killed by the `E_i`. -/
theorem E_smul_dominantGenerator (i : I) : Uq.E k q R i • dominantGenerator q R wt hwt = 0 :=
  DominantModule.E_smul_vac q R wt hwt i

/-- The generator has the weight `λ`. -/
theorem K_smul_dominantGenerator (μ : Λ) : Uq.K k q R μ • dominantGenerator q R wt hwt =
    ((q ^ wt μ : kˣ) : k) • dominantGenerator q R wt hwt :=
  DominantModule.K_smul_vac q R wt hwt μ

/-- The power `F_i ^ (n + 1)` kills the generator, for `n = ⟨λ, α_i^∨⟩`. -/
theorem F_pow_smul_dominantGenerator {i : I} {n : ℕ} (hn : wt (R.root i) = (C.d i : ℤ) * n) :
    Uq.F k q R i ^ (n + 1) • dominantGenerator q R wt hwt = 0 :=
  DominantModule.F_pow_smul_vac hn

/-- The generator generates the module. -/
theorem span_dominantGenerator :
    Submodule.span (Uq k q R) {dominantGenerator q R wt hwt} = ⊤ :=
  DominantModule.span_vac q R wt hwt

/-- The generator is not zero, for every `q`. -/
theorem dominantGenerator_ne_zero : dominantGenerator q R wt hwt ≠ 0 := by
  intro h
  have h₁ : vermaVac q R wt ∈ singularSubmodule q R wt hwt := by
    rw [← DominantModule.ker_mk]
    exact h
  refine VermaModuleB.vermaVac_notMem_maximalSubmodule q R wt
    ((Submodule.span_le.2 ?_ : singularSubmodule q R wt hwt ≤ _) h₁)
  rintro _ ⟨i, rfl⟩
  obtain ⟨n, hn⟩ := hwt i
  rw [singularVector_eq hn]
  exact F_pow_smul_vermaVac_mem_maximalSubmodule hn

end General

/-- For quantum `𝔰𝔩₂` over `ℚ` at `q = 2` and the weight `ϖ`, the map `M(ϖ) → V(ϖ)` sends the
generator to the generator. -/
theorem mk_vermaVac_rat :
    DominantModule.mk unitTwo ratDatum (ratWeight 1) (fun _ => ⟨1, ratWeyl_hwt 1⟩)
        (vermaVac unitTwo ratDatum (ratWeight 1)) =
      dominantGenerator unitTwo ratDatum (ratWeight 1) fun _ => ⟨1, ratWeyl_hwt 1⟩ :=
  rfl

end Published3.QuantumGroup.DominantGeneratorSanity
