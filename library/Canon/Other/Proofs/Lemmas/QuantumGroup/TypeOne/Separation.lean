import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.SimpleModule
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Separation by the modules of dominant weights

For `q` not a root of unity the half `U⁻` acts freely on the generator of `V(l)` in the degrees
`η ≤ l`, and there every linear form on the degree `η` of `U⁺` is the action on some vector of
weight `l - η`, read on the generator.

## Main statements

* `Canon.QuantumGroup.eq_zero_of_negHom_smul_generator`: freeness in low degrees.
* `Canon.QuantumGroup.exists_posHom_smul_eq`: the forms on a low degree of `U⁺`.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ} {l : I → ℤ}

/-- The generator of the module of a dominant weight. -/
abbrev dominantGenerator (D : CartanDatum I) (q : kˣ) (l : I → ℤ) : DominantModule D q l :=
  (singularSubmodule D q l).mkQ (Verma.mk D q l 1)

variable (hl : D.weightLattice.IsDominant l) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hl hq

/-- `U⁻` acts freely on the generator in the degrees `η ≤ l`. -/
theorem eq_zero_of_negHom_smul_generator {η : I →₀ ℤ} (hη : ∀ i, η i ≤ l i) {y : Pos D q}
    (hy : y ∈ Pos.degreePart D q η) (h : negHom D q y • dominantGenerator D q l = 0) : y = 0 := by
  rw [← map_smul, Verma.negHom_smul, mul_one, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at h
  have hle : singularSubmodule D q l ≤
      ⨆ i, LinearMap.range (Verma.desc (singularVector_spec hl hq i).1
        (singularVector_spec hl hq i).2) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem i ⟨Verma.mk D q _ 1, by simp [Verma.desc_mk]⟩
  have h0 : Pos.degreeProj D q η ((Verma.mk D q l).symm (Verma.mk D q l y)) = 0 := by
    refine Submodule.iSup_induction _
      (motive := fun z => Pos.degreeProj D q η ((Verma.mk D q l).symm z) = 0) (hle h) ?_
      (by simp) fun a b ha hb => by rw [map_add, map_add, ha, hb, add_zero]
    rintro i _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := (Verma.mk D q _).surjective z
    have hdeg : theta D q i ^ ((l i).toNat + 1) ∈
        Pos.degreePart D q (single i (((l i).toNat + 1 : ℕ) : ℤ)) := by
      induction (l i).toNat + 1 with
      | zero => simpa using Pos.one_mem_degreePart (D := D) (q := q)
      | succ m ih =>
        rw [pow_succ, Nat.cast_succ, single_add]
        exact Pos.mul_mem_degreePart ih (Pos.theta_mem_degreePart i)
    rw [Verma.desc_mk, singularVector, Verma.negHom_smul, LinearEquiv.symm_apply_apply,
      Pos.degreeProj_mul hdeg]
    have hneg : ¬ 0 ≤ η - single i (((l i).toNat + 1 : ℕ) : ℤ) := fun hc => by
      have := hc i
      have := hη i
      have := hl i
      simp at *
      omega
    have h1 := Pos.degreeProj_mem (D := D) (q := q) (η - single i (((l i).toNat + 1 : ℕ) : ℤ)) x
    rw [Pos.degreePart_eq_bot hneg, Submodule.mem_bot] at h1
    rw [h1, zero_mul]
  rwa [LinearEquiv.symm_apply_apply, Pos.degreeProj_of_mem hy] at h0

variable (hD : D.IsFiniteType)

include hD

/-- A non-zero weight vector of the module is moved to the generator by some element of `U⁺`. -/
lemma exists_posHom_smul_ne_zero : ∀ (η : I →₀ ℤ) {u : DominantModule D q l},
    u ∈ weightSpace D q (DominantModule D q l) (l - D.weightLattice.rootHom η) → u ≠ 0 →
      ∃ x ∈ Pos.degreePart D q η, posHom D q x • u ≠ 0 := by
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  have := isSimpleModule_dominantModule hl hq hD
  intro η
  induction hn : (η.sum fun _ n => n).toNat using Nat.strong_induction_on generalizing η with
  | _ N ih =>
  intro u hu hu0
  by_cases hsing : ∀ i, (E i : QuantumGroup D.rootLattice q) • u = 0
  · have e := eq_of_generated hq hD ⟨generator_ne_zero hl hq, hv, hE⟩ hgen ⟨hu0, hu, hsing⟩
      (IsSimpleModule.span_singleton_eq_top (QuantumGroup D.rootLattice q) hu0)
    obtain rfl : η = 0 :=
      hD.rootHom_injective (by rw [map_zero]; linear_combination (norm := module) e)
    exact ⟨1, Pos.one_mem_degreePart, by simpa using hu0⟩
  · obtain ⟨i, hi⟩ := not_forall.1 hsing
    have hu' : (E i : QuantumGroup D.rootLattice q) • u ∈
        weightSpace D q _ (l - D.weightLattice.rootHom (η - single i 1)) := by
      convert E_smul_mem_weightSpace hu i using 2
      rw [map_sub, rootHom_single_one]
      abel
    obtain ⟨η', hη', e⟩ := hasWeightsBelow_of_generated hv hE hgen hq _
      ((Submodule.ne_bot_iff _).2 ⟨_, hu', hi⟩)
    have h0 : 0 ≤ η - single i 1 := hD.rootHom_injective (sub_right_injective e) ▸ hη'
    have hlt : ((η - single i 1).sum fun _ n => n).toNat < N := by
      have hnn : 0 ≤ (η - single i 1).sum fun _ n => n := Finset.sum_nonneg fun j _ => h0 j
      have hs : ((η - single i 1).sum fun _ n => n) = (η.sum fun _ n => n) - 1 := by
        rw [sum_sub_index fun _ _ _ => rfl]
        simp
      omega
    obtain ⟨x, hx, hne⟩ := ih _ hlt (η - single i 1) rfl hu' hi
    refine ⟨x * theta D q i, ?_, by rwa [map_mul, posHom_theta, mul_smul]⟩
    simpa using Pos.mul_mem_degreePart hx (Pos.theta_mem_degreePart (D := D) (q := q) i)

/-- Every linear form on a degree `η ≤ l` of `U⁺` is its action on a vector of weight `l - η`. -/
theorem exists_posHom_smul_eq {η : I →₀ ℤ} (hη : ∀ i, η i ≤ l i)
    (φ : Module.Dual k (Pos.degreePart D q η)) :
    ∃ u ∈ weightSpace D q (DominantModule D q l) (l - D.weightLattice.rootHom η),
      ∀ x : Pos.degreePart D q η,
        posHom D q (x : Pos D q) • u = φ x • dominantGenerator D q l := by
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  have := finiteDimensional_dominantModule hl hq hD
  let V := DominantModule D q l
  let M := weightSpace D q V (l - D.weightLattice.rootHom η)
  let v : V := dominantGenerator D q l
  obtain ⟨ε, hε⟩ := Module.Projective.exists_dual_ne_zero k (generator_ne_zero hl hq : v ≠ 0)
  have hline : ∀ (x : Pos.degreePart D q η) (u : M),
      ∃ c : k, posHom D q (x : Pos D q) • (u : V) = c • v := fun x u => by
    have h := posHom_smul_mem_weightSpace u.2 x.2
    rw [sub_add_cancel] at h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (mem_span_of_mem_weightSpace hv hE hgen hD hq h)
    exact ⟨c, hc.symm⟩
  let B : M →ₗ[k] Module.Dual k (Pos.degreePart D q η) := LinearMap.mk₂ k
    (fun (u : M) (x : Pos.degreePart D q η) => ε (posHom D q (x : Pos D q) • (u : V)))
    (fun a b x => by simp [smul_add]) (fun c a x => by simp [smul_algebra_smul])
    (fun a x y => by simp [add_smul]) (fun c a x => by simp)
  have hBinj : Function.Injective B := (injective_iff_map_eq_zero _).2 fun u hu => by
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := exists_posHom_smul_ne_zero hl hq hD η u.2
      fun e => hne (Subtype.ext e)
    obtain ⟨c, hc⟩ := hline ⟨x, hx⟩ u
    have h0 : ε (posHom D q x • (u : V)) = 0 := LinearMap.congr_fun hu ⟨x, hx⟩
    rw [hc, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hε] at h0
    exact hx0 (by rw [hc, h0, zero_smul])
  let F : Pos.degreePart D q η →ₗ[k] M :=
    { toFun := fun y => ⟨negHom D q (y : Pos D q) • v, negHom_smul_mem_weightSpace hv y.2⟩
      map_add' := fun a b => Subtype.ext (by simp [add_smul])
      map_smul' := fun c a => Subtype.ext (by simp) }
  have hFinj : Function.Injective F := (injective_iff_map_eq_zero _).2 fun y hy =>
    Subtype.ext (eq_zero_of_negHom_smul_generator hl hq hη y.2 (congrArg Subtype.val hy))
  have hdim : Module.finrank k M = Module.finrank k (Module.Dual k (Pos.degreePart D q η)) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hBinj) ?_
    rw [Subspace.dual_finrank_eq]
    exact LinearMap.finrank_le_finrank_of_injective hFinj
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hBinj
    ((ε v) • φ)
  refine ⟨u, u.2, fun x => ?_⟩
  obtain ⟨c, hc⟩ := hline x u
  have h1 : ε (posHom D q (x : Pos D q) • (u : V)) = ε v • φ x := LinearMap.congr_fun hu x
  rw [hc, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (ε v)] at h1
  rw [hc, mul_right_cancel₀ hε h1]

end Canon.QuantumGroup

end
