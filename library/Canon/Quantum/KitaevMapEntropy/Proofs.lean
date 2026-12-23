import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.DoubleInvolutory
import Canon.Lemmas.Hopf.FDRepGroupAlgebra
import Canon.Lemmas.Hopf.FDRepModular
import Canon.Lemmas.Hopf.GroupDoubleFDRep
import Canon.Lemmas.FurtherTheorems.KitaevVacuum.GroundState
import Canon.Quantum.KitaevMapEntropy.Statements
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Topological entanglement entropy of Kitaev's quantum double model: proof

The ground space and the spectrum come from pure gauge labellings on the sphere; the data of
`D(G)` from its simple modules.
-/

namespace CombinatorialMapB

open CategoryTheory MonoidalCategory

/-- The double of a complex group algebra is semisimple. -/
private theorem isSemisimpleRing_groupDouble (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    IsSemisimpleRing (Hopf.DrinfeldDouble ℂ (MonoidAlgebra ℂ G)) :=
  Hopf.DrinfeldDouble.isSemisimpleRing_of_isInvolutory ℂ _
    (Hopf.isInvolutory_monoidAlgebra ℂ G)
    (by rw [Hopf.finrank_monoidAlgebra]; exact Nat.cast_ne_zero.2 Nat.card_pos.ne')

/-- On a line every self-adjoint operator has the line as its ground space. -/
private theorem finrank_groundSpace_of_unique {κ : Type} [Fintype κ] [Unique κ]
    (H : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (hH : IsSelfAdjoint H) :
    Module.finrank ℂ (Quantum.groundSpace H) = 1 := by
  classical
  set v : EuclideanSpace ℂ κ := EuclideanSpace.single default (1 : ℂ) with hv
  set c : ℂ := H v default with hc
  have hx : ∀ x : EuclideanSpace ℂ κ, x = x default • v := fun x => by
    ext i
    obtain rfl := Subsingleton.elim i default
    simp [hv]
  have hHx : ∀ x, H x = c • x := fun x => by
    conv_lhs => rw [hx x, map_smul, hx (H v)]
    conv_rhs => rw [hx x]
    rw [← hc, smul_smul, smul_smul, mul_comm]
  have hreal : ((c.re : ℝ) : ℂ) = c := by
    refine Complex.conj_eq_iff_re.1 ?_
    have h := hH.isSymmetric v v
    simp only [ContinuousLinearMap.coe_coe, hHx, inner_smul_left, inner_smul_right] at h
    refine mul_right_cancel₀ ?_ h
    simp [hv]
  have hset : {μ : ℝ | Module.End.HasEigenvalue
      (H : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ κ) (μ : ℂ)} = {c.re} := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hμ
      obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
      have e := hw.apply_eq_smul
      rw [ContinuousLinearMap.coe_coe, hHx] at e
      rw [smul_left_injective ℂ hw.2 e, Complex.ofReal_re]
    · rintro rfl
      refine Module.End.hasEigenvalue_of_hasEigenvector
        (x := v) ⟨Module.End.mem_eigenspace_iff.2 ?_, by simp [hv]⟩
      rw [ContinuousLinearMap.coe_coe, hHx, hreal]
  rw [Quantum.groundSpace, if_pos hH, Quantum.groundEnergy, hset, csInf_singleton]
  have htop : Module.End.eigenspace (H : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ κ)
      ((c.re : ℝ) : ℂ) = ⊤ := Submodule.eq_top_iff'.2 fun x =>
    Module.End.mem_eigenspace_iff.2 (by rw [ContinuousLinearMap.coe_coe, hHx, hreal])
  rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_unique]

open Classical in
/-- Topological entanglement entropy of the quantum double model, proved.

Route: the stabilizer argument of Flammia–Hamma–Hughes–Wen. Flat labellings of the sphere are pure
gauge (`CombinatorialMapB.IsFlat.exists_potential`), so the ground space is a line
(`CombinatorialMapB.finrank_groundSpace_quantumDouble`); on every surface `ξ₀` is the equal
superposition of the pure gauge labellings
(`FurtherTheorems.KitaevVacuum.groundState_apply_of_isPureGauge`). The reduced state decomposes along
the values of the gauge on the common vertices modulo constants, which gives the flat spectrum
(`CombinatorialMapB.spectrum_of_isPureGauge`). The anyons: simple modules of `D(G)` as functions of
flux in a class and charge of the centraliser
(`Hopf.DrinfeldDouble.exists_simpleClass_equiv_groupDouble`), modularity by factorizability
(`Hopf.DrinfeldDouble.isFactorizable_rMatrix`) and Müger's criterion
(`Hopf.FDRep.isModular_of_isFactorizable`), the sum of squares by Wedderburn
(`Hopf.FDRep.sum_sq_finrank_simpleClass`). On the edgeless register every self-adjoint operator is a
real scalar. Departures: the operators that act on one side alone, and the square of the reduced
state, are not used for the flat spectrum; surjectivity of the labelling is proved by a direct
nonzero intertwiner out of an irreducible part of a stalk, not by counting dimensions. -/
theorem quantumDouble_topologicalEntanglementEntropy_proved (G : Type) [Group G] [Fintype G]
    [DecidableEq G] {D V E F : Type} [Finite D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype F] (M : CombinatorialMapB D V E F) {g : ℕ}
    (hM : M.HasGenus g)
    (_hloop : ∀ d, M.vert (M.flip d) ≠ M.vert d)
    (o : {dir : E → D // ∀ e, M.edge (dir e) = e}) :
    (g = 0 → Module.finrank ℂ (Quantum.groundSpace (M.quantumDoubleHamiltonian o G)) = 1) ∧
    (∀ H : EuclideanSpace ℂ (Empty → G) →L[ℂ] EuclideanSpace ℂ (Empty → G), IsSelfAdjoint H →
      Module.finrank ℂ (Quantum.groundSpace H) = 1) ∧
    FurtherTheorems.KitaevVacuum.groundState M o G ∈
      Quantum.groundSpace (M.quantumDoubleHamiltonian o G) ∧
    FurtherTheorems.KitaevVacuum.groundState M o G ≠ 0 ∧
    (∀ ψ ∈ Quantum.groundSpace (M.quantumDoubleHamiltonian o G), ‖ψ‖ = 1 →
      (g = 0 ∨ ψ ∈ Submodule.span ℂ {FurtherTheorems.KitaevVacuum.groundState M o G}) →
      ∀ A : Finset E, A.Nonempty → Aᶜ.Nonempty →
      (∀ d d', M.edge d ∈ A → M.edge d' ∈ A →
        ∃ γ, M.IsPath γ (M.vert d) (M.vert d') ∧ ∀ x ∈ γ, M.edge x ∈ A) →
      (∀ d d', M.edge d ∉ A → M.edge d' ∉ A →
        ∃ γ, M.IsPath γ (M.vert d) (M.vert d') ∧ ∀ x ∈ γ, M.edge x ∉ A) →
      ∀ n : ℕ, n = {v | (∃ d, M.vert d = v ∧ M.edge d ∈ A) ∧
          ∃ d, M.vert d = v ∧ M.edge d ∉ A}.ncard →
        (∃ h : (Quantum.reducedState A ψ).IsHermitian,
          (Finset.univ.filter fun i => h.eigenvalues i ≠ 0).card = Fintype.card G ^ (n - 1) ∧
          ∀ i j, h.eigenvalues i ≠ 0 → h.eigenvalues j ≠ 0 →
            h.eigenvalues i = h.eigenvalues j) ∧
        Quantum.vonNeumannEntropy (Quantum.reducedState A ψ) =
          n * Real.log (Fintype.card G) - Real.log (Fintype.card G)) ∧
    ∃ hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ (MonoidAlgebra ℂ G))
        (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ (MonoidAlgebra ℂ G))),
      letI := (Hopf.FDRep.ribbonCategory hv).1.1
      let θ := (Hopf.FDRep.ribbonCategory hv).1.2
      let C := Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ (MonoidAlgebra ℂ G))
      TensorCat.IsModular ℂ θ ∧
      (∀ c : ConjClasses G → G, (∀ K, ConjClasses.mk (c K) = K) →
        ∃ φ : (Σ K : ConjClasses G,
            TensorCat.SimpleClass (FDRep ℂ (Subgroup.centralizer ({c K} : Set G)))) ≃
            TensorCat.SimpleClass C,
          ∀ p, TensorCat.quantumDimension ℂ θ (φ p).out =
              (Nat.card p.1.carrier * Module.finrank ℂ p.2.out : ℕ) ∧
            ∃ ι : p.2.out →ₗ[ℂ] (φ p).out.V, Function.Injective ι ∧
              LinearMap.range ι = LinearMap.range ((φ p).out.ρ
                (Hopf.DrinfeldDouble.dualInclusion ℂ (MonoidAlgebra ℂ G)
                  ((MonoidAlgebra.basis G ℂ).coord (c p.1)))) ∧
              ∀ h, ι ∘ₗ p.2.out.ρ h = (φ p).out.ρ (Hopf.DrinfeldDouble.inrBialgHom ℂ
                (MonoidAlgebra ℂ G) (MonoidAlgebra.single (h : G) 1)) ∘ₗ ι) ∧
      ∑ᶠ s : TensorCat.SimpleClass C, TensorCat.quantumDimension ℂ θ s.out ^ 2 =
        (Fintype.card G : ℂ) ^ 2 ∧
      Real.sqrt (∑ᶠ s : TensorCat.SimpleClass C,
        ‖TensorCat.quantumDimension ℂ θ s.out‖ ^ 2) = Fintype.card G := by
  refine ⟨fun hg => M.finrank_groundSpace_quantumDouble o (hg ▸ hM),
    fun H hH => finrank_groundSpace_of_unique H hH,
    FurtherTheorems.KitaevVacuum.groundState_mem_groundSpace M o,
    FurtherTheorems.KitaevVacuum.groundState_ne_zero M o, fun ψ hψ hnorm hg A hA hB hcA hcB n hn => ?_,
    Hopf.DrinfeldDouble.isRibbonElement_drinfeldElement_rMatrix_group ℂ G, ?_⟩
  · have hB' : ∃ e, e ∉ A := hB.imp fun e he => Finset.mem_compl.1 he
    rcases hg with rfl | hg
    · exact M.quantumDouble_spectrum o hM hψ hnorm A hA hB' hcA hcB n hn
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hg
      refine M.spectrum_of_isPureGauge o hM (fun x hx => ?_) (fun x hx => ?_) hnorm A hA hB' hcA hcB
        n hn
      · simp [FurtherTheorems.KitaevVacuum.groundState_apply_of_isPureGauge M o hx]
      · simp [FurtherTheorems.KitaevVacuum.groundState_apply_of_not_isPureGauge M o hx]
  intro θ C
  have := isSemisimpleRing_groupDouble G
  let hv := Hopf.DrinfeldDouble.isRibbonElement_drinfeldElement_rMatrix_group ℂ G
  let := (Hopf.FDRep.ribbonCategory hv).1.1
  have hq : ∀ X : C, TensorCat.quantumDimension ℂ θ X = (Module.finrank ℂ X.V : ℂ) := fun X =>
    (if_pos (Hopf.FDRep.ribbonTwist hv).2).trans (Hopf.FDRep.ribbonScalarDim_eq_finrank hv X)
  have hdim : Module.finrank ℂ (Hopf.DrinfeldDouble ℂ (MonoidAlgebra ℂ G)) =
      Fintype.card G ^ 2 := by
    rw [Hopf.DrinfeldDouble.finrank_eq_sq, Hopf.finrank_monoidAlgebra, Nat.card_eq_fintype_card]
  have hmod : TensorCat.IsModular ℂ θ := Hopf.FDRep.isModular_of_isFactorizable hv
    (Hopf.DrinfeldDouble.isFactorizable_rMatrix ℂ _) (by
      rw [hdim]
      exact_mod_cast pow_ne_zero 2 Fintype.card_ne_zero)
  refine ⟨hmod, fun c hc => ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := Hopf.DrinfeldDouble.exists_simpleClass_equiv_groupDouble (k := ℂ) c hc
    exact ⟨φ, fun p => ⟨(hq _).trans (congrArg Nat.cast (hφ p).1), (hφ p).2⟩⟩
  · have := Hopf.FDRep.isFusion_of_isSemisimpleRing hv
    have : Finite (TensorCat.SimpleClass C) := TensorCat.SimpleClass.finite_of_isFiniteAbelian ℂ C
    have := Fintype.ofFinite (TensorCat.SimpleClass C)
    have hsum : ∑ s : TensorCat.SimpleClass C, Module.finrank ℂ s.out.V ^ 2 =
        Fintype.card G ^ 2 := Hopf.FDRep.sum_sq_finrank_simpleClass.trans hdim
    simp only [finsum_eq_sum_of_fintype, hq, Complex.norm_natCast]
    refine ⟨by exact_mod_cast hsum, ?_⟩
    rw [show (∑ s : TensorCat.SimpleClass C, (Module.finrank ℂ s.out.V : ℝ) ^ 2) =
      (Fintype.card G : ℝ) ^ 2 by exact_mod_cast hsum, Real.sqrt_sq (Nat.cast_nonneg _)]

end CombinatorialMapB
