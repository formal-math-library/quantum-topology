import Canon.Skein.Cluster.QuantumEnsemble.Schwartz
import Canon.Models.WeightedL2
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ClusterAlgebra.SchwartzSanity

section General

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : Type} [Semiring A] [Algebra ℂ A] (W : Submodule ℂ H) (ρ : A →ₐ[ℂ] Module.End ℂ W)

/-- FG Definition 5.2: `f ∈ S` iff `w ↦ ⟪f, Âw⟫` is continuous on `W` for every `A`.
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem mem_schwartzDomain_iff (f : H) :
    f ∈ W.schwartzDomain ρ ↔ ∀ a, Continuous fun w : W => ⟪f, (ρ a w : H)⟫_ℂ := by
  simp only [Submodule.schwartzDomain, Submodule.mem_iInf]
  exact Iff.rfl

/-- On a finite-dimensional `H` every operator is bounded, so the Schwartz space is all of `H`.
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem schwartzDomain_eq_top [FiniteDimensional ℂ H] : W.schwartzDomain ρ = ⊤ := by
  refine eq_top_iff.mpr fun f _ => (mem_schwartzDomain_iff W ρ f).mpr fun a => ?_
  exact ((innerₛₗ ℂ f).comp (W.subtype ∘ₗ ρ a)).continuous_of_finiteDimensional

/-- For a `*`-compatible action (`⟪v, Âw⟫ = ⟪(A*)^v, w⟫` on `W`) the test functions are Schwartz.
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem le_schwartzDomain [Star A]
    (h : ∀ a (v w : W), ⟪(v : H), (ρ a w : H)⟫_ℂ = ⟪(ρ (star a) v : H), (w : H)⟫_ℂ) :
    W ≤ W.schwartzDomain ρ := fun v hv => (mem_schwartzDomain_iff W ρ v).mpr fun a => by
  simp_rw [h a ⟨v, hv⟩]
  exact continuous_const.inner continuous_subtype_val

/-- A scalar `c` acts on the Schwartz space by its adjoint `c̄` (`W` dense).
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem schwartzAdjoint_algebraMap [CompleteSpace H] (hW : Dense (W : Set H)) (c : ℂ)
    (f : W.schwartzDomain ρ) :
    W.schwartzAdjoint ρ (algebraMap ℂ A c) f = starRingEnd ℂ c • (f : H) := by
  rw [Submodule.schwartzAdjoint, LinearMap.comp_apply]
  have key (y : W) : ((ρ (algebraMap ℂ A c) y : W) : H) = c • (y : H) := by
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Submodule.coe_smul]
  refine LinearPMap.adjoint_apply_eq hW _ fun x => ?_
  calc ⟪starRingEnd ℂ c • (f : H), (x : H)⟫_ℂ = c * ⟪(f : H), (x : H)⟫_ℂ := by
        rw [inner_smul_left, Complex.conj_conj]
    _ = ⟪(f : H), c • (x : H)⟫_ℂ := (inner_smul_right _ _ _).symm
    _ = _ := (congrArg (fun z => ⟪(f : H), z⟫_ℂ) (key x)).symm

/-- The seminorm of a scalar: `ρ_c(f) = |c| ‖f‖` (so `ρ_0 = 0` and `ρ_1` is the `L²` norm).
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem schwartzSeminorm_algebraMap [CompleteSpace H] (hW : Dense (W : Set H)) (c : ℂ)
    (f : W.SchwartzSpace ρ) :
    W.schwartzSeminorm ρ (algebraMap ℂ A c) f = ‖c‖ * ‖((show W.schwartzDomain ρ from f) : H)‖ := by
  change ‖W.schwartzAdjoint ρ (algebraMap ℂ A c) (show W.schwartzDomain ρ from f)‖ = _
  rw [schwartzAdjoint_algebraMap W ρ hW, norm_smul, Complex.norm_conj]

/-- `L² ⊂ S*`: every `g ∈ H` gives the continuous functional `f ↦ ⟪g, f⟫` on the Schwartz space.
Catalogue: qt-def-distribution-space-topological-dual-of-a-schwartz-space. -/
theorem exists_distribution_inner [CompleteSpace H] (hW : Dense (W : Set H)) (g : H) :
    ∃ φ : W.DistributionSpace ρ, ∀ f : W.SchwartzSpace ρ,
      φ f = ⟪g, ((show W.schwartzDomain ρ from f) : H)⟫_ℂ := by
  have hp : WithSeminorms (W.schwartzSeminorm ρ) := ⟨rfl⟩
  let L : W.SchwartzSpace ρ →ₗ[ℂ] ℂ := (innerₛₗ ℂ g).comp (W.schwartzDomain ρ).subtype
  refine ⟨⟨L, ?_⟩, fun f => rfl⟩
  refine WithSeminorms.continuous_normedSpace_rng ℂ hp L
    ⟨{1}, ‖g‖₊, Seminorm.le_def.mpr fun f => ?_⟩
  have h1 := schwartzSeminorm_algebraMap W ρ hW 1 f
  rw [map_one, norm_one, one_mul] at h1
  rw [Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul, coe_nnnorm, h1]
  exact norm_inner_le_norm (𝕜 := ℂ) g _

/-- `H ↪ S*` (the Gelfand triple): for `W` dense and a `*`-compatible action, the distribution
`f ↦ ⟪g, f⟫` determines `g`.
Catalogue: qt-def-distribution-space-topological-dual-of-a-schwartz-space. -/
theorem eq_of_distribution_inner [Star A] [CompleteSpace H] (hW : Dense (W : Set H))
    (h : ∀ a (v w : W), ⟪(v : H), (ρ a w : H)⟫_ℂ = ⟪(ρ (star a) v : H), (w : H)⟫_ℂ)
    (φ : W.DistributionSpace ρ) {g g' : H}
    (hg : ∀ f : W.SchwartzSpace ρ, φ f = ⟪g, ((show W.schwartzDomain ρ from f) : H)⟫_ℂ)
    (hg' : ∀ f : W.SchwartzSpace ρ, φ f = ⟪g', ((show W.schwartzDomain ρ from f) : H)⟫_ℂ) :
    g = g' := by
  refine sub_eq_zero.mp (hW.eq_zero_of_inner_left ℂ fun w hw => ?_)
  have e := (hg ⟨w, le_schwartzDomain W ρ h hw⟩).symm.trans (hg' ⟨w, le_schwartzDomain W ρ h hw⟩)
  rw [inner_sub_left, sub_eq_zero]
  exact e

end General

/-- For `I = ∅`, `L²(A_i^+) = ℂ` and every vector is a test function (a constant `P`).
Catalogue: qt-def-the-space-wi-of-schwartz-gaussian-test-functions. -/
theorem gaussianTestFunctions_empty : gaussianTestFunctions Empty = ⊤ := by
  refine eq_top_iff.mpr fun g _ => Submodule.subset_span
    ⟨1, one_pos, 0, MvPolynomial.C ((g : (Empty → ℝ) → ℂ) default), ?_⟩
  refine Filter.Eventually.of_forall fun a => ?_
  simp only [Subsingleton.elim a default, Pi.default_def, MvPolynomial.eval_C,
    Complex.ofReal_one, Finset.univ_eq_empty, Pi.zero_apply, zero_mul, add_zero, Finset.sum_const,
    Finset.card_empty, zero_nsmul, mul_zero, neg_zero, Complex.exp_zero, mul_one]

/-- The polynomial factor: `a ↦ a e^{-a²/2}` on `ℝ = A_log` of rank one lies in `W`.
Catalogue: qt-def-the-space-wi-of-schwartz-gaussian-test-functions. -/
theorem mul_gaussian_mem (g : logFeedL2 Unit)
    (hg : (g : (Unit → ℝ) → ℂ) =ᵐ[volume]
      fun a => (a () : ℂ) * Complex.exp (-((a () : ℂ) ^ 2 / 2))) :
    g ∈ gaussianTestFunctions Unit :=
  Submodule.subset_span ⟨1, one_pos, 0, MvPolynomial.X (),
    hg.trans (Filter.Eventually.of_forall fun a => by
      simp only [MvPolynomial.eval_X, Complex.ofReal_one, Finset.univ_unique,
        PUnit.default_eq_unit, Pi.zero_apply, zero_mul, add_zero, Finset.sum_singleton, one_mul])⟩

/-- The complex shift: `a ↦ e^{-(a²/2 + i a)}` lies in `W` (`b ∈ ℂ`, not only `ℝ`).
Catalogue: qt-def-the-space-wi-of-schwartz-gaussian-test-functions. -/
theorem shifted_gaussian_mem (g : logFeedL2 Unit)
    (hg : (g : (Unit → ℝ) → ℂ) =ᵐ[volume]
      fun a => Complex.exp (-((a () : ℂ) ^ 2 / 2 + Complex.I * a ()))) :
    g ∈ gaussianTestFunctions Unit :=
  Submodule.subset_span ⟨1, one_pos, fun _ => Complex.I, 1,
    hg.trans (Filter.Eventually.of_forall fun a => by
      simp only [neg_add_rev, map_one, Complex.ofReal_one, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, one_mul])⟩

section Feed

variable {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) (ħ : ℂ)

/-- `L²(ℝ⁰) = ℂ` is finite-dimensional: every class is the constant of its value at the point.
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem finiteDimensional_logFeedL2_empty : FiniteDimensional ℂ (logFeedL2 Empty) := by
  have : IsFiniteMeasure (volume : Measure (Empty → ℝ)) := by
    rw [volume_pi, Measure.pi_of_empty]
    infer_instance
  refine Module.Finite.of_surjective (Lp.constₗ 2 volume ℂ) fun f =>
    ⟨(f : (Empty → ℝ) → ℂ) default, ?_⟩
  refine Lp.ext ((Lp.coeFn_const ..).trans (Filter.Eventually.of_forall fun a => ?_))
  rw [Subsingleton.elim a default]
  rfl

end Feed

section StarRep

variable {A : Type} [Semiring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {G : Type} [Group G]
  {act : G →* (A ≃⋆ₐ[ℂ] A)} (π : CovariantStarRepresentation A G act)

/-- `Γ̂` acts on `V_X` isometrically: `⟪U_g v, U_g w⟫ = ⟪v, w⟫` (each `U_g` of the projective
representation is unitary).
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem inner_unitary (g : G) (v w : π.V) :
    ⟪(π.unitary g : π.V →L[ℂ] π.V) v, (π.unitary g : π.V →L[ℂ] π.V) w⟫_ℂ = ⟪v, w⟫_ℂ :=
  ContinuousLinearMap.inner_map_map_of_mem_unitary (π.unitary g).2 v w

/-- `(A*)^` is the formal adjoint of `Â` on `S_X`: `⟪v, Âw⟫ = ⟪(A*)^v, w⟫`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem inner_rep_eq (a : A) (v w : π.S) :
    ⟪(v : π.V), (π.rep a w : π.V)⟫_ℂ = ⟪(π.rep (star a) v : π.V), (w : π.V)⟫_ℂ := by
  rw [π.rep_star, star_star]

/-- `S_X` is maximal: an `f ∈ V_X` with every `w ↦ ⟪f, Âw⟫` continuous on `S_X` lies in `S_X`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem mem_S_of_continuous (f : π.V)
    (hf : ∀ a, Continuous fun w : π.S => ⟪f, (π.rep a w : π.V)⟫_ℂ) :
    f ∈ π.S := by
  have h := (mem_schwartzDomain_iff π.S π.rep f).mpr hf
  rwa [π.schwartzDomain_eq] at h

/-- `V_X` is the completion of `S_X`: a vector orthogonal to `S_X` is zero.
Catalogue: qt-def-hilbert-space-vx. -/
theorem eq_zero_of_orthogonal (v : π.V) (h : ∀ w ∈ π.S, ⟪v, w⟫_ℂ = 0) : v = 0 :=
  π.dense.eq_zero_of_inner_left ℂ h

/-- The seminorms `ρ_A` are continuous on `S_X` (its topology is not the `L²` one).
Catalogue: qt-def-schwartz-space-sx-of-the-langlands-modular-double. -/
theorem continuous_schwartzSeminorm (a : A) :
    Continuous fun f : π.schwartzSpace => π.S.schwartzSeminorm π.rep a f :=
  (show WithSeminorms (π.S.schwartzSeminorm π.rep) from ⟨rfl⟩).continuous_seminorm a

/-- The inclusion `S_X → V_X` is continuous.
Catalogue: qt-def-schwartz-space-sx-of-the-langlands-modular-double. -/
theorem continuous_schwartzSpace_val :
    Continuous fun f : π.schwartzSpace => ((show π.S.schwartzDomain π.rep from f) : π.V) := by
  have hp : WithSeminorms (π.S.schwartzSeminorm π.rep) := ⟨rfl⟩
  let L : π.schwartzSpace →ₗ[ℂ] π.V := (π.S.schwartzDomain π.rep).subtype
  refine WithSeminorms.continuous_normedSpace_rng π.V hp L ⟨{1}, 1, Seminorm.le_def.mpr fun f => ?_⟩
  have h1 := schwartzSeminorm_algebraMap π.S π.rep π.dense 1 f
  rw [map_one, norm_one, one_mul] at h1
  rw [Finset.sup_singleton, smul_apply, one_smul, h1]
  exact le_rfl

/-- `V_X ⊂ S_X*`: each `g ∈ V_X` is the generalized function `f ↦ ⟪g, f⟫`.
Catalogue: qt-def-space-of-generalized-functions-sx-on-a-quantum-cluster-x-var. -/
theorem exists_generalizedFunction_inner (g : π.V) :
    ∃ φ : π.generalizedFunctions, ∀ f : π.schwartzSpace,
      φ f = ⟪g, ((show π.S.schwartzDomain π.rep from f) : π.V)⟫_ℂ :=
  exists_distribution_inner π.S π.rep π.dense g

/-- Generalized functions are continuous on `S_X` (the dual is topological, not algebraic).
Catalogue: qt-def-space-of-generalized-functions-sx-on-a-quantum-cluster-x-var. -/
theorem continuous_generalizedFunction (φ : π.generalizedFunctions) :
    Continuous fun f : π.schwartzSpace => φ f :=
  φ.continuous

/-- `U_g⁻¹ = c(g⁻¹, g) U_{g⁻¹}`: the inverse of `U_g` is `U_{g⁻¹}` up to a circle scalar.
Catalogue: qt-def-hilbert-space-vx. -/
theorem star_unitary_eq (g : G) : star (π.unitary g : π.V →L[ℂ] π.V) =
    (π.multiplier g⁻¹ g : ℂ) • (π.unitary g⁻¹ : π.V →L[ℂ] π.V) := by
  have h := π.unitary_mul g⁻¹ g
  rw [inv_mul_cancel, π.unitary_one, OneMemClass.coe_one] at h
  calc star (π.unitary g : π.V →L[ℂ] π.V) = 1 * star (π.unitary g : π.V →L[ℂ] π.V) :=
        (one_mul _).symm
    _ = _ := by
      rw [h, smul_mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem (π.unitary g).2, mul_one]

/-- `U_g⁻¹ = U_g*` preserves `S_X`: it is a circle multiple of `U_{g⁻¹}`.
Catalogue: qt-def-hilbert-space-vx. -/
theorem star_unitary_mem (g : G) {v : π.V} (hv : v ∈ π.S) :
    star (π.unitary g : π.V →L[ℂ] π.V) v ∈ π.S := by
  rw [star_unitary_eq]
  exact π.S.smul_mem _ (π.unitary_mem _ v hv)

/-- `U_g` preserves the Schwartz domain of `S_X` (which is `S_X` itself).
Catalogue: qt-def-schwartz-space-sx-of-the-langlands-modular-double. -/
theorem unitary_mem_schwartzDomain (g : G) {v : π.V} (hv : v ∈ π.S.schwartzDomain π.rep) :
    (π.unitary g : π.V →L[ℂ] π.V) v ∈ π.S.schwartzDomain π.rep := by
  rw [π.schwartzDomain_eq] at hv ⊢
  exact π.unitary_mem g v hv

/-- `U_g` on the Schwartz space `S_X`.
Catalogue: qt-def-schwartz-space-sx-of-the-langlands-modular-double. -/
def unitarySchwartz (g : G) : π.schwartzSpace →ₗ[ℂ] π.schwartzSpace :=
  (π.unitary g : π.V →L[ℂ] π.V).toLinearMap.restrict fun _ hv => unitary_mem_schwartzDomain π g hv

/-- `unitarySchwartz π g` is `U_g` on the underlying vectors of `V_X`.
Catalogue: qt-def-schwartz-space-sx-of-the-langlands-modular-double. -/
theorem coe_unitarySchwartz (g : G) (f : π.schwartzSpace) :
    ((show π.S.schwartzDomain π.rep from unitarySchwartz π g f) : π.V) =
      (π.unitary g : π.V →L[ℂ] π.V) (show π.S.schwartzDomain π.rep from f) := rfl

/-- `Â*` is the adjoint of `Â` on `S_X`: `⟪Â* f, w⟫ = ⟪f, Âw⟫` for `w ∈ S_X`.
Catalogue: qt-def-schwartz-space-sx-of-the-langlands-modular-double. -/
theorem inner_schwartzAdjoint (a : A) (f : π.S.schwartzDomain π.rep) (w : π.S) :
    ⟪π.S.schwartzAdjoint π.rep a f, (w : π.V)⟫_ℂ = ⟪(f : π.V), (π.rep a w : π.V)⟫_ℂ :=
  LinearPMap.adjoint_isFormalAdjoint (T := π.S.schwartzOperator π.rep a) π.dense
    (Submodule.inclusion (iInf_le _ a) f) w

/-- `U_g U_g* = 1` on `V_X`.
Catalogue: qt-def-hilbert-space-vx. -/
theorem unitary_star_apply (g : G) (v : π.V) :
    (π.unitary g : π.V →L[ℂ] π.V) (star (π.unitary g : π.V →L[ℂ] π.V) v) = v := by
  change ((π.unitary g : π.V →L[ℂ] π.V) * star (π.unitary g : π.V →L[ℂ] π.V)) v = v
  rw [Unitary.mul_star_self_of_mem (π.unitary g).2]
  rfl

/-- `U_g* U_g = 1` on `V_X`.
Catalogue: qt-def-hilbert-space-vx. -/
theorem star_unitary_apply (g : G) (v : π.V) :
    star (π.unitary g : π.V →L[ℂ] π.V) ((π.unitary g : π.V →L[ℂ] π.V) v) = v := by
  change (star (π.unitary g : π.V →L[ℂ] π.V) * (π.unitary g : π.V →L[ℂ] π.V)) v = v
  rw [Unitary.star_mul_self_of_mem (π.unitary g).2]
  rfl

/-- `U_g*` is the adjoint of `U_g`: `⟪U_g v, w⟫ = ⟪v, U_g* w⟫`.
Catalogue: qt-def-hilbert-space-vx. -/
theorem inner_unitary_left (g : G) (v w : π.V) :
    ⟪(π.unitary g : π.V →L[ℂ] π.V) v, w⟫_ℂ = ⟪v, star (π.unitary g : π.V →L[ℂ] π.V) w⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- `U_g Â* U_g⁻¹ = (act g A)*` on `S_X`, in the form `Â*(U_g f) = U_g (act g⁻¹ A)* f`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem schwartzAdjoint_unitary (g : G) (a : A) (f : π.schwartzSpace) :
    π.S.schwartzAdjoint π.rep a (show π.S.schwartzDomain π.rep from unitarySchwartz π g f) =
      (π.unitary g : π.V →L[ℂ] π.V)
        (π.S.schwartzAdjoint π.rep (act g⁻¹ a) (show π.S.schwartzDomain π.rep from f)) := by
  rw [Submodule.schwartzAdjoint, LinearMap.comp_apply]
  refine LinearPMap.adjoint_apply_eq π.dense _ fun w => ?_
  let w' : π.S := ⟨star (π.unitary g : π.V →L[ℂ] π.V) w, star_unitary_mem π g w.2⟩
  have hact : act g (act g⁻¹ a) = a := by
    rw [← StarAlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, StarAlgEquiv.one_apply]
  have hw : (⟨(π.unitary g : π.V →L[ℂ] π.V) w', π.unitary_mem g w' w'.2⟩ : π.S) = w :=
    Subtype.ext (unitary_star_apply π g w)
  have key : (π.rep (act g⁻¹ a) w' : π.V) =
      star (π.unitary g : π.V →L[ℂ] π.V) (π.rep a w) := by
    have h := π.intertwine g (act g⁻¹ a) w'
    rw [hact, hw] at h
    rw [← h, star_unitary_apply]
  change ⟪(π.unitary g : π.V →L[ℂ] π.V) (π.S.schwartzAdjoint π.rep (act g⁻¹ a) f), (w : π.V)⟫_ℂ =
    ⟪(π.unitary g : π.V →L[ℂ] π.V) ((show π.S.schwartzDomain π.rep from f) : π.V),
      (π.rep a w : π.V)⟫_ℂ
  rw [inner_unitary_left, inner_unitary_left, ← key]
  exact inner_schwartzAdjoint π _ _ w'

/-- The seminorms transform under `Γ̂`: `ρ_A(U_g f) = ρ_{act g⁻¹ A}(f)`.
Catalogue: qt-def-schwartz-space-sx-of-the-langlands-modular-double. -/
theorem schwartzSeminorm_unitary (g : G) (a : A) (f : π.schwartzSpace) :
    π.S.schwartzSeminorm π.rep a (unitarySchwartz π g f) =
      π.S.schwartzSeminorm π.rep (act g⁻¹ a) f := by
  change ‖π.S.schwartzAdjoint π.rep a (show π.S.schwartzDomain π.rep from unitarySchwartz π g f)‖ =
    ‖π.S.schwartzAdjoint π.rep (act g⁻¹ a) (show π.S.schwartzDomain π.rep from f)‖
  rw [schwartzAdjoint_unitary, ContinuousLinearMap.norm_map_of_mem_unitary (π.unitary g).2]

/-- Each `U_g` acts continuously on `S_X` in its Schwartz (seminorm) topology.
Catalogue: qt-def-schwartz-space-sx-of-the-langlands-modular-double. -/
theorem continuous_unitarySchwartz (g : G) : Continuous (unitarySchwartz π g) := by
  have hp : WithSeminorms (π.S.schwartzSeminorm π.rep) := ⟨rfl⟩
  refine (hp.continuous_iff_continuous_comp (unitarySchwartz π g)).mpr fun a => ?_
  have h : (π.S.schwartzSeminorm π.rep a).comp (unitarySchwartz π g) =
      π.S.schwartzSeminorm π.rep (act g⁻¹ a) :=
    Seminorm.ext (schwartzSeminorm_unitary π g a)
  rw [h]
  exact hp.continuous_seminorm _

/-- `Γ̂` acts on `S_X*` by transposition: `φ ∘ U_g` is again a generalized function.
Catalogue: qt-def-space-of-generalized-functions-sx-on-a-quantum-cluster-x-var. -/
theorem exists_generalizedFunction_comp_unitary (g : G) (φ : π.generalizedFunctions) :
    ∃ ψ : π.generalizedFunctions, ∀ f, ψ f = φ (unitarySchwartz π g f) :=
  ⟨φ.comp ⟨unitarySchwartz π g, continuous_unitarySchwartz π g⟩, fun _ => rfl⟩

/-- The degenerate covariant `*`-representation: `ℂ` acting on `V = ℂ` by scalars, `S = V`, with
the trivial group acting trivially (no unbounded operator, so `S` is trivially maximal).
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def starRepTrivial : CovariantStarRepresentation ℂ Unit 1 where
  V := ℂ
  S := ⊤
  dense := by simp only [Submodule.top_coe, dense_univ]
  rep := Algebra.ofId ℂ _
  rep_star a v w := by
    simp only [Algebra.ofId_apply, Module.algebraMap_end_apply, SetLike.val_smul, smul_eq_mul,
      RCLike.inner_apply, map_mul, RCLike.star_def]
    ring
  schwartzDomain_eq := schwartzDomain_eq_top _ _
  unitary _ := 1
  unitary_one := rfl
  multiplier _ _ := 1
  unitary_mul _ _ := by
    rw [OneMemClass.coe_one, Circle.coe_one, one_smul, mul_one]
  unitary_mem _ _ _ := Submodule.mem_top
  intertwine g a v := by
    simp only [OneMemClass.coe_one, Algebra.ofId_apply, Module.algebraMap_end_apply,
      SetLike.val_smul, smul_eq_mul, one_apply_eq_self, MonoidHom.one_apply,
      StarAlgEquiv.one_apply,
      Subtype.coe_eta]

/-- Agreement of the fields `V`, `dense`, `unitary`, `unitary_one`, `multiplier`, `unitary_mul`
with FG §1.1: `S_X` is dense in the Hilbert space `V_X`; each `U_g` is a unitary operator of `V_X`
(a surjective isometry); `U_1 = 1`; and `U_{gh} = c(g,h) U_g U_h` with `|c(g,h)| = 1` (the group
law up to scalars of modulus one).
Catalogue: qt-def-hilbert-space-vx. -/
theorem hilbertSpaceVX_agreement :
    Dense (π.S : Set π.V) ∧
      (∀ g, (∀ v w : π.V,
          ⟪(π.unitary g : π.V →L[ℂ] π.V) v, (π.unitary g : π.V →L[ℂ] π.V) w⟫_ℂ = ⟪v, w⟫_ℂ) ∧
        Function.Surjective (π.unitary g : π.V →L[ℂ] π.V)) ∧
      (π.unitary 1 : π.V →L[ℂ] π.V) = 1 ∧
      ∀ g h, ‖(π.multiplier g h : ℂ)‖ = 1 ∧ (π.unitary (g * h) : π.V →L[ℂ] π.V) =
        (π.multiplier g h : ℂ) • ((π.unitary g : π.V →L[ℂ] π.V) * π.unitary h) :=
  ⟨π.dense, fun g => ⟨inner_unitary π g, fun v =>
      ⟨star (π.unitary g : π.V →L[ℂ] π.V) v, unitary_star_apply π g v⟩⟩,
    by rw [π.unitary_one, OneMemClass.coe_one],
    fun g h => ⟨Circle.norm_coe _, π.unitary_mul g h⟩⟩

end StarRep

section Model

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {G : Type} [Group G]

/-- A circle scalar drops out of a conjugation: `(zP) x (zP)* = P x P*` for `|z| = 1`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem smul_mul_star_smul {z : ℂ} (hz : z * starRingEnd ℂ z = 1) (P x : V →L[ℂ] V) :
    z • P * x * star (z • P) = P * x * star P := by
  rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
    hz, one_smul]

/-- `z z̄ = 1` on the unit circle.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem coe_mul_conj (z : Circle) : (z : ℂ) * starRingEnd ℂ z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow, Complex.ofReal_one]

/-- The action of `G` on `End V` by conjugation with a unitary projective family `U`: a genuine
action, since the multiplier drops out of `U_g x U_g*`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def conjAction (U : G → unitary (V →L[ℂ] V)) (c : G → G → Circle) (hU1 : U 1 = 1)
    (hU : ∀ g h, (U (g * h) : V →L[ℂ] V) = (c g h : ℂ) • ((U g : V →L[ℂ] V) * U h)) :
    G →* ((V →L[ℂ] V) ≃⋆ₐ[ℂ] (V →L[ℂ] V)) where
  toFun g := Unitary.conjStarAlgAut ℂ (V →L[ℂ] V) (U g)
  map_one' := by rw [hU1, map_one]
  map_mul' g h := by
    refine StarAlgEquiv.ext fun x => ?_
    change (U (g * h) : V →L[ℂ] V) * x * star (U (g * h) : V →L[ℂ] V) =
      (U g : V →L[ℂ] V) * ((U h : V →L[ℂ] V) * x * star (U h : V →L[ℂ] V)) *
        star (U g : V →L[ℂ] V)
    rw [hU, smul_mul_star_smul (coe_mul_conj _), star_mul]
    noncomm_ring

/-- `End V` acting on `S = V` (as the submodule `⊤`).
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def topRep : (V →L[ℂ] V) →ₐ[ℂ] Module.End ℂ (⊤ : Submodule ℂ V) where
  toFun a := (a : V →ₗ[ℂ] V).restrict (p := ⊤) (q := ⊤) fun _ _ => Submodule.mem_top
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => rfl
  map_zero' := LinearMap.ext fun _ => rfl
  map_add' _ _ := LinearMap.ext fun _ => rfl
  commutes' _ := LinearMap.ext fun _ => rfl

/-- The covariant `*`-representation of `A = End V` on a finite-dimensional Hilbert space `V`
(`S = V`) for a unitary projective family `U` of `G`, `G` acting on `End V` by conjugation.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def ofProjective [FiniteDimensional ℂ V] (U : G → unitary (V →L[ℂ] V)) (c : G → G → Circle)
    (hU1 : U 1 = 1)
    (hU : ∀ g h, (U (g * h) : V →L[ℂ] V) = (c g h : ℂ) • ((U g : V →L[ℂ] V) * U h)) :
    CovariantStarRepresentation (V →L[ℂ] V) G (conjAction U c hU1 hU) where
  V := V
  S := ⊤
  dense := by
    rw [Submodule.top_coe]
    exact dense_univ
  rep := topRep
  rep_star a v w := (ContinuousLinearMap.adjoint_inner_right a v w).symm
  schwartzDomain_eq := schwartzDomain_eq_top _ _
  unitary := U
  unitary_one := hU1
  multiplier := c
  unitary_mul := hU
  unitary_mem _ _ _ := Submodule.mem_top
  intertwine g a v := by
    change (U g : V →L[ℂ] V) (a v) =
      ((U g : V →L[ℂ] V) * a * star (U g : V →L[ℂ] V)) ((U g : V →L[ℂ] V) v)
    have h : (U g : V →L[ℂ] V) * a * star (U g : V →L[ℂ] V) * U g = U g * a := by
      rw [mul_assoc, Unitary.coe_star_mul_self, mul_one]
    exact (congrArg (fun T : V →L[ℂ] V => T v) h).symm

end Model

section Pauli

/-- The Pauli matrix `X = [[0, 1], [1, 0]]`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `Z = [[1, 0], [0, -1]]`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `X² = 1`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  rw [pauliX, Matrix.mul_fin_two, Matrix.one_fin_two]
  simp only [mul_zero, mul_one, zero_add, add_zero]

/-- `Z² = 1`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  rw [pauliZ, Matrix.mul_fin_two, Matrix.one_fin_two]
  simp only [mul_one, mul_zero, add_zero, mul_neg, neg_zero, neg_neg, zero_add]

/-- `ZX = -XZ`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem pauliZ_mul_pauliX : pauliZ * pauliX = -(pauliX * pauliZ) := by
  rw [pauliZ, pauliX, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp only [mul_zero, mul_one, add_zero, zero_add, mul_neg, neg_zero, Matrix.neg_of,
    Matrix.neg_cons, neg_neg, Matrix.neg_empty]

/-- `X* = X`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem star_pauliX : star pauliX = pauliX := by
  rw [pauliX, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_zero, star_one]

/-- `Z* = Z`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem star_pauliZ : star pauliZ = pauliZ := by
  rw [pauliZ, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_zero, star_one, star_neg]

/-- A self-adjoint involutive matrix is a unitary operator of `ℂ²`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem toEuclideanCLM_mem_unitary {M : Matrix (Fin 2) (Fin 2) ℂ} (hs : star M = M)
    (hm : M * M = 1) : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M ∈
      unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  rw [Unitary.mem_iff, ← map_star, hs, ← map_mul, hm, map_one]
  exact ⟨rfl, rfl⟩

/-- `X` as a unitary operator of `ℂ²`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def unitaryX : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ⟨_, toEuclideanCLM_mem_unitary star_pauliX pauliX_mul_self⟩

/-- `Z` as a unitary operator of `ℂ²`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def unitaryZ : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ⟨_, toEuclideanCLM_mem_unitary star_pauliZ pauliZ_mul_self⟩

/-- The Pauli operator `U_{(a,b)} = X^a Z^b` of `(a, b) ∈ (ℤ/2)²` (written multiplicatively).
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def pauliU (g : Multiplicative (Fin 2 × Fin 2)) :
    unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  unitaryX ^ (Multiplicative.toAdd g).1.val * unitaryZ ^ (Multiplicative.toAdd g).2.val

/-- The matrix `X^a Z^b` of `pauliU (a, b)`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def pauliMat (g : Multiplicative (Fin 2 × Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliX ^ (Multiplicative.toAdd g).1.val * pauliZ ^ (Multiplicative.toAdd g).2.val

/-- The multiplier of the Pauli representation: `c((a,b),(a',b')) = (-1)^{b a'}`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def pauliMultiplier (g h : Multiplicative (Fin 2 × Fin 2)) : Circle :=
  if (Multiplicative.toAdd g).2 = 1 ∧ (Multiplicative.toAdd h).1 = 1 then Circle.exp Real.pi
  else 1

/-- `U_0 = 1`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem pauliU_one : pauliU 1 = 1 := by
  rw [pauliU, toAdd_one, Prod.fst_zero, Prod.snd_zero, Fin.val_zero, pow_zero, pow_zero, mul_one]

/-- The projective law on matrices: `X^{a+a'} Z^{b+b'} = (-1)^{b a'} X^a Z^b X^{a'} Z^{b'}`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem pauliMat_mul (g h : Multiplicative (Fin 2 × Fin 2)) :
    pauliMat (g * h) = (pauliMultiplier g h : ℂ) • (pauliMat g * pauliMat h) := by
  have hx (w : Matrix (Fin 2) (Fin 2) ℂ) : pauliX * (pauliX * w) = w := by
    rw [← mul_assoc, pauliX_mul_self, one_mul]
  have hz (w : Matrix (Fin 2) (Fin 2) ℂ) : pauliZ * (pauliZ * w) = w := by
    rw [← mul_assoc, pauliZ_mul_self, one_mul]
  have hzx1 : pauliZ * pauliX = (-1 : ℂ) • (pauliX * pauliZ) := by
    rw [pauliZ_mul_pauliX, neg_one_smul]
  have hzx (w : Matrix (Fin 2) (Fin 2) ℂ) :
      pauliZ * (pauliX * w) = (-1 : ℂ) • (pauliX * (pauliZ * w)) := by
    rw [← mul_assoc, ← mul_assoc, hzx1, Matrix.smul_mul]
  have hpi : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  rw [← ofAdd_toAdd g, ← ofAdd_toAdd h]
  obtain ⟨a, b⟩ := Multiplicative.toAdd g
  obtain ⟨a', b'⟩ := Multiplicative.toAdd h
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp only [pauliMat, pauliMultiplier, Fin.zero_eta, Fin.isValue, Fin.mk_one, ← ofAdd_add,
      Prod.mk_add_mk, add_zero, zero_add, Fin.reduceAdd, toAdd_ofAdd, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, Nat.mod_succ, pow_zero, pow_one, mul_one, one_mul, zero_ne_one, and_self,
      and_true, and_false, ↓reduceIte, Circle.coe_one, one_smul, pauliX_mul_self,
      pauliZ_mul_self, hpi, hzx1, hzx, hx, mul_assoc, neg_smul, smul_neg, neg_neg, mul_neg]

/-- `pauliU g` is the operator of the matrix `pauliMat g`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem coe_pauliU (g : Multiplicative (Fin 2 × Fin 2)) :
    (pauliU g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauliMat g) := by
  rw [pauliU, pauliMat, Submonoid.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow,
    map_mul, map_pow, map_pow]
  rfl

/-- The projective law `U_{gh} = c(g,h) U_g U_h` of the Pauli operators.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem pauliU_mul (g h : Multiplicative (Fin 2 × Fin 2)) :
    (pauliU (g * h) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (pauliMultiplier g h : ℂ) •
        ((pauliU g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * pauliU h) := by
  rw [coe_pauliU, coe_pauliU, coe_pauliU, pauliMat_mul, map_smul, map_mul]

/-- The Pauli representation of `(ℤ/2)²` on `ℂ²` with `A = End ℂ²` acting on `S = V = ℂ²` and
`(ℤ/2)²` acting on `A` by conjugation: a covariant `*`-representation whose unitary action is
genuinely projective (`pauliStarRep_not_multiplicative`).
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def pauliStarRep :
    CovariantStarRepresentation (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (Multiplicative (Fin 2 × Fin 2)) (conjAction pauliU pauliMultiplier pauliU_one pauliU_mul) :=
  ofProjective pauliU pauliMultiplier pauliU_one pauliU_mul

/-- The action of `Γ̂` need only be projective: in `pauliStarRep`, `U_{gh} ≠ U_g U_h` for
`g = Z`, `h = X` (`ZX = -XZ`), so no unitary homomorphism is asked for.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem pauliStarRep_not_multiplicative :
    ¬ ∀ g h, (pauliStarRep.unitary (g * h) : pauliStarRep.V →L[ℂ] pauliStarRep.V) =
      pauliStarRep.unitary g * pauliStarRep.unitary h := by
  intro hmul
  have h : (pauliU (Multiplicative.ofAdd (0, 1) * Multiplicative.ofAdd (1, 0)) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      pauliU (Multiplicative.ofAdd (0, 1)) * pauliU (Multiplicative.ofAdd (1, 0)) :=
    hmul _ _
  have hc : (pauliMultiplier (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0)) : ℂ) =
      -1 := by
    rw [pauliMultiplier, toAdd_ofAdd, toAdd_ofAdd, if_pos ⟨rfl, rfl⟩, Circle.coe_exp,
      Complex.exp_pi_mul_I]
  have hg : pauliMat (Multiplicative.ofAdd (0, 1)) = pauliZ := by
    rw [pauliMat, toAdd_ofAdd, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
  have hh : pauliMat (Multiplicative.ofAdd (1, 0)) = pauliX := by
    rw [pauliMat, toAdd_ofAdd, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  rw [coe_pauliU, coe_pauliU, coe_pauliU, ← map_mul Matrix.toEuclideanCLM, pauliMat_mul, hc, hg,
    hh] at h
  have e := congrArg (· * (pauliX * pauliZ)) (Matrix.toEuclideanCLM.injective h)
  simp only [Matrix.smul_mul, mul_assoc] at e
  rw [← mul_assoc pauliX, pauliX_mul_self, one_mul, pauliZ_mul_self, neg_one_smul] at e
  have e00 := congrFun (congrFun e 0) 0
  rw [Matrix.neg_apply, Matrix.one_apply_eq] at e00
  norm_num at e00

end Pauli

end ClusterAlgebra.SchwartzSanity

namespace ClusterAlgebra.SchwartzSanity

section WeightedModel

open WeightedL2

/-- A covariant `*`-representation with unbounded operators and their maximal domain. The notion
is taken from FG §1.1 (p. 2), FG §5.2, the sentence after Definition 5.2 (p. 35), and FG §1.1,
footnote 4 (p. 3): a `*`-algebra acts by unbounded operators on a dense common domain in a
Hilbert space, compatibly with a group action implemented by unitaries.
Here `V = ℓ²(ℕ)`; `S` is the space of rapidly decreasing sequences (`(n + 1)^k v_n ∈ ℓ²` for every
`k`), dense in `V` and not all of it; `A` is the `*`-algebra of polynomially bounded sequences
`a`, acting on `S` by `(a v)_n = a_n v_n` (unbounded: `a_n = n + 1`), with `a*` the pointwise
conjugate; `S` is the maximal common domain of `A`; and `ℤ/2` acts by the unitary
`U v = v ∘ swap`, `swap` exchanging `2m` and `2m + 1`, and on `A` by `a ↦ a ∘ swap`, with trivial
multiplier.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def diagStarRep : CovariantStarRepresentation PolyAlg (Multiplicative (ZMod 2)) swapAct where
  V := L2N
  S := rapid
  dense := dense_rapid
  rep := diagRep
  rep_star := diagRep_star
  schwartzDomain_eq := le_antisymm
    (fun f hf => mem_rapid_of_continuous f ((mem_schwartzDomain_iff rapid diagRep f).mp hf))
    (le_schwartzDomain rapid diagRep fun a v w => by rw [diagRep_star, star_star])
  unitary := swapRep
  unitary_one := map_one swapRep
  multiplier _ _ := 1
  unitary_mul g h := by rw [map_mul, Submonoid.coe_mul, Circle.coe_one, one_smul]
  unitary_mem := swapRep_mem
  intertwine g a v := swapRep_intertwine g a v _

/-- Identification: `a ∈ A` acts on `v ∈ S` coordinatewise, `(a v)_n = a_n v_n`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem diagStarRep_rep_apply (a : PolyAlg) (v : diagStarRep.S) (n : ℕ) :
    (show L2N from (diagStarRep.rep a v : diagStarRep.V)) n =
      (a : ℕ → ℂ) n * (show L2N from (v : diagStarRep.V)) n := rfl

/-- Identification: the generator of `ℤ/2` acts on `V = ℓ²(ℕ)` by `(U v)_n = v_{swap n}`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem diagStarRep_unitary_apply (v : L2N) (n : ℕ) :
    (show L2N from (diagStarRep.unitary (Multiplicative.ofAdd 1) :
      diagStarRep.V →L[ℂ] diagStarRep.V) v) n = v (swap n) := by
  change ((swapRep (Multiplicative.ofAdd 1) : L2N →L[ℂ] L2N) v : L2N) n = v (swap n)
  rw [swapRep, involHom_apply, if_neg (by decide)]
  rfl

/-- Identification (unfolding of `S = rapid`): `f ∈ S` iff `a f ∈ V` for every `a ∈ A`. FG's
assertion that the Def. 5.2 space is this common domain is the field `schwartzDomain_eq`, and at
the term `diagStarRep_mem_schwartzDomain_iff`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem diagStarRep_mem_S_iff (f : L2N) :
    f ∈ diagStarRep.S ↔ ∀ a : PolyAlg, Memℓp (fun n => (a : ℕ → ℂ) n * f n) 2 :=
  mem_rapid_iff f

/-- The sentence after FG Definition 5.2, at the term: the Schwartz domain of Definition 5.2
(every `w ↦ ⟪f, a w⟫` continuous on `S`) is the common domain, `a f ∈ V` for every `a ∈ A`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem diagStarRep_mem_schwartzDomain_iff (f : L2N) :
    f ∈ diagStarRep.S.schwartzDomain diagStarRep.rep ↔
      ∀ a : PolyAlg, Memℓp (fun n => (a : ℕ → ℂ) n * f n) 2 := by
  rw [diagStarRep.schwartzDomain_eq]
  exact mem_rapid_iff f

/-- FG Definition 5.2's condition, at the term: every `w ↦ ⟪f, a w⟫` is continuous on `S` iff
`a f ∈ V` for every `a ∈ A`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem diagStarRep_continuous_iff_memℓp (f : L2N) :
    (∀ a : PolyAlg,
        Continuous fun w : diagStarRep.S => ⟪f, (diagStarRep.rep a w : diagStarRep.V)⟫_ℂ) ↔
      ∀ a : PolyAlg, Memℓp (fun n => (a : ℕ → ℂ) n * f n) 2 :=
  (mem_schwartzDomain_iff diagStarRep.S diagStarRep.rep f).symm.trans
    (diagStarRep_mem_schwartzDomain_iff f)

/-- The generator of `ℤ/2` does not act as the identity on `V`: it moves `e_0` to `e_1`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem diagStarRep_unitary_ne_one :
    (diagStarRep.unitary (Multiplicative.ofAdd 1) : diagStarRep.V →L[ℂ] diagStarRep.V) ≠ 1 := by
  intro h
  have h0 : (show L2N from (diagStarRep.unitary (Multiplicative.ofAdd 1) :
      diagStarRep.V →L[ℂ] diagStarRep.V) (trunc {0} fun _ => 1)) 0 =
      (trunc {0} fun _ => (1 : ℂ)) 0 := by
    rw [h]
    rfl
  rw [diagStarRep_unitary_apply, trunc_apply, trunc_apply] at h0
  norm_num [swap] at h0

/-- `U` does not commute with the operators of `A` at the term: for the generator `g`,
`a_n = n + 1` and `v = e_0`, `U (a v) ≠ a (U v)` (coordinate `1`: `1` against `2`).
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem diagStarRep_unitary_rep_ne :
    ∃ (g : Multiplicative (ZMod 2)) (a : PolyAlg) (v : diagStarRep.S),
      (diagStarRep.unitary g : diagStarRep.V →L[ℂ] diagStarRep.V)
          (diagStarRep.rep a v : diagStarRep.V) ≠
        (diagStarRep.rep a ⟨_, diagStarRep.unitary_mem g v v.2⟩ : diagStarRep.V) := by
  refine ⟨Multiplicative.ofAdd 1, weightElem 1, basisRapid 0, fun h => ?_⟩
  have h1 := congrArg (fun x : diagStarRep.V => (show L2N from x) 1) h
  have hL := diagStarRep_unitary_apply
    (Subtype.val (diagStarRep.rep (weightElem 1) (basisRapid 0) : diagStarRep.S)) 1
  have hA := diagStarRep_rep_apply (weightElem 1) (basisRapid 0) (swap 1)
  have hR := diagStarRep_rep_apply (weightElem 1)
    ⟨_, diagStarRep.unitary_mem (Multiplicative.ofAdd 1) _ (basisRapid 0).2⟩ 1
  have hU := diagStarRep_unitary_apply (Subtype.val (basisRapid 0)) 1
  have key := hA.symm.trans (hL.symm.trans (h1.trans
    (hR.trans (congrArg (((weightElem 1 : PolyAlg) : ℕ → ℂ) 1 * ·) hU))))
  norm_num [swap, basisRapid, trunc_apply, weightElem, weight] at key

/-- An unbounded operator at the term: the operator of `a_n = n + 1` is unbounded
on `S` (compare `starRepTrivial_bounded`; that no finite-dimensional model has one is not proved
here).
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem diagStarRep_unbounded : ∃ a : PolyAlg, ∀ C : ℝ, ∃ v : diagStarRep.S,
    C * ‖(v : diagStarRep.V)‖ < ‖(diagStarRep.rep a v : diagStarRep.V)‖ :=
  ⟨weightElem 1, diagRep_weight_unbounded⟩

/-- `S` is not all of `V`: `(n + 1)⁻¹` lies in `ℓ²(ℕ)` but not in `S` (unlike `S = ⊤` in
`starRepTrivial` and `pauliStarRep`).
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem diagStarRep_S_ne_top : diagStarRep.S ≠ ⊤ :=
  rapid_ne_top

/-- The action `act` in the type of `diagStarRep` is not trivial: the generator moves
`a_n = n + 1` (a fact about `swapAct`, not about the term).
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem diagStarRep_act_ne_one : swapAct (Multiplicative.ofAdd 1) ≠ 1 :=
  swapAct_ne_one

/-- Foil at the degenerate `starRepTrivial`: there every operator is bounded,
`‖â v‖ ≤ ‖a‖ ‖v‖`, while `diagStarRep` has an unbounded one.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem starRepTrivial_bounded (a : ℂ) (v : starRepTrivial.S) :
    ‖(starRepTrivial.rep a v : starRepTrivial.V)‖ ≤ ‖a‖ * ‖(v : starRepTrivial.V)‖ := by
  change ‖a • (show ℂ from (v : starRepTrivial.V))‖ ≤ ‖a‖ * ‖(show ℂ from (v : starRepTrivial.V))‖
  exact (norm_smul a _).le

end WeightedModel

section ProjectiveModel

open WeightedL2

/-- The sign sequence `n ↦ (-1)^n`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def signSeq (n : ℕ) : ℂ := (-1) ^ n

/-- `‖(-1)^n‖ = 1`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem norm_signSeq (n : ℕ) : ‖signSeq n‖ = 1 := by
  rw [signSeq, norm_pow, norm_neg, norm_one, one_pow]

/-- `((-1)^n)² = 1`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem signSeq_mul_self (n : ℕ) : signSeq n * signSeq n = 1 := by
  rw [signSeq, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The swap changes the sign: `(-1)^{swap n} = -(-1)^n`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem signSeq_swap (n : ℕ) : signSeq (swap n) = -signSeq n := by
  unfold signSeq swap
  split_ifs with h
  · rw [pow_succ, mul_neg_one]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_neg_one, neg_neg]

/-- Multiplication by the sign preserves `ℓ²`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem memℓp_signSeq_mul {f : ℕ → ℂ} (hf : Memℓp f 2) :
    Memℓp (fun n => signSeq n * f n) 2 :=
  hf.mono' fun n => by rw [norm_mul, norm_signSeq, one_mul]

/-- The sign `v ↦ ((-1)^n v_n)` of `ℓ²(ℕ)`, a linear isometry equivalence.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def signIso : L2N ≃ₗᵢ[ℂ] L2N where
  toFun v := ⟨fun n => signSeq n * v n, memℓp_signSeq_mul v.2⟩
  invFun v := ⟨fun n => signSeq n * v n, memℓp_signSeq_mul v.2⟩
  left_inv v := lp.ext (funext fun n => by
    change signSeq n * (signSeq n * v n) = v n
    rw [← mul_assoc, signSeq_mul_self, one_mul])
  right_inv v := lp.ext (funext fun n => by
    change signSeq n * (signSeq n * v n) = v n
    rw [← mul_assoc, signSeq_mul_self, one_mul])
  map_add' _ _ := lp.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := lp.ext (funext fun _ => mul_left_comm _ _ _)
  norm_map' v := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h : ‖(⟨fun n => signSeq n * v n, memℓp_signSeq_mul v.2⟩ : L2N)‖ ^ (2 : ENNReal).toReal =
        ‖v‖ ^ (2 : ENNReal).toReal := by
      rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
      exact tsum_congr fun n => by
        change ‖signSeq n * v n‖ ^ _ = _
        rw [norm_mul, norm_signSeq, one_mul]
    exact Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) h

/-- The sign preserves the rapidly decreasing sequences.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem signIso_mem_rapid {v : L2N} (hv : v ∈ rapid) : signIso v ∈ rapid := fun k =>
  (hv k).mono' fun n => by
    change ‖weight k n * (signSeq n * v n)‖ ≤ ‖weight k n * v n‖
    rw [norm_mul, norm_mul, norm_mul, norm_signSeq, one_mul]

/-- The unitary operator `Z` of the sign.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def signUnitary : unitary (L2N →L[ℂ] L2N) := Unitary.linearIsometryEquiv.symm signIso

/-- `Z² = 1`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem signUnitary_mul_self : signUnitary * signUnitary = 1 := by
  refine Subtype.ext (ContinuousLinearMap.ext fun v => lp.ext (funext fun n => ?_))
  change signSeq n * (signSeq n * v n) = v n
  rw [← mul_assoc, signSeq_mul_self, one_mul]

/-- `Z X = -(X Z)`: the sign and the swap anticommute.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem sign_mul_swap : (signUnitary : L2N →L[ℂ] L2N) * swapUnitary =
    -((swapUnitary : L2N →L[ℂ] L2N) * signUnitary) := by
  refine ContinuousLinearMap.ext fun v => lp.ext (funext fun n => ?_)
  change signSeq n * v (swap n) = -(signSeq (swap n) * v (swap n))
  rw [signSeq_swap, neg_mul, neg_neg]

/-- The operator `X^a Z^b` of `(a, b) ∈ (ℤ/2)²` on `ℓ²(ℕ)`, `X` the swap and `Z` the sign.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def swapSignU (g : Multiplicative (Fin 2 × Fin 2)) : unitary (L2N →L[ℂ] L2N) :=
  swapUnitary ^ (Multiplicative.toAdd g).1.val * signUnitary ^ (Multiplicative.toAdd g).2.val

/-- `U_0 = 1`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem swapSignU_one : swapSignU 1 = 1 := by
  rw [swapSignU, toAdd_one, Prod.fst_zero, Prod.snd_zero, Fin.val_zero, pow_zero, pow_zero,
    mul_one]

/-- `swapSignU g` as an operator: `X^a Z^b`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem coe_swapSignU (g : Multiplicative (Fin 2 × Fin 2)) :
    (swapSignU g : L2N →L[ℂ] L2N) =
      (swapUnitary : L2N →L[ℂ] L2N) ^ (Multiplicative.toAdd g).1.val *
        (signUnitary : L2N →L[ℂ] L2N) ^ (Multiplicative.toAdd g).2.val := by
  rw [swapSignU, Submonoid.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]

/-- The projective law `U_{gh} = c(g,h) U_g U_h` with the Pauli multiplier `(-1)^{b a'}`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem swapSignU_mul (g h : Multiplicative (Fin 2 × Fin 2)) :
    (swapSignU (g * h) : L2N →L[ℂ] L2N) =
      (pauliMultiplier g h : ℂ) • ((swapSignU g : L2N →L[ℂ] L2N) * swapSignU h) := by
  have hX : (swapUnitary : L2N →L[ℂ] L2N) * swapUnitary = 1 :=
    congrArg Subtype.val swapUnitary_mul_self
  have hZ : (signUnitary : L2N →L[ℂ] L2N) * signUnitary = 1 :=
    congrArg Subtype.val signUnitary_mul_self
  have hx (w : L2N →L[ℂ] L2N) :
      (swapUnitary : L2N →L[ℂ] L2N) * ((swapUnitary : L2N →L[ℂ] L2N) * w) = w := by
    rw [← mul_assoc, hX, one_mul]
  have hzx (w : L2N →L[ℂ] L2N) :
      (signUnitary : L2N →L[ℂ] L2N) * ((swapUnitary : L2N →L[ℂ] L2N) * w) =
        -((swapUnitary : L2N →L[ℂ] L2N) * ((signUnitary : L2N →L[ℂ] L2N) * w)) := by
    rw [← mul_assoc, ← mul_assoc, sign_mul_swap, neg_mul]
  have hpi : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  rw [coe_swapSignU, coe_swapSignU, coe_swapSignU, ← ofAdd_toAdd g, ← ofAdd_toAdd h]
  obtain ⟨a, b⟩ := Multiplicative.toAdd g
  obtain ⟨a', b'⟩ := Multiplicative.toAdd h
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp only [pauliMultiplier, Fin.zero_eta, Fin.isValue, Fin.mk_one, ← ofAdd_add,
      Prod.mk_add_mk, add_zero, zero_add, Fin.reduceAdd, toAdd_ofAdd, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, Nat.mod_succ, pow_zero, pow_one, mul_one, one_mul, zero_ne_one, and_self,
      and_true, and_false, ↓reduceIte, Circle.coe_one, one_smul, hX, hZ, hpi, sign_mul_swap,
      hzx, hx, mul_assoc, neg_smul, smul_neg, neg_neg, mul_neg]

/-- The coordinates of `U_{(a,b)} v`: the sign first if `b = 1`, then the swap if `a = 1`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem swapSignU_apply (a b : Fin 2) (v : L2N) (n : ℕ) :
    (swapSignU (Multiplicative.ofAdd (a, b)) : L2N →L[ℂ] L2N) v n =
      (if b = 1 then signSeq (if a = 1 then swap n else n) else 1) *
        v (if a = 1 then swap n else n) := by
  rw [coe_swapSignU, toAdd_ofAdd]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, pow_zero, pow_one, mul_one, one_mul,
      zero_ne_one, ↓reduceIte, one_apply_eq_self] <;> rfl

/-- The projection `(a, b) ↦ a` of `(ℤ/2)²` onto `ℤ/2`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def firstHom : Multiplicative (Fin 2 × Fin 2) →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (Multiplicative.toAdd g).1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `(ℤ/2)²` acting on `A` through the swap of its first factor.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def swapSignAct : Multiplicative (Fin 2 × Fin 2) →* (PolyAlg ≃⋆ₐ[ℂ] PolyAlg) :=
  swapAct.comp firstHom

/-- The coordinates of `(a, b) · x`: `x ∘ swap` if `a = 1`, else `x`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem swapSignAct_apply (a b : Fin 2) (x : PolyAlg) (n : ℕ) :
    ((swapSignAct (Multiplicative.ofAdd (a, b)) x : PolyAlg) : ℕ → ℂ) n =
      (x : ℕ → ℂ) (if a = 1 then swap n else n) := by
  fin_cases a <;> rfl

/-- Each `U_g` preserves `S`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem swapSignU_mem (g : Multiplicative (Fin 2 × Fin 2)) (v : L2N) (hv : v ∈ rapid) :
    (swapSignU g : L2N →L[ℂ] L2N) v ∈ rapid := by
  rw [coe_swapSignU]
  obtain ⟨a, b⟩ := Multiplicative.toAdd g
  fin_cases a <;> fin_cases b <;>
    simp only [pow_zero, pow_one, mul_one, one_mul, one_apply_eq_self, mul_apply_eq_comp]
  · exact hv
  · exact signIso_mem_rapid hv
  · exact swapIso_mem_rapid hv
  · exact swapIso_mem_rapid (signIso_mem_rapid hv)

/-- A covariant `*`-representation with unbounded operators, their maximal domain and a
genuinely projective unitary action: `V = ℓ²(ℕ)`, `S` the rapidly decreasing sequences, `A` the
polynomially bounded sequences acting diagonally (as in `diagStarRep`), and `(ℤ/2)²` acting on `V`
by `X^a Z^b`, `X` the swap `2m ↔ 2m + 1` and `Z` the sign `(-1)^n`, with multiplier
`(-1)^{b a'}`, and on `A` by the swap of its first factor.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
def swapSignStarRep :
    CovariantStarRepresentation PolyAlg (Multiplicative (Fin 2 × Fin 2)) swapSignAct where
  V := L2N
  S := rapid
  dense := dense_rapid
  rep := diagRep
  rep_star := diagRep_star
  schwartzDomain_eq := diagStarRep.schwartzDomain_eq
  unitary := swapSignU
  unitary_one := swapSignU_one
  multiplier := pauliMultiplier
  unitary_mul := swapSignU_mul
  unitary_mem := swapSignU_mem
  intertwine g x v := by
    refine lp.ext (funext fun n => ?_)
    rw [← ofAdd_toAdd g]
    obtain ⟨a, b⟩ := Multiplicative.toAdd g
    change (swapSignU (Multiplicative.ofAdd (a, b)) : L2N →L[ℂ] L2N)
        ((diagRep x v : rapid) : L2N) n =
      ((swapSignAct (Multiplicative.ofAdd (a, b)) x : PolyAlg) : ℕ → ℂ) n *
        (swapSignU (Multiplicative.ofAdd (a, b)) : L2N →L[ℂ] L2N) (v : L2N) n
    rw [swapSignU_apply, swapSignU_apply, swapSignAct_apply]
    exact mul_left_comm _ _ _

/-- The action at the term is not multiplicative (genuinely projective since `ZX = −XZ`,
`sign_mul_swap`): `U_{gh} ≠ U_g U_h` for some `g`, `h`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem swapSignStarRep_not_multiplicative :
    ¬ ∀ g h, (swapSignStarRep.unitary (g * h) : swapSignStarRep.V →L[ℂ] swapSignStarRep.V) =
      swapSignStarRep.unitary g * swapSignStarRep.unitary h := by
  intro hmul
  have hc : (pauliMultiplier (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0)) : ℂ) =
      -1 := by
    rw [pauliMultiplier, toAdd_ofAdd, toAdd_ofAdd, if_pos ⟨rfl, rfl⟩, Circle.coe_exp,
      Complex.exp_pi_mul_I]
  have h := swapSignU_mul (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0))
  have hm : (swapSignU (Multiplicative.ofAdd (0, 1) * Multiplicative.ofAdd (1, 0)) :
      L2N →L[ℂ] L2N) =
      swapSignU (Multiplicative.ofAdd (0, 1)) * swapSignU (Multiplicative.ofAdd (1, 0)) :=
    hmul _ _
  rw [hc, neg_one_smul, ← hm] at h
  have hg : Multiplicative.ofAdd ((0, 1) : Fin 2 × Fin 2) * Multiplicative.ofAdd (1, 0) =
      Multiplicative.ofAdd (1, 1) := rfl
  rw [hg] at h
  have e := congrArg (fun T : L2N →L[ℂ] L2N => T (trunc {0} fun _ => 1) 1) h
  simp only [neg_apply] at e
  rw [swapSignU_apply, lp.coeFn_neg, Pi.neg_apply, swapSignU_apply] at e
  norm_num [swap, signSeq, trunc_apply] at e

/-- `S` is not all of `V` at the term: with `swapSignStarRep_not_multiplicative`, projectivity
and a proper maximal domain meet at one term.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem swapSignStarRep_S_ne_top : swapSignStarRep.S ≠ ⊤ :=
  rapid_ne_top

/-- An unbounded operator at the term: the operator of `a_n = n + 1` is unbounded on `S`.
Catalogue: qt-def-star-representation-of-a-quantum-cluster-x-variety. -/
theorem swapSignStarRep_unbounded : ∃ a : PolyAlg, ∀ C : ℝ, ∃ v : swapSignStarRep.S,
    C * ‖(v : swapSignStarRep.V)‖ < ‖(swapSignStarRep.rep a v : swapSignStarRep.V)‖ :=
  ⟨weightElem 1, diagRep_weight_unbounded⟩

end ProjectiveModel

end ClusterAlgebra.SchwartzSanity

namespace ClusterAlgebra.SchwartzSanity

section DensityEdge

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Type} [Semiring A] [Algebra ℂ A] (W : Submodule ℂ H) (ρ : A →ₐ[ℂ] Module.End ℂ W)

/-- Off a dense `W` the extended action `Â*` is zero: Mathlib's adjoint is `0` there.
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem schwartzAdjoint_of_not_dense (hW : ¬ Dense (W : Set H)) (a : A)
    (f : W.schwartzDomain ρ) : W.schwartzAdjoint ρ a f = 0 := by
  rw [Submodule.schwartzAdjoint, LinearMap.comp_apply]
  exact LinearPMap.adjoint_apply_of_not_dense hW _

/-- Off a dense `W` every seminorm `ρ_a` of the Schwartz space is zero.
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem schwartzSeminorm_of_not_dense (hW : ¬ Dense (W : Set H)) (a : A)
    (f : W.SchwartzSpace ρ) : W.schwartzSeminorm ρ a f = 0 := by
  change ‖W.schwartzAdjoint ρ a (show W.schwartzDomain ρ from f)‖ = 0
  rw [schwartzAdjoint_of_not_dense W ρ hW, norm_zero]

/-- The zero subspace of `ℂ` is not dense (it is closed and not all of `ℂ`).
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem not_dense_bot : ¬ Dense ((⊥ : Submodule ℂ ℂ) : Set ℂ) := by
  intro h
  have h1 := h.closure_eq
  rw [Submodule.bot_coe, closure_singleton] at h1
  exact one_ne_zero (Set.eq_univ_iff_forall.mp h1 1 : (1 : ℂ) ∈ ({0} : Set ℂ))

/-- Every vector of `ℂ` is Schwartz for the scalar action on the zero subspace.
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem mem_schwartzDomain_bot (f : ℂ) :
    f ∈ (⊥ : Submodule ℂ ℂ).schwartzDomain (Algebra.ofId ℂ (Module.End ℂ (⊥ : Submodule ℂ ℂ))) := by
  simp only [Submodule.schwartzDomain, Submodule.mem_iInf]
  intro a
  exact ((innerₛₗ ℂ f).comp ((⊥ : Submodule ℂ ℂ).subtype ∘ₗ
    Algebra.ofId ℂ (Module.End ℂ (⊥ : Submodule ℂ ℂ)) a)).continuous_of_finiteDimensional

/-- Edge case: for the scalar action of `ℂ` on the zero subspace `W = ⊥ ⊂ ℂ` (not dense),
`ρ_1` is the zero seminorm, the value that the definition declares off a dense `W`.
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem schwartzSeminorm_one_bot :
    ∀ f : (⊥ : Submodule ℂ ℂ).SchwartzSpace (Algebra.ofId ℂ (Module.End ℂ (⊥ : Submodule ℂ ℂ))),
      (⊥ : Submodule ℂ ℂ).schwartzSeminorm (Algebra.ofId ℂ (Module.End ℂ (⊥ : Submodule ℂ ℂ)))
        1 f = 0 :=
  fun f => schwartzSeminorm_of_not_dense _ _ not_dense_bot 1 f

/-- A separating example: at `W = ⊥ ⊂ ℂ` with the scalar action, `ρ_1` is not the norm
(`ρ_1(1) = 0 ≠ 1`): the header's `A = 1 gives ‖f‖` holds only for dense `W`.
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem not_schwartzSeminorm_one_eq_norm_bot :
    ¬ ∀ f : (⊥ : Submodule ℂ ℂ).SchwartzSpace (Algebra.ofId ℂ (Module.End ℂ (⊥ : Submodule ℂ ℂ))),
      (⊥ : Submodule ℂ ℂ).schwartzSeminorm (Algebra.ofId ℂ (Module.End ℂ (⊥ : Submodule ℂ ℂ)))
        1 f = ‖((show (⊥ : Submodule ℂ ℂ).schwartzDomain
          (Algebra.ofId ℂ (Module.End ℂ (⊥ : Submodule ℂ ℂ))) from f) : ℂ)‖ := by
  intro h
  have h1 := h ⟨1, mem_schwartzDomain_bot 1⟩
  have h2 := schwartzSeminorm_of_not_dense (⊥ : Submodule ℂ ℂ)
    (Algebra.ofId ℂ (Module.End ℂ (⊥ : Submodule ℂ ℂ))) not_dense_bot 1
    ⟨1, mem_schwartzDomain_bot 1⟩
  have h3 : (0 : ℝ) = ‖(1 : ℂ)‖ := h2.symm.trans h1
  simp at h3

/-- At `W = ⊥ ⊂ ℂ` with the scalar action the Schwartz topology is not Hausdorff: all seminorms
vanish, so it is indiscrete on the nonzero space `ℂ`.
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem not_t2Space_bot : ¬ T2Space
    ((⊥ : Submodule ℂ ℂ).SchwartzSpace (Algebra.ofId ℂ (Module.End ℂ (⊥ : Submodule ℂ ℂ)))) := by
  intro ht
  have hp : WithSeminorms ((⊥ : Submodule ℂ ℂ).schwartzSeminorm
      (Algebra.ofId ℂ (Module.End ℂ (⊥ : Submodule ℂ ℂ)))) := ⟨rfl⟩
  obtain ⟨i, hi⟩ := hp.separating_of_T1
    (⟨1, mem_schwartzDomain_bot 1⟩ : (⊥ : Submodule ℂ ℂ).SchwartzSpace
      (Algebra.ofId ℂ (Module.End ℂ (⊥ : Submodule ℂ ℂ))))
    fun h => one_ne_zero (congrArg Subtype.val h)
  exact hi (schwartzSeminorm_of_not_dense _ _ not_dense_bot i _)

/-- For dense `W` the Schwartz topology is Hausdorff: `ρ_1` is the norm, so the seminorms
separate points.
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem t2Space_of_dense (hW : Dense (W : Set H)) : T2Space (W.SchwartzSpace ρ) := by
  have hp : WithSeminorms (W.schwartzSeminorm ρ) := ⟨rfl⟩
  have := hp.topologicalAddGroup
  have : T1Space (W.SchwartzSpace ρ) := hp.T1_of_separating fun f hf => by
    refine ⟨algebraMap ℂ A 1, ?_⟩
    rw [schwartzSeminorm_algebraMap W ρ hW, norm_one, one_mul, norm_ne_zero_iff]
    exact fun h => hf (Subtype.ext h)
  infer_instance

/-- A sound, non-degenerate object: for the scalar action of `ℂ` on the dense `W = ⊤ ⊂ ℂ`,
`ρ_1` is the norm (nonzero off `0`).
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem schwartzSeminorm_one_top :
    ∀ f : (⊤ : Submodule ℂ ℂ).SchwartzSpace (Algebra.ofId ℂ (Module.End ℂ (⊤ : Submodule ℂ ℂ))),
      (⊤ : Submodule ℂ ℂ).schwartzSeminorm (Algebra.ofId ℂ (Module.End ℂ (⊤ : Submodule ℂ ℂ)))
        1 f = ‖((show (⊤ : Submodule ℂ ℂ).schwartzDomain
          (Algebra.ofId ℂ (Module.End ℂ (⊤ : Submodule ℂ ℂ))) from f) : ℂ)‖ := by
  intro f
  have h := schwartzSeminorm_algebraMap (⊤ : Submodule ℂ ℂ)
    (Algebra.ofId ℂ (Module.End ℂ (⊤ : Submodule ℂ ℂ))) (by simp) 1 f
  rwa [map_one, norm_one, one_mul] at h

end DensityEdge

end ClusterAlgebra.SchwartzSanity

namespace ClusterAlgebra.SchwartzSanity

section BasisTopology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Type} [Semiring A] [Algebra ℂ A] (W : Submodule ℂ H) (ρ : A →ₐ[ℂ] Module.End ℂ W)

/-- The Schwartz topology is the topology of the seminorms `ρ_{b_i}` of any basis `b` of `A`:
for `a = Σ_i a_i b_i` one has `Â* f = Σ_i ā_i (b_i)^* f`, so `ρ_a ≤ (Σ_i |a_i|) max_i ρ_{b_i}`
over the support of the coordinates of `a`, and each `ρ_{b_i}` is one of the `ρ_a`. For dense
`W` this is the conjugate linearity of `a ↦ Â* f`; off a dense `W` every `ρ_a` is `0`.
Catalogue: qt-def-schwartz-space-of-an-unbounded-representation. -/
theorem withSeminorms_basis {ι : Type} (b : Module.Basis ι ℂ A) :
    WithSeminorms (fun i => W.schwartzSeminorm ρ (b i)) := by
  have hp : WithSeminorms (W.schwartzSeminorm ρ) := ⟨rfl⟩
  have key (hW : Dense (W : Set H)) (c : A) (f : W.schwartzDomain ρ) (w : W) :
      ⟪W.schwartzAdjoint ρ c f, (w : H)⟫_ℂ = ⟪(f : H), (ρ c w : H)⟫_ℂ :=
    LinearPMap.adjoint_isFormalAdjoint (T := W.schwartzOperator ρ c) hW
      (Submodule.inclusion (iInf_le _ c) f) w
  have hchar (hW : Dense (W : Set H)) (c : A) (f : W.schwartzDomain ρ) (g : H)
      (hg : ∀ w : W, ⟪g, (w : H)⟫_ℂ = ⟪(f : H), (ρ c w : H)⟫_ℂ) :
      W.schwartzAdjoint ρ c f = g := by
    rw [Submodule.schwartzAdjoint, LinearMap.comp_apply]
    exact LinearPMap.adjoint_apply_eq hW _ hg
  have hadd (c c' : A) (f : W.schwartzDomain ρ) :
      W.schwartzAdjoint ρ (c + c') f = W.schwartzAdjoint ρ c f + W.schwartzAdjoint ρ c' f := by
    by_cases hW : Dense (W : Set H)
    · refine hchar hW _ f _ fun w => ?_
      rw [inner_add_left, key hW, key hW, map_add, LinearMap.add_apply, Submodule.coe_add,
        inner_add_right]
    · simp only [schwartzAdjoint_of_not_dense W ρ hW, add_zero]
  have hsmul (z : ℂ) (c : A) (f : W.schwartzDomain ρ) :
      W.schwartzAdjoint ρ (z • c) f = starRingEnd ℂ z • W.schwartzAdjoint ρ c f := by
    by_cases hW : Dense (W : Set H)
    · refine hchar hW _ f _ fun w => ?_
      rw [inner_smul_left, Complex.conj_conj, key hW, map_smul, LinearMap.smul_apply,
        Submodule.coe_smul, inner_smul_right]
    · simp only [schwartzAdjoint_of_not_dense W ρ hW, smul_zero]
  refine hp.congr ?_ ?_
  · refine Seminorm.IsBounded.of_real fun i => ⟨{b i}, 1, fun f => ?_⟩
    rw [Finset.sup_singleton, one_mul]
    exact le_rfl
  · refine Seminorm.IsBounded.of_real fun a =>
      ⟨(b.repr a).support, ∑ i ∈ (b.repr a).support, ‖b.repr a i‖, fun f => ?_⟩
    let g : W.schwartzDomain ρ := f
    let F : A →+ H := AddMonoidHom.mk' (fun c => W.schwartzAdjoint ρ c g) fun c c' => hadd c c' g
    have ha : a = ∑ i ∈ (b.repr a).support, b.repr a i • b i := (b.linearCombination_repr a).symm
    calc W.schwartzSeminorm ρ a (LinearMap.id f) = ‖F a‖ := rfl
      _ = ‖F (∑ i ∈ (b.repr a).support, b.repr a i • b i)‖ := by rw [← ha]
      _ = ‖∑ i ∈ (b.repr a).support,
            starRingEnd ℂ (b.repr a i) • W.schwartzAdjoint ρ (b i) g‖ := by
          rw [map_sum]
          exact congrArg _ (Finset.sum_congr rfl fun i _ => hsmul _ _ _)
      _ ≤ ∑ i ∈ (b.repr a).support, ‖b.repr a i‖ * ‖W.schwartzAdjoint ρ (b i) g‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          rw [norm_smul, Complex.norm_conj]
      _ ≤ ∑ i ∈ (b.repr a).support,
            ‖b.repr a i‖ * ((b.repr a).support.sup fun i => W.schwartzSeminorm ρ (b i)) f := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact Seminorm.le_finset_sup_apply (p := fun i => W.schwartzSeminorm ρ (b i)) (x := f) hi
      _ = _ := (Finset.sum_mul _ _ _).symm

end BasisTopology

end ClusterAlgebra.SchwartzSanity

