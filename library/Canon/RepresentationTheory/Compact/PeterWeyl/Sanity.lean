import Canon.RepresentationTheory.Compact.PeterWeyl
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open MeasureTheory

namespace CompactPeterWeylSanity

/-- The group `ℤˣ = {±1}` with the indiscrete topology. -/
def IndiscreteSign : Type := ℤˣ

instance : Group IndiscreteSign := inferInstanceAs (Group ℤˣ)

instance : TopologicalSpace IndiscreteSign := ⊤

/-- The sign character `u ↦ (u : ℂ) · id` of `ℤˣ` on `ℂ`. -/
def signHom : ℤˣ →* Module.End ℂ ℂ :=
  ((algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp (Units.coeHom ℂ)).comp
    (Units.map (Int.castRingHom ℂ).toMonoidHom)

/-- The sign representation of `{±1}` (indiscrete topology) on `ℂ`. -/
def signRep : Representation ℂ IndiscreteSign ℂ :=
  signHom

/-- The scalar representation `z ↦ z · id` of `ℂˣ` on `ℂ`. -/
def scalarRep : Representation ℂ ℂˣ ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp (Units.coeHom ℂ)

/-- The point mass `δ_a` as a continuous function on a discrete group. -/
def delta {G : Type*} [TopologicalSpace G] [DiscreteTopology G] [DecidableEq G] (a : G) :
    C(G, ℂ) :=
  ⟨fun x => if x = a then 1 else 0, continuous_of_discreteTopology⟩

/-- The Haar probability measure `|G|⁻¹ · count` of a finite group. -/
abbrev unif (G : Type*) [Fintype G] [MeasurableSpace G] : Measure G :=
  (Fintype.card G : NNReal)⁻¹ • Measure.count

/-- Integration against `unif G` is the average. -/
theorem integral_unif {G E : Type*} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (F : G → E) :
    ∫ g, F g ∂(unif G) = (Fintype.card G : ℝ)⁻¹ • ∑ g, F g := by
  rw [integral_smul_nnreal_measure, integral_count, NNReal.smul_def]
  simp

/-- The trivial representation of any topological group is continuous.
Catalogue: nt-def-representation-of-a-topological-group. -/
theorem isContinuous_trivial (G V : Type*) [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module ℂ V] [TopologicalSpace V] : (Representation.trivial ℂ G V).IsContinuous := by
  simpa [Representation.IsContinuous] using continuous_snd

/-- The scalar representation of `ℂˣ` on `ℂ` is continuous.
Catalogue: nt-def-representation-of-a-topological-group. -/
theorem isContinuous_scalarRep : scalarRep.IsContinuous := by
  have : (fun p : ℂˣ × ℂ => scalarRep p.1 p.2) = fun p => (p.1 : ℂ) * p.2 := by
    funext p
    simp [scalarRep, Module.algebraMap_end_apply]
  rw [Representation.IsContinuous, this]
  exact (Units.continuous_val.comp continuous_fst).mul continuous_snd

/-- The sign representation of `{±1}` with the indiscrete topology is not continuous, although
each `ρ(g)` is a continuous map of `ℂ`.
Catalogue: nt-def-representation-of-a-topological-group. -/
theorem not_isContinuous_signRep : ¬ signRep.IsContinuous := by
  intro h
  have hc : Continuous fun u : IndiscreteSign => signRep u 1 :=
    h.comp (continuous_id.prodMk continuous_const)
  rcases (TopologicalSpace.isOpen_top_iff _).1
      (hc.isOpen_preimage {z : ℂ | z ≠ -1} isOpen_ne) with h0 | h1
  · have : (1 : IndiscreteSign) ∈ (fun u : IndiscreteSign => signRep u 1) ⁻¹' {z : ℂ | z ≠ -1} := by
      norm_num
    rw [h0] at this
    exact this
  · have key : ∀ u : ℤˣ, signRep u 1 = ((u : ℤ) : ℂ) := fun u => by
      show signHom u 1 = _
      simp [signHom]
    have h2 : (show IndiscreteSign from (-1 : ℤˣ)) ∈
        (fun u : IndiscreteSign => signRep u 1) ⁻¹' {z : ℂ | z ≠ -1} := h1 ▸ Set.mem_univ _
    exact absurd ((key (-1)).trans (by norm_num)) h2

section Finite

variable {G : Type*} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- For a finite group with Haar probability measure, `(f₁ * f₂)(x) = |G|⁻¹ ∑_g f₁(x g⁻¹) f₂(g)`.
Catalogue: nt-def-group-algebra. -/
theorem groupConvolution_apply_unif (f₁ f₂ : C(G, ℂ)) (x : G) :
    ContinuousMap.groupConvolution (unif G) f₁ f₂ x =
      (Fintype.card G : ℂ)⁻¹ * ∑ g, f₁ (x * g⁻¹) * f₂ g := by
  show ∫ g, f₁ (x * g⁻¹) * f₂ g ∂(unif G) = _
  rw [integral_unif]
  simp [Complex.real_smul]

/-- For a finite group, `C(G)` is `ℂ[G]`: `δ_a * δ_b = |G|⁻¹ δ_{ab}` (under
`f ↦ |G|⁻¹ ∑ f(g) g`, the product `a · b` of `ℂ[G]`, in this order).
Catalogue: nt-def-group-algebra. -/
theorem groupConvolution_delta [DecidableEq G] (a b : G) :
    ContinuousMap.groupConvolution (unif G) (delta a) (delta b) =
      (Fintype.card G : ℂ)⁻¹ • delta (a * b) := by
  ext x
  rw [groupConvolution_apply_unif, Finset.sum_eq_single b (fun g _ hg => by simp [delta, hg])
    (by simp)]
  simp [delta, mul_inv_eq_iff_eq_mul]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [CompleteSpace V]

/-- For a finite group, `π(f) = |G|⁻¹ ∑_g f(g) π(g)`.
Catalogue: nt-def-representation-of-a-group-extended-to-its-group-algebra. -/
theorem integratedForm_unif (ρ : Representation ℂ G V) (f : G → ℂ) :
    ρ.integratedForm (unif G) f = (Fintype.card G : ℂ)⁻¹ • ∑ g, f g • ρ g := by
  ext v
  simp only [Representation.integratedForm, integral_unif]
  simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]

/-- `π(δ_a * δ_b) = π(δ_a) π(δ_b)`: `f ↦ π(f)` is multiplicative on point masses.
Catalogue: nt-def-representation-of-a-group-extended-to-its-group-algebra. -/
theorem integratedForm_groupConvolution_delta [DecidableEq G] (ρ : Representation ℂ G V) (a b : G) :
    ρ.integratedForm (unif G) (ContinuousMap.groupConvolution (unif G) (delta a) (delta b)) =
      ρ.integratedForm (unif G) (delta a) * ρ.integratedForm (unif G) (delta b) := by
  rw [groupConvolution_delta]
  simp [integratedForm_unif, delta, map_mul]

/-- For a finite group, `Θ_π(f) = |G|⁻¹ ∑_g f(g) Θ_π(g)`, i.e. `Θ_π(f) = ∫ f Θ_π`.
Catalogue: nt-def-character-of-a-representation. -/
theorem integratedCharacter_unif (ρ : Representation ℂ G V) (f : G → ℂ) :
    ρ.integratedCharacter (unif G) f = (Fintype.card G : ℂ)⁻¹ * ∑ g, f g * ρ.character g := by
  simp [Representation.integratedCharacter, integratedForm_unif, map_sum,
    Representation.character]

/-- The trivial representation on `V`: `Θ(1) = dim V` (the character counts dimension).
Catalogue: nt-def-character-of-a-representation. -/
theorem integratedCharacter_trivial_one :
    (Representation.trivial ℂ G V).integratedCharacter (unif G) (fun _ => 1) =
      Module.finrank ℂ V := by
  rw [integratedCharacter_unif]
  simp [Representation.character]

/-- The kernel of `δ_a ⊗ δ_b`: `K(x, y) = |G|⁻¹ [x⁻¹ a y = b]`.
Catalogue: nt-def-regular-representation-on-l-2-g. -/
theorem regularKernel_delta [DecidableEq G] (a b x y : G) :
    regularKernel (unif G) (delta a) (delta b) x y =
      (Fintype.card G : ℂ)⁻¹ * if x⁻¹ * a * y = b then 1 else 0 := by
  rw [regularKernel, integral_unif, Finset.sum_eq_single a (fun g _ hg => by simp [delta, hg])
    (by simp)]
  simp [delta, Complex.real_smul]

/-- `δ_a ⊗ δ_b` acts on `L²(G)` by `|G|⁻² (a, b)`.
Catalogue: nt-def-regular-representation-on-l-2-g. -/
theorem regularBimoduleAction_delta [DecidableEq G] [MeasurableMul G] (a b : G)
    (φ : Lp ℂ 2 (unif G)) :
    regularBimoduleAction (unif G) (delta a) (delta b) φ =
      ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) •
        regularRepresentation (unif G) (a, b) φ := by
  unfold regularBimoduleAction
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_unif]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [delta, hx]) (by simp),
    Finset.sum_eq_single b (fun y _ hy => by simp [delta, hy]) (by simp)]
  simp [delta, smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]

end Finite

/-- Translating a point mass: `(a, b) δ_c = δ_{a c b⁻¹}` in `C(G)`.
Catalogue: nt-def-left-and-right-g-finite-continuous-functions-c-g-0. -/
theorem biregular_delta {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [DecidableEq G] (a b c : G) :
    ContinuousMap.biregular (a, b) (delta c) = delta (a * c * b⁻¹) := by
  ext x
  have hx : a⁻¹ * x * b = c ↔ x = a * c * b⁻¹ := by
    constructor <;> rintro rfl <;> group
  simp [ContinuousMap.biregular, delta, hx]

/-- For a finite group every continuous function is left and right `G`-finite.
Catalogue: nt-def-left-and-right-g-finite-continuous-functions-c-g-0. -/
theorem mem_gFinite_of_finite {G : Type*} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] (φ : C(G, ℂ)) : φ ∈ ContinuousMap.gFinite G :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Constants are left and right `G`-finite.
Catalogue: nt-def-left-and-right-g-finite-continuous-functions-c-g-0. -/
theorem const_mem_gFinite (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (c : ℂ) : ContinuousMap.const G c ∈ ContinuousMap.gFinite G := by
  show FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g => ContinuousMap.biregular g _))
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {ContinuousMap.const G c})
    (Submodule.span_mono ?_)
  rintro _ ⟨g, rfl⟩
  simp only [Set.mem_singleton_iff]
  ext
  simp [ContinuousMap.biregular]

/-- Non-instance: on the infinite discrete group `ℤ`, the point mass `δ_0` is not `G`-finite (its
translates `δ_n` are linearly independent).
Catalogue: nt-def-left-and-right-g-finite-continuous-functions-c-g-0. -/
theorem delta_notMem_gFinite : delta (1 : Multiplicative ℤ) ∉ ContinuousMap.gFinite _ := by
  intro h
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g =>
    ContinuousMap.biregular g (delta (1 : Multiplicative ℤ)))) at h
  let e : ℕ → Submodule.span ℂ (Set.range fun g =>
      ContinuousMap.biregular g (delta (1 : Multiplicative ℤ))) :=
    fun n => ⟨_, Submodule.subset_span ⟨(Multiplicative.ofAdd (n : ℤ), 1), rfl⟩⟩
  have hli : LinearIndependent ℂ fun n : ℕ =>
      ContinuousMap.biregular (Multiplicative.ofAdd (n : ℤ), 1) (delta (1 : Multiplicative ℤ)) := by
    refine linearIndependent_iff'.2 fun s c hs i hi => ?_
    have := DFunLike.congr_fun hs (Multiplicative.ofAdd (i : ℤ))
    simpa [ContinuousMap.biregular, delta, inv_mul_eq_one, hi] using this
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) e
    (LinearIndependent.of_comp (Submodule.subtype _) hli)

/-- `f_{v,v*}(g) = f_{v*,v}(g⁻¹)`.
Catalogue: nt-def-matrix-coefficient-2. -/
theorem dualMatrixCoeff_eq {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (v : V) (vstar : Module.Dual ℂ V) (g : G) :
    ρ.dualMatrixCoeff v vstar g = ρ.matrixCoeff vstar v g⁻¹ := by
  simp [Representation.dualMatrixCoeff, Representation.matrixCoeff, Representation.dual_apply,
    Module.Dual.transpose_apply]

/-- The scalar representation of `ℂˣ`: `f_{id,1}(z) = z`.
Catalogue: nt-def-matrix-coefficient-2. -/
theorem matrixCoeff_scalarRep : scalarRep.matrixCoeff LinearMap.id 1 = fun z : ℂˣ => (z : ℂ) := by
  funext z
  simp [Representation.matrixCoeff, scalarRep, Module.algebraMap_end_apply]

/-- The scalar representation of `ℂˣ`: the contragredient coefficient is `f_{1,id}(z) = z⁻¹`.
Catalogue: nt-def-matrix-coefficient-2. -/
theorem dualMatrixCoeff_scalarRep :
    scalarRep.dualMatrixCoeff 1 LinearMap.id = fun z : ℂˣ => ((z⁻¹ : ℂˣ) : ℂ) := by
  funext z
  simp [Representation.dualMatrixCoeff, scalarRep, Representation.dual_apply,
    Module.Dual.transpose_apply, Module.algebraMap_end_apply]

section L2

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G)
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

/-- `((g₁, g₂) φ)(x) = φ(g₁⁻¹ x g₂)` almost everywhere.
Catalogue: nt-def-regular-representation-on-l-2-g. -/
theorem regularRepresentation_ae (g : G × G) (φ : Lp ℂ 2 μ) :
    regularRepresentation μ g φ =ᵐ[μ] fun x => φ (g.1⁻¹ * x * g.2) :=
  Lp.coeFn_compMeasurePreserving φ _

/-- `G × G` acts on `L²(G)` by isometries.
Catalogue: nt-def-regular-representation-on-l-2-g. -/
theorem norm_regularRepresentation (g : G × G) (φ : Lp ℂ 2 μ) :
    ‖regularRepresentation μ g φ‖ = ‖φ‖ :=
  Lp.norm_compMeasurePreserving φ _

/-- On any group with a bi-invariant probability measure (compact or not, discrete or not),
`1 ⊗ 1` fixes the constant function `1` of `L²(G)`.
Catalogue: nt-def-regular-representation-on-l-2-g. -/
theorem regularBimoduleAction_one_const [IsProbabilityMeasure μ] :
    regularBimoduleAction μ (fun _ => 1) (fun _ => 1) (Lp.const 2 μ (1 : ℂ)) =
      Lp.const 2 μ (1 : ℂ) := by
  have h (p : G × G) : regularRepresentation μ p (Lp.const 2 μ (1 : ℂ)) = Lp.const 2 μ 1 := by
    ext1
    have hp := (measurePreserving_mul_right μ p.2).comp (measurePreserving_mul_left μ p.1⁻¹)
    refine (Lp.coeFn_compMeasurePreserving _ hp).trans ?_
    exact (hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const (p := 2) (μ := μ) (c := 1))).trans
      (Lp.coeFn_const (p := 2) (μ := μ) (c := 1)).symm
  simp [regularBimoduleAction, h]

end L2

/-- For `G` abelian with Haar probability measure, `f̃ = f`.
Catalogue: nt-def-orbital-integral-4. -/
theorem orbitalIntegral_of_comm {A : Type*} [CommGroup A] [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (f : A → ℂ) : orbitalIntegral μ f = f := by
  funext g
  simp [orbitalIntegral, mul_comm _ g, inv_mul_cancel_right]

/-- The orbital integral of a class function `f` is `μ(G) f`.
Catalogue: nt-def-orbital-integral-4. -/
theorem orbitalIntegral_of_conj_invariant {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] (f : G → ℂ) (hf : ∀ x g, f (x⁻¹ * g * x) = f g) :
    orbitalIntegral μ f = fun g => (μ.real Set.univ : ℂ) * f g := by
  funext g
  simp [orbitalIntegral, hf, integral_const, RCLike.real_smul_eq_coe_smul (K := ℂ)]

end CompactPeterWeylSanity
