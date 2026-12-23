import Canon.RepresentationTheory.Smooth.Admissible
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.RingTheory.SimpleModule.Rank

open MeasureTheory

universe u

variable {G : Type u}

/-- On a compact group the constant function `1` is smooth and compactly supported. -/
theorem one_mem_smoothCompactSupport [TopologicalSpace G] [CompactSpace G] :
    (1 : G → ℂ) ∈ smoothCompactSupport G :=
  ⟨IsLocallyConstant.const 1, HasCompactSupport.of_compactSpace _⟩

/-- On an infinite discrete group the constant function `1` is not compactly supported. -/
theorem one_not_mem_smoothCompactSupport [TopologicalSpace G] [DiscreteTopology G] [Infinite G] :
    (1 : G → ℂ) ∉ smoothCompactSupport G := by
  rintro ⟨-, h⟩
  have hs : tsupport (1 : G → ℂ) = Set.univ := by
    simp [tsupport, Function.support_one]
  rw [HasCompactSupport, hs] at h
  exact Set.infinite_univ (h.finite_of_discrete)

/-- Against the Dirac mass at `a`, `(f * h)(g) = f(a) h(a⁻¹ g)`. -/
theorem heckeConvolution_dirac [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (a : G) (f h : G → ℂ) (g : G) :
    heckeConvolution (Measure.dirac a) f h g = f a * h (a⁻¹ * g) := by
  simp [heckeConvolution, integral_dirac]

section Finite

variable [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- Under counting measure on a finite group, `(f * h)(g) = ∑ₓ f(x) h(x⁻¹ g)`. -/
theorem heckeConvolution_count_apply (f h : G → ℂ) (g : G) :
    heckeConvolution Measure.count f h g = ∑ x, f x * h (x⁻¹ * g) := by
  simp [heckeConvolution]

/-- Under counting measure on a finite group, point indicators multiply as in the group algebra:
`δ_a * δ_b = δ_{ab}`. -/
theorem heckeConvolution_count_indicator_singleton (a b : G) :
    heckeConvolution Measure.count (({a} : Set G).indicator 1) (({b} : Set G).indicator 1) =
      ({a * b} : Set G).indicator 1 := by
  funext g
  rw [heckeConvolution_count_apply, Finset.sum_eq_single a]
  · by_cases hg : g = a * b
    · subst hg
      simp
    · have hb : a⁻¹ * g ≠ b := fun h => hg (by rw [← h, mul_inv_cancel_left])
      simp [hg, hb]
  · intro x _ hx
    simp [hx]
  · simp

/-- Under counting measure, `δ_1` is a left identity for convolution. -/
theorem heckeConvolution_count_indicator_one_left (f : G → ℂ) :
    heckeConvolution Measure.count (({1} : Set G).indicator 1) f = f := by
  funext g
  rw [heckeConvolution_count_apply, Finset.sum_eq_single 1]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

/-- Under counting measure, `δ_1` is a right identity for convolution. -/
theorem heckeConvolution_count_indicator_one_right (f : G → ℂ) :
    heckeConvolution Measure.count f (({1} : Set G).indicator 1) = f := by
  funext g
  rw [heckeConvolution_count_apply, Finset.sum_eq_single g]
  · simp
  · intro x _ hx
    simp [inv_mul_eq_one, hx]
  · simp

omit [Fintype G] in
/-- Under counting measure, `e_1 = δ_1`. -/
theorem heckeIdempotent_count_bot :
    heckeIdempotent Measure.count (⊥ : Subgroup G) = ({1} : Set G).indicator 1 := by
  simp [heckeIdempotent, Measure.real]

/-- Under counting measure, `C_c^∞(G//1) = C_c^∞(G)`. -/
theorem heckeBiInvariant_count_bot [TopologicalSpace G] :
    heckeBiInvariant Measure.count (⊥ : Subgroup G) = (smoothCompactSupport G : Set (G → ℂ)) := by
  simp only [heckeBiInvariant, heckeIdempotent_count_bot, heckeConvolution_count_indicator_one_left,
    heckeConvolution_count_indicator_one_right, Set.image_id']

end Finite

section Group

variable [Group G]

/-- `1_γ(γ) = 1`. -/
theorem doubleCosetIndicator_self (K : Subgroup G) (γ : G) :
    doubleCosetIndicator K γ γ = 1 := by
  simp [doubleCosetIndicator, Set.indicator_of_mem (DoubleCoset.mem_doubleCoset_self K K γ)]

/-- For `K = 1`, `1_γ` vanishes away from `γ`. -/
theorem doubleCosetIndicator_bot (γ g : G) (hg : g ≠ γ) :
    doubleCosetIndicator (⊥ : Subgroup G) γ g = 0 := by
  refine Set.indicator_of_notMem (fun h => hg ?_) _
  obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.mem_doubleCoset.1 h
  simp_all

/-- For `K = G`, `1_γ` is the constant function `1`. -/
theorem doubleCosetIndicator_top (γ g : G) :
    doubleCosetIndicator (⊤ : Subgroup G) γ g = 1 := by
  refine Set.indicator_of_mem
    (DoubleCoset.mem_doubleCoset.2 ⟨g * γ⁻¹, by simp, 1, by simp, ?_⟩) _
  simp

/-- `e_K(1) = meas(K)⁻¹`. -/
theorem heckeIdempotent_one [MeasurableSpace G] (μ : Measure G) (K : Subgroup G) :
    heckeIdempotent μ K 1 = (μ.real (K : Set G) : ℂ)⁻¹ := by
  simp [heckeIdempotent]

/-- `e_K` vanishes off `K`. -/
theorem heckeIdempotent_of_notMem [MeasurableSpace G] (μ : Measure G) (K : Subgroup G) (g : G)
    (hg : g ∉ K) : heckeIdempotent μ K g = 0 := by
  simp [heckeIdempotent, Set.indicator_of_notMem (show g ∉ (K : Set G) from hg)]

/-- For a probability Haar measure, `e_G` is the constant function `1`. -/
theorem heckeIdempotent_top [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] :
    heckeIdempotent μ ⊤ = 1 := by
  funext g
  simp [heckeIdempotent, Measure.real]

/-- `0 ∈ C_c^∞(G//K)`. -/
theorem zero_mem_heckeBiInvariant [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)
    (K : Subgroup G) : (0 : G → ℂ) ∈ heckeBiInvariant μ K :=
  ⟨0, (smoothCompactSupport G).zero_mem, by funext g; simp [heckeConvolution]⟩

/-- For a probability measure on a compact group, `C_c^∞(G//G)` is the space of constant
functions. -/
theorem heckeBiInvariant_top [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] :
    heckeBiInvariant μ (⊤ : Subgroup G) = Set.range (fun c : ℂ => fun _ : G => c) := by
  ext F
  simp only [heckeBiInvariant, heckeIdempotent_top]
  constructor
  · rintro ⟨f, -, rfl⟩
    exact ⟨∫ x, ∫ y, f (y⁻¹ * x) ∂μ ∂μ, funext fun g => by simp⟩
  · rintro ⟨c, rfl⟩
    exact ⟨fun _ => c, ⟨IsLocallyConstant.const c, HasCompactSupport.of_compactSpace _⟩,
      funext fun g => by simp⟩

end Group

/-- A module over a unital ring is nondegenerate (`m = 1 • m`). -/
theorem Module.isNondegenerate_smul (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Module.IsNondegenerate (fun (r : R) (m : M) => r • m) :=
  eq_top_iff.2 fun m _ => AddSubmonoid.subset_closure ⟨(1, m), one_smul R m⟩

/-- The zero action on `ℂ` is not nondegenerate. -/
theorem Module.not_isNondegenerate_zero (A : Type*) :
    ¬ Module.IsNondegenerate (fun (_ : A) (_ : ℂ) => (0 : ℂ)) := by
  intro h
  have h1 : (1 : ℂ) ∈ AddSubmonoid.closure (Set.range fun p : A × ℂ => (0 : ℂ)) := by
    unfold Module.IsNondegenerate at h; rw [h]; trivial
  have h0 : Set.range (fun _ : A × ℂ => (0 : ℂ)) ⊆ (⊥ : AddSubmonoid ℂ) := by
    rintro _ ⟨_, rfl⟩; exact AddSubmonoid.zero_mem _
  have := AddSubmonoid.closure_le.2 h0 h1
  simp at this

section Hecke

variable [Group G] [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)

/-- The zero representation of `C_c^∞(G)` on `V`. -/
def zeroHeckeRepresentation (V : Type*) [AddCommGroup V] [Module ℂ V] :
    HeckeRepresentation μ V where
  act := 0
  map_conv _ _ _ := by simp

variable [IsTopologicalGroup G]

/-- The zero representation has no nonzero `K`-fixed vectors. -/
theorem fixedVectors_zeroHeckeRepresentation (V : Type*) [AddCommGroup V] [Module ℂ V]
    (K : Subgroup G) (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) :
    (zeroHeckeRepresentation μ V).fixedVectors K hc ho = ⊥ := by
  simp [HeckeRepresentation.fixedVectors, zeroHeckeRepresentation]

/-- The zero representation on the zero space is admissible. -/
theorem isAdmissible_zero_punit : (zeroHeckeRepresentation μ PUnit.{1}).IsAdmissible := by
  refine ⟨Subsingleton.elim _ _, fun K hc ho => ?_⟩
  infer_instance

/-- The zero representation on `ℂ` is not admissible (it is degenerate). -/
theorem not_isAdmissible_zero_complex : ¬ (zeroHeckeRepresentation μ ℂ).IsAdmissible := by
  rintro ⟨h, -⟩
  exact Module.not_isNondegenerate_zero _ (by simpa [zeroHeckeRepresentation] using h)

/-- On a finite-dimensional space, admissible is the same as nondegenerate. -/
theorem HeckeRepresentation.isAdmissible_iff_of_finiteDimensional {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (π : HeckeRepresentation μ V) :
    π.IsAdmissible ↔
      Module.IsNondegenerate (fun (f : smoothCompactSupport G) (v : V) => π.act f v) :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ => inferInstance⟩⟩

end Hecke

section Augmentation

variable [Group G] [Fintype G] [TopologicalSpace G] [MeasurableSpace G]
  [MeasurableSingletonClass G]

/-- The augmentation character `π(f) = (∑_g f(g)) · id` of `C_c^∞(G)` on `ℂ`, for a finite group
under counting measure. -/
noncomputable def augmentationHeckeRepresentation :
    HeckeRepresentation (Measure.count : Measure G) ℂ where
  act :=
    { toFun := fun f => (∑ g, (f : G → ℂ) g) • 1
      map_add' := fun f h => by simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun c f => by simp [← Finset.mul_sum, mul_smul] }
  map_conv f h hfh := by
    have hsum : ∑ g, heckeConvolution Measure.count (f : G → ℂ) h g =
        (∑ g, (f : G → ℂ) g) * ∑ g, (h : G → ℂ) g := by
      simp only [heckeConvolution_count_apply]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun _ => rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hsum, smul_mul_smul_comm, mul_one]

/-- For a finite discrete group under counting
measure, the augmentation character is an admissible Hecke representation. -/
theorem isAdmissible_augmentationHeckeRepresentation [DiscreteTopology G] :
    (augmentationHeckeRepresentation (G := G)).IsAdmissible := by
  refine ⟨eq_top_iff.2 fun v _ => AddSubmonoid.subset_closure
    ⟨(⟨({1} : Set G).indicator 1,
      IsLocallyConstant.of_discrete _, HasCompactSupport.of_compactSpace _⟩, v), ?_⟩,
    fun _ _ _ => inferInstance⟩
  have h1 : ∑ x, ({1} : Set G).indicator (1 : G → ℂ) x = 1 := by
    rw [Fintype.sum_eq_single (f := fun x => ({1} : Set G).indicator (1 : G → ℂ) x) (1 : G)
      fun x hx => Set.indicator_of_notMem (show x ∉ ({1} : Set G) from hx) _]
    simp
  simp [augmentationHeckeRepresentation, h1]

/-- The augmentation action `π(f) = (∑_g f(g)) · id` of `C_c^∞(G)` on an arbitrary `V`, for a
finite group under counting measure (a helper; `augmentationHeckeRepresentation` is `V = ℂ`). -/
noncomputable def augmentationHeckeRepresentationOn (V : Type*) [AddCommGroup V] [Module ℂ V] :
    HeckeRepresentation (Measure.count : Measure G) V where
  act :=
    { toFun := fun f => (∑ g, (f : G → ℂ) g) • 1
      map_add' := fun f h => by simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun c f => by simp [← Finset.mul_sum, mul_smul] }
  map_conv f h hfh := by
    have hsum : ∑ g, heckeConvolution Measure.count (f : G → ℂ) h g =
        (∑ g, (f : G → ℂ) g) * ∑ g, (h : G → ℂ) g := by
      simp only [heckeConvolution_count_apply]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun _ => rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hsum, smul_mul_smul_comm, mul_one]

/-- Must fail, the finiteness clause alone: for a finite discrete group under counting measure, the
augmentation action on the infinite-dimensional `ℕ →₀ ℂ` is nondegenerate (`π(δ_1) = id`) but not
admissible, since `V^G = π(1_G) V = V`. -/
theorem isNondegenerate_and_not_isAdmissible_augmentationHeckeRepresentationOn_finsupp
    [DiscreteTopology G] :
    Module.IsNondegenerate (fun (f : smoothCompactSupport G) (v : ℕ →₀ ℂ) =>
        (augmentationHeckeRepresentationOn (G := G) (ℕ →₀ ℂ)).act f v) ∧
      ¬ (augmentationHeckeRepresentationOn (G := G) (ℕ →₀ ℂ)).IsAdmissible := by
  have hδ : ∑ x, ({1} : Set G).indicator (1 : G → ℂ) x = 1 := by
    rw [Fintype.sum_eq_single (f := fun x => ({1} : Set G).indicator (1 : G → ℂ) x) (1 : G)
      fun x hx => Set.indicator_of_notMem (show x ∉ ({1} : Set G) from hx) _]
    simp
  let δ : smoothCompactSupport G :=
    ⟨({1} : Set G).indicator 1, IsLocallyConstant.of_discrete _,
      HasCompactSupport.of_compactSpace _⟩
  have hact : (augmentationHeckeRepresentationOn (G := G) (ℕ →₀ ℂ)).act δ = 1 := by
    simp [augmentationHeckeRepresentationOn, δ, hδ]
  refine ⟨eq_top_iff.2 fun v _ => AddSubmonoid.subset_closure ⟨(δ, v), by simp [hact]⟩, ?_⟩
  rintro ⟨-, hfin⟩
  have hc : IsCompact ((⊤ : Subgroup G) : Set G) := by simp
  have ho : IsOpen ((⊤ : Subgroup G) : Set G) := by simp
  have h1 := hfin ⊤ hc ho
  have hne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have htop : (augmentationHeckeRepresentationOn (G := G) (ℕ →₀ ℂ)).fixedVectors ⊤ hc ho = ⊤ := by
    refine eq_top_iff.2 fun v _ => ⟨(Fintype.card G : ℂ)⁻¹ • v, ?_⟩
    simp [augmentationHeckeRepresentationOn, Subgroup.heckeIndicator, smul_smul, hne]
  rw [htop] at h1
  have : Module.Finite ℂ (ℕ →₀ ℂ) := Module.Finite.equiv Submodule.topEquiv
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
  exact not_finite ℕ

end Augmentation

namespace HeckeRepresentation

/-- The symmetric group `S₃` with the discrete topology and the discrete σ-algebra (the carrier of
the model below). -/
def SymThree : Type := Equiv.Perm (Fin 3)

instance : Group SymThree := inferInstanceAs (Group (Equiv.Perm (Fin 3)))

instance : Fintype SymThree := inferInstanceAs (Fintype (Equiv.Perm (Fin 3)))

instance : TopologicalSpace SymThree := ⊥

instance : DiscreteTopology SymThree := ⟨rfl⟩

instance : MeasurableSpace SymThree := ⊤

instance : MeasurableSingletonClass SymThree := ⟨fun _ => trivial⟩

/-- An example of a `HeckeRepresentation`: the augmentation character
`π(f) = (∑_{g ∈ S₃} f(g)) · id` of `C_c^∞(S₃)`, convolution against counting measure (a Haar
measure of the discrete group `S₃`), on `ℂ`. -/
noncomputable def augmentationSymThree :
    HeckeRepresentation (Measure.count : Measure SymThree) ℂ :=
  augmentationHeckeRepresentation

/-- The model is admissible, in particular nondegenerate. -/
theorem isAdmissible_augmentationSymThree : augmentationSymThree.IsAdmissible :=
  isAdmissible_augmentationHeckeRepresentation

/-- The model is not the zero representation. -/
theorem augmentationSymThree_act_ne_zero : augmentationSymThree.act ≠ 0 := by
  intro h
  have := isAdmissible_augmentationSymThree.1
  rw [h] at this
  exact Module.not_isNondegenerate_zero _ (by simpa using this)

/-- Test of `HeckeRepresentation.IsAdmissible` where only the finiteness clause decides: the
augmentation action of `C_c^∞(S₃)` (counting measure) on `ℕ →₀ ℂ` is nondegenerate but not
admissible, since `V^{S₃} = V` is infinite-dimensional. -/
theorem not_isAdmissible_augmentationSymThree_finsupp :
    ¬ (augmentationHeckeRepresentationOn (G := SymThree) (ℕ →₀ ℂ)).IsAdmissible :=
  isNondegenerate_and_not_isAdmissible_augmentationHeckeRepresentationOn_finsupp.2

end HeckeRepresentation

/-- For the trivial one-dimensional representation, `1_σ = meas(K)⁻¹`. -/
theorem fundamentalIdempotent_trivial {K : Type*} [Group K] [MeasurableSpace K] (μ : Measure K)
    (k : K) :
    fundamentalIdempotent μ (Representation.trivial ℂ K ℂ) k = (μ.real Set.univ : ℂ)⁻¹ := by
  simp [fundamentalIdempotent, Representation.trivial, LinearMap.trace_one]

/-- `1_σ(1) = d(σ)² / meas(K)`. -/
theorem fundamentalIdempotent_one {K W : Type*} [Group K] [MeasurableSpace K] (μ : Measure K)
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (σ : Representation ℂ K W) :
    fundamentalIdempotent μ σ 1 =
      (Module.finrank ℂ W : ℂ) ^ 2 / (μ.real Set.univ : ℂ) := by
  simp [fundamentalIdempotent, LinearMap.trace_one]
  ring

/-- Must fail, documented: for the REDUCIBLE `σ = 1 ⊕ 1` (the trivial representation of the trivial
group on `ℂ²`) under counting measure, `1_σ = 4` and `1_σ * 1_σ = 16`, so `1_σ` is not idempotent.
This is why the notion is restricted to irreducible `σ`; on reducible `σ` the value is junk. -/
theorem fundamentalIdempotent_not_idem_reducible :
    heckeConvolution (Measure.count : Measure Unit)
        (fundamentalIdempotent Measure.count (Representation.trivial ℂ Unit (Fin 2 → ℂ)))
        (fundamentalIdempotent Measure.count (Representation.trivial ℂ Unit (Fin 2 → ℂ))) ≠
      fundamentalIdempotent Measure.count (Representation.trivial ℂ Unit (Fin 2 → ℂ)) := by
  intro h
  have h1 := congrFun h ()
  simp [heckeConvolution, fundamentalIdempotent, MeasureTheory.mconvolution] at h1
  norm_num at h1

section ZModThree

/-- The discrete σ-algebra on `Multiplicative (ZMod 3)` (a helper, a local instance below). -/
abbrev zmodThreeMeasurableSpace : MeasurableSpace (Multiplicative (ZMod 3)) := ⊤

attribute [local instance] zmodThreeMeasurableSpace

instance zmodThreeMeasurableSingletonClass :
    @MeasurableSingletonClass (Multiplicative (ZMod 3)) ⊤ := ⟨fun _ => trivial⟩

/-- The primitive character `g ↦ ζ₃^g` (`ζ₃ = exp(2πi/3)`) of `Multiplicative (ZMod 3)`, as a
one-dimensional representation on `ℂ`. -/
noncomputable def zmodThreeCharRep : Representation ℂ (Multiplicative (ZMod 3)) ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp (ZMod.stdAddChar (N := 3)).toMonoidHom

/-- For the primitive character `χ` of `ℤ/3` under counting measure, `1_χ(g) = χ(g⁻¹)/3`. -/
theorem fundamentalIdempotent_zmodThreeCharRep (g : Multiplicative (ZMod 3)) :
    fundamentalIdempotent Measure.count zmodThreeCharRep g =
      ZMod.stdAddChar (-Multiplicative.toAdd g) / 3 := by
  have h3 : (Measure.count : Measure (Multiplicative (ZMod 3))).real Set.univ = 3 := by
    simp [Measure.real]
  simp [fundamentalIdempotent, zmodThreeCharRep, h3, Algebra.algebraMap_eq_smul_one]
  ring

/-- At the generator `g = 1` of `ℤ/3`, `1_χ(g) = χ(g⁻¹)/3 = exp(4πi/3)/3 = ζ₃²/3`
(the convention `χ(k)` would give `ζ₃/3`; the fallback is `0`). -/
theorem fundamentalIdempotent_zmodThreeCharRep_ofAdd_one :
    fundamentalIdempotent Measure.count zmodThreeCharRep (Multiplicative.ofAdd 1) =
      Complex.exp (2 * Real.pi * Complex.I * 2 / 3) / 3 := by
  rw [fundamentalIdempotent_zmodThreeCharRep, show -Multiplicative.toAdd (Multiplicative.ofAdd
    (1 : ZMod 3)) = ((2 : ℤ) : ZMod 3) by decide, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

/-- `1_σ(k)` uses `χ_σ(k⁻¹)`, not `χ_σ(k)`: at the generator of `ℤ/3`, `1_χ(g) ≠ χ(g)/3`. -/
theorem fundamentalIdempotent_zmodThreeCharRep_ne :
    fundamentalIdempotent Measure.count zmodThreeCharRep (Multiplicative.ofAdd 1) ≠
      LinearMap.trace ℂ ℂ (zmodThreeCharRep (Multiplicative.ofAdd 1)) / 3 := by
  rw [fundamentalIdempotent_zmodThreeCharRep]
  simp only [zmodThreeCharRep, MonoidHom.coe_comp, Function.comp_apply, AddChar.toMonoidHom_apply,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Algebra.algebraMap_eq_smul_one,
    map_smul, LinearMap.trace_one, toAdd_ofAdd]
  intro h
  have := ZMod.injective_stdAddChar (N := 3) (by simpa using h)
  exact absurd this (by decide)

/-- For the nontrivial one-dimensional `χ` of `ℤ/3` under counting measure, `1_χ * 1_χ = 1_χ`. -/
theorem fundamentalIdempotent_zmodThreeCharRep_idem :
    heckeConvolution Measure.count (fundamentalIdempotent Measure.count zmodThreeCharRep)
        (fundamentalIdempotent Measure.count zmodThreeCharRep) =
      fundamentalIdempotent Measure.count zmodThreeCharRep := by
  funext g
  rw [heckeConvolution_count_apply]
  simp only [fundamentalIdempotent_zmodThreeCharRep, toAdd_mul, toAdd_inv]
  have : ∀ x : Multiplicative (ZMod 3),
      ZMod.stdAddChar (-Multiplicative.toAdd x) / 3 *
        (ZMod.stdAddChar (-(-Multiplicative.toAdd x + Multiplicative.toAdd g)) / 3) =
      ZMod.stdAddChar (-Multiplicative.toAdd g) / 9 := by
    intro x
    rw [div_mul_div_comm, ← AddChar.map_add_eq_mul]
    norm_num
  simp only [this, Finset.sum_const, Finset.card_univ]
  simp
  ring

end ZModThree

variable [Group G] [TopologicalSpace G]

/-- In a compact group, the whole group is the maximal compact subgroup. -/
theorem Subgroup.isMaximalCompact_top [CompactSpace G] : (⊤ : Subgroup G).IsMaximalCompact :=
  ⟨by simpa using isCompact_univ, fun _ _ h => top_le_iff.1 h⟩

/-- In a nontrivial compact group, the trivial subgroup is not maximal compact. -/
theorem Subgroup.not_isMaximalCompact_bot [CompactSpace G] [Nontrivial G] :
    ¬ (⊥ : Subgroup G).IsMaximalCompact := fun h =>
  bot_ne_top (h.2 ⊤ (by simpa using isCompact_univ) bot_le).symm

/-- With the indiscrete topology, the only open subgroup is `G`. -/
theorem Subgroup.eq_top_of_isOpen_of_indiscrete [IndiscreteTopology G] {K : Subgroup G}
    (hK : IsOpen (K : Set G)) : K = ⊤ := by
  have hne : (K : Set G) ≠ ∅ := Set.nonempty_iff_ne_empty.1 ⟨1, K.one_mem⟩
  exact SetLike.coe_injective (((IndiscreteTopology.isOpen_iff _).1 hK).resolve_left hne)

/-- A discrete group is in Casselman's regime: `{1}` is a compact open subgroup. -/
theorem Subgroup.compactOpenBasis_of_discrete [DiscreteTopology G] :
    Subgroup.CompactOpenBasis G := by
  rw [Subgroup.CompactOpenBasis, nhds_discrete]
  refine ⟨fun t => ⟨fun ht => ⟨⊥, ⟨isOpen_discrete _, ?_⟩, ?_⟩, fun ⟨K, _, hK⟩ => hK K.one_mem⟩⟩
  · simp
  · simpa using ht

/-- The trivial group is in Casselman's regime, whatever its topology. -/
theorem Subgroup.compactOpenBasis_of_subsingleton [Subsingleton G] :
    Subgroup.CompactOpenBasis G := by
  refine ⟨fun t => ⟨fun ht => ⟨⊤, ⟨isOpen_univ, ?_⟩, fun g _ => ?_⟩, fun ⟨K, ⟨hK, _⟩, hKt⟩ =>
    Filter.mem_of_superset (hK.mem_nhds K.one_mem) hKt⟩⟩
  · simp
  · exact Subsingleton.elim (1 : G) g ▸ mem_of_mem_nhds ht

/-- `ℝ` is not in Casselman's regime: its only open subgroup is `ℝ` itself (`ℝ` is connected),
which is not compact. -/
theorem Subgroup.not_compactOpenBasis_multiplicative_real :
    ¬ Subgroup.CompactOpenBasis (Multiplicative ℝ) := by
  intro h
  obtain ⟨K, ⟨ho, hc⟩, -⟩ := h.mem_iff.1 Filter.univ_mem
  have : ConnectedSpace (Multiplicative ℝ) := inferInstanceAs (ConnectedSpace ℝ)
  have hK : (K : Set (Multiplicative ℝ)) = Set.univ :=
    IsClopen.eq_univ ⟨K.isClosed_of_isOpen ho, ho⟩ ⟨1, K.one_mem⟩
  rw [hK] at hc
  exact noncompact_univ _ hc

namespace Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The trivial representation is smooth. -/
theorem isSmooth_trivial : (Representation.trivial ℂ G V).IsSmooth :=
  fun _ => ⟨⊤, isOpen_univ, fun _ _ => rfl⟩

/-- With the indiscrete topology, smooth means trivial. -/
theorem isSmooth_iff_of_indiscrete [IndiscreteTopology G] (ρ : Representation ℂ G V) :
    ρ.IsSmooth ↔ ∀ g v, ρ g v = v := by
  refine ⟨fun h g v => ?_, fun h v => ⟨⊤, isOpen_univ, fun k _ => h k v⟩⟩
  obtain ⟨K, hK, hv⟩ := h v
  exact hv g (Subgroup.eq_top_of_isOpen_of_indiscrete hK ▸ Subgroup.mem_top g)

/-- A representation of an indiscrete group that moves some vector is not smooth. -/
theorem not_isSmooth_of_indiscrete [IndiscreteTopology G] (ρ : Representation ℂ G V) {g : G}
    {v : V} (h : ρ g v ≠ v) : ¬ ρ.IsSmooth :=
  fun hs => h ((isSmooth_iff_of_indiscrete ρ).1 hs g v)

/-- For `G` in Casselman's regime, the trivial representation on `ℂ` is admissible. -/
theorem isAdmissible_trivial_complex (hG : Subgroup.CompactOpenBasis G) :
    (Representation.trivial ℂ G ℂ).IsAdmissible :=
  ⟨⟨hG, isSmooth_trivial⟩, fun _ _ _ => inferInstance⟩

/-- For every topological group `G`, the trivial representation on the infinite-dimensional
`ℕ →₀ ℂ` is not admissible. Outside Casselman's regime the regime clause fails; inside it a
compact open `K` exists, and `V^K = V`. -/
theorem not_isAdmissible_trivial_finsupp :
    ¬ Representation.IsAdmissible (Representation.trivial ℂ G (ℕ →₀ ℂ)) := by
  rintro ⟨⟨hG, -⟩, h⟩
  obtain ⟨K, ⟨ho, hc⟩, -⟩ := hG.mem_iff.1 Filter.univ_mem
  have hfin := h K hc ho
  have htop : Representation.invariants
      ((Representation.trivial ℂ G (ℕ →₀ ℂ)).comp K.subtype) = ⊤ :=
    eq_top_iff.2 fun v _ => (mem_invariants _ v).2 fun _ => rfl
  rw [htop] at hfin
  have : Module.Finite ℂ (ℕ →₀ ℂ) := Module.Finite.equiv Submodule.topEquiv
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
  exact not_finite ℕ

/-- The refuting case: for `G = Multiplicative ℝ`, which has no compact open subgroup, the
trivial representation on `ℕ →₀ ℂ` is not admissible. -/
theorem not_isAdmissible_trivial_finsupp_multiplicative_real :
    ¬ (Representation.trivial ℂ (Multiplicative ℝ) (ℕ →₀ ℂ)).IsAdmissible :=
  not_isAdmissible_trivial_finsupp

/-- For a compact group, the trivial representation on an infinite-dimensional space is not
admissible (`V^G = V`). -/
theorem not_isAdmissible_trivial_of_compact [CompactSpace G] (hV : ¬ FiniteDimensional ℂ V) :
    ¬ (Representation.trivial ℂ G V).IsAdmissible := by
  rintro ⟨-, h⟩
  have hfin := h ⊤ (by simpa using isCompact_univ) (by simp)
  have htop : Representation.invariants
      ((Representation.trivial ℂ G V).comp (⊤ : Subgroup G).subtype) = ⊤ :=
    eq_top_iff.2 fun v _ => (mem_invariants _ v).2 fun _ => rfl
  rw [htop] at hfin
  exact hV (Module.Finite.equiv Submodule.topEquiv)

/-- For a discrete group, every linear form is smooth. -/
theorem smoothDual_eq_top_of_discrete [DiscreteTopology G] (ρ : Representation ℂ G V) :
    ρ.smoothDual = ⊤ :=
  eq_top_iff.2 fun _ _ => ⟨⊥, isOpen_discrete _, fun k hk => by
    rw [Subgroup.mem_bot.1 hk, map_one]; rfl⟩

/-- With the indiscrete topology, the smooth dual is the space of `G`-invariant linear forms. -/
theorem mem_smoothDual_iff_of_indiscrete [IndiscreteTopology G] (ρ : Representation ℂ G V)
    (l : Module.Dual ℂ V) : l ∈ ρ.smoothDual ↔ ∀ g, ρ.dual g l = l := by
  refine ⟨fun ⟨K, hK, hl⟩ g => ?_, fun h => ⟨⊤, isOpen_univ, fun k _ => h k⟩⟩
  exact hl g (Subgroup.eq_top_of_isOpen_of_indiscrete hK ▸ Subgroup.mem_top g)

/-- With the indiscrete topology, a linear form moved by `G` is not smooth, so the smooth dual is a
proper subspace. -/
theorem smoothDual_ne_top_of_indiscrete [IndiscreteTopology G] (ρ : Representation ℂ G V)
    {g : G} {l : Module.Dual ℂ V} (h : ρ.dual g l ≠ l) : ρ.smoothDual ≠ ⊤ := fun htop =>
  h ((mem_smoothDual_iff_of_indiscrete ρ l).1 (htop ▸ Submodule.mem_top) g)

/-- Every linear form on the smooth dual is invariant under the trivial subgroup. -/
theorem smoothDualInvariantForms_bot (ρ : Representation ℂ G V) :
    ρ.smoothDualInvariantForms ⊥ = ⊤ := by
  refine eq_top_iff.2 fun ℓ _ h hh l hl => ?_
  obtain rfl := Subgroup.mem_bot.1 hh
  congr 1
  exact Subtype.ext (show ρ.dual 1 l = l by rw [map_one]; rfl)

/-- If some `h ∈ H` moves a vector `l` of the smooth dual (within the smooth dual), not every linear
form on the smooth dual is `H`-invariant. -/
theorem smoothDualInvariantForms_ne_top (ρ : Representation ℂ G V) {H : Subgroup G} {h : G}
    (hh : h ∈ H) (l : ρ.smoothDual) (hl : ρ.dual h l ∈ ρ.smoothDual) (hne : ρ.dual h l ≠ l) :
    ρ.smoothDualInvariantForms H ≠ ⊤ := by
  intro htop
  have hu : (⟨_, hl⟩ - l : ρ.smoothDual) ≠ 0 := fun h0 =>
    hne (sub_eq_zero.1 (congrArg Subtype.val h0))
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℂ _).1 hu)
  have hmem : φ ∈ ρ.smoothDualInvariantForms H := htop ▸ Submodule.mem_top
  exact hφ (by rw [map_sub, hmem h hh l hl, sub_self])

/-- The trivial representation has central character `1`. -/
theorem isCentralCharacter_trivial : (Representation.trivial ℂ G V).IsCentralCharacter 1 :=
  ⟨continuous_const, fun _ => by simp [Representation.trivial]⟩

/-- On a nonzero space, the central character is unique. -/
theorem IsCentralCharacter.unique [Nontrivial V] {ρ : Representation ℂ G V}
    {ω ω' : Subgroup.center G →* ℂˣ} (h : ρ.IsCentralCharacter ω)
    (h' : ρ.IsCentralCharacter ω') : ω = ω' := by
  ext z
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have := congrArg (fun T => T v) ((h.2 z).symm.trans (h'.2 z))
  simp only [LinearMap.smul_apply, Module.End.one_apply] at this
  exact smul_left_injective ℂ hv this

/-- The trivial representation on `ℂ` admits no central character other than `1`. -/
theorem not_isCentralCharacter_trivial (ω : Subgroup.center G →* ℂˣ) (hω : ω ≠ 1) :
    ¬ (Representation.trivial ℂ G ℂ).IsCentralCharacter ω := fun h =>
  hω (h.unique isCentralCharacter_trivial)

end Representation

/-- A Gelfand pair subgroup is closed: a non-closed subgroup is not a Gelfand pair. -/
theorem Subgroup.not_isGelfandPair_of_not_isClosed {H : Subgroup G}
    (h : ¬ IsClosed (H : Set G)) : ¬ H.IsGelfandPair :=
  fun hg => h hg.2.1

/-- In a nontrivial group with the indiscrete topology, `{1}` is not closed, so `(G, 1)` is not a
Gelfand pair. -/
theorem Subgroup.not_isGelfandPair_bot_of_indiscrete [IndiscreteTopology G] [Nontrivial G] :
    ¬ (⊥ : Subgroup G).IsGelfandPair := by
  refine Subgroup.not_isGelfandPair_of_not_isClosed fun hc => ?_
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  rcases (IndiscreteTopology.isClosed_iff _).1 hc with h | h
  · exact (Set.nonempty_iff_ne_empty.1 ⟨1, Subgroup.one_mem _⟩) h
  · exact hg (Subgroup.mem_bot.1 (show g ∈ ((⊥ : Subgroup G) : Set G) from h ▸ Set.mem_univ g))

omit [TopologicalSpace G] in
/-- For a trivial group, every irreducible representation is one-dimensional. -/
theorem Representation.finrank_eq_one_of_subsingleton [Subsingleton G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible) :
    Module.finrank ℂ V = 1 := by
  have hρ1 : ∀ g, ρ g = 1 := fun g => by rw [Subsingleton.elim g 1, map_one]
  let e : Submodule ℂ V ≃o Subrepresentation ρ :=
    { toFun := fun p => ⟨p, fun g v hv => by rwa [hρ1 g]⟩
      invFun := Subrepresentation.toSubmodule
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have : IsSimpleOrder (Submodule ℂ V) := (OrderIso.isSimpleOrder_iff e).2 hρ
  exact isSimpleModule_iff_finrank_eq_one.1 ((isSimpleModule_iff ℂ V).2 this)

/-- Every subgroup of a trivial group is a Gelfand pair (irreducibles are one-dimensional). -/
theorem Subgroup.isGelfandPair_of_subsingleton [Subsingleton G] (H : Subgroup G) :
    H.IsGelfandPair := by
  have hH : (H : Set G) = Set.univ :=
    Set.eq_univ_of_forall fun g => Subsingleton.elim (1 : G) g ▸ H.one_mem
  refine ⟨Subgroup.compactOpenBasis_of_subsingleton, hH ▸ isClosed_univ, fun V _ _ ρ _ hirr => ?_⟩
  have hfin := ρ.finrank_eq_one_of_subsingleton hirr
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_eq_succ hfin
  have hdual : Module.rank ℂ (Module.Dual ℂ V) ≤ 1 := by
    rw [← Module.finrank_eq_rank, Subspace.dual_finrank_eq, hfin]
    simp
  have h1 := (Submodule.rank_le
    (Representation.invariants (Representation.dual (ρ.comp H.subtype)))).trans hdual
  have hsd : Module.rank ℂ (Module.Dual ℂ ρ.smoothDual) ≤ 1 := by
    rw [← Module.finrank_eq_rank, Subspace.dual_finrank_eq, Module.finrank_eq_rank]
    exact (Submodule.rank_le _).trans hdual
  have h2 := (Submodule.rank_le (ρ.smoothDualInvariantForms H)).trans hsd
  calc _ ≤ (1 : Cardinal) * 1 := mul_le_mul' h1 h2
    _ = 1 := one_mul 1

/-- `GL(ℂ²)` as an abstract group, to be given the discrete topology. -/
def Representation.GLTwo : Type := (Module.End ℂ (Fin 2 → ℂ))ˣ

instance : Group Representation.GLTwo := inferInstanceAs (Group (Module.End ℂ (Fin 2 → ℂ))ˣ)

instance : TopologicalSpace Representation.GLTwo := ⊥

instance : DiscreteTopology Representation.GLTwo := ⟨rfl⟩

/-- The tautological representation of `GL(ℂ²)` on `ℂ²`. -/
def Representation.glTwoTaut : Representation ℂ Representation.GLTwo (Fin 2 → ℂ) :=
  Units.coeHom (Module.End ℂ (Fin 2 → ℂ))

/-- The tautological representation of `GL(ℂ²)` is irreducible: a subspace stable under every
invertible map is stable under every endomorphism `f = c - (c - f)` (`c` outside the spectrum of
`f`), and `ℂ²` is a simple module over its endomorphism ring. -/
theorem Representation.isIrreducible_glTwoTaut : Representation.glTwoTaut.IsIrreducible := by
  have hne : (⊥ : Subrepresentation Representation.glTwoTaut) ≠ ⊤ := fun h => by
    have : (Pi.single 0 1 : Fin 2 → ℂ) ∈ (⊥ : Subrepresentation Representation.glTwoTaut) :=
      h ▸ (Submodule.mem_top : _ ∈ (⊤ : Submodule ℂ (Fin 2 → ℂ)))
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℂ).1 this) 0)
  refine { toNontrivial := nontrivial_of_ne _ _ hne, eq_bot_or_eq_top := fun W => ?_ }
  let N : Submodule (Module.End ℂ (Fin 2 → ℂ)) (Fin 2 → ℂ) :=
    { carrier := W
      add_mem' := W.toSubmodule.add_mem
      zero_mem' := W.toSubmodule.zero_mem
      smul_mem' := fun f v hv => by
        obtain ⟨c, hc⟩ := (f.finite_spectrum).infinite_compl.nonempty
        have hu : IsUnit (algebraMap ℂ _ c - f) := spectrum.notMem_iff.1 hc
        have h1 : Representation.glTwoTaut hu.unit v ∈ W := W.apply_mem_toSubmodule _ hv
        have h2 : c • v ∈ W := W.toSubmodule.smul_mem c hv
        have : f • v = c • v - Representation.glTwoTaut hu.unit v := by
          have e : Representation.glTwoTaut hu.unit = algebraMap ℂ _ c - f := hu.unit_spec
          rw [e, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_sub_cancel]
          rfl
        rw [this]
        exact W.toSubmodule.sub_mem h2 h1 }
  rcases IsSimpleOrder.eq_bot_or_eq_top N with h | h
  · left
    refine SetLike.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩
    · have : v ∈ N := hv
      rw [h] at this
      exact show v ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ)) from
        (Submodule.mem_bot _).1 this ▸ Submodule.zero_mem _
    · exact ((Submodule.mem_bot ℂ).1 hv) ▸ W.toSubmodule.zero_mem
  · right
    refine SetLike.ext fun v =>
      ⟨fun _ => (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ (Fin 2 → ℂ))), fun _ => ?_⟩
    have : v ∈ N := h ▸ Submodule.mem_top
    exact this

/-- `(GL(ℂ²), 1)`, with `GL(ℂ²)` discrete, is not a Gelfand pair: `{1}` is closed, and the
tautological representation on `ℂ²` is irreducible and admissible with
`dim Hom_1(V, ℂ) · dim Hom_1(V^∨, ℂ) = 2 · 2 > 1`. Only the multiplicity clause decides this. -/
theorem Subgroup.not_isGelfandPair_bot_glTwo :
    ¬ (⊥ : Subgroup Representation.GLTwo).IsGelfandPair := by
  rintro ⟨-, -, h⟩
  have hadm : Representation.glTwoTaut.IsAdmissible :=
    ⟨⟨Subgroup.compactOpenBasis_of_discrete, fun v => ⟨⊥, isOpen_discrete _, fun k hk => by
      rw [Subgroup.mem_bot.1 hk, map_one]; rfl⟩⟩, fun _ _ _ => inferInstance⟩
  have h4 := h (Fin 2 → ℂ) Representation.glTwoTaut hadm Representation.isIrreducible_glTwoTaut
  have hinv : Representation.invariants (Representation.dual
      (Representation.glTwoTaut.comp (⊥ : Subgroup Representation.GLTwo).subtype)) = ⊤ := by
    refine eq_top_iff.2 fun l _ => (Representation.mem_invariants _ l).2 fun g => ?_
    obtain ⟨g, hg⟩ := g
    obtain rfl := Subgroup.mem_bot.1 hg
    have : (⟨1, hg⟩ : (⊥ : Subgroup Representation.GLTwo)) = 1 := rfl
    rw [this, map_one]
    rfl
  have hdual : Module.rank ℂ (Module.Dual ℂ (Fin 2 → ℂ)) = 2 := by
    rw [← Module.finrank_eq_rank, Subspace.dual_finrank_eq, Module.finrank_fin_fun]
    rfl
  have hsd : Module.rank ℂ (Module.Dual ℂ Representation.glTwoTaut.smoothDual) = 2 := by
    rw [← Module.finrank_eq_rank, Subspace.dual_finrank_eq, Module.finrank_eq_rank,
      Representation.smoothDual_eq_top_of_discrete, rank_top, ← hdual]
  rw [hinv, rank_top, hdual, Representation.smoothDualInvariantForms_bot, rank_top, hsd] at h4
  have : ((2 * 2 : ℕ) : Cardinal.{0}) ≤ (1 : ℕ) := by exact_mod_cast h4
  exact absurd (Nat.cast_le.1 this) (by decide)

/-- A product `A × ℝ` is not in Casselman's regime, whatever the topological group `A`: a compact
open subgroup would project onto a compact open subgroup of the connected group `ℝ`, which is all
of `ℝ` and not compact. -/
theorem Subgroup.not_compactOpenBasis_prod_multiplicative_real (A : Type u) [Group A]
    [TopologicalSpace A] : ¬ Subgroup.CompactOpenBasis (A × Multiplicative ℝ) := by
  intro hG
  obtain ⟨K, ⟨ho, hc⟩, -⟩ := hG.mem_iff.1 Filter.univ_mem
  have : ConnectedSpace (Multiplicative ℝ) := inferInstanceAs (ConnectedSpace ℝ)
  let L : Subgroup (Multiplicative ℝ) := K.map (MonoidHom.snd _ _)
  have hLo : IsOpen (L : Set (Multiplicative ℝ)) := by
    rw [Subgroup.coe_map]
    exact isOpenMap_snd _ ho
  have hLc : IsCompact (L : Set (Multiplicative ℝ)) := by
    rw [Subgroup.coe_map]
    exact hc.image continuous_snd
  have hL : (L : Set (Multiplicative ℝ)) = Set.univ :=
    IsClopen.eq_univ ⟨L.isClosed_of_isOpen hLo, hLo⟩ ⟨1, L.one_mem⟩
  rw [hL] at hLc
  exact noncompact_univ _ hLc

/-- In Casselman's regime, `(G, G)` is a Gelfand pair: a nonzero `G`-invariant linear form on an
irreducible `V` has kernel `0` (the kernel is a proper subrepresentation), so `V` is at most
one-dimensional and both factors are at most `1`; if there is no such form, the first factor is
`0`. -/
theorem Subgroup.isGelfandPair_top (hG : Subgroup.CompactOpenBasis G) :
    (⊤ : Subgroup G).IsGelfandPair := by
  refine ⟨hG, by simp, fun V _ _ ρ _ hirr => ?_⟩
  by_cases h0 : Representation.invariants
      (Representation.dual (ρ.comp (⊤ : Subgroup G).subtype)) = ⊥
  · rw [h0, rank_bot, zero_mul]
    exact zero_le_one
  obtain ⟨ℓ, hℓ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hinv : ∀ (g : G) (v : V), ℓ (ρ g v) = ℓ v := by
    intro g v
    have := congrArg (fun f : Module.Dual ℂ V => f v)
      ((Representation.mem_invariants _ ℓ).1 hℓ ⟨g⁻¹, Subgroup.mem_top _⟩)
    simpa [Representation.dual_apply, Module.Dual.transpose_apply] using this
  let W : Subrepresentation ρ :=
    ⟨LinearMap.ker ℓ, fun g v hv => by rw [LinearMap.mem_ker, hinv]; exact hv⟩
  rcases hirr.eq_bot_or_eq_top W with hW | hW
  · have hinj : Function.Injective ℓ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro v hv
      have : v ∈ W := hv
      rw [hW] at this
      exact this
    have : FiniteDimensional ℂ V := Module.Finite.of_injective ℓ hinj
    have hfin : Module.finrank ℂ V ≤ 1 :=
      (LinearMap.finrank_le_finrank_of_injective hinj).trans (Module.finrank_self ℂ).le
    have hdual : Module.rank ℂ (Module.Dual ℂ V) ≤ 1 := by
      rw [← Module.finrank_eq_rank, Subspace.dual_finrank_eq]
      exact_mod_cast hfin
    have h1 := (Submodule.rank_le
      (Representation.invariants (Representation.dual (ρ.comp (⊤ : Subgroup G).subtype)))).trans
        hdual
    have hsd : Module.rank ℂ (Module.Dual ℂ ρ.smoothDual) ≤ 1 := by
      rw [← Module.finrank_eq_rank, Subspace.dual_finrank_eq, Module.finrank_eq_rank]
      exact (Submodule.rank_le _).trans hdual
    have h2 := (Submodule.rank_le (ρ.smoothDualInvariantForms ⊤)).trans hsd
    calc _ ≤ (1 : Cardinal) * 1 := mul_le_mul' h1 h2
      _ = 1 := one_mul 1
  · refine absurd (LinearMap.ext fun v => ?_) hne
    have : v ∈ W := hW ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ V))
    exact this

/-- The permutation representation of `S₃` on `ℂ³`, `(σ f)(i) = f(σ⁻¹ i)`. -/
def Representation.permThree : Representation ℂ (Equiv.Perm (Fin 3)) (Fin 3 → ℂ) where
  toFun σ := LinearMap.funLeft ℂ ℂ ⇑σ⁻¹
  map_one' := by
    ext f i
    simp [LinearMap.funLeft]
  map_mul' σ τ := by
    ext f i
    simp [LinearMap.funLeft, mul_inv_rev]

/-- The sum of the coordinates of `ℂ³`. -/
def Representation.sumThree : (Fin 3 → ℂ) →ₗ[ℂ] ℂ := ∑ i : Fin 3, LinearMap.proj i

/-- The sum of the coordinates of `f ∈ ℂ³` is `f 0 + f 1 + f 2`. -/
theorem Representation.sumThree_apply (f : Fin 3 → ℂ) :
    Representation.sumThree f = f 0 + f 1 + f 2 := by
  simp [Representation.sumThree, Fin.sum_univ_three]

/-- The sum-zero vectors of `ℂ³`, a subrepresentation of the permutation representation (a
helper). -/
def Representation.sumZeroThree : Subrepresentation Representation.permThree where
  toSubmodule := LinearMap.ker Representation.sumThree
  apply_mem_toSubmodule σ f hf := by
    rw [LinearMap.mem_ker] at hf ⊢
    have h1 : Representation.sumThree (Representation.permThree σ f) =
        ∑ i, f (σ⁻¹ i) := by
      simp [Representation.sumThree, Representation.permThree, LinearMap.funLeft]
    have h2 : Representation.sumThree f = ∑ i, f i := by
      simp [Representation.sumThree]
    rw [h1, Equiv.sum_comp σ⁻¹ f, ← h2, hf]

/-- A vector of `ℂ³` is a sum-zero vector when its coordinates add up to `0`. -/
theorem Representation.sumZeroThree_mem_iff (f : Fin 3 → ℂ) :
    f ∈ Representation.sumZeroThree.toSubmodule ↔ f 0 + f 1 + f 2 = 0 := by
  change f ∈ LinearMap.ker Representation.sumThree ↔ _
  rw [LinearMap.mem_ker, Representation.sumThree_apply]

/-- The standard two-dimensional representation of `S₃`, on the sum-zero vectors of `ℂ³` (a
helper). -/
def Representation.stdThree :
    Representation ℂ (Equiv.Perm (Fin 3)) Representation.sumZeroThree.toSubmodule :=
  Representation.sumZeroThree.toRepresentation

/-- The standard representation of `S₃` permutes coordinates: `(σ u)(i) = u(σ⁻¹ i)`. -/
theorem Representation.stdThree_apply (σ : Equiv.Perm (Fin 3))
    (u : Representation.sumZeroThree.toSubmodule) (i : Fin 3) :
    (Representation.stdThree σ u).1 i = u.1 (σ⁻¹ i) := rfl

/-- The standard representation of `S₃` is irreducible: a nonzero invariant subspace holds a
vector with two distinct coordinates; subtracting its image under the transposition of those
coordinates gives `e_i - e_j`, and the transpositions carry it to a basis of the sum-zero
vectors. -/
theorem Representation.isIrreducible_stdThree : Representation.stdThree.IsIrreducible := by
  let V := Representation.sumZeroThree.toSubmodule
  let d01 : V := ⟨![1, -1, 0], (Representation.sumZeroThree_mem_iff _).2 (by simp)⟩
  let d02 : V := ⟨![1, 0, -1], (Representation.sumZeroThree_mem_iff _).2 (by simp)⟩
  let d12 : V := ⟨![0, 1, -1], (Representation.sumZeroThree_mem_iff _).2 (by simp)⟩
  have hsum : ∀ w : V, w.1 0 + w.1 1 + w.1 2 = 0 := fun w =>
    (Representation.sumZeroThree_mem_iff _).1 w.2
  have hspan : ∀ w : V, w = (-(w.1 1)) • d01 + (-(w.1 2)) • d02 := by
    intro w
    have hw := hsum w
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · simp [d01, d02]
      linear_combination hw
    · simp [d01, d02]
    · simp [d01, d02]
  have htop : ∀ U : Subrepresentation Representation.stdThree, d01 ∈ U → d02 ∈ U → U = ⊤ := by
    intro U h1 h2
    refine SetLike.ext fun w => ⟨fun _ => (Submodule.mem_top : w ∈ (⊤ : Submodule ℂ V)),
      fun _ => ?_⟩
    rw [hspan w]
    exact U.toSubmodule.add_mem (U.toSubmodule.smul_mem _ h1) (U.toSubmodule.smul_mem _ h2)
  have hne : (⊥ : Subrepresentation Representation.stdThree) ≠ ⊤ := fun h => by
    have : d01 ∈ (⊥ : Subrepresentation Representation.stdThree) :=
      h ▸ (Submodule.mem_top : d01 ∈ (⊤ : Submodule ℂ V))
    have h0 := congrArg (fun w : V => w.1 0) ((Submodule.mem_bot ℂ).1 this)
    simp [d01] at h0
  refine { toNontrivial := nontrivial_of_ne _ _ hne, eq_bot_or_eq_top := fun U => ?_ }
  rcases eq_or_ne U ⊥ with hU | hU
  · exact Or.inl hU
  right
  obtain ⟨u, huU, hu0⟩ : ∃ u ∈ U, u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hU (SetLike.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩)
    · exact (Submodule.mem_bot ℂ).2 (hcon v hv)
    · exact ((Submodule.mem_bot ℂ).1 hv) ▸ U.toSubmodule.zero_mem
  have hact : ∀ (σ : Equiv.Perm (Fin 3)) {w : V}, w ∈ U → Representation.stdThree σ w ∈ U :=
    fun σ _ hw => U.apply_mem_toSubmodule σ hw
  have e1 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have e2 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  by_cases hab : u.1 0 = u.1 1
  · by_cases hbc : u.1 1 = u.1 2
    · exfalso
      refine hu0 (Subtype.ext (funext fun i => ?_))
      have hw := hsum u
      have h0 : u.1 0 = 0 := by linear_combination hw / 3 + (2 / 3) * hab + (1 / 3) * hbc
      fin_cases i
      · simpa using h0
      · simpa [← hab] using h0
      · simpa [← hbc, ← hab] using h0
    · have hd12 : d12 = (u.1 1 - u.1 2)⁻¹ • (u - Representation.stdThree (Equiv.swap 1 2) u) := by
        have hne' : u.1 1 - u.1 2 ≠ 0 := sub_ne_zero.2 hbc
        refine Subtype.ext (funext fun i => ?_)
        fin_cases i
        · simp [d12, Representation.stdThree_apply, e2, hab]
        · simp [d12, Representation.stdThree_apply, hne']
        · simp [d12, Representation.stdThree_apply]
          field_simp
          ring
      have h12 : d12 ∈ U := hd12 ▸ U.toSubmodule.smul_mem _
        (U.toSubmodule.sub_mem huU (hact _ huU))
      have hd02 : d02 = Representation.stdThree (Equiv.swap 0 1) d12 := by
        refine Subtype.ext (funext fun i => ?_)
        fin_cases i <;> simp [d02, d12, Representation.stdThree_apply, e1]
      have h02 : d02 ∈ U := hd02 ▸ hact _ h12
      have hd01 : d01 = d02 - d12 := by
        refine Subtype.ext (funext fun i => ?_)
        fin_cases i <;> simp [d01, d02, d12]
      exact htop U (hd01 ▸ U.toSubmodule.sub_mem h02 h12) h02
  · have hd01 : d01 = (u.1 0 - u.1 1)⁻¹ • (u - Representation.stdThree (Equiv.swap 0 1) u) := by
      have hne' : u.1 0 - u.1 1 ≠ 0 := sub_ne_zero.2 hab
      refine Subtype.ext (funext fun i => ?_)
      fin_cases i
      · simp [d01, Representation.stdThree_apply, hne']
      · simp [d01, Representation.stdThree_apply]
        field_simp
        ring
      · simp [d01, Representation.stdThree_apply, e1]
    have h01 : d01 ∈ U := hd01 ▸ U.toSubmodule.smul_mem _
      (U.toSubmodule.sub_mem huU (hact _ huU))
    have hd02 : d02 = Representation.stdThree (Equiv.swap 1 2) d01 := by
      refine Subtype.ext (funext fun i => ?_)
      fin_cases i <;> simp [d01, d02, Representation.stdThree_apply, e2]
    exact htop U h01 (hd02 ▸ hact _ h01)

/-- The sum-zero vectors of `ℂ³` form a plane. -/
theorem Representation.finrank_sumZeroThree :
    Module.finrank ℂ Representation.sumZeroThree.toSubmodule = 2 := by
  have hsurj : LinearMap.range Representation.sumThree = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Pi.single 0 c, ?_⟩
    simp [Representation.sumThree_apply]
  have := LinearMap.finrank_range_add_finrank_ker Representation.sumThree
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at this
  change Module.finrank ℂ (LinearMap.ker Representation.sumThree) = 2
  omega

/-- Outside Casselman's regime no pair is a Gelfand pair: with `S₃` discrete, the trivial subgroup
of `S₃ × ℝ` is closed, yet `(S₃ × ℝ, 1)` is not a Gelfand pair, since `S₃ × ℝ` has no compact open
subgroup. A definition without the regime clause would accept this pair, the multiplicity clause being vacuous there.
Catalogue: nt-def-gelfand-pair. -/
theorem Subgroup.not_isGelfandPair_bot_perm_prod_real :
    letI : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    ¬ (⊥ : Subgroup (Equiv.Perm (Fin 3) × Multiplicative ℝ)).IsGelfandPair := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  intro h
  exact Subgroup.not_compactOpenBasis_prod_multiplicative_real _ h.1

/-- A sound, non-degenerate Gelfand pair: with `S₃` discrete, `(S₃, S₃)` is a Gelfand pair. -/
theorem Subgroup.isGelfandPair_top_perm_fin_three :
    letI : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    (⊤ : Subgroup (Equiv.Perm (Fin 3))).IsGelfandPair := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  exact Subgroup.isGelfandPair_top Subgroup.compactOpenBasis_of_discrete

/-- A Gelfand pair lies in Casselman's regime: if `(G, H)` is a Gelfand pair, the compact open
subgroups of `G` form a basis of neighbourhoods of `1`.
Catalogue: nt-def-gelfand-pair. -/
theorem Subgroup.IsGelfandPair.compactOpenBasis {H : Subgroup G} (h : H.IsGelfandPair) :
    Subgroup.CompactOpenBasis G :=
  h.1

/-- Inside Casselman's regime the multiplicity clause still decides: with `S₃` discrete, `(S₃, 1)`
is not a Gelfand pair, since the standard representation of `S₃` is irreducible and admissible
with `dim Hom_1(V, ℂ) · dim Hom_1(V^∨, ℂ) = 2 · 2 > 1`. -/
theorem Subgroup.not_isGelfandPair_bot_perm_fin_three :
    letI : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    ¬ (⊥ : Subgroup (Equiv.Perm (Fin 3))).IsGelfandPair := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  rintro ⟨-, -, h⟩
  have hadm : Representation.stdThree.IsAdmissible :=
    ⟨⟨Subgroup.compactOpenBasis_of_discrete, fun v => ⟨⊥, isOpen_discrete _, fun k hk => by
      rw [Subgroup.mem_bot.1 hk, map_one]; rfl⟩⟩, fun _ _ _ => inferInstance⟩
  have h4 := h _ Representation.stdThree hadm Representation.isIrreducible_stdThree
  have hinv : Representation.invariants (Representation.dual
      (Representation.stdThree.comp (⊥ : Subgroup (Equiv.Perm (Fin 3))).subtype)) = ⊤ := by
    refine eq_top_iff.2 fun l _ => (Representation.mem_invariants _ l).2 fun g => ?_
    obtain ⟨g, hg⟩ := g
    obtain rfl := Subgroup.mem_bot.1 hg
    have : (⟨1, hg⟩ : (⊥ : Subgroup (Equiv.Perm (Fin 3)))) = 1 := rfl
    rw [this, map_one]
    rfl
  have hdual : Module.rank ℂ (Module.Dual ℂ Representation.sumZeroThree.toSubmodule) = 2 := by
    rw [← Module.finrank_eq_rank, Subspace.dual_finrank_eq, Representation.finrank_sumZeroThree]
    rfl
  have hsd : Module.rank ℂ (Module.Dual ℂ Representation.stdThree.smoothDual) = 2 := by
    rw [← Module.finrank_eq_rank, Subspace.dual_finrank_eq, Module.finrank_eq_rank,
      Representation.smoothDual_eq_top_of_discrete, rank_top, ← hdual]
  rw [hinv, rank_top, hdual, Representation.smoothDualInvariantForms_bot, rank_top, hsd] at h4
  have : ((2 * 2 : ℕ) : Cardinal.{0}) ≤ (1 : ℕ) := by exact_mod_cast h4
  exact absurd (Nat.cast_le.1 this) (by decide)

