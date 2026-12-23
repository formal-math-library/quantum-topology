import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.VacuumCenter
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Level
import Canon.Lemmas.ComplementaryLemmas.Sugawara.Level
import Mathlib.RingTheory.Ideal.Cotangent

universe u v w

open CategoryTheory LieAlgebra LieAlgebra.FormalAffineKacMoody PowerSeries
open scoped IsMulCommutative ModuleCat TensorProduct

noncomputable section

namespace ComplementaryLemmas

open Sugawara

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g] [IsKilling k g]

section Level

variable (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm) (M : Type w)
  [AddCommGroup M] [Module k M] [Module (Enveloping k g κ hκ hκs) M]
  [IsScalarTower k (Enveloping k g κ hκ hκs) M]

/-- The normally ordered product `g^{λμ} :e_λ^{(r)} e_μ^{(l)}:` (summed over `λ` and `μ`) on a
`ĝ_κ`-module, `e^{(r)} = e tʳ`: the factor with the larger exponent of `t` acts first. Here `{e_λ}`
is a basis of `𝔤` and `(g^{λμ})` the inverse of its Gram matrix for the critical form
`-½ Tr(ad x ad y)`, so that the `g^{λμ} e_μ` are the dual basis.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.14, formula (86).
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
def sugawaraSummand (r l : ℤ) : Module.End k M :=
  let e := Module.finBasis k g
  let e' := (kacMoodyForm k g).dualBasis kacMoodyForm_nondegenerate e
  let J (n : ℤ) (x : g) : Module.End k M :=
    loopAction k g κ hκ hκs M (FormalLoopAlgebra.mode k x n)
  if r ≤ l then ∑ i, J r (e i) * J l (e' i) else ∑ i, J l (e' i) * J r (e i)

variable {κ hκ hκs M} {c : k}

/-- The sum of the normally ordered products is the operator of the currents of `M`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.14, formula (85).
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem finsum_sugawaraSummand (hc : κ = c • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M)
    (n : ℤ) (v : M) : ∑ᶠ r : ℤ, sugawaraSummand κ hκ hκs M r (n - r) v =
      (levelCurrents hc hM).sugawaraSum kacMoodyForm_nondegenerate (Module.finBasis k g)
        (kacMoodyForm_isSymm k g) n v :=
  finsum_congr fun r ↦ LinearMap.congr_fun (orderedPair_eq_ite (levelCurrents hc hM)
    kacMoodyForm_nondegenerate (kacMoodyForm_isSymm k g) (Module.finBasis k g) n r).symm v

/-- The Sugawara element `L̃_n = ½ Σ_{r+l=n} g^{λμ} :e_λ^{(r)} e_μ^{(l)}:`, as an operator on a
smooth module on which the central element of the Kac–Moody extension acts by `c` (the level is `c`
times the critical form; `c = 1` is the critical level). The sum is finite on each vector.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.14, formula (85).
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
def sugawara (hc : κ = c • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M) (n : ℤ) :
    Module.End k M where
  toFun v := (2 : k)⁻¹ • ∑ᶠ r : ℤ, sugawaraSummand κ hκ hκs M r (n - r) v
  map_add' v w := by
    rw [finsum_sugawaraSummand hc hM, map_add, smul_add, finsum_sugawaraSummand hc hM,
      finsum_sugawaraSummand hc hM]
  map_smul' a v := by
    rw [finsum_sugawaraSummand hc hM, map_smul, smul_comm, finsum_sugawaraSummand hc hM,
      RingHom.id_apply]

/-- `L̃_n` in terms of the currents of `M`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.14, formula (85).
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawara_eq (hc : κ = c • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M) (n : ℤ) :
    sugawara hc hM n = (2 : k)⁻¹ • (levelCurrents hc hM).sugawaraSum
      kacMoodyForm_nondegenerate (Module.finBasis k g) (kacMoodyForm_isSymm k g) n :=
  LinearMap.ext fun v ↦ congrArg _ (finsum_sugawaraSummand hc hM n v)

/-- At the critical level `L̃_n` commutes with the action of `ĝ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.15.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawara_smul (hc : κ = (1 : k) • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M) (n : ℤ)
    (a : Enveloping k g κ hκ hκs) (v : M) : sugawara hc hM n (a • v) = a • sugawara hc hM n v := by
  refine map_smul_of_mode_comm hM hM _ (fun m x w ↦ ?_) a v
  have h := LinearMap.congr_fun ((levelCurrents hc hM).sugawaraSum_commutator
    kacMoodyForm_nondegenerate (Module.finBasis k g) (kacMoodyForm_isSymm k g)
    (kacMoodyForm_lieInvariant k g) (sum_lie_lie_kacMoodyForm _) n m x) w
  rw [add_neg_cancel, mul_zero, neg_zero, zero_smul] at h
  rw [sugawara_eq]
  exact (congrArg _ (sub_eq_zero.1 h)).trans (((levelCurrents hc hM).mode m x).map_smul _ _).symm

/-- `L̃_n` commutes with maps of modules.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.14, formula (85).
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem map_sugawara {N : Type w} [AddCommGroup N] [Module k N] [Module (Enveloping k g κ hκ hκs) N]
    [IsScalarTower k (Enveloping k g κ hκ hκs) N] (hc : κ = c • kacMoodyForm k g)
    (hM : IsSmooth k g κ hκ hκs M) (hN : IsSmooth k g κ hκ hκs N)
    (f : M →ₗ[Enveloping k g κ hκ hκs] N) (n : ℤ) (v : M) :
    f (sugawara hc hM n v) = sugawara hc hN n (f v) := by
  rw [sugawara_eq, sugawara_eq]
  exact ((f.restrictScalars k).map_smul _ _).trans (congrArg _ (map_sugawaraSum
    (levelCurrents hc hM) _ _ _ (J' := levelCurrents hc hN) (f.restrictScalars k)
    (fun m x v ↦ f.map_smul _ v) n v))

/-- The sum `-Σ fₙ L̃_{n-1}` in terms of the currents of `M`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.16, unnumbered.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem neg_finsum_sugawara (hc : κ = c • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M)
    (f : k⟦X⟧) (v : M) : -∑ᶠ n : ℕ, coeff n f • sugawara hc hM ((n : ℤ) - 1) v =
      vectorFieldSum (levelCurrents hc hM) kacMoodyForm_nondegenerate (Module.finBasis k g)
        (kacMoodyForm_isSymm k g) f v := by
  rw [vectorFieldSum_apply, vectorFieldOperator_apply, neg_smul, smul_finsum]
  refine congrArg _ (finsum_congr fun n ↦ ?_)
  rw [sugawara_eq, LinearMap.smul_apply, smul_comm]

/-- The Sugawara operator of a vector field `ξ = Σ_{n ≥ 0} fₙ tⁿ∂_t ∈ Der O`: the continuous
linear extension `-Σ fₙ L̃_{n-1}` of `-t^{n+1}∂_t ↦ L̃_n`, `n ≥ -1`, on a smooth module of level `c`
times the critical form.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.16, unnumbered.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
def sugawaraField (hc : κ = c • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M) :
    Derivation k k⟦X⟧ k⟦X⟧ →ₗ[k] Module.End k M where
  toFun ξ :=
    { toFun v := -∑ᶠ n : ℕ, coeff n (ξ X) • sugawara hc hM ((n : ℤ) - 1) v
      map_add' v w := by
        rw [neg_finsum_sugawara, neg_finsum_sugawara, neg_finsum_sugawara, map_add]
      map_smul' a v := by
        rw [neg_finsum_sugawara, neg_finsum_sugawara, map_smul, RingHom.id_apply] }
  map_add' ξ η := LinearMap.ext fun v ↦ by
    refine (neg_finsum_sugawara hc hM _ v).trans (Eq.trans ?_
      (congrArg₂ (· + ·) (neg_finsum_sugawara hc hM _ v) (neg_finsum_sugawara hc hM _ v)).symm)
    rw [Derivation.add_apply, map_add, LinearMap.add_apply]
  map_smul' a ξ := LinearMap.ext fun v ↦ by
    refine (neg_finsum_sugawara hc hM _ v).trans (Eq.trans ?_
      (congrArg (a • ·) (neg_finsum_sugawara hc hM _ v)).symm)
    rw [Derivation.smul_apply, map_smul, LinearMap.smul_apply]

/-- The operator of a vector field in terms of the currents of `M`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.16, unnumbered.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawaraField_eq (hc : κ = c • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M)
    (ξ : Derivation k k⟦X⟧ k⟦X⟧) : sugawaraField hc hM ξ =
      vectorFieldOperator (levelCurrents hc hM) kacMoodyForm_nondegenerate (Module.finBasis k g)
        (kacMoodyForm_isSymm k g) (ξ X) :=
  LinearMap.ext fun v ↦ neg_finsum_sugawara hc hM (ξ X) v

/-- At the critical level these operators commute with the action of `ĝ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.15.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawaraField_smul (hc : κ = (1 : k) • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M)
    (ξ : Derivation k k⟦X⟧ k⟦X⟧) (a : Enveloping k g κ hκ hκs) (v : M) :
    sugawaraField hc hM ξ (a • v) = a • sugawaraField hc hM ξ v := by
  have hfin : (Function.support fun n : ℕ ↦
      coeff n (ξ X) • sugawara hc hM ((n : ℤ) - 1) v).Finite := by
    refine (finite_support_smul_sugawaraSum (levelCurrents hc hM) kacMoodyForm_nondegenerate
      (Module.finBasis k g) (kacMoodyForm_isSymm k g) (ξ X) v).subset fun n hn h ↦ hn ?_
    dsimp only at h ⊢
    rw [sugawara_eq, LinearMap.smul_apply, smul_comm, h, smul_zero]
  change -∑ᶠ n : ℕ, _ = a • -∑ᶠ n : ℕ, _
  simp only [sugawara_smul, smul_comm _ a]
  rw [smul_neg, smul_finsum' _ hfin]

/-- These operators commute with maps of modules.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.16, unnumbered.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem map_sugawaraField {N : Type w} [AddCommGroup N] [Module k N]
    [Module (Enveloping k g κ hκ hκs) N] [IsScalarTower k (Enveloping k g κ hκ hκs) N]
    (hc : κ = c • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M) (hN : IsSmooth k g κ hκ hκs N)
    (f : M →ₗ[Enveloping k g κ hκ hκs] N) (ξ : Derivation k k⟦X⟧ k⟦X⟧) (v : M) :
    f (sugawaraField hc hM ξ v) = sugawaraField hc hN ξ (f v) := by
  rw [sugawaraField_eq, sugawaraField_eq]
  exact map_vectorFieldOperator (levelCurrents hc hM) _ _ _ (J' := levelCurrents hc hN)
    (f.restrictScalars k) (fun m x v ↦ f.map_smul _ v) (ξ X) v

end Level

section Critical

variable (k g)

/-- The Sugawara element `L_n ∈ Z`, `n ∈ ℤ`: the operators `L̃_n` on the smooth modules of critical
level commute with `ĝ` and with maps of modules.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.15.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
def sugawaraElement (n : ℤ) : criticalCompletedCenter k g where
  app M := ObjectProperty.homMk (ModuleCat.ofHom
    { toFun := sugawara (one_smul k _).symm M.property n
      map_add' := map_add _
      map_smul' := sugawara_smul _ M.property n })
  naturality M N f := InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v ↦
    (map_sugawara (one_smul k _).symm M.property N.property f.hom.hom n v).symm))

/-- The morphism `Der O → Z`, `-t^{n+1}∂_t ↦ L_n` for `n ≥ -1`, extended by continuity.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.16, unnumbered.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
def sugawaraOfDerivation : Derivation k k⟦X⟧ k⟦X⟧ →ₗ[k] criticalCompletedCenter k g where
  toFun ξ :=
    { app M := ObjectProperty.homMk (ModuleCat.ofHom
        { toFun := sugawaraField (one_smul k _).symm M.property ξ
          map_add' := map_add _
          map_smul' := sugawaraField_smul _ M.property ξ })
      naturality M N f := InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v ↦
        (map_sugawaraField (one_smul k _).symm M.property N.property f.hom.hom ξ v).symm)) }
  map_add' ξ η := CatCenter.ext _ _ fun M ↦ InducedCategory.hom_ext (ModuleCat.hom_ext
    (LinearMap.ext fun v ↦ LinearMap.congr_fun (map_add (sugawaraField _ M.property) ξ η) v))
  map_smul' a ξ := CatCenter.ext _ _ fun M ↦ InducedCategory.hom_ext (ModuleCat.hom_ext
    (LinearMap.ext fun v ↦ LinearMap.congr_fun (map_smul (sugawaraField _ M.property) a ξ) v))

/-- The ideal `I = Ker(Z → z_𝔤(O))` of the central elements that act by `0` on the vacuum module.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.16, unnumbered.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
def vacuumKernel : Ideal (criticalCompletedCenter k g) :=
  RingHom.ker (centerToVacuumEnd k g (kacMoodyForm k g) _ _)

variable {k g} in
/-- The Sugawara elements of `Der O` kill the vectors killed by `𝔤[[t]]`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.16, unnumbered.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawaraOfDerivation_app_eq_zero (ξ : Derivation k k⟦X⟧ k⟦X⟧)
    (M : SmoothModule k g (kacMoodyForm k g) (kacMoodyForm_lieInvariant k g)
      (kacMoodyForm_isSymm k g)) {v : M.obj} (hv : ∀ u ∈ FormalLoopAlgebra.congruence k g 0,
      loop k g (kacMoodyForm k g) (kacMoodyForm_lieInvariant k g) (kacMoodyForm_isSymm k g) u •
        v = 0) :
    ((sugawaraOfDerivation k g ξ).app M).hom.hom v = 0 :=
  (LinearMap.congr_fun (sugawaraField_eq (one_smul k _).symm M.property ξ) v).trans
    (vectorFieldOperator_apply_eq_zero _ _ _ _ (ξ X) fun _ hm x ↦
      hv _ (mode_mem_congruence x (by exact_mod_cast hm)))

/-- The Sugawara elements of `Der O` lie in `I`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.16, unnumbered.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawaraOfDerivation_mem (ξ : Derivation k k⟦X⟧ k⟦X⟧) :
    sugawaraOfDerivation k g ξ ∈ vacuumKernel k g :=
  RingHom.mem_ker.2 (LinearMap.ext_on_range (v := fun _ : Unit ↦ vacuum k g (kacMoodyForm k g) _ _)
    ((congrArg _ Set.range_const).trans (span_vacuum _ _ _)) fun _ ↦
      sugawaraOfDerivation_app_eq_zero ξ _ fun _ hu ↦ loop_smul_vacuum hu)

/-- The Sugawara morphism `Der O → I/I²`, `-t^{n+1}∂_t ↦ [L_n]` for `n ≥ -1`, extended by
continuity: the Sugawara elements of `Der O` lie in `I` because they kill the vacuum vector. Only
the linear map is defined here. In the source it is moreover a morphism of Lie algebras for the
Hayashi bracket of `I/I²`, and that bracket is not defined in this file.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.16, formula (93).
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
def sugawaraMorphism : Derivation k k⟦X⟧ k⟦X⟧ →ₗ[k] (vacuumKernel k g).Cotangent :=
  (vacuumKernel k g).toCotangent.restrictScalars k ∘ₗ
    (sugawaraOfDerivation k g).codRestrict ((vacuumKernel k g).restrictScalars k)
      (sugawaraOfDerivation_mem k g)

end Critical

end ComplementaryLemmas
