import Canon.RepresentationTheory.GeometricLanglands.Relative.Normalization
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.MetricSpace.Ultra.Basic

universe u

open CategoryTheory MonoidalCategory Module CategoryTheory.Functor
open scoped TensorProduct

noncomputable section

namespace NormalizationSanity

section Det

variable (k : Type u) [Field k]

/-- The line `k` on which `t ∈ kˣ` acts by `t` (a rank-one local system on `BG_m`). -/
def scalarFunctor : SingleObj kˣ ⥤ ModuleCat.{u} k where
  obj _ := ModuleCat.of k k
  map t := ModuleCat.ofHom (Units.val t • LinearMap.id)
  map_id _ := by ext; simp [SingleObj.id_as_one]
  map_comp f g := by ext; simp [SingleObj.comp_as_mul]; exact Units.val_mul _ _

/-- Cohomology `k, k(t), k` in degrees `0, 1, 2`, with `t` acting only in degree `1`. -/
def degreeOne : ℕ → SingleObj kˣ ⥤ ModuleCat.{u} k
  | 1 => scalarFunctor k
  | _ => (Functor.const _).obj (ModuleCat.of k k)

/-- `det H^*` is alternating: with `t` acting by `t` on `H¹ = k` and trivially on `H⁰`, `H²`,
`t` acts on `det H⁰ ⊗ (det H¹)^∨ ⊗ det H²` by `t⁻¹`. -/
theorem alternatingDet_degreeOne_map (t : SingleObj.star kˣ ⟶ SingleObj.star kˣ)
    (x : (alternatingDet (degreeOne k)).obj (SingleObj.star kˣ)) :
    ((alternatingDet (degreeOne k)).map t).hom x = (Units.val t)⁻¹ • x := by
  have h0 : ∀ v, ((topExteriorPower ((Functor.const (SingleObj kˣ)).obj (ModuleCat.of k k))).map
      t).hom v = v := by
    intro v
    apply Subtype.ext
    simp [topExteriorPower]
    rfl
  have e : ∀ (w : k) (hv : ExteriorAlgebra.ι k w ∈
      ⋀[k]^(finrank k ((scalarFunctor k).obj (SingleObj.star kˣ))) ((scalarFunctor k).obj
        (SingleObj.star kˣ))), ((topExteriorPower (scalarFunctor k)).map (CategoryTheory.inv t)).hom
          ⟨ExteriorAlgebra.ι k w, hv⟩ = (Units.val t)⁻¹ • ⟨ExteriorAlgebra.ι k w, hv⟩ := by
    intro w hv
    apply Subtype.ext
    change ExteriorAlgebra.map ((scalarFunctor k).map (CategoryTheory.inv t)).hom
      (ExteriorAlgebra.ι k w) = (Units.val t)⁻¹ • ExteriorAlgebra.ι k w
    rw [SingleObj.inv_as_inv]
    refine (ExteriorAlgebra.map_apply_ι (M := k) (N := k) _ w).trans ?_
    rw [← _root_.map_smul]
    exact congrArg (ExteriorAlgebra.ι k) (congrArg (· • w) (Units.val_inv_eq_inv_val t))
  have h1 : ∀ (φ : Module.Dual k ((topExteriorPower (scalarFunctor k)).obj (SingleObj.star kˣ))),
      ((topExteriorPower (scalarFunctor k)).map (CategoryTheory.inv t)).hom.dualMap φ =
        (Units.val t)⁻¹ • φ := by
    intro φ
    refine LinearMap.ext fun v => ?_
    obtain ⟨v, hv⟩ := v
    have hv1 : v ∈ LinearMap.range (ExteriorAlgebra.ι k (M := k)) := by
      change v ∈ ⋀[k]^(finrank k k) k at hv
      rw [Module.finrank_self] at hv
      simpa [ExteriorAlgebra.exteriorPower, pow_one] using hv
    obtain ⟨w, rfl⟩ := hv1
    show φ (((topExteriorPower (scalarFunctor k)).map (CategoryTheory.inv t)).hom ⟨_, hv⟩) =
      (Units.val t)⁻¹ • φ ⟨_, hv⟩
    exact (congrArg φ (e w hv)).trans (_root_.map_smul φ _ _)
  have e0 : ((topExteriorPower (degreeOne k 0)).map t).hom = LinearMap.id := LinearMap.ext h0
  have e2 : ((topExteriorPower (degreeOne k 2)).map t).hom = LinearMap.id := LinearMap.ext h0
  have e1 : ((topExteriorPowerDual (degreeOne k 1)).map t).hom = (Units.val t)⁻¹ • LinearMap.id :=
    LinearMap.ext fun φ => h1 φ
  change (TensorProduct.map ((topExteriorPower (degreeOne k 0)).map t).hom
    (TensorProduct.map ((topExteriorPowerDual (degreeOne k 1)).map t).hom
      ((topExteriorPower (degreeOne k 2)).map t).hom)) x = _
  rw [e0, e1, e2, TensorProduct.map_smul_left, TensorProduct.map_id, TensorProduct.map_smul_right,
    TensorProduct.map_id]
  rfl

/-- The fibres of `det H^*(X̌)` are lines: if the cohomology groups `Hⁿ(π, X̌_σ)` are
finite-dimensional, the fibre at `σ` has dimension `1`. -/
theorem detCohomology_finrank {G π : Type u} [Group G] [Group π] (A : Rep.{u} k G)
    (σ : SingleObj π ⥤ SingleObj G)
    (h : ∀ n, FiniteDimensional k (groupCohomology ((A.localSystem π).obj σ) n)) :
    finrank k ((A.detCohomology π).obj σ) = 1 := by
  have top : ∀ (M : ModuleCat.{u} k), FiniteDimensional k M →
      finrank k (⋀[k]^(finrank k M) M) = 1 := fun M _ => by
    rw [exteriorPower.finrank_eq, Nat.choose_self]
  have topFin : ∀ (M : ModuleCat.{u} k), FiniteDimensional k M →
      FiniteDimensional k (⋀[k]^(finrank k M) M) := fun M hM =>
    Module.finite_of_finrank_pos (by rw [top M hM]; exact Nat.one_pos)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have := topFin _ h0
  have := topFin _ h1
  have := topFin _ h2
  change finrank k (⋀[k]^(finrank k (groupCohomology ((A.localSystem π).obj σ) 0))
      (groupCohomology ((A.localSystem π).obj σ) 0) ⊗[k]
    (Dual k (⋀[k]^(finrank k (groupCohomology ((A.localSystem π).obj σ) 1))
      (groupCohomology ((A.localSystem π).obj σ) 1)) ⊗[k]
    ⋀[k]^(finrank k (groupCohomology ((A.localSystem π).obj σ) 2))
      (groupCohomology ((A.localSystem π).obj σ) 2))) = 1
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Subspace.dual_finrank_eq,
    top _ h0, top _ h1, top _ h2]

/-- An endomorphism `f` with `F(f) = 1` acts trivially on `det F`. -/
theorem topExteriorPower_map_eq_id {𝒢 : Type*} [Category 𝒢] [IsGroupoid 𝒢]
    (F : 𝒢 ⥤ ModuleCat.{u} k) {x : 𝒢} (f : x ⟶ x) (h : F.map f = 𝟙 _) :
    (topExteriorPower F).map f = 𝟙 _ := by
  ext v
  obtain ⟨v, hv⟩ := v
  refine Subtype.ext ?_
  change ExteriorAlgebra.map (F.map f).hom v = v
  rw [h, ModuleCat.hom_id, ExteriorAlgebra.map_id]
  rfl

/-- An endomorphism `f` with `F(f) = 1` acts trivially on `(det F)^∨`. -/
theorem topExteriorPowerDual_map_eq_id {𝒢 : Type*} [Category 𝒢] [IsGroupoid 𝒢]
    (F : 𝒢 ⥤ ModuleCat.{u} k) {x : 𝒢} (f : x ⟶ x) (h : F.map f = 𝟙 _) :
    (topExteriorPowerDual F).map f = 𝟙 _ := by
  have h' : F.map (CategoryTheory.inv f) = 𝟙 _ :=
    calc F.map (CategoryTheory.inv f) = F.map (CategoryTheory.inv f) ≫ F.map f := by
          rw [h, Category.comp_id]
      _ = 𝟙 _ := by rw [← F.map_comp, IsIso.inv_hom_id, F.map_id]
  have e := topExteriorPower_map_eq_id k F (CategoryTheory.inv f) h'
  change ModuleCat.ofHom ((topExteriorPower F).map (CategoryTheory.inv f)).hom.dualMap = _
  rw [e, ModuleCat.hom_id, LinearMap.dualMap_id]
  rfl

/-- Degenerate case `X̌ = 0`: every automorphism of every local system `σ` acts trivially on the
fibre of `det H^*(X̌)` (which is `⋀⁰ 0 ⊗ (⋀⁰ 0)^∨ ⊗ ⋀⁰ 0 = k`). -/
theorem detCohomology_map_of_subsingleton {G π : Type u} [Group G] [Group π] (A : Rep.{u} k G)
    [Subsingleton A] (σ : SingleObj π ⥤ SingleObj G) (α : σ ⟶ σ) :
    (A.detCohomology π).map α = 𝟙 _ := by
  have hL : (A.localSystem π).map α = 𝟙 _ := by
    ext v
    exact Subsingleton.elim (α := A) _ _
  have hH : ∀ n, (A.localSystem π ⋙ groupCohomology.functor k π n).map α = 𝟙 _ := fun n => by
    rw [Functor.comp_map, hL, CategoryTheory.Functor.map_id]
    rfl
  change (topExteriorPower _).map α ⊗ₘ
    ((topExteriorPowerDual _).map α ⊗ₘ (topExteriorPower _).map α) = 𝟙 _
  rw [topExteriorPower_map_eq_id k _ α (hH 0), topExteriorPowerDual_map_eq_id k _ α (hH 1),
    topExteriorPower_map_eq_id k _ α (hH 2), id_tensorHom_id, id_tensorHom_id]

end Det

section LineBundle

variable (k : Type u) [Field k]

/-- The adjoint action of the torus `T = {diag(a, b)}` of `GL₂` on `p̌ = 𝔟` (coordinates
`E₁₁, E₂₂, E₁₂`), with weights `0, 0, α`, `α(diag(a, b)) = a b⁻¹`. -/
def borelAd : Representation k (kˣ × kˣ) (Fin 3 → k) where
  toFun p := Matrix.toLin' (Matrix.diagonal ![1, 1, ((p.1 * p.2⁻¹ : kˣ) : k)])
  map_one' := by
    rw [Module.End.one_eq_id, ← Matrix.toLin'_one, ← Matrix.diagonal_one]
    congr 2
    ext i
    fin_cases i <;> simp
  map_mul' p p' := by
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    ext i
    fin_cases i <;> simp
    ring

/-- For `GL₂ ⊇ B ⊇ T`, `2ρ̌_B(diag(a, b)) = det(Ad | 𝔟) = a b⁻¹`. -/
theorem detCharacter_borel (a b : kˣ) : (borelAd k).detCharacter (a, b) = a * b⁻¹ := by
  ext
  simp [Representation.detCharacter, borelAd, LinearMap.det_toLin', Matrix.det_diagonal,
    Fin.prod_univ_three]

/-- The trivial `T`-local system and its automorphism `diag(a, b)`. -/
def trivialAut (π : Type u) [Group π] (a b : kˣ) :
    SingleObj.mapHom π (kˣ × kˣ) 1 ⟶ SingleObj.mapHom π (kˣ × kˣ) 1 where
  app _ := ((a, b) : kˣ × kˣ)
  naturality _ _ γ := by
    change ((a, b) : kˣ × kˣ) * 1 = 1 * (a, b)
    simp

/-- The automorphism `c ∈ kˣ = G_m` of the induced `G_m`-local system. -/
def gmAut (π : Type u) [Group π] (c : kˣ) (τ : SingleObj π ⥤ SingleObj kˣ) : τ ⟶ τ where
  app _ := c
  naturality _ _ γ := by
    simp only [SingleObj.comp_as_mul]
    exact mul_comm c (τ.map γ)

/-- `ľ_{M,G}` on automorphisms: the automorphism `diag(a, b)` of the trivial `T`-local system acts
on `ľ` as `a b⁻¹ ∈ Aut` of the induced `G_m`-local system acts on the line bundle on `Pic`. -/
theorem detCharacterLineBundle_map_trivialAut (π : Type u) [Group π] {Pic : Type*} [Category Pic]
    (forget : (SingleObj π ⥤ SingleObj kˣ) ⥤ Pic) (ℓ : Pic ⥤ ModuleCat.{u} k)
    (hℓ : ∀ L, finrank k (ℓ.obj L) = 1) (a b : kˣ) :
    ((borelAd k).detCharacterLineBundle π forget ℓ hℓ).map (trivialAut k π a b) =
      ℓ.map (forget.map (gmAut k π (a * b⁻¹) _)) := by
  show ℓ.map (forget.map (((Functor.whiskeringRight _ _ _).obj
    (SingleObj.mapHom (kˣ × kˣ) kˣ (borelAd k).detCharacter)).map (trivialAut k π a b))) = _
  congr 2
  apply NatTrans.ext
  funext x
  exact detCharacter_borel k a b

/-- Degenerate case: the trivial representation has trivial determinant character,
`2ρ̌_P = 1`. -/
theorem detCharacter_trivial {M P : Type u} [Group M] [AddCommGroup P] [Module k P]
    [FiniteDimensional k P] : (Representation.trivial k M P).detCharacter = 1 := by
  ext m
  simp [Representation.detCharacter]

/-- Degenerate case: for the trivial representation, `ľ` at every `σ` is `ℓ` at the image under
`forget` of the trivial `G_m`-local system. -/
theorem detCharacterLineBundle_trivial_obj (π : Type u) [Group π] {M P : Type u} [Group M]
    [AddCommGroup P] [Module k P] [FiniteDimensional k P] {Pic : Type*} [Category Pic]
    (forget : (SingleObj π ⥤ SingleObj kˣ) ⥤ Pic) (ℓ : Pic ⥤ ModuleCat.{u} k)
    (hℓ : ∀ L, finrank k (ℓ.obj L) = 1) (σ : SingleObj π ⥤ SingleObj M) :
    ((Representation.trivial k M P).detCharacterLineBundle π forget ℓ hℓ).obj σ =
      ℓ.obj (forget.obj (SingleObj.mapHom π kˣ 1)) := by
  change ℓ.obj (forget.obj (σ ⋙ SingleObj.mapHom M kˣ (Representation.trivial k M P).detCharacter))
    = _
  rw [detCharacter_trivial]
  rfl

end LineBundle

section Eigenmeasure

open MeasureTheory
open scoped Pointwise NNReal ENNReal

/-- Every action on the point is continuous. -/
theorem continuousSMul_unit (G : Type*) [Group G] [TopologicalSpace G] :
    ContinuousSMul Gᵐᵒᵖ Unit :=
  ⟨continuous_of_const fun _ _ => rfl⟩

attribute [local instance] continuousSMul_unit

/-- The normalisation is consistent on the point (`X = pt`, `G = G_m` over `F_3`): `(3/2) δ_pt`
is a normalised eigenmeasure for `η = 1`, `vol(X(o)) = (1/2) · 3^{1 - 0}`. -/
theorem normalizedEigenmeasure_point_nonempty (G : Type*) [Group G] [TopologicalSpace G] :
    Nonempty (NormalizedEigenmeasure G Unit 1 Set.univ 3 1 2 1 0) :=
  ⟨{ measure := ((3 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac ()
     isLocallyFiniteMeasure := ⟨fun _ => ⟨Set.univ, Filter.univ_mem, by
       rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ ()), smul_eq_mul,
         mul_one]
       exact ENNReal.coe_lt_top⟩⟩
     isCompact_Xo := isCompact_univ
     isOpen_Xo := isOpen_univ
     one_lt_q := by norm_num
     cardG_pos := by norm_num
     smul_apply := fun g A => by
       have : MulOpposite.op g • A = A := by
         ext x
         rw [Set.mem_smul_set_iff_inv_smul_mem, Subsingleton.elim ((MulOpposite.op g)⁻¹ • x) x]
       rw [this, MonoidHom.one_apply, ENNReal.coe_one, one_mul]
     measure_integral := by
       rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ ()), smul_eq_mul, mul_one]
       congr 1
       norm_num }⟩

/-- The Borel σ-algebra on `G_m(ℚ_3) = ℚ_3ˣ`. -/
abbrev unitsMeasurableSpace : MeasurableSpace ℚ_[3]ˣ := borel _

attribute [local instance] unitsMeasurableSpace

/-- `ℚ_3ˣ` with its Borel σ-algebra is a Borel space. -/
theorem unitsBorelSpace : BorelSpace ℚ_[3]ˣ := ⟨rfl⟩

attribute [local instance] unitsBorelSpace

/-- `G_m(ℤ_3) = ℤ_3ˣ = {x : |x|_3 = 1}`, a compact open subgroup of `ℚ_3ˣ`. -/
def unitsIntegers : TopologicalSpace.PositiveCompacts ℚ_[3]ˣ where
  carrier := Units.val ⁻¹' Metric.sphere 0 1
  isCompact' := by
    refine (Units.isEmbedding_val₀.isInducing.isCompact_preimage_iff ?_).2 (isCompact_sphere 0 1)
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    exact ⟨Units.mk0 x hx0, rfl⟩
  interior_nonempty' := by
    rw [((IsUltrametricDist.isOpen_sphere (0 : ℚ_[3]) one_ne_zero).preimage
      Units.continuous_val).interior_eq]
    exact ⟨1, by simp⟩

/-- Right translation by `g` on `ℚ_3ˣ` is the preimage under left multiplication by
`g⁻¹` (`ℚ_3ˣ` is commutative). -/
theorem units_op_smul_eq_preimage (g : ℚ_[3]ˣ) (A : Set ℚ_[3]ˣ) :
    MulOpposite.op g • A = (fun h => g⁻¹ * h) ⁻¹' A := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, ← MulOpposite.op_inv, op_smul_eq_mul,
    mul_comm]

/-- Model: the group case `X = G = G_m` over `ℚ_3` (`q = 3`, `|X(F_3)| = |G(F_3)| = 2`,
`dim G = dim X = 1`, `η = 1`, `X(o) = G(o) = ℤ_3ˣ`): the Haar measure on `ℚ_3ˣ` with
`vol(ℤ_3ˣ) = 1 = (2/2) · 3^{1 - 1}` is the normalised unramified eigenmeasure (9.3). -/
def gmHaarModel :
    NormalizedEigenmeasure ℚ_[3]ˣ ℚ_[3]ˣ 1 (unitsIntegers : Set ℚ_[3]ˣ) 3 2 2 1 1 :=
  haveI : LocallyCompactSpace ℚ_[3]ˣ := unitsIntegers.locallyCompactSpace_of_group
  { measure := Measure.haarMeasure unitsIntegers
    isLocallyFiniteMeasure := inferInstance
    isCompact_Xo := unitsIntegers.isCompact
    isOpen_Xo := (IsUltrametricDist.isOpen_sphere (0 : ℚ_[3]) one_ne_zero).preimage
      Units.continuous_val
    one_lt_q := by norm_num
    cardG_pos := by norm_num
    smul_apply := fun g A => by
      rw [units_op_smul_eq_preimage, measure_preimage_mul, MonoidHom.one_apply, ENNReal.coe_one,
        one_mul]
    measure_integral := by
      rw [Measure.haarMeasure_self]
      norm_num }

/-- Test, the group case `X = G = G_m` over `ℚ_3` with `X(o) = G(o) = ℤ_3ˣ`: every normalised
eigenmeasure is the Haar measure on `ℚ_3ˣ` with `vol(ℤ_3ˣ) = 1`. -/
theorem normalizedEigenmeasure_gm_eq_haarMeasure
    (μ : NormalizedEigenmeasure ℚ_[3]ˣ ℚ_[3]ˣ 1 (unitsIntegers : Set ℚ_[3]ˣ) 3 2 2 1 1) :
    μ.measure = Measure.haarMeasure unitsIntegers := by
  have := μ.isLocallyFiniteMeasure
  have : SecondCountableTopology ℚ_[3]ˣ :=
    Units.isEmbedding_val₀.isInducing.secondCountableTopology
  have : μ.measure.IsMulLeftInvariant := by
    rw [← forall_measure_preimage_mul_iff]
    intro g A _
    rw [← inv_inv g, ← units_op_smul_eq_preimage, μ.smul_apply, MonoidHom.one_apply,
      ENNReal.coe_one, one_mul]
  refine ((Measure.haarMeasure_eq_iff unitsIntegers μ.measure).2 ?_).symm
  rw [μ.measure_integral]
  norm_num

/-- Unitarity (7.11): `f ↦ η(g)^{1/2} f(x·g)` preserves `∫ |f|² dμ`. -/
theorem unitaryAction_lintegral {G Xf : Type*} [Group G] [TopologicalSpace G] [MulAction Gᵐᵒᵖ Xf]
    [TopologicalSpace Xf] [ContinuousSMul Gᵐᵒᵖ Xf] [MeasurableSpace Xf] [BorelSpace Xf]
    {η : G →* ℝ≥0} {Xo : Set Xf} {q cX cG dG dX : ℕ}
    (μ : NormalizedEigenmeasure G Xf η Xo q cX cG dG dX) (g : G) (f : Xf → ℂ) :
    ∫⁻ x, ‖NormalizedEigenmeasure.unitaryAction η g f x‖ₑ ^ 2 ∂μ.measure =
      ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ.measure := by
  have hmap : μ.measure.map (MeasurableEquiv.smul (MulOpposite.op g)) =
      ((η g⁻¹ : ℝ≥0) : ℝ≥0∞) • μ.measure := by
    ext A hA
    rw [Measure.map_apply (MeasurableEquiv.measurable _) hA, Measure.smul_apply, smul_eq_mul,
      ← μ.smul_apply]
    congr 1
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  have hsq : ‖(((NNReal.sqrt (η g) : ℝ)) : ℂ)‖ₑ ^ 2 = ((η g : ℝ≥0) : ℝ≥0∞) := by
    rw [enorm_eq_nnnorm, Complex.nnnorm_real, ← enorm_eq_nnnorm, NNReal.enorm_eq, ← ENNReal.coe_pow,
      NNReal.sq_sqrt]
  have hpt : ∀ x, ‖NormalizedEigenmeasure.unitaryAction η g f x‖ₑ ^ 2 =
      ((η g : ℝ≥0) : ℝ≥0∞) * ‖f (MulOpposite.op g • x)‖ₑ ^ 2 := fun x => by
    rw [NormalizedEigenmeasure.unitaryAction, enorm_mul, mul_pow, hsq]
  have hone : ((η g : ℝ≥0) : ℝ≥0∞) * ((η g⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, ENNReal.coe_one]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  have := lintegral_map_equiv (μ := μ.measure) (fun y => ‖f y‖ₑ ^ 2)
    (MeasurableEquiv.smul (MulOpposite.op g))
  rw [hmap, lintegral_smul_measure] at this
  show ((η g : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, ‖f ((MeasurableEquiv.smul (MulOpposite.op g)) x)‖ₑ ^ 2
    ∂μ.measure = _
  rw [← this, smul_eq_mul, ← mul_assoc, hone, one_mul]

end Eigenmeasure

section Parity

/-- Characterisation: if the half-twists cancel, the total half-twist is independent of the square
root `r`. -/
theorem cancels_total_eq {ι A : Type*} [Fintype ι] [CommGroup A] {w : ι → ℤ}
    (hw : HalfTwist.Cancels w) {a r r' : A} (hr : r ^ 2 = a) (hr' : r' ^ 2 = a) :
    HalfTwist.total w r = HalfTwist.total w r' := by
  have hsum : ∀ (s : A) (t : Finset ι), ∏ i ∈ t, s ^ w i = s ^ (∑ i ∈ t, w i) := by
    intro s t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]
  obtain ⟨m, hm⟩ := hw
  have hm2 : ∑ i, w i = 2 * m := by rw [hm]; ring
  simp only [HalfTwist.total, hsum, hm2, zpow_mul]
  norm_cast
  rw [hr, hr']

/-- Non-instance: a single half-twist (`w = (1)`) does not cancel. -/
theorem not_cancels_single : ¬ HalfTwist.Cancels ![(1 : ℤ)] := by
  simp [HalfTwist.Cancels]

/-- Two half-twists (`w = (1, 1)`) cancel: `√q · √q = q`. -/
theorem cancels_pair : HalfTwist.Cancels ![(1 : ℤ), 1] :=
  ⟨1, by simp⟩

end Parity

end NormalizationSanity
