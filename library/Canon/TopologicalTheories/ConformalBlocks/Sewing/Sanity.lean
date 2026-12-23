/-
Tests of the conformal weights, the sewing elements and the terms of a sewn series.
-/
import Canon.Bordism.ModularFunctor.Sanity
import Canon.TopologicalTheories.ConformalBlocks.Labels.Sanity
import Canon.TopologicalTheories.ConformalBlocks.Plumbing.Sanity
import Canon.TopologicalTheories.ConformalBlocks.Sewing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Compatible
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.ConformalWeight
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Energy
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.SewnSeries
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Uniqueness
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.WeightForm
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.VacuaFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.SmallParameter
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Glueing
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.SewnProducts
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.UnmarkedScalar

/-!
# Tests of sewing

* The weights `m (m + 2) / (4 (K + 2))` of `sl(2)`, `1/3` for both fundamental weights of `sl(3)`
  at level one, and the energy of the highest vector in general.
* Sewing elements exist for every label, are unique up to a scalar, are not zero, and cannot be
  shifted; the modes of index one of a coroot take their degree one to `-2 K` times degree zero.
* At `sl(2)`, level one, the weight one and `t = 16` the coefficients are `2 h` and `32 h`.
* At every glueing, with any marked points, product forms are sewn from product forms; on the
  plumbed torus a form which does not vanish is not sewn from zero forms at the parameter
  `exp (-P)`; at a parameter which is not positive nothing is asked.
* Each label and degree enters a sewn product with its power of `t`, and one factor has to serve
  all the indices.
* The modular functor of the vacua sews: sewing identifications exist; doubled on the surfaces
  with four marked points, or on those without marked points, one is no longer sewing.
* Sewing identifications exist at every level, and sections which are not zero vanish nowhere.
-/

noncomputable section

open scoped TensorProduct Manifold
open QuantumGroup CFT LieAlgebra ModularFunctor

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks.SewingTest

/-- A weight of `sl(2)`. -/
def spin (K m : ℕ) (hm : m ≤ K) : Weight 2 K :=
  ⟨fun _ => m, (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
    ⟨fun _ => Nat.cast_nonneg m, by simpa using hm⟩⟩

/-- The conformal weights of `sl(2)`. -/
theorem conformalWeight_spin (K m : ℕ) (hm : m ≤ K) :
    conformalWeight (spin K m hm) = (m : ℝ) * (m + 2) / (4 * (K + 2)) := by
  have h : (K : ℝ) + 2 ≠ 0 := by positivity
  simp [conformalWeight, spin]
  field_simp
  ring

/-- At level one the weight one of `sl(2)` has conformal weight `1/4`. -/
theorem conformalWeight_spin_one : conformalWeight (spin 1 1 le_rfl) = 1 / 4 := by
  rw [conformalWeight_spin]
  norm_num

/-- The two fundamental weights of `sl(3)` have conformal weight `1/3` at level one. -/
theorem conformalWeight_fundamental :
    conformalWeight (⟨![1, 0], (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
        ⟨fun i => by fin_cases i <;> decide, by decide⟩⟩ : Weight 3 1) = 1 / 3 ∧
      conformalWeight (⟨![0, 1], (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
        ⟨fun i => by fin_cases i <;> decide, by decide⟩⟩ : Weight 3 1) = 1 / 3 := by
  constructor <;> simp [conformalWeight, Fin.sum_univ_two] <;> norm_num

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ}

/-- The weight zero has conformal weight zero. -/
theorem conformalWeight_zeroWeight : conformalWeight (zeroWeight hN (K := K)) = 0 := by
  simp [conformalWeight, zeroWeight]

/-- The conformal weight is Sugawara's energy of the highest vector. -/
theorem sugawaraOperator_slHighestVector (w : Weight N K) :
    sugawaraOperator hN w 0 (slHighestVector hN w) =
      (conformalWeight w : ℂ) • slHighestVector hN w := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, rfl⟩ := (labelEquiv n K).surjective w
  refine (sugawara_zero_highestVector (Module.finBasis ℂ (SpecialLinear.sl (Fin (n + 2)) ℂ))
    (fun _ _ => rfl) SpecialLinear.traceForm_nondegenerate (isIntegrableModule_slRep hN b)
    (isSmoothModule_slRep hN (labelEquiv n K b)) _
    (diagonalCoordinates_sub fun i => (b.1 i : ℂ)) (sum_diagonalCoordinates _)).trans ?_
  rw [← sum_min_form_casimir, conformalWeight]
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_ofNat]
  rw [div_eq_inv_mul]
  rfl

/-- Every label has sewing elements with its dual. -/
theorem exists_isSewingElements (a : LevelLabel hN K) :
    ∃ γ, IsSewingElements hN a.weight (LabelSet.dual a).weight γ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, hb⟩ := (labelEquiv n K).surjective a.weight
  have hd : labelEquiv n K b.rev = (LabelSet.dual a).weight :=
    Subtype.ext ((labelEquiv_rev_coe b).trans (congrArg (fun w => dualWeight w.1) hb))
  rw [← hb, ← hd]
  obtain ⟨γ, z, Δ, hneg, hsew, h0, hz, -, -, hL, hv, -⟩ :=
    exists_sewingElements_sugawara (Module.finBasis ℂ (SpecialLinear.sl (Fin (n + 2)) ℂ))
      (fun _ _ => rfl) SpecialLinear.traceForm_nondegenerate
      (isIntegrableModule_slRep hN b) (isIntegrableModule_slRep hN b.rev) rfl
      (isSmoothModule_slRep hN (labelEquiv n K b)) (isSmoothModule_slRep hN (labelEquiv n K b.rev))
  have hΔ : Δ = (conformalWeight (labelEquiv n K b) : ℂ) :=
    smul_left_injective ℂ (isIntegrableHighestWeight_slRep hN (labelEquiv n K b)).2.1
      (hv.symm.trans (sugawaraOperator_slHighestVector hN _))
  exact ⟨γ, hneg, fun h => hz (topInclusion_injective _ _ ((h0.symm.trans h).trans
    (map_zero _).symm)), fun d => hΔ ▸ hL d, hsew⟩

variable {hN}

/-- The zero sequence is no family of sewing elements. -/
theorem not_isSewingElements_zero (w w' : Weight N K) : ¬ IsSewingElements hN w w' 0 :=
  fun h => h.2.1 rfl

/-- Sewing elements cannot be added to their shift. -/
theorem not_isSewingElements_add_shift {w w' : Weight N K}
    {γ : ℤ → slModule hN w ⊗[ℂ] slModule hN w'} (h : IsSewingElements hN w w' γ) :
    ¬ IsSewingElements hN w w' fun d => γ d + γ (d - 1) := by
  rintro ⟨-, -, hL, -⟩
  have h1 := hL 1
  simp only [map_add, h.2.2.1, sub_self, smul_add, Int.cast_one, Int.cast_zero, add_zero,
    add_smul, one_smul] at h1
  exact h.2.1 (by linear_combination (norm := module) -h1)

/-- A multiple of sewing elements is one. -/
theorem isSewingElements_smul {w w' : Weight N K}
    {γ : ℤ → slModule hN w ⊗[ℂ] slModule hN w'} (h : IsSewingElements hN w w' γ) {a : ℂ}
    (ha : a ≠ 0) : IsSewingElements hN w w' fun d => a • γ d :=
  ⟨fun d hd => by simp [h.1 d hd], smul_ne_zero ha h.2.1,
    fun d => by simp [h.2.2.1 d, smul_comm a],
    fun n d x => by simp only [map_smul]; rw [← smul_add, h.2.2.2 n d x, smul_zero]⟩

/-- Sewing elements of a label and its dual are unique up to one scalar. -/
theorem isSewingElements_unique {a : LevelLabel hN K}
    {γ γ' : ℤ → slModule hN a.weight ⊗[ℂ] slModule hN (LabelSet.dual a).weight}
    (h : IsSewingElements hN a.weight (LabelSet.dual a).weight γ)
    (h' : IsSewingElements hN a.weight (LabelSet.dual a).weight γ') :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ d, γ' d = c • γ d :=
  h.exists_eq_smul h'

/-- In degree zero sewing elements are invariant under the zero modes of the two factors. -/
theorem rTensor_add_lTensor_zero {w w' : Weight N K}
    {γ : ℤ → slModule hN w ⊗[ℂ] slModule hN w'} (h : IsSewingElements hN w w' γ)
    (x : SpecialLinear.sl (Fin N) ℂ) :
    (AffineLaurent.modeMap (slRep hN w) 0 x).rTensor (slModule hN w') (γ 0) +
      (AffineLaurent.modeMap (slRep hN w') 0 x).lTensor (slModule hN w) (γ 0) = 0 := by
  simpa using h.2.2.2 0 0 x

/-- **The sign of the invariance**: the modes of index one of a coroot in the two factors carry
degree one to `-2 K` times degree zero. -/
theorem rTensor_lTensor_one {w w' : Weight N K}
    {γ : ℤ → slModule hN w ⊗[ℂ] slModule hN w'} (h : IsSewingElements hN w w' γ) {i j : Fin N}
    (hij : i ≠ j) :
    (AffineLaurent.modeMap (slRep hN w) 1 (SpecialLinear.singleSubSingle i j 1)).rTensor
        (slModule hN w')
        ((AffineLaurent.modeMap (slRep hN w') 1 (SpecialLinear.singleSubSingle i j 1)).lTensor
          (slModule hN w) (γ 1)) = -((2 * K : ℂ) • γ 0) := by
  set x : SpecialLinear.sl (Fin N) ℂ := SpecialLinear.singleSubSingle i j (1 : ℂ) with hx
  have hxx : slTraceForm N x x = 2 := by
    simp [hx, slTraceForm, LieSubalgebra.matrixTraceForm_apply, mul_sub, sub_mul,
      Matrix.single_mul_single_of_ne, hij, hij.symm]
    norm_num
  set A := AffineLaurent.modeMap (slRep hN w') with hA
  have h1 : (A 1 x).lTensor (slModule hN w) (γ 0) = 0 := by
    simpa [h.1 (-1) (by norm_num)] using h.2.2.2 (-1) 0 x
  have h2 := eq_neg_of_add_eq_zero_left (h.2.2.2 1 0 x)
  rw [zero_add] at h2
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply, h2, map_neg, neg_inj, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have c := congrArg (fun f : Module.End ℂ (slModule hN w') => f.lTensor (slModule hN w) (γ 0))
    ((AffineLaurent.currents (slRep hN w') (isSmoothModule_slRep hN w')).commutator 1 (-1) x x)
  change ((A 1 x ∘ₗ A (-1) x) - (A (-1) x ∘ₗ A 1 x)).lTensor (slModule hN w) (γ 0) = _ at c
  simp [LinearMap.lTensor_sub, LinearMap.lTensor_comp, h1, hxx, Module.End.one_eq_id] at c
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply, mul_comm]
  exact c

/-- The first coefficients at the weight `1/4` and `t = 16`. -/
theorem sewingCoefficient_spin (h : ℂ → ℂ) :
    sewingCoefficient h (spin 1 1 le_rfl) 16 0 = 2 * h 16 ∧
      sewingCoefficient h (spin 1 1 le_rfl) 16 1 = 32 * h 16 := by
  have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast_mul zero_le_two]
    norm_num
  constructor
  · rw [sewingCoefficient, conformalWeight_spin_one, Nat.cast_zero, add_zero, h2]
    norm_num [mul_comm]
  · rw [sewingCoefficient, conformalWeight_spin_one, Nat.cast_one, Real.rpow_add (by norm_num),
      h2, Real.rpow_one]
    norm_num
    ring

/-- The constant one is a factor of sewing. -/
theorem isSewingFactor_one : IsSewingFactor 1 :=
  ⟨analyticAt_const, rfl⟩

/-- Neither zero nor two is a factor of sewing. -/
theorem not_isSewingFactor_const :
    ¬ IsSewingFactor (0 : ℂ → ℂ) ∧ ¬ IsSewingFactor fun _ => 2 :=
  ⟨fun h => zero_ne_one h.2, fun h => by norm_num [IsSewingFactor] at h⟩

/-- Complex conjugation has a complex derivative nowhere. -/
theorem not_differentiableAt_conj (z : ℂ) : ¬ DifferentiableAt ℂ (starRingEnd ℂ) z := fun h => by
  have e := (h.hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
  have e1 : fderiv ℂ (starRingEnd ℂ) z 1 = 1 := by simpa using DFunLike.congr_fun e 1
  have eI : fderiv ℂ (starRingEnd ℂ) z Complex.I = -Complex.I := by
    simpa using DFunLike.congr_fun e Complex.I
  have hs := (fderiv ℂ (starRingEnd ℂ) z).map_smul Complex.I 1
  rw [smul_eq_mul, mul_one, smul_eq_mul, e1, mul_one, eI] at hs
  norm_num [Complex.ext_iff] at hs

/-- A function with the value one at zero which is not holomorphic there is no factor. -/
theorem not_isSewingFactor_one_add_conj :
    ¬ IsSewingFactor fun z => 1 + starRingEnd ℂ z :=
  fun h => not_differentiableAt_conj 0 (by simpa using h.1.differentiableAt.sub_const (1 : ℂ))

/-- A complex derivative at zero alone does not make a factor. -/
theorem not_isSewingFactor_one_add_mul_conj :
    ¬ IsSewingFactor fun z => 1 + z * starRingEnd ℂ z := by
  rintro ⟨h, -⟩
  obtain ⟨z, hz, hz0⟩ := ((h.eventually_analyticAt.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
  refine not_differentiableAt_conj z (((hz.differentiableAt.sub_const (1 : ℂ)).div
    differentiableAt_id hz0).congr_of_eventuallyEq ?_)
  filter_upwards [eventually_ne_nhds hz0] with w hw
  simp [hw]

section Sewn

open BordismB PlumbedTorus BordismB.SphereTorus PlumbingTest

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))} {m : ℕ}

/-- At a parameter which is not positive there are no plumbed curves, and nothing is asked. -/
theorem isSewnAt_of_nonpos (G : S.Glueing p q g S') (γ : SewingFamily hN K) (h : ℂ → ℂ) {t : ℝ}
    (ht : t ≤ 0) (l : S'.points → LevelLabel hN K) (c : PointedCurve S m)
    (Φ : FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S' l)))
    (Ψ : ∀ μ, FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))) :
    IsSewnAt G γ h t l c Φ Ψ :=
  fun _ hc => absurd hc.1 ht.not_gt

/-- A form which is one on the highest vector of the module of a weight. -/
def highestDual (w : Weight N K) : Module.Dual ℂ (slModule hN w) :=
  (Module.Projective.exists_dual_eq_one ℂ (isIntegrableHighestWeight_slRep hN w).2.1).choose

/-- The value on the highest vector. -/
theorem highestDual_apply (w : Weight N K) :
    highestDual (hN := hN) w (slHighestVector hN w) = 1 :=
  (Module.Projective.exists_dual_eq_one ℂ
    (isIntegrableHighestWeight_slRep hN w).2.1).choose_spec

/-- The zero forms are sewn from the zero forms. -/
theorem isSewnAt_zero (G : S.Glueing p q g S') (γ : SewingFamily hN K) (h : ℂ → ℂ) (t : ℝ)
    (l : S'.points → LevelLabel hN K) (c : PointedCurve S m) : IsSewnAt G γ h t l c 0 0 := by
  intro c' _ u' u _ _
  rw [show sewnTerm G γ h l c 0 u t = fun _ => (0 : ℂ) from funext fun i => mul_zero _]
  exact hasSum_zero

/-- The product of these forms over the points, at every pointed curve. -/
def productForm {S : MarkedSurface} (l : S.points → Weight N K) : FormFamily hN l := fun _ _ =>
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ _ ℂ).compLinearMap
    fun i => highestDual (hN := hN) (pointWeight hN l i))

/-- The labels of the torus, which has no marked point. -/
def torusLabels {r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2))} :
    (markedTorusWith ∅ r').points → LevelLabel hN K :=
  fun y => (Finset.notMem_empty _ y.2).elim

/-- On the torus plumbed with the parameter `exp (-P)` the product form is not sewn from zero
forms, whatever the sewing elements and the factor are. -/
theorem not_isSewnAt_torus (γ : SewingFamily hN K) (h : ℂ → ℂ) :
    ¬ IsSewnAt (glueing rays rays') γ h parameter torusLabels (sphereCurve rays)
      (productForm _) 0 := by
  intro H
  have e := H _ isPlumbed_torus (fun i => slHighestVector hN _) (fun μ i => slHighestVector hN _)
    (fun μ y => (Finset.notMem_empty _ y.2).elim) fun μ k => rfl
  have e0 : sewnTerm (glueing rays rays') γ h torusLabels (sphereCurve rays) 0
      (fun μ i => slHighestVector hN _) parameter = fun _ => (0 : ℂ) :=
    funext fun i => mul_zero _
  rw [e0] at e
  have e1 := e.unique hasSum_zero
  change PiTensorProduct.lift _ _ = 0 at e1
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply,
    Finset.prod_eq_one fun i _ => highestDual_apply (hN := hN) _] at e1
  exact one_ne_zero e1

/-- The value of the product form on a pure tensor. -/
theorem productForm_tprod {S : MarkedSurface} (l : S.points → Weight N K) (c : PointedCurve S m)
    (u : ∀ i, slModule hN (pointWeight hN l i)) :
    productForm (hN := hN) l m c (PiTensorProduct.tprod ℂ u) =
      (∏ y, highestDual (hN := hN) _ (u (Sum.inl y))) *
        ∏ k, highestDual (hN := hN) _ (u (Sum.inr k)) := by
  classical
  simp only [productForm, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  exact Fintype.prod_sum_type _

/-- The form which is one on the highest vector is one on its transports. -/
theorem highestDual_moduleCast {w w' : Weight N K} (h : w = w') :
    highestDual (hN := hN) w' (moduleCast hN h (slHighestVector hN w)) = 1 := by
  subst h
  exact highestDual_apply (hN := hN) w

open Classical ModularFunctor in
/-- The sequences which are the two highest vectors in degree zero of the trivial label and zero
otherwise. -/
def vacuumFamily : SewingFamily hN K := fun μ d =>
  if μ = LabelSet.one ∧ d = 0 then slHighestVector hN _ ⊗ₜ slHighestVector hN _ else 0

/-- A degree whose element is zero puts zero into the tensor. -/
theorem sewingTensor_eq_zero (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K) (d : ℤ) (hγ : γ μ d = 0)
    (u : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)) :
    sewingTensor G γ l μ d u = 0 := by
  rw [sewingTensor, hγ, map_zero]
  exact map_zero _

/-- The form which is one on the highest vector commutes with transport. -/
theorem highestDual_moduleCast_apply {w w' : Weight N K} (h : w = w') (v : slModule hN w) :
    highestDual (hN := hN) w' (moduleCast hN h v) = highestDual (hN := hN) w v := by
  subst h
  rfl

open ModularFunctor in
/-- At every glueing, with any further marked points and labels, the product forms are sewn from
the product forms with the factor one at every parameter: the trivial label alone contributes, in
degree zero, and at each point away from the two the tensors of the two surfaces agree. -/
theorem isSewnAt_productForm (G : S.Glueing p q g S') (t : ℝ) (l : S'.points → LevelLabel hN K)
    (c : PointedCurve S m) :
    IsSewnAt G vacuumFamily 1 t l c (productForm _) fun _ => productForm _ := by
  classical
  intro c' _ u' u hu hk
  have key : sewnTerm G vacuumFamily 1 l c (fun _ => productForm _) u t (LabelSet.one, 0) =
      productForm _ _ c' (PiTensorProduct.tprod ℂ u') := by
    have hc : sewingCoefficient (K := K) (1 : ℂ → ℂ)
        (LabelSet.one : LevelLabel hN K).weight t 0 = 1 := by
      rw [sewingCoefficient, show (LabelSet.one : LevelLabel hN K).weight = zeroWeight hN from rfl,
        conformalWeight_zeroWeight]
      simp
    refine (congrArg (· * _) hc).trans ((one_mul _).trans ?_)
    refine (congrArg _ (sewingTensor_of_eq_tmul _ _ _ _ (if_pos ⟨rfl, Int.ofNat_zero⟩) _)).trans ?_
    refine (productForm_tprod _ _ _).trans (Eq.trans ?_ (productForm_tprod _ _ _).symm)
    congr 1
    · let π : S'.points → S.points := fun y => ⟨G.collapse y, ((G.mem_points_iff y).1 y.2).2⟩
      have hπ : ∀ y, π y ≠ p ∧ π y ≠ q := fun y => by
        have h := G.bijOn_collapse.mapsTo ((G.mem_points_iff y).1 y.2).1
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
        exact ⟨fun e => h.1 (congrArg Subtype.val e), fun e => h.2 (congrArg Subtype.val e)⟩
      refine (Fintype.prod_of_injective π
        (fun y y' h => Subtype.ext (G.bijOn_collapse.injOn ((G.mem_points_iff y).1 y.2).1
          ((G.mem_points_iff y').1 y'.2).1 (congrArg Subtype.val h))) _ _
        (fun x hx => ?_) fun y => ?_).symm
      · have hpq : x = p ∨ x = q := by
          by_contra h
          obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x (fun e => h (Or.inl e))
            fun e => h (Or.inr e)
          exact hx ⟨y, Subtype.ext hy⟩
        rcases hpq with rfl | rfl
        · exact (congrArg _ ((@Function.update_of_ne _ _ (Classical.decEq _) _ _
            (fun h => G.isGlueingMap.1 (Sum.inl_injective h)) _ _).trans
              (@Function.update_self _ _ (Classical.decEq _) _ _ _))).trans
                (highestDual_moduleCast _)
        · exact (congrArg _ (@Function.update_self _ _ (Classical.decEq _) _ _ _)).trans
            (highestDual_moduleCast _)
      · refine (congrArg _ (hu LabelSet.one y (π y) rfl).symm).trans
          ((highestDual_moduleCast_apply _ _).trans ?_)
        exact congrArg _ (((@Function.update_of_ne _ _ (Classical.decEq _) _ _
          (fun h => (hπ y).2 (Sum.inl_injective h)) _ _).trans
            (@Function.update_of_ne _ _ (Classical.decEq _) _ _
              (fun h => (hπ y).1 (Sum.inl_injective h)) _ _))).symm
    · refine Finset.prod_congr rfl fun k _ => ?_
      exact congrArg _ (((@Function.update_of_ne _ _ (Classical.decEq _) _ _ Sum.inr_ne_inl _ _).trans
        (@Function.update_of_ne _ _ (Classical.decEq _) _ _ Sum.inr_ne_inl _ _)).trans (hk _ k))
  refine key ▸ hasSum_single (LabelSet.one, 0) fun i hi => ?_
  have h0 : vacuumFamily (hN := hN) i.1 i.2 = 0 :=
    if_neg fun h => hi (Prod.ext h.1 (by exact_mod_cast h.2))
  exact mul_eq_zero_of_right _
    ((congrArg _ (sewingTensor_eq_zero _ _ _ _ _ h0 _)).trans (map_zero _))

/-- The product forms are sewn near the sphere from the product forms. -/
theorem isSewnNear_productForm (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    IsSewnNear (glueing r r') (vacuumFamily (hN := hN) (K := K)) (sphereCurve r)
      (fun _ : Unit => torusLabels) (fun _ => productForm _) fun _ _ => productForm _ :=
  ⟨1, isSewingFactor_one, Filter.Eventually.of_forall fun t _ => isSewnAt_productForm _ t _ _⟩

/-- **A multiple of the product forms is sewn near the sphere from the product forms exactly
when it is the product forms**: there are plumbed tori for all small parameters, on which the
multiple is the value of the factor, and the factor tends to one. -/
theorem isSewnNear_smul_productForm_iff (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2))) (a : ℂ) :
    IsSewnNear (glueing r r') (vacuumFamily (hN := hN) (K := K)) (sphereCurve r)
      (fun _ : Unit => torusLabels) (fun _ => a • productForm _) (fun _ _ => productForm _) ↔
        a = 1 := by
  refine ⟨?_, fun ha => by simpa only [ha, one_smul] using isSewnNear_productForm r r'⟩
  rintro ⟨h, ⟨hh, h1⟩, hev⟩
  have hlim : Filter.Tendsto (fun t : ℝ => h t) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1) := by
    have hc : ContinuousAt h ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact hh.continuousAt
    have h' := (hc.comp Complex.continuous_ofReal.continuousAt).tendsto
    rw [Function.comp_apply, Complex.ofReal_zero, h1] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique ?_ hlim
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioc 0 parameter :=
    Ioc_mem_nhdsGT (Real.exp_pos _)
  filter_upwards [hev, hle] with t ht htp
  obtain ⟨c', hc⟩ := exists_isPlumbed_of_le r r' htp.1 htp.2
  let u' : ∀ i, slModule hN (pointWeight (m := 1) hN
      (labelWeight (MarkedSurface.Labeled.mk _ (torusLabels (r' := r') (hN := hN) (K := K)))) i) :=
    fun i => slHighestVector hN _
  obtain ⟨u, hu, hk⟩ := exists_compatible_tensor (glueing r r') torusLabels u'
  have e := (ht () c' hc u' u hu hk).unique
    (((isSewnAt_productForm (hN := hN) (glueing r r') t torusLabels (sphereCurve r) c' hc u' u hu hk).mul_left (h t)).congr_fun fun i => by
      simp only [sewnTerm, sewingCoefficient, Pi.one_apply]
      ring)
  have e1 : productForm (labelWeight (MarkedSurface.Labeled.mk _ (torusLabels (r' := r') (hN := hN) (K := K))))
      1 c' (PiTensorProduct.tprod ℂ u') = 1 := by
    refine (productForm_tprod _ _ _).trans ?_
    rw [Fintype.prod_eq_one _ fun y => highestDual_apply _,
      Fintype.prod_eq_one _ fun k => highestDual_apply _, one_mul]
  change a * _ = h t * _ at e
  rwa [e1, mul_one, mul_one] at e

/-- A pure element `a ⊗ b` is put with `a` at the first point and `b` at the second. -/
theorem sewingTensor_tmul (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K) (d : ℤ)
    (a : slModule hN μ.weight) (b : slModule hN (LabelSet.dual μ).weight) (hγ : γ μ d = a ⊗ₜ b)
    (u : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)) :
    haveI : DecidableEq
        (PointIndex (MarkedSurface.Labeled.mk S (G.label l μ)).toMarkedSurface m) :=
      Classical.decEq _
    sewingTensor G γ l μ d u = PiTensorProduct.tprod ℂ
      (Function.update (Function.update u (Sum.inl p)
        (moduleCast hN (congrArg LevelLabel.weight (G.label_left l μ).symm) a)) (Sum.inl q)
        (moduleCast hN (congrArg LevelLabel.weight (G.label_right l μ).symm) b)) :=
  sewingTensor_of_eq_tmul μ d a b hγ u

/-- **Every label and degree enters with its power of `t`**: multiples of products of forms are
sewn with the sum over all of them as scalar, and where a plumbed curve exists with no other. -/
theorem isSewnAt_dualProduct_iff {φ : ∀ w : Weight N K, Module.Dual ℂ (slModule hN w)}
    (hφ : ∀ w, φ w (slHighestVector hN w) = 1) {G : S.Glueing p q g S'}
    {γ : SewingFamily hN K} {h : ℂ → ℂ} {t : ℝ} {l : S'.points → LevelLabel hN K}
    {c : PointedCurve S m} {a : LevelLabel hN K → ℂ} {b s : ℂ}
    (hs : HasSum (fun i : LevelLabel hN K × ℕ =>
      h t * ((t ^ (conformalWeight i.1.weight + i.2) : ℝ) : ℂ) *
        (a i.1 * dualPair φ i.1.weight (LabelSet.dual i.1).weight (γ i.1 i.2))) s)
    {c' : PointedCurve S' m} (hc : PointedCurve.IsPlumbed G c t c') :
    IsSewnAt G γ h t l c (b • dualProduct φ _) (fun μ => a μ • dualProduct φ _) ↔ b = s :=
  ⟨fun H => eq_of_isSewnAt_dualProduct hφ hs hc H, fun e => e ▸ isSewnAt_dualProduct hs⟩

/-- **One factor serves all the indices**: two indices may each be sewn near the sphere with a
factor of its own without being sewn near it together. -/
theorem isSewnNear_needs_common_factor
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    ∃ (γ : SewingFamily (le_rfl : 2 ≤ 2) 4)
      (l : (markedTorusWith ∅ r').points → LevelLabel (le_rfl : 2 ≤ 2) 4)
      (Φ : FormFamily le_rfl (labelWeight (MarkedSurface.Labeled.mk _ l)))
      (Ψ : Bool → ∀ μ, FormFamily le_rfl
        (labelWeight (MarkedSurface.Labeled.mk _ ((glueing r r').label l μ)))),
      (∀ i, IsSewnNear (glueing r r') γ (sphereCurve r) (fun _ : Unit => l) (fun _ => Φ)
        fun _ => Ψ i) ∧
      ¬ IsSewnNear (glueing r r') γ (sphereCurve r) (fun _ : Bool => l) (fun _ => Φ) Ψ :=
  exists_isSewnNear_each_not_common r r'

/-- The factor of the series scales the sewn form, and only one value at a plumbed curve is sewn:
so the factor and the elements fix the scale. -/
theorem eq_smul_of_isSewnAt {G : S.Glueing p q g S'} {γ : SewingFamily hN K} {h : ℂ → ℂ} {t : ℝ}
    {l : S'.points → LevelLabel hN K} {c : PointedCurve S m}
    {Φ Φ' : FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S' l))}
    {Ψ : ∀ μ, FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))} {r : ℂ}
    (H : IsSewnAt G γ h t l c Φ Ψ) (H' : IsSewnAt G γ (fun z => r * h z) t l c Φ' Ψ)
    {c' : PointedCurve S' m} (hc : PointedCurve.IsPlumbed G c t c')
    (u' : ∀ i, slModule hN (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i)) :
    Φ' m c' (PiTensorProduct.tprod ℂ u') = r * Φ m c' (PiTensorProduct.tprod ℂ u') := by
  obtain ⟨u, hu, hk⟩ := exists_compatible_tensor G l u'
  exact (H' c' hc u' u hu hk).unique (H.smul_factor r c' hc u' u hu hk)

open ModularFunctor in
/-- A sewing identification determines the sections near the degenerate curve: two vectors whose
components have the same values at the curve `c` have the same values at the curves plumbed from
`c` with small parameters. -/
theorem eventually_eq_of_isSewing {V : BordismB.ModularFunctor (LevelLabel hN K)}
    {e : SectionIdentification V} (hV : IsSewing V e) (G : S.Glueing p q g S')
    (c : PointedCurve S m) (hc : c.IsAdapted g) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ (l : S'.points → LevelLabel hN K)
      (x x' : V.obj (MarkedSurface.Labeled.mk S' l)),
      (∀ μ, (e _ (V.glueIso G l x μ)).1 m c = (e _ (V.glueIso G l x' μ)).1 m c) →
        ∀ c', PointedCurve.IsPlumbed G c t c' →
          ∀ u' : ∀ i, slModule hN (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i),
            (e _ x).1 m c' (PiTensorProduct.tprod ℂ u') =
              (e _ x').1 m c' (PiTensorProduct.tprod ℂ u') := by
  obtain ⟨γ, -, h⟩ := hV
  obtain ⟨f, -, hev⟩ := h S S' p q g G m c hc
  filter_upwards [hev] with t ht l x x' hxx c' hc' u'
  obtain ⟨u, hu, hu'⟩ := exists_compatible_tensor G l u'
  exact (ht ⟨l, x⟩ c' hc' u' u hu hu').unique
    (((ht ⟨l, x'⟩ c' hc' u' u hu hu')).congr_fun fun i =>
      congrArg (sewingCoefficient f i.1.weight t i.2 * ·) (LinearMap.congr_fun (hxx i.1) _))

/-- Two on a surface with four marked points, one on the others. -/
def fourPointScalar (X : MarkedSurface) : ℂˣ :=
  if X.points.card = 4 then Units.mk0 2 two_ne_zero else 1

/-- An identification, doubled on the surfaces with four marked points. -/
def doubleFourPointed {V : BordismB.ModularFunctor (LevelLabel hN K)}
    (e : SectionIdentification V) : SectionIdentification V :=
  QuantisationTheory.SewnScalars.scaled fourPointScalar e

/-- **A sewing identification doubled on the surfaces with four marked points is not sewing**:
one family of elements serves the glueing of a sphere to the torus and that of two spheres to a
sphere, and elements are unique up to a scalar. -/
theorem not_isSewing_doubleFourPointed
    {V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 0)} {e : SectionIdentification V}
    (H : IsSewing V e) : ¬ IsSewing V (doubleFourPointed e) := by
  rintro ⟨γ', hγ', H'⟩
  obtain ⟨γ, hγ, H⟩ := H
  have : Subsingleton (LevelLabel (le_rfl : 2 ≤ 2) 0) :=
    (Nat.card_eq_one_iff_unique.1 (LevelLabel.Test.natCard_two 0)).1
  obtain ⟨r, -, hr₀⟩ := isSewingElements_unique (hγ LabelSet.one) (hγ' LabelSet.one)
  have hr : ∀ a d, γ' a d = r • γ a d := fun a => by
    obtain rfl : a = LabelSet.one := Subsingleton.elim _ _
    exact hr₀
  -- the sphere glued to the torus
  let l : (markedTorusWith ∅ rays').points → LevelLabel (le_rfl : 2 ≤ 2) 0 := torusLabels
  have : Nontrivial (V.obj (MarkedSurface.Labeled.mk (markedTorusWith ∅ rays') l)) :=
    Module.nontrivial_of_finrank_eq_succ (n := 0)
      ((ModularFunctorSanity.finrank_obj_torus V rays' l).trans (LevelLabel.Test.natCard_two 0))
  obtain ⟨x, hx⟩ := exists_ne (0 : V.obj (MarkedSurface.Labeled.mk (markedTorusWith ∅ rays') l))
  obtain ⟨m₁, c₁, hc₁, hp₁⟩ := PointedCurve.exists_isAdapted (glueing rays rays')
  have h₁ := QuantisationTheory.SewnScalars.mul_scalar_eq fourPointScalar (G := glueing rays rays') hr hc₁ hp₁ hx
    (H _ _ _ _ _ _ m₁ c₁ hc₁) (H' _ _ _ _ _ _ m₁ c₁ hc₁)
  -- two spheres glued to a sphere
  let a := MarkedSurface.standardNumbering 2 0
  obtain ⟨g₂, hg₂⟩ := StandardSpheres.exists_isGlueingMap_pair (MarkedSurface.standardPoints 2)
    (MarkedSurface.standardPoints 2) (MarkedSurface.standardRay 2) (MarkedSurface.standardRay 2) a a
  obtain ⟨G, -⟩ := StandardSpheres.exists_glueing_standardSphere_concat (m := 1) (n := 1) 0 0 g₂ hg₂
  let S₂ := MarkedSurface.markedSphere (MarkedSurface.standardPoints 2) (MarkedSurface.standardRay 2)
  let l₂ : MarkedSurface.standardPoints 2 → LevelLabel (le_rfl : 2 ≤ 2) 0 := fun _ => LabelSet.one
  have : Nontrivial (V.obj (MarkedSurface.Labeled.mk S₂ l₂)) :=
    Module.nontrivial_of_finrank_eq_succ (R := ℂ) (n := 0)
      ((V.finrank_sphere_two (MarkedSurface.standardPoints 2) (MarkedSurface.standardRay 2) l₂
        (MarkedSurface.standardNumbering 2 0) (MarkedSurface.standardNumbering 2 1)
        ((MarkedSurface.standardNumbering 2).injective.ne (by decide)) fun z => by
          obtain ⟨j, rfl⟩ := (MarkedSurface.standardNumbering 2).surjective z
          fin_cases j <;> simp).1 (Subsingleton.elim _ _))
  obtain ⟨y, hy⟩ :=
    exists_ne (0 : V.obj (MarkedSurface.Labeled.mk S₂ l₂))
  obtain ⟨m₂, c₂, hc₂, hp₂⟩ := PointedCurve.exists_isAdapted G
  have h₂ := QuantisationTheory.SewnScalars.mul_scalar_eq fourPointScalar (G := G) hr hc₂ hp₂ hy
    (H _ _ _ _ _ _ m₂ c₂ hc₂) (H' _ _ _ _ _ _ m₂ c₂ hc₂)
  have e₁ : fourPointScalar (markedPoleSphere 0 ∅ rays) = 1 := if_neg fun h => by
    change (poles ∪ ∅).card = 4 at h
    simp [poles, north_ne_south] at h
  have e₂ : fourPointScalar (markedTorusWith ∅ rays') = 1 := if_neg fun h => by
    change (∅ : Finset (Manifold.FlatTorus 2)).card = 4 at h
    simp at h
  have e₃ : fourPointScalar ((MarkedSurface.standardSphere 2).union
      (MarkedSurface.standardSphere 2)) = Units.mk0 2 two_ne_zero := if_pos <| by
    change ((MarkedSurface.standardPoints 2).disjSum (MarkedSurface.standardPoints 2)).card = 4
    simp [MarkedSurface.standardPoints]
  have e₄ : fourPointScalar (MarkedSurface.standardSphere 2) = 1 := if_neg fun h => by
    change (MarkedSurface.standardPoints 2).card = 4 at h
    simp [MarkedSurface.standardPoints] at h
  rw [e₁, e₂, Units.val_one, mul_one] at h₁
  change r * ((fourPointScalar ((MarkedSurface.standardSphere 2).union
      (MarkedSurface.standardSphere 2)) : ℂˣ) : ℂ) =
    ((fourPointScalar (MarkedSurface.standardSphere 2) : ℂˣ) : ℂ) at h₂
  rw [e₃, e₄, h₁] at h₂
  norm_num at h₂

end Sewn

/-- **Curves with further points count**: a sewing identification doubled on the surfaces without
marked points, which have no other curves, is not sewing. -/
theorem not_isSewing_doubleUnmarked
    {V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 0)} {e : SectionIdentification V}
    (H : IsSewing V e) : ¬ IsSewing V (QuantisationTheory.SewnScalars.doubleUnmarked e) :=
  QuantisationTheory.SewnScalars.not_isSewing_doubleUnmarked H

/-- **There are glueing isomorphisms which are sewing**: those of the sections of the vacua, at
level zero as at every other level. -/
theorem exists_isSewing :
    ∃ (V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 0)) (e : SectionIdentification V),
      IsSewing V e :=
  let ⟨V, e, he⟩ := exists_isVacuaIdentification_level (le_rfl : 2 ≤ 2) 0
  ⟨V, e, he.2.2⟩

/-- **Sewing fixes the scale**: the identification of some modular functor is sewing, and doubled on
the surfaces with four marked points it is not.  The factor cannot take up the ratio, as its value
at zero is one, nor can the elements, which serve all glueings. -/
theorem exists_isSewing_not_isSewing_fourPointed :
    ∃ (V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 0)) (e : SectionIdentification V),
      IsSewing V e ∧ ¬ IsSewing V fun X => (e X).trans (LinearEquiv.smulOfUnit
        (if X.1.points.card = 4 then Units.mk0 2 two_ne_zero else 1)) :=
  let ⟨V, e, h⟩ := exists_isSewing
  ⟨V, e, h, not_isSewing_doubleFourPointed h⟩

open scoped Classical in
/-- **Curves with further points count**: neither is it doubled on the surfaces without marked
points, whose curves all have further points. -/
theorem exists_isSewing_not_isSewing_unmarked :
    ∃ (V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 0)) (e : SectionIdentification V),
      IsSewing V e ∧ ¬ IsSewing V fun X => (e X).trans (LinearEquiv.smulOfUnit
        (if X.1.points = ∅ ∧ Nonempty X.1.surface.carrier then Units.mk0 2 two_ne_zero else 1)) :=
  let ⟨V, e, h⟩ := exists_isSewing
  ⟨V, e, h, not_isSewing_doubleUnmarked h⟩

/-- **Sewn sections do not vanish**: there are glueing isomorphisms which are sewing such that the
section of a vector which is not zero has, at every curve, a value which is not zero. -/
theorem exists_isSewing_forall_ne_zero :
    ∃ (V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 0)) (e : SectionIdentification V),
      IsSewing V e ∧ ∀ X (x : V.obj X), x ≠ 0 →
        ∀ (m : ℕ) (c : PointedCurve X.1 m), (e X x).1 m c ≠ 0 :=
  let ⟨V, e, h⟩ := exists_isSewing
  ⟨V, e, h, fun X _ hx _ c h0 => hx ((e X).map_eq_zero_iff.1
    ((bijective_vacuumValue le_rfl (labelWeight X) c).1
      ((Subtype.ext h0).trans (map_zero _).symm)))⟩

/-- **Every level has glueing isomorphisms which are sewing**, for all `sl(N)`. -/
theorem exists_isSewing_level {N : ℕ} (hN : 2 ≤ N) (K : ℕ) :
    ∃ (V : BordismB.ModularFunctor (LevelLabel hN K)) (e : SectionIdentification V), IsSewing V e :=
  let ⟨V, e, he⟩ := exists_isVacuaIdentification_level hN K
  ⟨V, e, he.2.2⟩

/-- Inserting a pair replaces the two factors, in this order, and keeps the others. -/
theorem insertPair_tmul {ι : Type*} [DecidableEq ι] {H : ι → Type*} [∀ i, AddCommGroup (H i)]
    [∀ i, Module ℂ (H i)] {i j : ι} (hij : i ≠ j) (u : ∀ k, H k) (a : H i) (b : H j) :
    insertPair hij u (a ⊗ₜ b) =
      PiTensorProduct.tprod ℂ (Function.update (Function.update u i a) j b) :=
  rfl

end FarTopology.ConformalBlocks.SewingTest

end
