/-
Tests of the vacua of pointed curves, of their propagation and of the operators of motions.
-/
import Canon.TopologicalTheories.ConformalBlocks.Vacua
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Propagation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.ConformalWeight
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Energy
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Independence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.SlModule
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.OnePointSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Pointed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.PointedPropagation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Properties
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.TwoPointSphere
import Canon.QuantumRep.SUn.Vacua
import Canon.Bordism.ModularFunctor.Sanity
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.VacuaFunctor
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.Labels
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveUnion

/-!
# Tests of the vacua

* The operators at weight `0` are those of the bundle of vacua over Fuchsian curves; the field
  `ℓ d/ds` differentiates loops along it, so a motion differentiates tuples of loops, and `s d/ds`
  acts on the highest vector of the weight `1` of `sl(2)` at level `1` by `-1/4`.
* On a connected curve the vacua are the vacua of a labelled pointed curve, and on every curve
  they are finite-dimensional and propagate bijectively.
* Without points every form is a vacuum, rotations at several points add, and a field at one
  point acts at that point alone.
* A marked point has the given weight and a further point the weight `0`.
* The sphere with one point has a line of vacua at the weight `0` and none at another weight; the
  sphere with two points has a line for dual weights and none otherwise. With weights `a`, `b` and
  `1` of `sl(2)` at three points there is a line when `a` and `b` differ by one and none otherwise.
* The torus without marked points has as many dimensions of vacua as there are weights.
* Propagation along the identity is equality, along a permutation it permutes the factors, and a
  new point takes the highest vector; the sphere with one marked point and one further point
  extends the one without it, and its vacuum of weight `0` propagates to one non-zero vacuum.
* The chosen modules stand for all integrable modules of the same highest weights: on others the
  vacua, propagation and the operators of motions are the same.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB CFT LieAlgebra QuantumGroup HahnSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks.VacuaTest

section General

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {S : MarkedSurface} {m : ℕ}

/-- At weight `0` the operator of a field is the one of the bundle of vacua over Fuchsian
curves. -/
theorem fieldOperator_zeroWeight (ℓ : LaurentSeries ℂ) :
    fieldOperator hN (zeroWeight (K := K) hN) ℓ = QuantumRep.SUn.vectorFieldOperator hN K ℓ :=
  rfl

/-- The field `sᵏ d/ds` acts by `-L (k - 1)`. -/
theorem fieldOperator_single (w : Weight N K) (k : ℤ) :
    fieldOperator hN w (single k 1) = -sugawaraOperator hN w (k - 1) := by
  rw [fieldOperator, single_mul_single, one_mul, show -1 + k = k - 1 by ring,
    LaurentSeries.seriesOperator_single]

/-- **The operator of a field differentiates loops along it.** -/
theorem fieldOperator_loop (w : Weight N K) (ℓ f : LaurentSeries ℂ)
    (x : SpecialLinear.sl (Fin N) ℂ) :
    fieldOperator hN w ℓ * (slRep hN w).toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ x)) -
        (slRep hN w).toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ x)) * fieldOperator hN w ℓ =
      (slRep hN w).toLieHom (AffineLaurent.loop _ _
        ((ℓ * (single (-1) 1 * LaurentSeries.eulerDerivation ℂ f)) ⊗ₜ x)) := by
  have : NeZero N := ⟨by omega⟩
  let b := Module.finBasis ℂ (SpecialLinear.sl (Fin N) ℂ)
  have h := AffineLaurent.seriesOperator_commutator_loop (slRep hN w)
    (isSmoothModule_slRep hN w) (exists_sugawaraOperator_apply_eq_zero hN w)
    (fun n f x => AffineLaurent.sugawara_commutator_loop SpecialLinear.traceForm_nondegenerate
      b (slRep hN w) (isSmoothModule_slRep hN w) (SpecialLinear.sum_lie_lie_dualBasis_trace b)
      (by exact_mod_cast (show K + N ≠ 0 by omega)) n f x)
    (single (-1) 1 * ℓ) f x
  rw [show ℓ * (single (-1) 1 * LaurentSeries.eulerDerivation ℂ f) =
    single (-1) 1 * ℓ * LaurentSeries.eulerDerivation ℂ f by ring]
  simp only [fieldOperator, neg_mul, mul_neg]
  refine Eq.trans ?_ ((congrArg Neg.neg h).trans (neg_neg _))
  abel

/-- **A field at one point acts at that point alone**: whether the point is marked or further,
`sᵏ d/ds` there and zero elsewhere apply `-L (k - 1)` to the factor there and keep the others. -/
theorem motionOperator_single_index [DecidableEq (PointIndex S m)] (l : S.points → Weight N K)
    (i : PointIndex S m) (k : ℤ) (u : ∀ j, slModule hN (pointWeight hN l j)) :
    motionOperator hN l (Function.update 0 i (single k 1)) (PiTensorProduct.tprod ℂ u) =
      PiTensorProduct.tprod ℂ
        (Function.update u i (-sugawaraOperator hN (pointWeight hN l i) (k - 1) (u i))) := by
  rw [motionOperator, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [PiTensorProduct.map_tprod]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self, fieldOperator_single, LinearMap.neg_apply]
    · simp [hj]
  · intro j _ hj
    rw [PiTensorProduct.map_tprod]
    exact MultilinearMap.map_coord_zero _ j (by simp [fieldOperator, hj])
  · exact fun h => absurd (Finset.mem_univ i) h

/-- **A marked point keeps its weight, not the dual one, and a further point has weight `0`**:
the constant coroot loops act on the highest vectors there by the given integers and by zero. -/
theorem loop_coroot_highestVector (l : S.points → Weight N K) (a : Fin (N - 1)) :
    let h := (1 : LaurentSeries ℂ) ⊗ₜ[ℂ] SpecialLinear.singleSubSingle (R := ℂ)
      (⟨a, by omega⟩ : Fin N) (⟨a + 1, by omega⟩ : Fin N) 1
    (∀ p, (slRep hN (pointWeight hN l (Sum.inl p : PointIndex S m))).toLieHom
        (AffineLaurent.loop _ _ h) (slHighestVector hN _) =
      ((l p).1 a : ℂ) • slHighestVector hN _) ∧
    ∀ k, (slRep hN (pointWeight hN l (Sum.inr k : PointIndex S m))).toLieHom
        (AffineLaurent.loop _ _ h) (slHighestVector hN _) = 0 := by
  refine ⟨fun p => (isIntegrableHighestWeight_slRep hN
    (pointWeight hN l (Sum.inl p : PointIndex S m))).2.2.2.2.1 a, fun k => ?_⟩
  refine ((isIntegrableHighestWeight_slRep hN
    (pointWeight hN l (Sum.inr k : PointIndex S m))).2.2.2.2.1 a).trans ?_
  simp [pointWeight, zeroWeight]
  exact zero_smul _ _

/-- **The chosen module of a weight stands for every other one**: an integrable module of this
highest weight is isomorphic to it by an intertwiner that keeps the highest vectors. -/
theorem exists_equiv_pointWeight (l : S.points → Weight N K) (i : PointIndex S m) {M : Type*}
    [AddCommGroup M] [Module ℂ M]
    {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M}
    {v : M} (h : IsIntegrableHighestWeight N K (pointWeight hN l i) ρ v) :
    ∃ e : slModule hN (pointWeight hN l i) ≃ₗ[ℂ] M,
      (∀ u x, e ((slRep hN (pointWeight hN l i)).toLieHom u x) = ρ.toLieHom u (e x)) ∧
        e (slHighestVector hN (pointWeight hN l i)) = v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact exists_equiv_slModule hN _ h

end General

section OtherModules

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {S : MarkedSurface} {m : ℕ}
  {M : PointIndex S m → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
  {ρ : ∀ i, AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N)
    (K : ℂ) (M i)} {v : ∀ i, M i}

/-- **The vacua do not depend on the chosen modules**: for any other integrable modules of the
weights, isomorphisms with the chosen ones carry the vacua to the forms on the others that vanish
on the image of the functions holomorphic off the points. -/
theorem exists_equiv_mem_vacua_iff [DecidableEq (PointIndex S m)] (c : PointedCurve S m)
    (l : S.points → Weight N K)
    (h : ∀ i, IsIntegrableHighestWeight N K (pointWeight hN l i) (ρ i) (v i)) :
    ∃ e : ∀ i, slModule hN (pointWeight hN l i) ≃ₗ[ℂ] M i,
      ∀ ψ : Module.Dual ℂ (⨂[ℂ] i, M i),
        ψ ∘ₗ (PiTensorProduct.congr e).toLinearMap ∈ vacua hN c l ↔
          ψ ∈ (conformalRelations c.insertion ρ).dualAnnihilator := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  choose e he hv using fun i => exists_equiv_slModule hN _ (h i)
  refine ⟨e, fun ψ => ?_⟩
  rw [vacua, ← map_congr_conformalRelations _ ρ e he c.insertion,
    Submodule.mem_dualAnnihilator, Submodule.mem_dualAnnihilator]
  constructor
  · rintro H _ ⟨w, hw, rfl⟩
    exact H w (by convert SetLike.mem_coe.1 hw)
  · exact fun H w hw => H _ ⟨w, SetLike.mem_coe.2 (by convert hw), rfl⟩

/-- **Propagation does not depend on the chosen modules and highest vectors**: with other modules
at the larger set of points, a new point takes the highest vector of its own module. -/
theorem exists_equiv_isPropagation_iff {m₀ : ℕ} (j : Fin m₀ ↪ Fin m) (l : S.points → Weight N K)
    (h : ∀ i, IsIntegrableHighestWeight N K (pointWeight hN l i) (ρ i) (v i)) :
    ∃ e : ∀ i, slModule hN (pointWeight hN l i) ≃ₗ[ℂ] M i,
      (∀ i u x, e i ((slRep hN (pointWeight hN l i)).toLieHom u x) = (ρ i).toLieHom u (e i x)) ∧
      ∀ (Φ : Module.Dual ℂ (StateSpace hN l m₀)) (ψ : Module.Dual ℂ (⨂[ℂ] i, M i)),
        IsPropagation hN j l Φ (ψ ∘ₗ (PiTensorProduct.congr e).toLinearMap) ↔
          ∀ (u : ∀ i : PointIndex S m₀, slModule hN (pointWeight hN l i)) (y : ∀ i, M i),
            (∀ p, y (Sum.inl p) = e (Sum.inl p) (u (Sum.inl p))) →
              (∀ k, y (Sum.inr (j k)) = e (Sum.inr (j k)) (u (Sum.inr k))) →
                (∀ k ∉ Set.range j, y (Sum.inr k) = v (Sum.inr k)) →
                  ψ (PiTensorProduct.tprod ℂ y) = Φ (PiTensorProduct.tprod ℂ u) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  choose e he hv using fun i => exists_equiv_slModule hN _ (h i)
  refine ⟨e, he, fun Φ ψ => ⟨fun H u y hp hj hnew => ?_, fun H u u' hp hj hnew => ?_⟩⟩
  · have := H u (fun i => (e i).symm (y i)) (fun p => (e _).symm_apply_eq.2 (hp p))
      (fun k => (e _).symm_apply_eq.2 (hj k))
      fun k hk => by
        rw [hnew k hk, ← hv (Sum.inr k), LinearEquiv.symm_apply_apply]
        rfl
    simpa using this
  · have := H u (fun i => e i (u' i)) (fun p => by rw [hp]) (fun k => by rw [hj])
      fun k hk => by
        rw [hnew k hk, ← hv (Sum.inr k)]
        rfl
    simpa using this

/-- **The operator of a motion does not depend on the chosen modules**: on other modules it is
given by Sugawara's operators there. -/
theorem exists_equiv_motionOperator [NeZero N] [DecidableEq (PointIndex S m)]
    (l : S.points → Weight N K)
    (h : ∀ i, IsIntegrableHighestWeight N K (pointWeight hN l i) (ρ i) (v i))
    (hs : ∀ i, AffineLaurent.IsSmoothModule (ρ i)) :
    ∃ e : ∀ i, slModule hN (pointWeight hN l i) ≃ₗ[ℂ] M i,
      (∀ i u x, e i ((slRep hN (pointWeight hN l i)).toLieHom u x) = (ρ i).toLieHom u (e i x)) ∧
      ∀ (i : PointIndex S m) (k : ℤ) (x : StateSpace hN l m),
        PiTensorProduct.congr e (motionOperator hN l (Function.update 0 i (single k 1)) x) =
          PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
            (-(AffineLaurent.currents (ρ i) (hs i)).sugawara SpecialLinear.traceForm_nondegenerate
              (Module.finBasis ℂ (SpecialLinear.sl (Fin N) ℂ)) (slTraceForm_isSymm N) (N : ℂ)
              (k - 1))) (PiTensorProduct.congr e x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  choose e he hv using fun i => exists_equiv_slModule hN _ (h i)
  refine ⟨e, he, fun i k x => ?_⟩
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    simp only [map_smul, PiTensorProduct.map_tprod, PiTensorProduct.congr_tprod,
      motionOperator_single_index]
    congr 2
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self, map_neg, LinearMap.neg_apply, neg_inj]
      exact map_sugawara _ _ _ _ _ _ (e j).toLinearMap (fun m y z => he _ _ z) _ _
    · simp [Function.update_of_ne hj]
  | add a b ha hb => simp only [map_add, ha, hb]

end OtherModules

/-- **The weight of the doublet of `sl(2)` at level `1` is `1/4`.** -/
theorem fieldOperator_doublet (w : Weight 2 1) (hw : w.1 = fun _ => 1) :
    fieldOperator le_rfl w (single 1 1) (slHighestVector le_rfl w) =
      (-(1 : ℂ) / 4) • slHighestVector le_rfl w := by
  obtain ⟨w, hmem⟩ := w
  subst hw
  rw [fieldOperator_single, LinearMap.neg_apply, show (1 : ℤ) - 1 = 0 by ring]
  let a : CFT.Propagation.LevelLabel 0 1 := ⟨fun _ => 1, by simp⟩
  have hw : labelEquiv 0 1 a = ⟨fun _ => 1, hmem⟩ := rfl
  have hI := isIntegrableModule_slRep (n := 0) (le_rfl : 2 ≤ 2) a
  rw [hw] at hI
  have : NeZero 2 := ⟨by omega⟩
  have hv := sugawara_zero_highestVector_slTwo (fun _ _ => rfl)
    SpecialLinear.traceForm_nondegenerate hI (isSmoothModule_slRep le_rfl _)
    (Module.finBasis ℂ (SpecialLinear.sl (Fin 2) ℂ))
  rw [show sugawaraOperator le_rfl ⟨fun _ => 1, hmem⟩ 0 (slHighestVector le_rfl _) = _ from hv,
    ← neg_smul]
  norm_num

/-- **The operator of a motion differentiates a tuple of loops along its fields**: its bracket
with the sum over the points of `f i ⊗ x` is that sum for the derivatives `ℓ i (d/ds) f i`. -/
theorem motionOperator_loop {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {S : MarkedSurface} {m : ℕ}
    (l : S.points → Weight N K) (ℓ f : PointIndex S m → LaurentSeries ℂ)
    (x : SpecialLinear.sl (Fin N) ℂ) :
    haveI := Classical.decEq (PointIndex S m)
    motionOperator hN l ℓ * tupleAction (fun i => slRep hN (pointWeight hN l i)) f x -
        tupleAction (fun i => slRep hN (pointWeight hN l i)) f x * motionOperator hN l ℓ =
      tupleAction (fun i => slRep hN (pointWeight hN l i))
        (fun i => ℓ i * (single (-1) 1 * LaurentSeries.eulerDerivation ℂ (f i))) x := by
  let := Classical.decEq (PointIndex S m)
  have hM : motionOperator hN l ℓ = tupleOperator (fun i => slModule hN (pointWeight hN l i))
      (fun i => fieldOperator hN (pointWeight hN l i) (ℓ i)) := by
    rw [tupleOperator_apply]
    rfl
  rw [hM, ← tupleOperator_loop, tupleOperator_commutator, ← tupleOperator_loop]
  exact congrArg _ (funext fun i => fieldOperator_loop hN _ (ℓ i) (f i) x)

/-- The rotations `s d/ds` at points of weight `1` add their weights. -/
theorem motionOperator_doublet (S : MarkedSurface) (l : S.points → Weight 2 1)
    (hl : ∀ p, (l p).1 = fun _ => 1) :
    motionOperator (S := S) (m := 0) le_rfl l (fun _ => single 1 1)
        (PiTensorProduct.tprod ℂ fun i => slHighestVector le_rfl (pointWeight le_rfl l i)) =
      (-(Fintype.card S.points : ℂ) / 4) •
        PiTensorProduct.tprod ℂ fun i => slHighestVector le_rfl (pointWeight le_rfl l i) := by
  let := Classical.decEq (PointIndex S 0)
  let v : ∀ i : PointIndex S 0, slModule le_rfl (pointWeight le_rfl l i) :=
    fun i => slHighestVector le_rfl (pointWeight le_rfl l i)
  have hv : ∀ i : PointIndex S 0,
      fieldOperator le_rfl (pointWeight le_rfl l i) (single 1 1) (v i) = (-(1 : ℂ) / 4) • v i :=
    fun i =>
      match i with
      | Sum.inl p => fieldOperator_doublet _ (hl p)
      | Sum.inr k => Fin.elim0 k
  rw [motionOperator, LinearMap.sum_apply]
  rw [Finset.sum_eq_card_nsmul (b := (-(1 : ℂ) / 4) • PiTensorProduct.tprod ℂ v) fun i _ => ?_]
  swap
  · rw [PiTensorProduct.map_tprod]
    have e : (fun j => Function.update (fun j => (LinearMap.id : Module.End ℂ
          (slModule le_rfl (pointWeight le_rfl l j)))) i
        (fieldOperator le_rfl (pointWeight le_rfl l i) (single 1 1)) j (v j)) =
        Function.update v i ((-(1 : ℂ) / 4) • v i) := funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self]
        exact hv j
      · simp [hj]
    refine (congrArg (PiTensorProduct.tprod ℂ) e).trans ?_
    rw [MultilinearMap.map_update_smul, Function.update_eq_self]
  · rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, add_zero]
    ring_nf
    rfl

section Connected

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {S : MarkedSurface} {m : ℕ}

/-- Without points every form is a vacuum. -/
theorem vacua_eq_top (c : PointedCurve S m) (l : S.points → Weight N K)
    [IsEmpty (PointIndex S m)] : vacua hN c l = ⊤ := by
  refine eq_top_iff.2 fun Φ _ => (Submodule.mem_dualAnnihilator _).2 fun w hw => ?_
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨_, _, _, _, _, _, rfl⟩ := hx; simp
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r _ _ hx => rw [map_smul, hx, smul_zero]

/-- **On a connected curve the vacua are those of the labelled pointed curve.** -/
theorem vacua_eq_slVacua_pointWeight (c : PointedCurve S m) (l : S.points → Weight N K)
    [ConnectedSpace c.complexStructure.Curve] [Nonempty (PointIndex S m)] :
    haveI := Classical.decEq (PointIndex S m)
    vacua hN c l = slVacua hN c.insertion (pointWeight hN l) :=
  vacua_eq_slVacua hN c l

/-- **The vacua of a pointed curve, connected or not, are finite-dimensional.** -/
theorem finiteDimensional_vacua_curve (c : PointedCurve S m) (l : S.points → Weight N K) :
    FiniteDimensional ℂ (vacua hN c l) :=
  finiteDimensional_vacua hN c l

/-- **Propagation of vacua is a bijection between the vacua of a curve with more points and
those with fewer.** -/
theorem existsUnique_isPropagation {m' : ℕ} {j : Fin m ↪ Fin m'} {c : PointedCurve S m}
    {c' : PointedCurve S m'} (h : IsExtension j c c') (l : S.points → Weight N K)
    (Φ : vacua hN c l) : ∃! Φ' : vacua hN c' l, IsPropagation hN j l Φ.1 Φ'.1 := by
  obtain ⟨e, he⟩ := exists_vacua_equiv_isPropagation hN h (l := l)
  refine ⟨e.symm Φ, by simpa using he (e.symm Φ), fun Φ' hΦ' => ?_⟩
  exact Subtype.ext (IsPropagation.eq_right h Φ'.2 (e.symm Φ).2 hΦ' (by simpa using he (e.symm Φ)))

/-- **The sphere with one point of weight not zero has no vacuum.** -/
theorem vacua_sphere_eq_bot (w : Weight N K) (hw : w.1 ≠ 0) :
    vacua hN OnePointSphere.curve (fun _ => w) = ⊥ := by
  let := Classical.decEq (PointIndex OnePointSphere.surface 0)
  rw [vacua_eq_slVacua]
  exact slVacua_eq_bot_of_unique hN OnePointSphere.holomorphicOneForms_curve _ _ hw

/-- **The sphere with one point of weight zero has a line of vacua.** -/
theorem finrank_vacua_sphere_zero :
    Module.finrank ℂ (vacua hN OnePointSphere.curve fun _ => zeroWeight (K := K) hN) = 1 := by
  let := Classical.decEq (PointIndex OnePointSphere.surface 0)
  rw [vacua_eq_slVacua]
  obtain ⟨e, -⟩ := exists_slVacua_equiv_of_unique hN OnePointSphere.holomorphicOneForms_curve
    OnePointSphere.curve.insertion (pointWeight hN fun _ => zeroWeight (K := K) hN) rfl
  rw [e.finrank_eq, Module.finrank_self]

/-- **On a disjoint union the vacua are tensor products**: two pointed curves are the parts of one
on the disjoint union, and for all weights its vacua are the tensor product of theirs. -/
theorem exists_vacua_equiv_tensor {T : MarkedSurface} {n : ℕ} (c₁ : PointedCurve S m)
    (c₂ : PointedCurve T n) :
    ∃ c : PointedCurve (S.union T) (m + n),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := c₁.complexStructure.Curve)
          (M' := c.complexStructure.Curve) Sum.inl ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := c₂.complexStructure.Curve)
          (M' := c.complexStructure.Curve) Sum.inr ∧
        ∀ l : (S.union T).points → Weight N K,
          Nonempty (vacua hN c l ≃ₗ[ℂ] vacua hN c₁ (l ∘ MarkedSurface.sumInl S T) ⊗[ℂ]
            vacua hN c₂ (l ∘ MarkedSurface.sumInr S T)) := by
  obtain ⟨c, hc⟩ := PointedCurve.exists_isUnion c₁ c₂
  refine ⟨c, hc.1, hc.2.1, fun l => ?_⟩
  obtain ⟨e, -⟩ := exists_vacua_equiv_union hN hc (l ∘ MarkedSurface.sumInl S T)
    (l ∘ MarkedSurface.sumInr S T) l (fun _ => rfl) fun _ => rfl
  exact ⟨e.symm⟩

/-- **Two spheres with one point of weight zero each have a line of vacua.** -/
theorem exists_finrank_vacua_two_spheres :
    ∃ c : PointedCurve (OnePointSphere.surface.union OnePointSphere.surface) 0,
      Module.finrank ℂ (vacua hN c fun _ => zeroWeight (K := K) hN) = 1 := by
  obtain ⟨c, -, -, h⟩ := exists_vacua_equiv_tensor hN OnePointSphere.curve OnePointSphere.curve
  obtain ⟨e⟩ := h fun _ => zeroWeight (K := K) hN
  refine ⟨c, ?_⟩
  rw [e.finrank_eq, Module.finrank_tensorProduct]
  exact congrArg₂ (· * ·) (finrank_vacua_sphere_zero hN) (finrank_vacua_sphere_zero hN)

/-- The two points of the sphere marked at its poles, read as those of a labelled pointed
curve. -/
theorem nonempty_vacua_twoPointSphere_equiv (l : TwoPointSphere.surface.points → Weight N K) :
    haveI := Classical.decEq (PointIndex TwoPointSphere.surface 0)
    Nonempty (vacua hN TwoPointSphere.curve l ≃ₗ[ℂ]
      slVacua hN (TwoPointSphere.curve.insertion.reindex TwoPointSphere.pointEquiv)
        fun o => pointWeight hN l (TwoPointSphere.pointEquiv o)) := by
  let := Classical.decEq (PointIndex TwoPointSphere.surface 0)
  have : Nonempty (PointIndex TwoPointSphere.surface 0) := ⟨TwoPointSphere.pointEquiv none⟩
  obtain ⟨E, -⟩ := exists_slVacua_equiv_reindex hN TwoPointSphere.pointEquiv
    TwoPointSphere.curve.insertion (pointWeight hN l)
  exact ⟨(LinearEquiv.ofEq _ _ (vacua_eq_slVacua hN TwoPointSphere.curve l)).trans E.symm⟩

/-- **The sphere with two points of dual weights has a line of vacua.** -/
theorem finrank_vacua_twoPointSphere (l : TwoPointSphere.surface.points → Weight N K)
    (h : (l (TwoPointSphere.markedPole RoundSphere.pos)).1 =
      dualWeight (l (TwoPointSphere.markedPole RoundSphere.neg)).1) :
    Module.finrank ℂ (vacua hN TwoPointSphere.curve l) = 1 := by
  let := Classical.decEq (PointIndex TwoPointSphere.surface 0)
  obtain ⟨E⟩ := nonempty_vacua_twoPointSphere_equiv hN l
  obtain ⟨e⟩ := nonempty_slVacua_equiv_of_two hN TwoPointSphere.holomorphicOneForms_curve
    (TwoPointSphere.curve.insertion.reindex TwoPointSphere.pointEquiv)
    (fun o => pointWeight hN l (TwoPointSphere.pointEquiv o)) h
  rw [(E.trans e).finrank_eq, Module.finrank_self]

/-- **The sphere with two points of weights which are not dual has no vacuum.** -/
theorem vacua_twoPointSphere_eq_bot (l : TwoPointSphere.surface.points → Weight N K)
    (h : (l (TwoPointSphere.markedPole RoundSphere.pos)).1 ≠
      dualWeight (l (TwoPointSphere.markedPole RoundSphere.neg)).1) :
    vacua hN TwoPointSphere.curve l = ⊥ := by
  let := Classical.decEq (PointIndex TwoPointSphere.surface 0)
  obtain ⟨E⟩ := nonempty_vacua_twoPointSphere_equiv hN l
  have h0 := slVacua_eq_bot_of_two hN TwoPointSphere.holomorphicOneForms_curve
    (TwoPointSphere.curve.insertion.reindex TwoPointSphere.pointEquiv)
    (fun o => pointWeight hN l (TwoPointSphere.pointEquiv o)) h
  refine (Submodule.eq_bot_iff _).2 fun Φ hΦ => ?_
  have h1 : E ⟨Φ, hΦ⟩ = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 h0 _ (E ⟨Φ, hΦ⟩).2)
  exact congrArg Subtype.val (E.map_eq_zero_iff.1 h1)

/-- **Fusion with the doublet of `sl(2)`**: on the sphere with three marked points of weights `a`,
`b` and `1` the vacua form a line when `a` and `b` differ by one, and there are none otherwise. -/
theorem finrank_vacua_doublet {K m : ℕ} {P : Finset (ClosedOrientedManifold.sphere 2).carrier}
    {R : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier))}
    (l : P → Weight 2 K) (x y z : P) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ w : P, w = x ∨ w = y ∨ w = z) (hz : (l z).1 = fun _ => 1)
    (c : PointedCurve (MarkedSurface.markedSphere P R) m) :
    Module.finrank ℂ (vacua le_rfl c l) =
      if |(l y).1 0 - (l x).1 0| = 1 then 1 else 0 := by
  classical
  have := connectedSpace_markedSphere c
  have hz' : (l z).1 = boxShift (0 + 2) 0 := by
    rw [hz]; funext i; fin_cases i; rfl
  refine (finrank_vacua_of_points_box (n := 0) le_rfl c l (isOfType_markedSphere c) x y z
    hxy hxz hyz h hz').trans (if_congr ?_ rfl rfl)
  have h0 : ∀ k : Fin 2, boxShift 2 k 0 = if k = 0 then 1 else -1 := by decide
  have he : ∀ k : Fin 2, dualWeight (l y).1 = (l x).1 + boxShift 2 k ↔
      (l y).1 0 = (l x).1 0 + boxShift 2 k 0 := fun k =>
    ⟨fun e => congrFun e 0, fun e => funext fun i => by fin_cases i; exact e⟩
  rw [abs_eq zero_le_one]
  refine ⟨fun ⟨k, e⟩ => ?_, fun e => ?_⟩
  · have := (he k).1 e
    rw [h0] at this
    split_ifs at this <;> omega
  · rcases e with e | e
    · exact ⟨0, (he 0).2 (by rw [h0, if_pos rfl]; omega)⟩
    · exact ⟨1, (he 1).2 (by rw [h0, if_neg one_ne_zero]; omega)⟩

/-- **The torus has as many vacua as there are weights**: without marked points the space has the
dimension `(N - 1 + K).choose K`, for `sl(2)` that is `K + 1`. -/
theorem finrank_vacua_torus {N : ℕ} (hN : 2 ≤ N) (K : ℕ) {m : ℕ}
    {r : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2))}
    (l : (SphereTorus.markedTorusWith ∅ r).points → LevelLabel hN K)
    (c : PointedCurve (SphereTorus.markedTorusWith ∅ r) m) :
    Module.finrank ℂ (vacua hN c fun p => (l p).weight) = (N - 1 + K).choose K := by
  obtain ⟨V, e, -⟩ := exists_isVacuaIdentification_level hN K
  exact (finrank_flatSections hN _ c).symm.trans ((e (.mk _ l)).finrank_eq.symm.trans
    ((ModularFunctorSanity.finrank_obj_torus V r l).trans
      (QuantisationTheory.LevelLabels.natCard_levelLabel hN K)))

/-- **The operator does not depend on the further points of weight `0`**: for fields without pole
at the new points, a form which propagates takes the operator on more points to the one on
fewer. -/
theorem isPropagation_motionOperator {m' : ℕ} {j : Fin m ↪ Fin m'} {l : S.points → Weight N K}
    {Φ : Module.Dual ℂ (StateSpace hN l m)} {Φ' : Module.Dual ℂ (StateSpace hN l m')}
    (h : IsPropagation hN j l Φ Φ') (ℓ : PointIndex S m → LaurentSeries ℂ)
    (ℓ' : PointIndex S m' → LaurentSeries ℂ) (hℓ : ∀ i, ℓ' (i.map id j) = ℓ i)
    (hnew : ∀ k ∉ Set.range j, ∀ n < 0, (ℓ' (Sum.inr k)).coeff n = 0) :
    IsPropagation hN j l (Φ ∘ₗ motionOperator hN l ℓ) (Φ' ∘ₗ motionOperator hN l ℓ') :=
  fun _ _ hp hj hv => h.apply_tprod_extend hp hj hv ℓ ℓ' hℓ hnew

/-- Propagation along the identity is equality. -/
theorem isPropagation_refl_iff (l : S.points → Weight N K)
    (Φ Φ' : Module.Dual ℂ (StateSpace hN l m)) :
    IsPropagation hN (Function.Embedding.refl _) l Φ Φ' ↔ Φ' = Φ := by
  constructor
  · intro h
    refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
    exact h u u (fun _ => rfl) (fun _ => rfl) fun k hk => absurd ⟨k, rfl⟩ hk
  · rintro rfl u u' hp hj _
    congr 2
    funext i
    rcases i with p | k
    · exact hp p
    · exact hj k

/-- The factors of a tuple moved along a permutation of the further points. -/
def permute (l : S.points → Weight N K) (σ : Equiv.Perm (Fin m))
    (u : ∀ i : PointIndex S m, slModule hN (pointWeight hN l i)) :
    ∀ i : PointIndex S m, slModule hN (pointWeight hN l i)
  | Sum.inl p => u (Sum.inl p)
  | Sum.inr k => u (Sum.inr (σ.symm k))

/-- **Propagation follows the index map**: along a permutation of the further points it permutes
the factors. -/
theorem isPropagation_perm_iff (l : S.points → Weight N K) (σ : Equiv.Perm (Fin m))
    (Φ Φ' : Module.Dual ℂ (StateSpace hN l m)) :
    IsPropagation hN σ.toEmbedding l Φ Φ' ↔
      ∀ u, Φ' (PiTensorProduct.tprod ℂ (permute hN l σ u)) = Φ (PiTensorProduct.tprod ℂ u) := by
  constructor
  · intro h u
    refine h u _ (fun _ => rfl) (fun k => ?_) fun k hk => absurd ⟨σ.symm k, by simp⟩ hk
    show u (Sum.inr (σ.symm (σ k))) = u (Sum.inr k)
    rw [σ.symm_apply_apply]
  · intro h u u' hp hj _
    rw [← h u]
    congr 2
    funext i
    rcases i with p | k
    · exact hp p
    · have := hj (σ.symm k)
      rw [Equiv.coe_toEmbedding, σ.apply_symm_apply] at this
      exact this

/-- The sphere with a marked point at one pole and a further point at the other, with the
stereographic coordinates. -/
def extendedSphere : PointedCurve OnePointSphere.surface 1 where
  complexStructure := OnePointSphere.complexStructure
  insertion := ⟨⟨⟨fun i => TwoPointSphere.pole (i.elim (fun _ => RoundSphere.pos) fun _ =>
        RoundSphere.neg), by
      rintro (⟨p, hp⟩ | k) (⟨q, hq⟩ | k') h
      · exact congrArg Sum.inl (Subtype.ext ((Finset.mem_singleton.1 hp).trans
          (Finset.mem_singleton.1 hq).symm))
      · exact absurd h TwoPointSphere.pole_pos_ne_neg
      · exact absurd h.symm TwoPointSphere.pole_pos_ne_neg
      · exact congrArg Sum.inr (Subsingleton.elim k k')⟩,
      fun i => RoundSphere.poleChart (i.elim (fun _ => RoundSphere.pos) fun _ => RoundSphere.neg)⟩,
    fun i => ⟨RoundSphere.poleChart_mem_maximalAtlas _,
      (RoundSphere.poleChart _).map_target (Set.mem_univ 0),
      RoundSphere.poleCoordinate_poleInverse _ 0⟩⟩
  point_inl p := (Finset.mem_singleton.1 p.2).symm
  exists_point_mem x :=
    have ⟨i, hi⟩ := OnePointSphere.curve.exists_point_mem x
    ⟨i.elim (fun p => Sum.inl p) fun k => k.elim0, by
      rcases i with p | k
      exacts [hi, k.elim0]⟩
  coord_ray p := OnePointSphere.curve.coord_ray p

/-- **The sphere with the further point extends the sphere with one point.** -/
theorem isExtension_extendedSphere :
    IsExtension ⟨Fin.elim0, fun i => i.elim0⟩ OnePointSphere.curve extendedSphere := by
  refine ⟨mdifferentiable_id, fun i => ?_⟩
  rcases i with p | k
  · exact ⟨rfl, Filter.EventuallyEq.rfl⟩
  · exact k.elim0

/-- **Example**: the vacuum of weight `0` of the sphere with one point propagates to a vacuum
with the further point which is not zero. -/
theorem exists_isPropagation_extendedSphere :
    ∃ Φ : vacua hN OnePointSphere.curve (fun _ => zeroWeight (K := K) hN),
      ∃ Φ' : vacua hN extendedSphere (fun _ => zeroWeight (K := K) hN), Φ' ≠ 0 ∧
        IsPropagation hN ⟨Fin.elim0, fun i => i.elim0⟩ _ Φ.1 Φ'.1 := by
  have : Nontrivial (vacua hN OnePointSphere.curve fun _ => zeroWeight (K := K) hN) :=
    Module.nontrivial_of_finrank_eq_succ (R := ℂ) (finrank_vacua_sphere_zero hN)
  obtain ⟨Φ, hΦ⟩ := exists_ne (0 : vacua hN OnePointSphere.curve fun _ => zeroWeight (K := K) hN)
  obtain ⟨e, he⟩ := exists_vacua_equiv_isPropagation hN isExtension_extendedSphere
    (l := fun _ => zeroWeight (K := K) hN)
  exact ⟨Φ, e.symm Φ, fun h => hΦ (e.symm.map_eq_zero_iff.1 h), by simpa using he (e.symm Φ)⟩

end Connected

/-- **A new point takes the highest vector**: the form `ψ` at one new point propagates the form
`1` without points when `ψ` is `1` on the highest vector. -/
theorem isPropagation_highestVector (l : MarkedSurface.empty.points → Weight 2 1)
    (ψ : Module.Dual ℂ (StateSpace (le_rfl : 2 ≤ 2) l 1))
    (hψ : ψ (PiTensorProduct.tprod ℂ fun i => slHighestVector le_rfl (pointWeight le_rfl l i)) = 1)
    (Φ : Module.Dual ℂ (StateSpace (le_rfl : 2 ≤ 2) l 0))
    (hΦ : ∀ u, Φ (PiTensorProduct.tprod ℂ u) = 1) :
    IsPropagation le_rfl ⟨Fin.elim0, fun i => i.elim0⟩ l Φ ψ := by
  intro u u' _ _ hnew
  have he : u' = fun i => slHighestVector le_rfl (pointWeight le_rfl l i) := funext fun i =>
    match i with
    | Sum.inl p => absurd p.2 (Finset.notMem_empty _)
    | Sum.inr k => hnew k (by simp)
  rw [hΦ, he, hψ]

end FarTopology.ConformalBlocks.VacuaTest

end
