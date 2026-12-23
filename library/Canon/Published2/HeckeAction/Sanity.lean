import Canon.Lemmas.Links2.HeckeAction.Powers
import Canon.Published2.HeckeAction
import Canon.RepresentationTheory.Smooth.Coefficient
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Tests of the action of the Hecke algebra on the invariant vectors
-/

namespace Published2.HeckeActionSanity

open HeckeAction

section General

variable {k G V : Type*} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] (ρ : Representation k G V) (K : OpenSubgroup G)
  (f g : (K : Subgroup G).sphericalHeckeAlgebra k)
  (v : Representation.invariants (ρ.comp (K : Subgroup G).subtype))

/-- The value is the sum over representatives of the cosets. -/
theorem coe_action : (action ρ K f v : V) = ρ.heckeAct K f.1 v.1 := by
  refine finsum_congr fun y => ?_
  conv_lhs => rw [← y.out_eq']
  rfl

omit [IsTopologicalGroup G] in
/-- The summand at a coset can be read off at any element of the coset. -/
theorem summand_eq {a b : G} (h : (a : G ⧸ (K : Subgroup G)) = b) :
    f.1 a • ρ a v.1 = f.1 b • ρ b v.1 := by
  have hab := QuotientGroup.eq.1 h
  have hf := f.2.2.2 _ hab a
  have hv : ρ (a⁻¹ * b) v.1 = v.1 := v.2 ⟨_, hab⟩
  rw [mul_inv_cancel_left] at hf
  rw [hf, ← hv, ← Module.End.mul_apply, ← map_mul, hv, mul_inv_cancel_left]

omit [IsTopologicalGroup G] in
/-- A function of the Hecke algebra is constant on the cosets of `K`. -/
theorem apply_out (a : G) : f.1 (a : G ⧸ (K : Subgroup G)).out = f.1 a := by
  have h := f.2.2.2 _ (QuotientGroup.eq.1 (QuotientGroup.out_eq' (a : G ⧸ (K : Subgroup G))))
    (a : G ⧸ (K : Subgroup G)).out
  rw [mul_inv_cancel_left] at h
  exact h.symm

/-- It is nonzero on finitely many cosets. -/
theorem finite_ne_zero (a : G) : {y : G ⧸ (K : Subgroup G) | f.1 (a * y.out) ≠ 0}.Finite := by
  have hc : IsCompact ((fun h : G => ((a⁻¹ * h : G) : G ⧸ (K : Subgroup G))) '' tsupport f.1) :=
    IsCompact.image f.2.1.1 (QuotientGroup.continuous_mk.comp (continuous_const.mul continuous_id))
  refine (isCompact_iff_finite.1 hc).subset fun y hy => ⟨a * y.out, subset_tsupport _ hy, ?_⟩
  change ((a⁻¹ * (a * y.out) : G) : G ⧸ (K : Subgroup G)) = y
  rw [inv_mul_cancel_left]
  exact QuotientGroup.out_eq' y

/-- Only finitely many cosets contribute. -/
theorem finite_support : (Function.support fun y : G ⧸ (K : Subgroup G) =>
    f.1 y.out • ρ y.out v.1).Finite := by
  refine (finite_ne_zero K f 1).subset fun y hy h0 => hy ?_
  rw [one_mul] at h0
  exact (congrArg (· • ρ y.out v.1) h0).trans (zero_smul k _)

omit [IsTopologicalGroup G] in
/-- The characteristic function of `K` is invariant. -/
theorem indicator_mul {a b : G} (h : a ∈ K ↔ b ∈ K) :
    (K : Set G).indicator (1 : G → k) a = (K : Set G).indicator 1 b := by
  classical
  rw [Set.indicator_apply, Set.indicator_apply]
  exact if_congr h rfl rfl

/-- The characteristic function of `K`, if `K` is compact. -/
noncomputable def one (hK : IsCompact (K : Set G)) : (K : Subgroup G).sphericalHeckeAlgebra k :=
  ⟨(K : Set G).indicator 1, ⟨hK.of_isClosed_subset isClosed_closure
    (closure_minimal Set.support_indicator_subset K.isClosed), K, K.isOpen,
    fun _ _ ha => indicator_mul K ((K : Subgroup G).mul_mem_cancel_right ha)⟩,
    fun _ ha _ => indicator_mul K ((K : Subgroup G).mul_mem_cancel_left ha),
    fun _ ha _ => indicator_mul K ((K : Subgroup G).mul_mem_cancel_right ha)⟩

/-- It acts as the identity. -/
theorem action_one (hK : IsCompact (K : Set G)) : action ρ K (one K hK) = 1 := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [coe_action, Representation.heckeAct, finsum_eq_single _ ((1 : G) : G ⧸ (K : Subgroup G))]
  · rw [summand_eq ρ K (one K hK) v (QuotientGroup.out_eq' _)]
    change (K : Set G).indicator (1 : G → k) 1 • ρ 1 v.1 = v.1
    rw [Set.indicator_of_mem (show (1 : G) ∈ (K : Set G) from K.one_mem), Pi.one_apply, one_smul,
      map_one, Module.End.one_apply]
  · intro y hy
    change (K : Set G).indicator (1 : G → k) y.out • ρ y.out v.1 = 0
    rw [Set.indicator_of_notMem, zero_smul]
    refine fun h => hy ?_
    rw [← y.out_eq']
    exact (QuotientGroup.eq.2 (by simpa using h)).symm

/-- The product of the Hecke algebra acts as the composite. -/
theorem action_mul (h : (K : Subgroup G).sphericalConvolution f.1 g.1 ∈
    (K : Subgroup G).sphericalHeckeAlgebra k) :
    action ρ K ⟨_, h⟩ = action ρ K f * action ρ K g := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  have hfin := finite_ne_zero K f 1
  simp only [one_mul] at hfin
  -- the inner action, moved by an element of the group
  have hmove : ∀ a : G, ρ a (action ρ K g v).1 =
      ∑ᶠ x : G ⧸ (K : Subgroup G), g.1 (a⁻¹ * x.out) • ρ x.out v.1 := fun a => by
    rw [coe_action, Representation.heckeAct]
    refine ((ρ a).toAddMonoidHom.map_finsum (finite_support ρ K g v)).trans
      ((finsum_congr fun z => ?_).trans (finsum_comp_equiv (MulAction.toPerm a)))
    have hz : ((a * z.out : G) : G ⧸ (K : Subgroup G)) = (a • z : G ⧸ (K : Subgroup G)).out := by
      rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
    have hK := QuotientGroup.eq.1 hz
    have hg := g.2.2.2 _ hK z.out
    have hv : ρ ((a * z.out)⁻¹ * (a • z : G ⧸ (K : Subgroup G)).out) v.1 = v.1 := v.2 ⟨_, hK⟩
    set b := (a • z : G ⧸ (K : Subgroup G)).out
    rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left] at hg
    have hb : ρ b v.1 = ρ a (ρ z.out v.1) := by
      have := congrArg (ρ (a * z.out)) hv
      rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_mul,
        Module.End.mul_apply] at this
    change ρ a (g.1 z.out • ρ z.out v.1) = g.1 (a⁻¹ * b) • ρ b v.1
    rw [hg, hb, map_smul]
  rw [Module.End.mul_apply, coe_action, coe_action, Representation.heckeAct,
    Representation.heckeAct]
  simp only [hmove, Subgroup.sphericalConvolution]
  have hsub : ∀ F : G ⧸ (K : Subgroup G) → V, (Function.support fun y => f.1 y.out • F y) ⊆
      hfin.toFinset := fun F y hy => by
    rw [Set.Finite.coe_toFinset]
    exact fun h0 => hy ((congrArg (· • F y) h0).trans (zero_smul k _))
  rw [finsum_eq_sum_of_support_subset _ (hsub _)]
  have hinner : ∀ x : G, ∑ᶠ y : G ⧸ (K : Subgroup G), f.1 y.out * g.1 (y.out⁻¹ * x) =
      ∑ y ∈ hfin.toFinset, f.1 y.out * g.1 (y.out⁻¹ * x) := fun x => by
    refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
    rw [Set.Finite.coe_toFinset]
    exact fun h0 => hy ((congrArg (· * g.1 (y.out⁻¹ * x)) h0).trans (zero_mul _))
  simp only [hinner, Finset.sum_smul, mul_smul]
  have hg : ∀ y : G ⧸ (K : Subgroup G), (Function.support fun x : G ⧸ (K : Subgroup G) =>
      g.1 (y.out⁻¹ * x.out) • ρ x.out v.1).Finite := fun y =>
    (finite_ne_zero K g y.out⁻¹).subset fun x hx h0 => hx
      ((congrArg (· • ρ x.out v.1) h0).trans (zero_smul k _))
  rw [finsum_sum_comm _ _ fun y _ => (hg y).subset fun x hx h0 => hx
    ((congrArg (f.1 y.out • ·) h0).trans (smul_zero _))]
  exact Finset.sum_congr rfl fun y _ => (smul_finsum' _ (hg y)).symm

end General

section Integral

open MeasureTheory

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- For the Haar measure that gives `K` the volume one the action is given by an integral. -/
theorem coe_action_eq_integral (μ : Measure G) [μ.IsMulLeftInvariant] (ρ : Representation ℂ G V)
    (K : OpenSubgroup G) (hK : μ K = 1) (f : (K : Subgroup G).sphericalHeckeAlgebra ℂ)
    (v : Representation.invariants (ρ.comp (K : Subgroup G).subtype)) :
    (action ρ K f v : V) = ∫ h, f.1 h • ρ h v.1 ∂μ := by
  classical
  have hfin := finite_support ρ K f v
  have hmeas : ∀ y : G ⧸ (K : Subgroup G), μ (QuotientGroup.mk ⁻¹' {y}) = 1 := fun y => by
    refine Eq.trans (congrArg μ (Set.ext fun h => ?_))
      ((measure_preimage_mul μ y.out⁻¹ (K : Set G)).trans hK)
    rw [Set.mem_preimage, Set.mem_singleton_iff, eq_comm]
    conv_lhs => rw [← y.out_eq']
    exact QuotientGroup.eq
  have hopen : ∀ y : G ⧸ (K : Subgroup G), MeasurableSet (QuotientGroup.mk ⁻¹' {y} : Set G) :=
    fun y => ((isOpen_discrete {y}).preimage QuotientGroup.continuous_mk).measurableSet
  have hF : (fun h => f.1 h • ρ h v.1) = fun h => ∑ y ∈ hfin.toFinset,
      (QuotientGroup.mk ⁻¹' {y} : Set G).indicator (fun _ => f.1 y.out • ρ y.out v.1) h := by
    funext h
    have hh := summand_eq ρ K f v (QuotientGroup.out_eq' (h : G ⧸ (K : Subgroup G))).symm
    rw [Finset.sum_eq_single (h : G ⧸ (K : Subgroup G)), Set.indicator_of_mem (by simp), hh]
    · exact fun y _ hy => Set.indicator_of_notMem (fun h' => hy h'.symm) _
    · intro hh'
      rw [Set.indicator_of_mem (by simp)]
      exact not_not.1 fun h0 => hh' (hfin.mem_toFinset.2 h0)
  rw [coe_action, Representation.heckeAct, finsum_eq_sum_of_support_subset (s := hfin.toFinset) _
    (by simp), hF, integral_finsetSum _ fun y _ => ?_]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_indicator_const _ (hopen y), Measure.real, hmeas, ENNReal.toReal_one, one_smul]
  · exact (integrable_indicator_iff (hopen y)).2
      (integrableOn_const (by rw [hmeas]; exact ENNReal.one_ne_top))

end Integral

/-- The generator of the integers, as a function, acts as the generator does: it doubles. -/
theorem action_generator :
    (action doubling trivialSubgroup generator ⟨1, mem_invariants 1⟩ : ℚ) = 2 := by
  rw [coe_action, Representation.heckeAct, finsum_eq_single _
    (QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)))]
  · rw [summand_eq doubling trivialSubgroup generator ⟨1, mem_invariants 1⟩
      (QuotientGroup.out_eq' _)]
    simp [generator, doubling]
  · intro y hy
    have : generator.1 y.out = 0 := Pi.single_eq_of_ne (fun h => hy ?_) _
    · rw [this, zero_smul]
    · rw [← h]
      exact (QuotientGroup.out_eq' y).symm

end Published2.HeckeActionSanity
