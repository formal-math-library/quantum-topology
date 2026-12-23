/-
The invariant at a primitive third root of unity and the linking form: proof.
-/
import Canon.Bridge.Proofs.Manifold.CupCube
import Canon.Bridge.Proofs.Manifold.FirstHomologyRank
import Canon.Bridge.Proofs.Manifold.LinkingForm
import Canon.Bridge.Proofs.WRT.KirbyMelvinValue
import Canon.Other.Proofs.QuantumInvariant.KirbyMelvin.Proofs.TauThree
import Canon.WRT.LinkingForm.Statements

/-!
# The invariant `τ₃` and the linking form: proof

The theorem is carried from the other part of the library: the values agree on diagrams, the linking forms
agree on torsion classes, and cubes and ranks agree.
-/

noncomputable section

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory

namespace WRT

open Canon

/-- A value of `τ₃` of a closed oriented 3-manifold is one of the other part of the library. -/
theorem IsKirbyMelvinValue.isKirbyMelvinInvariant_three {M : BordismB.ClosedOrientedManifold 3}
    {t : ℂ} (h : IsKirbyMelvinValue 3 M.carrier M.orientation t) :
    M.toOther.IsKirbyMelvinInvariant 3 t :=
  h.isKirbyMelvinInvariant stabilizers_wittenRoot_three.1 stabilizers_wittenRoot_three.2

/-- The exponential of a class of `ℚ/ℤ` is computed on any representative. -/
theorem rationalCircleExp_coe (ε : ℤ) (q : ℚ) :
    rationalCircleExp ε (q : AddCircle (1 : ℚ)) =
      Complex.exp (2 * Real.pi * Complex.I * ε * (q : ℂ)) := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1
    (AddCircle.coe_equivIco (p := (1 : ℚ)) (a := 0) (y := (q : AddCircle (1 : ℚ)))))
  rw [zsmul_one] at hn
  rw [rationalCircleExp, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(ε * n), ?_⟩
  have h : ((n : ℚ) : ℂ) =
      ((-(AddCircle.equivIco (1 : ℚ) 0 (q : AddCircle (1 : ℚ)) : ℚ) + q : ℚ) : ℂ) := by rw [hn]
  push_cast at h ⊢
  linear_combination (2 * Real.pi * Complex.I * ε : ℂ) * h

/-- **`τ₃` is the Gauss sum of the linking form.**

Route: the manifold is surgery on a framed link (`Canon.lickorish_wallace_proved`). The coloured
Jones polynomials of a diagram at `r = 3` depend on the linking numbers alone
(`Canon.LinkDiagram.bracketEval_kirbyJones_three`), so that `τ₃` is a normalised sum of
`i ^ (v A v)` over the sublinks `v`, `A` the linking matrix
(`Canon.SpatialFramedLink.IsKirbyMelvinValue.eq_parityGaussSum`). By reciprocity it is a Gauss sum
of the linking form (`Canon.normalised_sum_parityWeight`,
`Canon.ClosedOrientedManifold.IsPresentedBy.exists_linkingForm`). It vanishes exactly when `v A v`
is not divisible by four for some `v` in the kernel of `A` modulo two
(`Canon.sum_parityWeight_eq_zero_iff`), that is, when some cube is not zero
(`Canon.SpatialFramedLink.hasNonzeroCupCube_iff`), and is an eighth root of unity times a power of
`√2` otherwise (`Canon.exists_sum_parityWeight_eq`). This is
`Canon.kirbyMelvin_three_eq_gaussSum_proved`, carried over by
`WRT.IsKirbyMelvinValue.isKirbyMelvinInvariant`, `Canon.isLinkingValue_iff` and
`AlgebraicTopology.exists_cupProductB_cube_ne_zero_iff`. Departure: cubes are computed with cochains
on the surgery, without Poincaré duality or characteristic sublinks. -/
theorem isKirbyMelvinValue_three_proved :
    (∀ (M M' : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
        [ConnectedSpace M'.carrier]
        (φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier) ≃+
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M'.carrier)),
        (∀ y z, y ∈ AddCommGroup.torsion _ → z ∈ AddCommGroup.torsion _ →
            ∀ q, Manifold.IsLinkingValue M.orientation y z q ↔
              Manifold.IsLinkingValue M'.orientation (φ y) (φ z) q) →
          ∀ t : ℂ, IsKirbyMelvinValue 3 M.carrier M.orientation t ↔
            IsKirbyMelvinValue 3 M'.carrier M'.orientation t) ∧
    (∀ (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (t : ℂ),
        IsKirbyMelvinValue 3 M.carrier M.orientation t →
          (t = 0 ↔ ∃ x : singularCohomologyB (ZMod 2) M.carrier (ZMod 2) 1,
            cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
              (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) x x) x ≠ 0) ∧
          ((∀ x : singularCohomologyB (ZMod 2) M.carrier (ZMod 2) 1,
            cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
              (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) x x) x = 0) →
            ∃ w : ℂ, w ^ 8 = 1 ∧ t = w * ((Real.sqrt 2 : ℝ) : ℂ) ^
              Module.finrank (ZMod 2) (singularCohomologyB (ZMod 2) M.carrier (ZMod 2) 1))) ∧
    ∃ ε : ℤˣ, ∀ (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier],
        (∃ ℓ : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) → ℚ,
          ∀ y, Manifold.IsLinkingValue M.orientation y.1 y.1 (ℓ y : AddCircle (1 : ℚ))) ∧
        ∀ ℓ : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) → ℚ,
          (∀ y, Manifold.IsLinkingValue M.orientation y.1 y.1 (ℓ y : AddCircle (1 : ℚ))) →
          ∀ t : ℂ, IsKirbyMelvinValue 3 M.carrier M.orientation t ↔
            t = ((Real.sqrt 2 : ℝ) : ℂ) ^ (AlgebraicTopology.bettiNumber 1 M.carrier).toNat *
              ((Real.sqrt (Nat.card (AddCommGroup.torsion
                (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                  (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)))) : ℝ) : ℂ)⁻¹ *
              ∑ᶠ y : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)),
                Complex.exp (2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) * (ℓ y : ℂ)) := by
  obtain ⟨hex, hdet, hzero, ε, hε, hformula⟩ := kirbyMelvin_three_eq_gaussSum_proved
  have hpath : ∀ (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier],
      PathConnectedSpace M.carrier := fun M _ => by
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
    exact pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have huniq : ∀ (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (x y : ℂ),
      M.toOther.IsKirbyMelvinInvariant 3 x → M.toOther.IsKirbyMelvinInvariant 3 y → x = y := by
    intro M _ x y hx hy
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M.carrier)
    obtain ⟨⟨lk, hlk⟩, -⟩ := hex M.toOther x₀
    exact hdet M.toOther M.toOther x₀ x₀ lk lk (AddEquiv.refl _) x y hlk hlk
      (fun a b a' b' ha hb => by
        obtain rfl : a = a' := Subtype.ext ha
        obtain rfl : b = b' := Subtype.ext hb
        rfl) hx hy
  have key : ∀ (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (t : ℂ),
      IsKirbyMelvinValue 3 M.carrier M.orientation t ↔ M.toOther.IsKirbyMelvinInvariant 3 t := by
    intro M _ t
    refine ⟨IsKirbyMelvinValue.isKirbyMelvinInvariant_three, fun h => ?_⟩
    obtain ⟨s, hs⟩ := exists_isKirbyMelvinValue (r := 3) (by norm_num) M
    rwa [huniq M t s h hs.isKirbyMelvinInvariant_three]
  refine ⟨?_, ?_, ?_⟩
  · intro M M' _ _ φ hφ t
    have := hpath M
    have := hpath M'
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M.carrier)
    obtain ⟨x₀'⟩ := (inferInstance : Nonempty M'.carrier)
    obtain ⟨⟨lk, hlk⟩, x, hx⟩ := hex M.toOther x₀
    obtain ⟨⟨lk', hlk'⟩, x', hx'⟩ := hex M'.toOther x₀'
    let Φ := abelianizedHomologyEquiv x₀
    let Φ' := abelianizedHomologyEquiv x₀'
    have hxx : x = x' := by
      refine hdet M.toOther M'.toOther x₀ x₀' lk lk' ((Φ.trans φ).trans Φ'.symm) x x' hlk hlk'
        ?_ hx hx'
      intro y z y' z' hy hz
      have e : ∀ u : AbelianizedFundamentalGroup M.carrier x₀,
          Φ' (Φ'.symm (φ (Φ u))) = φ (Φ u) := fun u => AddEquiv.apply_symm_apply _ _
      have hq := (hφ _ _ (isOfFinAddOrder_abelianizedHomologyEquiv y)
        (isOfFinAddOrder_abelianizedHomologyEquiv z) (lk y z)).1
          ((isLinkingValue_iff hlk y z _).2 rfl)
      refine ((isLinkingValue_iff hlk' y' z' _).1 ?_).symm
      have hy' : Φ' (y' : AbelianizedFundamentalGroup M'.carrier x₀') = φ (Φ y.1) :=
        hy ▸ e y.1
      have hz' : Φ' (z' : AbelianizedFundamentalGroup M'.carrier x₀') = φ (Φ z.1) :=
        hz ▸ e z.1
      rw [show abelianizedHomologyEquiv x₀' (y' : AbelianizedFundamentalGroup M'.carrier x₀') = _
        from hy', show abelianizedHomologyEquiv x₀'
          (z' : AbelianizedFundamentalGroup M'.carrier x₀') = _ from hz']
      exact hq
    rw [key M t, key M' t]
    exact ⟨fun h => huniq M t x h hx ▸ hxx ▸ hx', fun h => huniq M' t x' h hx' ▸ hxx ▸ hx⟩
  · intro M _ t ht
    have := hpath M
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M.carrier)
    obtain ⟨hiff, hroot⟩ := hzero M.toOther x₀ t ((key M t).1 ht)
    refine ⟨hiff.trans exists_cupProductB_cube_ne_zero_iff.symm, fun h => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hroot fun hc => by
      obtain ⟨x, hx⟩ := exists_cupProductB_cube_ne_zero_iff.2 hc
      exact hx (h x)
    exact ⟨w, hw, by rw [finrank_singularCohomologyB_one_eq (ZMod 2) (ZMod 2) x₀]⟩
  · let εu : ℤˣ := if ε = 1 then 1 else -1
    have hεu : (εu : ℤ) = ε := by rcases hε with rfl | rfl <;> rfl
    refine ⟨εu, fun M _ => ?_⟩
    have := hpath M
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M.carrier)
    obtain ⟨⟨lk, hlk⟩, x, hx⟩ := hex M.toOther x₀
    let Φ := abelianizedHomologyEquiv x₀
    let e : Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀) ≃
        AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) :=
      { toFun := fun a => ⟨Φ a.1, isOfFinAddOrder_abelianizedHomologyEquiv a⟩
        invFun := fun y => ⟨Φ.symm y.1, by
          obtain ⟨k, hk, hky⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 y.2
          exact ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩,
            show k • Φ.symm y.1 = 0 from
              (map_zsmul Φ.symm k y.1).symm.trans (by rw [hky]; exact map_zero _)⟩⟩
        left_inv := fun a => Subtype.ext (Φ.symm_apply_apply a.1)
        right_inv := fun y => Subtype.ext (Φ.apply_symm_apply y.1) }
    constructor
    · refine ⟨fun y => (QuotientAddGroup.mk_surjective (lk (e.symm y) (e.symm y))).choose,
        fun y => ?_⟩
      obtain ⟨a, rfl⟩ := e.surjective y
      exact (isLinkingValue_iff hlk a a _).2 ((QuotientAddGroup.mk_surjective
        (lk (e.symm (e a)) (e.symm (e a)))).choose_spec.trans (by rw [Equiv.symm_apply_apply]))
    · intro ℓ hℓ t
      have hval : x = ((Real.sqrt 2 : ℝ) : ℂ) ^
          (AlgebraicTopology.bettiNumber 1 M.carrier).toNat *
            ((Real.sqrt (Nat.card (AddCommGroup.torsion
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)))) : ℝ) : ℂ)⁻¹ *
            ∑ᶠ y : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)),
              Complex.exp (2 * Real.pi * Complex.I * ((εu : ℤ) : ℂ) * (ℓ y : ℂ)) := by
        rw [hformula M.toOther x₀ lk x hlk hx, toNat_bettiNumber_one_eq_finrank_abelianized x₀,
          ← Nat.card_congr e, ← finsum_comp_equiv e, linkingGaussSum]
        congr 1
        refine finsum_congr fun a => ?_
        rw [← (isLinkingValue_iff hlk a a _).1 (hℓ (e a)), rationalCircleExp_coe, hεu]
      rw [key M t]
      exact ⟨fun h => (huniq M t x h hx).trans hval, fun h => h ▸ hval ▸ hx⟩

end WRT

end
