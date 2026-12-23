import Canon.Other.Proofs.Lemmas.Skein.Center.Superset
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.EvenCenter
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.SmallGenus
import Canon.Other.Proofs.Lemmas.Skein.Center.CubicPartner
import Canon.Other.Proofs.Lemmas.Skein.CurveWinding
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Copies
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Parity
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Assembly
import Canon.Other.Proofs.Lemmas.Skein.Diagram.MulticurveBasis
import Canon.Other.Proofs.Lemmas.Skein.SymmetricQuantumTorus.RootCenter

/-!
# The centre of the skein algebra of a closed torus

At a root of unity `ζ`, with `N` the order of `ζ⁴`, the centre of the skein algebra of a closed
torus is spanned by the threaded curves of exponents divisible by `N`, or by `2 N` when four
divides the order. These are the values of a Chebyshev–Frobenius homomorphism at threaded curves,
of even exponents in the second case, which are polynomials in squares of curves.

## Main results

* `Canon.center_skeinAlgebra_of_genus_one`
-/

noncomputable section

open Polynomial
open scoped Manifold ContDiff

namespace Canon

/-- A power `ζ ^ (2 a)` is one only if the order of `ζ⁴` divides `a`, and twice that order if four
divides the order of `ζ`. -/
theorem dvd_of_zpow_two_mul_eq_one {G : Type*} [Group G] {ζ : G} (hζ : IsOfFinOrder ζ) {a : ℤ}
    (h : ζ ^ (2 * a) = 1) :
    (orderOf (ζ ^ 4) : ℤ) ∣ a ∧ (4 ∣ orderOf ζ → 2 * (orderOf (ζ ^ 4) : ℤ) ∣ a) := by
  have hn : (orderOf ζ : ℤ) ∣ 2 * a := orderOf_dvd_iff_zpow_eq_one.2 h
  by_cases h4 : 4 ∣ orderOf ζ
  · have hN : orderOf ζ = 4 * orderOf (ζ ^ 4) := by
      rw [orderOf_pow_of_dvd four_ne_zero h4, Nat.mul_div_cancel' h4]
    rw [hN, Nat.cast_mul, Nat.cast_ofNat, show (4 : ℤ) * (orderOf (ζ ^ 4) : ℤ) =
      2 * (2 * (orderOf (ζ ^ 4) : ℤ)) by ring] at hn
    have h2 := Int.dvd_of_mul_dvd_mul_left two_ne_zero hn
    exact ⟨dvd_of_mul_left_dvd h2, fun _ => h2⟩
  · refine ⟨?_, fun h' => absurd h' h4⟩
    obtain ⟨hN, ⟨-, ho⟩ | ⟨-, ho⟩⟩ := orderOf_eq_or_eq_two_mul hζ h4
    · rw [ho] at hn
      exact (Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_eq_natAbs_gcd_natAbs _ _ |>.trans
        (by simpa using hN.coprime_two_right))).dvd_of_dvd_mul_left hn
    · rw [ho, Nat.cast_mul, Nat.cast_ofNat] at hn
      exact Int.dvd_of_mul_dvd_mul_left two_ne_zero hn

/-- Every exponent is a multiple of a primitive one. -/
theorem exists_zsmul_isCoprime (z : ℤ × ℤ) :
    ∃ (n p q : ℤ), IsCoprime p q ∧ z = (n * p, n * q) := by
  rcases eq_or_ne (Int.gcd z.1 z.2) 0 with h | h
  · obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.1 h
    exact ⟨0, 1, 0, isCoprime_one_left, Prod.ext (by simpa using h1) (by simpa using h2)⟩
  · exact ⟨Int.gcd z.1 z.2, z.1 / Int.gcd z.1 z.2, z.2 / Int.gcd z.1 z.2,
      Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd (Nat.pos_of_ne_zero h)),
      Prod.ext (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
        (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm⟩

/-- A coordinate of the torus that takes each value once on the curve of slope `(p, q)`. -/
theorem Skein.Torus.exists_injOn_curve (p q : ℤ) (h : IsCoprime p q) :
    ∃ π : Torus → Circle, Continuous π ∧
      ∀ s t : ℝ, π (Skein.Torus.curve 1 p q h s) = π (Skein.Torus.curve 1 p q h t) →
        ∃ n : ℤ, t = s + n := by
  obtain ⟨a, b, hab⟩ := id h
  refine ⟨fun x => x.1 ^ a * x.2 ^ b, by fun_prop, fun s t hst => ?_⟩
  refine SimpleClosedCurve.circleExp_two_pi_injective_mod ?_
  have hline : ∀ u : ℝ, (Skein.Torus.curve 1 p q h u).1 ^ a *
      (Skein.Torus.curve 1 p q h u).2 ^ b = Circle.exp (2 * Real.pi * u) := fun u => by
    show (1 * Circle.exp (2 * Real.pi * p * u)) ^ a * (1 * Circle.exp (2 * Real.pi * q * u)) ^ b = _
    rw [one_mul, one_mul, ← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add]
    congr 1
    have : (a : ℝ) * p + b * q = 1 := mod_cast hab
    simp only [zsmul_eq_mul]
    linear_combination (2 * Real.pi * u) * this
  rw [← hline, ← hline]
  exact hst

variable {S : ClosedOrientedManifold 2}

/-- The square of a curve that bounds no disc is an even skein. -/
theorem SimpleClosedCurve.sq_skein_mem_evenSkeins {γ : SimpleClosedCurve (𝓡 2) S.carrier}
    (hγ : ¬γ.BoundsDisc) (u : ℂˣ) :
    γ.skein S.orientation ℂ u * γ.skein S.orientation ℂ u ∈ evenSkeins S.orientation ℂ u := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨D₁, hD₁⟩ := SkeinAlgebra.single_mem_range_exponent hγ
  obtain ⟨D, hD⟩ := D₁.exists_exponent_eq_nsmul finrank_euclideanSpace_fin S.orientation 2
  have hD' : D.exponent = Finsupp.single (Quot.mk _ γ) 1 + Finsupp.single (Quot.mk _ γ) 1 := by
    rw [hD, hD₁, two_nsmul]
  have heq : SkeinAlgebra.mk S.orientation ℂ u D.flatLift =
      γ.skein S.orientation ℂ u * γ.skein S.orientation ℂ u := by
    rw [← SkeinAlgebra.monomial_exponent, hD', SkeinAlgebra.monomial_add _ _ _ ⟨D, hD'⟩,
      SkeinAlgebra.monomial_single]
    rfl
  have hind : LinearIndependent ℂ fun q : Multicurve (𝓡 2) S.carrier =>
      SkeinAlgebra.mk S.orientation ℂ u (Quot.out q).flatLift :=
    (SkeinAlgebra.span_and_linearIndependent_flatLift S.orientation fun c hc =>
      (isIntervalBundleWithZeroSection_prod (𝓡 2) S.carrier).exists_basis
        finrank_euclideanSpace_fin (c := c) hc).2
  refine Submodule.subset_span ⟨D, ?_, heq⟩
  refine D.isEven_of_windingEquiv_eq S.orientation (k := ℂ) (A := u) (by norm_num) ?_
    fun q hq _ => ?_
  · rw [← SkeinAlgebra.monomial_exponent]
    exact (SkeinAlgebra.linearIndepOn_monomial _ _ _ hind).ne_zero ⟨D, rfl⟩
  · rw [heq, map_mul, SimpleClosedCurve.skein, SkeinAlgebra.windingEquiv_mk, smul_mul_smul_comm,
      ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp

/-- The centre of the skein algebra of a closed torus at a root of unity is generated by the image
of a Chebyshev–Frobenius homomorphism and the peripheral loops, with the image of the even skeins
alone when four divides the order. -/
theorem center_skeinAlgebra_of_genus_one (h : IsSurfaceOfType 1 0 S.carrier) {ζ : ℂˣ}
    (hζ : IsOfFinOrder ζ)
    {Ch : SkeinAlgebra S.orientation ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) →ₐ[ℂ]
      SkeinAlgebra S.orientation ℂ ζ}
    (hCh : IsChebyshevThreading (orderOf (ζ ^ 4)) Ch) :
    (¬4 ∣ orderOf ζ → Subalgebra.center ℂ (SkeinAlgebra S.orientation ℂ ζ) =
      Algebra.adjoin ℂ (Set.range Ch ∪ peripheralSkeins S.orientation ℂ ζ)) ∧
    (4 ∣ orderOf ζ → Subalgebra.center ℂ (SkeinAlgebra S.orientation ℂ ζ) =
      Algebra.adjoin ℂ (Ch '' evenSkeins S.orientation ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) ∪
        peripheralSkeins S.orientation ℂ ζ)) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨Φ, g, hg, hΦ⟩ := exists_equiv_torus_of_genus_one S h
  obtain ⟨Υ, hΥ⟩ := Skein.Torus.exists_algEquiv_symmetricSubalgebra_of_spaceForm ζ
    (Skein.SpaceBracket.spaceBracket Skein.Torus.laurentVariable)
    (Skein.SpaceBracket.spaceBracket_empty _)
  let Ψ : SkeinAlgebra S.orientation ℂ ζ ≃ₐ[ℂ] QuantumTorus.symmetricSubalgebra (ζ ^ 2) :=
    (Φ ζ).trans Υ
  have key : ∀ z : ℤ × ℤ, ∃ (γ : SimpleClosedCurve (𝓡 2) S.carrier) (n : ℤ), ¬γ.BoundsDisc ∧
      ∀ k : ℤ, Ψ (aeval (γ.skein S.orientation ℂ ζ) (Chebyshev.C ℂ (k * n))) =
        QuantumTorus.symmetricElement ζ (k * z.1, k * z.2) := fun z => by
    obtain ⟨n, p, q, hpq, rfl⟩ := exists_zsmul_isCoprime z
    obtain ⟨γ, hgγ, hγ⟩ := hΦ (Skein.Torus.curve 1 p q hpq)
    obtain ⟨π, hπ, hinj⟩ := Skein.Torus.exists_injOn_curve p q hpq
    refine ⟨γ, n, γ.not_boundsDisc_of_injOn (hπ.comp hg) ?_, fun k => ?_⟩
    · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst
      simp only [Function.comp_apply] at hst
      rw [hgγ, hgγ] at hst
      obtain ⟨m, rfl⟩ := hinj s t hst
      exact (γ.periodic.int_mul m s).symm.trans (by simp)
    · show Υ (Φ ζ _) = _
      rw [← aeval_algHom_apply, hγ ζ, ← Skein.Torus.threaded_of_isCoprime ζ p q hpq,
        ← Skein.Torus.threaded_zsmul ζ p q hpq, mul_assoc, mul_assoc]
      exact Subtype.ext (hΥ _ _)
  have hN : ∀ (γ : SimpleClosedCurve (𝓡 2) S.carrier) (m : ℤ),
      Ch (aeval (γ.skein S.orientation ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2))) (Chebyshev.C ℂ m)) =
        aeval (γ.skein S.orientation ℂ ζ) (Chebyshev.C ℂ (m * orderOf (ζ ^ 4))) := fun γ m => by
    rw [← aeval_algHom_apply, hCh γ, Chebyshev.C_mul, aeval_comp]
  have hle : ∀ (T : Subalgebra ℂ (SkeinAlgebra S.orientation ℂ ζ)) (d : ℤ),
      (∀ a : ℤ, ζ ^ (2 * a) = 1 → d ∣ a) →
      (∀ (γ : SimpleClosedCurve (𝓡 2) S.carrier) (n : ℤ), ¬γ.BoundsDisc →
        aeval (γ.skein S.orientation ℂ ζ) (Chebyshev.C ℂ (d * n)) ∈ T) →
      Subalgebra.center ℂ (SkeinAlgebra S.orientation ℂ ζ) ≤ T := by
    intro T d hd hT y hy
    have hy' : Ψ y ∈ Subalgebra.center ℂ (QuantumTorus.symmetricSubalgebra (ζ ^ 2)) := by
      refine Subalgebra.mem_center_iff.2 fun w => ?_
      obtain ⟨v, rfl⟩ := Ψ.surjective w
      rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.1 hy v]
    have hsub : Algebra.adjoin ℂ (QuantumTorus.symmetricElement ζ ''
        {x | ζ ^ (2 * x.1) = 1 ∧ ζ ^ (2 * x.2) = 1}) ≤ T.map Ψ.toAlgHom := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      obtain ⟨a, ha⟩ := hd _ h1
      obtain ⟨b, hb⟩ := hd _ h2
      obtain ⟨γ, n, hγ, hk⟩ := key (a, b)
      refine ⟨_, hT γ n hγ, (hk d).trans ?_⟩
      rw [← Prod.mk.eta (p := x), ha, hb]
    obtain ⟨v, hv, hvy⟩ := hsub (QuantumTorus.center_symmetricSubalgebra_le_adjoin ζ hy')
    rwa [← Ψ.injective hvy]
  refine ⟨fun h4 => le_antisymm ?_ (hCh.adjoin_range_union_le_center hE hζ h4),
    fun h4 => le_antisymm ?_ (Algebra.adjoin_le (Set.union_subset ?_
      (SkeinAlgebra.peripheralSkeins_subset_center hE S.orientation ℂ ζ)))⟩
  · refine hle _ (orderOf (ζ ^ 4)) (fun a ha => (dvd_of_zpow_two_mul_eq_one hζ ha).1)
      fun γ n _ => ?_
    rw [mul_comm, ← hN]
    exact Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)
  · refine hle _ (2 * orderOf (ζ ^ 4)) (fun a ha => (dvd_of_zpow_two_mul_eq_one hζ ha).2 h4)
      fun γ n hγ => ?_
    rw [show 2 * (orderOf (ζ ^ 4) : ℤ) * n = n * 2 * (orderOf (ζ ^ 4)) by ring, ← hN]
    have hmem : aeval (γ.skein S.orientation ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)))
          (Chebyshev.C ℂ (n * 2)) ∈
        Algebra.adjoin ℂ (evenSkeins S.orientation ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) : Set _) := by
      rw [Chebyshev.C_mul, aeval_comp, Chebyshev.C_two]
      refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
        (Polynomial.aeval_mem_adjoin_singleton ℂ _)
      simp only [map_sub, sq, map_mul, aeval_X, map_ofNat, SetLike.mem_coe]
      exact sub_mem (Algebra.subset_adjoin (γ.sq_skein_mem_evenSkeins hγ _))
        (natCast_mem _ 2)
    have hmap : Ch (aeval (γ.skein S.orientation ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)))
        (Chebyshev.C ℂ (n * 2))) ∈ (Algebra.adjoin ℂ (evenSkeins S.orientation ℂ
          (ζ ^ (orderOf (ζ ^ 4) ^ 2)) : Set _)).map Ch := Subalgebra.mem_map.2 ⟨_, hmem, rfl⟩
    rw [AlgHom.map_adjoin] at hmap
    exact Algebra.adjoin_mono (Set.subset_union_left) hmap
  · rintro _ ⟨w, hw, rfl⟩
    refine hCh.map_evenSkeins_mem_center S.orientation ?_ w hw
    rw [pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
      Units.val_one]

end Canon

end
