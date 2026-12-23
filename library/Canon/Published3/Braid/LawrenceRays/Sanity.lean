/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.Braid.LawrenceRays
import Canon.BraidRep.Homological.PlatDisc.Sanity
import Canon.Lemmas.Braid.Homological.Conf.PlatTorusValue

/-!
# Tests for the rays below the punctures

* The zero sets of the coordinates are the vertical rays below the punctures (`mem_ray_iff`).
* The pairing is linear over the Laurent polynomials (`rayPairing_deck`).
* On a lifted torus of figure eights it is `(-q)` to the number of left punctures
  (`rayPairing_torus`, `exists_torus`).
* Bigelow's pairing with the ball of the standard fork diagram is an alternating sum of pairings
  with rays (`standardBallPairing_eq_sum`).
* The specialised functional is the pairing at `q = u`, `t = -u⁻¹` (`rayFunctional_map`,
  `rayFunctional_deck`, `rayFunctional_torus`), and zero for sets of another size
  (`rayFunctional_of_card_ne`).
-/

namespace Published3.LawrenceRaysSanity

open Set Metric Function Braid AlgebraicTopology UnorderedConfigurationSpace LawrenceCover

variable {m k : ℕ}

/-- The zero sets are the rays: the points of the disc straight below the chosen punctures. -/
theorem mem_ray_iff (J : Fin k ↪o Fin m) (i : Fin k) (z : ℂ) :
    z ∈ (rays J).region i ∧ (rays J).height i z = 0 ↔ z.re = standardCoord m (J i) ∧ z.im < 0 := by
  refine ⟨fun h => ⟨sub_eq_zero.1 h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, sub_eq_zero.2 h.1⟩⟩
  rw [h.1, sub_self, abs_zero]
  positivity

/-- Below the real axis and to the right of the imaginary one the principal logarithm is the branch
`lowerLog`. -/
theorem lowerLog_eq_log {z : ℂ} (h : z.im < 0 ∨ 0 < z.re) : LKCover.lowerLog z = Complex.log z := by
  have h0 : z ≠ 0 := by
    rintro rfl
    simp at h
  have hπ := Real.pi_pos
  rw [LKCover.lowerLog, Complex.log_mul Complex.I_ne_zero h0, Complex.log_I]
  · push_cast
    ring
  · rw [Complex.arg_I]
    rcases h with h | h
    · have h1 := Complex.neg_pi_lt_arg z
      have h2 := Complex.arg_neg_iff.2 h
      constructor <;> linarith
    · have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h))
      constructor <;> linarith

/-- The class of the rays is that of the rays with the branch `lowerLog` of the logarithms. -/
theorem localClass_rays (J : Fin k ↪o Fin m) :
    (rays J).toSlotData.chart.localClass ℤ k =
      (Config.raySlots J J.injective).toSlotData.chart.localClass ℤ k := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsub : ∀ i, (Config.raySlots J J.injective).slot i ⊆ (rays J).slot i := fun i z hz =>
    ⟨(lt_div_iff₀ hm).2 (hz.2.trans (by norm_num)), hz.1⟩
  have hr : (Config.raySlots J J.injective).Restricts (rays J) := by
    refine ⟨hsub, fun i z hz => Finset.sum_congr rfl fun p hp => lowerLog_eq_log (Or.inl ?_),
      fun i j h z hz w hw => congrArg (2 * ·) (lowerLog_eq_log (Or.inr ?_))⟩
    · rw [Complex.sub_im, im_eq_zero_of_mem hp, sub_zero]
      exact hz.1
    · rw [Complex.sub_re, sub_pos]
      exact re_lt_re_of_mem_strip (J.strictMono h) (hsub i hz) (hsub j hw)
  refine (Config.PlanarSlots.localClass_eq_of_restricts ℤ hr (fun i z hz => rfl)
    (fun i z hz h0 => ⟨hz.2, ?_⟩) k).symm
  have h1 : (z.1 : ℂ).re - standardCoord m (J i) = 0 := h0
  rw [h1, abs_zero, zero_mul]
  norm_num

/-- So is the pairing. -/
theorem rayPairing_eq (J : Fin k ↪o Fin m)
    (y : (singularChainComplexB ℤ (LawrenceCover (standardPunctures m) k)).homology k) :
    rayPairing J y = (Config.raySlots J J.injective).toSlotData.chart.pairing ℤ
      (PlatDisc.orientationFunctional k)
        (Config.raySlots J J.injective).toSlotData.translatesLocallyFinite y := by
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  show PlatDisc.orientationFunctional k _ = PlatDisc.orientationFunctional k _
  rw [localClass_rays J]

/-- **Translates.**  The pairing is linear over the Laurent polynomials: the covering transformation
`q^a t^b` of a class multiplies it by `q^a t^b`. -/
theorem rayPairing_deck (J : Fin k ↪o Fin m) (a : Fin 2 → ℤ)
    (y : (singularChainComplexB ℤ (LawrenceCover (standardPunctures m) k)).homology k) :
    rayPairing J ((HomologicalComplex.homologyMap (singularChainMap ℤ
      (⟨LogCover.deck a, LogCover.continuous_deck a⟩ : C(LawrenceCover (standardPunctures m) k,
        LawrenceCover (standardPunctures m) k))) k).hom y) =
      MonoidAlgebra.single (Multiplicative.ofAdd a) 1 * rayPairing J y :=
  ZeroSetChart.pairing_map_smul ℤ _ _ _ (Multiplicative.ofAdd a) y

/-- The value of the orientation functional on the torus at the origin. -/
theorem orientationFunctional_torus (n : ℕ) :
    PlatDisc.orientationFunctional n (((ZeroSetChart.coordChart (Manifold.FlatTorus.param 0)
      (Manifold.FlatTorus.isOpenEmbedding_param 0)).localClass ℤ n).hom
        (Manifold.FlatTorus.torusClass n)) = 1 :=
  Classical.choose_spec (PlatDisc.exists_orientationFunctional n)

/-- **The value at a torus.**  Take the torus of the figure eights around the pairs of neighbouring
punctures `2 i`, `2 i + 1`, lifted from the tuple of their nodes, and one puncture from each pair.
Each ray below a right puncture meets its figure eight once, where this runs to the right, and each
ray below a left puncture once, where it runs to the left after a turn about the punctures: the
pairing is `(-q)` to the number of left punctures. -/
theorem rayPairing_torus {n : ℕ}
    (T : C(Manifold.FlatTorus (n + 1), LawrenceCover (standardPunctures (2 * (n + 1))) (n + 1)))
    (hT : ∀ x, LogCover.proj (T x) = (Config.standardEights (n + 1)).torus x)
    (h0 : LogCover.log (T 0) 0 = (Config.standardEights (n + 1)).prodLogAt 0)
    (h1 : LogCover.log (T 0) 1 = (Config.standardEights (n + 1)).sepLogAt 0)
    (J : Fin (n + 1) ↪o Fin (2 * (n + 1))) (hJ : ∀ i, (J i : ℕ) / 2 = i) :
    rayPairing J ((HomologicalComplex.homologyMap (singularChainMap ℤ T) (n + 1)).hom
        (Manifold.FlatTorus.torusClass (n + 1))) =
      MonoidAlgebra.single
        (Multiplicative.ofAdd ![((Finset.univ.filter fun i => Even (J i : ℕ)).card : ℤ), 0])
        ((-1) ^ (Finset.univ.filter fun i => Even (J i : ℕ)).card) := by
  have hp : ∀ i, (Config.standardEights (n + 1)).InPair i (J i) := fun i =>
    (Config.inPair_standardEights_iff i (J i)).2 (hJ i)
  rw [rayPairing_eq, ← Config.leftCount_standardEights J hp]
  exact (Config.EightData.pairing_torus (orientationFunctional_torus (n + 1)) _ J J.injective T hT
    h0 h1).1 hp

/-- There is such a lift of the torus. -/
theorem exists_torus (n : ℕ) :
    ∃ T : C(Manifold.FlatTorus n, LawrenceCover (standardPunctures (2 * n)) n),
      (∀ x, LogCover.proj (T x) = (Config.standardEights n).torus x) ∧
        LogCover.log (T 0) 0 = (Config.standardEights n).prodLogAt 0 ∧
          LogCover.log (T 0) 1 = (Config.standardEights n).sepLogAt 0 := by
  obtain ⟨c⟩ := PlatDiscSanity.nonempty_baseLift (PlatDiscSanity.standard n)
  obtain ⟨T, hT, h0, h1, -⟩ := PlatDisc.exists_standardEights_torusClass_eq c
  exact ⟨T, hT, h0, h1⟩

/-- **Bigelow's ball.**  The segment between two neighbouring punctures is the ray below the left
one less the ray below the right one, so Bigelow's pairing with the ball of his standard fork
diagram is the alternating sum of the pairings with the rays below one puncture of each pair. -/
theorem standardBallPairing_eq_sum {n : ℕ} (D : PlatDisc n) (c : D.BaseLift) (y : D.Homology)
    (a b : ℤ) :
    (D.standardBallPairing c y).coeff (Multiplicative.ofAdd (a, b)) =
      ∑ s : Fin n → Bool, (∏ i, if s i then (-1 : ℤ) else 1) *
        (rayPairing (OrderEmbedding.ofStrictMono (Config.chosenPuncture s)
          (Config.strictMono_chosenPuncture s)) ((HomologicalComplex.homologyMap
            (singularChainMap ℤ (D.toStandardCover c : C(_, _))) n).hom y)).coeff
              (Multiplicative.ofAdd ![a, b]) := by
  rw [PlatDisc.coeff_standardBallPairing (Φ := (D.toStandardCover c : C(_, _)))
    (fun x => D.proj_toStandardCover c x) (fun a x => D.toStandardCover_deck c a x)
    (D.log_toStandardCover_handleEnd c).1 (D.log_toStandardCover_handleEnd c).2,
    ZeroSetChart.coeff_pairing, ZeroSetChart.coeff, LinearMap.comp_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, Config.localClass_edgeSlots, ModuleCat.hom_sum, LinearMap.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rayPairing_eq, ZeroSetChart.coeff_pairing, ZeroSetChart.coeff, LinearMap.comp_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  let F : ((singularChainComplexB ℤ (LawrenceCover (standardPunctures (2 * n)) n)).homology n ⟶
      relativeHomology ℤ (univ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ)) (subset_univ _) n) →+
        ℤ :=
    { toFun := fun f => PlatDisc.orientationFunctional n (f.hom ((HomologicalComplex.homologyMap
        (singularChainMap ℤ (ZeroSetChart.smulMap (Multiplicative.ofAdd ![a, b])⁻¹)) n).hom
          ((HomologicalComplex.homologyMap
            (singularChainMap ℤ (D.toStandardCover c : C(_, _))) n).hom y)))
      map_zero' := by simp
      map_add' := fun f g => by simp }
  exact map_zsmul F _ _

/-! ### The specialised functional -/

variable {R : Type} [CommRing R] (u : Rˣ)

/-- For the set of the punctures number `J 0 < ⋯ < J (k - 1)` the functional is the pairing with
their rays at `q = u`, `t = -u⁻¹`. -/
theorem rayFunctional_map (J : Fin k ↪o Fin m) :
    rayFunctional (k := k) u (Finset.univ.map J.toEmbedding) =
      (MonoidAlgebra.lift ℤ R _ (monomialValue u)).toLinearMap ∘ₗ rayPairing J := by
  have h : (Finset.univ.map J.toEmbedding).card = k := by simp
  rw [rayFunctional, dif_pos h, ← Finset.orderEmbOfFin_unique' h (f := J) fun i => by simp]

/-- The covering transformation `q` acts as `u` and `t` as `-u⁻¹`. -/
theorem rayFunctional_deck (S : Finset (Fin m)) (a b : ℤ)
    (y : (singularChainComplexB ℤ (LawrenceCover (standardPunctures m) k)).homology k) :
    rayFunctional u S ((HomologicalComplex.homologyMap (singularChainMap ℤ
      (⟨LogCover.deck ![a, b], LogCover.continuous_deck _⟩ :
        C(LawrenceCover (standardPunctures m) k,
          LawrenceCover (standardPunctures m) k))) k).hom y) =
      ((u ^ a * (-u⁻¹) ^ b : Rˣ) : R) * rayFunctional u S y := by
  rw [rayFunctional]
  split_ifs with h
  · rw [LinearMap.comp_apply, rayPairing_deck]
    show MonoidAlgebra.lift ℤ R _ (monomialValue u) _ =
      _ * MonoidAlgebra.lift ℤ R _ (monomialValue u) _
    rw [map_mul, MonoidAlgebra.lift_single, one_smul]
    rfl
  · simp

/-- A set of another size gives zero. -/
theorem rayFunctional_of_card_ne (S : Finset (Fin m)) (h : S.card ≠ k) :
    rayFunctional (k := k) u S = 0 :=
  dif_neg h

/-- On the torus of figure eights each left puncture counts `-u`. -/
theorem rayFunctional_torus {n : ℕ}
    (T : C(Manifold.FlatTorus (n + 1), LawrenceCover (standardPunctures (2 * (n + 1))) (n + 1)))
    (hT : ∀ x, LogCover.proj (T x) = (Config.standardEights (n + 1)).torus x)
    (h0 : LogCover.log (T 0) 0 = (Config.standardEights (n + 1)).prodLogAt 0)
    (h1 : LogCover.log (T 0) 1 = (Config.standardEights (n + 1)).sepLogAt 0)
    (J : Fin (n + 1) ↪o Fin (2 * (n + 1))) (hJ : ∀ i, (J i : ℕ) / 2 = i) :
    rayFunctional u (Finset.univ.map J.toEmbedding)
        ((HomologicalComplex.homologyMap (singularChainMap ℤ T) (n + 1)).hom
          (Manifold.FlatTorus.torusClass (n + 1))) =
      (-(u : R)) ^ (Finset.univ.filter fun i => Even (J i : ℕ)).card := by
  rw [rayFunctional_map, LinearMap.comp_apply, rayPairing_torus T hT h0 h1 J hJ]
  show MonoidAlgebra.lift ℤ R _ (monomialValue u) _ = _
  rw [MonoidAlgebra.lift_single]
  simp [monomialValue, neg_pow (u : R)]

end Published3.LawrenceRaysSanity
