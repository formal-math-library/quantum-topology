import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourNullSkein
import Canon.Other.Proofs.Lemmas.Skein.Threading.TwistPolynomial
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Cyclic
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscTwist.ChartLinks
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeTwist.Operator

/-!
# The twist operator of a meridian disc

At a primitive `4r`-th root of unity the twist polynomial in the operator of the boundary curve of a
meridian disc carries the operator of every skein of the boundary surface to that of the skein
twisted along the curve: in a round chart about the disc it blows down the parallel cores, which
twists what is between them and the boundary.

## Main results

* `Canon.IsMeridianDisc.aeval_twistPolynomial_mul`: it carries a skein to its twist;
* `Canon.aeval_twistPolynomial_flatLift_pow`: it has order dividing `4r`;
* `Canon.IsMeridianDisc.aeval_twistPolynomial_pow_mul`: its inverse twists the other way.
-/

noncomputable section

open Set Function Filter Polynomial
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [CompactSpace F]
  [T2Space F] {o : ManifoldOrientation I F} {genera : List ℕ}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  {hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation genera) c}
  {K : Type*} [Field K] {A : Kˣ} {r : ℕ}

omit [T2Space F] in
/-- A link of the upper part of the collar is the vector that its class gives the empty link. -/
lemma bhmvRepresentation_apply_empty
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    {a : openUnitInterval} (hL : L.image ⊆ univ ×ˢ Ioi a) :
    bhmvRepresentation K A hc (SkeinAlgebra.mk o K A L)
        (bhmvStateSpace.vector K A (FramedLink.emptyLink (𝓡 3) _)) =
      bhmvStateSpace.vector K A (L.map hc.contMDiff hc.injective hc.injective_mfderiv) := by
  have he : (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion genera)).image = ∅ := by
    simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]
  rw [isTQFTOperator_bhmvRepresentation K A hc L a _ hL (by simp [he]) (by simp [he])]
  exact congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic
    (.trans _ _ _ (.rel _ _ (FramedLink.union_comm_isotopyStep _ _ _))
      (FramedLink.empty_union _ _ rfl _)))

/-- An operator which acts on the multiples of a cyclic vector as an algebra map conjugates by
that map. -/
lemma mul_eq_mul_of_cyclic {R S V : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    [AddCommMonoid V] [Module R V] (Φ : S →ₐ[R] Module.End R V) (τ : S →ₐ[R] S)
    (T : Module.End R V) {v₀ : V} (hcyc : ∀ v, ∃ x, Φ x v₀ = v)
    (h : ∀ y, T (Φ y v₀) = Φ (τ y) v₀) (y : S) : T * Φ y = Φ (τ y) * T :=
  LinearMap.ext fun v => by
    obtain ⟨x, rfl⟩ := hcyc v
    show T (Φ y (Φ x v₀)) = Φ (τ y) (T (Φ x v₀))
    rw [h x, ← Module.End.mul_apply (Φ y), ← map_mul, h, map_mul, map_mul]
    rfl

variable {γ : SimpleClosedCurve I F} {d : openUnitDisc → standardHandlebodyUnion genera}

namespace DiscTwist

open BHMVPlanar (inSpace image_inSpace_subset outerPairing outerPairing_vector)

variable (D : DiscPlane hc γ d) {e : ℝ × ℝ → F} {η : ℝ} {Γ : E3 → E3}

/-- At each link between the two heights the twist polynomial pairs with an outer link as the
link twisted along the thinned band. -/
lemma outerPairing_aeval_twistPolynomial (he : IsAnnularBand I e) (hcore : ∀ t, e (t, 0) = γ t)
    (hη : 0 < η) (hΓ : Skein.IsPositiveEmbedding (standardOrientation 3) Γ)
    (hU : MapsTo Γ univ (standardHandlebodyUnion genera : Set E3))
    (hband : ∀ q σ s, 1 ≤ σ → planarPoint q = polarExp σ s →
      Γ q = c (e (s, η * across (q 2)), D.height σ))
    (hmeet : ∀ q p, Γ q = c p → p.2 ∈ Icc (D.height (11 / 10)) (D.height (3 / 2)) →
      Real.exp (2 * Real.pi) < ‖planarPoint q‖)
    (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r) (hrr : (r : K) ≠ 0)
    {N N' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hN : N.image ⊆ univ ×ˢ twistHeights D)
    (hN' : N'.support = tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      (Prod.map (Band.twist (thinBand e η) 1) id) '' N.support)
    (X : FramedLink (𝓡 3) E3)
    (hX : Disjoint X.image (standardHandlebodyUnion genera : Set E3)) :
    outerPairing K A X hX
        (aeval (bhmvRepresentation K A hc (SkeinAlgebra.mk o K A γ.flatLift))
          (Skein.twistPolynomial A r)
          (bhmvStateSpace.vector K A (N.map hc.contMDiff hc.injective hc.injective_mfderiv))) =
      outerPairing K A X hX
        (bhmvStateSpace.vector K A (N'.map hc.contMDiff hc.injective hc.injective_mfderiv)) := by
  set T := bhmvRepresentation K A hc (SkeinAlgebra.mk o K A γ.flatLift)
  set P := N.map hc.contMDiff hc.injective hc.injective_mfderiv
  have hdX : ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion genera),
      Disjoint (inSpace L).image X.image := fun L => (hX.mono_right (image_inSpace_subset L)).symm
  set Z := (inSpace P).union X (hdX P)
  have hPim : (inSpace P).image ⊆ Subtype.val '' (c '' (univ ×ˢ twistHeights D)) := by
    rw [inSpace, FramedLink.image_map, FramedLink.image_map]
    exact image_mono (image_mono hN)
  have hZ : Disjoint Z.image (Γ '' BHMVPlanar.LongitudeColour.slab 3 (1 / 2) 1) := by
    rw [FramedLink.image_union, disjoint_union_left]
    exact ⟨(disjoint_collar_slab D hband hmeet).mono_left hPim,
      hX.mono_right (image_subset_iff.2 fun q _ => hU (mem_univ q))⟩
  obtain ⟨W, Ψ, hW, hΨ, hΨn⟩ := RoundTube.exists_union_chart (fun _ => turnShare_of_le)
    (fun _ => turnShare_of_ge) hΓ contDiff_turnShare hA hr hrr Z hZ
  set lin := (outerPairing K A X hX).comp
    (LinearMap.applyₗ (R := K) (bhmvStateSpace.vector K A P))
  have hpow : ∀ n : ℕ, lin (T ^ n) = Ψ (Skein.Torus.threaded A 1 0 ^ n) := fun n => by
    obtain ⟨L, hLim, hLmk, hLs⟩ := exists_coreLink D he hband hcore hη hΓ.2.1 n A
    have hb : D.height (3 / 2) < D.height (7 / 4) ∧ D.height (7 / 4) < D.height 2 :=
      ⟨D.strictMono_height (by norm_num), D.strictMono_height (by norm_num)⟩
    have hL : L.image ⊆ univ ×ˢ Ioi (D.height (7 / 4)) := fun p hp =>
      ⟨mem_univ _, by rw [(hLim hp).2]; exact hb.2⟩
    have hP : Disjoint P.image (c '' (univ ×ˢ Ici (D.height (7 / 4)))) := by
      rw [FramedLink.image_map, disjoint_image_iff hc.injective]
      exact disjoint_left.2 fun p hp hp' => ((hN hp).2.2.trans hb.1).not_ge hp'.2
    have hd : Disjoint (L.map hc.contMDiff hc.injective hc.injective_mfderiv).image P.image := by
      refine (hP.mono_right ?_).symm
      rw [FramedLink.image_map]
      exact image_mono (hL.trans (prod_mono Subset.rfl Ioi_subset_Ici_self))
    show outerPairing K A X hX ((T ^ n) (bhmvStateSpace.vector K A P)) = _
    rw [← map_pow, ← hLmk, isTQFTOperator_bhmvRepresentation K A hc L _ P hL hP hd,
      outerPairing_vector, Skein.joinClass_eq K A (hdX _)]
    refine hΨn n _ ?_
    rw [FramedLink.support_union, BHMVPlanar.support_inSpace_union, FramedLink.support_map,
      FramedLink.support_union, union_assoc, ← hLs, image_image]
    refine congrArg (· ∪ _) (image_congr' fun v => ?_)
    exact (tangentMap_comp_at v ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hc.contMDiff.mdifferentiableAt (by simp))).symm
  have haeval : lin (aeval T (Skein.twistPolynomial A r)) =
      Ψ (aeval (Skein.Torus.threaded A 1 0) (Skein.twistPolynomial A r)) := by
    simp only [aeval_eq_sum_range, map_sum, map_smul, hpow]
  rw [outerPairing_vector, Skein.joinClass_eq K A (hdX _)]
  refine haeval.trans (hΨ.trans (SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq ?_)))
  rw [hW, FramedLink.support_union, FramedLink.support_union, image_union, inSpace, inSpace,
    FramedLink.support_map, FramedLink.support_map, FramedLink.support_map,
    FramedLink.support_map, hN', image_image, image_image, image_image, image_image]
  congr 1
  · refine image_congr fun v hv => ?_
    have hp : v.proj.2 ∈ twistHeights D := (hN (mem_image_of_mem _ hv)).2
    have hcv : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ (Subtype.val ∘ c : _ → E3) :=
      contMDiff_subtype_val.comp hc.contMDiff
    have hb : IsAnnularBand I (thinBand e η) := isAnnularBand_thin he hη
    have hτ := Skein.contMDiff_thicken (Band.contMDiff_twist hb 1)
    have hev : RoundTube.chartTurn Γ turnShare ∘ (Subtype.val ∘ c) =ᶠ[𝓝 v.proj]
        (Subtype.val ∘ c) ∘ Prod.map (Band.twist (thinBand e η) 1) id := by
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hp] with p hp'
      exact chartTurn_collar D he hband hΓ hη hmeet hp'
    rw [← tangentMap_comp_at v ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hc.contMDiff.mdifferentiableAt (by simp)),
      ← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hc.contMDiff.mdifferentiableAt (by simp)),
      ← tangentMap_comp_at v (hcv.mdifferentiableAt (by simp))
        (hτ.mdifferentiableAt (by simp)),
      ← tangentMap_comp_at v ?_ (hcv.mdifferentiableAt (by simp))]
    · exact tangentMap_eq_of_eventuallyEq hev
    · exact RoundTube.mdifferentiableAt_chartTurn (fun _ => turnShare_of_le)
        (fun _ => turnShare_of_ge) hΓ contDiff_turnShare (disjoint_left.1
        ((disjoint_collar_slab D hband hmeet)) ⟨_, ⟨_, ⟨mem_univ _, hp⟩, rfl⟩, rfl⟩)
  · refine (image_congr fun v hv => ?_).trans (image_id' _)
    rw [tangentMap_eq_of_eventuallyEq (chartTurn_eventuallyEq_id hΓ hU
      (disjoint_left.1 hX (mem_image_of_mem _ hv))), tangentMap_id]
    rfl

end DiscTwist

/-- The colour `r - 1` on a curve acts by zero. -/
lemma aeval_colour_flatLift_eq_zero (γ : SimpleClosedCurve I F)
    (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r) (hrr : (r : K) ≠ 0) :
    aeval (bhmvRepresentation K A hc (SkeinAlgebra.mk o K A γ.flatLift))
      (Chebyshev.S K ((r : ℤ) - 1)) = 0 := by
  have hreg : ∀ x : K, (((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K)) * x = 0 → x = 0 :=
    fun x hx => (mul_eq_zero.1 hx).resolve_left fun h => by
      have h2 : A ^ (2 : ℤ) = A ^ (-2 : ℤ) := Units.ext (sub_eq_zero.1 h)
      have h4 : A ^ 4 = 1 := by
        calc A ^ 4 = A ^ (2 : ℤ) * A ^ (2 : ℤ) := by rw [← zpow_add]; rfl
          _ = 1 := by nth_rw 2 [h2]; rw [← zpow_add, add_neg_cancel, zpow_zero]
      have := Nat.le_of_dvd (by norm_num) (hA.dvd_of_pow_eq_one 4 h4)
      omega
  have hrr' : ∀ x : K, (r : K) * x = 0 → x = 0 := fun x hx =>
    (mul_eq_zero.1 hx).resolve_left hrr
  set z := aeval (SkeinAlgebra.mk o K A γ.flatLift) (Chebyshev.S K ((r : ℤ) - 1))
  have hz := (isThreading_flatBand_iff o K A (fun _ : Fin 1 => γ)
    (fun a b hab => absurd (Subsingleton.elim a b) hab) (Chebyshev.S K ((r : ℤ) - 1)) z).2
      (by simp [z])
  have h := hc.operator_eq_zero_of_forall_pairing
    (Φ := (bhmvRepresentation K A hc).toLinearMap) contMDiff_id injective_id
    (isOrientationPreserving_id o) (isTQFTOperator_bhmvRepresentation K A hc) (x := z)
    fun _ hf hinj ho => mem_pairingRadical.2 fun L hL => by
      rw [show z = _ from SkeinModule.isThreading_iff_eq_threadEach.1 hz]
      exact SkeinModule.unionMap_threadEach_eq_zero hreg (by omega) hA.pow_eq_one hrr' hf hinj ho
        L hL γ.flatLift _ (0 : Fin 1) rfl
  rw [SkeinAlgebra.map_id_apply] at h
  rw [aeval_algHom_apply]
  exact h

/-- The twist operator of a curve has order dividing `4r`. -/
theorem aeval_twistPolynomial_flatLift_pow
    (γ : SimpleClosedCurve I F) (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : K) ≠ 0) :
    aeval (bhmvRepresentation K A hc (SkeinAlgebra.mk o K A γ.flatLift))
      (Skein.twistPolynomial A r) ^ (4 * r) = 1 :=
  Skein.aeval_twistPolynomial_pow hA (by omega) (aeval_colour_flatLift_eq_zero γ hA hr hrr)

namespace IsMeridianDisc

open DiscTwist (thinBand twistHeights isAnnularBand_thin)

variable {e : ℝ × ℝ → F} (hd : IsMeridianDisc hc γ d) (he : IsAnnularBand I e)
  (hp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation o e)
  (hcore : ∀ t, e (t, 0) = γ t)

include hd hp hcore in
/-- On the vector of the empty link the twist polynomial in the curve of the disc twists a skein
along the curve. -/
lemma aeval_twistPolynomial_apply_empty (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : K) ≠ 0) (y : SkeinAlgebra o K A) :
    aeval (bhmvRepresentation K A hc (SkeinAlgebra.mk o K A γ.flatLift))
        (Skein.twistPolynomial A r) (bhmvRepresentation K A hc y
          (bhmvStateSpace.vector K A (FramedLink.emptyLink (𝓡 3) _))) =
      bhmvRepresentation K A hc (SkeinAlgebra.inducedMap K A (Band.contMDiff_twist he 1)
          (Band.twistHomeomorph he 1).injective (Band.isOrientationPreserving_twist o he 1) y)
        (bhmvStateSpace.vector K A (FramedLink.emptyLink (𝓡 3) _)) := by
  obtain ⟨D⟩ := hd.nonempty_discPlane
  obtain ⟨η, Γ, hη, hΓ, hU, hband, hmeet⟩ := D.exists_roundChart he hp hcore
  have hb : IsAnnularBand I (thinBand e η) := isAnnularBand_thin he hη
  have hclass : Band.twistClass o he 1 = Band.twistClass o hb 1 :=
    Band.twistClass_comp_prod he (u := id) contDiff_id (fun _ => rfl) (fun x => by simp)
      (contDiff_const.mul contDiff_id) (fun x => by simpa using hη) hb 1
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk t L =>
    simp only [map_smul, LinearMap.smul_apply]
    refine congrArg (t • ·) ?_
    let J : Skein.Subinterval := ⟨D.height (11 / 10), D.height (3 / 2), (D.height _).2.1.le,
      D.strictMono_height (by norm_num), (D.height _).2.2.le⟩
    rw [← SkeinAlgebra.mk_eq_of_isIsotopic o K A (FramedLink.isIsotopic_map_vmap J L)]
    set N := L.map (Skein.Subinterval.contMDiff_vmap I J) J.vmap_injective
      (Skein.Subinterval.injective_mfderiv_vmap I J)
    have hN : N.image ⊆ univ ×ˢ twistHeights D := by
      rw [FramedLink.image_map]
      rintro _ ⟨p, -, rfl⟩
      exact ⟨mem_univ _, J.lo_lt_toFun p.2, J.toFun_lt_hi p.2⟩
    rw [show SkeinAlgebra.inducedMap K A (Band.contMDiff_twist he 1)
        (Band.twistHomeomorph he 1).injective (Band.isOrientationPreserving_twist o he 1)
        (SkeinAlgebra.mk o K A N) = SkeinAlgebra.inducedMap K A (Band.contMDiff_twist hb 1)
        (Band.twistHomeomorph hb 1).injective (Band.isOrientationPreserving_twist o hb 1)
        (SkeinAlgebra.mk o K A N) from
        congrArg (fun φ => QuantumRep.skeinAction o K A φ (SkeinAlgebra.mk o K A N)) hclass]
    have hinj : Injective (Band.twist (thinBand e η) 1) := (Band.twistHomeomorph hb 1).injective
    rw [show SkeinAlgebra.inducedMap K A (Band.contMDiff_twist hb 1)
        (Band.twistHomeomorph hb 1).injective (Band.isOrientationPreserving_twist o hb 1)
        (SkeinAlgebra.mk o K A N) = _ from
      SkeinAlgebra.inducedMap_mk K A (Band.contMDiff_twist hb 1) hinj
        (Band.isOrientationPreserving_twist o hb 1) N]
    set N' := N.map (Skein.contMDiff_thicken (Band.contMDiff_twist hb 1))
      (hinj.prodMap injective_id) (Skein.isOrientationPreserving_thicken
        (Band.contMDiff_twist hb 1) (Band.isOrientationPreserving_twist o hb 1)).injective_mfderiv
    have hN' : N'.image ⊆ univ ×ˢ Ioi (D.height (11 / 10)) := by
      rw [FramedLink.image_map]
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨mem_univ _, (hN hp).2.1⟩
    rw [bhmvRepresentation_apply_empty N (hN.trans (prod_mono Subset.rfl Ioo_subset_Ioi_self)),
      bhmvRepresentation_apply_empty N' hN']
    exact BHMVPlanar.eq_of_forall_outerPairing_eq fun X hX =>
      DiscTwist.outerPairing_aeval_twistPolynomial D he hcore hη hΓ hU hband hmeet hA hr hrr hN
        (FramedLink.support_map _ _ _ _) X hX

include hd hp hcore in
/-- **The twist of a meridian disc.** The twist polynomial in the operator of the curve of a
meridian disc carries the operator of each skein of the boundary surface to that of the skein
twisted along the curve. -/
theorem aeval_twistPolynomial_mul (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : K) ≠ 0) (y : SkeinAlgebra o K A) :
    aeval (bhmvRepresentation K A hc (SkeinAlgebra.mk o K A γ.flatLift))
        (Skein.twistPolynomial A r) * bhmvRepresentation K A hc y =
      bhmvRepresentation K A hc (SkeinAlgebra.inducedMap K A (Band.contMDiff_twist he 1)
          (Band.twistHomeomorph he 1).injective (Band.isOrientationPreserving_twist o he 1) y) *
        aeval (bhmvRepresentation K A hc (SkeinAlgebra.mk o K A γ.flatLift))
          (Skein.twistPolynomial A r) := by
  have hvac := aeval_twistPolynomial_apply_empty hd he hp hcore hA hr hrr
  exact mul_eq_mul_of_cyclic (bhmvRepresentation K A hc) _ _
    (exists_apply_vector_empty_eq (isTQFTOperator_bhmvRepresentation K A hc))
    (aeval_twistPolynomial_apply_empty hd he hp hcore hA hr hrr) y

include hd hp hcore in
/-- The inverse of the twist operator carries each skein to its twist the other way. -/
theorem aeval_twistPolynomial_pow_mul (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : K) ≠ 0) (y : SkeinAlgebra o K A) :
    aeval (bhmvRepresentation K A hc (SkeinAlgebra.mk o K A γ.flatLift))
          (Skein.twistPolynomial A r) ^ (4 * r - 1) * bhmvRepresentation K A hc y =
      bhmvRepresentation K A hc (SkeinAlgebra.inducedMap K A (Band.contMDiff_twist he (-1))
          (Band.twistHomeomorph he (-1)).injective
          (Band.isOrientationPreserving_twist o he (-1)) y) *
        aeval (bhmvRepresentation K A hc (SkeinAlgebra.mk o K A γ.flatLift))
          (Skein.twistPolynomial A r) ^ (4 * r - 1) := by
  set V := aeval (bhmvRepresentation K A hc (SkeinAlgebra.mk o K A γ.flatLift))
    (Skein.twistPolynomial A r)
  have hpow : V ^ (4 * r - 1) * V = 1 := by
    rw [← pow_succ, show 4 * r - 1 + 1 = 4 * r by omega]
    exact aeval_twistPolynomial_flatLift_pow γ hA hr hrr
  have hpow' : V * V ^ (4 * r - 1) = 1 := by rwa [← pow_succ', pow_succ]
  set y' := SkeinAlgebra.inducedMap K A (Band.contMDiff_twist he (-1))
    (Band.twistHomeomorph he (-1)).injective (Band.isOrientationPreserving_twist o he (-1)) y
  have hy : SkeinAlgebra.inducedMap K A (Band.contMDiff_twist he 1)
      (Band.twistHomeomorph he 1).injective (Band.isOrientationPreserving_twist o he 1) y' = y := by
    show QuantumRep.skeinAction o K A (Band.twistClass o he 1)
      (QuantumRep.skeinAction o K A (Band.twistClass o he (-1)) y) = y
    rw [← AlgEquiv.mul_apply, ← map_mul, ← Band.twistClass_add, add_neg_cancel]
    show SkeinAlgebra.inducedMap K A (Band.contMDiff_twist he 0)
      (Band.twistHomeomorph he 0).injective (Band.isOrientationPreserving_twist o he 0) y = y
    refine Eq.trans ?_ (SkeinAlgebra.map_id_apply y)
    congr 2
    exact funext fun x => Band.twist_zero he x
  have h := aeval_twistPolynomial_mul hd he hp hcore hA hr hrr y'
  rw [hy] at h
  calc V ^ (4 * r - 1) * bhmvRepresentation K A hc y
      = V ^ (4 * r - 1) * (bhmvRepresentation K A hc y * V) * V ^ (4 * r - 1) := by
        rw [mul_assoc, mul_assoc, hpow', mul_one]
    _ = _ := by rw [← h, ← mul_assoc (V ^ (4 * r - 1)) V, hpow, one_mul]

end IsMeridianDisc

end Canon

end
