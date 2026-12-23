import Canon.Alexander.GroupRing
import Canon.Published3.Knot.LinkingHom
import Canon.Knot.Standard
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SpaceComplementGroup
import Canon.Lemmas.Knot.Sphere

/-!
# Tests for the linking homomorphism of a link

* The homomorphism sends smooth loops to their linking numbers, and it is the only one.
* It agrees with the linking homomorphisms of the components in the lemmas of the library, does not
  depend on the base point, and sends meridians to `± e_i`; it is surjective, with the commutator
  subgroup as its kernel, and for a knot it is an abelianisation map onto the integers.
* Neither the trivial homomorphism nor the opposite one is a linking homomorphism.
* For the unit circle, the loop along the second circle of the Hopf link has the value `-1`, and a
  distant loop has the value `0`.
-/

namespace Published3.LinkingHomTest

open FundamentalGroup
open scoped Manifold ContDiff unitInterval

variable {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (x : L.complement)

/-- The linking homomorphism sends the class of a smooth loop to its linking numbers. -/
theorem isLinkingHom_linkingHom : IsLinkingHom (linkingHom L x) :=
  (existsUnique_isLinkingHom L x).choose_spec.1

/-- It is the only homomorphism with this property. -/
theorem eq_linkingHom {φ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ)}
    (h : IsLinkingHom φ) : φ = linkingHom L x :=
  (existsUnique_isLinkingHom L x).choose_spec.2 φ h

/-- The coordinate of the component `i` is the linking homomorphism of that component in the lemmas
of the library, which is defined through a covering. -/
theorem componentLinkingHom_eq (i : Fin n) :
    componentLinkingHom L i x = L.componentLinkingHom i x := by
  ext1 g
  obtain ⟨γ, ℓ, hγ, hp, hℓ, rfl⟩ := LinkingVector.exists_closedCurve L.complement x g
  refine Multiplicative.toAdd.injective ?_
  rw [LinkingVector.toAdd_componentLinkingHom L x i (hγ.of_le (by exact_mod_cast le_top)) hp hℓ]
  exact congrFun (congrArg Multiplicative.toAdd (isLinkingHom_linkingHom L x γ ℓ hγ hp hℓ)) i

/-- The vector of the coordinates. -/
theorem linkingHom_apply (g : FundamentalGroup L.complement x) :
    linkingHom L x g =
      Multiplicative.ofAdd fun i => Multiplicative.toAdd (componentLinkingHom L i x g) :=
  rfl

/-- The linking numbers do not depend on the base point: carrying a class along a path does not
change them. -/
theorem linkingHom_mulEquivOfPath {y : L.complement} (δ : Path x y)
    (g : FundamentalGroup L.complement x) :
    linkingHom L y (fundamentalGroupMulEquivOfPath δ g) = linkingHom L x g := by
  rw [linkingHom_apply, linkingHom_apply]
  refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
  rw [componentLinkingHom_eq, componentLinkingHom_eq, L.componentLinkingHom_mulEquivOfPath]

/-- A meridian of the component `i`, carried to any base point, has the value `e_i` or `-e_i`. -/
theorem linkingHom_meridian (T : Knot.Tube L) (i : Fin n) (δ : Path (T.basePoint i) x) :
    linkingHom L x (fundamentalGroupMulEquivOfPath δ (T.meridianClass i)) =
        Multiplicative.ofAdd (Pi.single i 1) ∨
      linkingHom L x (fundamentalGroupMulEquivOfPath δ (T.meridianClass i)) =
        Multiplicative.ofAdd (Pi.single i (-1)) := by
  have key (m : ℤ) (h : L.componentLinkingHom i x (fundamentalGroupMulEquivOfPath δ
      (T.meridianClass i)) = Multiplicative.ofAdd m) :
      linkingHom L x (fundamentalGroupMulEquivOfPath δ (T.meridianClass i)) =
        Multiplicative.ofAdd (Pi.single i m) := by
    rw [linkingHom_apply]
    refine congrArg Multiplicative.ofAdd (funext fun k => ?_)
    rw [componentLinkingHom_eq]
    rcases eq_or_ne i k with rfl | hik
    · rw [h, Pi.single_eq_same, toAdd_ofAdd]
    · rw [Knot.Link.componentLinkingHom_meridianClass_of_ne T hik, Pi.single_eq_of_ne' hik,
        toAdd_one]
  exact (Knot.Link.componentLinkingHom_meridianClass_self T i δ).imp (key 1) (key (-1))

/-- The linking homomorphism is surjective. -/
theorem linkingHom_surjective : Function.Surjective (linkingHom L x) := by
  obtain ⟨μ, h1, h2⟩ := L.exists_forall_componentLinkingHom_eq x
  have hμ (i : Fin n) : Multiplicative.ofAdd (Pi.single i 1) ∈ (linkingHom L x).range := by
    have key (m : ℤ) (h : L.componentLinkingHom i x (μ i) = Multiplicative.ofAdd m) :
        linkingHom L x (μ i) = Multiplicative.ofAdd (Pi.single i m) := by
      rw [linkingHom_apply]
      refine congrArg Multiplicative.ofAdd (funext fun k => ?_)
      rw [componentLinkingHom_eq]
      rcases eq_or_ne i k with rfl | hik
      · rw [h, Pi.single_eq_same, toAdd_ofAdd]
      · rw [h2 i k hik, Pi.single_eq_of_ne' hik, toAdd_one]
    rcases h1 i with h | h
    · exact ⟨μ i, key 1 h⟩
    · exact ⟨(μ i)⁻¹, by rw [map_inv, key (-1) h, ← ofAdd_neg, ← Pi.single_neg, neg_neg]⟩
  intro v
  have hv : v = ∏ i, Multiplicative.ofAdd (Pi.single i 1 : Fin n → ℤ) ^ v.toAdd i := by
    refine Multiplicative.toAdd.injective (funext fun k => ?_)
    rw [toAdd_prod, Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [Pi.single_eq_of_ne' hik]
    · simp
  rw [← MonoidHom.mem_range, hv]
  exact Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (hμ i) _

/-- The kernel of the linking homomorphism is the commutator subgroup: the group `ℤⁿ` is the first
homology of the complement, and the linking numbers determine the homology class of a loop. -/
theorem ker_linkingHom :
    (linkingHom L x).ker = commutator (FundamentalGroup L.complement x) := by
  have hpc : IsPathConnected L.carrierᶜ := by
    obtain ⟨T⟩ := Knot.Tube.nonempty L
    have h := T.isPathConnected_complementOf Finset.univ
    rwa [L.complementOf_univ] at h
  obtain ⟨hpc', hiso⟩ :=
    Knot.nonempty_mulEquiv_fundamentalGroup_compl_stereoInv L.isCompact_carrier hpc
  have hset : (L.toSphere.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      (Knot.stereoInv '' L.carrier)ᶜ := congrArg compl (L.carrier_toSphere)
  obtain ⟨y⟩ := (L.toSphere.pathConnectedSpace_complement_sphere).nonempty
  let e : L.toSphere.complement ≃ₜ ↥(Knot.stereoInv '' L.carrier)ᶜ := Homeomorph.setCongr hset
  obtain ⟨f⟩ := hiso x (e y)
  obtain ⟨a⟩ := L.toSphere.nonempty_abelianization_addEquiv_sphere y
  let g : FundamentalGroup L.toSphere.complement y ≃* FundamentalGroup L.complement x :=
    (MulEquiv.ofBijective (FundamentalGroup.map e y)
      (FundamentalGroup.map_homeomorph_bijective e y)).trans f
  exact Abelianization.ker_eq_commutator_of_surjective
    ((MulEquiv.toAdditive g.abelianizationCongr).symm.trans a) _ (linkingHom_surjective L x)

/-- For a knot the linking number is an abelianisation map of its group onto the integers. -/
theorem isAbelianizationMap_componentLinkingHom
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x : K.complement) :
    Alexander.IsAbelianizationMap (componentLinkingHom K 0 x) := by
  refine ⟨fun m => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := linkingHom_surjective K x (Multiplicative.ofAdd fun _ => m.toAdd)
    exact ⟨g, congrArg Multiplicative.ofAdd (congrFun (congrArg Multiplicative.toAdd hg) 0)⟩
  · rw [← ker_linkingHom]
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, linkingHom_apply]
    refine ⟨fun h => congrArg Multiplicative.ofAdd (funext fun i => ?_), fun h =>
      congrArg Multiplicative.ofAdd (congrFun (congrArg Multiplicative.toAdd h) 0)⟩
    rw [Subsingleton.elim i 0, h]
    rfl

/-- The trivial homomorphism is not a linking homomorphism. -/
theorem not_isLinkingHom_one (i : Fin n) :
    ¬ IsLinkingHom (1 : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ)) := fun h => by
  obtain ⟨g, hg⟩ := linkingHom_surjective L x (Multiplicative.ofAdd (Pi.single i 1))
  rw [← eq_linkingHom L x h, MonoidHom.one_apply] at hg
  simpa using congrFun (congrArg Multiplicative.toAdd hg) i

/-- The homomorphism with the opposite signs is not a linking homomorphism. -/
theorem not_isLinkingHom_inv (i : Fin n) : ¬ IsLinkingHom (linkingHom L x)⁻¹ := fun h => by
  obtain ⟨g, hg⟩ := linkingHom_surjective L x (Multiplicative.ofAdd (Pi.single i 1))
  have h1 := DFunLike.congr_fun (eq_linkingHom L x h) g
  rw [MonoidHom.inv_apply, hg] at h1
  have h2 : -(1 : ℤ) = 1 := by simpa using congrFun (congrArg Multiplicative.toAdd h1) i
  norm_num at h2

/-- The loop `t ↦ (1 + cos t, 0, sin t)` in the complement of the unit circle has the value `-1`:
it crosses the disc bounded by the circle once, downwards. -/
theorem exists_loop_unknot :
    ∃ (x : Knot.unknot.complement) (ℓ : Path x x),
      (∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) =
        !₂[1 + Real.cos (2 * Real.pi * s), 0, Real.sin (2 * Real.pi * s)]) ∧
      linkingHom Knot.unknot x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) =
        Multiplicative.ofAdd fun _ => -1 := by
  have hc (t : ℝ) : Knot.hopfCurve 1 t ∈ Knot.unknot.complement := by
    refine (Knot.unknot.mem_complement _).2 fun _ s h => ?_
    have h' : Knot.hopfCurve 0 s = Knot.hopfCurve 1 t := by rw [Knot.hopfCurve_zero]; exact h
    exact absurd (Knot.hopfCurve_injective h').1 (by decide)
  let x : Knot.unknot.complement := ⟨Knot.hopfCurve 1 0, hc 0⟩
  let ℓ : Path x x :=
    { toFun := fun s => ⟨Knot.hopfCurve 1 (2 * Real.pi * s), hc _⟩
      continuous_toFun := ((Knot.contDiff_hopfCurve 1).continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [x])
      target' := Subtype.ext (by simp [x, Knot.hopfCurve]) }
  refine ⟨x, ℓ, fun s => ?_, ?_⟩
  · simp [ℓ, Knot.hopfCurve]
  · rw [isLinkingHom_linkingHom Knot.unknot x (Knot.hopfCurve 1) ℓ (Knot.contDiff_hopfCurve 1)
      (Knot.periodic_hopfCurve 1) fun _ => rfl]
    refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
    have h0 : Knot.unknot i = Knot.hopfCurve 0 := Knot.hopfCurve_zero.symm
    rw [Knot.lk, Knot.integral_det_eq_linkingIntegral, h0,
      Knot.linkingIntegral_hopfCurve (by decide), neg_div, div_self (by positivity)]
    norm_num

/-- The loop `t ↦ (3 + cos t, sin t, 0)`, which runs around a distant disc, has the value `0`. -/
theorem exists_distant_loop_unknot :
    ∃ (x : Knot.unknot.complement) (ℓ : Path x x),
      (∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) =
        !₂[3 + Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0]) ∧
      linkingHom Knot.unknot x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) = 1 := by
  have hc (t : ℝ) : Knot.xyCircle 3 t ∈ Knot.unknot.complement := by
    refine (Knot.unknot.mem_complement _).2 fun _ s h => ?_
    have h0 : Real.cos s = 3 + Real.cos t := congrArg (fun v => v 0) h
    linarith [Real.cos_le_one s, Real.neg_one_le_cos t]
  let x : Knot.unknot.complement := ⟨Knot.xyCircle 3 0, hc 0⟩
  let ℓ : Path x x :=
    { toFun := fun s => ⟨Knot.xyCircle 3 (2 * Real.pi * s), hc _⟩
      continuous_toFun := ((Knot.contDiff_xyCircle 3).continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [x])
      target' := Subtype.ext (by simp [x, Knot.xyCircle]) }
  refine ⟨x, ℓ, fun s => rfl, ?_⟩
  rw [isLinkingHom_linkingHom Knot.unknot x (Knot.xyCircle 3) ℓ (Knot.contDiff_xyCircle 3)
    (Knot.periodic_xyCircle 3) fun _ => rfl]
  refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
  have h0 : Knot.unknot i = Knot.xyCircle 0 := Knot.unknotCurve_eq_xyCircle
  rw [Knot.lk, Knot.integral_det_eq_linkingIntegral, h0, Knot.linkingIntegral_xyCircle, zero_div,
    round_zero]
  rfl

end Published3.LinkingHomTest
