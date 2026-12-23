import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyColour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ReadValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.TwistedReading
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Colours
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Maps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.PairTwist
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SplitValue
import Canon.Other.Proofs.TQFT.NonSemisimple.IrrationalClass

/-!
# Iterated bounding pair maps on pairs of test and state

The iterates of a relabelling of a surface are relabellings, for a bounding pair map by the twists
along the two bands. When a test and a state glue to a triple read in space, in which the two bands
bound discs that meet the graph in one strand each, the iterate multiplies their pairing by the
powers of the two twist scalars and the quotient of the values of the two degrees of the link.

## Main results

* `Canon.DecoratedSurface.Relabelling.exists_iterate`;
* `Canon.IsBoundingPair.sumRight_iterate_eq`;
* `Canon.ColouredTriple.IsReadBy.degree_eq_add`;
* `Canon.IsStatePairing.apply_relabel_eq_mul`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- A positive iterate of a relabelling of a surface relabels every state as one relabelling. -/
theorem DecoratedSurface.Relabelling.exists_iterate {S : DecoratedSurface r}
    (L : DecoratedSurface.Relabelling S S) {n : ℕ} (hn : 1 ≤ n) :
    ∃ L' : DecoratedSurface.Relabelling S S,
      (∀ x, L'.toDiffeomorph x = L.toDiffeomorph^[n] x) ∧
        ∀ W : DecoratedCobordism (DecoratedSurface.empty r) S,
          ((fun V ↦ V.relabel L)^[n] W).IsDiffeomorphic (W.relabel L') := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨L, fun _ ↦ rfl, fun W ↦ DecoratedCobordism.isDiffeomorphic_refl _⟩
  | succ n _ ih =>
    obtain ⟨L', hL', hW⟩ := ih
    refine ⟨L'.trans L, fun x ↦ ?_, fun W ↦ ?_⟩
    · rw [iterate_succ_apply', ← hL']
      rfl
    · rw [iterate_succ_apply']
      exact ((hW W).relabel L).trans (DecoratedCobordism.isDiffeomorphic_relabel_relabel W L' L)

/-- The twist along a band of the first part of a disjoint union, on that part. -/
lemma Band.twist_inl {M M' : Type*} {a : ℝ × ℝ → M}
    (n : ℤ) (x : M) (h : FactorsThrough (a ∘ Band.shear n) a) :
    Band.twist (Sum.inl ∘ a : ℝ × ℝ → M ⊕ M') n (Sum.inl x) = Sum.inl (Band.twist a n x) := by
  have h' : FactorsThrough ((Sum.inl ∘ a : ℝ × ℝ → M ⊕ M') ∘ Band.shear n)
      (Sum.inl ∘ a : ℝ × ℝ → M ⊕ M') :=
    fun p q e ↦ congrArg (Sum.inl (β := M')) (h (Sum.inl_injective e))
  by_cases hx : x ∈ range a
  · obtain ⟨p, rfl⟩ := hx
    rw [show Band.twist a n (a p) = a (Band.shear n p) from h.extend_apply _ p]
    exact h'.extend_apply _ p
  · rw [show Band.twist a n x = x from extend_apply' _ _ _ hx]
    exact extend_apply' _ _ _ fun ⟨p, e⟩ ↦ hx ⟨p, Sum.inl_injective e⟩

/-- A power of a bounding pair map, joined with the identity of a second surface, is the twist
along the first band times the inverse twist along the second. -/
theorem IsBoundingPair.sumRight_iterate_eq {S T : DecoratedSurface r} {h : ℕ}
    {a b : ℝ × ℝ → S.surface.carrier}
    (hab : IsBoundingPair S.surface.orientation (range fun i ↦ (S.point i).proj) h a b)
    (L : DecoratedSurface.Relabelling S S)
    (hL : ∀ x, L.toDiffeomorph x = (hab.map : S.surface.carrier ≃ₜ S.surface.carrier) x)
    (n : ℕ) (y : (S.disjointUnion T).surface.carrier) :
    (L.sumRight T).toDiffeomorph^[n] y =
      Band.twist (Sum.inl ∘ a) n (Band.twist (Sum.inl ∘ b) (-n) y) := by
  rcases y with x | x
  · have h1 : ∀ k : ℕ, ∀ z, L.toDiffeomorph^[k] z =
        ((hab.map ^ k).1 : S.surface.carrier ≃ₜ S.surface.carrier) z := fun k ↦ by
      induction k with
      | zero => exact fun z ↦ rfl
      | succ k ih => exact fun z ↦ by rw [iterate_succ_apply, ih, hL, pow_succ]; rfl
    rw [Band.twist_inl (-n : ℤ) x (hab.isBand_right.factorsThrough fun x s m ↦ ?_),
      Band.twist_inl (n : ℤ) _ (hab.isBand_left.factorsThrough fun x s m ↦ ?_)]
    · refine Eq.trans ?_ (congrArg Sum.inl ((h1 n x).trans (hab.map_pow_apply n x)))
      exact (Semiconj.iterate_right (f := Sum.inl) (ga := L.toDiffeomorph)
        (gb := (L.sumRight T).toDiffeomorph) (fun _ ↦ rfl) n x).symm
    all_goals
      show _ = _
      simp only [comp_apply, Band.shear]
      rw [add_right_comm]
    · exact hab.isBand_left.apply_add_int _ _ _
    · exact hab.isBand_right.apply_add_int _ _ _
  · have hr : ∀ {c : ℝ × ℝ → S.surface.carrier} (k : ℤ),
        Band.twist (Sum.inl ∘ c) k (Sum.inr x : S.surface.carrier ⊕ T.surface.carrier) =
          Sum.inr x := fun k ↦ extend_apply' _ _ _ fun ⟨_, e⟩ ↦ Sum.inl_ne_inr e
    rw [hr, hr]
    exact iterate_fixed rfl n

/-- Where two classes on one complement differ by `Δ` on a meridian of the link, the degrees of
their readings differ by `Δ`. -/
theorem ColouredTriple.IsReadBy.degree_eq_add {X : ColouredTriple r}
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier} {hG : G.numEnds = 0}
    {ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {L : SpatialFramedLink} {ψ : SphereThree → X.manifold.carrier} {T T₂ : SpaceRibbonGraph r}
    {g g₂ : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : X.IsReadBy L ψ T g)
    (h₂ : (⟨X.manifold, G, hG, ω'⟩ : ColouredTriple r).IsReadBy L ψ T₂ g₂)
    (him : T₂.1.image = T.1.image) (i : Fin L.numComponents)
    {Δ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (γ : C(Circle, ↥(L.toLink.image ∪ T.1.image)ᶜ)) (γ₁ : C(Circle, ↥X.graph.imageᶜ))
    (γ₂ : C(Circle, ↥G.imageᶜ))
    (hγ : IsMeridianLoop (standardOrientation 3) (L.toLink.image ∪ T.1.image) (L.curve i) univ γ)
    (h₁ : ∀ w, (γ₁ w : X.manifold.carrier) = ψ (toSphereThree (γ w)))
    (he : ∀ w, (γ₂ w : X.manifold.carrier) = γ₁ w)
    (hΔ : ω' (loopHomologyClass γ₂) = X.omega (loopHomologyClass γ₁) + Δ) :
    g₂ i = g i + Δ := by
  rw [h.degree i γ γ₁ hγ h₁, ← hΔ]
  revert γ hγ
  rw [← him]
  exact fun γ hγ h₁ ↦ h₂.degree i γ γ₂ hγ fun w ↦ (he w).trans (h₁ w)

/-- The value `1 / 2` moved by a value of an irrational class is not integral. -/
theorem DecoratedSurface.IsIrrational.half_add_ne {S : DecoratedSurface r} (hω : S.IsIrrational)
    (x : singularHomology 1 S.Punctured) (m : ℤ) :
    (QuotientAddGroup.mk (1 / 2 : ℂ) + RelativeCohomologyOne.toHomologyHom S.omega x :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ QuotientAddGroup.mk (m : ℂ) := by
  intro h
  by_cases hx : x = 0
  · rw [hx, map_zero, add_zero] at h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
    rw [zsmul_eq_mul] at hk
    have h2 : ((4 * k - 2 * m + 1 : ℤ) : ℂ) = 0 := by push_cast; linear_combination 2 * hk
    rw [Int.cast_eq_zero] at h2
    omega
  · refine hω x hx ((m : ℚ) - 1 / 2) ?_
    rw [eq_sub_iff_add_eq'.2 h, ← QuotientAddGroup.mk_sub]
    push_cast
    rfl

/-- Two products of powers of twist scalars of different ratios differ. -/
theorem zpow_mul_zpow_neg_mul_ne {θ₁ θ₂ θ₁' θ₂' q : ℂ} {n : ℕ} (hθ₁ : θ₁' ≠ 0) (hθ₂ : θ₂' ≠ 0)
    (hq : q ≠ 0) (h : (θ₁ / θ₂ / (θ₁' / θ₂')) ^ n ≠ 1) :
    θ₁ ^ (n : ℤ) * θ₂ ^ (-(n : ℤ)) * q ≠ θ₁' ^ (n : ℤ) * θ₂' ^ (-(n : ℤ)) * q := fun e ↦ by
  have e' := mul_right_cancel₀ hq e
  simp only [zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_pow] at e'
  exact h (by rw [div_pow, e', div_self (pow_ne_zero _ (div_ne_zero hθ₁ hθ₂))])

section Pairing

variable {P : StatePairing r} (hP : IsStatePairing P)
  (hE : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsAdmissible →
    ∃! x, X.IsExtendedCGPInvariant x)
  (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
    Y.IsExtendedCGPInvariant x)
  (hr : ¬ 4 ∣ r)

variable {S : DecoratedSurface r} {X : ColouredTriple r} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {T : SpaceRibbonGraph r}
  {g g' : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {φa φb : E3 → E3} {θa θb : ℂ}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) X.manifold.carrier} {hG : G.numEnds = 0}
  {ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {Ω Ω' : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ}
  {W W₁ : DecoratedCobordism (DecoratedSurface.empty r) S}
  {N N₁ : DecoratedCobordism S (DecoratedSurface.empty r)}
  {C C₁ : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
  {ι : X.manifold.carrier → C.Carrier} {ι₁ : X.manifold.carrier → C₁.Carrier}

include hP hE hI hr in
/-- A relabelling that is read in the gluing of a test and a state as the twists along two discs
multiplies their pairing, which is not zero, by the powers of the twist scalars and the quotient of
the values of the link at the new and the old degrees. -/
theorem IsStatePairing.apply_relabel_eq_mul
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hL : L.numComponents ≠ 0)
    (hR : X.IsReadBy L ψ T g)
    (ha : T.IsTwistAxis φa θa) (hb : T.IsTwistAxis φb θb)
    (hLa : Disjoint L.toLink.image (range φa)) (hLb : Disjoint L.toLink.image (range φb))
    (m n : ℤ)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist (ψ ∘ toSphereThree ∘ φa) m ∘
      cylinderTwist (ψ ∘ toSphereThree ∘ φb) n) X.graph G)
    (hcompat : X.IsCompatible) (hcompat' : (⟨X.manifold, G, hG,
      ω'⟩ : ColouredTriple r).IsCompatible)
    (hglue : DecoratedCobordism.IsGluing W N C)
    (hX : C.IsComponentDecomposition (n := 1) (fun _ ↦ X) fun _ ↦ ι)
    {K : DecoratedSurface.Relabelling S S}
    (hW : (W.relabel K).IsDiffeomorphic W₁) (hN : N.IsDiffeomorphic N₁)
    (hglue₁ : DecoratedCobordism.IsGluing W₁ N₁ C₁)
    (hX₁ : C₁.IsComponentDecomposition (n := 1)
      (fun _ ↦ (⟨X.manifold, G, hG, ω'⟩ : ColouredTriple r)) fun _ ↦ ι₁)
    (hw : C₁.weight = C.weight)
    (hdeg : ∀ T₂ g₂, T₂.1.image = T.1.image →
      (⟨X.manifold, G, hG, ω'⟩ : ColouredTriple r).IsReadBy L ψ T₂ g₂ → g₂ = g')
    (hgen : ∀ i (k : ℤ), g i ≠ QuotientAddGroup.mk (k : ℂ))
    (hgen' : ∀ i (k : ℤ), g' i ≠ QuotientAddGroup.mk (k : ℂ))
    (hΩ : ∀ i, UnrolledWeightModule.IsKirbyColour r (g i) (Ω i))
    (hΩ' : ∀ i, UnrolledWeightModule.IsKirbyColour r (g' i) (Ω' i))
    (hne : T.valueWithLoops L.toFramedLink Ω ≠ 0) :
    P S N W ≠ 0 ∧ P S N (W.relabel K) = θa ^ m * θb ^ n *
      (T.valueWithLoops L.toFramedLink Ω' / T.valueWithLoops L.toFramedLink Ω) * P S N W := by
  have hZ := fun C ↦ DecoratedCobordism.existsUnique_isZValue hE hI C
  obtain ⟨T₂, g₂, hc₂, hR₂⟩ :=
    hR.exists_pairTwist hg ha hb hLa hLb m n hG hc ω'
  have him : T₂.1.image = T.1.image := hc₂.image_eq.symm.trans
    ((image_congr fun x hx ↦ by
      rw [comp_apply, hb.cylinderTwist_of_mem_image n hx, ha.cylinderTwist_of_mem_image m hx]).trans
        (image_id' _))
  obtain rfl := hdeg T₂ g₂ him hR₂
  have hx := hR.isCGPInvariant_valueWithLoops hr hcompat hτ hg (.inl hL) hgen hΩ
  have hx₁ := hR₂.isCGPInvariant_valueWithLoops hr hcompat' hτ hg (.inl hL) hgen' hΩ'
  have himL : L.toFramedLink.image = L.toLink.image := by
    simp only [FramedLink.image, FramedLink.support, Set.image_iUnion, ← Set.range_comp]
    rfl
  have hdiv : L.normalizedValue r (T₂.valueWithLoops L.toFramedLink Ω') =
      θa ^ m * θb ^ n *
        (T.valueWithLoops L.toFramedLink Ω' / T.valueWithLoops L.toFramedLink Ω) *
          L.normalizedValue r (T.valueWithLoops L.toFramedLink Ω) := by
    rw [SpaceRibbonGraph.valueWithLoops_pairTwist m n ha hb hc₂ L.toFramedLink (himL ▸ hLa)
        (himL ▸ hLb) Ω',
      SpatialFramedLink.normalizedValue, SpatialFramedLink.normalizedValue]
    field_simp
  refine ⟨fun e ↦ ?_, ?_⟩
  · have h0 := (hP.eq_zero_iff_of_isGluing hE hI hglue hX hx).1 e
    rw [SpatialFramedLink.normalizedValue, div_eq_zero_iff, or_iff_right hne] at h0
    exact mul_ne_zero (pow_ne_zero _ (UnrolledWeightModule.deltaPlus_ne_zero hx.2.1))
      (pow_ne_zero _ (UnrolledWeightModule.deltaMinus_ne_zero hx.2.1)) h0
  · rw [hP.eq_of_isDiffeomorphic hZ hW hN, hP.eq_of_isGluing hE hI hglue₁ hX₁ hx₁,
      hP.eq_of_isGluing hE hI hglue hX hx, hw, hdiv]
    ring

end Pairing

end Canon

end
