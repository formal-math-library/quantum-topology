import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.PairTwist
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.TwistedState

/-!
# Split triples twisted along a pair of discs

The twists along two discs of a split triple are a twist of its sublevel. So they turn the triple
into one split along the same level, with the state relabelled by the twists along the two bands.

## Main results

* `Canon.ColouredTriple.IsTwistDisc.isSublevelTwist`
* `Canon.ColouredTriple.IsSplitState.exists_twisted_pairTwist`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.ColouredTriple

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {S : DecoratedSurface r}
  {f : X.manifold.carrier → ℝ} {e : S.surface.carrier → X.manifold.carrier}
  {a b : ℝ × ℝ → S.surface.carrier} {φa φb : E3 → X.manifold.carrier} {ρa ρb : ℝ}

/-- The graph does not meet the cylinder of a twist disc in the superlevel. -/
lemma IsTwistDisc.notMem_twistCylinder_of_mem_image (h : X.IsTwistDisc f e a φa ρa)
    (hs : X.IsSplit S f e) {x : X.manifold.carrier} (hx : x ∈ X.graph.image) (hf : 0 ≤ f x) :
    x ∉ φa '' twistCylinder := by
  rintro ⟨p, hp, rfl⟩
  obtain ⟨h0, h1⟩ := h.eq_zero_of_mem_image p hp hx
  have hle : f (φa p) ≤ 0 := (h.nonpos_iff p hp).2 (by simp [h0, h1, sq_nonneg])
  have hρ := h.radius_eq p hp (hs.range_param.superset (le_antisymm hle hf))
  simp only [h0, h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hρ
  exact (pow_pos h.radius_mem.1 2).ne hρ

/-- The twists along two discs are a twist of the sublevel, on the complement of their walls. -/
theorem IsTwistDisc.isSublevelTwist (ha : X.IsTwistDisc f e a φa ρa)
    (hb : X.IsTwistDisc f e b φb ρb) (hs : X.IsSplit S f e) (m n : ℤ) :
    X.IsSublevelTwist f e (fun y ↦ Band.twist a m (Band.twist b n y))
      (cylinderTwist φa m ∘ cylinderTwist φb n)
      ((φb '' twistWall)ᶜ ∩ cylinderTwist φb n ⁻¹' (φa '' twistWall)ᶜ) where
  isOpen := ContinuousOn.isOpen_inter_preimage (fun _ hx ↦ (contMDiffAt_cylinderTwist
      hb.isLocalDiffeomorphAt hb.injective n hx).continuousAt.continuousWithinAt)
    (isOpen_compl_image_twistWall hb.isLocalDiffeomorphAt)
    (isOpen_compl_image_twistWall ha.isLocalDiffeomorphAt)
  sublevel_subset _ hx :=
    ⟨hb.notMem_twistWall hx, ha.notMem_twistWall ((hb.nonpos_cylinderTwist_iff n _).2 hx)⟩
  image_subset x hx := ⟨disjoint_left.1 hb.disjoint_image_twistWall hx, by
    show cylinderTwist φb n x ∉ φa '' twistWall
    rw [hb.cylinderTwist_of_mem_image n hx]
    exact disjoint_left.1 ha.disjoint_image_twistWall hx⟩
  injOn := ((bijective_cylinderTwist ha.injective m).injective.comp
    (bijective_cylinderTwist hb.injective n).injective).injOn
  isLocalDiffeomorphAt x hx :=
    (isLocalDiffeomorphAt_cylinderTwist hb.isLocalDiffeomorphAt hb.injective n hx.1).comp
      (K := 𝓡 3) (P := X.manifold.carrier)
      (isLocalDiffeomorphAt_cylinderTwist ha.isLocalDiffeomorphAt ha.injective m hx.2)
  preservesOrientationAt x hx :=
    (preservesOrientationAt_cylinderTwist ha.isLocalDiffeomorphAt ha.injective
      ha.isOrientationPreserving m hx.2).comp
      (preservesOrientationAt_cylinderTwist hb.isLocalDiffeomorphAt hb.injective
        hb.isOrientationPreserving n hx.1)
      ((isLocalDiffeomorphAt_cylinderTwist ha.isLocalDiffeomorphAt ha.injective m
        hx.2).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_cylinderTwist hb.isLocalDiffeomorphAt hb.injective n
        hx.1).mdifferentiableAt (by simp))
  image_sublevel := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx ↦
      (ha.nonpos_cylinderTwist_iff m _).2 ((hb.nonpos_cylinderTwist_iff n x).2 hx)) fun y hy ↦ ?_
    obtain ⟨z, rfl⟩ := (bijective_cylinderTwist ha.injective m).surjective y
    obtain ⟨x, rfl⟩ := (bijective_cylinderTwist hb.injective n).surjective z
    exact ⟨x, (hb.nonpos_cylinderTwist_iff n x).1 ((ha.nonpos_cylinderTwist_iff m _).1 hy), rfl⟩
  apply_param y := by
    rw [comp_apply,
      cylinderTwist_band hb.injective hb.isBand hs.injective_param hb.radius_mem hb.band_eq
        hb.radius_eq,
      cylinderTwist_band ha.injective ha.isBand hs.injective_param ha.radius_mem ha.band_eq
        ha.radius_eq]
  apply_of_mem_image x hx := by
    rw [comp_apply, hb.cylinderTwist_of_mem_image n hx, ha.cylinderTwist_of_mem_image m hx]
  eventuallyEq_id x hx hf := by
    filter_upwards [cylinderTwist_eventuallyEq_id hb.continuous hb.injective n
        (hb.notMem_twistCylinder_of_mem_image hs hx hf),
      cylinderTwist_eventuallyEq_id ha.continuous ha.injective m
        (ha.notMem_twistCylinder_of_mem_image hs hx hf)] with y h₁ h₂
    rw [comp_apply, h₁]
    exact h₂

/-- The twists along a pair of discs turn a split triple into one split along the same level,
whose state is relabelled by the twists along the two bands and whose class changes on a loop of
an arc above and a fixed arc below by what the relabelling does to paths from the base points. -/
theorem IsSplitState.exists_twisted_pairTwist [ConnectedSpace X.manifold.carrier]
    [Nonempty S.surface.carrier] {c : X.LevelClass S e}
    {W : DecoratedCobordism (DecoratedSurface.empty r) S}
    {N : DecoratedCobordism S (DecoratedSurface.empty r)}
    {C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {jW : W.Carrier → X.manifold.carrier} {jN : N.Carrier → X.manifold.carrier}
    (hs : X.IsSplit S f e) (hc : RelativeCohomologyOne.toHomologyHom c = X.omega)
    (hW : X.IsSplitState S f e c W jW) (hN : X.IsSplitTest S f e c N jN)
    (hgl : DecoratedCobordism.IsGluing W N C) (ha : X.IsTwistDisc f e a φa ρa)
    (hb : X.IsTwistDisc f e b φb ρb) (m n : ℤ) (L : DecoratedSurface.Relabelling S S)
    (hL : ∀ y, L.toDiffeomorph y = Band.twist a m (Band.twist b n y)) :
    ∃ (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) X.manifold.carrier) (hG : G.numEnds = 0)
      (ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      G.image = X.graph.image ∧
      EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φa m ∘ cylinderTwist φb n) X.graph G ∧
      (⟨X.manifold, G, hG, ω'⟩ : ColouredTriple r).IsSplit S f e ∧
      (∀ (γ : C(Circle, ↥X.graph.imageᶜ)) (γ' : C(Circle, ↥G.imageᶜ)),
        (∀ w, (γ' w : X.manifold.carrier) = γ w) →
        (∀ w : Circle, 0 ≤ (w : ℂ).im → 0 ≤ f (γ w)) →
        (∀ w : Circle, (w : ℂ).im ≤ 0 → f (γ w) ≤ 0 ∧
          cylinderTwist φa m (cylinderTwist φb n (γ w)) = γ w) →
        ∀ (x₀ x₁ b₀ b₁ : S.Punctured) (h₀ : b₀ ∈ S.baseSet) (h₁ : b₁ ∈ S.baseSet),
          (γ 1 : X.manifold.carrier) = e x₀ →
          (γ (Circle.exp Real.pi) : X.manifold.carrier) = e x₁ →
          ∀ (δ₀ : Path b₀ x₀) (δ₁ : Path b₁ x₁) (k₀ : L.punctured x₀ = x₀)
            (k₁ : L.punctured x₁ = x₁),
            ω' (loopHomologyClass γ') = X.omega (loopHomologyClass γ) +
              (RelativeCohomologyOne.pathValue
                (((δ₁.map L.punctured.continuous).cast rfl k₁.symm).trans δ₁.symm)
                (L.mapsTo_punctured h₁) h₁ S.omega -
              RelativeCohomologyOne.pathValue
                (((δ₀.map L.punctured.continuous).cast rfl k₀.symm).trans δ₀.symm)
                (L.mapsTo_punctured h₀) h₀ S.omega)) ∧
      ∃ (W₁ : DecoratedCobordism (DecoratedSurface.empty r) S)
        (N₁ : DecoratedCobordism S (DecoratedSurface.empty r))
        (C₁ : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
        (ι : X.manifold.carrier → C₁.Carrier),
        (W.relabel L).IsDiffeomorphic W₁ ∧ N.IsDiffeomorphic N₁ ∧
          DecoratedCobordism.IsGluing W₁ N₁ C₁ ∧
          C₁.IsComponentDecomposition (n := 1) (fun _ ↦ ⟨X.manifold, G, hG, ω'⟩) (fun _ ↦ ι) ∧
          C₁.weight = C.weight := by
  obtain ⟨G, hG, ω', him, hcar, hs', -, harc, h⟩ := hW.exists_twisted hs hc hN hgl L
    (((funext hL : ⇑L.toDiffeomorph = _)).symm ▸ ha.isSublevelTwist hb hs m n)
  exact ⟨G, hG, ω', him, hcar, hs', harc, h⟩

end Canon.ColouredTriple

end
