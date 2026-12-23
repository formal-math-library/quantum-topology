import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.DegreeShift
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SplitData
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.TwistedPair
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.TwistPairs

/-!
# Pairs of states on which the iterates of a bounding pair map act by different factors

A twist model is a triple split at a union of two surfaces and read in space through surgery on
one knot of degree one half, in which two bands of the first surface bound discs, each met by one
strand of known twist scalar, with a known non-zero value for every degree of the knot. The
iterates of a bounding pair map multiply the pairing of the two halves of such a model by powers
of the twist scalars and a factor that does not see the colours of the strands, so two models that
differ in the twist scalars give states on which no iterate acts by one scalar.

## Main definitions

* `Canon.TwistModel`

## Main results

* `Canon.IsStatePairing.exists_twistPairs`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- A triple split at a decorated surface `S` and read in space through one surgery knot of degree
`1 / 2`, with twist discs at the bands `a`, `b` on axes of scalars `θa`, `θb`, a meridian of the
knot crossing the level at `x₀` and `x₁`, and values `phase α * weight` at the degrees `α`. -/
structure TwistModel (S : DecoratedSurface r) (a b : ℝ × ℝ → S.surface.carrier)
    (x₀ x₁ : S.Punctured) (θa θb : ℂ) (phase : ℂ → ℂ) where
  /-- The triple. -/
  triple : ColouredTriple r
  connectedSpace : ConnectedSpace triple.manifold.carrier
  /-- The function of which the surface is the zero level. -/
  level : triple.manifold.carrier → ℝ
  /-- The parametrisation of the level. -/
  param : S.surface.carrier → triple.manifold.carrier
  isSplit : triple.IsSplit S level param
  /-- The surgery knot. -/
  link : SpatialFramedLink
  numComponents_eq : link.numComponents = 1
  /-- The tube of the knot. -/
  tube : Fin link.numComponents → ℝ × ℂ → E3
  /-- The exterior map of the surgery. -/
  glue : SphereThree → triple.manifold.carrier
  /-- The solid torus glued in. -/
  core : Fin link.numComponents → ℝ × ℂ → triple.manifold.carrier
  /-- The graph in space. -/
  graph : SpaceRibbonGraph r
  hasTubeFramings : link.toLink.HasTubeFramings tube link.framingNumber
  isSurgeryGluing :
    link.toLink.IsSurgeryGluing triple.manifold.orientation tube glue core
  isReadBy :
    triple.IsReadBy link glue graph fun _ ↦ QuotientAddGroup.mk (1 / 2 : ℂ)
  /-- The copy of space at the first band. -/
  chartA : E3 → E3
  /-- The copy of space at the second band. -/
  chartB : E3 → E3
  /-- The radius of the first disc. -/
  radiusA : ℝ
  /-- The radius of the second disc. -/
  radiusB : ℝ
  isTwistAxisA : graph.IsTwistAxis chartA θa
  isTwistAxisB : graph.IsTwistAxis chartB θb
  disjointA : Disjoint link.toLink.image (range chartA)
  disjointB : Disjoint link.toLink.image (range chartB)
  isTwistDiscA : triple.IsTwistDisc level param a (glue ∘ toSphereThree ∘ chartA) radiusA
  isTwistDiscB : triple.IsTwistDisc level param b (glue ∘ toSphereThree ∘ chartB) radiusB
  exists_meridian : ∀ i, ∃ (γ : C(Circle, ↥(link.toLink.image ∪ graph.1.image)ᶜ))
    (γ₁ : C(Circle, ↥triple.graph.imageᶜ)),
    IsMeridianLoop (standardOrientation 3) (link.toLink.image ∪ graph.1.image) (link.curve i) univ
        γ ∧
      (∀ w, (γ₁ w : triple.manifold.carrier) = glue (toSphereThree (γ w))) ∧
      (∀ w : Circle, 0 ≤ (w : ℂ).im → 0 ≤ level (γ₁ w)) ∧
      (∀ w : Circle, (w : ℂ).im ≤ 0 → level (γ₁ w) ≤ 0 ∧
        (γ₁ w : triple.manifold.carrier) ∉ glue ∘ toSphereThree ∘ chartA '' twistCylinder ∪
          glue ∘ toSphereThree ∘ chartB '' twistCylinder) ∧
      (γ₁ 1 : triple.manifold.carrier) = param x₀ ∧
      (γ₁ (Circle.exp Real.pi) : triple.manifold.carrier) = param x₁
  /-- The part of the value that the degree does not change. -/
  weight : ℂ
  weight_ne_zero : weight ≠ 0
  valueWithLoops_eq : ∀ α : ℂ, (∀ k : ℤ, α ≠ k) →
    graph.valueWithLoops link.toFramedLink (fun _ ↦ UnrolledWeightModule.kirbyColour r α) =
      phase α * weight

/-- Being half an integer and no integer. -/
lemma one_half_ne_int (k : ℤ) : (1 / 2 : ℂ) ≠ k := fun h ↦ by
  have h2 : ((2 * k - 1 : ℤ) : ℂ) = 0 := by push_cast; linear_combination (-2) * h
  rw [Int.cast_eq_zero] at h2
  omega

section Pairing

variable {P : StatePairing r} (hP : IsStatePairing P)
  (hE : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsAdmissible →
    ∃! x, X.IsExtendedCGPInvariant x)
  (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
    Y.IsExtendedCGPInvariant x)
  (hr : ¬ 4 ∣ r)

include hP hE hI hr in
/-- The two halves of a twist model are seen by a relabelling by the two twists as multiplied by
the twist scalars and the change of the phase. -/
theorem IsStatePairing.exists_eq_mul_of_twistModel {S : DecoratedSurface r}
    [Nonempty S.surface.carrier] {a b : ℝ × ℝ → S.surface.carrier} {x₀ x₁ : S.Punctured}
    {θa θb : ℂ} {phase : ℂ → ℂ} (M : TwistModel S a b x₀ x₁ θa θb phase)
    (hphase : ∀ α : ℂ, (∀ k : ℤ, α ≠ k) → phase α ≠ 0) (m n : ℤ)
    (L : DecoratedSurface.Relabelling S S)
    (hL : ∀ y, L.toDiffeomorph y = Band.twist a m (Band.twist b n y))
    {b₀ b₁ : S.Punctured} (h₀ : b₀ ∈ S.baseSet) (h₁ : b₁ ∈ S.baseSet) (δ₀ : Path b₀ x₀)
    (δ₁ : Path b₁ x₁) (k₀ : L.punctured x₀ = x₀) (k₁ : L.punctured x₁ = x₁) {α : ℂ}
    (hα : (QuotientAddGroup.mk α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
      QuotientAddGroup.mk (1 / 2 : ℂ) + (RelativeCohomologyOne.pathValue
          (((δ₁.map L.punctured.continuous).cast rfl k₁.symm).trans δ₁.symm)
          (L.mapsTo_punctured h₁) h₁ S.omega -
        RelativeCohomologyOne.pathValue
          (((δ₀.map L.punctured.continuous).cast rfl k₀.symm).trans δ₀.symm)
          (L.mapsTo_punctured h₀) h₀ S.omega))
    (hα' : ∀ k : ℤ, (QuotientAddGroup.mk α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠
      QuotientAddGroup.mk (k : ℂ)) :
    ∃ (W : DecoratedCobordism (DecoratedSurface.empty r) S)
      (N : DecoratedCobordism S (DecoratedSurface.empty r)),
      P S N W ≠ 0 ∧
        P S N (W.relabel L) = θa ^ m * θb ^ n * (phase α / phase (1 / 2)) * P S N W := by
  have := M.connectedSpace
  obtain ⟨c, hc⟩ := M.isSplit.exists_class
  obtain ⟨W, N, C, jW, jN, hW, hN, hgl, ι, hdec⟩ := M.isSplit.exists_isGluing hc
  obtain ⟨G, hG, ω', him, hcar, hs', harc, W₁, N₁, C₁, ι₁, hW₁, hN₁, hgl₁, hdec₁, hw⟩ :=
    hW.exists_twisted_pairTwist M.isSplit hc hN hgl M.isTwistDiscA M.isTwistDiscB m n L hL
  have hαk : ∀ k : ℤ, α ≠ k := fun k e ↦ hα' k (by rw [e])
  have hhalf : ∀ k : ℤ, (QuotientAddGroup.mk (1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠
      QuotientAddGroup.mk (k : ℂ) := fun k h ↦ by
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
    rw [zsmul_eq_mul] at hj
    exact one_half_ne_int (k - 2 * j) (by push_cast; linear_combination hj)
  have hdeg : ∀ T₂ g₂, T₂.1.image = M.graph.1.image →
      (⟨M.triple.manifold, G, hG, ω'⟩ : ColouredTriple r).IsReadBy M.link M.glue T₂ g₂ →
        g₂ = fun _ ↦ QuotientAddGroup.mk α := by
    intro T₂ g₂ himT hR₂
    funext i
    obtain ⟨γ, γ₁, hγ, hγ₁, hup, hlow, he₀, he₁⟩ := M.exists_meridian i
    let γ₂ : C(Circle, ↥G.imageᶜ) :=
      ⟨fun w ↦ ⟨γ₁ w, fun h ↦ (γ₁ w).2 (him.subset h)⟩,
        (continuous_subtype_val.comp γ₁.continuous).subtype_mk _⟩
    rw [hα]
    refine M.isReadBy.degree_eq_add hR₂ himT i γ γ₁ γ₂ hγ hγ₁ (fun _ ↦ rfl) ?_
    refine harc γ₁ γ₂ (fun _ ↦ rfl) hup (fun w hw ↦ ?_) x₀ x₁ b₀ b₁ h₀ h₁ he₀ he₁ δ₀ δ₁ k₀ k₁
    obtain ⟨hle, hout⟩ := hlow w hw
    rw [mem_union, not_or] at hout
    exact ⟨hle, by rw [cylinderTwist_of_notMem M.isTwistDiscB.injective n hout.2,
      cylinderTwist_of_notMem M.isTwistDiscA.injective m hout.1]⟩
  obtain ⟨hne, heq⟩ := hP.apply_relabel_eq_mul hE hI hr M.hasTubeFramings M.isSurgeryGluing
    (by rw [M.numComponents_eq]; exact one_ne_zero) M.isReadBy M.isTwistAxisA M.isTwistAxisB
    M.disjointA M.disjointB m n hcar M.isSplit.isCompatible hs'.isCompatible hgl hdec hW₁ hN₁
    hgl₁ hdec₁ hw hdeg (fun _ ↦ hhalf) (fun _ ↦ hα')
    (Ω := fun _ ↦ UnrolledWeightModule.kirbyColour r (1 / 2))
    (Ω' := fun _ ↦ UnrolledWeightModule.kirbyColour r α)
    (fun _ ↦ ⟨1 / 2, one_half_ne_int, rfl, rfl⟩) (fun _ ↦ ⟨α, hαk, rfl, rfl⟩)
    (fun e ↦ mul_ne_zero (hphase _ one_half_ne_int) M.weight_ne_zero
      ((M.valueWithLoops_eq _ one_half_ne_int).symm.trans e))
  refine ⟨W, N, hne, heq.trans (congrArg (fun q ↦ θa ^ m * θb ^ n * q * P S N W) ?_)⟩
  exact (congrArg₂ (· / ·) (M.valueWithLoops_eq _ hαk)
    (M.valueWithLoops_eq _ one_half_ne_int)).trans (mul_div_mul_right _ _ M.weight_ne_zero)

include hP hE hI hr in
/-- Two twist models on the union of a surface of irrational class with a second one, differing in
the ratio of the twist scalars, give for every positive exponent two pairs of test and state
on which the iterate of the bounding pair map acts by different factors. -/
theorem IsStatePairing.exists_twistPairs {S T : DecoratedSurface r}
    [ConnectedSpace S.surface.carrier] (hω : S.IsIrrational) {h : ℕ}
    {a b : ℝ × ℝ → S.surface.carrier}
    (hab : IsBoundingPair S.surface.orientation (range fun i ↦ (S.point i).proj) h a b)
    (L : DecoratedSurface.Relabelling S S)
    (hL : ∀ x, L.toDiffeomorph x = (hab.map : S.surface.carrier ≃ₜ S.surface.carrier) x)
    {x₀ x₁ : (S.disjointUnion T).Punctured}
    (hx₀ : x₀.1 ∉ Sum.inl '' (a '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
      b '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))))
    (hx₁ : x₁.1 ∉ Sum.inl '' (a '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
      b '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))))
    {θ₁ θ₂ θ₁' θ₂' : ℂ}
    (hθ : ∀ n : ℕ, n ≠ 0 → (θ₁ / θ₂ / (θ₁' / θ₂')) ^ n ≠ 1)
    {phase : ℂ → ℂ} (hphase : ∀ α : ℂ, (∀ k : ℤ, α ≠ k) → phase α ≠ 0)
    (M : TwistModel (S.disjointUnion T) (Sum.inl ∘ a) (Sum.inl ∘ b) x₀ x₁ θ₁ θ₂ phase)
    (M' : TwistModel (S.disjointUnion T) (Sum.inl ∘ a) (Sum.inl ∘ b) x₀ x₁ θ₁' θ₂' phase) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ (W W' : DecoratedCobordism (DecoratedSurface.empty r) (S.disjointUnion T))
        (N N' : DecoratedCobordism (S.disjointUnion T) (DecoratedSurface.empty r)) (ρ ρ' : ℂ),
        P _ N W ≠ 0 ∧ P _ N' W' ≠ 0 ∧
          P _ N ((fun V ↦ V.relabel (L.sumRight T))^[n] W) = ρ * P _ N W ∧
          P _ N' ((fun V ↦ V.relabel (L.sumRight T))^[n] W') = ρ' * P _ N' W' ∧ ρ ≠ ρ' := by
  intro n hn
  obtain ⟨K, hK, hKW⟩ := (L.sumRight T).exists_iterate hn
  have hKt : ∀ y, K.toDiffeomorph y =
      Band.twist (Sum.inl ∘ a) (n : ℤ) (Band.twist (Sum.inl ∘ b) (-n : ℤ) y) := fun y ↦
    (hK y).trans (hab.sumRight_iterate_eq L hL n y)
  have : Nonempty (S.disjointUnion T).surface.carrier :=
    ⟨(Sum.inl (Classical.arbitrary S.surface.carrier) : S.surface.carrier ⊕ T.surface.carrier)⟩
  have hband : ∀ {e : ℝ × ℝ → S.surface.carrier}, IsAnnularBand (𝓡 2) e → ∀ (k : ℤ)
      (y : S.surface.carrier), y ∉ e '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) →
        Band.twist e k y = y := fun {e} he k y hy ↦ by
    by_cases h : y ∈ range e
    · obtain ⟨q, rfl⟩ := h
      exact Band.twist_apply_of_notMem_Icc he k fun hq ↦ hy ⟨q, ⟨mem_univ _, hq⟩, rfl⟩
    · exact Band.twist_of_notMem h k
  have hfix : ∀ {x : (S.disjointUnion T).Punctured},
      x.1 ∉ Sum.inl '' (a '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
        b '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) → K.punctured x = x := fun {x} hx ↦ by
    refine Subtype.ext ((K.toDiffeomorph.symm.injective.eq_iff'
      (K.toDiffeomorph.symm_apply_apply _)).2 ?_)
    obtain ⟨y | y, hy⟩ := x
    · have hya := fun h ↦ hx ⟨y, Or.inl h, rfl⟩
      have hyb := fun h ↦ hx ⟨y, Or.inr h, rfl⟩
      refine (Eq.trans (hK _) ?_).symm
      refine (Semiconj.iterate_right (f := Sum.inl) (ga := L.toDiffeomorph)
        (gb := (L.sumRight T).toDiffeomorph) (fun _ ↦ rfl) n y).symm.trans (congrArg Sum.inl
          (iterate_fixed ?_ n))
      rw [hL, ← pow_one hab.map, hab.map_pow_apply, hband hab.isBand_right _ y hyb,
        hband hab.isBand_left _ y hya]
    · exact ((hK _).trans (iterate_fixed rfl n)).symm
  have hinr : ∀ y, K.toDiffeomorph.symm (Sum.inr y) = Sum.inr y := fun y ↦ by
    refine (K.toDiffeomorph.symm.injective.eq_iff' (K.toDiffeomorph.symm_apply_apply _)).2 ?_
    exact ((hK _).trans (iterate_fixed rfl n)).symm
  have hinl : ∀ x, ∃ x', K.toDiffeomorph.symm (Sum.inl x) = Sum.inl x' := fun x ↦ by
    rcases hy : K.toDiffeomorph.symm (Sum.inl x) with x' | y
    · exact ⟨x', rfl⟩
    · have h := (congrArg K.toDiffeomorph hy).symm.trans (K.toDiffeomorph.apply_symm_apply _)
      exact absurd (((hK _).trans (iterate_fixed rfl n)).symm.trans h) Sum.inr_ne_inl
  obtain ⟨b₀, h₀, δ₀, z₀, hz₀⟩ :=
    DecoratedSurface.exists_pathValue_shift K hinl hinr (hfix hx₀)
  obtain ⟨b₁, h₁, δ₁, z₁, hz₁⟩ :=
    DecoratedSurface.exists_pathValue_shift K hinl hinr (hfix hx₁)
  obtain ⟨α, hα⟩ := QuotientAddGroup.mk_surjective
    (QuotientAddGroup.mk (1 / 2 : ℂ) + RelativeCohomologyOne.toHomologyHom S.omega (z₁ - z₀) :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  have hα' : ∀ k : ℤ, (QuotientAddGroup.mk α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠
      QuotientAddGroup.mk (k : ℂ) := fun k ↦ hα ▸ hω.half_add_ne _ k
  rw [map_sub, ← hz₀, ← hz₁] at hα
  obtain ⟨W, N, hne, heq⟩ := hP.exists_eq_mul_of_twistModel hE hI hr M hphase
    n (-n) K hKt h₀ h₁ δ₀ δ₁ (hfix hx₀) (hfix hx₁) hα hα'
  obtain ⟨W', N', hne', heq'⟩ := hP.exists_eq_mul_of_twistModel hE hI hr M'
    hphase n (-n) K hKt h₀ h₁ δ₀ δ₁ (hfix hx₀) (hfix hx₁) hα hα'
  have hq : phase α / phase (1 / 2) ≠ 0 :=
    div_ne_zero (hphase _ fun k e ↦ hα' k (by rw [e])) (hphase _ one_half_ne_int)
  have hit : ∀ (N₀ : DecoratedCobordism (S.disjointUnion T) (DecoratedSurface.empty r)) V,
      P _ N₀ ((fun V ↦ V.relabel (L.sumRight T))^[n] V) = P _ N₀ (V.relabel K) := fun N₀ V ↦
    hP.eq_of_isDiffeomorphic (fun C ↦ DecoratedCobordism.existsUnique_isZValue hE hI C) (hKW V)
      (DecoratedCobordism.isDiffeomorphic_refl N₀)
  exact ⟨W, W', N, N', _, _, hne, hne', (hit N W).trans heq, (hit N' W').trans heq',
    zpow_mul_zpow_neg_mul_ne M'.isTwistAxisA.ne_zero M'.isTwistAxisB.ne_zero hq
      (hθ n (by omega))⟩

end Pairing

end Canon

end
