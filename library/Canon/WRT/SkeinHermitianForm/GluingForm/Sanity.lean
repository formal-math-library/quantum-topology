/-
Tests and examples for the Hermitian form by gluing.
-/
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.LevelThree
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.SplitWeight
import Canon.FurtherTheorems.IntegralForm.Sanity
import Canon.WRT.SkeinHermitianForm.Double.Sanity
import Canon.WRT.SkeinHermitianForm.GluingForm
import Canon.WRT.SkeinHermitianForm.Sanity
import Canon.WRT.SkeinHermitianForm.SurgeryValue.Sanity

/-!
# Tests for `ComparisonTheorems.SkeinHermitianForm.IsGluingForm`

* The form is Hermitian, it is determined by the values of the doubles, and there is none outside
  the parameters of the theory.
* The other form of the library: in every genus `FurtherTheorems.IntegralForm.IsHermitianForm` is `𝒟`
  times the form by gluing.
* Level three: every splitting has a form by gluing for both global dimensions `D = ±1`.
* The sphere: at every index the ball with a link `L` and the empty ball pair to the invariant of
  the 3-sphere with `L`, and the ball has the norm `1 / D`; for `D > 0` the form is that of
  `WRT.IsBHMVHermitianForm`.
* The torus: at every index the solid torus has the norm `1`, the value of `S² × S¹`.
* What is not the form: its other multiples, in particular zero, its negative and the form `( , )`.
-/

namespace ComparisonTheorems.SkeinHermitianForm.GluingFormSanity

open scoped Manifold ContDiff
open BordismB Metric Skein WRT

noncomputable section

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g} {p : ℕ} {A : ℂˣ} {D : ℂ}
  {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}

/-- Outside the theory there is no form by gluing: the index is odd and at least three, the
parameter has order twice the index, and the global dimension is one of two numbers. -/
theorem parameters (hB : IsGluingForm s p A D B) :
    Odd p ∧ 3 ≤ p ∧ IsPrimitiveRoot A (2 * p) ∧ (D = (eta p A)⁻¹ ∨ D = -(eta p A)⁻¹) := by
  simpa only [and_assoc] using isGlobalDimension_iff.1 hB.1

/-- **The form is Hermitian**: the two orders of two links give a value of the double and its
complex conjugate, which is the value for the opposite orientation. -/
theorem apply_and_swap (hB : IsGluingForm s p A D B) {N : BordismB.ClosedOrientedManifold 3}
    {i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}
    (hN : IsHandlebodyDouble s N i₁ i₂) {L₁ L₂ : FramedLink (𝓡 3) s.lower}
    {K : FramedLink (𝓡 3) N.carrier}
    (hK : (K : Set N.carrier) = i₁ '' (Subtype.val '' (L₁ : Set s.lower)) ∪
      i₂ '' (Subtype.val '' (L₂ : Set s.lower)))
    {z : ℂ} (hz : IsSurgeryValue p A D N.carrier N.orientation K z) :
    B (BHMVSpace.ofLink s ℂ A L₁) (BHMVSpace.ofLink s ℂ A L₂) = z ∧
      B (BHMVSpace.ofLink s ℂ A L₂) (BHMVSpace.ofLink s ℂ A L₁) = starRingEnd ℂ z :=
  ⟨hB.2 N i₁ i₂ hN L₁ L₂ K z hK hz,
    hB.2 N.reverse i₂ i₁ (DoubleSanity.swap hN).1 L₂ L₁ K _ (hK.trans (Set.union_comm _ _)) hz.neg⟩

/-- **The form is unique** where the doubles with links have values: the links in the handlebody
span the space. -/
theorem unique {B' : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (hB : IsGluingForm s p A D B) (hB' : IsGluingForm s p A D B')
    (hex : ∀ L₁ L₂ : FramedLink (𝓡 3) s.lower, ∃ N i₁ i₂, IsHandlebodyDouble s N i₁ i₂ ∧
      ∃ (K : FramedLink (𝓡 3) N.carrier) (z : ℂ),
        (K : Set N.carrier) = i₁ '' (Subtype.val '' (L₁ : Set s.lower)) ∪
          i₂ '' (Subtype.val '' (L₂ : Set s.lower)) ∧
        IsSurgeryValue p A D N.carrier N.orientation K z) : B = B' := by
  have hspan (q : BHMVSpace s ℂ A → Prop) (h0 : ∀ L, q (BHMVSpace.ofLink s ℂ A L))
      (h1 : ∀ v w, q v → q w → q (v + w)) (h2 : ∀ (a : ℂ) v, q v → q (a • v)) (v) : q v := by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s ℂ A) v
    exact SkeinModule.induction_on (p := fun u => q (BHMVSpace.mk s ℂ A u)) s.lowerOrientation ℂ A
      u h0 (fun x y hx hy => (map_add (BHMVSpace.mk s ℂ A) x y).symm ▸ h1 _ _ hx hy)
      fun a x hx => (map_smul (BHMVSpace.mk s ℂ A) a x).symm ▸ h2 _ _ hx
  refine LinearMap.ext₂ fun v w => hspan (fun v => ∀ w, B v w = B' v w)
    (fun L₁ => hspan _ (fun L₂ => ?_) ?_ ?_) ?_ ?_ v w
  · obtain ⟨N, i₁, i₂, hN, K, z, hK, hz⟩ := hex L₁ L₂
    exact (hB.2 N i₁ i₂ hN L₁ L₂ K z hK hz).trans (hB'.2 N i₁ i₂ hN L₁ L₂ K z hK hz).symm
  · exact fun v w hv hw => by rw [map_add, map_add, hv, hw]
  · exact fun a v hv => by rw [map_smulₛₗ, map_smulₛₗ, hv]
  · exact fun v v' hv hv' w => by
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hv, hv']
  · exact fun a v hv w => by rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hv]

/-! ### The other form of the library -/

/-- **The form on the space of the universal construction.**  Let `M` be the closed handlebody of
the splitting as a bordism from the empty surface, with any weight and any Lagrangian subspace on
its boundary.  For links `Λ₁`, `Λ₂` in `M` and their images `L₁`, `L₂` in the 3-sphere the form
`FurtherTheorems.IntegralForm.IsHermitianForm` is `𝒟 = η⁻¹` times the form by gluing with the global
dimension `𝒟`. -/
theorem isHermitianForm_eq_mul (hB : IsGluingForm s p A (eta p A)⁻¹ B) {S : ExtendedSurface}
    {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.surface.carrier} {M : ExtendedBordismB ExtendedSurface.empty S}
    {j : M.toBordismB.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hj : FurtherNotions.IsFirstHandlebody s e M.toBordismB j) {B' : _}
    (hB' : FurtherTheorems.IntegralForm.IsHermitianForm p A (BandedPoints.empty S) B')
    {L₁ L₂ : FramedLink (𝓡 3) s.lower} {Λ₁ Λ₂ : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier}
    (h₁ : j '' Λ₁ = Subtype.val '' (L₁ : Set s.lower))
    (h₂ : j '' Λ₂ = Subtype.val '' (L₂ : Set s.lower)) {z : ℂ}
    (hz : (FurtherTheorems.IntegralFormSanity.filling inferInstance M Λ₁).IsGluedValue p A M.reverse
      (Λ₂ : Set M.toBordismB.carrier) z) :
    B' (PointStateSpace.mk p A (FurtherTheorems.IntegralFormSanity.filling inferInstance M Λ₁))
        (PointStateSpace.mk p A (FurtherTheorems.IntegralFormSanity.filling inferInstance M Λ₂)) =
      (eta p A)⁻¹ * B (BHMVSpace.ofLink s ℂ A L₁) (BHMVSpace.ofLink s ℂ A L₂) := by
  rw [FurtherTheorems.IntegralFormSanity.apply_mk_mk hB' (fun i => i.elim0) _ _ hz]
  congr 1
  obtain ⟨X, LX, k₁, k₂, ⟨hg, β, hβ, hw⟩, hL, hz⟩ : ∃ (X : ExtendedBordismB ExtendedSurface.empty
      ExtendedSurface.empty) (LX : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
      (k₁ k₂ : M.toBordismB.carrier → X.toBordismB.carrier), M.IsGluing M.reverse X k₁ k₂ ∧
        (LX : Set X.toBordismB.carrier) = k₁ '' Λ₁ ∪ k₂ '' Λ₂ ∧ IsExtendedValue p A X LX z := hz
  -- the weight of the double is zero
  have hw0 : X.weight = 0 := by
    have : FiniteDimensional ℝ (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
      AlgebraicTopology.singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
    obtain ⟨β₀, hβ₀, h₀⟩ := ExtendedSurface.empty.isLagrangian
    rw [hw]
    show M.weight + -M.weight - β.maslovIndexB
      (M.toBordismB.pushLagrangian ExtendedSurface.empty.lagrangian) S.lagrangian
        (M.toBordismB.pushLagrangian ExtendedSurface.empty.lagrangian) = 0
    rw [FieldTheoryResults.RTDefect.maslovIndexB_self_outer hβ.isAlt
      (isLagrangianB_pushLagrangian M.toBordismB hβ₀ hβ h₀) (S.isLagrangian.of_isCupPairing hβ)]
    ring
  -- the double as a closed manifold
  obtain ⟨N, ψ, hψ, hd⟩ := exists_isDouble_of_isGluing (H := M.toBordismB) (X := X.toBordismB) hg
  obtain ⟨x⟩ : Nonempty F := (compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero).2.1.toNonempty
  have hi (k : M.toBordismB.carrier → X.toBordismB.carrier) :
      ∃ i : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier, i ∘ j = ψ ∘ k :=
    ⟨Function.extend j (ψ ∘ k) fun _ => ψ (k (M.toBordismB.outEnd (e x))),
      funext fun w => hj.2.2.1.extend_apply _ _ w⟩
  obtain ⟨i₁, hi₁⟩ := hi k₁
  obtain ⟨i₂, hi₂⟩ := hi k₂
  have hN : IsHandlebodyDouble s N i₁ i₂ :=
    ⟨S.surface, e, M.toBordismB, j, hj, hi₁ ▸ ψ.contMDiff.comp hg.contMDiff_left,
      hi₂ ▸ ψ.contMDiff.comp hg.contMDiff_right, hi₁ ▸ hi₂ ▸ hd⟩
  have : ConnectedSpace N.carrier := DoubleSanity.connectedSpace hN
  have : ConnectedSpace X.toBordismB.carrier :=
    ψ.symm.surjective.connectedSpace ψ.symm.continuous
  obtain ⟨v, hv, rfl⟩ := (TQFTSanity.isExtendedValue_iff_of_connectedSpace X LX z).1 hz
  rw [hw0, zpow_zero, one_mul]
  have hη := hB.1
  let K : FramedLink (𝓡 3) N.carrier :=
    ⟨_, FramedLink.exists_bands_image_of_preserves ψ.contMDiff ψ.injective hψ LX⟩
  refine (hB.2 N i₁ i₂ hN L₁ L₂ K v ?_ ((isSurgeryValue_inv_eta_iff hη.1 hη.2.1 hη.2.2.1).2
    (hv.of_homeomorph ψ.toHomeomorph ψ.contMDiff hψ rfl))).symm
  show ψ '' LX = _
  rw [hL, ← h₁, ← h₂, ← Set.image_comp, ← Set.image_comp, hi₁, hi₂, Set.image_comp, Set.image_comp,
    Set.image_union]

/-! ### Level three -/

variable (s) in
/-- **Existence at level three.**  At a primitive sixth root of unity every splitting has a form by
gluing for both global dimensions `D = ±1`.  The norm of the handlebody is `D ^ (1 + b)` for the
first Betti number `b` of its double. -/
theorem exists_isGluingForm_three (hD : IsGlobalDimension 3 A D) :
    ∃ B, IsGluingForm s 3 A D B ∧ ∃ N i₁ i₂, IsHandlebodyDouble s N i₁ i₂ ∧ ∃ x : N.carrier,
      B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) =
        D ^ (1 + Module.finrank ℝ (Additive (FundamentalGroup N.carrier x) →+ ℝ)) := by
  have hA := sq_eq_sub_one hD.2.2.1
  have hL (L : FramedLink (𝓡 3) s.lower) : BHMVSpace.ofLink s ℂ A L = BHMVSpace.ofLink s ℂ A ∅ :=
    s.mk_mk_eq_of_sixth hA L
  obtain ⟨N, i₁, i₂, hN⟩ := DoubleSanity.exists_isHandlebodyDouble s
  let x := i₁ ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨B, -, -, hB, -⟩ := s.exists_form_of_line (s.eq_smul_of_sixth hA) (fun _ => 1)
    (fun L => by rw [s.skeinOperator_eq_one_of_sixth hA, one_smul]) (fun _ _ _ => map_one _)
    (D.re ^ (1 + Module.finrank ℝ (Additive (FundamentalGroup N.carrier x) →+ ℝ)))
  rw [Complex.ofReal_pow, Complex.conj_eq_iff_re.1 hD.conj_eq] at hB
  refine ⟨B, ⟨hD, fun N' i₁' i₂' hN' L₁ L₂ K z _ hz => ?_⟩, N, i₁, i₂, hN, x, hB⟩
  obtain ⟨φ, -⟩ := DoubleSanity.exists_homeomorph hN hN'
  let m : FundamentalGroup N.carrier x ≃* FundamentalGroup N'.carrier (φ x) :=
    MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective φ x)
  let e : (Additive (FundamentalGroup N.carrier x) →+ ℝ) ≃ₗ[ℝ]
      (Additive (FundamentalGroup N'.carrier (φ x)) →+ ℝ) :=
    { (MulEquiv.toAdditive m).addMonoidHomCongrLeft with map_smul' := fun _ _ => rfl }
  rw [hL L₁, hL L₂, hB, e.finrank_eq, (SurgeryValueSanity.eq_of_isSurgeryValue_three (φ x) hz).2]

variable (s) in
/-- For the positive global dimension `1` the form by gluing at level three is the form of
`WRT.IsBHMVHermitianForm`, for every splitting. -/
theorem exists_isBHMVHermitianForm_three [T2Space F] (hA : IsPrimitiveRoot A (2 * 3)) :
    ∃ B, IsGluingForm s 3 A 1 B ∧ IsBHMVHermitianForm s 3 A B := by
  obtain ⟨B, hB, -, h1⟩ := SkeinHermitianFormSanity.exists_form_level_three s hA
  have hL (L : FramedLink (𝓡 3) s.lower) : BHMVSpace.ofLink s ℂ A L = BHMVSpace.ofLink s ℂ A ∅ :=
    s.mk_mk_eq_of_sixth (sq_eq_sub_one hA) L
  refine ⟨B, ⟨(isGlobalDimension_three_iff hA).2 (Or.inl rfl), ?_⟩, hB⟩
  rintro N i₁ i₂ - L₁ L₂ K z - ⟨-, P, o, f, c, -, rfl⟩
  rw [hL L₁, hL L₂, h1, surgeryNumber_three hA]

end General

/-! ### The sphere -/

section Sphere

variable {v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {s : HeegaardSplitting (Manifold.sphereOrientation 2) 0} (hl : s.lower = Hemisphere.lower v)
  (hu : s.upper = Hemisphere.upper v) {p : ℕ} {A : ℂˣ} {D : ℂ}
  {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
include hl hu

/-- **The ball with a link.**  On the space of the equator of the 3-sphere the form pairs the ball
with a framed link `L` and the empty ball to the invariant of the 3-sphere with `L`, and in the
other order to its complex conjugate. -/
theorem apply_hemisphere (hB : IsGluingForm s p A D B) {L : FramedLink (𝓡 3) s.lower}
    {K : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = Subtype.val '' (L : Set s.lower))
    {z : ℂ} (hz : IsSurgeryValue p A D _ s.orientation K z) :
    B (BHMVSpace.ofLink s ℂ A L) (BHMVSpace.ofLink s ℂ A ∅) = z ∧
      B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A L) = starRingEnd ℂ z := by
  obtain ⟨S, e, H, j, hj, -⟩ := FurtherNotions.MappingCylinder.exists_isFirstHandlebody s
  have hN : IsHandlebodyDouble s
      { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := s.orientation } id
      (equatorReflection v) :=
    ⟨_, e, H, j, hj, hj.2.1, (contMDiff_equatorReflection v).comp hj.2.1,
      isDouble_hemisphere hl hu hj⟩
  exact apply_and_swap hB hN (by simp [hK]) hz

/-- **The ball** has the norm `1 / D`, the value of the 3-sphere. -/
theorem norm_hemisphere (hB : IsGluingForm s p A D B) :
    B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) = D⁻¹ :=
  (apply_hemisphere hl hu hB (K := ∅) (by simp) (isSurgeryValue_sphere hB.1 _)).1

/-- **Non-examples**: no other multiple of the form is a form by gluing, in particular neither zero
nor the negative, nor the multiple by `D`, unless `D = 1`. -/
theorem eq_one_of_smul (hB : IsGluingForm s p A D B) {c : ℂ} (hc : IsGluingForm s p A D (c • B)) :
    c = 1 := by
  have h := norm_hemisphere hl hu hc
  rw [LinearMap.smul_apply, LinearMap.smul_apply, norm_hemisphere hl hu hB, smul_eq_mul] at h
  exact mul_right_cancel₀ (inv_ne_zero hB.1.ne_zero) (h.trans (one_mul _).symm)

/-- **The two forms on the sphere.**  For the positive global dimension the form by gluing on the
space of the equator is the form of `WRT.IsBHMVHermitianForm`. -/
theorem eq_of_isBHMVHermitianForm
    (hD : D = ((√p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ : ℝ) : ℂ)) (hB : IsGluingForm s p A D B)
    {B' : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (hB' : IsBHMVHermitianForm s p A B') : B = B' := by
  have hspan (w : BHMVSpace s ℂ A) : ∃ a : ℂ, w = a • BHMVSpace.ofLink s ℂ A ∅ := by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s ℂ A) w
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1
      (Hemisphere.span_mk_empty (R := ℂ) v hl s.lowerOrientation A ▸ Submodule.mem_top :
        u ∈ Submodule.span ℂ {SkeinModule.mk s.lowerOrientation ℂ A ∅})
    exact ⟨a, map_smul _ a _⟩
  obtain ⟨ζ, hζe, hζ, -⟩ := s.exists_sphereValue ℂ A
  have h := hB'.apply_skeinOperator
    (SkeinHermitianFormSanity.isMeridianSystem_sphere s fun i => i.elim0) hζ hB'.conj_parameter 1
    (BHMVSpace.ofLink s ℂ A ∅)
  rw [s.skeinOperator_one, Module.End.one_apply, QuantumRep.mirrorConj_one, mul_one,
    show kirbyColouredSystem (Manifold.sphereOrientation 2) p A (fun i : Fin 0 => i.elim0) = 1
      from rfl, s.skeinOperator_one, Module.End.one_apply, hζe, mul_one, zero_add, pow_one, ← hD,
    ← norm_hemisphere hl hu hB] at h
  refine LinearMap.ext₂ fun x y => ?_
  obtain ⟨a, rfl⟩ := hspan x
  obtain ⟨b, rfl⟩ := hspan y
  simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, h]

omit hl hu in
/-- **The sphere at level three**: the equator has a form by gluing for `D = 1` and for `D = -1`,
and in it the ball has the norm `1 / D`. -/
theorem exists_isGluingForm_hemisphere (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hD : IsGlobalDimension 3 A D) :
    ∃ (s : HeegaardSplitting (Manifold.sphereOrientation 2) 0)
      (B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ),
      s.lower = Hemisphere.lower v ∧ s.upper = Hemisphere.upper v ∧ IsGluingForm s 3 A D B ∧
        B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) = D⁻¹ := by
  obtain ⟨oN, hoN⟩ := Hemisphere.exists_preserves_bicollar (Manifold.sphereOrientation 2) v
  obtain ⟨B, hB, -⟩ := exists_isGluingForm_three
    (HeegaardSplittingSanity.hemisphereSplitting v oN hoN) hD
  exact ⟨_, B, rfl, rfl, hB, norm_hemisphere rfl rfl hB⟩

end Sphere

/-! ### The torus -/

section Torus

/-- **The solid torus** bounded by the Clifford torus has the norm `1`, the value of `S² × S¹`. -/
theorem norm_clifford {s : HeegaardSplitting Surface.torusOrientation 1}
    (hl : s.lower = Clifford.lower) (hu : s.upper = Clifford.upper) {p : ℕ} {A : ℂˣ} {D : ℂ}
    {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (hB : IsGluingForm s p A D B) :
    B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) = 1 := by
  obtain ⟨S, e, H, j, hj, -⟩ := FurtherNotions.MappingCylinder.exists_isFirstHandlebody s
  obtain ⟨N, hN, i₁, i₂, h⟩ := exists_isDouble_clifford hl hu hj
  obtain ⟨ψ⟩ : Nonempty (N.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
    rcases hN with rfl | rfl <;> exact ⟨SphereCircle.prod⟩
  let φ := (Diffeomorph.prodComm (𝓡 1) (𝓡 2) Circle
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).trans ψ.symm
  exact hB.2 N i₁ i₂ ⟨_, e, H, j, hj, h⟩ ∅ ∅ ∅ 1 (by simp) (IsSurgeryValue.of_homeomorph
    (SurgeryValueSanity.isSurgeryValue_circle_prod_sphere hB.1 _) φ.toHomeomorph φ.contMDiff
    (N.orientation.preserves_comap φ (φ.contMDiff.of_le (by simp)) fun q =>
      (φ.isLocalDiffeomorph q).bijective_mfderiv (by simp)) (by simp))

end Torus

end

end ComparisonTheorems.SkeinHermitianForm.GluingFormSanity
