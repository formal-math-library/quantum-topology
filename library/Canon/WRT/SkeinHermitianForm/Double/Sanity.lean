/-
Tests and examples for doubles of handlebodies.
-/
import Canon.Bordism.SphereTimesCircle.Sanity
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.CliffordDouble
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.HemisphereDouble
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.ProductBoundary
import Canon.Manifold.Double.Sanity
import Canon.WRT.HeegaardSplitting.Sanity
import Canon.WRT.QuantumRepresentation.MappingCylinder.Sanity
import Canon.WRT.SkeinHermitianForm.Double

/-!
# Tests for `ComparisonTheorems.SkeinHermitianForm.IsHandlebodyDouble`

* Every splitting has a double.  It is unique up to a homeomorphism that respects the two copies,
  and the condition can be read on any closed handlebody of the splitting.
* The two copies cover the double and meet exactly along the Heegaard surface; the double is
  connected, and it is the boundary of the product of the handlebody and an interval.  On the open
  handlebody the inclusions are local diffeomorphisms; the first preserves the orientation of the
  sphere and the second reverses it.  Off the closed handlebody their values do not matter.
  Exchanging the two copies reverses the orientation of the double.
* Examples: the 3-sphere is the double of each of its hemispheres, the second copy being the mirror
  image of the first; the double of a solid torus is `S² × S¹`.
* What is no double: the same copy twice, the two copies in the wrong order, the opposite
  orientation, and the 3-sphere for a solid torus.
-/

namespace ComparisonTheorems.SkeinHermitianForm.DoubleSanity

open scoped Manifold ContDiff
open BordismB Function Metric Set WRT

noncomputable section

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)

/-- **Every splitting has a double.** -/
theorem exists_isHandlebodyDouble : ∃ N i₁ i₂, IsHandlebodyDouble s N i₁ i₂ := by
  obtain ⟨S, e, H, j, hj, -⟩ := FurtherNotions.MappingCylinder.exists_isFirstHandlebody s
  obtain ⟨N, i₁, i₂, h⟩ := exists_isDouble_comp hj
  exact ⟨N, i₁, i₂, _, e, H, j, hj, h⟩

variable {s} {N N' : BordismB.ClosedOrientedManifold 3}
  {i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}
  {i₁' i₂' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N'.carrier}

/-- **The closed handlebody does not matter**: the condition can be read on any of them. -/
theorem isHandlebodyDouble_iff {S : BordismB.ClosedOrientedManifold 2}
    {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.carrier} {H : BordismB (.empty 2) S}
    {j : H.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hj : FurtherNotions.IsFirstHandlebody s e H j) :
    IsHandlebodyDouble s N i₁ i₂ ↔
      ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ (i₁ ∘ j) ∧ ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ (i₂ ∘ j) ∧
        Manifold.IsDouble H.orientation N.orientation (i₁ ∘ j) (i₂ ∘ j) := by
  refine ⟨?_, fun h => ⟨S, e, H, j, hj, h⟩⟩
  rintro ⟨S', e', H', j', hj', h₁, h₂, ⟨⟨hc₁, hc₂, hu, he⟩, ho₁, ho₂⟩⟩
  obtain ⟨θ, hθo, hθj, -⟩ :=
    FurtherNotions.MappingCylinderSanity.exists_diffeomorph_of_isFirstHandlebody hj hj'
  have hi (i : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier) : i ∘ j = (i ∘ j') ∘ θ :=
    funext fun w => congrArg i (hθj w).symm
  rw [hi i₁, hi i₂]
  refine ⟨h₁.comp θ.contMDiff, h₂.comp θ.contMDiff, ⟨hc₁.comp θ.toHomeomorph.isClosedEmbedding,
    hc₂.comp θ.toHomeomorph.isClosedEmbedding, ?_, fun x y => ?_⟩, fun x => ?_, fun x => ?_⟩
  · rw [← hu]
    exact congrArg₂ _ (θ.surjective.range_comp _) (θ.surjective.range_comp _)
  · refine (he (θ x) (θ y)).trans (and_congr θ.injective.eq_iff ?_)
    rw [mem_boundary_iff hj, mem_boundary_iff hj', hθj]
  · exact (ho₁ _).comp (hθo x) (h₁.mdifferentiable (by simp) _) (θ.mdifferentiable (by simp) _)
  · exact (ho₂ _).comp (hθo x) (h₂.mdifferentiable (by simp) _) (θ.mdifferentiable (by simp) _)

/-- **Two copies of the closed handlebody**: they cover the double and meet exactly along the
Heegaard surface. -/
theorem points (h : IsHandlebodyDouble s N i₁ i₂) :
    InjOn i₁ (s.upper : Set _)ᶜ ∧ InjOn i₂ (s.upper : Set _)ᶜ ∧
      i₁ '' (s.upper : Set _)ᶜ ∪ i₂ '' (s.upper : Set _)ᶜ = univ ∧
      ∀ x ∉ s.upper, ∀ y ∉ s.upper, i₁ x = i₂ y ↔ x = y ∧ x ∉ s.lower := by
  obtain ⟨S, e, H, j, hj, -, -, ⟨⟨hc₁, hc₂, hu, he⟩, -⟩⟩ := h
  have hr : range j = (s.upper : Set _)ᶜ := hj.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hr]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    exact congrArg j (hc₁.injective h)
  · rw [← hr]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    exact congrArg j (hc₂.injective h)
  · rw [← hr, ← range_comp, ← range_comp, hu]
  · intro x hx y hy
    obtain ⟨x, rfl⟩ := hr.ge hx
    obtain ⟨y, rfl⟩ := hr.ge hy
    exact (he x y).trans (and_congr hj.2.2.1.eq_iff.symm (mem_boundary_iff hj x))

/-- **The double is unique.** -/
theorem exists_homeomorph (h : IsHandlebodyDouble s N i₁ i₂)
    (h' : IsHandlebodyDouble s N' i₁' i₂') :
    ∃ φ : N.carrier ≃ₜ N'.carrier, ∀ x ∉ s.upper, φ (i₁ x) = i₁' x ∧ φ (i₂ x) = i₂' x := by
  obtain ⟨S, e, H, j, hj, h₁, h₂, h⟩ := h
  obtain ⟨-, -, h'⟩ := (isHandlebodyDouble_iff hj).1 h'
  obtain ⟨φ, hφ₁, hφ₂⟩ := Manifold.IsDoubleSanity.isDouble_unique h h'
  refine ⟨φ, fun x hx => ?_⟩
  obtain ⟨w, rfl⟩ := hj.2.2.2.2.1.ge hx
  exact ⟨congrFun hφ₁ w, congrFun hφ₂ w⟩

/-- Exchanging the two copies reverses the orientation of the double. -/
theorem swap (h : IsHandlebodyDouble s N i₁ i₂) :
    IsHandlebodyDouble s N.reverse i₂ i₁ ∧ ¬ IsHandlebodyDouble s N i₂ i₁ := by
  obtain ⟨S, e, H, j, hj, h₁, h₂, h⟩ := h
  refine ⟨⟨S, e, H, j, hj, h₂, h₁, Manifold.IsDoubleSanity.isDouble_swap_neg h⟩, fun h' => ?_⟩
  obtain ⟨x⟩ : Nonempty F := (compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero).2.1.toNonempty
  have : Nonempty H.carrier := ⟨H.outEnd (e x)⟩
  exact Manifold.IsDoubleSanity.not_isDouble_swap h ((isHandlebodyDouble_iff hj).1 h').2.2

/-- **The copies of the open handlebody**: on it the two inclusions are local diffeomorphisms; the
first preserves the orientation of the sphere and the second reverses it. -/
theorem preservesAt (h : IsHandlebodyDouble s N i₁ i₂)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ s.lower) :
    (IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i₁ x ∧ s.orientation.PreservesAt N.orientation i₁ x) ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i₂ x ∧
        s.orientation.PreservesAt (-N.orientation) i₂ x := by
  obtain ⟨S, e, H, j, hj, h₁, h₂, -, ho₁, ho₂⟩ := h
  exact ⟨isLocalDiffeomorphAt_of_mem_lower hj h₁ ho₁ hx,
    isLocalDiffeomorphAt_of_mem_lower hj h₂ ho₂ hx⟩

/-- The values of the inclusions off the closed handlebody do not matter. -/
theorem congr (h : IsHandlebodyDouble s N i₁ i₂)
    {k₁ k₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}
    (h₁ : EqOn i₁ k₁ (s.upper : Set _)ᶜ) (h₂ : EqOn i₂ k₂ (s.upper : Set _)ᶜ) :
    IsHandlebodyDouble s N k₁ k₂ := by
  obtain ⟨S, e, H, j, hj, h⟩ := h
  have hr (w : H.carrier) : j w ∈ (s.upper : Set _)ᶜ := hj.2.2.2.2.1.le (mem_range_self w)
  have e₁ : i₁ ∘ j = k₁ ∘ j := funext fun w => h₁ (hr w)
  have e₂ : i₂ ∘ j = k₂ ∘ j := funext fun w => h₂ (hr w)
  exact ⟨S, e, H, j, hj, e₁ ▸ e₂ ▸ h⟩

/-- The double is connected. -/
theorem connectedSpace (h : IsHandlebodyDouble s N i₁ i₂) : ConnectedSpace N.carrier := by
  obtain ⟨S, e, H, j, hj, -, -, h, -⟩ := h
  have : ConnectedSpace (Manifold3.handlebody g) :=
    isConnected_iff_connectedSpace.1 (Manifold3.isConnected_handlebody g)
  have : ConnectedSpace H.carrier := connectedSpace_of_range H hj.2.1.continuous hj.2.2.1 (by
    rw [hj.2.2.2.2.1, ← s.range_fstEmbedding]
    exact isConnected_range s.isEmbedding_fstEmbedding.continuous)
  obtain ⟨x⟩ : Nonempty F := (compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero).2.1.toNonempty
  refine Manifold.IsDoubleSanity.isGluedDouble_connectedSpace h (x := H.outEnd (e x))
    ((mem_boundary_iff hj _).2 ?_)
  rw [hj.2.2.2.2.2]
  exact fun h => ((HeegaardSplittingSanity.bicollar_mem_iff s x 0).1.1 h).false

/-- **The double bounds a thickened handlebody**: it is the boundary of the product of the closed
handlebody and an interval. -/
theorem nonempty_homeomorph_frontier_prod (h : IsHandlebodyDouble s N i₁ i₂) :
    Nonempty (N.carrier ≃ₜ frontier
      ((s.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨S, e, H, j, hj, -, -, h, -⟩ := h
  have := (compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph s.injective
    s.image_zero).1
  have hr : range j = (s.upper : Set _)ᶜ := hj.2.2.2.2.1
  have hf : frontier (range j) = s.bicollar '' (univ ×ˢ {0}) := by
    rw [(isCompact_range hj.2.1.continuous).isClosed.frontier_eq, hr, s.image_zero,
      (HeegaardSplittingSanity.interior_compl s).1, compl_union, inter_comm]
    rfl
  obtain ⟨k₀, k₁, h₀, h₁, hu, he⟩ := exists_isClosedEmbedding_frontier_prod
    (s.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective s.injective)
    hj.2.1.continuous hj.2.2.1 (fun p t => by
      rw [hr, mem_compl_iff, SetLike.mem_coe, (HeegaardSplittingSanity.bicollar_mem_iff s p t).2.1,
        not_lt]) hf
  rw [← hr]
  obtain ⟨φ, -⟩ := Manifold.IsDoubleSanity.isGluedDouble_unique h ⟨h₀, h₁, hu, fun x y =>
    (he x y).trans (and_congr_right fun _ => by
      rw [hf, s.image_zero, mem_boundary_iff hj, compl_union]
      exact and_iff_left (hr.le (mem_range_self x)))⟩
  exact ⟨φ⟩

/-- The same copy twice is no double. -/
theorem not_isHandlebodyDouble_self (i : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier) :
    ¬ IsHandlebodyDouble s N i i := by
  intro h
  obtain ⟨x⟩ : Nonempty F := (compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero).2.1.toNonempty
  have hx := s.mem_lower x (-1) (by norm_num)
  have hx' := s.isSplittingCollar.disjoint.notMem_of_mem_left hx
  exact (((points h).2.2.2 _ hx' _ hx').1 rfl).2 hx

/-- The opposite orientation does not fit the inclusions. -/
theorem not_isHandlebodyDouble_reverse (h : IsHandlebodyDouble s N i₁ i₂) :
    ¬ IsHandlebodyDouble s N.reverse i₁ i₂ :=
  (swap (swap h).1).2

end General

section Examples

/-- **The double of a ball is the 3-sphere**: the 3-sphere is the double of one of its hemispheres,
the first copy being the hemisphere itself and the second its mirror image in the equator. -/
theorem isHandlebodyDouble_hemisphere (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (oN : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hoN : (Skein.thickenedOrientation (Manifold.sphereOrientation 2)).Preserves oN
      (Hemisphere.bicollar v)) :
    IsHandlebodyDouble (HeegaardSplittingSanity.hemisphereSplitting v oN hoN)
      { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := oN } id
      (equatorReflection v) := by
  obtain ⟨S, e, H, j, hj, -⟩ := FurtherNotions.MappingCylinder.exists_isFirstHandlebody
    (HeegaardSplittingSanity.hemisphereSplitting v oN hoN)
  exact ⟨_, e, _, j, hj, hj.2.1, (contMDiff_equatorReflection v).comp hj.2.1,
    isDouble_hemisphere rfl rfl hj⟩

variable {oN : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {hoN : (Skein.thickenedOrientation Surface.torusOrientation).Preserves oN Clifford.bicollar}

/-- **The double of a solid torus is `S² × S¹`**: this is the case of the Clifford splitting. -/
theorem exists_isHandlebodyDouble_clifford :
    ∃ N i₁ i₂, N.IsSphereTimesCircle ∧
      IsHandlebodyDouble (HeegaardSplittingSanity.cliffordSplitting oN hoN) N i₁ i₂ := by
  obtain ⟨S, e, H, j, hj, -⟩ := FurtherNotions.MappingCylinder.exists_isFirstHandlebody
    (HeegaardSplittingSanity.cliffordSplitting oN hoN)
  obtain ⟨N, hN, i₁, i₂, h⟩ := exists_isDouble_clifford rfl rfl hj
  have h0 : SphereCircle.manifold.IsSphereTimesCircle :=
    ⟨SphereCircle.prod, SphereCircle.preserves_prod⟩
  refine ⟨N, i₁, i₂, ?_, _, e, _, j, hj, h⟩
  rcases hN with rfl | rfl
  exacts [h0, SphereTimesCircleSanity.isSphereTimesCircle_reverse h0]

/-- The 3-sphere is no double of a solid torus. -/
theorem not_isHandlebodyDouble_clifford_sphere
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsHandlebodyDouble (HeegaardSplittingSanity.cliffordSplitting oN hoN)
      { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := o } i₁ i₂ := by
  intro h
  obtain ⟨N, k₁, k₂, ⟨ψ, -⟩, h'⟩ := exists_isHandlebodyDouble_clifford (oN := oN) (hoN := hoN)
  obtain ⟨φ, -⟩ := exists_homeomorph h h'
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact Manifold3.not_simplyConnectedSpace_prod_circle (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (φ.trans ψ.toHomeomorph).symm.toHomotopyEquiv.simplyConnectedSpace

end Examples

end

end ComparisonTheorems.SkeinHermitianForm.DoubleSanity
