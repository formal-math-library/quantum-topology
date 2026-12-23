import Canon.Lemmas.Links2.Manifold.PuncturedTube
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Prod
import Canon.Published2.FibreSum

/-!
# Tests of fibre sums

The fibre sum along a point is the connected sum, and along the empty manifold it is the disjoint
union. The notion is symmetric, the sum along given tubes is unique, and a fibre sum of compact
manifolds is compact, so Euclidean space is none. The two tubes induce opposite orientations: the
sum of Euclidean space and of its mirror image along a point is Euclidean space without the origin.
The fibre sum of a manifold with the product of `K` and a sphere is the manifold itself: for framed
knots in 3-manifolds, `S¹ × S²` is the neutral element.
-/

namespace Published2.FibreSumTests

open FibreSum Links.PuncturedTube Manifold Metric Module Set
open scoped Manifold ContDiff Topology

variable {E₁ H₁ E₂ H₂ E₃ H₃ E H F M N P K : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace H₁ M] [IsManifold I₁ ∞ M]
  [TopologicalSpace N] [ChartedSpace H₂ N] [IsManifold I₂ ∞ N]
  [TopologicalSpace P] [ChartedSpace H₃ P] [IsManifold I₃ ∞ P]
  [TopologicalSpace K] [ChartedSpace H K]
  {oM : Manifold.Orientation I₁ M} {oN : Manifold.Orientation I₂ N} {oP : Manifold.Orientation I₃ P}
  {ν₁ : K × F → M} {ν₂ : K × F → N}

/-- The fibre sum is symmetric in its two summands. -/
theorem isFibreSum_symm (h : IsFibreSum J oM oN ν₁ ν₂ oP) : IsFibreSum J oN oM ν₂ ν₁ oP := by
  obtain ⟨h1, h2, h3, h4, j₁, j₂, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have h13' : ∀ (k : K) (y : F), y ≠ 0 →
      j₂ (ν₂ (k, y)) = j₁ (ν₁ (k, EuclideanGeometry.inversion 0 1 y)) := fun k y hy => by
    rw [h13 k _ (inversion_ne_zero hy), EuclideanGeometry.inversion_inversion _ one_ne_zero]
  refine ⟨h3, h4, h1, h2, j₂, j₁, h7, h8, h5, h6, h10, h9, by rw [union_comm, h11], ?_, h13'⟩
  rw [inter_comm, h12]
  ext p
  constructor
  · rintro ⟨_, ⟨⟨k, x⟩, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨(k, EuclideanGeometry.inversion 0 1 x), inversion_ne_zero hx, rfl⟩,
      (h13 k x hx).symm⟩
  · rintro ⟨_, ⟨⟨k, y⟩, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨(k, EuclideanGeometry.inversion 0 1 y), inversion_ne_zero hy, rfl⟩,
      (h13' k y hy).symm⟩

omit [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace K] in
/-- Every point of the first piece lies in the exterior of one of the two tubes of radius one. -/
theorem mem_union_image_exterior {j₁ : M → P} {j₂ : N → P} (h4 : Function.Injective ν₂)
    (h13 : ∀ (k : K) (x : F), x ≠ 0 →
      j₁ (ν₁ (k, x)) = j₂ (ν₂ (k, EuclideanGeometry.inversion 0 1 x)))
    {m : M} (hm : m ∉ ν₁ '' {p | p.2 = 0}) :
    j₁ m ∈ j₁ '' (ν₁ '' univ ×ˢ ball 0 1)ᶜ ∪ j₂ '' (ν₂ '' univ ×ˢ ball 0 1)ᶜ := by
  by_cases hmb : m ∈ ν₁ '' univ ×ˢ ball 0 1
  · obtain ⟨⟨k, x⟩, ⟨-, hx⟩, rfl⟩ := hmb
    have hx0 : x ≠ 0 := fun h0 => hm ⟨(k, x), h0, rfl⟩
    refine Or.inr ⟨ν₂ (k, EuclideanGeometry.inversion 0 1 x), ?_, (h13 k x hx0).symm⟩
    rintro ⟨⟨k', y⟩, ⟨-, hy⟩, hyx⟩
    obtain rfl : y = EuclideanGeometry.inversion 0 1 x := congrArg Prod.snd (h4 hyx)
    rw [mem_ball, EuclideanGeometry.dist_inversion_center] at hy
    rw [mem_ball] at hx
    have hpos : 0 < dist x 0 := dist_pos.2 hx0
    rw [one_pow, div_lt_one hpos] at hy
    exact lt_asymm hx hy
  · exact Or.inl ⟨m, hmb, rfl⟩

/-- A fibre sum of two compact manifolds is compact. -/
theorem compactSpace_of_isFibreSum [CompactSpace M] [CompactSpace N]
    (h : IsFibreSum J oM oN ν₁ ν₂ oP) : CompactSpace P := by
  have h' := isFibreSum_symm h
  obtain ⟨h1, h2, h3, h4, j₁, j₂, h5, -, h7, -, -, -, h11, -, h13⟩ := h
  have h13' : ∀ (k : K) (y : F), y ≠ 0 →
      j₂ (ν₂ (k, y)) = j₁ (ν₁ (k, EuclideanGeometry.inversion 0 1 y)) := fun k y hy => by
    rw [h13 k _ (inversion_ne_zero hy), EuclideanGeometry.inversion_inversion _ one_ne_zero]
  have hsub₁ : (ν₁ '' univ ×ˢ ball 0 1)ᶜ ⊆ (ν₁ '' {p | p.2 = 0})ᶜ :=
    compl_subset_compl.2 (image_mono fun p hp => ⟨trivial, by
      rw [show p.2 = 0 from hp]; exact mem_ball_self one_pos⟩)
  have hsub₂ : (ν₂ '' univ ×ˢ ball 0 1)ᶜ ⊆ (ν₂ '' {p | p.2 = 0})ᶜ :=
    compl_subset_compl.2 (image_mono fun p hp => ⟨trivial, by
      rw [show p.2 = 0 from hp]; exact mem_ball_self one_pos⟩)
  have hA : IsCompact (j₁ '' (ν₁ '' univ ×ˢ ball 0 1)ᶜ) :=
    (h1.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl.isCompact.image_of_continuousOn
      (h5.contMDiffOn.continuousOn.mono hsub₁)
  have hB : IsCompact (j₂ '' (ν₂ '' univ ×ˢ ball 0 1)ᶜ) :=
    (h3.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl.isCompact.image_of_continuousOn
      (h7.contMDiffOn.continuousOn.mono hsub₂)
  refine ⟨(hA.union hB).of_isClosed_subset isClosed_univ ?_⟩
  rw [← h11]
  rintro p (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
  · exact mem_union_image_exterior h4 h13 hm
  · exact (mem_union_image_exterior h2 h13' hm).symm

/-- Euclidean 3-space is not a fibre sum of compact manifolds. -/
theorem not_isFibreSum_euclidean [CompactSpace M] [CompactSpace N]
    (oE : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsFibreSum J oM oN ν₁ ν₂ oE := fun h => by
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  have := compactSpace_of_isFibreSum h
  exact (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin 3))).noncompact_univ
    isCompact_univ

/-- In complex coordinates on the fibres, with both tubes preserving orientation, the punctured
tubes are glued by `z ↦ 1 / z`: longitudes are kept and meridians are reversed. -/
theorem exists_eq_inv_of_isFibreSum {ν₁ : K × ℂ → M} {ν₂ : K × ℂ → N}
    (h : IsFibreSum J oM oN ν₁ (fun p => ν₂ (p.1, starRingEnd ℂ p.2)) oP) :
    ∃ (j₁ : M → P) (j₂ : N → P),
      (∀ x ∉ ν₁ '' {p | p.2 = 0}, IsLocalDiffeomorphAt I₁ I₃ ∞ j₁ x ∧ oM.PreservesAt oP j₁ x) ∧
      (∀ y ∉ ν₂ '' {p | p.2 = 0}, IsLocalDiffeomorphAt I₂ I₃ ∞ j₂ y ∧ oN.PreservesAt oP j₂ y) ∧
      ∀ (k : K) (z : ℂ), z ≠ 0 → j₁ (ν₁ (k, z)) = j₂ (ν₂ (k, z⁻¹)) := by
  obtain ⟨-, -, -, -, j₁, j₂, h5, -, h7, -, h9, h10, -, -, h⟩ := h
  have hcore : (fun p : K × ℂ => ν₂ (p.1, starRingEnd ℂ p.2)) '' {p | p.2 = 0} =
      ν₂ '' {p | p.2 = 0} := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, starRingEnd ℂ p.2), (map_eq_zero _).2 hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, congrArg ν₂ (Prod.ext rfl (by simp [show p.2 = 0 from hp]))⟩
  rw [hcore] at h7 h10
  refine ⟨j₁, j₂, fun x hx => ⟨h5 ⟨x, hx⟩, h9 x hx⟩, fun y hy => ⟨h7 ⟨y, hy⟩, h10 y hy⟩,
    fun k z hz => (h k z hz).trans ?_⟩
  change j₂ (ν₂ (k, starRingEnd ℂ (EuclideanGeometry.inversion 0 1 z))) = _
  rw [inversion_zero_one, Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.real_smul, map_mul,
    Complex.conj_ofReal, mul_comm]

/-! ### The orientations of the tubes -/

/-- The two tubes of a fibre sum induce opposite orientations on `K × F`. -/
theorem not_isFibreSum_of_preserves [IsManifold J ∞ K] [Nonempty K] [Nontrivial F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {oK : Manifold.Orientation J K}
    {oF : _root_.Orientation ℝ F (Fin (finrank ℝ F))}
    (h₁ : (oK.prod (Orientation.ofModel 𝓘(ℝ, F) oF)).Preserves oM ν₁)
    (h₂ : (oK.prod (Orientation.ofModel 𝓘(ℝ, F) oF)).Preserves oN ν₂) :
    ¬ IsFibreSum J oM oN ν₁ ν₂ oP := by
  rintro ⟨h1, h2, h3, h4, j₁, j₂, h5, -, h7, -, h9, h10, -, -, h13⟩
  obtain ⟨k⟩ := ‹Nonempty K›
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  have hn₁ : ν₁ (k, x) ∉ ν₁ '' {p | p.2 = 0} := fun ⟨q, hq, hqx⟩ =>
    hx ((congrArg Prod.snd (h2 hqx)).symm.trans hq)
  have hn₂ : ν₂ (k, EuclideanGeometry.inversion 0 1 x) ∉ ν₂ '' {p | p.2 = 0} :=
    fun ⟨q, hq, hqx⟩ => inversion_ne_zero hx ((congrArg Prod.snd (h4 hqx)).symm.trans hq)
  have hd₂ : MDifferentiableAt I₂ I₃ j₂ (ν₂ (k, EuclideanGeometry.inversion 0 1 x)) :=
    (h7 ⟨_, hn₂⟩).mdifferentiableAt (by simp)
  have hf : (oK.prod (Orientation.ofModel 𝓘(ℝ, F) oF)).PreservesAt oP (j₁ ∘ ν₁) (k, x) :=
    Orientation.PreservesAt.comp (h9 _ hn₁) (h₁ _) ((h5 ⟨_, hn₁⟩).mdifferentiableAt (by simp))
      ((h1 _).mdifferentiableAt (by simp))
  have hg : (oK.prod (Orientation.ofModel 𝓘(ℝ, F) oF)).PreservesAt oP (j₂ ∘ ν₂)
      (k, EuclideanGeometry.inversion 0 1 x) :=
    Orientation.PreservesAt.comp (h10 _ hn₂) (h₂ _) hd₂ ((h3 _).mdifferentiableAt (by simp))
  have hgi := Orientation.PreservesAt.comp (x := (k, x)) hg.neg
    (preservesAt_neg_prodMap_inversion oK oF hx)
    (hd₂.comp _ ((h3 _).mdifferentiableAt (by simp)))
    (mdifferentiableAt_id.prodMap (mdifferentiableAt_inversion hx))
  refine hf.not_neg (hgi.congr_of_eventuallyEq ?_)
  filter_upwards [(isOpen_compl_singleton.preimage continuous_snd).mem_nhds
    (show (k, x).2 ∈ ({0}ᶜ : Set F) from hx)] with q hq
  exact (h13 q.1 q.2 hq).symm

/-! ### Sums along the empty manifold -/

/-- The fibre sum along the empty manifold is the disjoint union, so it is not connected. -/
theorem not_isFibreSum_of_isEmpty [IsEmpty K] [Nonempty M] [Nonempty N] [PreconnectedSpace P] :
    ¬ IsFibreSum J oM oN ν₁ ν₂ oP := by
  rintro ⟨-, -, -, -, j₁, j₂, h5, -, h7, -, -, -, h11, h12, -⟩
  simp only [image_eq_empty.2 (eq_empty_of_isEmpty _), compl_empty, image_univ] at h5 h7 h11 h12
  have ho₁ : IsOpen (range j₁) :=
    (IsLocalDiffeomorph.isOpenMap fun x => h5 ⟨x, mem_univ x⟩).isOpen_range
  have ho₂ : IsOpen (range j₂) :=
    (IsLocalDiffeomorph.isOpenMap fun x => h7 ⟨x, mem_univ x⟩).isOpen_range
  obtain ⟨p, -, hp⟩ := isPreconnected_univ _ _ ho₁ ho₂ h11.ge
    ((range_nonempty j₁).mono fun _ h => ⟨mem_univ _, h⟩)
    ((range_nonempty j₂).mono fun _ h => ⟨mem_univ _, h⟩)
  exact notMem_empty p (h12 ▸ hp)

/-- Euclidean space is not the disjoint union of two copies of itself. -/
theorem not_isFibreSum_euclidean_of_isEmpty {K : Type} [TopologicalSpace K]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) K] [IsEmpty K] (n : ℕ)
    (ν : K × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ¬ IsFibreSum (𝓡 0) (Orientation.euclidean n) (Orientation.euclidean n) ν ν
      (Orientation.euclidean n) :=
  not_isFibreSum_of_isEmpty

/-! ### Uniqueness -/

omit [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace K] in
/-- Points of the two pieces with the same image in one fibre sum have the same image in another. -/
theorem eq_of_eq_of_isFibreSum {j₁ : M → P} {j₂ : N → P} {P' : Type*} {i₁ : M → P'}
    {i₂ : N → P'} (h6 : InjOn j₁ (ν₁ '' {p | p.2 = 0})ᶜ) (h8 : InjOn j₂ (ν₂ '' {p | p.2 = 0})ᶜ)
    (h2 : Function.Injective ν₁) (h4 : Function.Injective ν₂)
    (h12 : j₁ '' (ν₁ '' {p | p.2 = 0})ᶜ ∩ j₂ '' (ν₂ '' {p | p.2 = 0})ᶜ =
      j₁ '' (ν₁ '' {p | p.2 ≠ 0}))
    (h13 : ∀ (k : K) (x : F), x ≠ 0 →
      j₁ (ν₁ (k, x)) = j₂ (ν₂ (k, EuclideanGeometry.inversion 0 1 x)))
    (i13 : ∀ (k : K) (x : F), x ≠ 0 →
      i₁ (ν₁ (k, x)) = i₂ (ν₂ (k, EuclideanGeometry.inversion 0 1 x)))
    {m : M} {n : N} (hm : m ∉ ν₁ '' {p | p.2 = 0}) (hn : n ∉ ν₂ '' {p | p.2 = 0})
    (hmn : j₁ m = j₂ n) : i₁ m = i₂ n := by
  have hp : j₁ m ∈ j₁ '' (ν₁ '' {p | p.2 = 0})ᶜ ∩ j₂ '' (ν₂ '' {p | p.2 = 0})ᶜ :=
    ⟨⟨m, hm, rfl⟩, ⟨n, hn, hmn.symm⟩⟩
  rw [h12] at hp
  obtain ⟨_, ⟨⟨k, x⟩, hx, rfl⟩, hxm⟩ := hp
  have hx' : ν₁ (k, x) ∉ ν₁ '' {p | p.2 = 0} := fun ⟨q, hq, hqx⟩ => hx (h2 hqx ▸ hq)
  have hy' : ν₂ (k, EuclideanGeometry.inversion 0 1 x) ∉ ν₂ '' {p | p.2 = 0} :=
    fun ⟨q, hq, hqx⟩ => inversion_ne_zero hx ((congrArg Prod.snd (h4 hqx)).symm.trans hq)
  rw [← h6 hx' hm hxm, i13 k x hx, h8 hy' hn (by rw [← h13 k x hx, hxm, hmn])]

/-- The fibre sum along given tubes is unique up to an orientation preserving diffeomorphism. -/
theorem exists_diffeomorph_of_isFibreSum {P' : Type*} [TopologicalSpace P'] [ChartedSpace H₃ P']
    [IsManifold I₃ ∞ P'] {oP' : Manifold.Orientation I₃ P'} [CompactSpace K] [T2Space M] [T2Space N]
    (h : IsFibreSum J oM oN ν₁ ν₂ oP) (h' : IsFibreSum J oM oN ν₁ ν₂ oP') :
    ∃ f : P ≃ₘ⟮I₃, I₃⟯ P', oP.Preserves oP' f := by
  classical
  obtain ⟨h1, h2, h3, h4, j₁, j₂, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  obtain ⟨-, -, -, -, i₁, i₂, i5, i6, i7, i8, i9, i10, i11, i12, i13⟩ := h'
  have hex : ∀ p : P, ∃ p' : P', (∀ m ∉ ν₁ '' {p | p.2 = 0}, j₁ m = p → i₁ m = p') ∧
      ∀ n ∉ ν₂ '' {p | p.2 = 0}, j₂ n = p → i₂ n = p' := fun p => by
    have hp : p ∈ j₁ '' (ν₁ '' {p | p.2 = 0})ᶜ ∪ j₂ '' (ν₂ '' {p | p.2 = 0})ᶜ := by
      rw [h11]
      exact mem_univ p
    rcases hp with ⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩
    · exact ⟨i₁ m, fun m' hm' e => congrArg i₁ (h6 hm' hm e), fun n hn e =>
        (eq_of_eq_of_isFibreSum h6 h8 h2 h4 h12 h13 i13 hm hn e.symm).symm⟩
    · exact ⟨i₂ n, fun m hm e => eq_of_eq_of_isFibreSum h6 h8 h2 h4 h12 h13 i13 hm hn e,
        fun n' hn' e => congrArg i₂ (h8 hn' hn e)⟩
  choose f hf₁ hf₂ using hex
  have hc₁ : IsClosed (ν₁ '' {p | p.2 = 0}) := by
    rw [show {p : K × F | p.2 = 0} = univ ×ˢ {0} by ext p; simp]
    exact ((isCompact_univ.prod isCompact_singleton).image h1.contMDiff.continuous).isClosed
  have hc₂ : IsClosed (ν₂ '' {p | p.2 = 0}) := by
    rw [show {p : K × F | p.2 = 0} = univ ×ˢ {0} by ext p; simp]
    exact ((isCompact_univ.prod isCompact_singleton).image h3.contMDiff.continuous).isClosed
  have hev₁ : ∀ m ∉ ν₁ '' {p | p.2 = 0}, ∀ᶠ u in 𝓝 m, f (j₁ u) = i₁ u := fun m hm =>
    Filter.mem_of_superset (hc₁.isOpen_compl.mem_nhds hm) fun u hu => (hf₁ _ u hu rfl).symm
  have hev₂ : ∀ n ∉ ν₂ '' {p | p.2 = 0}, ∀ᶠ u in 𝓝 n, f (j₂ u) = i₂ u := fun n hn =>
    Filter.mem_of_superset (hc₂.isOpen_compl.mem_nhds hn) fun u hu => (hf₂ _ u hu rfl).symm
  have hcases : ∀ p, (∃ m ∉ ν₁ '' {p | p.2 = 0}, j₁ m = p) ∨ ∃ n ∉ ν₂ '' {p | p.2 = 0}, j₂ n = p :=
    fun p => (h11.symm ▸ mem_univ p : p ∈ j₁ '' (ν₁ '' {p | p.2 = 0})ᶜ ∪ _)
  have hloc : IsLocalDiffeomorph I₃ I₃ ∞ f := fun p => by
    rcases hcases p with ⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩
    · exact isLocalDiffeomorphAt_of_eventually_comp_eq (h5 ⟨m, hm⟩) (i5 ⟨m, hm⟩) (hev₁ m hm)
    · exact isLocalDiffeomorphAt_of_eventually_comp_eq (h7 ⟨n, hn⟩) (i7 ⟨n, hn⟩) (hev₂ n hn)
  have hinj : Function.Injective f := fun p q hpq => by
    rcases hcases p with ⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩ <;>
      rcases hcases q with ⟨m', hm', rfl⟩ | ⟨n', hn', rfl⟩
    · rw [← hf₁ _ m hm rfl, ← hf₁ _ m' hm' rfl] at hpq
      rw [i6 hm hm' hpq]
    · rw [← hf₁ _ m hm rfl, ← hf₂ _ n' hn' rfl] at hpq
      exact eq_of_eq_of_isFibreSum i6 i8 h2 h4 i12 i13 h13 hm hn' hpq
    · rw [← hf₂ _ n hn rfl, ← hf₁ _ m' hm' rfl] at hpq
      exact (eq_of_eq_of_isFibreSum i6 i8 h2 h4 i12 i13 h13 hm' hn hpq.symm).symm
    · rw [← hf₂ _ n hn rfl, ← hf₂ _ n' hn' rfl] at hpq
      rw [i8 hn hn' hpq]
  have hsurj : Function.Surjective f := fun p' => by
    rcases (i11.symm ▸ mem_univ p' : p' ∈ i₁ '' (ν₁ '' {p | p.2 = 0})ᶜ ∪ _) with
      ⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩
    · exact ⟨j₁ m, (hf₁ _ m hm rfl).symm⟩
    · exact ⟨j₂ n, (hf₂ _ n hn rfl).symm⟩
  refine ⟨hloc.diffeomorphOfBijective ⟨hinj, hsurj⟩, fun p => ?_⟩
  change oP.PreservesAt oP' f p
  rcases hcases p with ⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩
  · exact Orientation.PreservesAt.of_comp_right (h9 m hm)
      ((i9 m hm).congr_of_eventuallyEq ((hev₁ m hm).mono fun _ h => h.symm))
      ((hloc _).mdifferentiableAt (by simp)) ((h5 ⟨m, hm⟩).mdifferentiableAt (by simp))
  · exact Orientation.PreservesAt.of_comp_right (h10 n hn)
      ((i10 n hn).congr_of_eventuallyEq ((hev₂ n hn).mono fun _ h => h.symm))
      ((hloc _).mdifferentiableAt (by simp)) ((h7 ⟨n, hn⟩).mdifferentiableAt (by simp))

/-! ### The neutral element -/

/-- Let `N` be the union of the core of a tube `ν₂` and of the image of a second tube `κ`, matched
with `ν₂` by the inversion. Then the fibre sum of `M` and `N` is `M`. -/
theorem isFibreSum_self_of_tubes [IsManifold J ∞ K] [Nonempty K] {κ : K × F → N}
    (h1 : IsLocalDiffeomorph (J.prod 𝓘(ℝ, F)) I₁ ∞ ν₁) (h2 : Function.Injective ν₁)
    (h3 : IsLocalDiffeomorph (J.prod 𝓘(ℝ, F)) I₂ ∞ ν₂) (h4 : Function.Injective ν₂)
    (hκ : IsLocalDiffeomorph (J.prod 𝓘(ℝ, F)) I₂ ∞ κ) (hκinj : Function.Injective κ)
    (hrange : range κ = (ν₂ '' {p | p.2 = 0})ᶜ)
    (hglue : ∀ (k : K) (y : F), y ≠ 0 → ν₂ (k, y) = κ (k, EuclideanGeometry.inversion 0 1 y))
    {oT : Manifold.Orientation (J.prod 𝓘(ℝ, F)) (K × F)} (ho₁ : oT.Preserves oM ν₁)
    (hoκ : oT.Preserves oN κ) : IsFibreSum J oM oN ν₁ ν₂ oM := by
  have key : ∀ p, (ν₁ ∘ Function.invFun κ) (κ p) = ν₁ p := fun p =>
    congrArg ν₁ (Function.leftInverse_invFun hκinj p)
  have hj : ∀ p, IsLocalDiffeomorphAt I₂ I₁ ∞ (ν₁ ∘ Function.invFun κ) (κ p) := fun p =>
    isLocalDiffeomorphAt_of_eventually_comp_eq (hκ p) (h1 p) (Filter.Eventually.of_forall key)
  have hj₂ : IsLocalDiffeomorphOn I₂ I₁ ∞ (ν₁ ∘ Function.invFun κ) (range κ) := by
    rintro ⟨_, p, rfl⟩
    exact hj p
  have hid : IsLocalDiffeomorph I₁ I₁ ∞ (id : M → M) :=
    (Diffeomorph.refl I₁ M ∞).isLocalDiffeomorph
  refine ⟨h1, h2, h3, h4, id, ν₁ ∘ Function.invFun κ, hid.isLocalDiffeomorphOn _, injOn_id _,
    hrange ▸ hj₂, ?_, fun x _ => Orientation.preservesAt_id oM x, ?_, ?_, ?_, ?_⟩
  · rw [← hrange]
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
    rw [key, key] at hpq
    rw [h2 hpq]
  · intro y hy
    obtain ⟨p, rfl⟩ : y ∈ range κ := hrange ▸ hy
    have hcomp : oT.PreservesAt oM ((ν₁ ∘ Function.invFun κ) ∘ κ) p := by
      rw [show (ν₁ ∘ Function.invFun κ) ∘ κ = ν₁ from funext key]
      exact ho₁ p
    exact Orientation.PreservesAt.of_comp_right (hoκ p) hcomp
      ((hj p).mdifferentiableAt (by simp)) ((hκ p).mdifferentiableAt (by simp))
  · rw [← hrange, ← range_comp, image_id, show (ν₁ ∘ Function.invFun κ) ∘ κ = ν₁ from funext key]
    refine eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => ?_
    exact image_subset_range _ _ (notMem_compl_iff.1 hx)
  · rw [← hrange, ← range_comp, image_id, show (ν₁ ∘ Function.invFun κ) ∘ κ = ν₁ from funext key,
      image_id]
    ext x
    constructor
    · rintro ⟨hx, p, rfl⟩
      exact ⟨p, fun hp => hx ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨fun ⟨q, hq, hqp⟩ => hp (h2 hqp ▸ hq), p, rfl⟩
  · intro k x hx
    rw [hglue k _ (inversion_ne_zero hx), EuclideanGeometry.inversion_inversion _ one_ne_zero, key]
    rfl

/-- The product of `K` and a sphere is the neutral element: for every tube `ν : K × ℝⁿ → M` around a
framed copy of `K` the fibre sum of `M` with `K × Sⁿ`, along a standard tube of `K × Sⁿ`, is `M`.
For a framed knot in a 3-manifold the neutral element is `S¹ × S²`. -/
theorem exists_isFibreSum_prod_sphere [IsManifold J ∞ K] [Nonempty K] [FiniteDimensional ℝ E]
    {n : ℕ} [NeZero n] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (finrank ℝ V = n + 1)] (oK : Manifold.Orientation J K)
    (oS : Manifold.Orientation (𝓡 n) (sphere (0 : V) 1)) {ν : K × EuclideanSpace ℝ (Fin n) → M}
    (h1 : IsLocalDiffeomorph (J.prod (𝓡 n)) I₁ ∞ ν) (h2 : Function.Injective ν)
    (ho : (oK.prod (Orientation.euclidean n)).Preserves oM ν) :
    ∃ ν' : K × EuclideanSpace ℝ (Fin n) → K × sphere (0 : V) 1,
      IsFibreSum J oM (oK.prod oS) ν ν' oM := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne n))
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [(Fact.out : finrank ℝ V = n + 1)]; exact Nat.succ_pos n)
  obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : V)) (r := 1)).2 zero_le_one
  let v : sphere (0 : V) 1 := ⟨v₀, hv₀⟩
  have hid : IsLocalDiffeomorph J J ∞ (id : K → K) := (Diffeomorph.refl J K ∞).isLocalDiffeomorph
  have hglue : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 →
      sphereBall' (n := n) v y = sphereBall v (EuclideanGeometry.inversion 0 1 y) := fun y hy => by
    rw [sphereBall_eq_sphereBall'_inversion v (inversion_ne_zero hy),
      EuclideanGeometry.inversion_inversion _ one_ne_zero]
  have hcore : ∀ a b : EuclideanSpace ℝ (Fin n) → sphere (0 : V) 1, range b = {a 0}ᶜ →
      range (Prod.map (id : K → K) b) = (Prod.map id a '' {p | p.2 = 0})ᶜ := fun a b h => by
    rw [range_prodMap, range_id, h]
    ext ⟨k, y⟩
    constructor
    · rintro ⟨-, hy⟩ ⟨⟨k', z⟩, hz, hzy⟩
      exact hy (by rw [← congrArg Prod.snd hzy, show z = 0 from hz]; rfl)
    · exact fun hy => ⟨trivial, fun h0 => hy ⟨(k, 0), rfl, Prod.ext rfl h0.symm⟩⟩
  have key : ∀ a b : EuclideanSpace ℝ (Fin n) → sphere (0 : V) 1,
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ a → Function.Injective a →
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b → Function.Injective b → range b = {a 0}ᶜ →
      (∀ y, y ≠ 0 → a y = b (EuclideanGeometry.inversion 0 1 y)) →
      (Orientation.euclidean n).Preserves oS b →
      IsFibreSum J oM (oK.prod oS) ν (Prod.map id a) oM := fun a b ha ha' hb hb' hr hg hob =>
    isFibreSum_self_of_tubes h1 h2 (hid.prodMap ha) (Function.injective_id.prodMap ha')
      (hid.prodMap hb) (Function.injective_id.prodMap hb') (hcore a b hr)
      (fun k y hy => Prod.ext rfl (hg y hy)) ho
      (Orientation.Preserves.prodMap (fun k => Orientation.preservesAt_id oK k) hob
        (hid.mdifferentiable (by simp)) (hb.mdifferentiable (by simp)))
  obtain ⟨oE, hoE⟩ := Orientation.exists_ofModel_preserves (n := ∞) (by simp)
    (isLocalDiffeomorph_sphereBall (n := n) v) oS
  obtain ⟨w, hw⟩ : ∃ w, Orientation.euclidean n = Orientation.ofModel (𝓡 n) w := ⟨_, rfl⟩
  rcases _root_.Orientation.eq_or_eq_neg oE w (by simp) with h | h
  · refine ⟨_, key _ _ (isLocalDiffeomorph_sphereBall' v) (injective_sphereBall' v)
      (isLocalDiffeomorph_sphereBall v) (injective_sphereBall v) ?_ hglue (hw ▸ h ▸ hoE)⟩
    rw [sphereBall'_zero, range_sphereBall]
  · refine ⟨_, key _ _ (isLocalDiffeomorph_sphereBall v) (injective_sphereBall v)
      (isLocalDiffeomorph_sphereBall' v) (injective_sphereBall' v) ?_
      (fun y hy => sphereBall_eq_sphereBall'_inversion v hy) ?_⟩
    · rw [sphereBall_zero, range_sphereBall']
    · have hrev := Orientation.reverses_of_eq_comp_inversion (n := ∞) (by simp)
        (isLocalDiffeomorph_sphereBall v) (isLocalDiffeomorph_sphereBall' v)
        (fun x hx => sphereBall_eq_sphereBall'_inversion v hx) hoE
      rw [h, ← Orientation.neg_ofModel] at hrev
      exact hw ▸ Orientation.neg_reverses_iff.1 hrev

/-! ### The fibre sum along a point -/

section Point

variable {E H M N P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {oM : Manifold.Orientation I M} {oN : Manifold.Orientation I N} {oP : Manifold.Orientation I P}

/-- The product of a point and a vector space is the vector space. -/
def pointProd : (EuclideanSpace ℝ (Fin 0) × E) ≃ₘ⟮(𝓡 0).prod 𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E where
  toFun := Prod.snd
  invFun x := (0, x)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_snd
  contMDiff_invFun := contMDiff_const.prodMk contMDiff_id

omit [InnerProductSpace ℝ E] in
theorem image_core_point {X : Type*} (ν : EuclideanSpace ℝ (Fin 0) × E → X) :
    ν '' {p | p.2 = 0} = {ν (0, 0)} := by
  ext x
  constructor
  · rintro ⟨⟨k, y⟩, hy, rfl⟩
    rw [show y = 0 from hy, Subsingleton.elim k 0]
    rfl
  · rintro rfl
    exact ⟨(0, 0), rfl, rfl⟩

omit [InnerProductSpace ℝ E] in
theorem image_tube_point {X : Type*} (ν : EuclideanSpace ℝ (Fin 0) × E → X) :
    ν '' {p | p.2 ≠ 0} = (fun x => ν (0, x)) '' {0}ᶜ := by
  ext x
  constructor
  · rintro ⟨⟨k, y⟩, hy, rfl⟩
    exact ⟨y, hy, by rw [Subsingleton.elim k 0]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(0, y), hy, rfl⟩

/-- In positive dimension the fibre sums of two manifolds along a point are their connected sums. -/
theorem exists_isFibreSum_point_iff [Nontrivial E] [FiniteDimensional ℝ E] :
    (∃ (ν₁ : EuclideanSpace ℝ (Fin 0) × E → M) (ν₂ : EuclideanSpace ℝ (Fin 0) × E → N),
      IsFibreSum (𝓡 0) oM oN ν₁ ν₂ oP) ↔ Manifold3.IsConnectedSum oM oN oP := by
  constructor
  · rintro ⟨ν₁, ν₂, h1, h2, h3, h4, j₁, j₂, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    rw [image_core_point, image_core_point] at h11 h12
    rw [image_tube_point] at h12
    rw [image_core_point] at h5 h6 h7 h8
    simp only [image_core_point, mem_singleton_iff] at h9 h10
    have k1 : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ fun x => ν₁ (0, x) := fun x =>
      IsLocalDiffeomorphAt.comp I M (pointProd.symm.isLocalDiffeomorph x) (h1 _)
    have k2 : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ fun x => ν₂ (0, x) := fun x =>
      IsLocalDiffeomorphAt.comp I N (pointProd.symm.isLocalDiffeomorph x) (h3 _)
    have l1 : Function.Injective fun x => ν₁ (0, x) := fun x y h => congrArg Prod.snd (h2 h)
    have l2 : Function.Injective fun x => ν₂ (0, x) := fun x y h => congrArg Prod.snd (h4 h)
    obtain ⟨oE, hoE⟩ := Orientation.exists_ofModel_preserves (n := ∞) (by simp) k1 oM
    obtain ⟨oE', hoE'⟩ := Orientation.exists_ofModel_preserves (n := ∞) (by simp) k2 oN
    refine Manifold3.isConnectedSum_of_mapsInto k1 l1 k2 l2 ⟨oE, hoE, ?_⟩ h5 h6 h7 h8 h9 h10 h11 h12
      (h13 0)
    rcases _root_.Orientation.eq_or_eq_neg oE' oE (by simp) with h | h
    · rw [h] at hoE'
      exact (Orientation.not_forall_eq_comp_inversion (n := ∞) (by simp) k1 l1 k2 l2 h5 h7 hoE hoE'
        h9 h10 (h13 0)).elim
    · rw [h, ← Orientation.neg_ofModel] at hoE'
      exact Orientation.neg_preserves_iff.1 hoE'
  · intro h
    obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      Manifold3.isConnectedSum_iff_mapsInto.1 h
    refine ⟨i₁ ∘ pointProd, i₂ ∘ pointProd, fun x => IsLocalDiffeomorphAt.comp I M
      (pointProd.isLocalDiffeomorph x) (h1 _), h2.comp pointProd.injective,
      fun x => IsLocalDiffeomorphAt.comp I N (pointProd.isLocalDiffeomorph x) (h3 _),
      h4.comp pointProd.injective, j₁, j₂, ?_⟩
    simp only [image_core_point, image_tube_point, mem_singleton_iff]
    exact ⟨h6, h7, h8, h9, h10, h11, h12, h13, fun _ => h14⟩

end Point

/-! ### Punctured Euclidean space -/

/-- The sum of Euclidean space and of Euclidean space with the reversed orientation along a point is
Euclidean space without the origin. -/
theorem isFibreSum_punctured (n : ℕ) [NeZero n] :
    IsFibreSum (𝓡 0) (Orientation.euclidean n) (-(Orientation.euclidean n))
      (Prod.snd : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin n) → _) Prod.snd
      ((Orientation.euclidean n).restrictOpens ⟨{0}ᶜ, isOpen_compl_singleton⟩) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨e, he⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have : Nonempty U := ⟨⟨e, he⟩⟩
  obtain ⟨r, hr, hd, ho⟩ := exists_retraction (Orientation.euclidean n) U
  have hinj : InjOn r {0}ᶜ := fun x hx y hy h => by
    rw [hr ⟨x, hx⟩, hr ⟨y, hy⟩] at h
    exact congrArg Subtype.val h
  have himg : r '' {0}ᶜ = univ := eq_univ_of_forall fun x => ⟨x, x.2, hr x⟩
  have himg' : (r ∘ EuclideanGeometry.inversion 0 1) '' {0}ᶜ = univ := eq_univ_of_forall fun x =>
    ⟨EuclideanGeometry.inversion 0 1 x.1, inversion_ne_zero x.2, by
      rw [Function.comp_apply, EuclideanGeometry.inversion_inversion _ one_ne_zero, hr]⟩
  refine ⟨pointProd.isLocalDiffeomorph, pointProd.injective, pointProd.isLocalDiffeomorph,
    pointProd.injective, r, r ∘ EuclideanGeometry.inversion 0 1, ?_⟩
  simp only [image_core_point]
  refine ⟨hd, hinj, ?_, ?_, ho, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_inversion hx)
      (hd ⟨_, inversion_ne_zero hx⟩)
  · exact hinj.comp (EuclideanGeometry.inversion_injective 0 one_ne_zero).injOn fun x hx =>
      inversion_ne_zero hx
  · intro x hx
    exact Orientation.preservesAt_neg_left_iff.2 (Orientation.PreservesAt.comp_inversion hx
      (ho _ (inversion_ne_zero hx)) ((hd ⟨_, inversion_ne_zero hx⟩).mdifferentiableAt (by simp)))
  · rw [himg, univ_union]
  · rw [himg, himg', univ_inter, ← himg]
    congr 1
    ext x
    exact ⟨fun hx => ⟨(0, x), hx, rfl⟩, fun ⟨p, hp, hpx⟩ => hpx ▸ hp⟩
  · intro k x hx
    exact congrArg r (EuclideanGeometry.inversion_inversion _ one_ne_zero _).symm

/-- With its orientation kept in both copies it is not. -/
theorem not_isFibreSum_punctured (n : ℕ) [NeZero n] :
    ¬ IsFibreSum (𝓡 0) (Orientation.euclidean n) (Orientation.euclidean n)
      (Prod.snd : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin n) → _) Prod.snd
      ((Orientation.euclidean n).restrictOpens ⟨{0}ᶜ, isOpen_compl_singleton⟩) := by
  rintro ⟨-, -, -, -, j₁, j₂, h5, -, h7, -, h9, h10, -, -, h13⟩
  simp only [image_core_point, mem_singleton_iff] at h5 h7 h9 h10
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne n))
  have hid := (Diffeomorph.refl (𝓡 n) (EuclideanSpace ℝ (Fin n)) ∞).isLocalDiffeomorph
  exact Orientation.not_forall_eq_comp_inversion (n := ∞) (by simp) hid Function.injective_id hid
    Function.injective_id h5 h7 (Orientation.preservesAt_id (Orientation.euclidean n))
    (Orientation.preservesAt_id (Orientation.euclidean n)) h9 h10 (h13 0)

end Published2.FibreSumTests
