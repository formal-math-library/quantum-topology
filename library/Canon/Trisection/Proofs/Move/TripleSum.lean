/-
Three stabilisations of the three types are one stabilisation of a diagram.
-/
import Canon.Lemmas.HandleCalculus.Proofs.AdaptedBall.StableEquivalence
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Sum
import Canon.Trisection.Proofs.Move.SameTrisection
import Canon.Trisection.Proofs.Move.Slide
import Canon.Trisection.Proofs.Move.StartCharts
import Canon.Trisection.Proofs.Move.SumBlock

/-!
# Three stabilisations of the three types

Three blocks put into disjoint small charts of the genus zero trisection of the four-sphere give
a trisection whose diagram is a standard stabilising diagram.  A trisection stabilised once in
each type is carried to the sum with this one, so its diagram is a stabilisation of the first
diagram, up to diffeomorphisms, isotopies and slides.

## Main definitions and results

* `HandleCalculus.IsStabilisationOfType.isTrisection`.
* `HandleCalculus.HasBlocks`: a diagram made of blocks in given regions.
* `HandleCalculus.exists_isStabilisation_of_types`.
-/

open Set Function Metric Filter Topology Canon Relation Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

section Replace

variable {M N : Type*}

/-- The sector blocks in place of themselves change nothing. -/
theorem localReplace_sectorBlock [TopologicalSpace M] [ChartedSpace E4 M] {T : Fin 3 → Set M}
    {φ : E4 → M} (hφ : IsTrisectionChart T φ) : localReplace T φ sectorBlock = T := by
  funext c
  ext x
  by_cases hx : x ∈ range φ
  · obtain ⟨z, rfl⟩ := hx
    exact (apply_mem_localReplace_iff hφ.1.injective z).trans (Set.ext_iff.1 (hφ.2.2 c) z).symm
  · exact mem_localReplace_iff_of_notMem hx

/-- Reading a replacement through an injective map. -/
theorem preimage_localReplace {T : Fin 3 → Set M} {K : E4 → M} (hK : Injective K)
    (χ : E4 → E4) (Q : Fin 3 → Set E4) :
    (fun c => K ⁻¹' localReplace T (K ∘ χ) Q c) = localReplace (fun c => K ⁻¹' T c) χ Q := by
  funext c
  simp only [localReplace, preimage_union, preimage_sdiff, range_comp, image_comp,
    hK.preimage_image]

/-- A replacement inside a replacement. -/
theorem localReplace_nested {T : Fin 3 → Set M} {φ : E4 → M} (hφ : Injective φ) (χ : E4 → E4)
    (R Q : Fin 3 → Set E4) :
    localReplace T φ (localReplace R χ Q) = localReplace (localReplace T φ R) (φ ∘ χ) Q := by
  funext c
  ext x
  by_cases hx : x ∈ range φ
  · obtain ⟨z, rfl⟩ := hx
    simp only [localReplace, mem_union, Set.mem_sdiff, mem_range_self, not_true, and_false,
      false_or, image_comp, range_comp, hφ.mem_set_image]
  · have hx' : ∀ A : Set E4, x ∉ φ '' A := fun A h => hx (image_subset_range _ _ h)
    simp only [localReplace, mem_union, Set.mem_sdiff, hx, hx', not_false_eq_true, and_true,
      or_false, image_comp, range_comp]

variable [TopologicalSpace M] [ChartedSpace E4 M]

/-- A chart of the sector blocks inside a trisection chart is a trisection chart. -/
theorem IsTrisectionChart.comp_subchart {T : Fin 3 → Set M} {φ : E4 → M} {χ : E4 → E4}
    (hφ : IsTrisectionChart T φ) (hχ : IsTrisectionChart sectorBlock χ) :
    IsTrisectionChart T (φ ∘ χ) :=
  ⟨hφ.1.comp hχ.1, fun z => IsLocalDiffeomorphAt.comp _ _ (hχ.2.1 z) (hφ.2.1 _), fun c => by
    rw [preimage_comp, hφ.2.2, hχ.2.2]⟩

variable [IsManifold (𝓡 4) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 4) M} {i : Fin 3}
  {T T' : Fin 3 → Set M}

omit [T2Space M] in
/-- A stabilisation of a type is followed along a diffeomorphism. -/
theorem IsStabilisationOfType.image (h : IsStabilisationOfType o i T T')
    {F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M} (hF : o.Preserves o F) :
    IsStabilisationOfType o i (fun c => F '' T c) fun c => F '' T' c := by
  obtain ⟨T₀, φ, ψ, j, j₀, h0, hd⟩ := h
  exact ⟨T₀, _, ψ, _, _, h0, (hd.map hF).mapTarget hF⟩

end Replace

/-- A stabilisation of type `i` raises the genus and the parameter `i` by one. -/
theorem IsStabilisationOfType.isTrisection {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M} {i : Fin 3}
    {T T' : Fin 3 → Set M} {g : ℕ} {k : Fin 3 → ℕ}
    (h : IsStabilisationOfType o i T T') (hT : IsTrisection g k T) :
    IsTrisection (g + 1) (k + Pi.single i 1) T' := by
  obtain ⟨T₀, φ, ψ, j, j₀, h0, hd⟩ := h
  exact hd.isTrisection hT h0

section Blocks

variable {X : Manifold.OrientedManifold.{0} (𝓡 4)}

/-- The curves of the diagram are blocks of the types in `B`, that of type `b` over `R b`. -/
def HasBlocks (D : Trisection.Diagram) (Φ : D.surface.carrier × E2 → X.carrier)
    (B : Finset (Fin 3)) (R : Fin 3 → Set X.carrier) : Prop :=
  ∃ (s : Fin 3 → Fin 3 → Set D.surface.carrier) (A : Fin 3 → Circle × ℝ → D.surface.carrier),
    (∀ b ∈ B, IsBlock (b + 2) (s b) (A b) ∧ ∀ y ∈ blockSupport (s b) (A b), Φ (y, 0) ∈ R b) ∧
      ∀ c, D.system c = ⋃ b ∈ B, s b c

variable {D : Trisection.Diagram} {Φ : D.surface.carrier × E2 → X.carrier}
  {piece : Fin 3 → Set X.carrier} {B : Finset (Fin 3)} {R : Fin 3 → Set X.carrier}
  {φ : E4 → X.carrier} {Q : Fin 3 → Set E4} {i : Fin 3} {k' : Fin 3 → ℕ}

/-- A diagram without curves is made of no blocks. -/
theorem hasBlocks_empty (hg : D.genus = 0) : HasBlocks D Φ ∅ R := by
  have : Nonempty D.surface.carrier := (DiagramModels.connectedSpace_surface D).toNonempty
  refine ⟨fun _ _ => ∅, fun _ _ => Classical.arbitrary _,
    fun b hb => absurd hb (Finset.notMem_empty b), fun c => ?_⟩
  have : IsEmpty (Fin D.genus) := by rw [hg]; infer_instance
  simp [Trisection.Diagram.system]

/-- One more block. -/
theorem HasBlocks.exists_insert (hB : HasBlocks D Φ B R) (h : IsDiagramTube D X Φ piece)
    (hR : ∀ b b', b ≠ b' → Disjoint (R b) (R b')) (hi : i ∉ B)
    (hQ : IsStabilisationBlockOfType i Q) (hφ : IsTrisectionChart piece φ)
    (hφo : (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves X.orientation φ)
    (hφR : range φ = R i) (hT' : IsTrisection (D.genus + 1) k' (localReplace piece φ Q)) :
    ∃ (D' : Trisection.Diagram) (Φ' : D'.surface.carrier × E2 → X.carrier),
      IsDiagramTube D' X Φ' (localReplace piece φ Q) ∧ D'.genus = D.genus + 1 ∧
      HasBlocks D' Φ' (insert i B) R := by
  classical
  obtain ⟨s, A, hsA, hsys⟩ := hB
  set Z : Set D.surface.carrier := ⋃ b ∈ B, blockSupport (s b) (A b) with hZ
  have hZsys : ∀ c, D.system c ⊆ Z := fun c => by
    rw [hsys c]
    exact iUnion₂_mono fun b _ => subset_blockSupport (s b) (A b) c
  have hout : ∀ b ∈ B, ∀ y ∈ blockSupport (s b) (A b), Φ (y, 0) ∉ range φ := fun b hb y hy hmem =>
    disjoint_left.1 (hR b i fun e => hi (e ▸ hb)) ((hsA b hb).2 y hy) (hφR ▸ hmem)
  have hZφ : ∀ y ∈ Z, Φ (y, 0) ∉ range φ := fun y hy => by
    obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hy
    exact hout b hb y hyb
  obtain ⟨T₀, D', Φ', A₀, e, e₀, f, f₀, h', hg', -, -, -, hblk, hm, heZ, he₀B, hf, hf₀⟩ :=
    exists_sumBlock h hQ hφ hφo hT' hZsys hZφ
  have hU : ∀ b ∈ B, blockSupport (s b) (A b) ⊆ (e '' closedBall 0 (1 / 2))ᶜ := fun b hb y hy h1 =>
    disjoint_left.1 heZ (image_subset_range _ _ h1) (mem_iUnion₂.2 ⟨b, hb, hy⟩)
  have hU₀ : blockSupport T₀.system A₀ ⊆ (e₀ '' closedBall 0 (1 / 2))ᶜ := fun y hy h1 =>
    disjoint_left.1 he₀B (image_mono (closedBall_subset_closedBall (by norm_num)) h1) hy
  obtain ⟨hnew, hnews⟩ := hblk.image hm.smooth₀ hm.injOn₀ hU₀
  refine ⟨D', Φ', h', hg', fun b c => if b = i then f₀ '' T₀.system c else f '' s b c,
    fun b => if b = i then f₀ ∘ A₀ else f ∘ A b, fun b hb => ?_, fun c => ?_⟩
  · by_cases hbi : b = i
    · subst hbi
      simp only [if_true]
      refine ⟨hnew, fun y hy => ?_⟩
      rw [hnews] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hφR ▸ hf₀ x hx
    · simp only [if_neg hbi]
      have hbB : b ∈ B := (Finset.mem_insert.1 hb).resolve_left hbi
      obtain ⟨hold, holds⟩ := (hsA b hbB).1.image hm.smooth hm.injOn (hU b hbB)
      refine ⟨hold, fun y hy => ?_⟩
      rw [holds] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hf x (hout b hbB x hx)]
      exact (hsA b hbB).2 x hx
  · rw [hm.system_eq c, hsys c, Finset.set_biUnion_insert]
    simp only [if_true]
    rw [union_comm, image_iUnion₂]
    congr 1
    exact iUnion₂_congr fun b hb => by rw [if_neg fun e => hi (by rwa [← e])]

/-- A diagram made of one block of each type is standard stabilising. -/
theorem HasBlocks.isStandardStabilising (hB : HasBlocks D Φ Finset.univ R)
    (hR : ∀ b b', b ≠ b' → Disjoint (R b) (R b')) : Trisection.IsStandardStabilising D := by
  obtain ⟨s, A, hsA, hsys⟩ := hB
  have hd : ∀ b b', b ≠ b' →
      Disjoint (blockSupport (s b) (A b)) (blockSupport (s b') (A b')) := fun b b' hne =>
    disjoint_left.2 fun y hy hy' => disjoint_left.1 (hR b b' hne)
      ((hsA b (Finset.mem_univ b)).2 y hy) ((hsA b' (Finset.mem_univ b')).2 y hy')
  have hσ : ∀ c, ∃ σ : Fin 3 ≃ Fin D.genus, ∀ b, range (D.curve c (σ b)) = s b c := fun c => by
    refine exists_equiv_eq_of_iUnion_eq (fun b => ?_)
      (DiagramMoves.isClosed_isConnected_curve D c) (fun b b' hne => ?_)
      (D.disjoint c) ?_
    · exact ⟨((hsA b (Finset.mem_univ b)).1.compact c).1.isClosed,
        ((hsA b (Finset.mem_univ b)).1.compact c).2⟩
    · exact (hd b b' hne).mono (subset_blockSupport _ _ c) (subset_blockSupport _ _ c)
    · refine Eq.trans ?_ (hsys c).symm
      simp
  choose σ hσ using hσ
  refine ⟨?_, fun c => (Equiv.addRight 1).trans (σ c), fun b b' c c' hne => ?_, fun b => ?_⟩
  · simpa using (Fintype.card_congr (σ 0)).symm
  · show Disjoint (range (D.curve c (σ c (b + 1)))) (range (D.curve c' (σ c' (b' + 1))))
    rw [hσ, hσ]
    exact (hd _ _ fun e => hne (add_right_cancel e)).mono (subset_blockSupport _ _ c)
      (subset_blockSupport _ _ c')
  · have hb := hsA (b + 1) (Finset.mem_univ _)
    have e3 : b + 1 + 2 = b := by fin_cases b <;> rfl
    rw [e3] at hb
    refine ⟨A (b + 1), hb.1.smooth, hb.1.injOn, ?_, ?_, ?_, fun b' c hne => ?_⟩
    · show _ = range (D.curve (b + 1) (σ (b + 1) (b + 1)))
      rw [hσ]
      exact hb.1.low
    · show _ = range (D.curve (b + 2) (σ (b + 2) (b + 1)))
      rw [hσ]
      exact hb.1.high
    · show _ ∩ range (D.curve b (σ b (b + 1))) = _
      rw [hσ]
      exact hb.1.cross
    · show Disjoint _ (range (D.curve c (σ c (b' + 1))))
      rw [hσ]
      exact (hd _ _ fun e => hne (add_right_cancel e).symm).mono subset_union_left
        (subset_blockSupport _ _ c)

end Blocks

/-- A stabilisation of a type is carried into a given chart of a carried triple. -/
theorem exists_isCarried_localReplace {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 4) M} {i : Fin 3}
    {P P' A : Fin 3 → Set M} (h : IsStabilisationOfType o i P A) (hc : IsCarried o P P')
    (hP' : IsLocallyTrisected P') :
    ∃ Q, IsStabilisationBlockOfType i Q ∧ ∀ φ, IsTrisectionChart P' φ →
      (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves o φ →
        IsCarried o A (localReplace P' φ Q) := by
  obtain ⟨F, hF, hFe⟩ := hc
  have h' := h.image hF
  rw [show (fun c => F '' P c) = P' from funext hFe] at h'
  obtain ⟨Q, hQ, hQφ⟩ := h'.exists_carried hP'
  exact ⟨Q, hQ, fun φ hφ hφo => IsCarried.trans ⟨F, hF, fun _ => rfl⟩ (hQφ φ hφ hφo)⟩

/-- Some point of the surface is on no curve. -/
theorem exists_notMem_systems (T : Trisection.Diagram) : ∃ x, ∀ c, x ∉ T.system c := by
  have : Nonempty T.surface.carrier := (DiagramModels.connectedSpace_surface T).toNonempty
  have hint : interior (⋃ p : Fin 3 × Fin T.genus, range (T.curve p.1 p.2)) = ∅ :=
    interior_eq_empty_of_subset_curves (I := 𝓡 2)
      (γ := fun p : Fin 3 × Fin T.genus => fun t : ℝ => T.curve p.1 p.2 (Circle.exp t))
      (s := fun _ => univ) (by simp)
      (fun p t _ => ((((T.isSmoothEmbedding p.1 p.2).contMDiff.comp
        (contMDiff_circleExp (m := ∞))) t).of_le (by simp)))
      (iUnion_mono fun p => by
        rintro _ ⟨u, rfl⟩
        obtain ⟨θ, -, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ u)
        exact ⟨θ, mem_univ _, rfl⟩)
  obtain ⟨x, hx⟩ := nonempty_compl.2 fun hu : _ = univ =>
    empty_ne_univ (hint.symm.trans (hu ▸ interior_univ))
  exact ⟨x, fun c hc => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 hc
    exact hx (mem_iUnion.2 ⟨(c, m), hm⟩)⟩

/-- A positive chart of the pieces of a diagram which meets no curve. -/
theorem exists_chart_off_systems {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    {Φ : T.surface.carrier × E2 → X.carrier} {P : Fin 3 → Set X.carrier}
    (h : IsDiagramTube T X Φ P) :
    ∃ φ, IsTrisectionChart P φ ∧
      (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves X.orientation φ ∧
      ∀ y ∈ ⋃ c, T.system c, Φ (y, 0) ∉ range φ := by
  have := h.compactSpace
  have := compactSpace_diagramSurface T
  obtain ⟨x, hx⟩ := exists_notMem_systems T
  have hclosed : IsClosed ((fun y => Φ (y, (0 : E2))) '' ⋃ c, T.system c) := by
    refine (IsCompact.image (isClosed_iUnion_of_finite fun c => isClosed_iUnion_of_finite
      fun m => (DiagramMoves.isClosed_isConnected_curve T c m).1).isCompact ?_).isClosed
    exact h.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)
  have hout : Φ (x, 0) ∉ (fun y => Φ (y, (0 : E2))) '' ⋃ c, T.system c := by
    rintro ⟨y, hy, e⟩
    obtain ⟨c, hc⟩ := mem_iUnion.1 hy
    obtain rfl : y = x := congrArg Prod.fst (h.isOpenEmbedding.injective e)
    exact hx c hc
  obtain ⟨φ, hφ, -, hφZ, hφo⟩ := h.isTrisection.isLocallyTrisected.exists_chart_subset
    X.orientation stdOrientation (h.isSectorTube.iInter_eq.ge ⟨(x, 0), ⟨mem_univ _, rfl⟩, rfl⟩)
    (hclosed.isOpen_compl.mem_nhds hout)
  exact ⟨φ, hφ, hφo, fun y hy hmem => hφZ hmem ⟨y, hy, rfl⟩⟩

variable {T T' : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × E2 → X.carrier} {Φ' : T'.surface.carrier × E2 → X.carrier}
  {P P₁ P₂ P₃ : Fin 3 → Set X.carrier} {i j l : Fin 3}

/-- **Three stabilisations of the three types** make a stabilisation of the diagram. -/
theorem exists_isStabilisation_of_types (h : IsDiagramTube T X Φ P)
    (h₁ : IsStabilisationOfType X.orientation i P P₁)
    (h₂ : IsStabilisationOfType X.orientation j P₁ P₂)
    (h₃ : IsStabilisationOfType X.orientation l P₂ P₃)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (h' : IsDiagramTube T' X Φ' P₃) :
    ∃ D, Trisection.IsStabilisation T D ∧ EqvGen IsSameGenusMove D T' := by
  classical
  have := h.compactSpace
  have hP := h.isTrisection
  have hPl := hP.isLocallyTrisected
  obtain ⟨ψ₀, K, χ, hψ₀, hψ₀o, hK, hKi, hKr, hKψ, hKc, hχ, hχo, hχd, hχψ⟩ := exists_startCharts
  have hKo := preserves_complementEmbedding hψ₀.2.1 hψ₀o hK hKψ
  obtain ⟨φ, hφ, hφo, hφZ⟩ := exists_chart_off_systems h
  -- the charts of the three blocks
  have hKχ : ∀ b, IsTrisectionChart Trisection.SphereTrisection.piece (K ∘ χ b) := fun b => by
    refine ⟨(IsOpenEmbedding.of_continuous_injective_isOpenMap hK.contMDiff.continuous hKi
      hK.isOpenMap).comp (hχ b).1, fun z => IsLocalDiffeomorphAt.comp _ _ ((hχ b).2.1 z) (hK _),
      fun c => ?_⟩
    rw [preimage_comp, hKc, (hχ b).2.2]
  have hKχo : ∀ b, (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves
      orientedSphereFour.orientation (K ∘ χ b) := fun b =>
    hKo.comp (hχo b) (hK.contMDiff.mdifferentiable (by simp))
      ((hχ b).2.1.contMDiff.mdifferentiable (by simp))
  have hφχ : ∀ b, IsTrisectionChart P (φ ∘ χ b) := fun b => hφ.comp_subchart (hχ b)
  have hφχo : ∀ b, (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves X.orientation
      (φ ∘ χ b) := fun b =>
    hφo.comp (hχo b) (hφ.2.1.contMDiff.mdifferentiable (by simp))
      ((hχ b).2.1.contMDiff.mdifferentiable (by simp))
  have hdφ : ∀ b b', b ≠ b' → Disjoint (range (φ ∘ χ b)) (range (φ ∘ χ b')) := fun b b' hne => by
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective hφ.1.injective (hχd b b' hne)
  have hdK : ∀ b b', b ≠ b' → Disjoint (range (K ∘ χ b)) (range (K ∘ χ b')) := fun b b' hne => by
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective hKi (hχd b b' hne)
  -- the stabilisations are carried into the charts
  obtain ⟨Q₁, hQ₁, hc₁⟩ := h₁.exists_carried hPl
  have hs₁ := hQ₁.isStabilisationOfType (hφχ i) (hφχo i)
  have hR₁ := hs₁.isTrisection hP
  have hφj₁ := (hφχ j).localReplace (Q := Q₁) (hdφ i j hij)
  obtain ⟨Q₂, hQ₂, hc₂⟩ := exists_isCarried_localReplace h₂ (hc₁ _ (hφχ i) (hφχo i))
    hR₁.isLocallyTrisected
  have hs₂ := hQ₂.isStabilisationOfType hφj₁ (hφχo j)
  have hR₂ := hs₂.isTrisection hR₁
  have hφl₂ := ((hφχ l).localReplace (Q := Q₁) (hdφ i l hil)).localReplace (Q := Q₂) (hdφ j l hjl)
  obtain ⟨Q₃, hQ₃, hc₃⟩ := exists_isCarried_localReplace h₃ (hc₂ _ hφj₁ (hφχo j))
    hR₂.isLocallyTrisected
  -- the three blocks on the sphere
  obtain ⟨D₀, Φ₀, hg₀, -, h₀⟩ := IsTrisection.exists_diagramTube (X := orientedSphereFour)
    SphereExample.isTrisection_piece
  have hblk₀ : HasBlocks D₀ Φ₀ ∅ fun b => range (K ∘ χ b) := hasBlocks_empty hg₀
  have hS₀ := h₀.isTrisection
  have hS₁ := (hQ₁.isStabilisationOfType (hKχ i) (hKχo i)).isTrisection hS₀
  obtain ⟨D₁, Φ₁, hD₁, hgD₁, hblk₁⟩ := hblk₀.exists_insert h₀ hdK (Finset.notMem_empty i) hQ₁
    (hKχ i) (hKχo i) rfl hS₁
  have hKj₁ := (hKχ j).localReplace (Q := Q₁) (hdK i j hij)
  have hS₂ := (hQ₂.isStabilisationOfType hKj₁ (hKχo j)).isTrisection hD₁.isTrisection
  obtain ⟨D₂, Φ₂, hD₂, hgD₂, hblk₂⟩ := hblk₁.exists_insert hD₁ hdK
    (by simp [hij.symm]) hQ₂ hKj₁ (hKχo j) rfl hS₂
  have hKl₂ := ((hKχ l).localReplace (Q := Q₁) (hdK i l hil)).localReplace (Q := Q₂) (hdK j l hjl)
  have hS₃ := (hQ₃.isStabilisationOfType hKl₂ (hKχo l)).isTrisection hD₂.isTrisection
  obtain ⟨D₃, Φ₃, hD₃, -, hblk₃⟩ := hblk₂.exists_insert hD₂ hdK
    (by simp [hil.symm, hjl.symm]) hQ₃ hKl₂ (hKχo l) rfl hS₃
  have huniv : insert l (insert j (insert i (∅ : Finset (Fin 3)))) = Finset.univ := by
    revert hij hil hjl
    fin_cases i <;> fin_cases j <;> fin_cases l <;> decide
  rw [huniv] at hblk₃
  have hstd := hblk₃.isStandardStabilising hdK
  -- the sum with them
  set S := Trisection.SphereTrisection.piece with hS
  set U := localReplace (localReplace (localReplace S (K ∘ χ i) Q₁) (K ∘ χ j) Q₂) (K ∘ χ l) Q₃
    with hU
  set R := localReplace (localReplace (localReplace P (φ ∘ χ i) Q₁) (φ ∘ χ j) Q₂) (φ ∘ χ l) Q₃
    with hR
  have hψU : IsTrisectionChart U ψ₀ :=
    ((hψ₀.localReplace (hχψ i)).localReplace (hχψ j)).localReplace (hχψ l)
  have hPU : localReplace P φ (fun c => K ⁻¹' U c) = R := by
    rw [hU, preimage_localReplace hKi, preimage_localReplace hKi, preimage_localReplace hKi,
      show (fun c => K ⁻¹' S c) = sectorBlock from funext hKc, localReplace_nested hφ.1.injective,
      localReplace_nested hφ.1.injective, localReplace_nested hφ.1.injective,
      localReplace_sectorBlock hφ, hR]
  obtain ⟨u, u₀, hd, -, -⟩ :=
    exists_sumData_localReplace hφ hψU hφo hψ₀o hK hKi hKr hKψ
  rw [hPU] at hd
  obtain ⟨s, A, hsA, hsys⟩ := hblk₃
  set Z₀ : Set D₃.surface.carrier := ⋃ b, blockSupport (s b) (A b) with hZ₀
  obtain ⟨D, ΦD, e, e₀, f, f₀, hD, -, -, hmaps, -⟩ := exists_sumDiagram (X₀ := orientedSphereFour)
    h hD₃ hd (hd.isTrisection hP hD₃.isTrisection) (Z := ⋃ c, T.system c)
    (fun c => subset_iUnion T.system c)
    hφZ (Z₀ := Z₀)
    (fun c => by
      rw [hsys c]
      exact iUnion₂_subset fun b _ =>
        (subset_blockSupport (s b) (A b) c).trans
          (subset_iUnion (fun b => blockSupport (s b) (A b)) b))
    (isClosed_iUnion_of_finite fun b => (hsA b (Finset.mem_univ b)).1.isClosed_blockSupport)
    (fun y hy e' => by
      obtain ⟨b, hb⟩ := mem_iUnion.1 hy
      exact disjoint_left.1 (hχψ b) ((hsA b (Finset.mem_univ b)).2 y hb) (e' ▸ mem_range_self 0))
  obtain ⟨G, hG, hGe⟩ := (hc₃ _ hφl₂ (hφχo l)).symm
  exact ⟨D, hmaps.isStabilisation hstd, eqvGen_of_pieces hD h' hG hGe⟩

end HandleCalculus

end
