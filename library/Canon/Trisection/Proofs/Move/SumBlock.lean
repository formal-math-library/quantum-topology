/-
The diagram of a trisection stabilised once: a connected sum with one block.
-/
import Canon.Trisection.Proofs.Move.GenusOneDiagram
import Canon.Trisection.Proofs.Move.SumDiagram

/-!
# The diagram of one stabilisation

A stabilisation of type `i` has as diagram the connected sum with one block, in which the curves
of the colours `i` and `i + 1` bound an annulus crossed in one arc by the curve of colour `i + 2`.

## Main definitions and results

* `HandleCalculus.IsBlock`: the three sets of curves and the annulus of a block.
* `HandleCalculus.exists_sumBlock`: the diagram of a replacement by a block of a type.
-/

open Set Function Metric Filter Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section Block

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace E2 S] [TopologicalSpace S']
  [ChartedSpace E2 S']

/-- The sets `s` and the annulus `A` form a block of colour `b`: the sets of the colours `b + 1`
and `b + 2` bound the annulus, and that of colour `b` meets it in one arc across it. -/
structure IsBlock (b : Fin 3) (s : Fin 3 → Set S) (A : Circle × ℝ → S) : Prop where
  /-- The three sets are compact and connected. -/
  compact : ∀ c, IsCompact (s c) ∧ IsConnected (s c)
  /-- The annulus is smooth. -/
  smooth : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1)
  /-- The annulus is embedded. -/
  injOn : InjOn A (univ ×ˢ Icc (0 : ℝ) 1)
  /-- One boundary circle. -/
  low : range (fun u => A (u, 0)) = s (b + 1)
  /-- The other boundary circle. -/
  high : range (fun u => A (u, 1)) = s (b + 2)
  /-- The crossing arc. -/
  cross : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ s b = A '' ({1} ×ˢ Icc (0 : ℝ) 1)

/-- All the points of a block. -/
def blockSupport (s : Fin 3 → Set S) (A : Circle × ℝ → S) : Set S :=
  A '' (univ ×ˢ Icc (0 : ℝ) 1) ∪ ⋃ c, s c

omit [TopologicalSpace S] [ChartedSpace E2 S] in
theorem subset_blockSupport (s : Fin 3 → Set S) (A : Circle × ℝ → S) (c : Fin 3) :
    s c ⊆ blockSupport s A :=
  (subset_iUnion s c).trans subset_union_right

/-- The support of a block is closed. -/
theorem IsBlock.isClosed_blockSupport [T2Space S] {b : Fin 3} {s : Fin 3 → Set S}
    {A : Circle × ℝ → S} (h : IsBlock b s A) : IsClosed (blockSupport s A) :=
  (IsCompact.image_of_continuousOn (isCompact_univ.prod isCompact_Icc) fun p hp =>
    (h.smooth ⟨p, hp⟩).contMDiffAt.continuousAt.continuousWithinAt).isClosed.union
      (isClosed_iUnion_of_finite fun c => (h.compact c).1.isClosed)

/-- A local diffeomorphism injective on a block carries it to a block. -/
theorem IsBlock.image {b : Fin 3} {s : Fin 3 → Set S} {A : Circle × ℝ → S} (h : IsBlock b s A)
    {g : S → S'} {U : Set S} (hg : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ g U) (hi : InjOn g U)
    (hU : blockSupport s A ⊆ U) :
    IsBlock b (fun c => g '' s c) (g ∘ A) ∧
      blockSupport (fun c => g '' s c) (g ∘ A) = g '' blockSupport s A := by
  have hA : ∀ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, A p ∈ U := fun p hp =>
    hU (Or.inl (mem_image_of_mem A hp))
  have hs : ∀ c, s c ⊆ U := fun c => (subset_blockSupport s A c).trans hU
  have hc : ContinuousOn g U := fun x hx =>
    (hg ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  refine ⟨⟨fun c => ⟨(h.compact c).1.image_of_continuousOn (hc.mono (hs c)),
      (h.compact c).2.image g (hc.mono (hs c))⟩,
    fun p => IsLocalDiffeomorphAt.comp _ _ (h.smooth p) (hg ⟨_, hA p p.2⟩),
    fun p hp q hq e => h.injOn hp hq (hi (hA p hp) (hA q hq) e), ?_, ?_, ?_⟩, ?_⟩
  · rw [← h.low, ← range_comp]
    rfl
  · rw [← h.high, ← range_comp]
    rfl
  · rw [image_comp, image_comp, ← hi.image_inter (image_subset_iff.2 hA) (hs b), h.cross]
  · rw [blockSupport, blockSupport, image_union, image_comp, image_iUnion]

end Block

/-- A tube of a diagram is carried along a diffeomorphism keeping orientation. -/
theorem IsDiagramTube.map {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    {Φ : T.surface.carrier × E2 → X.carrier} {piece : Fin 3 → Set X.carrier}
    (h : IsDiagramTube T X Φ piece) {X' : Manifold.OrientedManifold.{0} (𝓡 4)}
    {F : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier} (hF : X.orientation.Preserves X'.orientation F) :
    IsDiagramTube T X' (F ∘ Φ) fun c => F '' piece c := by
  have hFi : Injective (⇑F) := F.injective
  have hFs : Surjective (⇑F) := F.surjective
  have hm : ∀ c x, F x ∈ F '' piece c ↔ x ∈ piece c := fun c x => hFi.mem_set_image
  refine ⟨F.toHomeomorph.isOpenEmbedding.comp h.isOpenEmbedding,
    fun q => IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorph q) (F.isLocalDiffeomorph _),
    fun q => (hF _).comp (h.preserves q) (F.contMDiff.mdifferentiable (by simp) _)
      ((h.isLocalDiffeomorph q).mdifferentiableAt (by simp)), ?_, fun c => ?_, ?_,
    fun c => ?_, fun c => ?_, fun c i => ?_⟩
  · rw [← image_iUnion, h.iUnion_eq, image_univ, hFs.range_eq]
  · rw [preimage_comp, hFi.preimage_image, h.preimage_eq]
  · rw [← image_inter hFi, ← image_inter hFi, h.inter_eq, image_comp]
  · obtain ⟨f, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.pieceMap c
    exact ⟨F ∘ f, e, F.continuous.comp_continuousOn h1, F.injective.comp_injOn h2,
      by rw [image_comp, h3], fun q => IsLocalDiffeomorphAt.comp _ _ (h4 q)
        (F.isLocalDiffeomorph _), h5, h6, h7, fun x r θ a b a' b' =>
          congrArg F (h8 x r θ a b a' b')⟩
  · obtain ⟨η, hη⟩ := h.face c
    let u : ↥(F '' piece (c + 2) ∩ F '' piece c) ≃ₜ ↥(piece (c + 2) ∩ piece c) :=
      (Homeomorph.setCongr (image_inter hFi).symm).trans
        (F.toHomeomorph.image _).symm
    have hu : ∀ y, F (u y : X.carrier) = y := fun y =>
      congrArg Subtype.val ((F.toHomeomorph.image _).apply_symm_apply
        ((Homeomorph.setCongr (image_inter hFi).symm) y))
    exact ⟨u.trans η, fun y => by rw [← hu y, hm]; exact hη (u y)⟩
  · obtain ⟨d, hd, hdr, hdb, hda⟩ := h.disc c i
    exact ⟨F ∘ d, F.toHomeomorph.isEmbedding.comp hd, range_subset_iff.2 fun z =>
      ⟨(hm _ _).2 (hdr (mem_range_self z)).1, (hm _ _).2 (hdr (mem_range_self z)).2⟩,
      fun z => (hm _ _).trans (hdb z), fun z u e => congrArg F (hda z u e)⟩

/-- The four-sphere with its orientation. -/
def orientedSphereFour : Manifold.OrientedManifold.{0} (𝓡 4) :=
  { carrier := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
    orientation := Manifold.sphereOrientation 4 }

/-- A genus-one trisection of the sphere has as diagram one block, which can be kept away from a
given point of the surface. -/
theorem exists_blockDiagram {X : Manifold.OrientedManifold.{0} (𝓡 4)} {i : Fin 3}
    {P : Fin 3 → Set X.carrier} (hP : IsTrisection 1 (Pi.single i 1) P) {y : X.carrier}
    (hy : y ∈ ⋂ c, P c) :
    ∃ (T : Trisection.Diagram) (Φ : T.surface.carrier × E2 → X.carrier)
      (A : Circle × ℝ → T.surface.carrier),
      IsDiagramTube T X Φ P ∧ T.genus = 1 ∧ T.k = Pi.single i 1 ∧ IsBlock (i + 2) T.system A ∧
      ∀ x ∈ blockSupport T.system A, Φ (x, 0) ≠ y := by
  obtain ⟨T, Φ, h, hg, hk, A, hA, hAi, hl, hh, hc, x, hx, hx'⟩ := hP.exists_genusOneDiagram
  have hsys : ∀ c, IsCompact (T.system c) ∧ IsConnected (T.system c) := fun c => by
    let l : Fin T.genus := ⟨0, by omega⟩
    have : T.system c = range (T.curve c l) :=
      Subset.antisymm (iUnion_subset fun m => by rw [show m = l from Fin.ext (by omega)])
        (subset_iUnion (fun m => range (T.curve c m)) l)
    rw [this]
    exact ⟨isCompact_range (T.isSmoothEmbedding c l).isEmbedding.continuous,
      isConnected_range (T.isSmoothEmbedding c l).isEmbedding.continuous⟩
  have e1 : i + 2 + 1 = i := by fin_cases i <;> rfl
  have e2 : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl
  have hB : IsBlock (i + 2) T.system A :=
    ⟨hsys, hA, hAi, by rw [e1]; exact hl, by rw [e2]; exact hh, hc⟩
  have hlow : T.system i ⊆ A '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hl]
    rintro _ ⟨u, rfl⟩
    exact ⟨(u, 0), ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩, rfl⟩
  have hhigh : T.system (i + 1) ⊆ A '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hh]
    rintro _ ⟨u, rfl⟩
    exact ⟨(u, 1), ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩, rfl⟩
  have hxB : x ∉ blockSupport T.system A := by
    rintro (h' | h')
    · exact hx h'
    · obtain ⟨c, hc'⟩ := mem_iUnion.1 h'
      obtain rfl | rfl | rfl : c = i ∨ c = i + 1 ∨ c = i + 2 := by
        fin_cases i <;> fin_cases c <;> decide
      exacts [hx (hlow hc'), hx (hhigh hc'), hx' hc']
  have hT := hP.isLocallyTrisected
  obtain ⟨F, hF, hFx⟩ := exists_isPieceMove_apply_eq hT.exists_chart hT.isConnected.isPreconnected
    (h.isSectorTube.iInter_eq.ge ⟨(x, 0), ⟨mem_univ _, rfl⟩, rfl⟩) hy
  have hmap := h.map (hF.preserves X.orientation)
  simp only [hF.image_eq] at hmap
  refine ⟨T, F ∘ Φ, A, hmap, hg, hk, hB, fun z hz e => hxB ?_⟩
  obtain rfl : z = x :=
    congrArg Prod.fst (h.isOpenEmbedding.injective (F.injective (e.trans hFx.symm)))
  exact hz

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × E2 → X.carrier} {piece : Fin 3 → Set X.carrier}
  {φ : EuclideanSpace ℝ (Fin 4) → X.carrier} {Q : Fin 3 → Set (EuclideanSpace ℝ (Fin 4))}
  {i : Fin 3} {k' : Fin 3 → ℕ} {Z : Set T.surface.carrier}

/-- **The diagram of one stabilisation** is a connected sum with one block. -/
theorem exists_sumBlock (h : IsDiagramTube T X Φ piece) (hQ : IsStabilisationBlockOfType i Q)
    (hφ : IsTrisectionChart piece φ)
    (hφo : (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves X.orientation φ)
    (hT' : IsTrisection (T.genus + 1) k' (localReplace piece φ Q))
    (hZ : ∀ c, T.system c ⊆ Z) (hφZ : ∀ x ∈ Z, Φ (x, 0) ∉ range φ) :
    ∃ (T₀ T' : Trisection.Diagram) (Φ' : T'.surface.carrier × E2 → X.carrier)
      (A : Circle × ℝ → T₀.surface.carrier) (e : ℂ → T.surface.carrier)
      (e₀ : ℂ → T₀.surface.carrier) (f : T.surface.carrier → T'.surface.carrier)
      (f₀ : T₀.surface.carrier → T'.surface.carrier),
      IsDiagramTube T' X Φ' (localReplace piece φ Q) ∧ T'.genus = T.genus + 1 ∧ T'.k = k' ∧
      T₀.genus = 1 ∧ T₀.k = Pi.single i 1 ∧ IsBlock (i + 2) T₀.system A ∧
      IsSumMaps T T₀ T' e e₀ f f₀ ∧ Disjoint (range e) Z ∧
      Disjoint (e₀ '' closedBall 0 2) (blockSupport T₀.system A) ∧
      (∀ x, Φ (x, 0) ∉ range φ → Φ' (f x, 0) = Φ (x, 0)) ∧
      ∀ x ∈ blockSupport T₀.system A, Φ' (f₀ x, 0) ∈ range φ := by
  obtain ⟨P₀, ψ, K, h0, hψ, hψo, hK, hKi, hKr, hKψ, hQ⟩ := hQ
  obtain rfl : Q = fun c => K ⁻¹' P₀ c := funext hQ
  obtain ⟨j, j₀, hd, hjout, hj₀⟩ := exists_sumData_localReplace hφ hψ hφo hψo hK hKi hKr hKψ
  have hy : ψ 0 ∈ ⋂ c, P₀ c := (hψ.apply_mem_iInter_iff 0).2 (by simp)
  obtain ⟨T₀, Φ₀, A, h₀, hg₀, hk₀, hB, hAy⟩ :=
    exists_blockDiagram (X := orientedSphereFour) h0 (y := ψ 0) hy
  obtain ⟨T', Φ', e, e₀, f, f₀, h', hg', hk', hmaps, heZ, heB, hc, hc₀, hf, hf₀⟩ :=
    exists_sumDiagram h h₀ hd (hg₀.symm ▸ hT') hZ hφZ (subset_blockSupport T₀.system A)
      hB.isClosed_blockSupport hAy
  refine ⟨T₀, T', Φ', A, e, e₀, f, f₀, h', hg₀ ▸ hg', hk', hg₀, hk₀, hB, hmaps, heZ, heB,
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [hf x fun e' => hx (e' ▸ hc.symm ▸ mem_range_self 0), hjout _ hx]
  · have hne : x ≠ e₀ 0 := fun e' => hAy x hx (e' ▸ hc₀)
    have hx' : Φ₀ (x, 0) ≠ ψ 0 := hAy x hx
    obtain ⟨z, hz⟩ : Φ₀ (x, 0) ∈ range K := hKr ▸ hx'
    rw [hf₀ x hne, ← hz, hj₀]
    exact mem_range_self z

end HandleCalculus

end
