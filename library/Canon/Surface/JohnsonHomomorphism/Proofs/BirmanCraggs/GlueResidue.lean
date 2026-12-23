/-
The residue read on a manifold glued from the two sides of a smooth collar.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Meaning
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.Residue

/-!
# The residue on a glued manifold

A homeomorphism of the sphere carries the surface of a splitting to the middle of a smooth collar.
The two widened sides glued along the collar by the inverse of a map of the surface form, as a
topological space, the regluing of the splitting by the map.  If this map is isotopic to the
extension of a Torelli representative, its Rokhlin invariant is the residue of the class.

## Main results

* `StableMappingClass.isRegluing_of_isGlueData`: the glued manifold is a regluing.
* `StableMappingClass.exists_isGlueData_word`: such a manifold exists for every word of twists.
* `StableMappingClass.isBirmanCraggsValue_iff_of_isGlueData`: its Rokhlin invariant is the residue.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace StableMappingClass

open Canon

/-- A space homeomorphic to a regluing is a regluing. -/
theorem isRegluing_of_homeomorph {M N N' : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace N'] {H₁ H₂ : Set M} {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}
    (h : Manifold3.IsRegluing H₁ H₂ ψ N) (Φ : N ≃ₜ N') :
    Manifold3.IsRegluing H₁ H₂ ψ N' := by
  obtain ⟨φ⟩ := h
  exact ⟨Φ.symm.trans φ⟩

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {C : F × ℝ → orientedSphereThree.carrier} {V : Set orientedSphereThree.carrier}
  {g : ℕ} {H₁ H₂ : Set SphereThree}

/-- When a homeomorphism of the sphere carries the surface of a splitting to the middle of a side
collar, the manifold glued from the sides by the inverse of a map of the surface is the regluing of
the splitting by that map. -/
theorem isRegluing_of_isGlueData (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hV : IsSideCollar C V) {T : SphereThree ≃ₜ orientedSphereThree.carrier}
    (hT : T '' H₂ᶜ = V) {θ : F ≃ₜ ↥(H₁ ∩ H₂)} (h0 : ∀ p, C (p, 0) = T (θ p))
    (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {N : ClosedOrientedManifold 3} {jA : hV.lowPiece → N.carrier}
    {jB : hV.highPiece → N.carrier}
    (G : IsGlueData (orientedSphereThree.orientation.restrict hV.lowPiece)
      (orientedSphereThree.orientation.restrict hV.highPiece) hV.lowEnd hV.highEnd
      (φ.symm : F → F) jA jB) :
    Manifold3.IsRegluing H₁ H₂ (θ.symm.trans (φ.toHomeomorph.trans θ)) N.carrier := by
  have hneg : ∀ p t, C (p, t) ∈ V ↔ t < 0 := hV.mem_iff
  have hsurf : ∀ y, y ∈ range (fun p => C (p, 0)) ↔ T.symm y ∈ H₁ ∩ H₂ := by
    intro y
    constructor
    · rintro ⟨p, rfl⟩
      show T.symm (C (p, 0)) ∈ H₁ ∩ H₂
      rw [h0, T.symm_apply_apply]
      exact (θ p).2
    · intro hy
      exact ⟨θ.symm ⟨_, hy⟩, by simp only [h0, θ.apply_symm_apply, T.apply_symm_apply]⟩
  have hcl : closure V = T '' H₁ := by
    rw [closure_eq_self_union_frontier, hV.frontier_eq, ← hT]
    ext y
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩)
      · exact ⟨x, (h.union_eq_univ.symm.subset (mem_univ x)).resolve_right hx, rfl⟩
      · exact ⟨θ p, (θ p).2.1, (h0 p).symm⟩
    · rintro ⟨x, hx, rfl⟩
      by_cases hx₂ : x ∈ H₂
      · refine Or.inr ⟨(θ.symm ⟨x, hx, hx₂⟩, 0), ⟨trivial, rfl⟩, ?_⟩
        rw [h0, θ.apply_symm_apply]
      · exact Or.inl ⟨x, hx₂, rfl⟩
  have hcompl : Vᶜ = T '' H₂ := by
    rw [← hT, image_compl_eq T.bijective, compl_compl]
  have hlow : ∀ x : ↥H₁, T x ∈ hV.lowPiece := fun x => by
    have hx : T x ∈ closure V := hcl.symm.subset (mem_image_of_mem T x.2)
    rw [closure_eq_self_union_frontier, hV.frontier_eq] at hx
    exact hx.imp id fun hx => image_subset_range _ _ hx
  have hhigh : ∀ x : ↥H₂, T x ∈ hV.highPiece := fun x => by
    have hx : T x ∈ Vᶜ := hcompl.symm.subset (mem_image_of_mem T x.2)
    by_cases hc : T (x : SphereThree) ∈ closure V
    · rw [closure_eq_self_union_frontier, hV.frontier_eq] at hc
      exact Or.inr (image_subset_range _ _ (hc.resolve_left hx))
    · exact Or.inl hc
  have : CompactSpace ↥H₁ := by
    have := h.compactSpace
    exact isCompact_iff_compactSpace.1 h.isClosed_fst.isCompact
  have : CompactSpace ↥H₂ := by
    have := h.compactSpace
    exact isCompact_iff_compactSpace.1 h.isClosed_snd.isCompact
  let j₁ : ↥H₁ → N.carrier := fun x => jA ⟨T x, hlow x⟩
  let j₂ : ↥H₂ → N.carrier := fun x => jB ⟨T x, hhigh x⟩
  have hc₁ : Continuous j₁ := G.isLocalDiffeomorph_left.contMDiff.continuous.comp
    ((T.continuous.comp continuous_subtype_val).subtype_mk _)
  have hc₂ : Continuous j₂ := G.isLocalDiffeomorph_right.contMDiff.continuous.comp
    ((T.continuous.comp continuous_subtype_val).subtype_mk _)
  have hi₁ : Injective j₁ := fun a b e =>
    Subtype.ext (T.injective (congrArg Subtype.val (G.injective_left e)))
  have hi₂ : Injective j₂ := fun a b e =>
    Subtype.ext (T.injective (congrArg Subtype.val (G.injective_right e)))
  -- where the two pieces are identified
  have hlink : ∀ q t, jA (hV.lowEnd (q, t)) = jB (hV.highEnd (φ q, -t)) := fun q t =>
    (G.eq_iff _ _).2 ⟨φ q, -t, rfl, by rw [φ.symm_apply_apply, neg_neg]⟩
  have hmem₁ : ∀ (a : hV.lowPiece), a.1 ∈ closure V → jA a ∈ range j₁ := fun a ha => by
    obtain ⟨x, hx, hxa⟩ := hcl.subset ha
    exact ⟨⟨x, hx⟩, congrArg jA (Subtype.ext hxa)⟩
  have hmem₂ : ∀ (b : hV.highPiece), b.1 ∉ V → jB b ∈ range j₂ := fun b hb => by
    obtain ⟨x, hx, hxb⟩ := hcompl.subset hb
    exact ⟨⟨x, hx⟩, congrArg jB (Subtype.ext hxb)⟩
  have hcov : range j₁ ∪ range j₂ = univ := eq_univ_of_forall fun n => by
    rcases eq_univ_iff_forall.1 G.cover n with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a.1 ∈ closure V
      · exact Or.inl (hmem₁ a ha)
      · obtain ⟨⟨q, t⟩, hq⟩ := a.2.resolve_left fun hv => ha (subset_closure hv)
        have ht : 0 < t := (hV.notMem_closure_iff q t).1 (hq ▸ ha)
        refine Or.inr ?_
        rw [show a = hV.lowEnd (q, t) from Subtype.ext hq.symm, hlink]
        refine hmem₂ _ fun hv => ?_
        have := (hneg (φ q) t).1 (by simpa [IsSideCollar.highEnd] using hv)
        exact absurd this ht.not_gt
    · by_cases hb : b.1 ∈ V
      · obtain ⟨⟨q, t⟩, hq⟩ := b.2.resolve_left fun hv => hv (subset_closure hb)
        refine Or.inl ?_
        have ht : t < 0 := (hneg q t).1 (hq ▸ hb)
        have e : b = hV.highEnd (φ (φ.symm q), -t) :=
          Subtype.ext (by simpa [IsSideCollar.highEnd] using hq.symm)
        rw [e, ← hlink]
        exact hmem₁ _ (subset_closure ((hneg _ t).2 ht))
      · exact Or.inr (hmem₂ b hb)
  have hglue : ∀ x : ↥(H₁ ∩ H₂),
      j₁ ⟨x, x.2.1⟩ = j₂ ⟨(θ.symm.trans (φ.toHomeomorph.trans θ)) x,
        ((θ.symm.trans (φ.toHomeomorph.trans θ)) x).2.2⟩ := by
    intro x
    obtain ⟨p, rfl⟩ := θ.surjective x
    refine (congrArg jA (Subtype.ext (h0 p).symm) : _ = jA (hV.lowEnd (p, 0))).trans ?_
    rw [hlink, neg_zero]
    refine congrArg jB (Subtype.ext ?_)
    show C (φ p, -0) = T (θ (φ (θ.symm (θ p))))
    rw [θ.symm_apply_apply, neg_zero, h0]
  refine Manifold3.IsRegluing.of_isClosedEmbedding (hc₁.isClosedEmbedding hi₁)
    (hc₂.isClosedEmbedding hi₂) hcov ?_ hglue
  refine Subset.antisymm ?_ ?_
  · rintro n ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨q, t, hb, ha⟩ := (G.eq_iff _ _).1 hy.symm
    have hxT : T x = C (φ.symm q, -t) := congrArg Subtype.val ha
    have hyT : T y = C (q, -t) := congrArg Subtype.val hb
    have h1 : 0 ≤ t := by
      by_contra! hlt
      exact ((hV.notMem_closure_iff (φ.symm q) (-t)).2 (neg_pos.2 hlt))
        (hxT ▸ hcl.symm.subset (mem_image_of_mem T x.2))
    have h2 : t ≤ 0 := by
      by_contra! hlt
      exact hcompl.symm.subset (mem_image_of_mem T y.2) (hyT ▸ (hneg q (-t)).2 (neg_lt_zero.2 hlt))
    obtain rfl : t = 0 := le_antisymm h2 h1
    refine ⟨x, ?_, rfl⟩
    have := ((hsurf (T x)).1 ⟨φ.symm q, by simpa using hxT.symm⟩).2
    rwa [T.symm_apply_apply] at this
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_range_self x, _, (hglue ⟨x, x.2, hx⟩).symm⟩

/-- For every word of twists a manifold is glued from the two sides of a side collar by the inverse
of the composite twist. -/
theorem exists_isGlueData_word [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] [Nonempty F]
    (hV : IsSideCollar C V) (w : List (SignedBand F)) :
    ∃ (N : ClosedOrientedManifold 3) (jA : hV.lowPiece → N.carrier)
      (jB : hV.highPiece → N.carrier),
      IsGlueData (orientedSphereThree.orientation.restrict hV.lowPiece)
        (orientedSphereThree.orientation.restrict hV.highPiece) hV.lowEnd hV.highEnd
        ((TwistWord.toDiffeomorph w).symm : F → F) jA jB :=
  IsGluedAlong.exists_isGluedAlong_of_isTwistGenerated hV.isCollar_lowEnd hV.isCollar_highEnd
    (TwistWord.isTwistGenerated_symm w) (φ := Diffeomorph.refl (𝓡 2) F ∞)
    ⟨_, _, hV.isGlueData⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {gS : ℕ} {e : S → SphereThree}

/-- A manifold glued from the sides by the inverse of a map which is isotopic to the extension of a
Torelli representative is a homology sphere, and its Rokhlin invariant is the residue of the
class. -/
theorem isBirmanCraggsValue_iff_of_isGlueData (hS : Surface.IsOfType S gS 1 0)
    (h : Manifold3.IsHeegaardSplitting g H₁ H₂) (he : IsEmbedding e) (hr : range e ⊆ H₁ ∩ H₂)
    (hV : IsSideCollar C V) {T : SphereThree ≃ₜ orientedSphereThree.carrier}
    (hT : T '' H₂ᶜ = V) {θ : F ≃ₜ ↥(H₁ ∩ H₂)} (h0 : ∀ p, C (p, 0) = T (θ p))
    {f : Surface.diffeoGroup o (∅ : Set S)}
    (hf : (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ∈ Surface.torelliGroup o)
    {ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)}
    (hψe : ∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : SphereThree) = e x →
      (ψ y : SphereThree) = e ((f : S ≃ₜ S) x))
    (hψo : ∀ y : ↥(H₁ ∩ H₂), (y : SphereThree) ∉ range e → ψ y = y)
    {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} {Ψ : unitInterval → (↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂))}
    (hΨ : Continuous fun p : unitInterval × ↥(H₁ ∩ H₂) => Ψ p.1 p.2) (hΨ1 : ∀ y, Ψ 1 y = y)
    (hΨ0 : ∀ y, θ (φ y) = Ψ 0 (ψ (θ y)))
    {N : ClosedOrientedManifold 3} {jA : hV.lowPiece → N.carrier}
    {jB : hV.highPiece → N.carrier}
    (G : IsGlueData (orientedSphereThree.orientation.restrict hV.lowPiece)
      (orientedSphereThree.orientation.restrict hV.highPiece) hV.lowEnd hV.highEnd
      (φ.symm : F → F) jA jB) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier ∧
      ∀ k : ZMod 2, Surface.IsBirmanCraggsValue o H₁ H₂ e (QuotientGroup.mk f) k ↔
        Manifold3.IsRokhlinInvariantMod2 (Manifold.Orientation.ofOther N.orientation) k := by
  have hN' := isRegluing_of_isGlueData h hV hT h0 φ G
  have := h.compactSpace
  obtain ⟨N₀, tN₀, -, -, hN₀⟩ :=
    BirmanCraggs.exists_isRegluing h.isClosed_fst h.isClosed_snd ψ
  obtain ⟨Φ⟩ := BirmanCraggs.exists_homeomorph_of_isotopy h hΨ hΨ1
    (ψ' := θ.symm.trans (φ.toHomeomorph.trans θ)) (fun x => by
      have h2 := hΨ0 (θ.symm x)
      rw [θ.apply_symm_apply] at h2
      exact h2) hN₀ hN'
  have hN := isRegluing_of_homeomorph hN₀ Φ
  obtain ⟨hsph, -⟩ :=
    StableMappingClass.isIntegralHomologySphere_of_isRegluing o hS h he hr hf hψe hψo hN
  refine ⟨hsph, fun k => ⟨?_, fun hk => ?_⟩⟩
  · rintro ⟨f', ψ', N', tN', cs', hman', oN', hf', hψe', hψo', hN'', hk⟩
    obtain ⟨Φ'⟩ := BirmanCraggs.exists_homeomorph_of_mk_eq o hS h he hr hf' hψe' hψo' hψe hψo
      hN'' hN
    exact (StableMappingClass.isRokhlinInvariantMod2_iff_of_homeomorph oN' _ hk.1 hsph Φ' k).1 hk
  · exact ⟨f, ψ, N.carrier, inferInstance, inferInstance, inferInstance, _, rfl, hψe, hψo, hN, hk⟩

end StableMappingClass
