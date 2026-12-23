import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Components

/-!
# Component decompositions of diffeomorphic closed decorated cobordisms

The pieces of component decompositions of diffeomorphic closed decorated cobordisms correspond
one to one, corresponding pieces being diffeomorphic triples. In particular a component
decomposition is unique up to a permutation and diffeomorphisms of triples.

## Main results

* `Canon.DecoratedCobordism.IsComponentDecomposition.exists_equiv_isDiffeomorphic`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism.IsComponentDecomposition

variable {r : ℕ} [r.AtLeastTwo]
  {C C' : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)} {n n' : ℕ}
  {Y : Fin n → ColouredTriple r} {ι : ∀ i, (Y i).manifold.carrier → C.Carrier}
  {Y' : Fin n' → ColouredTriple r} {ι' : ∀ i, (Y' i).manifold.carrier → C'.Carrier}

/-- A diffeomorphism of closed decorated cobordisms maps each piece onto a piece, and the two
triples are diffeomorphic. -/
theorem isDiffeomorphic_of_image_range (h : C.IsComponentDecomposition Y ι)
    (h' : C'.IsComponentDecomposition Y' ι')
    (φ : C.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C'.Carrier)
    (ho : IsOrientationPreserving C.bordism.orientation C'.bordism.orientation φ)
    (hcar : EmbeddedRibbonGraph.IsCarriedBy φ C.graph C'.graph)
    {f₀ : C(C.Complement, C'.Complement)} (hf₀ : ∀ p, (f₀ p : C'.Carrier) = φ p)
    (hω : ∀ z, RelativeCohomologyOne.toHomologyHom C'.omega (singularHomologyMap 1 f₀ z) =
      RelativeCohomologyOne.toHomologyHom C.omega z)
    {i : Fin n} {k : Fin n'} (hφ : φ '' range (ι i) = range (ι' k)) :
    (Y i).IsDiffeomorphic (Y' k) := by
  have := h.connectedSpace i
  have := h'.connectedSpace k
  have hfU : ∀ p, φ p ∈ range (ι' k) ↔ p ∈ range (ι i) := fun p ↦ by
    rw [← hφ]
    exact φ.injective.mem_set_image (s := range (ι i))
  choose g hg using fun x ↦ (hfU (ι i x)).2 ⟨x, rfl⟩
  have hφι : ContMDiff (𝓡 3) (collarModel 2) ∞ (φ ∘ ι i) :=
    φ.contMDiff.comp (h.isLocalDiffeomorph i).contMDiff
  have hgc : Continuous g := (h'.isOpenEmbedding k).isEmbedding.continuous_iff.2
    (hφι.continuous.congr fun x ↦ (hg x).symm)
  have hgl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g := fun x ↦ by
    refine (h'.isLocalDiffeomorph k (g x)).of_comp hgc.continuousAt ?_
    rw [show ι' k ∘ g = φ ∘ ι i from funext hg]
    exact (h.isLocalDiffeomorph i x).comp (K := collarModel 2) (P := C'.Carrier)
      (φ.isLocalDiffeomorph _)
  have hgb : Bijective g := by
    refine ⟨fun a b hab ↦ h.injective i (φ.injective ((hg a).symm.trans
      ((congrArg (ι' k) hab).trans (hg b)))), fun y ↦ ?_⟩
    obtain ⟨p, ⟨x, rfl⟩, hp⟩ := hφ.symm.subset ⟨y, rfl⟩
    exact ⟨x, h'.injective k ((hg x).trans hp)⟩
  have hmem : ∀ x, g x ∈ (Y' k).graph.image ↔ x ∈ (Y i).graph.image := fun x ↦ by
    rw [← h'.apply_mem_image_iff k, hg, ← hcar.image_eq]
    exact φ.injective.mem_set_image.trans (h.apply_mem_image_iff i x)
  refine ⟨hgl.diffeomorphOfBijective hgb, fun x ↦ ?_, ?_, ?_⟩
  · show PreservesOrientationAt _ _ g x
    refine PreservesOrientationAt.of_comp_left (g := ι' k) (h'.isOrientationPreserving k (g x)) ?_
      ((h'.isLocalDiffeomorph k).mdifferentiable (by simp) _) (hgl.mdifferentiable (by simp) x)
    rw [show ι' k ∘ g = φ ∘ ι i from funext hg]
    exact PreservesOrientationAt.comp (ho (ι i x)) (h.isOrientationPreserving i x)
      (φ.mdifferentiable (by simp) _) ((h.isLocalDiffeomorph i).mdifferentiable (by simp) x)
  · show EmbeddedRibbonGraph.IsCarriedBy g _ _
    obtain ⟨P, hs, hc, hP⟩ := h.exists_part i
    obtain ⟨P', hs', hc', hP'⟩ := h'.exists_part k
    have hφi : ∀ p, Injective (differential (collarModel 2) (collarModel 2) φ p) := fun p ↦
      (φ.mfderivToContinuousLinearEquiv (by simp) p).injective
    have hPP : EmbeddedRibbonGraph.IsCarriedBy φ P.1 P'.1 :=
      hcar.restrict_clopen C.numEnds_eq_zero C'.numEnds_eq_zero φ.contMDiff hφi
        (h.isClopen_range i) (h'.isClopen_range k) hfU hs hc hs' hc'
    exact EmbeddedRibbonGraph.IsCarriedBy.of_comp (f := ι' k) isOpen_univ
      (h'.injective k).injOn (fun x _ ↦ h'.isLocalDiffeomorph k x) (subset_univ _)
      (fun x _ ↦ ⟨hgl.mdifferentiable (by simp) x, .of_forall fun z ↦ ⟨trivial, hg z⟩⟩)
      (hP.trans (h.isLocalDiffeomorph i).contMDiff φ.contMDiff hφi hPP) hP'
  · obtain ⟨-, -, -, -, -, -, -, hclass⟩ := id h
    obtain ⟨-, -, -, -, -, -, -, hclass'⟩ := id h'
    obtain ⟨j, hj, hjω⟩ := hclass i
    obtain ⟨j', hj', hj'ω⟩ := hclass' k
    let f : C(↥(Y i).graph.imageᶜ, ↥(Y' k).graph.imageᶜ) :=
      ⟨fun p ↦ ⟨g p.1, fun hp ↦ p.2 ((hmem p.1).1 hp)⟩,
        (hgc.comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨f, fun _ ↦ rfl, fun z ↦ ?_⟩
    rw [hj'ω, hjω, ← hω, ← singularHomologyMap_comp, ← singularHomologyMap_comp,
      show j'.comp f = f₀.comp j from ContinuousMap.ext fun p ↦ Subtype.ext
        (((hj' _).trans (hg p.1)).trans ((hf₀ _).trans (congrArg φ (hj p))).symm)]

/-- The pieces of component decompositions of diffeomorphic cobordisms correspond one to one, the
corresponding triples being diffeomorphic. -/
theorem exists_equiv_isDiffeomorphic (hd : C.IsDiffeomorphic C')
    (h : C.IsComponentDecomposition Y ι) (h' : C'.IsComponentDecomposition Y' ι') :
    ∃ e : Fin n ≃ Fin n', ∀ i, (Y i).IsDiffeomorphic (Y' (e i)) := by
  obtain ⟨-, φ, ho, -, -, hcar, f₀, hf, hf₀, hω⟩ := hd
  have hω' : ∀ z, RelativeCohomologyOne.toHomologyHom C'.omega (singularHomologyMap 1 f₀ z) =
      RelativeCohomologyOne.toHomologyHom C.omega z := fun z ↦ by
    rw [← hω, RelativeCohomologyOne.toHomologyHom_map]
  have hne : ∀ i, Nonempty (Y i).manifold.carrier := fun i ↦ (h.connectedSpace i).toNonempty
  have hk : ∀ i, ∃ k, φ '' range (ι i) = range (ι' k) := fun i ↦ by
    obtain ⟨x⟩ := hne i
    obtain ⟨k, y, hy⟩ := h'.exists_apply_eq (φ (ι i x))
    refine ⟨k, ?_⟩
    rw [h.range_eq i x, h'.range_eq k y, hy]
    refine (φ.continuous.image_connectedComponent_subset _).antisymm fun q hq ↦
      ⟨φ.symm q, ?_, φ.apply_symm_apply q⟩
    rw [← φ.symm_apply_apply (ι i x)]
    exact φ.symm.continuous.image_connectedComponent_subset _ ⟨q, hq, rfl⟩
  choose e he using hk
  have hbij : Bijective e := by
    refine ⟨fun i i' hii ↦ ?_, fun k ↦ ?_⟩
    · obtain ⟨x⟩ := hne i
      obtain ⟨p, ⟨y, rfl⟩, hp⟩ :=
        (show φ '' range (ι i) ⊆ φ '' range (ι i') by rw [he i, he i', hii]) ⟨_, ⟨x, rfl⟩, rfl⟩
      exact h.eq_of_apply_eq (φ.injective hp).symm
    · obtain ⟨y⟩ := (h'.connectedSpace k).toNonempty
      obtain ⟨i, x, hx⟩ := h.exists_apply_eq (φ.symm (ι' k y))
      refine ⟨i, ?_⟩
      obtain ⟨z, hz⟩ := (he i).subset ⟨_, ⟨x, rfl⟩, rfl⟩
      exact h'.eq_of_apply_eq (hz.trans ((congrArg φ hx).trans (φ.apply_symm_apply _)))
  exact ⟨Equiv.ofBijective e hbij,
    fun i ↦ isDiffeomorphic_of_image_range h h' φ ho hcar hf₀ hω' (he i)⟩

end Canon.DecoratedCobordism.IsComponentDecomposition

end
