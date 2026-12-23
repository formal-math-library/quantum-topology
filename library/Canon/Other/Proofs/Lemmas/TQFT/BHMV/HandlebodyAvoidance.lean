import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.DomainSeam
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CurveAvoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlabAvoidance
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPair
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ClosedSides
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Slabs

/-!
# The handlebodies of a standard pair off a surgery link

A connected composite of a bordism with the handlebodies of a standard pair is surgery on a link
of space which the handlebodies miss: they come, with a neighbourhood, from a positive embedding
in space off the link.

## Main results

* `Canon.StandardPair.exists_isSurgeryGluing_embedding`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.StandardPair

variable {S : ClosedOrientedManifold 2} {genera : List ℕ}
  {c : S.reverse.carrier × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation S.reverse.orientation)
    (standardHandlebodyOrientation genera) c)
  {p₀ : standardHandlebodyUnion genera}

/-- The moved handlebodies are the domain with its collar. -/
theorem add_mem_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v + p₀ ∈ standardHandlebodyUnion genera ↔ v ∈ (reverseDomain (p₀ := p₀) hc).carrier ∪
      range (reverseDomain (p₀ := p₀) hc).collarMap := by
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hm : (⟨v + p₀, h⟩ : standardHandlebodyUnion genera) ∈ c '' (univ ×ˢ Ioi (height 0))
    · obtain ⟨⟨y, u⟩, -, hyu⟩ := hm
      obtain ⟨r, hr⟩ := Real.range_sigmoid.ge u.2
      refine .inr ⟨(y, -r), ?_⟩
      have hu : height (-r) = u := Subtype.ext (by simpa [height] using hr)
      show (c (y, height (-r)) : EuclideanSpace ℝ (Fin 3)) - p₀ = v
      rw [hu, hyu]
      exact add_sub_cancel_right v _
    · exact .inl ⟨_, hm, add_sub_cancel_right v _⟩
  · rintro (⟨q, -, rfl⟩ | ⟨⟨y, r⟩, rfl⟩)
    · rw [sub_add_cancel]
      exact q.2
    · show (c (y, height r) : EuclideanSpace ℝ (Fin 3)) - p₀ + p₀ ∈ _
      rw [sub_add_cancel]
      exact (c (y, height r)).2

/-- A connected composite with the moved handlebodies is surgery on a link of space that an
embedding of a neighbourhood of the handlebodies and of any given compact subset of their open
collared union misses, and it carries them to themselves. -/
theorem exists_isSurgeryGluing_embedding (x : Bordism (ClosedOrientedManifold.empty 2) S)
    [ConnectedSpace (x.comp (handlebodies (p₀ := p₀) hc)).carrier]
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsCompact A)
    (hAD : A ⊆ (reverseDomain (p₀ := p₀) hc).carrier ∪
      range (reverseDomain (p₀ := p₀) hc).collarMap) :
    ∃ (C : ClosedOrientedManifold 3)
      (κ : C.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ (x.comp (handlebodies (p₀ := p₀) hc)).carrier)
      (K : Link) (T : Fin K.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : SphereThree → C.carrier) (σ : Fin K.numComponents → ℝ × ℂ → C.carrier)
      (V : Set (EuclideanSpace ℝ (Fin 3)))
      (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOrientationPreserving C.orientation (x.comp (handlebodies (p₀ := p₀) hc)).orientation κ ∧
      K.IsSurgeryGluing C.orientation T ψ σ ∧ IsOpen V ∧
      (reverseDomain (p₀ := p₀) hc).carrier ⊆ V ∧ A ⊆ V ∧ InjOn e V ∧
      (∀ v ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e v ∧
        PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) e v ∧
        e v ∉ K.image) ∧
      (∀ z, κ (ψ (toSphereThree (e ((reverseDomain (p₀ := p₀) hc).val z)))) =
        (x.gluing (handlebodies (p₀ := p₀) hc)).inr z) ∧
      ∀ q, (reverseDomain (p₀ := p₀) hc).collarMap q ∈ V →
        κ (ψ (toSphereThree (e ((reverseDomain (p₀ := p₀) hc).collarMap q)))) =
          (x.gluing (handlebodies (p₀ := p₀) hc)).seam q := by
  set D := reverseDomain (p₀ := p₀) hc
  have : IsEmpty (ClosedOrientedManifold.empty 2).carrier := inferInstance
  obtain ⟨C, κ, hκ⟩ : ∃ (C : ClosedOrientedManifold 3)
      (κ : C.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ (x.comp (handlebodies (p₀ := p₀) hc)).carrier),
      IsOrientationPreserving C.orientation (x.comp (handlebodies (p₀ := p₀) hc)).orientation κ :=
    (x.comp (handlebodies (p₀ := p₀) hc)).exists_closedOrientedManifold_diffeomorph
  have : ConnectedSpace C.carrier :=
    κ.toHomeomorph.symm.surjective.connectedSpace κ.toHomeomorph.symm.continuous
  obtain ⟨N, hN, hCN⟩ := exists_isSurgeryEquivalent_orientedSphereThree C
  obtain ⟨φ, hφ⟩ := hCN.exists_diffeomorph
  obtain ⟨K, T, ψ, σ, g, -⟩ :=
    hN.exists_isSurgeryGluing_avoiding (m := 0) (c := Fin.elim0) fun j => j.elim0
  have g' := g.postcomp_diffeomorph φ.symm hφ.symm_diffeomorph
  have : Nonempty (x.comp (D.cofilling (isOrientationPreserving_collarMap hc))).carrier :=
    ‹ConnectedSpace (x.comp (handlebodies (p₀ := p₀) hc)).carrier›.toNonempty
  obtain ⟨f, hfv, hfc, hfi, hf⟩ := D.exists_spaceMap (isOrientationPreserving_collarMap hc) x
  have hκs : IsOrientationPreserving (x.comp (handlebodies (p₀ := p₀) hc)).orientation
      C.orientation κ.symm := hκ.symm_diffeomorph
  obtain ⟨ι, _, P, a, b, hP, hdis, hcov⟩ := exists_slabs_standardHandlebodyUnion genera
    (hA.union D.isCompact_carrier) p₀ fun v hv =>
      (add_mem_iff hc).2 (hv.elim (fun h => hAD h) Or.inl)
  obtain ⟨ψ', σ', V, e, g'', hVo, -, hPV, hei, he⟩ := g'.exists_slabs_avoiding planeHeightCLE
    D.isOpen_carrier_union_range (f := κ.symm ∘ f)
    (fun v hv => (hf v hv).1.comp _ _ (κ.symm.isLocalDiffeomorph _))
    (fun v hv => PreservesOrientationAt.comp (g := κ.symm) (hκs (f v)) (hf v hv).2
      (κ.symm.mdifferentiable (by simp) _) ((hf v hv).1.mdifferentiableAt (by simp)))
    (κ.symm.injective.comp_injOn hfi) (fun i => (hP i).1) (fun i => (hP i).2.1)
    (fun i => (hP i).2.2.1) (fun i => (hP i).2.2.2.1)
    (fun i v hv => (add_mem_iff hc).1 ((hP i).2.2.2.2 v hv)) hdis
  have hAV := union_subset_iff.1 (hcov.trans (iUnion_subset hPV))
  have hDV : D.carrier ⊆ V := hAV.2
  refine ⟨C, κ, K, T, ψ', σ', V, e, hκ, g'', hVo, hDV, hAV.1, hei,
    fun v hv => ⟨(he v hv).1, (he v hv).2.1, (he v hv).2.2.1⟩, fun z => ?_, fun q hq => ?_⟩
  · exact (congrArg κ (he _ (hDV (D.val_mem z))).2.2.2).trans
      ((κ.apply_symm_apply _).trans (hfv z))
  · exact (congrArg κ (he _ hq).2.2.2).trans ((κ.apply_symm_apply _).trans (hfc q))

end Canon.StandardPair
