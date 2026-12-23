/-
The extended mapping classes preserve the integral lattices.
-/
import Canon.Bridge.Proofs.WRT.PointVectors
import Canon.Lemmas.WRT.PointStateSpace.MappedFilling
import Canon.Lemmas.WRT.PointStateSpace.SlidStrands
import Canon.WRT.IntegralLattice.Statements

/-!
# Invariance of the integral lattices

The operator of an extended mapping class sends the vector of a 3-manifold with a tangle to the
vector of the same manifold with its boundary read through the diffeomorphism and the weight
corrected.  This map of 3-manifolds makes no closed component and is onto up to diffeomorphism,
so the
operator carries the lattice onto itself.

## Main results

* `WRT.PointFilling.exists_mk_mapped`: every vector of a manifold is a vector of a mapped one
  with the same underlying manifold.
* `WRT.existsUnique_operator_image_lattices`: the operator exists, is unique and carries both
  `lattice` and `connectedLattice` onto themselves.
* `WRT.lattice_image_mappingClassOperator_proved`.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

open PointStateSpace

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}

/-- Every 3-manifold with a tangle has the vector of the mapped image of a 3-manifold with the
same underlying manifold. -/
theorem PointFilling.exists_mk_mapped (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsCarried P f)
    (n : ℤ) (G : PointFilling P) :
    ∃ F : PointFilling P, (G.NoClosedComponent → F.NoClosedComponent) ∧
      (ConnectedSpace G.2.1.toBordismB.carrier → ConnectedSpace F.2.1.toBordismB.carrier) ∧
      mk p A (F.mapped hf hfP n) = mk p A G := by
  set F₀ := G.relabelOut (preserves_symm f hf) hfP.symm 0 with hF₀
  refine ⟨G.relabelOut (preserves_symm f hf) hfP.symm
    (G.2.1.weight - n + F₀.mappedCorrection hf), id, id, ?_⟩
  refine (mk_eq_mk_of_diffeomorph hp hA ((G.relabelOut (preserves_symm f hf) hfP.symm
      (G.2.1.weight - n + F₀.mappedCorrection hf)).mapped hf hfP n)
    (X := G.2.1) (LX := G.2.2.1) (hLX := G.2.2.2)
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    ⟨1, one_pos, fun q _ => ?_⟩ ?_ ?_)
  · show G.2.1.toBordismB.outCollar (q.1, f (f.symm q.2)) = G.2.1.toBordismB.outCollar q
    rw [f.apply_symm_apply]
  · show G.2.1.weight = G.2.1.weight - n + F₀.mappedCorrection hf + n - F₀.mappedCorrection hf
    ring
  · exact (image_id _).symm

/-- A linear map of the space to itself which carries the vectors of the connected 3-manifolds
onto such vectors carries the connected lattice onto itself. -/
theorem PointStateSpace.image_connectedLattice_eq
    (T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P)
    (h : ∀ F : PointFilling P, ConnectedSpace F.2.1.toBordismB.carrier →
      ∃ G : PointFilling P, ConnectedSpace G.2.1.toBordismB.carrier ∧ T (mk p A F) = mk p A G)
    (h' : ∀ G : PointFilling P, ConnectedSpace G.2.1.toBordismB.carrier →
      ∃ F : PointFilling P, ConnectedSpace F.2.1.toBordismB.carrier ∧ T (mk p A F) = mk p A G) :
    T '' (connectedLattice p A P : Set (PointStateSpace p A P)) = connectedLattice p A P := by
  have hspan : (connectedLattice p A P).map (T.restrictScalars (integralRing p A)) =
      connectedLattice p A P := by
    rw [connectedLattice, Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
      obtain ⟨G, hG, hFG⟩ := h F hF
      exact ⟨G, hG, hFG.symm⟩
    · rintro ⟨G, hG, rfl⟩
      obtain ⟨F, hF, hFG⟩ := h' G hG
      exact ⟨_, ⟨F, hF, rfl⟩, hFG⟩
  conv_rhs => rw [← hspan]
  rfl

/-- The operator of an extended mapping class exists, is unique, and carries onto themselves both
the lattice of the manifolds without closed components and that of the connected ones. -/
theorem existsUnique_operator_image_lattices (hp : p.Prime) (hodd : Odd p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsPreserved f)
    (n : ℤ) :
    (∃! T, IsMappingClassOperator p A P f hf n T) ∧
      ∀ T, IsMappingClassOperator p A P f hf n T →
        T '' (lattice p A P : Set (PointStateSpace p A P)) = lattice p A P ∧
        T '' (connectedLattice p A P : Set (PointStateSpace p A P)) = connectedLattice p A P := by
  obtain ⟨g, hg, hgP, hiff⟩ := hfP.exists_isCarried_operator_iff hf
  simp only [hiff]
  clear hiff hf hfP
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    have : p ≠ 2 := fun h => absurd (h ▸ hodd) (by decide)
    omega
  obtain ⟨T, hT⟩ := exists_map_mk (p := p) (A := A) (fun F : PointFilling P => F.mapped hg hgP n)
    (fun E' N K hK => by
      obtain ⟨w, hw⟩ := PointFilling.exists_isGluedValue_mapped_iff (P := P) hg hgP n N
      exact ⟨E', ⟨N.toBordismB.relabelIn g hg, w⟩, K, hK.comp_prodMap hgP,
        fun F z => hw p A F K z⟩)
    (fun F h => h.mapped hg hgP n)
  have hop : IsMappingClassOperator p A P g hg n T := by
    refine ⟨hgP.isPreserved, fun F X LX hLX j₁ j₂ hX hset => ?_⟩
    obtain ⟨i₁, i₂, hX', hset'⟩ := F.exists_isGluing_mapped hg hgP n
    rw [hT]
    exact mk_eq_mk_of_isGluing hp3 hA hX' hX hset' (hgP.slidStrands_eq ▸ hset)
  have huniq : ∀ T', IsMappingClassOperator p A P g hg n T' → T' = T := by
    intro T' hT'
    refine hom_ext fun F => ?_
    obtain ⟨i₁, i₂, hX', hset'⟩ := F.exists_isGluing_mapped hg hgP n
    rw [hT]
    exact hT'.2 F (F.mapped hg hgP n).2.1 _ (F.mapped hg hgP n).2.2.2 i₁ i₂ hX'
      (hgP.slidStrands_eq.symm ▸ hset')
  refine ⟨⟨T, hop, huniq⟩, fun T' hT' => ?_⟩
  rw [huniq T' hT']
  constructor
  · refine image_lattice_eq T (fun F hF => ⟨F.mapped hg hgP n, hF, hT F⟩) fun G hG => ?_
    obtain ⟨F, hF, -, hFG⟩ := PointFilling.exists_mk_mapped hp3 hA hg hgP n G
    exact ⟨F, hF hG, (hT F).trans hFG⟩
  · refine image_connectedLattice_eq T (fun F hF => ⟨F.mapped hg hgP n, hF, hT F⟩) fun G hG => ?_
    obtain ⟨F, -, hF, hFG⟩ := PointFilling.exists_mk_mapped hp3 hA hg hgP n G
    exact ⟨F, hF hG, (hT F).trans hFG⟩

/-- The extended mapping classes preserve the integral lattice.

Route: as in the source, from the definition of the lattice by connected manifolds. A diffeomorphism
keeping only the directions of the points has the operators of one keeping their parametrisations
(`WRT.BandedPoints.IsPreserved.exists_isCarried_operator_iff`); then each gluing with the mapping
cylinder is diffeomorphic to the manifold with its boundary read through the diffeomorphism
(uniqueness of gluings and of `θ_p`); test manifolds read through it, by the exchange identity of
the Maslov index, give the operator on `V_p`; its image of the generators of the lattice, the
connected manifolds, is all of them (`WRT.existsUnique_operator_image_lattices`). Departure: the
invariance of the Hermitian form, which the source cites, concerns the form on the lattice and is
not used. -/
theorem lattice_image_mappingClassOperator_proved (p : ℕ) (hp : p.Prime) (hodd : Odd p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface) (P : BandedPoints S)
    (_hP : ∀ i, P.colour i + 2 ≤ p)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsPreserved f)
    (n : ℤ) :
    (∃! T, IsMappingClassOperator p A P f hf n T) ∧
      ∀ T, IsMappingClassOperator p A P f hf n T →
        T '' (connectedLattice p A P : Set (PointStateSpace p A P)) = connectedLattice p A P :=
  ⟨(existsUnique_operator_image_lattices hp hodd hA hf hfP n).1,
    fun T hT => ((existsUnique_operator_image_lattices hp hodd hA hf hfP n).2 T hT).2⟩

end WRT
