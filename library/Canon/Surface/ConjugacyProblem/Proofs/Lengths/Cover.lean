/-
Every marked surface covers the surface of genus two compatibly with a marking.
-/
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.SurfaceTypeGroup
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.Transport
import Canon.Other.Proofs.Lemmas.Topology.CoveringLocallyCompact
import Canon.Other.Proofs.Lemmas.Topology.SubgroupCover
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Coset
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.DeckClass
import Canon.Surface.ConjugacyProblem.Proofs.SurfaceGenus

/-!
# The cyclic coverings of genus two

Let a marking name the deck group of the universal covering of the surface of genus 2.  The orbit
space of the image of the surface group of genus `m + 1` is a closed surface of that genus, so
every marked surface of genus `m + 1` covers the surface of genus 2 in a way which is compatible
with some marking of it.

## Main definitions

* `NormalSurfaces.Conjugacy.AdaptedCover`: such a covering.

## Main results

* `NormalSurfaces.Conjugacy.exists_adaptedCover`: every marked surface has one after re-marking.
-/

noncomputable section

open Set Function Topology Canon
open scoped Manifold ContDiff
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {X E : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [TopologicalSpace E]

/-- A marked surface under the universal covering of the base, over the base, with the marking
that of the deck transformations named in the image of `toGenusTwo`. -/
structure AdaptedCover {m : ℕ} (p : E → X) (ψ : SurfaceGroup 2 ≃* Canon.deckTransformations p)
    (M : MarkedSurface (m + 1)) where
  /-- The covering of the surface. -/
  cover : E → M.carrier
  /-- The map to the base. -/
  proj : M.carrier → X
  /-- It is a covering. -/
  isCoveringMap : IsCoveringMap cover
  /-- It is onto. -/
  surjective : Surjective cover
  /-- The map to the base is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ proj
  /-- It lies below the covering of the base. -/
  proj_cover : ∀ u, proj (cover u) = p u
  /-- The deck transformations over the surface. -/
  deck : SurfaceGroup (m + 1) ≃* Canon.deckTransformations cover
  /-- They are those named in the image of `toGenusTwo`. -/
  deck_smul : ∀ x (u : E), deck x • u = ψ (toGenusTwo m x) • u
  /-- A loop represents the element of the translation of each of its lifts. -/
  loopRepresents : ∀ (γ : C(ℝ, E)) x, (∀ t, γ (t + 1) = deck x • γ t) →
    LoopRepresents (fun t => cover (γ t)) (M.elt x)

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  [LocallyPathConnectedSpace E] in
/-- The deck group of a map which identifies the orbits of the image of `toGenusTwo`. -/
theorem exists_deck_of_fibres {m : ℕ} (hm : 0 < m)
    (hp : IsCoveringMap p) (ψ : SurfaceGroup 2 ≃* Canon.deckTransformations p) {Y : Type}
    [TopologicalSpace Y] {q : E → Y} {π : Y → X} (hπ : ∀ u, π (q u) = p u)
    (hq : ∀ a b, q a = q b ↔ ∃ x, ψ (toGenusTwo m x) • b = a) :
    ∃ D : SurfaceGroup (m + 1) ≃* Canon.deckTransformations q,
      ∀ x (u : E), D x • u = ψ (toGenusTwo m x) • u := by
  let f : SurfaceGroup (m + 1) →* Canon.deckTransformations q :=
    { toFun := fun x => ⟨(ψ (toGenusTwo m x)).1, fun u => (hq _ u).2 ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp) }
  refine ⟨MulEquiv.ofBijective f ⟨fun x y h => ?_, fun g => ?_⟩, fun x u => rfl⟩
  · exact toGenusTwo_injective hm (ψ.injective (Subtype.ext (congrArg Subtype.val h :)))
  · obtain ⟨e⟩ : Nonempty E := inferInstance
    obtain ⟨x, hx⟩ := (hq (g • e) e).1 (g.2 e)
    let g' : Canon.deckTransformations p :=
      ⟨g.1, fun u => by rw [← hπ, ← hπ]; exact congrArg π (g.2 u)⟩
    exact ⟨x, Subtype.ext (congrArg Subtype.val
      (eq_of_smul_eq_smul hp (h := ψ (toGenusTwo m x)) (k := g') hx) :)⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] in
/-- The orbit space of the image of `toGenusTwo` is compact. -/
theorem compactSpace_quotient [LocallyCompactSpace X] [T2Space X] [CompactSpace X] {m : ℕ}
    (hm : 0 < m) (hp : IsCoveringMap p) (hps : Surjective p)
    (ψ : SurfaceGroup 2 ≃* Canon.deckTransformations p) {Y : Type} [TopologicalSpace Y] {q : E → Y}
    (hqc : Continuous q) (hqs : Surjective q)
    (hq : ∀ x u, q (ψ (toGenusTwo m x) • u) = q u) : CompactSpace Y := by
  have : T2Space E := Canon.t2Space_of_isCoveringMap hp
  have := locallyCompactSpace_of_isCoveringMap hp
  choose y hy using id hps
  choose V hVc hV using fun x => exists_compact_mem_nhds (y x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover' (fun x _ => p '' V x) fun x _ =>
    (congrArg 𝓝 (hy x)).subst (motive := fun l => p '' V x ∈ l)
      (hp.isLocalHomeomorph.isOpenMap.image_mem_nhds (hV x))
  let C : Set E := ⋃ x ∈ t, V (x : X)
  have hC : IsCompact C := t.finite_toSet.isCompact_biUnion fun x _ => hVc _
  refine ⟨?_⟩
  rw [show (univ : Set Y) = ⋃ k : Fin m, (fun u => q (ψ (turnGen ^ (k : ℕ)) • u)) '' C from ?_]
  · exact isCompact_iUnion fun k => hC.image (hqc.comp (ψ (turnGen ^ (k : ℕ))).1.continuous)
  refine (eq_univ_of_forall fun z => ?_).symm
  obtain ⟨u, rfl⟩ := hqs z
  obtain ⟨x, hxt, v, hv, hvu⟩ := mem_iUnion₂.1 (ht (mem_univ (p u)))
  obtain ⟨g, rfl⟩ := exists_deckTransformation_apply_eq hp hvu.symm
  obtain ⟨x', k, hk, hg⟩ := exists_eq_toGenusTwo_mul_pow hm (ψ.symm g)
  refine mem_iUnion.2 ⟨⟨k, hk⟩, v, mem_biUnion hxt hv, ?_⟩
  show q (ψ (turnGen ^ k) • v) = q (g • v)
  rw [show g = ψ (toGenusTwo m x') * ψ (turnGen ^ k) by rw [← map_mul, ← hg, ψ.apply_symm_apply],
    mul_smul, hq]

variable [T2Space X] [CompactSpace X]

/-- The genus of a closed surface is that of any marking of it. -/
theorem genus_eq_of_mulEquiv {S : ClosedOrientedManifold 2} {n G : ℕ}
    (h : IsSurfaceOfType n 0 S.carrier) (x : S.carrier)
    (e : (FundamentalGroup S.carrier x)ᵐᵒᵖ ≃* SurfaceGroup G) : n = G := by
  obtain ⟨d⟩ := QuantumRep.nonempty_mulEquiv_surfaceGroup h x
  exact genus_eq_of_surfaceGroup_mulEquiv
    (d.symm.trans ((MulEquiv.inv' (FundamentalGroup S.carrier x)).trans e))

/-- **Adapted coverings.**  Every marked surface of genus `m + 1` has, with some marking, an
adapted covering. -/
theorem exists_adaptedCover {m : ℕ} (o : ManifoldOrientation (𝓡 2) X) (hp : IsCoveringMap p)
    (hps : Surjective p) (ψ : SurfaceGroup 2 ≃* Canon.deckTransformations p)
    (M : MarkedSurface (m + 1)) :
    ∃ (b : M.carrier) (e : SurfaceGroup (m + 1) ≃* FundamentalGroup.Concat M.carrier b),
      Nonempty (AdaptedCover p ψ ({ M with base := b, marking := e } : MarkedSurface (m + 1))) := by
  have hm : 0 < m := by have := M.two_le; omega
  have : LocallyCompactSpace X :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) X
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  let H : Subgroup (Canon.deckTransformations p) := (toGenusTwo m).range.map ψ.toMonoidHom
  obtain ⟨π, hmk, hπ, hT2, hπmk⟩ :=
    (isQuotientCoveringMap_deckTransformations hp hps).exists_subgroupCover H
  let mk : E → MulAction.orbitRel.Quotient H E := Quotient.mk (MulAction.orbitRel H E)
  have hfib : ∀ a b, mk a = mk b ↔ ∃ x, ψ (toGenusTwo m x) • b = a := fun a b => by
    rw [hmk.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨⟨_, _, ⟨x, rfl⟩, rfl⟩, he⟩
      exact ⟨x, he⟩
    · rintro ⟨x, he⟩
      exact ⟨⟨_, _, ⟨x, rfl⟩, rfl⟩, he⟩
  obtain ⟨e₀⟩ : Nonempty E := inferInstance
  let _ := hπ.pullbackChartedSpace (H := EuclideanSpace ℝ (Fin 2))
  have := hπ.isManifold_pullbackChartedSpace (𝓡 2) ∞
  have hπd := hπ.isLocalDiffeomorph_pullbackChartedSpace (𝓡 2) ∞
  have := compactSpace_quotient hm hp hps ψ hmk.continuous hmk.surjective
    fun x u => (hfib _ u).2 ⟨x, rfl⟩
  have : ConnectedSpace (MulAction.orbitRel.Quotient H E) :=
    hmk.surjective.connectedSpace hmk.continuous
  let S : ClosedOrientedManifold 2 :=
    { carrier := MulAction.orbitRel.Quotient H E
      orientation := o.comap π (hπd.contMDiff.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num))
        fun z => by
          have h := (hπd.mfderivToContinuousLinearEquiv
            (show (∞ : WithTop ℕ∞) ≠ 0 by simp) z).bijective
          exact h }
  obtain ⟨n, e', -⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  have hn : IsSurfaceOfType n 0 S.carrier :=
    (StandardSurface.isSurfaceOfType n).of_homeomorph e'.toHomeomorph.symm
  obtain ⟨D₀, -⟩ := exists_deck_of_fibres hm hp ψ hπmk hfib
  obtain ⟨Φ₀, -⟩ := exists_deckEquiv hmk.isCoveringMap e₀
  obtain rfl : n = m + 1 := genus_eq_of_mulEquiv hn (mk e₀) (D₀.trans Φ₀).symm
  obtain ⟨oM⟩ := M.nonempty_orientation
  obtain ⟨eM, -⟩ := QuantumRep.exists_diffeomorph_standardSurface_of_isSurfaceOfType oM
    (Surface.IsOfType.isSurfaceOfType_other
      (T := { carrier := M.carrier, orientation := oM }) M.isOfType)
  let Φ := e'.trans eM.symm
  let q : E → M.carrier := fun u => Φ (mk u)
  have hq : IsCoveringMap q :=
    (hmk.homeomorph_comp Φ.toHomeomorph).isCoveringMap
  have hproj : ∀ u, π (Φ.symm (q u)) = p u := fun u =>
    (congrArg π (Φ.symm_apply_apply (mk u))).trans (hπmk u)
  obtain ⟨D, hD⟩ := exists_deck_of_fibres hm hp ψ (π := π ∘ Φ.symm) hproj fun a b =>
    Φ.injective.eq_iff.trans (hfib a b)
  obtain ⟨Φd, hΦd⟩ := exists_deckEquiv hq e₀
  exact ⟨q e₀, D.trans Φd, ⟨{
    cover := q
    proj := π ∘ Φ.symm
    isCoveringMap := hq
    surjective := Φ.surjective.comp hmk.surjective
    isLocalDiffeomorph := hπd.comp Φ.symm.isLocalDiffeomorph
    proj_cover := hproj
    deck := D
    deck_smul := hD
    loopRepresents := fun γ x h => hΦd γ (D x) h }⟩⟩

end NormalSurfaces.Conjugacy

end
