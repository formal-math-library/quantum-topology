/-
Efficient representatives of a mapping class of a closed surface off finite invariant sets.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Monogon
import Canon.Lemmas.Surface.FatGraph.Represents
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.Extend
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.Ends
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.Growth
import Canon.Lemmas.Surface.FatGraph.Efficient.GrowthLower
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.Puncture
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.Filling
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.FixedPoint

/-!
# Efficient representatives off invariant sets

A class of a closed surface gives, off each finite invariant set of one of its representatives,
a class of a punctured surface.  The proof of the classification compares efficient
representatives of these classes.  This file has the bookkeeping: invariant orbits, restrictions,
and the boundary cycle at a removed point.

These are auxiliary definitions and lemmas; none of them is a notion of a source.

## Main definitions and results

* `Surface.IsEfficientAlong`: a fat map with gluing data represents the class off a set.
* `Surface.exists_homeoGroup_restrict_singleton_compl`: a class fixes a point.
* `Surface.exists_tendsTo_puncture`: every removed point is the end of a boundary cycle.
* `Surface.homotopicRel_cycle_of_tendsTo`: that cycle is null where the point is filled in.
-/

open Set Function Topology TopologicalSpace Filter
open scoped Manifold unitInterval NNReal

noncomputable section

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {ι : S → Sbar} {g n : ℕ}

section Smooth

variable [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S}

/-- The fat map `gm` is an efficient representative of the class `f` off the finite invariant
set which is the complement of `U`. -/
def IsEfficientAlong (f : HomeoMod o (∅ : Set S)) (U : Opens S) {G : FatGraph}
    (gm : FatGraph.FatMap G G) : Prop :=
  ∃ (φ : homeoGroup o (∅ : Set S)) (φ' : homeoGroup (o.restrictOpens U) (∅ : Set U)),
    (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = f ∧ (∀ x : U, (φ'.1 x : S) = φ.1 x) ∧
      G.IsNormal ∧ FatGraph.Represents gm (QuotientGroup.mk φ') ∧ gm.IsIrreducible ∧
        Nonempty gm.GluingData

/-- Every class has a representative which preserves the complement of some point. -/
theorem exists_homeoGroup_restrict_singleton_compl (hS : IsPuncturedSurface ι g n)
    (f : HomeoMod o (∅ : Set S)) :
    ∃ (U : Opens S) (φ : homeoGroup o (∅ : Set S))
      (φ' : homeoGroup (o.restrictOpens U) (∅ : Set U)),
      (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = f ∧ (U : Set S)ᶜ.Finite ∧
        (U : Set S)ᶜ.ncard = 1 ∧ ∀ x : U, (φ'.1 x : S) = φ.1 x := by
  have := hS.isOfType.t2Space
  have := hS.isOfType.connectedSpace
  obtain ⟨x⟩ : Nonempty S := ConnectedSpace.toNonempty
  obtain ⟨φ, hφ, hx⟩ := exists_mk_eq_apply_eq_self f x
  let U : Opens S := ⟨{x}ᶜ, isOpen_compl_singleton⟩
  have hU : (U : Set S)ᶜ = {x} := compl_compl _
  obtain ⟨φ', hφ'⟩ := exists_homeoGroup_restrict hS (U := U) (hU ▸ finite_singleton x) φ
    (by rw [hU, image_singleton, hx])
  exact ⟨U, φ, φ', hφ, hU ▸ finite_singleton x, by rw [hU, ncard_singleton], hφ'⟩

end Smooth

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- A finite set mapped into itself by an injective map is mapped onto itself. -/
theorem image_eq_of_mapsTo_finite {f : S → S} (hf : Injective f) {A : Set S} (hA : A.Finite)
    (h : MapsTo f A A) : f '' A = A :=
  eq_of_subset_of_ncard_le h.image_subset (ncard_image_of_injective A hf).ge hA

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- A map with restriction to `U` preserves the complement of `U`. -/
theorem image_compl_eq_of_restrict {U : Opens S} {φ : S ≃ₜ S} {φ' : U ≃ₜ U}
    (h : ∀ x : U, (φ' x : S) = φ x) : φ '' (U : Set S)ᶜ = (U : Set S)ᶜ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ hy
    exact hx ((apply_mem_iff_of_restrict h x).1 hy)
  · intro hy
    refine ⟨φ.symm y, fun hx => hy ?_, φ.apply_symm_apply y⟩
    have := (apply_mem_iff_of_restrict h (φ.symm y)).2 hx
    rwa [φ.apply_symm_apply] at this

variable {G : FatGraph} {U : Opens S}

/-- Every point removed from a closed surface is the end of a boundary cycle of a spine of the
rest. -/
theorem exists_tendsTo_puncture (hS : IsPuncturedSurface ι g n) (hfin : (U : Set S)ᶜ.Finite)
    (θ : G.blowUp.Thickening ≃ₜ U) {q : S} (hq : q ∉ U) :
    ∃ d, FatGraph.TendsTo (fun p => ι (θ p)) d (ι q) := by
  have hsurf := hS.comp_val hfin
  obtain ⟨hbar, he, hP, -⟩ := hsurf
  have := hbar.t2Space
  have := hbar.compactSpace
  have := hS.isOfType.t2Space
  have hθ : IsOpenEmbedding fun p => ι (θ p) := he.comp θ.isOpenEmbedding
  have hrange : range (fun p => ι (θ p)) = range fun x : U => ι x :=
    θ.surjective.range_comp fun x : U => ι x
  have : (𝓝[≠] ι q).NeBot := by
    have := nhdsWithin_compl_singleton_neBot q
    have hinj : Injective ι := hS.2.1.injective
    have hev : ∀ᶠ y in 𝓝[≠] q, ι y ∈ ({ι q}ᶜ : Set Sbar) :=
      eventually_nhdsWithin_of_forall fun y hy h => hy (hinj h)
    exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hS.2.1.continuous.tendsto q).mono_left nhdsWithin_le_nhds) hev).neBot
  refine FatGraph.exists_tendsTo_of_notMem hθ (hrange ▸ hP) ?_
  rw [hrange]
  rintro ⟨x, hx⟩
  exact hq (hS.2.1.injective hx ▸ x.2)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- Where a removed point is filled in, the boundary cycle running into it is null homotopic. -/
theorem homotopicRel_cycle_of_tendsTo (hS : IsPuncturedSurface ι g n)
    (hfin : (U : Set S)ᶜ.Finite) (θ : G.blowUp.Thickening ≃ₜ U) {V : Opens S}
    {q : S} (hqV : q ∈ V) {d : G.blowUp.Dart}
    (h : FatGraph.TendsTo (fun p => ι (θ p)) d (ι q)) (k : C(U, V))
    (hk : ∀ x : U, (k x : S) = x) :
    (((k.comp (θ : C(G.blowUp.Thickening, U))).comp G.blowUp.toThickening).comp
        (G.blowUp.isWalk_cycleWord d).toMap).HomotopicRel
      (ContinuousMap.const I
        (k (θ (G.blowUp.toThickening (FatGraph.Space.mk d 0))))) {0, 1} := by
  have hbase : G.blowUp.toThickening (FatGraph.Space.mk d 0) = G.blowUp.stripPoint d 0 0 := by
    simp [FatGraph.stripPoint]
    rfl
  rw [hbase]
  obtain ⟨hbar, he, hP, -⟩ := hS.comp_val hfin
  have := hbar.t2Space
  have := hbar.compactSpace
  have hθ : IsOpenEmbedding fun p => ι (θ p) := he.comp θ.isOpenEmbedding
  have hrange : range (fun p => ι (θ p)) = range fun x : U => ι x :=
    θ.surjective.range_comp fun x : U => ι x
  obtain ⟨q₁, -, hlim⟩ := FatGraph.exists_tendsto_stripPoint hθ (hrange ▸ hP) d
  have hq₁ := FatGraph.tendsTo_of_tendsto_stripPoint (θ := fun p => ι (θ p)) hlim
  obtain rfl : q₁ = ι q := tendsto_nhds_unique (hq₁ 0 0) (h 0 0)
  have hemb : IsEmbedding fun x : V => ι x :=
    hS.2.1.isEmbedding.comp IsEmbedding.subtypeVal
  refine FatGraph.homotopicRel_const_of_tendsto (k.comp (θ : C(G.blowUp.Thickening, U)))
    (q := ⟨q, hqV⟩) ?_
  rw [hemb.tendsto_nhds_iff]
  refine hlim.congr fun p => ?_
  simp [hk]

end Surface
