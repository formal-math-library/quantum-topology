/-
The chains that carry the points of the blocks of a derived subdivision.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.ChainSets
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.OffCochain
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.CentreVertices

/-!
# Carriers in blocks

A point of a complex lies in the open simplex of the centres of one chain of faces.  Its largest
and its least face give two vertices of the derived subdivision next to the point.  In a block of
the second derived subdivision the faces that name the block belong to the chain, and off a full
subcomplex the largest face does not lie in it.

## Main definitions and results

* `ShadowSignature.chainAt`, `ShadowSignature.upFace`, `ShadowSignature.lowFace`: the chain and
  its ends.
* `ShadowSignature.mem_chainAt_of_dualCell`, `ShadowSignature.upFace_not_subset`.
* `ShadowSignature.isFullIn_chainSet`: chain sets are full.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

open Classical in
/-- The chain of faces in the open simplex of whose centres the point lies. -/
def chainAt (K : SimplicialComplex ℝ E) (c : Finset E → E) (x : E) : Finset (Finset E) :=
  if h : ∃ C, IsFaceChain K C ∧ C.Nonempty ∧ x ∈ openFace (C.image c) then h.choose else ∅

/-- The largest face of the chain of a point. -/
def upFace (K : SimplicialComplex ℝ E) (c : Finset E → E) (x : E) : Finset E :=
  (chainAt K c x).sup id

/-- The least face of the chain of a point. -/
def lowFace (K : SimplicialComplex ℝ E) (c : Finset E → E) (x : E) : Finset E :=
  (upFace K c x).filter fun z => ∀ r ∈ chainAt K c x, z ∈ r

variable {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {x : E} {τ : Finset E}

theorem chainAt_spec (hc : IsCentreMap K c) (hx : x ∈ K.space) :
    IsFaceChain K (chainAt K c x) ∧ (chainAt K c x).Nonempty ∧
      x ∈ openFace ((chainAt K c x).image c) := by
  have h := exists_chain_openFace hc hx
  rw [chainAt, dif_pos h]
  exact h.choose_spec

theorem upFace_mem (hc : IsCentreMap K c) (hx : x ∈ K.space) :
    upFace K c x ∈ chainAt K c x ∧ ∀ r ∈ chainAt K c x, r ⊆ upFace K c x := by
  obtain ⟨hC, hne, -⟩ := chainAt_spec hc hx
  obtain ⟨t, ht, hle⟩ := hC.exists_top hne
  have : upFace K c x = t := le_antisymm (Finset.sup_le hle) (Finset.le_sup (f := id) ht)
  rw [this]
  exact ⟨ht, hle⟩

theorem lowFace_mem (hc : IsCentreMap K c) (hx : x ∈ K.space) :
    lowFace K c x ∈ chainAt K c x ∧ ∀ r ∈ chainAt K c x, lowFace K c x ⊆ r := by
  obtain ⟨hC, hne, -⟩ := chainAt_spec hc hx
  obtain ⟨m, hm, hmin⟩ := (chainAt K c x).exists_min_image Finset.card hne
  have hle : ∀ r ∈ chainAt K c x, m ⊆ r := fun r hr => (hC.2 m hm r hr).elim id fun h =>
    (Finset.eq_of_subset_of_card_le h (hmin r hr)).ge
  have : lowFace K c x = m := by
    ext z
    simp only [lowFace, Finset.mem_filter]
    exact ⟨fun h => h.2 m hm, fun h =>
      ⟨(upFace_mem hc hx).2 m hm h, fun r hr => hle r hr h⟩⟩
  rw [this]
  exact ⟨hm, hle⟩

/-- A point in the hull of the centres of a chain has its chain among them. -/
theorem chainAt_subset (hc : IsCentreMap K c) (hx : x ∈ K.space) {C : Finset (Finset E)}
    (hC : IsFaceChain K C) (hxC : x ∈ convexHull ℝ ((C.image c : Finset E) : Set E)) :
    chainAt K c x ⊆ C := by
  obtain ⟨hA, hne, hxA⟩ := chainAt_spec hc hx
  refine fun r hr => (mem_chainSet_iff (S := ↑C) hc hA hne hxA).1 ?_ (Finset.mem_coe.2 hr)
  exact mem_iUnion₂.2 ⟨C, ⟨hC, subset_rfl⟩, hxC⟩

/-- **The faces that name a block are in the chain of each of its points.** -/
theorem mem_chainAt_of_dualCell (hc : IsCentreMap K c) (hc₁ : IsCentreMap (derived K c hc) c₁)
    (hτ : τ ∈ K.faces) (hx : x ∈ dualCell (derived K c hc) c₁ {c τ}) : τ ∈ chainAt K c x := by
  obtain ⟨C', hC', hne', hτC, hxC⟩ := mem_dualCell.1 hx
  have hxK : x ∈ K.space := (isSubdivision_derived hc).space_eq ▸
    chainSet_subset_space hc₁ (mem_iUnion₂.2 ⟨C', ⟨hC', subset_univ _⟩, hxC⟩)
  obtain ⟨hA, hne, hxA⟩ := chainAt_spec hc hxK
  have hAD : (chainAt K c x).image c ∈ (derived K c hc).faces :=
    mem_derived.2 ⟨_, hA, hne, rfl⟩
  have hxD : x ∈ (derived K c hc).space :=
    (derived K c hc).convexHull_subset_space hAD (openFace_subset_convexHull _ hxA)
  -- the chain of `x` in the derived subdivision ends at the carrier
  obtain ⟨hB, hneB, hxB⟩ := chainAt_spec hc₁ hxD
  obtain ⟨t, ht, hle⟩ := hB.exists_top hneB
  have hsub : t ⊆ (chainAt K c x).image c := by
    obtain ⟨r, hr, hsub⟩ := (isSubdivision_derived hc₁).exists_openFace_subset
      (mem_derived.2 ⟨_, hB, hneB, rfl⟩)
    obtain rfl := face_eq_of_mem_openFace hr hAD (hsub hxB) hxA
    exact face_subset_of_mem (hB.1 t ht) hr (hc₁ t (hB.1 t ht))
      ((convexHull_subset_of_openFace_subset hsub)
        (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem c₁ ht))))
  obtain ⟨r, hr, he⟩ := Finset.mem_image.1
    (hsub (Finset.singleton_subset_iff.1 (hτC t (chainAt_subset hc₁ hxD hC' hxC ht))))
  rwa [← hc.injOn (hA.1 r hr) hτ he]

variable {X : Set E}

/-- **Off the polyhedron the largest face is off it.** -/
theorem upFace_not_subset (hc : IsCentreMap K c) (hfull : fullSet K X = X) (hx : x ∈ K.space)
    (hxX : x ∉ X) : ¬↑(upFace K c x) ⊆ X := by
  intro h
  obtain ⟨hA, hne, hxA⟩ := chainAt_spec hc hx
  refine hxX (hfull ▸ mem_biUnion (x := upFace K c x) ⟨hA.1 _ (upFace_mem hc hx).1, h⟩ ?_)
  refine convexHull_min ?_ (convex_convexHull ℝ _) (openFace_subset_convexHull _ hxA)
  rw [Finset.coe_image]
  rintro _ ⟨r, hr, rfl⟩
  exact convexHull_mono (Finset.coe_subset.2 ((upFace_mem hc hx).2 r hr))
    (openFace_subset_convexHull r (hc r (hA.1 r hr)))

/-- Chain sets meet the derived subdivision in full subcomplexes. -/
theorem isFullIn_chainSet (hc : IsCentreMap K c) (S : Set (Finset E)) :
    IsFullIn (derived K c hc) (chainSet K c S) := by
  intro s hs x hx
  obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 hs
  rw [mem_chainSet_iff hc hC hne hx]
  constructor
  · intro h z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact mem_iUnion₂.2 ⟨C, ⟨hC, h⟩, subset_convexHull ℝ _ hz⟩
  · intro h r hr
    have hr' : IsFaceChain K {r} := hC.mono (Finset.singleton_subset_iff.2 hr)
    exact (mem_chainSet_iff hc hr' (Finset.singleton_nonempty r)
      (x := c r) (by rw [Finset.image_singleton, openFace_singleton]; rfl)).1
      (h (Finset.mem_coe.2 (Finset.mem_image_of_mem c hr))) (by simp)

end ShadowSignature
