import Canon.Lemmas.Links2.LittleDiscs.Operators

/-!
# The ∞-operad of little discs

The ∞-operad of little discs in a normed space, with or without frames, and the action of the
isometries of the space on it.

## Main definitions

* `Published2.LittleDiscs.operad ρ hρ`: the ∞-operad of little discs with frames.
* `Published2.LittleDiscs.operad.proj ρ hρ`: its map to the nerve of pointed finite sets.
* `Published2.LittleDiscs.rotateFunctor φ`: the action of an isometry on the simplicial category of
  operators of the little discs without frames.
* `Published2.LittleDiscs.rotateOperad φ`: its action on the ∞-operad of little discs.
-/

open CategoryTheory Simplicial InfinityCat

noncomputable section

namespace Published2.LittleDiscs

section

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G] [TopologicalSpace G]
  [ContinuousMul G] (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (hρ : Continuous fun p : G × E => ρ p.1 p.2)

/-- The *∞-operad of little discs* in `E` with frames in the topological group `G` of isometries:
the homotopy coherent nerve of its topological category of operators.  For the rotations of `ℝ^k` it
is the ∞-operad of framed little discs, for the trivial group that of little discs.

See more: lurie-ha p.932 -/
def operad : SSet.{0} :=
  SimplicialNerve (Operators ρ hρ)

/-- The map of the ∞-operad of little discs to the nerve of pointed finite sets: the object `n` goes
to the set `⟨n⟩` and an operation to its map of pointed sets.

See more: lurie-ha p.932 -/
def operad.proj : operad ρ hρ ⟶ NFin.{0} where
  app d := ↾fun S =>
    CoherentNerve.toNerveApp (Operators.isConstantOnEdges_indexFunctor ρ hρ) d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality
      (Operators.isConstantOnEdges_indexFunctor ρ hρ) g.unop S

end

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ : E ≃ₗᵢ[ℝ] E)

private def rotateMap (m n : UnframedOperators E) : TopCat.of (m ⟶ n) ⟶ TopCat.of (m ⟶ n) :=
  TopCat.ofHom ⟨Operation.rotate φ, Operation.continuous_rotate φ⟩

/-- The action of the linear isometry `φ` of `E` on the simplicial category of operators of the
little discs operad: the simplicial functor that is the identity on objects and moves the centres of
the discs of an operation by `φ`.

See more: ben-zvi-sakellaridis-venkatesh-relative p.424 -/
def rotateFunctor : EnrichedFunctor SSet.{0} (UnframedOperators E) (UnframedOperators E) where
  obj n := n
  map m n := TopCat.toSSet.map (rotateMap φ m n)
  map_id n := by
    refine toSSet_map_id (f := rotateMap φ n n) ?_
    ext x
    exact Operation.rotate_ofEquiv φ _
  map_comp l m n := by
    refine toSSet_map_comp (f := rotateMap φ l m) (g := rotateMap φ m n) (h := rotateMap φ l n) ?_
    ext x
    exact Operation.rotate_comp φ _ _

/-- The action of the linear isometry `φ` of `E` on the ∞-operad of little discs in `E`: the map
that its action on the simplicial category of operators induces on homotopy coherent nerves.

See more: ben-zvi-sakellaridis-venkatesh-relative p.424 -/
def rotateOperad : operad 1 (continuous_one_apply E) ⟶ operad 1 (continuous_one_apply E) where
  app _ := ↾fun s => s.comp SSet (rotateFunctor φ)
  naturality _ _ _ := rfl

end Published2.LittleDiscs

end
