/-
Tests for realisations of graphs of groups.
-/
import Canon.Lemmas.Links3.BassSerre.Structure
import Canon.Published3.BassSerre.Realisation

/-!
# Tests for realisations of graphs of groups

* `exists_mulEquiv`: a group that realises a graph of groups by an action on a tree is the
  fundamental group.
* `exists_iso`: the tree is the Bass–Serre tree.
* `isTree_of_mulEquiv`: for other connected graphs this is false.
* `exists_quotient`: the quotient graph of groups of an action is realised by it.
* `eq_id`: for the fundamental group acting on the Bass–Serre tree the isomorphism of
  `exists_mulEquiv` is the identity.
* `treeRealisation_vertex`, `treeRealisation_γ`, `treeRealisation_vertexIso`: values.
-/

namespace Published3.BassSerre.RealisationSanity

universe u

variable {Γ : BassSerre.GraphOfGroups.{u}} {T : Set Γ.E} {G V : Type*} [Group G] [MulAction G V]
  {X : SimpleGraph V}

/-- A group that realises a graph of groups by an action on a tree is the fundamental group. -/
theorem exists_mulEquiv (R : Realisation Γ T G X) (hT : IsMaximalTree Γ.tail Γ.head T)
    (hX : X.IsTree) : ∃ F : FundamentalGroup Γ T ≃* G,
      (∀ v g, F (ofVertex T v g) = R.vertexIso v g) ∧
      ∀ e, F (stableLetter T (e, true)) = R.γ e :=
  ⟨MulEquiv.ofBijective R.toHom ((R.bijective_toHom_iff hT hX.connected).2 hX),
    R.toHom_ofVertex, R.toHom_stableLetter⟩

/-- For other connected graphs the homomorphism from the fundamental group is no isomorphism. -/
theorem isTree_of_mulEquiv (R : Realisation Γ T G X) (hT : IsMaximalTree Γ.tail Γ.head T)
    (hX : X.Connected) (F : FundamentalGroup Γ T ≃* G)
    (hv : ∀ v g, F (ofVertex T v g) = R.vertexIso v g)
    (he : ∀ e, F (stableLetter T (e, true)) = R.γ e) : X.IsTree := by
  have : R.toHom = F.toMonoidHom := hom_ext
    (fun v g => (R.toHom_ofVertex v g).trans (hv v g).symm)
    fun e => (R.toHom_stableLetter e).trans (he e).symm
  refine (R.bijective_toHom_iff hT hX).1 ?_
  rw [this]
  exact F.bijective

/-- A tree with a realisation is the Bass–Serre tree, as a graph with an action. -/
theorem exists_iso (R : Realisation Γ T G X) (hT : IsMaximalTree Γ.tail Γ.head T)
    (hX : X.IsTree) : ∃ (F : FundamentalGroup Γ T ≃* G) (f : tree T ≃g X),
      (∀ v, f ⟨v, (1 : FundamentalGroup Γ T)⟩ = R.vertex v) ∧ ∀ g x, f (g • x) = F g • f x := by
  have h := (R.bijective_toHom_iff hT hX.connected).2 hX
  obtain ⟨f, hf⟩ := R.exists_iso hT hX.connected h
  refine ⟨MulEquiv.ofBijective R.toHom h, f, fun v => ?_, fun g x => ?_⟩
  · rw [hf, R.toVertex_mk, map_one, one_smul]
  · rw [hf, hf, R.toVertex_smul]
    rfl

/-- The quotient graph of groups of an action is realised by it. -/
theorem exists_quotient {G Y E : Type u} {V : Type*} [Group G] [MulAction G V] {X : SimpleGraph V}
    {tail head : E → Y} {T : Set E} (L : QuotientLift G X tail head T)
    (hT : IsMaximalTree tail head T) : ∃ R : Realisation (L.graphOfGroups hT) T G X,
      R.toQuotientLift = L ∧
        ∀ (v : Y) (g : MulAction.stabilizer G (L.vertex v)), (R.vertexIso v g : G) = g :=
  ⟨L.realisation hT, rfl, fun _ _ => rfl⟩

/-- The homomorphism from the fundamental group to the group that acts is the identity for the
realisation by the fundamental group. -/
theorem eq_id (hT : IsMaximalTree Γ.tail Γ.head T)
    (F : FundamentalGroup Γ T →* FundamentalGroup Γ T)
    (hv : ∀ v g, F (ofVertex T v g) = (treeRealisation hT).vertexIso v g)
    (he : ∀ e, F (stableLetter T (e, true)) = (treeRealisation hT).γ e) : F = MonoidHom.id _ :=
  hom_ext hv he

/-- The chosen vertices of the realisation by the fundamental group are the cosets of `1`. -/
theorem treeRealisation_vertex (hT : IsMaximalTree Γ.tail Γ.head T) (v : Γ.V) :
    (treeRealisation hT).vertex v = ⟨v, (1 : FundamentalGroup Γ T)⟩ :=
  rfl

/-- The elements for the edges are the letters. -/
theorem treeRealisation_γ (hT : IsMaximalTree Γ.tail Γ.head T) (e : Γ.E) :
    (treeRealisation hT).γ e = stableLetter T (e, true) :=
  rfl

/-- The groups of the vertices are embedded in the fundamental group. -/
theorem treeRealisation_vertexIso (hT : IsMaximalTree Γ.tail Γ.head T) (v : Γ.V)
    (g : Γ.vertexGroup v) :
    ((treeRealisation hT).vertexIso v g : FundamentalGroup Γ T) = ofVertex T v g :=
  rfl

end Published3.BassSerre.RealisationSanity
