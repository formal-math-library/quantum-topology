/-
Tests for string-net spaces with a boundary value.
-/
import Canon.BordismPresentation.StringNet.Space
import Canon.Lemmas.Links3.StringNet.Dot
import Canon.Lemmas.Links3.StringNet.NetClass
import Canon.Lemmas.Links3.StringNet.NetScalars
import Canon.Lemmas.Links3.StringNet.OfPL
import Canon.Published3.StringNet.BoundaryNetSpace
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Tests for string-net spaces with a boundary value

* The class of a graph is linear in the colour of each vertex, and isotopic graphs have one class.
* An isolated vertex with a scalar is this scalar times the empty graph.
* The empty surface has the space of dimension one with the trivial boundary value.
* With scalars as colours the product of the scalars is a linear functional on every string-net
  space.
* The string-net space of a closed piecewise-linear surface maps to the space here.
* An inclusion of surfaces takes the class of a graph to the class of this graph; so the inclusions
  compose.
-/

namespace Published3.BoundaryNetSpaceSanity

open CategoryTheory MonoidalCategory Set TensorCat BordismPresentation.StringNet
open scoped Manifold

section Linear

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {S : Type*}
  [TopologicalSpace S] {o : OrientedAtlas S} {U : Set S} {V : BoundaryValue S C}

/-- **Relation.**  The class of a coloured graph is linear in the colour of a vertex. -/
theorem sum_smul_recolour (G : NetGraph o U V) (v : Fin G.numVertices) {n : ℕ} (x : Fin n → k)
    (a : Fin n → (𝟙_ C ⟶ lineObj (G.ends v))) (h0 : ∑ i, x i • a i = 0) :
    ∑ i, x i • BoundaryNetSpace.mk k (NetRecolour.recolour G v (a i)) = 0 :=
  NetClass.sum_smul_recolour G v x a h0

/-- **Relation.**  Isotopic graphs have one class. -/
theorem mk_eq_of_isIsotopic {G G' : NetGraph o U V} (h : G.IsIsotopic G') :
    BoundaryNetSpace.mk k G = BoundaryNetSpace.mk k G' :=
  NetClass.mk_eq_of_isIsotopic h

/-- **Example.**  An isolated vertex with the scalar `r` minus `r` times the empty graph is null. -/
theorem isNullNet_dot (hV : V.points = ∅) {p : S} {r : k} {G : NetGraph o U V}
    (hG : G.toGraphData = Dot.data p (r • 𝟙 (𝟙_ C))) :
    IsNullNet k o U V (Finsupp.single G 1 - Finsupp.single (NetRecolour.empty o U hV) r) := by
  have key := G.star
  rw [hG] at key
  obtain ⟨h, hd, hs⟩ := key (0 : Fin 1)
  have h1 : HasValue (Dot.data p (r • 𝟙 (𝟙_ C))) h unitSquare [] ((r • 𝟙 (𝟙_ C)) ≫ 𝟙 (𝟙_ C)) :=
    HasValue.vertex (G := Dot.data p (r • 𝟙 (𝟙_ C))) (L := []) (0 : Fin 1) _ rfl hs
  rw [Category.comp_id] at h1
  have h2 : Disjoint (NetRecolour.empty o U hV).support (h '' unitSquare) := by
    rw [disjoint_left]
    rintro _ (⟨v, -⟩ | hx)
    · exact Fin.elim0 v
    · obtain ⟨e, -⟩ := mem_iUnion.1 hx
      exact Fin.elim0 e
  have h3 : G.AgreeOutside (NetRecolour.empty o U hV).toGraphData (h '' unitSquare) := by
    rw [hG]
    exact ⟨⟨fun e => e.elim0, fun v hv => absurd ⟨_, interior_subset hs.1, hs.2.2.2.1.symm⟩ hv⟩,
      ⟨fun e => e.elim0, fun v => v.elim0⟩⟩
  exact ⟨2, ![1, -r], ![G, NetRecolour.empty o U hV], [], h, ![r • 𝟙 _, 𝟙 _], hd,
    Fin.forall_fin_two.2 ⟨by simpa [hG] using h1, .empty h2⟩,
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨NetRecolour.agreeOutside_self _ _, h3⟩,
      Fin.forall_fin_two.2 ⟨h3.symm, NetRecolour.agreeOutside_self _ _⟩⟩, by simp,
    by simp [sub_eq_add_neg]⟩

/-- **Value.**  An isolated vertex with the scalar `r` is `r` times the empty graph. -/
theorem mk_dot (hV : V.points = ∅) {p : S} {r : k} {G : NetGraph o U V}
    (hG : G.toGraphData = Dot.data p (r • 𝟙 (𝟙_ C))) :
    BoundaryNetSpace.mk k G = r • BoundaryNetSpace.mk k (NetRecolour.empty o U hV) := by
  have h := NetClass.mkQ_eq_zero (isNullNet_dot hV hG)
  rw [map_sub, map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, ← Finsupp.smul_single_one _ r,
    map_smul] at h
  exact sub_eq_zero.1 h

/-- **No example.**  The empty surface has no discs, so no combination is null. -/
theorem not_isNullNet_empty {c : NetGraph o ∅ V →₀ k} : ¬ IsNullNet k o ∅ V c := by
  rintro ⟨n, x, G, L, h, y, hd, -⟩
  exact (hd.mapsTo (show (0 : ℂ) ∈ unitSquare by simp [unitSquare, Complex.mem_reProdIm])).1

/-- **Value.**  The string-net space of the empty surface is the field. -/
theorem finrank_empty (hV : V.points = ∅) :
    Module.finrank k (BoundaryNetSpace k o ∅ V) = 1 := by
  have h0 : netRelations k o ∅ V = ⊥ := by
    rw [netRelations, (Submodule.span_eq_bot (s := {c | IsNullNet k o ∅ V c})).2 fun c hc =>
      absurd hc not_isNullNet_empty, Submodule.map_bot]
  let _ : Unique (NetGraph.IsotopyClass o ∅ V) := ⟨⟨Quot.mk _ (NetRecolour.empty o ∅ hV)⟩,
    Quot.ind fun G => by rw [NetRecolour.eq_empty hV G]; rfl⟩
  rw [(Submodule.quotEquivOfEqBot _ h0).finrank_eq, Module.finrank_finsupp_self,
    Fintype.card_unique]

variable {U' U'' : Set S}

/-- **Property.**  An inclusion takes the class of a graph to the class of the same graph. -/
theorem inclusion_mk (hU : U ⊆ U') (G : NetGraph o U V) :
    BoundaryNetSpace.inclusion k o V hU (.mk k G) = .mk k (G.ofSubset hU) :=
  NetClass.inclusion_mk hU G

/-- The classes of the graphs span the string-net space. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module k M] {f g : BoundaryNetSpace k o U V →ₗ[k] M}
    (h : ∀ G, f (BoundaryNetSpace.mk k G) = g (BoundaryNetSpace.mk k G)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' <| Quot.ind fun G => LinearMap.ext_ring (h G))

/-- **Property.**  The inclusion of a surface in itself is the identity. -/
theorem inclusion_refl : BoundaryNetSpace.inclusion k o V (subset_refl U) = LinearMap.id :=
  hom_ext fun G => inclusion_mk _ G

/-- **Property.**  Inclusions compose. -/
theorem inclusion_comp (hU : U ⊆ U') (hU' : U' ⊆ U'') :
    BoundaryNetSpace.inclusion k o V hU' ∘ₗ BoundaryNetSpace.inclusion k o V hU =
      BoundaryNetSpace.inclusion k o V (hU.trans hU') :=
  hom_ext fun G => by
    rw [LinearMap.comp_apply, inclusion_mk, inclusion_mk, inclusion_mk]
    rfl

/-- **Comparison.**  The string-net space of a part of an oriented piecewise-linear surface maps to
the space with the empty boundary value, the class of a graph to the class of the same graph. -/
theorem exists_ofPL [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
    (σ : SurfaceOrientation S) (hV : V.points = ∅) :
    ∃ f : NetSpace k C σ U →ₗ[k] BoundaryNetSpace k (OfPL.atlas σ) U V,
      ∀ G, f (netClass k σ (Finsupp.single G 1)) = BoundaryNetSpace.mk k (OfPL.graph hV G) := by
  refine ⟨Submodule.mapQ _ _ (Finsupp.lmapDomain k k fun G => Quot.mk _ (OfPL.graph hV G)) ?_,
    fun G => ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨n, x, G, L, h, y, hd, hy, ha, hv, rfl⟩
    refine ⟨∑ i, Finsupp.single (OfPL.graph hV (G i)) (x i), Submodule.subset_span
      ⟨n, x, fun i => OfPL.graph hV (G i), L, h, y, ?_, hy, ha, hv, rfl⟩, ?_⟩
    · simpa [hV] using OfPL.isNetDisc hd
    · simp [map_sum, Finsupp.lmapDomain_apply]
  · refine (Submodule.mapQ_apply _ _ _ _).trans ?_
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl

end Linear

section Scalars

variable {k : Type*} [Field k] [PivotalCategoryB (PointedSkel k PUnit.{1})] {S : Type*}
  [TopologicalSpace S]

/-- **Value.**  With scalars as colours the product of the scalars at the vertices is a functional
on the string-net space, for every surface and boundary value. -/
theorem exists_functional (o : OrientedAtlas S) (U : Set S)
    (V : BoundaryValue S (PointedSkel k PUnit.{1})) : ∃ f : BoundaryNetSpace k o U V →ₗ[k] k,
      ∀ G : NetGraph o U V, f (.mk k G) = ∏ v, (G.vertexColour v).1 :=
  ⟨NetScalars.productMap k o U V, NetScalars.productMap_mk⟩

/-- **Property.**  So no string-net space with a graph of non-zero scalars is zero. -/
theorem mk_ne_zero {o : OrientedAtlas S} {U : Set S}
    {V : BoundaryValue S (PointedSkel k PUnit.{1})} (G : NetGraph o U V)
    (hG : ∀ v, (G.vertexColour v).1 ≠ 0) : BoundaryNetSpace.mk k G ≠ 0 := by
  intro h
  have h1 := NetScalars.productMap_mk G
  rw [h, map_zero] at h1
  exact Finset.prod_ne_zero_iff.2 (fun v _ => hG v) h1.symm

end Scalars

end Published3.BoundaryNetSpaceSanity
