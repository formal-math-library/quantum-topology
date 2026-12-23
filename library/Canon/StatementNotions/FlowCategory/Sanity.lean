/-
Tests for the flow category of a diagram on the cube.
-/
import Canon.Lemmas.Burnside.Restrict
import Canon.Lemmas.Khovanov.SpectrumExists
import Canon.Lemmas.StatementNotions.FlowCategory.Composites
import Canon.StatementNotions.FlowCategory
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Covering.Basic

/-!
# Tests for the flow category of a diagram on the cube

The functor from the flow category of a diagram `F` to the cube flow category has the properties of
a cubical flow category. Its fibre over a vertex is the set that `F` gives to the vertex. On every
space of morphisms it is a covering of a permutohedron, and the fibres are the sets of elements of
the correspondences of `F` with given source and target. A morphism over an identity is an identity,
and the factors of a morphism correspond to those of its image, so that the faces of a space of
morphisms are made up of composites.

There are two kinds of examples. The flow category of a simplicial complex is a full subcategory of
the cube flow category. The objects of the Khovanov flow category of a link diagram are the Khovanov
generators, and the number of morphisms over an edge of the cube is `1` or `0`, by the Khovanov
differential. On a face with a ladybug configuration the ladybug matching says which composites are
joined by a path.
-/

namespace StatementNotions.FlowCategorySanity

universe u

open CategoryTheory Bicategory Finset FlowCategory

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
  Burnside.FiniteSet.{u}}

/-- The objects over a vertex `v` are the elements of the set `F(v)`. -/
theorem nonempty_fibre_equiv (v : CubeFlowCategory.{u} n) :
    Nonempty ({x : FlowCategory F // (cubicalFlowCategory F).obj x = v} ≃
      (F.obj ⟨v.vertex⟩).carrier) := by
  have h (x : FlowCategory F) : (cubicalFlowCategory F).obj x = v ↔ x.vertex = v.vertex :=
    ⟨fun h => congrArg Sigma.fst h, fun h => Sigma.ext h (heq_of_eq rfl)⟩
  exact ⟨(Equiv.subtypeEquivRight h).trans (Equiv.sigmaSubtype v.vertex)⟩

/-- **The spaces of morphisms of the cube flow category are permutohedra**, if the second vertex is
below the first one. -/
theorem nonempty_homeomorph_permutohedron {x y : FlowCategory F} (f : x.vertex ⟶ y.vertex) :
    Nonempty (((cubicalFlowCategory F).obj x ⟶ (cubicalFlowCategory F).obj y) ≃ₜ
      permutohedron (dropped x.vertex y.vertex)) :=
  have := uniqueOfSubsingleton
    (pointSheet f : ((cubicalFlowCategory F).obj x).Sheet ((cubicalFlowCategory F).obj y))
  ⟨Homeomorph.uniqueProd _ _⟩

/-- For the constant diagram of a one-point set the functor is the identity functor of the cube flow
category. -/
theorem cubicalFlowCategory_pointDiagram (n : ℕ) :
    cubicalFlowCategory (pointDiagram.{u} n) = EnrichedFunctor.id TopCat.{u} _ :=
  rfl

/-- The projection of the product of a discrete space and a space is a covering. -/
theorem isCoveringMap_snd (I X : Type*) [TopologicalSpace I] [DiscreteTopology I]
    [TopologicalSpace X] : IsCoveringMap (Prod.snd : I × X → X) := fun _ =>
  IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
    ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ,
      (Homeomorph.Set.univ _).trans ((Homeomorph.prodComm I X).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (.refl I))), fun _ => rfl⟩

/-- **The functor to the cube flow category is a covering** on every space of morphisms. -/
theorem isCoveringMap_map (x y : FlowCategory F) :
    IsCoveringMap ((cubicalFlowCategory F).map x y) := by
  rcases isEmpty_or_nonempty (x ⟶ y) with h | ⟨⟨f⟩⟩
  · exact @IsCoveringMap.of_isEmpty _ _ _ _ _ h
  · let S := ((cubicalFlowCategory F).obj x).Sheet ((cubicalFlowCategory F).obj y)
    have : Unique S := uniqueOfSubsingleton (pointSheet f.1.1)
    let P := permutohedron (dropped x.vertex y.vertex)
    have h : ((cubicalFlowCategory F).map x y : x.Sheet y × P → S × P) =
        (Homeomorph.uniqueProd S P).symm ∘ Prod.snd :=
      funext fun g => Prod.ext (Subsingleton.elim _ _) rfl
    exact h ▸ (isCoveringMap_snd (x.Sheet y) P).homeomorph_comp (Homeomorph.uniqueProd S P).symm

/-- **The sheets are the elements of the correspondence**: over every morphism from the vertex of
`x` to the vertex of `y` there is one morphism from `x` to `y` for every element with the source `x`
and the target `y`. -/
theorem card_fibre {x y : FlowCategory F} (f : x.vertex ⟶ y.vertex)
    (g : (cubicalFlowCategory F).obj x ⟶ (cubicalFlowCategory F).obj y) :
    Nat.card {h : x ⟶ y // (cubicalFlowCategory F).map x y h = g} =
      Nat.card {a : (F.map f.toLoc).carrier //
        (F.map f.toLoc).source a = x.element ∧ (F.map f.toLoc).target a = y.element} := by
  obtain ⟨⟨f⟩⟩ := f
  exact Nat.card_congr
    { toFun := fun h => h.1.1.2
      invFun := fun a => ⟨(⟨⟨⟨f⟩⟩, a⟩, g.2), Prod.ext (Subsingleton.elim _ _) rfl⟩
      left_inv := fun h => Subtype.ext (Prod.ext rfl (congrArg Prod.snd h.2).symm)
      right_inv := fun _ => rfl }

/-- There is no morphism from `x` to `y` if a coordinate of the cube is smaller at `x`. -/
theorem isEmpty_hom {x y : FlowCategory F} {i : Fin n}
    (h : ((cubicalFlowCategory F).obj x).vertex.vertex i <
      ((cubicalFlowCategory F).obj y).vertex.vertex i) : IsEmpty (x ⟶ y) :=
  ⟨fun f => (f.1.1.down.down i).not_gt h⟩

/-- **The only morphisms over identities are identities.** -/
theorem eq_id_of_obj_eq {x y : FlowCategory F} (f : x ⟶ y)
    (h : (cubicalFlowCategory F).obj x = (cubicalFlowCategory F).obj y) :
    (⟨y, f⟩ : Σ y : FlowCategory F, x ⟶ y) = ⟨x, 𝟙 x⟩ := by
  obtain ⟨v, a⟩ := x
  obtain ⟨w, b⟩ := y
  obtain rfl : v = w := congrArg Sigma.fst h
  obtain ⟨⟨⟨⟨_⟩⟩, s, hs, hs'⟩, p⟩ := f
  have h₁ := Burnside.mapId_source F v s
  have h₂ := (F.mapId ⟨v⟩).target_comm a
  have h₃ : (F.mapId ⟨v⟩).toEquiv a = s := (congrArg _ hs.symm).trans h₁
  rw [h₃] at h₂
  obtain rfl : b = a := hs'.symm.trans h₂
  have hp : p = (𝟙 (FlowCategory.mk v b) : FlowCategory.mk v b ⟶ FlowCategory.mk v b).2 :=
    Subtype.ext (funext fun i => p.2.1 i (by
      rw [dropped_self]
      exact notMem_empty i))
  exact congrArg (Sigma.mk _) (Prod.ext (Sheet.mk_eq_mk h₃.symm) hp)

/-- **Composites lift uniquely**: if the image of a morphism is a composite through `z`, then the
morphism is a composite of two morphisms through an object over `z`, in exactly one way. -/
theorem existsUnique_comp_eq {x y : FlowCategory F} (f : x ⟶ y) {z : CubeFlowCategory.{u} n}
    (h : (cubicalFlowCategory F).obj x ⟶ z) (h' : z ⟶ (cubicalFlowCategory F).obj y)
    (e : h ≫ h' = (cubicalFlowCategory F).map x y f) :
    ∃! q : Σ w : FlowCategory F, (x ⟶ w) × (w ⟶ y),
      (cubicalFlowCategory F).obj q.1 = z ∧ q.2.1 ≫ q.2.2 = f := by
  obtain ⟨w, k, k', hw, hk⟩ := exists_comp_eq_of_toCube f h h' e
  refine ⟨⟨w, k, k'⟩, ⟨Sigma.ext hw (heq_of_eq rfl), hk⟩, fun q hq => ?_⟩
  refine comp_inj q.2.1 q.2.2 k k' ?_ (hq.2.trans hk.symm)
  rw [hw, ← hq.1]
  rfl

/-- **The faces of a permutohedron**: a morphism of the cube flow category is a composite through a
vertex with `i` ones if and only if its point lies in the facet of a set of coordinates of the right
size. -/
theorem exists_comp_iff {x y : FlowCategory F} (f : x ⟶ y) (i : ℕ) :
    (∃ (z : CubeFlowCategory.{u} n) (h : (cubicalFlowCategory F).obj x ⟶ z)
        (h' : z ⟶ (cubicalFlowCategory F).obj y),
        z.vertex.weight = i ∧ h ≫ h' = (cubicalFlowCategory F).map x y f) ↔
      ∃ T ⊆ dropped x.vertex y.vertex, T.card + y.vertex.weight = i ∧
        ∑ j ∈ T, (f.2 : Fin n → ℝ) j = T.card * (T.card + 1) / 2 := by
  constructor
  · rintro ⟨z, h, h', rfl, e⟩
    refine ⟨dropped z.vertex y.vertex,
      subset_union_right.trans_eq (dropped_union_dropped h.1.1 h'.1.1),
      card_dropped_add_weight h'.1.1, ?_⟩
    have he : (f.2 : Fin n → ℝ) = (h ≫ h').2 := by
      rw [e]
      rfl
    rw [he]
    exact sum_glue (disjoint_dropped _ _ _) h'.2.2
  · rintro ⟨T, hT, rfl, hs⟩
    let v : Burnside.Cube n := ⟨fun j => y.vertex.vertex j || decide (j ∈ T)⟩
    have a : x.vertex ⟶ v := ⟨⟨fun j => by
      have h₁ := f.1.1.down.down j
      have h₂ : j ∈ T → y.vertex.vertex j < x.vertex.vertex j := fun hj =>
        (mem_filter.mp (hT hj)).2
      change (y.vertex.vertex j || decide (j ∈ T)) ≤ _
      by_cases hj : j ∈ T
      · have h₃ := h₂ hj
        rw [decide_eq_true hj]
        generalize x.vertex.vertex j = s at h₃ ⊢
        generalize y.vertex.vertex j = t at h₃ ⊢
        revert s t
        decide
      · rwa [decide_eq_false hj, Bool.or_false]⟩⟩
    have c : v ⟶ y.vertex := ⟨⟨fun j => Bool.left_le_or _ _⟩⟩
    have hv : dropped v y.vertex = T := by
      ext j
      refine mem_filter.trans ?_
      rw [and_iff_right (mem_univ j)]
      change y.vertex.vertex j < (y.vertex.vertex j || decide (j ∈ T)) ↔ _
      by_cases hj : j ∈ T
      · have h₂ := (mem_filter.mp (hT hj)).2
        rw [decide_eq_true hj, Bool.or_true, iff_true_right hj]
        exact h₂.trans_le le_top
      · rw [decide_eq_false hj, Bool.or_false, iff_false_right hj]
        exact lt_irrefl _
    obtain ⟨p, hp, q, hq, e⟩ := exists_glue_eq (x := f.2) (disjoint_dropped x.vertex v y.vertex)
      (by rw [dropped_union_dropped a c]; exact f.2.2) (by rw [hv]; exact hs)
    refine ⟨mk v PUnit.unit, (pointSheet a, ⟨p, hp⟩), (pointSheet c, ⟨q, hq⟩), ?_,
      Prod.ext (Subsingleton.elim _ _) (Subtype.ext e)⟩
    rw [← card_dropped_add_weight c, hv]

/-- The permutohedron on one coordinate is the point `1`. -/
theorem apply_eq_one {S : Finset (Fin n)} {x : Fin n → ℝ} {i : Fin n} (hx : x ∈ permutohedron S)
    (h : S = {i}) : x i = 1 := by
  subst h
  have := hx.2.1
  rw [sum_singleton, card_singleton] at this
  norm_num [this]

/-- **A composite of three edges**: on the way from `(1, 1, 1)` to `(1, 1, 0)`, `(0, 1, 0)` and
`(0, 0, 0)` the third coordinate is lowered first, then the first one and then the second one, and
the composite is the vertex `(2, 1, 3)` of the hexagon. -/
theorem map_comp_edges {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 3))
    Burnside.FiniteSet.{u}} {x y z w : FlowCategory F} (hx : x.vertex = ⟨![true, true, true]⟩)
    (hy : y.vertex = ⟨![true, true, false]⟩) (hz : z.vertex = ⟨![false, true, false]⟩)
    (hw : w.vertex = ⟨![false, false, false]⟩) (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w) :
    (((cubicalFlowCategory F).map x w (f ≫ g ≫ h)).2 : Fin 3 → ℝ) = ![2, 1, 3] := by
  have d₁ : dropped x.vertex y.vertex = {2} := by
    rw [hx, hy]
    decide
  have d₂ : dropped y.vertex z.vertex = {0} := by
    rw [hy, hz]
    decide
  have d₃ : dropped z.vertex w.vertex = {1} := by
    rw [hz, hw]
    decide
  have d₄ : dropped y.vertex w.vertex = {0, 1} := by
    rw [hy, hw]
    decide
  have hf := apply_eq_one f.2.2 d₁
  have hg := apply_eq_one g.2.2 d₂
  have hh := apply_eq_one h.2.2 d₃
  change glue _ _ (f.2 : Fin 3 → ℝ) (glue _ _ (g.2 : Fin 3 → ℝ) h.2) = _
  generalize (f.2 : Fin 3 → ℝ) = p at hf ⊢
  generalize (g.2 : Fin 3 → ℝ) = q at hg ⊢
  generalize (h.2 : Fin 3 → ℝ) = r at hh ⊢
  rw [d₁, d₂, d₃, d₄]
  unfold glue
  funext i
  match i with
  | 0 =>
    rw [if_neg (by decide), if_pos (by decide), hg]
    norm_num
  | 1 =>
    rw [if_neg (by decide), if_neg (by decide), hh]
    norm_num
  | 2 =>
    rw [if_pos (by decide), hf, card_pair (by decide)]
    change (1 + ((2 : ℕ) : ℝ)) = 3
    norm_num

/-- **The flow category of a simplicial complex** with `n` vertices: there is a diagram on the cube
whose flow category has the simplices as objects. The functor to the cube flow category sends a
simplex to the vertex of the cube with ones at the vertices of the simplex, and it is a
homeomorphism on every space of morphisms. -/
theorem exists_equiv_faces (K : PreAbstractSimplicialComplex (Fin n)) :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{0})
      (e : FlowCategory F ≃ K.faces),
      (∀ x i, ((cubicalFlowCategory F).obj x).vertex.vertex i = true ↔ i ∈ (e x).1) ∧
        ∀ x y, IsHomeomorph ((cubicalFlowCategory F).map x y) := by
  let S (v : Burnside.Cube n) : Finset (Fin n) := {i | v.vertex i = true}
  have hS (v : Burnside.Cube n) (i : Fin n) : i ∈ S v ↔ v.vertex i = true := mem_filter_univ i
  have hS' {v w : Burnside.Cube n} (f : v ⟶ w) : S w ⊆ S v := fun i => by
    rw [hS, hS]
    exact Bool.le_iff_imp.1 (f.down.down i)
  have hP : Burnside.IsConvexFamily (pointDiagram.{0} n) fun v => {_p | S v ∈ K.faces} :=
    fun u v w f g _ _ _ hu hw =>
      (K.isRelLowerSet_faces hu).2 (hS' f) ((K.isRelLowerSet_faces hw).1.mono (hS' g))
  let F := Burnside.restrict (pointDiagram.{0} n) _ hP
  have hF (v : Burnside.Cube n) : Subsingleton (F.obj ⟨v⟩).carrier :=
    inferInstanceAs (Subsingleton {p : PUnit // S v ∈ K.faces})
  let e : FlowCategory F ≃ K.faces := .ofBijective (fun x => ⟨S x.vertex, x.element.2⟩) <| by
    refine ⟨fun ⟨⟨v⟩, a⟩ ⟨⟨w⟩, b⟩ h => ?_, fun s => ?_⟩
    · obtain rfl : v = w := funext fun i => Bool.eq_iff_iff.2 <| by
        have := Finset.ext_iff.1 (congrArg Subtype.val h) i
        rwa [hS, hS] at this
      exact congrArg (Sigma.mk _) (Subsingleton.elim a b)
    · have hs : S ⟨fun i => decide (i ∈ s.1)⟩ = s.1 := by
        ext i
        rw [hS, decide_eq_true_iff]
      have hs' : S ⟨fun i => decide (i ∈ s.1)⟩ ∈ K.faces := hs.symm ▸ s.2
      exact ⟨mk ⟨fun i => decide (i ∈ s.1)⟩ ⟨PUnit.unit, hs'⟩, Subtype.ext hs⟩
  refine ⟨F, e, fun x i => (hS _ i).symm, fun x y => ?_⟩
  have h := isCoveringMap_map x y
  refine ⟨h.continuous, h.isOpenMap, fun ⟨⟨⟨⟨_⟩⟩, _⟩, p⟩ ⟨⟨⟨⟨_⟩⟩, _⟩, q⟩ e => ?_, fun g =>
    ⟨(⟨g.1.1, ⟨PUnit.unit, x.element.2, y.element.2⟩, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩, g.2), Prod.ext (Subsingleton.elim _ _) rfl⟩⟩
  exact Prod.ext (Sheet.mk_eq_mk (Subtype.ext rfl)) (Prod.mk.inj e).2

/-- Morphisms that are joined by a path lie in one sheet. -/
theorem fst_eq_of_joined {x y : FlowCategory F} {f g : x ⟶ y} : Joined f g → f.1 = g.1
  | ⟨γ⟩ =>
    have h : Continuous fun t => (γ t).1 := continuous_fst.comp γ.continuous
    (congrArg Prod.fst γ.source).symm.trans (((inferInstance :
      PreconnectedSpace unitInterval).constant h).trans (congrArg Prod.fst γ.target))

/-- **The Khovanov flow category**: for every oriented link diagram there is a diagram on the cube
whose flow category has the Khovanov generators as objects, each over the vertex of its state. Over
a morphism along an edge of the cube there is one morphism if the Khovanov differential has a
coefficient there, and none otherwise. On a face of the cube with a ladybug configuration, two
composites through different vertices are joined by a path only if the generators in the middle
carry equal labels on matched circles. -/
theorem exists_equiv_enhancedState (D : Diagram.PD) (o : D.Orientation) :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
        Burnside.FiniteSet.{0}) (e : FlowCategory F ≃ KhovanovB.EnhancedState D),
      (∀ x, ((cubicalFlowCategory F).obj x).vertex = ⟨(e x).state⟩) ∧
      (∀ x y : FlowCategory F, x.vertex.weight = y.vertex.weight + 1 →
        ∀ g : (cubicalFlowCategory F).obj x ⟶ (cubicalFlowCategory F).obj y,
          Nat.card {f : x ⟶ y // (cubicalFlowCategory F).map x y f = g} =
            if KhovanovB.differentialCoeff D (e x) (e y) = 0 then 0 else 1) ∧
      ∀ (s : D.State) (a b : D.Crossing), KhovanovB.IsLadybug D s a b →
        ∀ {x y z w : FlowCategory F} (f : x ⟶ z) (f' : z ⟶ y) (g : x ⟶ w) (g' : w ⟶ y) l l',
          (e x).state = Function.update (Function.update s a true) b true → (e y).state = s →
          e z = ⟨Function.update s a true, l⟩ → e w = ⟨Function.update s b true, l'⟩ →
          Joined (f ≫ f') (g ≫ g') →
          ∀ Z Z', KhovanovB.LadybugMatched D s a b Z Z' → l Z = l' Z' := by
  obtain ⟨F, e, he, he'⟩ := KhovanovB.exists_isBurnsideFunctor D o Set.univ
  refine ⟨F, {
    toFun := fun x => ⟨x.vertex.vertex, (e x.vertex.vertex x.element).1⟩
    invFun := fun z => mk ⟨z.state⟩ ((e z.state).symm ⟨z.label, trivial⟩)
    left_inv := fun x => congrArg (Sigma.mk _) ((e _).symm_apply_apply _)
    right_inv := fun z => congrArg (KhovanovB.EnhancedState.mk _)
      (congrArg Subtype.val ((e _).apply_symm_apply _)) }, fun _ => rfl, ?_, ?_⟩
  · rintro ⟨⟨s'⟩, a⟩ ⟨⟨s⟩, b⟩ h g
    have f : (⟨s'⟩ : Burnside.Cube D.numCrossings) ⟶ ⟨s⟩ := g.1.1
    obtain ⟨c, hc⟩ := card_eq_one.mp (Nat.add_right_cancel
      ((card_dropped_add_weight f).trans (h.trans (add_comm _ _))))
    have hi (i : D.Crossing) : s i < s' i ↔ i = c := by
      rw [← mem_singleton, ← hc, dropped, mem_filter_univ]
    have hs := Bool.lt_iff.mp ((hi c).mpr rfl)
    obtain rfl : s' = Function.update s c true := funext fun i => by
      by_cases h' : i = c
      · rw [h', Function.update_self, hs.2]
      · rw [Function.update_of_ne h']
        exact le_antisymm (not_lt.mp fun h => h' ((hi i).mp h)) (f.down.down i)
    exact (card_fibre (x := mk _ a) (y := mk _ b) g.1.1 g).trans (he s c hs.1 _ a b)
  · intro s a b h x y z w f f' g g' l l' hx hy hz hw hj Z Z' hZ
    have hs := fst_eq_of_joined hj
    obtain ⟨⟨x⟩, x'⟩ := x
    obtain ⟨⟨y⟩, y'⟩ := y
    obtain ⟨⟨z⟩, z'⟩ := z
    obtain ⟨⟨w⟩, w'⟩ := w
    obtain rfl : x = _ := hx
    obtain rfl : y = _ := hy
    obtain ⟨rfl, hl⟩ := KhovanovB.EnhancedState.mk.inj hz
    obtain ⟨rfl, hl'⟩ := KhovanovB.EnhancedState.mk.inj hw
    obtain rfl := eq_of_heq hl
    obtain rfl := eq_of_heq hl'
    have h₁ := he' y a b h f.1.1.toLoc f'.1.1.toLoc g.1.1.toLoc g'.1.1.toLoc
      ⟨(f'.1.2.1, f.1.2.1), f.1.2.2.2.trans f'.1.2.2.1.symm⟩
      ⟨(g'.1.2.1, g.1.2.1), g.1.2.2.2.trans g'.1.2.2.1.symm⟩
      (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hs).2)) Z Z' hZ
    rwa [f.1.2.2.2, g.1.2.2.2] at h₁

end StatementNotions.FlowCategorySanity
