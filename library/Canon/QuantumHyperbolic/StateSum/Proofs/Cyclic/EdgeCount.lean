/-
The edges, vertices and tetrahedra of a complex with an integral charge.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Edges
import Canon.RelativeModular.Spherical.StateSum.Proofs.Steps.PillowLinks
import Canon.RelativeModular.Spherical.StateSum.Proofs.ToTetComplex
import Canon.QuantumHyperbolic.DTriangulation

/-!
# Counting edges by an integral charge

Where integral charges exist and two edges of the link end at every vertex, there are as many
edges as vertices and tetrahedra together. The complex of an H-triangulation satisfies the second
condition, and its corners at one vertex are joined by gluings.

## Main results

* `SpineCalculus.TetComplex.card_edge_eq`: the count for a complex with an integral charge.
* `SpineCalculus.hasConnectedStars_toTetComplex`: stars of the complex of an H-triangulation.
* `SpineCalculus.card_edge_toTetComplex`: the count for an H-triangulation with an integral charge.
-/

noncomputable section

open Finset TuraevViro QuantumHyperbolic
open scoped Classical Manifold

namespace SpineCalculus

namespace TetComplex

variable {K : TetComplex}

/-- Two edges of the link at each vertex and an integral charge give as many edges as vertices and
tetrahedra. -/
theorem card_edge_eq (c : K.Tet → Fin 4 → Fin 4 → ℤ) (hsymm : ∀ t a b, a ≠ b → c t b a = c t a b)
    (hone : ∀ t a, ∑ b ∈ univ.erase a, c t a b = 1)
    (htot : ∀ e, K.edgeTotal c e = if e ∈ K.link then 0 else 2)
    (h2 : ∀ v, (univ.filter fun e => e ∈ K.link ∧ v ∈ K.ends e).card = 2) :
    Fintype.card K.Edge = Fintype.card K.Vertex + Fintype.card K.Tet := by
  have hlink : (univ.filter (· ∈ K.link)).card = Fintype.card K.Vertex := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ.filter (· ∈ K.link))
      (t := (univ : Finset K.Vertex)) (fun e v => v ∈ K.ends e)
    have hA : ∀ e ∈ univ.filter (· ∈ K.link),
        ((univ : Finset K.Vertex).bipartiteAbove (fun e v => v ∈ K.ends e) e).card = 2 := by
      intro e _
      obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
      rw [bipartiteAbove, K.ends_edge t a b hab,
        show univ.filter (fun v => v ∈ s(K.vertex t a, K.vertex t b)) =
          {K.vertex t a, K.vertex t b} by ext v; simp]
      exact card_pair ((K.vertex_injective t).ne hab)
    have hB : ∀ v ∈ (univ : Finset K.Vertex),
        ((univ.filter (· ∈ K.link)).bipartiteBelow (fun e v => v ∈ K.ends e) v).card = 2 := by
      intro v _
      refine Eq.trans (congrArg card ?_) (h2 v)
      ext e
      simp [bipartiteBelow]
    rw [sum_congr rfl hA, sum_congr rfl hB] at h
    simp only [sum_const, smul_eq_mul, card_univ] at h
    omega
  have hsum : ∀ t, ∑ p ∈ univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2), c t p.1 p.2 = 2 := by
    intro t
    have e : ∀ a b, a ≠ b → c t b a = c t a b := hsymm t
    have h0 := hone t 0
    have h1 := hone t 1
    have h2 := hone t 2
    have h3 := hone t 3
    rw [sum_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_four, sum_erase_eq_sub] at h0 h1 h2 h3 ⊢
    linarith [e 0 1 (by decide), e 0 2 (by decide), e 0 3 (by decide), e 1 2 (by decide),
      e 1 3 (by decide), e 2 3 (by decide)]
  have htotal : ∑ e, K.edgeTotal c e = 2 * (Fintype.card K.Tet : ℤ) := by
    rw [show ∑ e, K.edgeTotal c e = ∑ x ∈ univ.filter (fun x : K.Tet × Fin 4 × Fin 4 =>
        x.2.1 < x.2.2), c x.1 x.2.1 x.2.2 by
      rw [← sum_fiberwise (univ.filter fun x : K.Tet × Fin 4 × Fin 4 => x.2.1 < x.2.2)
        (fun x => K.edge x.1 x.2.1 x.2.2)]
      simp only [edgeTotal, filter_filter], sum_filter, Fintype.sum_prod_type]
    simp only [sum_filter] at hsum
    simp [hsum, mul_comm]
  simp only [htot, sum_ite, sum_const, smul_zero, zero_add, nsmul_eq_mul] at htotal
  have hcompl := card_filter_add_card_filter_not (s := (univ : Finset K.Edge)) (· ∈ K.link)
  rw [card_univ] at hcompl
  omega

end TetComplex

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {L : Set M} {H : HTriangulation M L}
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}
  (hπ : H.tri.IsPositiveNumbering o π)

/-- Every vertex of the complex of an H-triangulation is a vertex of a tetrahedron. -/
theorem exists_vertex_toTetComplex (v : (toTetComplex H hπ).Vertex) :
    ∃ t a, (toTetComplex H hπ).vertex t a = v := by
  obtain ⟨p, ⟨t, a⟩, rfl⟩ := v
  exact ⟨t, (π t).symm a, Subtype.ext (congrArg (cornerPoint H.quasiRegular t)
    ((π t).apply_symm_apply a))⟩

/-- In the complex of an H-triangulation the corners at one vertex are joined by gluings. -/
theorem hasConnectedStars_toTetComplex : (toTetComplex H hπ).HasConnectedStars := by
  intro x y h
  let R := fun x y : H.tri.Tet × Fin 4 => ∃ f,
    x.1 = ((toTetComplex H hπ).side (f, false)).1 ∧
      x.2 ≠ ((toTetComplex H hπ).side (f, false)).2 ∧
        y = (((toTetComplex H hπ).side (f, true)).1, (toTetComplex H hπ).perm f x.2)
  let S : (Σ t : H.tri.Tet, TuraevViro.truncatedTetrahedron (H.tri.ideal t)) → Prop := fun p =>
    ∃ i, (p.2 : Fin 4 → ℝ) = Pi.single (π p.1 i) 1 ∧ Relation.EqvGen R x (p.1, i)
  have step : ∀ p q, GlueStep H.tri.side H.tri.perm H.tri.ideal p q → (S p ↔ S q) := by
    rintro ⟨t, u⟩ ⟨t', w⟩ ⟨f, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    subst h1 h3
    have key : ∀ i, (u : Fin 4 → ℝ) = Pi.single (π (H.tri.side (f, false)).1 i) 1 →
        ∀ j, π (H.tri.side (f, true)).1 j = H.tri.perm f (π (H.tri.side (f, false)).1 i) →
          R ((H.tri.side (f, false)).1, i) ((H.tri.side (f, true)).1, j) := by
      intro i hu j hj
      refine ⟨f, rfl, fun e => ?_, Prod.ext rfl ?_⟩
      · rw [hu, show π (H.tri.side (f, false)).1 i = (H.tri.side (f, false)).2 by
          rw [show i = _ from e]; simp [numberedSide]] at h2
        simp at h2
      · show j = _
        simp [Equiv.Perm.mul_def, ← hj]
    constructor
    · rintro ⟨i, hu, hr⟩
      refine ⟨(π _).symm (H.tri.perm f (π _ i)), ?_,
        hr.trans _ _ _ (.rel _ _ (key i hu _ ((π _).apply_symm_apply _)))⟩
      funext k
      rw [h4, Function.comp_apply, hu]
      simp [Pi.single_apply, Equiv.symm_apply_eq]
    · rintro ⟨j, hw, hr⟩
      let i := (π (H.tri.side (f, false)).1).symm
        ((H.tri.perm f).symm (π (H.tri.side (f, true)).1 j))
      have hu : (u : Fin 4 → ℝ) = Pi.single (π (H.tri.side (f, false)).1 i) 1 := funext fun k => by
        have hk := congrFun h4 (H.tri.perm f k)
        rw [hw, Function.comp_apply, Equiv.symm_apply_apply] at hk
        rw [← hk]
        simp [i, Pi.single_apply, Equiv.eq_symm_apply]
      exact ⟨i, hu, hr.trans _ _ _ (.symm _ _ (.rel _ _ (key i hu j (by simp [i]))))⟩
  obtain ⟨i, hi, hr⟩ := (QuotInvariant.iff_of_mk_eq step
    (a := ⟨x.1, simplexPoint H.quasiRegular x.1 ⟨_, single_mem_stdSimplex ℝ (π x.1 x.2)⟩⟩)
    (b := ⟨y.1, simplexPoint H.quasiRegular y.1 ⟨_, single_mem_stdSimplex ℝ (π y.1 y.2)⟩⟩)
    (H.tri.homeo.injective (congrArg Subtype.val h))).1 ⟨x.2, rfl, .refl _⟩
  have he : π y.1 i = π y.1 y.2 := by
    by_contra hne
    have := congrFun hi (π y.1 y.2)
    simp [simplexPoint, Ne.symm hne] at this
  obtain rfl := (π y.1).injective he
  exact hr

/-- Values on the edges of the tetrahedra of an H-triangulation as values between the vertices of
its complex. -/
def chargeBetween (c : H.tri.Tet → TetEdge → ℤ) (π : H.tri.Tet → Equiv.Perm (Fin 4))
    (t : H.tri.Tet) (i j : Fin 4) : ℤ :=
  if h : i ≠ j then c t ⟨{π t i, π t j}, card_pair ((π t).injective.ne h)⟩ else 0

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- The values between two vertices. -/
theorem chargeBetween_eq (c : H.tri.Tet → TetEdge → ℤ) (t : H.tri.Tet) {i j : Fin 4} (h : i ≠ j) :
    chargeBetween c π t i j = c t ⟨{π t i, π t j}, card_pair ((π t).injective.ne h)⟩ :=
  dif_pos h

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- They do not depend on the order of the vertices. -/
theorem chargeBetween_swap (c : H.tri.Tet → TetEdge → ℤ) (t : H.tri.Tet) {i j : Fin 4}
    (h : i ≠ j) : chargeBetween c π t j i = chargeBetween c π t i j := by
  rw [chargeBetween_eq c t h, chargeBetween_eq c t h.symm]
  exact congrArg (c t) (Subtype.ext (pair_comm _ _))

/-- The totals of an integral charge at the edges of the complex. -/
theorem edgeTotal_chargeBetween {c : H.tri.Tet → TetEdge → ℤ}
    (hc : IsIntegralCharge H.tri H.linkEdges c) (e : (toTetComplex H hπ).Edge) :
    (toTetComplex H hπ).edgeTotal (chargeBetween c π) e =
      if e ∈ (toTetComplex H hπ).link then 0 else 2 := by
  have hpair : ∀ (t : H.tri.Tet) i j, i ≠ j →
      ({π t i, π t j} : Finset (Fin 4)).card = 2 := fun t i j h =>
    card_pair ((π t).injective.ne h)
  have he : ∀ (x : H.tri.Tet × Fin 4 × Fin 4) (h : x.2.1 < x.2.2),
      edgeOf H.tri x.1 (π x.1 x.2.1) (π x.1 x.2.2) =
        H.tri.edge x.1 ⟨{π x.1 x.2.1, π x.1 x.2.2}, hpair _ _ _ (ne_of_lt h)⟩ := fun x h =>
    edgeOf_eq ((π x.1).injective.ne (ne_of_lt h))
  refine (sum_bij (fun x hx => ((x.1,
      ⟨{π x.1 x.2.1, π x.1 x.2.2}, hpair _ _ _ (ne_of_lt (mem_filter.1 hx).2.1)⟩) :
        H.tri.Tet × TetEdge))
    (fun x hx => ?_) (fun x hx y hy h => ?_) (fun p hp => ?_)
    fun x hx => dif_pos (ne_of_lt (mem_filter.1 hx).2.1)).trans (hc.2.2.1 e)
  · obtain ⟨-, h, h'⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_univ _, (he x h).symm.trans h'⟩
  · obtain ⟨t, i, j⟩ := x
    obtain ⟨t', i', j'⟩ := y
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    have h' := congrArg (fun s : Finset (Fin 4) => s.image (π t).symm) (congrArg Subtype.val h)
    simp only [image_insert, image_singleton, Equiv.symm_apply_apply] at h'
    have hij : i < j := (mem_filter.1 hx).2.1
    have hij' : i' < j' := (mem_filter.1 hy).2.1
    have pairCases : ∀ a b c d : Fin 4, a < b → c < d → ({a, b} : Finset (Fin 4)) = {c, d} →
        c = a ∧ d = b := by decide
    obtain ⟨rfl, rfl⟩ := pairCases i j i' j' hij hij' h'
    rfl
  · obtain ⟨t, s⟩ := p
    obtain ⟨a, b, hab, hs⟩ := card_eq_two.1 s.2
    wlog hlt : (π t).symm a < (π t).symm b generalizing a b
    · exact this b a hab.symm (hs.trans (pair_comm a b))
        (lt_of_le_of_ne (not_lt.1 hlt) ((π t).symm.injective.ne hab.symm))
    refine ⟨(t, (π t).symm a, (π t).symm b), mem_filter.2 ⟨mem_univ _, hlt, ?_⟩,
      Prod.ext rfl (Subtype.ext (by simp [hs]))⟩
    rw [← (mem_filter.1 hp).2]
    show edgeOf H.tri t (π t ((π t).symm a)) (π t ((π t).symm b)) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, edgeOf_eq hab]
    exact congrArg (H.tri.edge t) (Subtype.ext hs.symm)

/-- An H-triangulation with an integral charge has as many edges as vertices and tetrahedra. -/
theorem card_edge_toTetComplex {c : H.tri.Tet → TetEdge → ℤ}
    (hc : IsIntegralCharge H.tri H.linkEdges c) :
    Fintype.card (toTetComplex H hπ).Edge =
      Fintype.card (toTetComplex H hπ).Vertex + Fintype.card (toTetComplex H hπ).Tet := by
  refine TetComplex.card_edge_eq (chargeBetween c π) (fun t i j hij => chargeBetween_swap c t hij)
    (fun t i => ?_) (edgeTotal_chargeBetween hπ hc) fun v => ?_
  · rw [← hc.2.1 t (π t i)]
    refine sum_bij
      (fun j hj => ⟨{π t i, π t j}, card_pair ((π t).injective.ne (ne_of_mem_erase hj).symm)⟩)
      (fun j _ => by simp) (fun j hj k hk h => ?_) (fun s hs => ?_)
      fun j hj => chargeBetween_eq c t (ne_of_mem_erase hj).symm
    · have h' : π t j ∈ ({π t i, π t k} : Finset (Fin 4)) := (Subtype.mk.inj h) ▸ by simp
      simpa [(ne_of_mem_erase hj), (π t).injective.eq_iff] using h'
    · obtain ⟨a, b, hab, hs'⟩ := card_eq_two.1 s.2
      simp only [mem_filter, mem_univ, true_and, hs', mem_insert, mem_singleton] at hs
      rcases hs with hia | hib
      · exact ⟨(π t).symm b, mem_erase.2 ⟨fun h => hab (by simp [← hia, ← h]), mem_univ _⟩,
          Subtype.ext (by simp [hs', hia])⟩
      · exact ⟨(π t).symm a, mem_erase.2 ⟨fun h => hab (by simp [← hib, ← h]), mem_univ _⟩,
          Subtype.ext (by simp [hs', hib, pair_comm])⟩
  · obtain ⟨p, ⟨t, a⟩, rfl⟩ := v
    rw [← ncard_linkEdges_at H t a, ← Set.ncard_coe_finset]
    refine congrArg Set.ncard (Set.ext fun e => ?_)
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine and_congr Iff.rfl ?_
    rw [← map_vertexEnds H e, Sym2.mem_map]
    constructor
    · exact fun h => ⟨_, h, rfl⟩
    · rintro ⟨w, hw, hwe⟩
      rwa [show w = ⟨_, (t, a), rfl⟩ from Subtype.ext hwe] at hw

end SpineCalculus

end
