import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree

/-!
# Maps of collared sets

A map which carries a collared set into one below it, fibre by fibre, and the complement into the
complement gives a map of their trees. If no two edges at one vertex go to one edge, up to a
further map of the vertices, this map is injective up to it: the image of a path would be a walk in
a tree that never turns back.

## Main definitions

* `Canon.Piece.map`: the map of pieces.

## Main results

* `Canon.injective_hom_of_injOn_neighbours`: maps to trees without folds are injective.
* `Canon.TwoSidedCut.apply_eq_of_map_compl_eq`: maps of collared sets without folds.
-/

noncomputable section

open Set Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

/-- A map of a connected graph to an acyclic one that carries neighbours to neighbours and never
two neighbours of one vertex to one is injective. -/
theorem injective_hom_of_injOn_neighbours {V W : Type*} {G : SimpleGraph V}
    {T : SimpleGraph W} (hG : G.Connected) (hT : T.IsAcyclic) (f : G →g T)
    (hf : ∀ ⦃u v w⦄, G.Adj v u → G.Adj v w → f u = f w → u = w) : Function.Injective f := by
  classical
  suffices key : ∀ {u w} (p : G.Walk u w), p.IsPath → (p.map f).IsPath by
    intro u w h
    obtain ⟨p, hp⟩ := (hG.preconnected u w).exists_isPath
    have hq := key p hp
    refine p.eq_of_length_eq_zero ?_
    have h' : ((p.map f).copy rfl h.symm).IsPath :=
      (SimpleGraph.Walk.isPath_copy _ _ _).2 hq
    have h0 := (SimpleGraph.Walk.isPath_iff_nil.1 h')
    simpa using SimpleGraph.Walk.length_eq_zero_iff.2 h0
  intro u w p
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    intro hp
    rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.cons_isPath_iff]
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have hq := ih hp.1
    refine ⟨hq, fun hmem => ?_⟩
    -- the part of the image up to the repeated vertex is the edge itself
    have h1 : (q.map f).takeUntil _ hmem = .cons (f.map_adj hab).symm .nil :=
      congrArg Subtype.val ((hT.subsingleton_path _ _).elim
      ⟨(q.map f).takeUntil _ hmem, hq.takeUntil hmem⟩
      ⟨.cons (f.map_adj hab).symm .nil, by simpa using (f.map_adj hab).symm.ne⟩)
    have hlen : ((q.map f).takeUntil _ hmem).length = 1 := by rw [h1]; rfl
    have hpos : 1 ≤ q.length := by
      simpa [hlen] using (q.map f).length_takeUntil_le_length hmem
    have hd : f (q.getVert 1) = f a := by
      rw [← SimpleGraph.Walk.getVert_map, ← SimpleGraph.Walk.getVert_takeUntil hmem hlen.ge, h1]
      rfl
    have had : G.Adj b (q.getVert 1) := by
      simpa using q.adj_getVert_succ (i := 0) hpos
    exact hp.2 (hf had hab.symm hd ▸ q.getVert_mem_support 1)

/-- A map carries pieces over one set to pieces over a set that holds its image. -/
def Piece.map {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {x₀ : X} {A : Set X}
    {B : Set M} (f : C(X, M)) (hf : MapsTo f A B) : Piece x₀ A → Piece (f x₀) B :=
  _root_.Quotient.map (fun a => ⟨⟨f a.1, hf a.1.2⟩, a.2.map f⟩) fun a b ⟨η, h⟩ => by
    refine ⟨η.map (continuous_induced_rng.2 (f.continuous.comp continuous_subtype_val)
      : Continuous fun z : A => (⟨f z, hf z.2⟩ : B)), ?_⟩
    show b.2.map f = _
    rw [h]
    generalize a.2 = q
    induction q using Path.Homotopic.Quotient.ind with | mk l => ?_
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
      Path.Homotopic.Quotient.mk_trans]
    rfl

theorem Piece.map_of {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {x₀ : X} {A : Set X}
    {B : Set M} (f : C(X, M)) (hf : MapsTo f A B) {x : X} (hx : x ∈ A) (p : Quotient x₀ x) :
    Piece.map f hf (Piece.of hx p) = Piece.of (hf hx) (p.map f) :=
  rfl

namespace TwoSidedCut

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] (D : TwoSidedCut X)
  (C : TwoSidedCut M) (f : C(X, M)) {x₀ : X}

/-- The map commutes with the ends. -/
theorem map_side (hS : MapsTo f D.surface C.surface)
    (hc : MapsTo f D.surfaceᶜ C.surfaceᶜ)
    (hcol : ∀ (s : D.surface) t, f (D.collar (s, t)) = C.collar (⟨f s, hS s.2⟩, t)) {a : ℝ}
    (ha : a ≠ 0) (e : Piece x₀ D.surface) :
    Piece.map f hc (D.side ha e) = C.side ha (Piece.map f hS e) := by
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  rw [side_of, Piece.map_of, Piece.map_of, side_of]
  have key : (p.trans (D.out ⟨x, hx⟩ a)).map f =
      ((p.map f).trans (C.out ⟨f x, hS hx⟩ a)).cast rfl (hcol ⟨x, hx⟩ a) := by
    induction p using Path.Homotopic.Quotient.ind with | mk q => ?_
    rw [D.out_eq, C.out_eq, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg qmk (Path.ext (funext fun u => ?_))
    simp only [Path.map_coe, Path.cast_coe, Function.comp_apply, Path.trans_apply]
    split_ifs
    · rfl
    · simp [fibrePath_apply, hcol]
  rw [key]
  exact Piece.of_cast _ _ _ _

variable [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] [T2Space M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M]

/-- Let a map of collared sets factor, on the pieces of the complement, through a map `q` such
that edges with one image and one end in common under `q` have both ends in common. Then pieces
with one image have one value under `q`. -/
theorem apply_eq_of_map_compl_eq
    (hlocX : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hlocM : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hS : MapsTo f D.surface C.surface) (hc : MapsTo f D.surfaceᶜ C.surfaceᶜ)
    (hcol : ∀ (s : D.surface) t, f (D.collar (s, t)) = C.collar (⟨f s, hS s.2⟩, t))
    {V : Type*} (q : Piece x₀ D.surfaceᶜ → V)
    (hq : ∀ u v, q u = q v → Piece.map f hc u = Piece.map f hc v)
    (hfold : ∀ e e' : Piece x₀ D.surface, Piece.map f hS e = Piece.map f hS e' →
      q (D.minus e) = q (D.minus e') ∨ q (D.plus e) = q (D.plus e') →
        q (D.minus e) = q (D.minus e') ∧ q (D.plus e) = q (D.plus e'))
    {u v : Piece x₀ D.surfaceᶜ} (h : Piece.map f hc u = Piece.map f hc v) : q u = q v := by
  have hm : ∀ e : Piece x₀ D.surface,
      Piece.map f hc (D.minus e) = C.minus (Piece.map f hS e) ∧
        Piece.map f hc (D.plus e) = C.plus (Piece.map f hS e) :=
    fun e => ⟨D.map_side C f hS hc hcol _ e, D.map_side C f hS hc hcol _ e⟩
  let g : range q → Piece (f x₀) C.surfaceᶜ := fun a => Piece.map f hc a.2.choose
  have hg : ∀ w, g (rangeFactorization q w) = Piece.map f hc w := fun w =>
    hq _ _ (rangeFactorization q w).2.choose_spec
  let G : SimpleGraph (range q) := SimpleGraph.fromRel fun a b =>
    ∃ e, rangeFactorization q (D.minus e) = a ∧ rangeFactorization q (D.plus e) = b
  have hadj : ∀ e, G.Adj (rangeFactorization q (D.minus e))
      (rangeFactorization q (D.plus e)) := fun e => by
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun he => ?_, .inl ⟨e, rfl, rfl⟩⟩
    have := congrArg g he
    rw [hg, hg, (hm e).1, (hm e).2] at this
    exact C.minus_ne_plus_self hlocM _ this
  let P : D.graph x₀ →g G :=
    ⟨rangeFactorization q, fun {a b} hab => by
      rcases (D.graph_adj_iff hlocX).1 hab with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      exacts [hadj e, (hadj e).symm]⟩
  let F : G →g C.graph (f x₀) :=
    ⟨g, fun {a b} hab => by
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
        rw [hg, hg, (hm e).1, (hm e).2]
      exacts [C.adj_ends hlocM _, (C.adj_ends hlocM _).symm]⟩
  have hinj : Function.Injective F := by
    refine injective_hom_of_injOn_neighbours
      ((D.isTree_graph hlocX).connected.map (f := P) rangeFactorization_surjective)
      (C.isTree_graph hlocM).isAcyclic F fun a b c ha hc' h => ?_
    change g a = g c at h
    have hfold' : ∀ e e', Piece.map f hS e = Piece.map f hS e' →
        (rangeFactorization q (D.minus e) = rangeFactorization q (D.minus e') ∨
          rangeFactorization q (D.plus e) = rangeFactorization q (D.plus e')) →
        rangeFactorization q (D.minus e) = rangeFactorization q (D.minus e') ∧
          rangeFactorization q (D.plus e) = rangeFactorization q (D.plus e') := fun e e' h1 h2 => by
      obtain ⟨h3, h4⟩ := hfold e e' h1
        (h2.imp (congrArg Subtype.val) (congrArg Subtype.val))
      exact ⟨Subtype.ext h3, Subtype.ext h4⟩
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 ha).2 with ⟨e, he, rfl⟩ | ⟨e, rfl, he⟩ <;>
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 hc').2 with ⟨e', he', rfl⟩ | ⟨e', rfl, he'⟩
    · rw [hg, hg, (hm e).2, (hm e').2] at h
      exact (hfold' e e' (C.ends_injective hlocM
        (by rw [← (hm e).1, ← (hm e').1, ← hg, ← hg, he, he']) h)
          (.inl (he.trans he'.symm))).2
    · rw [hg, hg, (hm e).2, (hm e').1] at h
      exact (C.minus_ne_plus hlocM _ _
        ⟨by rw [← (hm e).1, ← (hm e').2, ← hg, ← hg, he, he'], h⟩).elim
    · rw [hg, hg, (hm e).1, (hm e').2] at h
      exact (C.minus_ne_plus hlocM _ _
        ⟨h, by rw [← (hm e).2, ← (hm e').1, ← hg, ← hg, he, he']⟩).elim
    · rw [hg, hg, (hm e).1, (hm e').1] at h
      exact (hfold' e e' (C.ends_injective hlocM h
        (by rw [← (hm e).2, ← (hm e').2, ← hg, ← hg, he, he']))
          (.inr (he.trans he'.symm))).1
  exact congrArg Subtype.val (hinj (a₁ := rangeFactorization q u) (a₂ := rangeFactorization q v)
    (show g _ = g _ by rw [hg, hg, h]))

end TwoSidedCut

end Canon

end
