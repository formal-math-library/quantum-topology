import Canon.Topology.Knot.FiniteType.GraphBialgebra
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.Maps

noncomputable section

open TensorProduct

namespace SimpleGraph.GraphAlgebra.Sanity

open SimpleGraph

/-- The complete graph on `n` vertices, as a graph class.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
abbrev K (n : ℕ) : IsoClass := IsoClass.mk (⊤ : SimpleGraph (Fin n))

/-- Isomorphic graphs have the same class.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
private lemma mk_congr {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : IsoClass.mk G = IsoClass.mk H :=
  Quotient.sound ⟨(Iso.comap _ H).symm.comp (e.comp (Iso.comap _ G))⟩

/-- Graphs with the same class are isomorphic.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
private lemma iso_of_mk_eq {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : IsoClass.mk G = IsoClass.mk H) : Nonempty (G ≃g H) :=
  ⟨(Iso.comap _ H).comp ((Classical.choice (Quotient.exact h)).comp (Iso.comap _ G).symm)⟩

/-- The class of a complete graph depends only on the number of vertices.
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
private lemma mk_top (W : Type*) [Finite W] :
    IsoClass.mk (⊤ : SimpleGraph W) = K (Nat.card W) :=
  mk_congr (Iso.completeGraph (Finite.equivFin W))

/-- The complete graph on no vertices is the empty graph, the unit.
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
private lemma single_K_zero (R : Type*) [CommRing R] :
    AddMonoidAlgebra.single (K 0) (1 : R) = 1 := by
  rw [AddMonoidAlgebra.one_def]
  congr 1
  exact mk_congr ⟨Equiv.refl _, fun {a} => Fin.elim0 a⟩

/-- `comulTerm` is invariant under isomorphism.
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
private lemma comulTerm_congr (R : Type*) [CommRing R] {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : comulTerm R G = comulTerm R H := by
  have hs : ∀ U : Finset V, ((e.toEquiv.finsetCongr U : Finset W) : Set W) = e '' U :=
    fun U => by
      simp only [Equiv.finsetCongr_apply, Finset.coe_map, Function.Embedding.coeFn_mk,
        RelIso.coe_fn_toEquiv]
  refine Fintype.sum_equiv e.toEquiv.finsetCongr _ _ fun U => ?_
  rw [mk_congr (e.induce (s := (U : Set V)) (t := ↑(e.toEquiv.finsetCongr U))
      (by rw [hs]; exact e.injective.injOn.bijOn_image)),
    mk_congr (e.induce (s := (U : Set V)ᶜ) (t := (↑(e.toEquiv.finsetCongr U))ᶜ)
      (by rw [hs, ← Set.image_compl_eq e.bijective]; exact e.injective.injOn.bijOn_image))]

/-- `δ` on the class of a graph `G` is `comulTerm G`.
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
private lemma comul_single_mk (R : Type*) [CommRing R] {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    comul R (AddMonoidAlgebra.single (IsoClass.mk G) 1) = comulTerm R G := by
  show (AddMonoidAlgebra.basis IsoClass R).constr R _
    ((AddMonoidAlgebra.basis IsoClass R) (IsoClass.mk G)) = _
  refine (Module.Basis.constr_basis _ R _ _).trans ?_
  exact comulTerm_congr R (Iso.comap _ G)

/-- The coproduct of the complete graph `K_n` on a finite type: `δ(K_n) = Σ_j C(n, j) K_j ⊗ K_{n-j}`
(every `j`-subset of the vertices induces `K_j`, its complement `K_{n-j}`).
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
theorem comulTerm_top (R : Type*) [CommRing R] (V : Type*) [Fintype V] [DecidableEq V] :
    comulTerm R (⊤ : SimpleGraph V) = ∑ j ∈ Finset.range (Fintype.card V + 1),
      (Fintype.card V).choose j • (AddMonoidAlgebra.single (K j) (1 : R) ⊗ₜ
        AddMonoidAlgebra.single (K (Fintype.card V - j)) (1 : R)) := by
  have hc : ∀ U : Finset V, Nat.card ((U : Set V)ᶜ : Set V) = Fintype.card V - U.card := by
    intro U
    rw [← Finset.coe_compl, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_compl]
  have hu : ∀ U : Finset V, Nat.card (U : Set V) = U.card := by
    intro U; rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [comulTerm, ← Finset.powerset_univ, ← Finset.card_univ,
    ← Finset.sum_powerset_apply_card (fun j => AddMonoidAlgebra.single (K j) (1 : R) ⊗ₜ
      AddMonoidAlgebra.single (K ((Finset.univ : Finset V).card - j)) (1 : R))]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [induce_top, induce_top, mk_top, mk_top, hu, hc, Finset.card_univ]

/-- A subset on which `G` is complete induces `K_{|U|}`.
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
private lemma mk_induce_top {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (h : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → G.Adj a b) :
    IsoClass.mk (G.induce (U : Set V)) = K U.card := by
  have hG : G.induce (U : Set V) = ⊤ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨fun hab => (top_adj _ _).2 hab.ne,
      fun hab => h a ha b hb fun e => ((top_adj _ _).1 hab) (Subtype.ext e)⟩
  rw [hG, mk_top, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- A subset on which `G` has no edges induces the edgeless graph on `|U|` vertices.
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
private lemma mk_induce_bot {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (h : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b) :
    IsoClass.mk (G.induce (U : Set V)) = IsoClass.mk (⊥ : SimpleGraph (Fin U.card)) := by
  have hG : G.induce (U : Set V) = ⊥ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    exact iff_of_false (h a ha b hb) id
  rw [hG]
  exact mk_congr ⟨(Finite.equivFin _).trans
    (finCongr (by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset])), fun {a b} => iff_of_false id id⟩

/-- The path `P₃` on three vertices, `0 - 1 - 2`.
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
private abbrev P3 : SimpleGraph (Fin 3) := fromEdgeSet {s(0, 1), s(1, 2)}

/-- The adjacency of `P₃`, in decidable form.
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
private lemma P3_adj_iff (a b : Fin 3) :
    P3.Adj a b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.isValue, SimpleGraph.irrefl, zero_ne_one, and_false, and_true,
      Fin.reduceEq, and_self, or_self, Fin.mk_one, fromEdgeSet_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, or_false,
      ne_eq, not_false_eq_true, one_ne_zero, Fin.reduceFinMk, or_true]

/-- A graph is edgeless iff it is `⊥`.
Catalogue: qt-def-lando-s-graph-bialgebra. -/
private lemma eq_bot_iff_forall {V : Type*} (G : SimpleGraph V) :
    G = ⊥ ↔ ∀ a b, ¬G.Adj a b :=
  ⟨fun h a b => h ▸ id, fun h => by ext a b; simp only [h, bot_adj]⟩

/-- Edgelessness is invariant under isomorphism.
Catalogue: qt-def-lando-s-graph-bialgebra. -/
private lemma iso_eq_bot {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G = ⊥ ↔ H = ⊥ := by
  rw [eq_bot_iff_forall, eq_bot_iff_forall]
  exact ⟨fun h a b hab => h (e.symm a) (e.symm b) (e.symm.map_adj_iff.2 hab),
    fun h a b hab => h (e a) (e b) (e.map_adj_iff.2 hab)⟩

/-- `G̃_{uv}` is edgeless iff `G` is, for `u ≠ v`.
Catalogue: qt-def-lando-s-graph-bialgebra. -/
private lemma toggleNbhd_eq_bot_iff {V : Type*} (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    G.toggleNbhd u v = ⊥ ↔ G = ⊥ := by
  have key : ∀ x y, G.Adj x y → (¬∃ w, G.Adj v w ∧ s(u, w) = s(x, y)) →
      (G.toggleNbhd u v).Adj x y := fun x y hxy hn =>
    (fromEdgeSet_adj _).2 ⟨Set.mem_symmDiff.2 (Or.inl ⟨(mem_edgeSet G).2 hxy, hn⟩), hxy.ne⟩
  constructor
  · intro h
    rw [eq_bot_iff_forall] at h ⊢
    intro a b hab
    by_cases hex : ∃ w, G.Adj v w ∧ s(u, w) = s(a, b)
    · obtain ⟨w, hw, hw'⟩ := hex
      refine h v w (key v w hw ?_)
      rintro ⟨w', -, hw''⟩
      rcases Sym2.eq_iff.1 hw'' with ⟨h1, -⟩ | ⟨rfl, -⟩
      · exact huv h1
      · rcases Sym2.eq_iff.1 hw' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab.ne rfl
    · exact h a b (key a b hab hex)
  · rintro rfl
    ext x y
    simp only [toggleNbhd, edgeSet_bot, IsIsolated.bot, IsIsolated.neighborSet_eq_empty,
      Set.image_empty, symmDiff_self, Set.bot_eq_empty, fromEdgeSet_empty, bot_adj]

/-- Every graph class is the class of a graph on some `Fin n`.
Catalogue: qt-def-lando-s-graph-bialgebra. -/
private lemma exists_mk (x : IsoClass) : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), x = IsoClass.mk G :=
  Quotient.inductionOn x fun G => ⟨_, G.2, Quotient.sound ⟨(Iso.comap _ G.2).symm⟩⟩

/-- A disjoint union is edgeless iff both summands are.
Catalogue: qt-def-lando-s-graph-bialgebra. -/
private lemma sum_eq_bot_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    G ⊕g H = ⊥ ↔ G = ⊥ ∧ H = ⊥ := by
  rw [eq_bot_iff_forall, eq_bot_iff_forall, eq_bot_iff_forall]
  exact ⟨fun h => ⟨fun x y => h (.inl x) (.inl y), fun x y => h (.inr x) (.inr y)⟩,
    fun h x y => by
      rcases x with x | x <;> rcases y with y | y <;>
        simp only [sum_adj, h.1, not_false_eq_true, h.2]⟩

/-- The edgeless-graph character `χ(G) = [G has no edges]` of the graph algebra.
Catalogue: qt-def-lando-s-graph-bialgebra. -/
private def edgeless : IsoClass → Prop :=
  Quotient.lift (fun G => G.2 = ⊥) fun _ _ e => propext (iso_eq_bot (Classical.choice e))

/-- `χ` on the class of `G` tests `G = ⊥`.
Catalogue: qt-def-lando-s-graph-bialgebra. -/
private lemma edgeless_mk {V : Type*} [Finite V] (G : SimpleGraph V) :
    edgeless (IsoClass.mk G) ↔ G = ⊥ :=
  iso_eq_bot (Iso.comap _ G)

open Classical in
/-- The edgeless character as a monoid homomorphism.
Catalogue: qt-def-lando-s-graph-bialgebra. -/
private def chi : Multiplicative IsoClass →* ℚ where
  toFun g := if edgeless g.toAdd then 1 else 0
  map_one' := by
    rw [if_pos]
    exact (edgeless_mk (⊥ : SimpleGraph (Fin 0))).2 rfl
  map_mul' a b := by
    obtain ⟨n, G, hG⟩ := exists_mk (Multiplicative.toAdd a)
    obtain ⟨m, H, hH⟩ := exists_mk (Multiplicative.toAdd b)
    have hab : Multiplicative.toAdd (a * b) = IsoClass.mk (G ⊕g H) := by
      rw [toAdd_mul, hG, hH]; exact mk_congr ((Iso.comap _ G).sumCongr (Iso.comap _ H))
    show (if edgeless (Multiplicative.toAdd (a * b)) then (1 : ℚ) else 0) =
      (if edgeless (Multiplicative.toAdd a) then 1 else 0) *
        (if edgeless (Multiplicative.toAdd b) then 1 else 0)
    rw [hab, hG, hH]
    simp only [edgeless_mk, sum_eq_bot_iff]
    by_cases hG' : G = ⊥ <;> by_cases hH' : H = ⊥ <;>
      simp only [hG', hH', and_self, ↓reduceIte, mul_one, and_false, mul_zero, and_true]

/-- The edgeless character as an algebra homomorphism `G → ℚ`.
Catalogue: qt-def-lando-s-graph-bialgebra. -/
private def Phi : GraphAlgebra ℚ →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ IsoClass chi

open Classical in
/-- `Φ(G) = [G = ⊥]`.
Catalogue: qt-def-lando-s-graph-bialgebra. -/
private lemma Phi_single_mk {V : Type*} [Finite V] (G : SimpleGraph V) :
    Phi (AddMonoidAlgebra.single (IsoClass.mk G) 1) = if G = ⊥ then 1 else 0 := by
  rw [Phi, AddMonoidAlgebra.lift_single, one_smul]
  change (if edgeless (IsoClass.mk G) then (1 : ℚ) else 0) = _
  simp only [edgeless_mk]

/-- `Φ` vanishes on the four-term ideal.
Catalogue: qt-def-lando-s-graph-bialgebra. -/
private lemma span_le_ker : Ideal.span (fourTermRelations ℚ) ≤ RingHom.ker Phi := by
  have key : ∀ {W : Type} [Finite W] (A B : SimpleGraph W), (A = ⊥ ↔ B = ⊥) →
      Phi (AddMonoidAlgebra.single (IsoClass.mk A) 1) =
        Phi (AddMonoidAlgebra.single (IsoClass.mk B) 1) := by
    intro W _ A B h
    rw [Phi_single_mk, Phi_single_mk]
    by_cases hA : A = ⊥
    · rw [if_pos hA, if_pos (h.1 hA)]
    · rw [if_neg hA, if_neg (mt h.2 hA)]
  rw [Ideal.span_le]
  rintro x ⟨n, G, u, v, huv, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  simp only [fourTermRelator, map_add, map_sub]
  rw [key (G.toggleNbhd u v) G (toggleNbhd_eq_bot_iff G huv),
    key ((G.toggleAdj u v).toggleNbhd u v) (G.toggleAdj u v) (toggleNbhd_eq_bot_iff _ huv)]
  ring

/-- The complete graph and the edgeless graph on two vertices are different graphs: a class
records the graph, not only its number of vertices.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
theorem top_ne_bot_two :
    IsoClass.mk (⊤ : SimpleGraph (Fin 2)) ≠ IsoClass.mk (⊥ : SimpleGraph (Fin 2)) := by
  intro h
  obtain ⟨e⟩ := iso_of_mk_eq h
  exact (e.map_adj_iff.2 (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by
    simp only [Fin.isValue, top_adj, ne_eq, zero_ne_one, not_false_eq_true])).elim

/-- Graphs are unlabelled: the edge `01` and the edge `12` on three vertices are the same graph.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
theorem relabel_three :
    IsoClass.mk (fromEdgeSet {s(0, 1)} : SimpleGraph (Fin 3)) =
      IsoClass.mk (fromEdgeSet {s(1, 2)} : SimpleGraph (Fin 3)) :=
  mk_congr ⟨Equiv.swap 0 2, fun {a b} => by
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.isValue, Fin.zero_eta, Equiv.swap_apply_left, SimpleGraph.irrefl, Fin.mk_one,
        Equiv.swap_apply_def, one_ne_zero, ↓reduceIte, Fin.reduceEq, fromEdgeSet_adj,
        Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, and_self, Prod.swap_prod_mk,
        or_true, ne_eq, not_false_eq_true, zero_ne_one, Fin.reduceFinMk, and_false, or_self,
        and_true]⟩

/-- `K₂` has degree `2` (its number of vertices), not `1` (its number of edges).
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
theorem single_K_two_mem_grading :
    AddMonoidAlgebra.single (K 2) (1 : ℚ) ∈ grading ℚ 2 ∧
      AddMonoidAlgebra.single (K 2) (1 : ℚ) ∉ grading ℚ 1 := by
  have h : IsoClass.order (K 2) = 2 := show Nat.card (Fin 2) = 2 by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [AddMonoidAlgebra.mem_gradeBy_iff, AddMonoidAlgebra.mem_gradeBy_iff,
    AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero]
  simp only [Finset.coe_singleton, Set.singleton_subset_iff, Set.mem_preimage, h,
    Set.mem_singleton_iff, OfNat.ofNat_ne_one, not_false_eq_true, and_self]

/-- The empty graph is the only graph of order `0`: degree `0` is spanned by the unit.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
theorem order_eq_zero_iff (x : IsoClass) : IsoClass.order x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ map_zero _⟩
  obtain ⟨n, G, rfl⟩ := exists_mk x
  obtain rfl : n = 0 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      (show Nat.card (Fin n) = 0 from h)
  exact mk_congr ⟨Equiv.refl _, fun {a} => Fin.elim0 a⟩

/-- The product of two one-vertex graphs is the edgeless graph on two vertices (disjoint union,
not the join).
Catalogue: qt-con-disjoint-union-product-on-the-graph-algebra. -/
theorem single_K_one_mul_self :
    AddMonoidAlgebra.single (K 1) (1 : ℚ) * AddMonoidAlgebra.single (K 1) 1 =
      AddMonoidAlgebra.single (IsoClass.mk (⊥ : SimpleGraph (Fin 2))) 1 := by
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  show IsoClass.mk (_ ⊕g _) = _
  refine mk_congr ⟨(Finite.equivFin _).trans (finCongr (by
    simp only [Nat.card_eq_fintype_card, Fintype.card_unique, Fintype.card_sum,
      Nat.reduceAdd])), fun {a b} => ?_⟩
  refine iff_of_false (by
    simp only [Equiv.trans_apply, finCongr_apply, bot_adj, not_false_eq_true]) ?_
  rcases a with a | a <;> rcases b with b | b <;>
    first
    | exact fun h => (show (⊤ : SimpleGraph (Fin 1)).Adj _ _ from h).ne (Subsingleton.elim _ _)
    | simp only [sum_adj, not_false_eq_true]

/-- The disjoint union of two one-vertex graphs has no edges (class level).
Catalogue: qt-con-disjoint-union-product-on-the-graph-algebra. -/
theorem K_one_add_K_one_edgeless : ¬ (K 1 + K 1 = K 2) := by
  intro h
  obtain ⟨e⟩ := iso_of_mk_eq (show IsoClass.mk ((⊤ : SimpleGraph (Fin 1)) ⊕g ⊤) = K 2 by
    rw [← h]; exact mk_congr ((Iso.comap _ _).sumCongr (Iso.comap _ _)).symm)
  have h01 := e.symm.map_adj_iff.2 (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by
    simp only [Fin.isValue, top_adj, ne_eq, zero_ne_one, not_false_eq_true])
  rcases hx : e.symm 0 with x | x <;> rcases hy : e.symm 1 with y | y <;> rw [hx, hy] at h01 <;>
    simp only [sum_adj, top_adj, ne_eq] at h01 <;> exact h01 (Subsingleton.elim _ _)

/-- The one-vertex graph is primitive: `δ(K₁) = K₁ ⊗ 1 + 1 ⊗ K₁`.
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
theorem comul_K_one :
    comul ℚ (AddMonoidAlgebra.single (K 1) 1) =
      1 ⊗ₜ AddMonoidAlgebra.single (K 1) 1 + AddMonoidAlgebra.single (K 1) 1 ⊗ₜ 1 := by
  rw [comul_single_mk, comulTerm_top]
  simp only [Fintype.card_unique, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, Nat.choose_succ_self_right, zero_add, single_K_zero, tsub_zero, one_smul,
    Nat.choose_self, tsub_self]

/-- `δ(K₂) = 1 ⊗ K₂ + 2 K₁ ⊗ K₁ + K₂ ⊗ 1`: induced subgraphs, both factors.
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
theorem comul_K_two :
    comul ℚ (AddMonoidAlgebra.single (K 2) 1) =
      1 ⊗ₜ AddMonoidAlgebra.single (K 2) 1 +
        2 • (AddMonoidAlgebra.single (K 1) 1 ⊗ₜ AddMonoidAlgebra.single (K 1) 1) +
        AddMonoidAlgebra.single (K 2) 1 ⊗ₜ 1 := by
  rw [comul_single_mk, comulTerm_top]
  simp only [Fintype.card_fin, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, Nat.choose_zero_right, single_K_zero, tsub_zero, one_smul,
    Nat.choose_succ_self_right, Nat.add_one_sub_one, Nat.choose_self, tsub_self]

/-- The empty graph is group-like: `δ(1) = 1 ⊗ 1`.
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
theorem comul_one : comul ℚ 1 = 1 ⊗ₜ 1 := by
  rw [← single_K_zero, comul_single_mk, comulTerm_top]
  simp only [Fintype.card_eq_zero, zero_add, Finset.range_one, zero_tsub, single_K_zero,
    Finset.sum_singleton, Nat.choose_self, one_smul]

/-- The coproduct of the path `P₃ = 0 - 1 - 2`, a graph neither complete nor edgeless:
`δ(P₃) = 1 ⊗ P₃ + 2 K₁ ⊗ K₂ + K₁ ⊗ Ē₂ + 2 K₂ ⊗ K₁ + Ē₂ ⊗ K₁ + P₃ ⊗ 1` (`Ē₂` the edgeless graph
on two vertices). Removing the middle vertex leaves `Ē₂`, not `K₂`: each factor is the subgraph
induced by `G`, not the complete graph on the vertex subset.
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
theorem comul_P_three :
    comul ℚ (AddMonoidAlgebra.single
        (IsoClass.mk (fromEdgeSet {s(0, 1), s(1, 2)} : SimpleGraph (Fin 3))) 1) =
      1 ⊗ₜ AddMonoidAlgebra.single
          (IsoClass.mk (fromEdgeSet {s(0, 1), s(1, 2)} : SimpleGraph (Fin 3))) 1 +
        2 • (AddMonoidAlgebra.single (K 1) 1 ⊗ₜ AddMonoidAlgebra.single (K 2) 1) +
        AddMonoidAlgebra.single (K 1) 1 ⊗ₜ
          AddMonoidAlgebra.single (IsoClass.mk (⊥ : SimpleGraph (Fin 2))) 1 +
        2 • (AddMonoidAlgebra.single (K 2) 1 ⊗ₜ AddMonoidAlgebra.single (K 1) 1) +
        AddMonoidAlgebra.single (IsoClass.mk (⊥ : SimpleGraph (Fin 2))) 1 ⊗ₜ
          AddMonoidAlgebra.single (K 1) 1 +
        AddMonoidAlgebra.single
          (IsoClass.mk (fromEdgeSet {s(0, 1), s(1, 2)} : SimpleGraph (Fin 3))) 1 ⊗ₜ 1 := by
  have hu : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have hT : ∀ (U : Finset (Fin 3)) (n : ℕ), U.card = n →
      (∀ a ∈ U, ∀ b ∈ U, a ≠ b → P3.Adj a b) → IsoClass.mk (P3.induce (U : Set (Fin 3))) = K n :=
    fun U n hn h => hn ▸ mk_induce_top P3 U h
  have hTc : ∀ (U : Finset (Fin 3)) (n : ℕ), Uᶜ.card = n →
      (∀ a ∈ Uᶜ, ∀ b ∈ Uᶜ, a ≠ b → P3.Adj a b) →
      IsoClass.mk (P3.induce (U : Set (Fin 3))ᶜ) = K n :=
    fun U n hn h => by rw [← Finset.coe_compl]; exact hn ▸ mk_induce_top P3 Uᶜ h
  have hB : ∀ U : Finset (Fin 3), U.card = 2 → (∀ a ∈ U, ∀ b ∈ U, ¬ P3.Adj a b) →
      IsoClass.mk (P3.induce (U : Set (Fin 3))) = IsoClass.mk (⊥ : SimpleGraph (Fin 2)) :=
    fun U hn h => hn ▸ mk_induce_bot P3 U h
  have hBc : ∀ U : Finset (Fin 3), Uᶜ.card = 2 → (∀ a ∈ Uᶜ, ∀ b ∈ Uᶜ, ¬ P3.Adj a b) →
      IsoClass.mk (P3.induce (U : Set (Fin 3))ᶜ) = IsoClass.mk (⊥ : SimpleGraph (Fin 2)) :=
    fun U hn h => by rw [← Finset.coe_compl]; exact hn ▸ mk_induce_bot P3 Uᶜ h
  have hP : IsoClass.mk (P3.induce (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3))) =
      IsoClass.mk P3 := by
    rw [show (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3)) = Set.univ by
      ext a; fin_cases a <;> decide]
    exact mk_congr (induceUnivIso P3)
  have hPc : IsoClass.mk (P3.induce ((∅ : Finset (Fin 3)) : Set (Fin 3))ᶜ) = IsoClass.mk P3 := by
    rw [Finset.coe_empty, Set.compl_empty]
    exact mk_congr (induceUnivIso P3)
  rw [comul_single_mk, comulTerm, hu]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hT ∅ 0 rfl (by decide), hPc,
    hT {0} 1 rfl (by decide), hTc {0} 2 (by decide) (by simp only [P3_adj_iff]; decide),
    hT {1} 1 rfl (by decide), hBc {1} (by decide) (by simp only [P3_adj_iff]; decide),
    hT {2} 1 rfl (by decide), hTc {2} 2 (by decide) (by simp only [P3_adj_iff]; decide),
    hT {0, 1} 2 (by decide) (by simp only [P3_adj_iff]; decide),
    hTc {0, 1} 1 (by decide) (by decide),
    hB {0, 2} (by decide) (by simp only [P3_adj_iff]; decide),
    hTc {0, 2} 1 (by decide) (by decide),
    hT {1, 2} 2 (by decide) (by simp only [P3_adj_iff]; decide),
    hTc {1, 2} 1 (by decide) (by decide),
    hP, hTc {0, 1, 2} 0 (by decide) (by decide), single_K_zero]
  abel

/-- `G'_{01}` toggles: it adds the edge to `⊥` and removes it from `⊤` on two vertices.
Catalogue: qt-con-the-transformations-g-uv-and-g-uv-of-a-graph. -/
theorem toggleAdj_two :
    (⊥ : SimpleGraph (Fin 2)).toggleAdj 0 1 = ⊤ ∧ (⊤ : SimpleGraph (Fin 2)).toggleAdj 0 1 = ⊥ := by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp only [toggleAdj, edgeSet_bot, Fin.isValue, Fin.zero_eta, SimpleGraph.irrefl, Fin.mk_one,
      fromEdgeSet_adj, Set.mem_symmDiff, Set.mem_empty_iff_false, Set.mem_singleton_iff,
      not_true_eq_false, and_self, not_false_eq_true, or_true, ne_eq, zero_ne_one, top_adj, Sym2.eq,
      Sym2.rel_iff', Prod.mk.injEq, one_ne_zero, Prod.swap_prod_mk, edgeSet_top, Set.mem_compl_iff,
      Sym2.mem_diagSet, Sym2.mk_isDiag_iff, and_false, or_self, and_true, bot_adj]

/-- `G'_{uu} = G`: toggling at a repeated vertex changes nothing.
Catalogue: qt-con-the-transformations-g-uv-and-g-uv-of-a-graph. -/
theorem toggleAdj_self (G : SimpleGraph (Fin 3)) (u : Fin 3) : G.toggleAdj u u = G := by
  ext a b
  simp only [toggleAdj, fromEdgeSet_adj, Set.mem_symmDiff, mem_edgeSet, Set.mem_singleton_iff,
    Sym2.eq_iff]
  constructor
  · rintro ⟨h | ⟨h, -⟩, hab⟩
    · exact h.1
    · exact absurd (h.elim (fun h => h.1.trans h.2.symm) fun h => h.1.trans h.2.symm) hab
  · intro h
    refine ⟨Or.inl ⟨h, ?_⟩, h.ne⟩
    rintro (h' | h') <;> exact h.ne (h'.1.trans h'.2.symm)

/-- On the graph with the single edge `12`, `G̃_{01}` adds the edge `02` (the neighbour `2` of
`v = 1` becomes a neighbour of `u = 0`).
Catalogue: qt-con-the-transformations-g-uv-and-g-uv-of-a-graph. -/
theorem toggleNbhd_edge_one_two :
    (fromEdgeSet {s(1, 2)} : SimpleGraph (Fin 3)).toggleNbhd 0 1 =
      fromEdgeSet {s(1, 2), s(0, 2)} := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [toggleNbhd, Fin.isValue, edgeSet_fromEdgeSet, Fin.zero_eta, SimpleGraph.irrefl,
      Fin.mk_one, fromEdgeSet_adj, Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff, Sym2.eq,
      Sym2.rel_iff', Prod.mk.injEq, zero_ne_one, Fin.reduceEq, and_self, Prod.swap_prod_mk,
      and_true, or_self, Sym2.mem_diagSet, Sym2.mk_isDiag_iff, not_false_eq_true, Set.mem_image,
      mem_neighborSet, true_and, false_and, or_false, ne_eq, exists_eq_right, not_true_eq_false,
      Set.mem_insert_iff, and_false, one_ne_zero, Fin.reduceFinMk, or_true, false_or, exists_const]

/-- On `K₃`, `G̃_{01}` removes `02` and keeps `01` and `12`.
Catalogue: qt-con-the-transformations-g-uv-and-g-uv-of-a-graph. -/
theorem toggleNbhd_top_three :
    (⊤ : SimpleGraph (Fin 3)).toggleNbhd 0 1 = fromEdgeSet {s(0, 1), s(1, 2)} := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [toggleNbhd, edgeSet_top, Fin.isValue, neighborSet_top, Fin.zero_eta,
      SimpleGraph.irrefl, Fin.mk_one, fromEdgeSet_adj, Set.mem_symmDiff, Set.mem_compl_iff,
      Sym2.mem_diagSet, Sym2.mk_isDiag_iff, zero_ne_one, not_false_eq_true, Set.mem_image,
      Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, true_and, Prod.swap_prod_mk,
      false_and, or_false, not_and_self, exists_const, and_self, not_true_eq_false, ne_eq,
      Set.mem_insert_iff, Fin.reduceEq, and_true, or_self, Fin.reduceFinMk, exists_eq_right,
      and_false, one_ne_zero, false_or, or_true]

/-- On two vertices with no edge the four-term element vanishes: `G̃ = G` and `G̃' = G'`.
Catalogue: qt-def-four-term-relation-for-graphs. -/
theorem fourTermRelator_bot_two :
    fourTermRelator ℚ (⊥ : SimpleGraph (Fin 2)) 0 1 = 0 := by
  have h1 : (⊥ : SimpleGraph (Fin 2)).toggleNbhd 0 1 = ⊥ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [toggleNbhd, edgeSet_bot, Fin.isValue, IsIsolated.bot,
        IsIsolated.neighborSet_eq_empty, Set.image_empty, symmDiff_self, Set.bot_eq_empty,
        fromEdgeSet_empty, Fin.zero_eta, SimpleGraph.irrefl, Fin.mk_one, bot_adj]
  have h2 : ((⊥ : SimpleGraph (Fin 2)).toggleAdj 0 1).toggleNbhd 0 1 =
      (⊥ : SimpleGraph (Fin 2)).toggleAdj 0 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [toggleNbhd, toggleAdj, edgeSet_bot, Fin.isValue, edgeSet_fromEdgeSet,
        Fin.zero_eta, SimpleGraph.irrefl, Fin.mk_one, fromEdgeSet_adj, Set.mem_symmDiff,
        Set.mem_sdiff, Set.mem_empty_iff_false, Set.mem_singleton_iff, not_true_eq_false, and_self,
        not_false_eq_true, or_true, Sym2.mem_diagSet, Sym2.mk_isDiag_iff, zero_ne_one,
        Set.mem_image, mem_neighborSet, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, one_ne_zero,
        false_and, Prod.swap_prod_mk, true_and, false_or, and_true, ne_eq, or_false,
        exists_eq_right]
  rw [fourTermRelator, h1, h2]
  abel

/-- On the graph `K₂ ⊔ K₁` with the single edge `12`, at `(0, 1)`: `G' = G̃ = P₃` and `G̃' = K₃`,
so the four-term element is `[K₂ ⊔ K₁] − 2[P₃] + [K₃]`, which is nonzero.
Catalogue: qt-def-four-term-relation-for-graphs. -/
theorem fourTermRelator_edge_one_two :
    fourTermRelator ℚ (fromEdgeSet {s(1, 2)} : SimpleGraph (Fin 3)) 0 1 =
        AddMonoidAlgebra.single (IsoClass.mk (fromEdgeSet {s(1, 2)} : SimpleGraph (Fin 3))) 1
          - 2 • AddMonoidAlgebra.single
            (IsoClass.mk (fromEdgeSet {s(0, 1), s(1, 2)} : SimpleGraph (Fin 3))) 1
          + AddMonoidAlgebra.single (K 3) 1 ∧
      fourTermRelator ℚ (fromEdgeSet {s(1, 2)} : SimpleGraph (Fin 3)) 0 1 ≠ 0 := by
  have h1 : (fromEdgeSet {s(1, 2)} : SimpleGraph (Fin 3)).toggleAdj 0 1 =
      fromEdgeSet {s(0, 1), s(1, 2)} := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [toggleAdj, Fin.isValue, edgeSet_fromEdgeSet, Fin.zero_eta, SimpleGraph.irrefl,
        Fin.mk_one, fromEdgeSet_adj, Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff,
        Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, zero_ne_one, Fin.reduceEq, and_self,
        Prod.swap_prod_mk, and_true, or_self, Sym2.mem_diagSet, Sym2.mk_isDiag_iff,
        not_false_eq_true, not_true_eq_false, or_true, ne_eq, Set.mem_insert_iff, or_false,
        Fin.reduceFinMk, and_false, one_ne_zero]
  have h2 : IsoClass.mk ((fromEdgeSet {s(1, 2)} : SimpleGraph (Fin 3)).toggleNbhd 0 1) =
      IsoClass.mk (fromEdgeSet {s(0, 1), s(1, 2)} : SimpleGraph (Fin 3)) := by
    rw [toggleNbhd_edge_one_two]
    exact mk_congr ⟨Equiv.swap 1 2, fun {a b} => by
      fin_cases a <;> fin_cases b <;>
        simp only [Fin.isValue, Fin.zero_eta, Equiv.swap_apply_def, zero_ne_one, ↓reduceIte,
          Fin.reduceEq, SimpleGraph.irrefl, Fin.mk_one, fromEdgeSet_adj, Set.mem_insert_iff,
          Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, and_false, Prod.swap_prod_mk, and_self, or_self,
          Set.mem_singleton_iff, and_true, ne_eq, not_false_eq_true, one_ne_zero, Fin.reduceFinMk,
          or_false, or_true]⟩
  have h3 : (fromEdgeSet {s(0, 1), s(1, 2)} : SimpleGraph (Fin 3)).toggleNbhd 0 1 = ⊤ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [toggleNbhd, Fin.isValue, edgeSet_fromEdgeSet, Fin.zero_eta, SimpleGraph.irrefl,
        Fin.mk_one, fromEdgeSet_adj, Set.mem_symmDiff, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, zero_ne_one, Fin.reduceEq,
        and_self, Prod.swap_prod_mk, and_true, or_self, or_false, Sym2.mem_diagSet,
        Sym2.mk_isDiag_iff, not_false_eq_true, Set.mem_image, mem_neighborSet, one_ne_zero,
        false_and, true_and, false_or, ne_eq, exists_eq_right, not_true_eq_false, top_adj,
        Fin.reduceFinMk, and_false, or_true, exists_const]
  have hv : fourTermRelator ℚ (fromEdgeSet {s(1, 2)} : SimpleGraph (Fin 3)) 0 1 =
      AddMonoidAlgebra.single (IsoClass.mk (fromEdgeSet {s(1, 2)} : SimpleGraph (Fin 3))) 1
        - 2 • AddMonoidAlgebra.single
          (IsoClass.mk (fromEdgeSet {s(0, 1), s(1, 2)} : SimpleGraph (Fin 3))) 1
        + AddMonoidAlgebra.single (K 3) 1 := by
    rw [fourTermRelator, h2, h1, h3, two_smul]; abel
  refine ⟨hv, fun h0 => ?_⟩
  have hne : ∀ (G : SimpleGraph (Fin 3)) (a b : Fin 3), a ≠ b → ¬ G.Adj a b →
      IsoClass.mk G ≠ K 3 := by
    intro G a b hab hG h
    obtain ⟨e⟩ := iso_of_mk_eq h.symm
    exact hG (e.symm.map_adj_iff.1 ((top_adj _ _).2 (e.symm.injective.ne hab)))
  have hA := hne (fromEdgeSet {s(1, 2)}) 0 1 (by decide) (by
    simp only [Fin.isValue, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
      Prod.mk.injEq, zero_ne_one, Fin.reduceEq, and_self, Prod.swap_prod_mk, and_true, or_self,
      ne_eq, not_false_eq_true])
  have hB := hne (fromEdgeSet {s(0, 1), s(1, 2)}) 0 2 (by decide) (by
    simp only [Fin.isValue, fromEdgeSet_adj, Set.mem_insert_iff, Sym2.eq, Sym2.rel_iff',
      Prod.mk.injEq, Fin.reduceEq, and_false, Prod.swap_prod_mk, zero_ne_one, and_self, or_self,
      Set.mem_singleton_iff, and_true, ne_eq, not_false_eq_true])
  have hc := congrArg (fun x : GraphAlgebra ℚ => x.coeff (K 3)) (hv.symm.trans h0)
  simp only [Fin.isValue, AddMonoidAlgebra.smul_single, nsmul_eq_mul, Nat.cast_ofNat, mul_one,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single,
    Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, ne_eq, hA, not_false_eq_true,
    Finsupp.single_eq_of_ne', hB, sub_self, Finsupp.single_eq_same, zero_add,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, one_ne_zero] at hc

/-- Toggling `uv` exchanges the two sides of the relation: the element at `(G'_{uv}, u, v)` is
minus the element at `(G, u, v)`, for `u ≠ v`.
Catalogue: qt-def-four-term-relation-for-graphs. -/
theorem fourTermRelator_toggleAdj {V : Type*} [Finite V] (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) : fourTermRelator ℚ (G.toggleAdj u v) u v = -fourTermRelator ℚ G u v := by
  have hd : Disjoint (symmDiff G.edgeSet {s(u, v)}) Sym2.diagSet := by
    rw [Set.disjoint_left]
    rintro e (⟨he, -⟩ | ⟨he, -⟩) hdiag
    · exact G.not_isDiag_of_mem_edgeSet he hdiag
    · rw [Set.mem_singleton_iff.1 he] at hdiag; exact huv (Sym2.mk_isDiag_iff.1 hdiag)
  have h : (G.toggleAdj u v).toggleAdj u v = G := by
    rw [toggleAdj, toggleAdj, edgeSet_fromEdgeSet, sdiff_eq_left.2 hd,
      symmDiff_symmDiff_cancel_right, fromEdgeSet_edgeSet]
  rw [fourTermRelator, fourTermRelator, h]
  abel

/-- In Lando's algebra `K₂ ≠ 2K₁`: the relation does not identify graphs of the same order (the
edgeless-graph character vanishes on four-term relations).
Catalogue: qt-def-lando-s-graph-bialgebra. -/
theorem lando_K_two_ne_bot :
    (Ideal.Quotient.mk _ (AddMonoidAlgebra.single (K 2) 1) : LandoAlgebra ℚ) ≠
      Ideal.Quotient.mk _ (AddMonoidAlgebra.single (IsoClass.mk (⊥ : SimpleGraph (Fin 2))) 1) := by
  intro h
  have hk := span_le_ker (Ideal.Quotient.eq.1 h)
  rw [RingHom.mem_ker, map_sub, Phi_single_mk, Phi_single_mk, if_pos rfl,
    if_neg (fun h => by
      simpa only [Fin.isValue, top_adj, ne_eq, zero_ne_one, not_false_eq_true, bot_adj,
        eq_iff_iff, iff_false, not_true_eq_false] using
        congrArg (fun G : SimpleGraph (Fin 2) => G.Adj 0 1) h)] at hk
  norm_num at hk

/-- Lando's algebra is not the zero ring.
Catalogue: qt-def-lando-s-graph-bialgebra. -/
theorem lando_one_ne_zero : (1 : LandoAlgebra ℚ) ≠ 0 := by
  intro h
  have hk := span_le_ker (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_one]; exact h))
  rw [RingHom.mem_ker, map_one] at hk
  exact one_ne_zero hk

/-- Lando's algebra imposes the four-term relation among distinct graphs: at `(0, 1)` on
`K₂ ⊔ K₁` it reads `[K₂ ⊔ K₁] + [K₃] = 2 [P₃]` in `L`, although the three classes are distinct
in the graph algebra (`fourTermRelator_edge_one_two`).
Catalogue: qt-def-lando-s-graph-bialgebra. -/
theorem lando_four_term_edge_one_two :
    (Ideal.Quotient.mk _ (AddMonoidAlgebra.single
        (IsoClass.mk (fromEdgeSet {s(1, 2)} : SimpleGraph (Fin 3))) 1) : LandoAlgebra ℚ) +
      Ideal.Quotient.mk _ (AddMonoidAlgebra.single (K 3) 1) =
      2 • Ideal.Quotient.mk _ (AddMonoidAlgebra.single
        (IsoClass.mk (fromEdgeSet {s(0, 1), s(1, 2)} : SimpleGraph (Fin 3))) 1) := by
  have h0 : Ideal.Quotient.mk (Ideal.span (fourTermRelations ℚ))
      (fourTermRelator ℚ (fromEdgeSet {s(1, 2)} : SimpleGraph (Fin 3)) 0 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨3, _, 0, 1, by decide, rfl⟩)
  rw [fourTermRelator_edge_one_two.1, map_add, map_sub, map_nsmul] at h0
  rw [← sub_eq_zero, ← h0]
  abel

end SimpleGraph.GraphAlgebra.Sanity
