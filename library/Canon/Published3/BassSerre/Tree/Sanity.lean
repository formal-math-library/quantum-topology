/-
Tests for the Bass–Serre tree.
-/
import Canon.Lemmas.Links3.BassSerre.TreeStabilizer
import Canon.Published3.BassSerre.Tree
import Mathlib.Algebra.Group.PUnit
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.SuccPred

/-!
# Tests for the Bass–Serre tree

* `isTree`: the Bass–Serre tree is a tree.
* `smul_adj_iff`: the fundamental group acts on it.
* `exists_smul_iff`: the orbits of the vertices are the vertices of the graph of groups.
* `adj_edge`, `exists_smul_edge`: the edges from the tail of an edge `e` to `t_e` times its head,
  and their translates, which are all edges.
* `smul_vertex_iff`, `smul_edge_iff`: the groups of the vertices and edges are the stabilizers.
* `line`: for one vertex and one loop with trivial groups the tree is the line.
-/

namespace Published3.BassSerre.TreeSanity

universe u

variable {Γ : BassSerre.GraphOfGroups.{u}} {T : Set Γ.E}

/-- The Bass–Serre tree is a tree. -/
theorem isTree (hT : IsMaximalTree Γ.tail Γ.head T) : (tree T).IsTree :=
  tree_isTree hT

/-- The fundamental group acts on the Bass–Serre tree. -/
theorem smul_adj_iff (g : FundamentalGroup Γ T) (x y : TreeVertex T) :
    (tree T).Adj (g • x) (g • y) ↔ (tree T).Adj x y :=
  BassSerre.smul_adj_iff g x y

/-- The orbits of the vertices are the vertices of the graph of groups. -/
theorem exists_smul_iff (x y : TreeVertex T) :
    (∃ g : FundamentalGroup Γ T, g • x = y) ↔ x.1 = y.1 :=
  exists_smul_eq_iff x y

/-- The edge of the Bass–Serre tree from the tail of `e` to `t_e` times the head of `e`. -/
theorem adj_edge (hT : IsMaximalTree Γ.tail Γ.head T) (e : Γ.E) :
    (tree T).Adj ⟨Γ.tail e, (1 : FundamentalGroup Γ T)⟩ ⟨Γ.head e, stableLetter T (e, true)⟩ := by
  have := BassSerre.adj_edge hT e 1
  rwa [edgeTail, edgeHead, one_mul] at this

/-- Every edge of the Bass–Serre tree is a translate of one of these edges. -/
theorem exists_smul_edge (hT : IsMaximalTree Γ.tail Γ.head T) {x y : TreeVertex T}
    (h : (tree T).Adj x y) : ∃! e : Γ.E, ∃ g : FundamentalGroup Γ T,
      s(x, y) = s(g • ⟨Γ.tail e, (1 : FundamentalGroup Γ T)⟩,
        g • ⟨Γ.head e, stableLetter T (e, true)⟩) := by
  have key : ∀ (e : Γ.E) (g : FundamentalGroup Γ T),
      s(g • (⟨Γ.tail e, (1 : FundamentalGroup Γ T)⟩ : TreeVertex T),
        g • ⟨Γ.head e, stableLetter T (e, true)⟩) = s(edgeTail T e g, edgeHead T e g) :=
    fun e g => by rw [← mk_eq_smul]; rfl
  simp only [key]
  obtain ⟨e, g, h⟩ := (tree_adj_iff hT x y).1 h
  exact ⟨e, ⟨g, h⟩, fun e' ⟨g', h'⟩ => (edge_eq hT (h.symm.trans h')).1⟩

/-- The group of a vertex is the stabilizer of its coset. -/
theorem smul_vertex_iff (v : Γ.V) (g : FundamentalGroup Γ T) :
    g • (⟨v, (1 : FundamentalGroup Γ T)⟩ : TreeVertex T) = ⟨v, (1 : FundamentalGroup Γ T)⟩ ↔
      ∃ h, ofVertex T v h = g :=
  BassSerre.smul_vertex_iff v g

/-- The group of an edge is the stabilizer of the edge. -/
theorem smul_edge_iff (hT : IsMaximalTree Γ.tail Γ.head T) (e : Γ.E) (g : FundamentalGroup Γ T) :
    (g • (⟨Γ.tail e, (1 : FundamentalGroup Γ T)⟩ : TreeVertex T) =
        ⟨Γ.tail e, (1 : FundamentalGroup Γ T)⟩ ∧
      g • (⟨Γ.head e, stableLetter T (e, true)⟩ : TreeVertex T) =
        ⟨Γ.head e, stableLetter T (e, true)⟩) ↔
      ∃ c, ofVertex T (Γ.tail e) (Γ.α e c) = g :=
  BassSerre.smul_edge_iff hT e g

/-- One vertex and one loop, with trivial groups. -/
abbrev rose : BassSerre.GraphOfGroups.{0} where
  V := Unit
  E := Unit
  tail _ := ()
  head _ := ()
  nonempty := ⟨()⟩
  connected _ _ := .refl
  vertexGroup _ := Unit
  edgeGroup _ := Unit
  α _ := 1
  ω _ := 1
  α_injective _ _ _ _ := rfl
  ω_injective _ _ _ _ := rfl

/-- For one vertex and one loop with trivial groups the Bass–Serre tree is the line. -/
theorem line : Nonempty (SimpleGraph.hasse ℤ ≃g tree (Γ := rose) ∅) := by
  have hT : IsMaximalTree rose.tail rose.head ∅ :=
    isMaximalTree_iff.2 ⟨⟨()⟩, fun _ _ => .refl, fun _ h => h.elim⟩
  let t := stableLetter (Γ := rose) ∅ ((), true)
  let φ : FundamentalGroup rose ∅ →* Multiplicative ℤ :=
    lift (fun _ => 1) (fun _ => .ofAdd 1) (fun _ _ => rfl) fun _ h => h.elim
  have hφ : φ t = .ofAdd 1 := lift_stableLetter (Γ := rose) ..
  have hgen : ∀ x, t ^ (φ x).toAdd = x := DFunLike.congr_fun
    (f := (zpowersHom _ t).comp φ) (g := MonoidHom.id _) (hom_ext
      (fun v g => by rw [show g = 1 from rfl, map_one, map_one, map_one])
      fun e => by simp [show stableLetter (Γ := rose) ∅ (e, true) = t from rfl, hφ])
  let f : ℤ → TreeVertex (Γ := rose) ∅ := fun n => ⟨(), (t ^ n : FundamentalGroup rose ∅)⟩
  have hf : f.Bijective := by
    constructor
    · intro n m h
      obtain ⟨x, hx⟩ := QuotientGroup.eq.1 (eq_of_heq (Sigma.ext_iff.1 h).2)
      rw [show x = 1 from rfl, map_one, eq_comm, inv_mul_eq_one] at hx
      simpa [hφ] using congrArg (fun x => (φ x).toAdd) hx
    · rintro ⟨_, x⟩
      induction x using QuotientGroup.induction_on with
      | H g =>
        refine ⟨(φ g).toAdd, ?_⟩
        simp only [f]
        rw [hgen]
  have hedge : ∀ n, edgeTail (Γ := rose) ∅ () (t ^ n) = f n ∧
      edgeHead (Γ := rose) ∅ () (t ^ n) = f (n + 1) := fun n => ⟨rfl, by
    simp only [f]
    rw [zpow_add_one]
    rfl⟩
  refine ⟨⟨Equiv.ofBijective f hf, fun {n m} => ?_⟩⟩
  rw [tree_adj_iff hT, SimpleGraph.hasse_adj, Order.covBy_iff_add_one_eq,
    Order.covBy_iff_add_one_eq, Equiv.ofBijective_apply, Equiv.ofBijective_apply]
  constructor
  · rintro ⟨⟨⟩, g, h⟩
    rw [← hgen g, (hedge _).1, (hedge _).2, Sym2.eq_iff, hf.1.eq_iff, hf.1.eq_iff, hf.1.eq_iff,
      hf.1.eq_iff] at h
    omega
  · rintro (rfl | rfl)
    · exact ⟨(), t ^ n, by rw [(hedge n).1, (hedge n).2]⟩
    · exact ⟨(), t ^ m, by rw [(hedge m).1, (hedge m).2, Sym2.eq_swap]⟩

end Published3.BassSerre.TreeSanity
