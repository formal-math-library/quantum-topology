import Canon.Lemmas.Links2.PrincipalGraphPair.Levels
import Canon.Published3.PrincipalGraph.DualData

/-!
# Tests for graph pairs with dual data

The paths of type `A` are an example. A single vertex and a longer graph never belong together.
Graph pairs are the same as the pairs of principal graphs of `Published2.PrincipalGraphPair`.
-/

namespace Published3

universe u

namespace GraphPairSanity

/-- Two equal paths with `n` edges. -/
def pathPair (n : ℕ) : GraphPair fun _ => Fin (n + 1) where
  graph _ :=
    { adj := fun i j => if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0
      adj_comm := fun i j => by simp only [or_comm]
      base := 0 }
  depth _ i := i
  dual x := ⟨if Even x.2.1 then x.1 else !x.1, x.2⟩
  depth_eq_zero _ _ := Fin.val_eq_zero_iff
  depth_adj s i j h := by
    have := (ite_ne_right_iff.mp h).1
    omega
  exists_lower s i h := ⟨⟨i - 1, by omega⟩,
    ite_ne_right_iff.mpr ⟨.inr (Nat.sub_add_cancel (Nat.pos_of_ne_zero h)), one_ne_zero⟩,
    (Nat.sub_add_cancel (Nat.pos_of_ne_zero h)).symm⟩
  dual_dual := fun ⟨s, i⟩ => by by_cases h : Even i.1 <;> simp [h]
  depth_dual _ := rfl
  dual_fst := fun ⟨s, i⟩ => by by_cases h : Even i.1 <;> simp [h]

/-- Example. Two equal paths are a graph pair, in which the vertices of even depth are self-dual and
those of odd depth are dual to each other. -/
theorem exists_graphPair_path (n : ℕ) : ∃ Γ : GraphPair fun _ => Fin (n + 1),
    (∀ s i j, (Γ.graph s).adj i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0) ∧
      ∀ s i, Γ.dual ⟨s, i⟩ = ⟨if Even i.1 then s else !s, i⟩ :=
  ⟨pathPair n, fun _ _ _ => rfl, fun _ _ => rfl⟩

open Published2

variable {V : Bool → Type u} (Γ : GraphPair V)

/-- The depth of a vertex satisfies the conditions that determine the depth in a pointed graph. -/
theorem isLevel_depth (s : Bool) : PointedGraph.IsLevel (Γ.graph s) (Γ.depth s) where
  base := (Γ.depth_eq_zero s _).2 rfl
  adj := Γ.depth_adj s
  down v hv := Γ.exists_lower s v fun h => hv ((Γ.depth_eq_zero s v).1 h)

/-- The two graphs are connected, and the depth of a vertex is its distance to the base vertex. -/
theorem depth_eq_depth (s : Bool) :
    (Γ.graph s).IsConnected ∧ ∀ v, PointedGraph.depth (Γ.graph s) v = Γ.depth s v :=
  ⟨(isLevel_depth Γ s).isConnected, (isLevel_depth Γ s).depth_eq⟩

/-- The base vertex is self-dual. -/
theorem dual_base (s : Bool) :
    Γ.dual ⟨s, (Γ.graph s).base⟩ = ⟨s, (Γ.graph s).base⟩ := by
  have h0 : Γ.depth s (Γ.graph s).base = 0 := (Γ.depth_eq_zero s _).mpr rfl
  have h1 := (Γ.dual_fst ⟨s, (Γ.graph s).base⟩).mpr (by rw [h0]; exact Even.zero)
  have h2 := Γ.depth_dual ⟨s, (Γ.graph s).base⟩
  generalize Γ.dual ⟨s, (Γ.graph s).base⟩ = x at h1 h2
  obtain ⟨s', v⟩ := x
  obtain rfl : s' = s := h1
  exact congrArg (Sigma.mk s') ((Γ.depth_eq_zero s' v).mp (h2.trans h0))

/-- Every vertex of odd depth of one graph has a partner of this depth on the other graph. -/
theorem exists_odd (s : Bool) (v : V s) (h : ¬ Even (Γ.depth s v)) :
    ∃ w : V !s, Γ.depth (!s) w = Γ.depth s v := by
  have h1 := (Γ.dual_fst ⟨s, v⟩).not.mpr h
  have h2 := Γ.depth_dual ⟨s, v⟩
  generalize Γ.dual ⟨s, v⟩ = x at h1 h2
  obtain ⟨s', w⟩ := x
  obtain rfl : s' = !s := Bool.eq_not.mpr h1
  exact ⟨w, h2⟩

include Γ in
/-- Non-example. If one of the two graphs is a single vertex, so is the other. -/
theorem subsingleton_of_subsingleton (s : Bool) [Subsingleton (V !s)] : Subsingleton (V s) := by
  have key : ∀ n v, Γ.depth s v = n → n = 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro v hv
      obtain ⟨w, -, hw⟩ := Γ.exists_lower s v (by omega)
      obtain rfl := ih w (by omega)
      obtain ⟨u, hu⟩ := exists_odd Γ s v (by rw [hv]; decide)
      have := (Γ.depth_eq_zero (!s) u).mpr (Subsingleton.elim _ _)
      omega
  exact ⟨fun v w => ((Γ.depth_eq_zero s v).mp (key _ v rfl)).trans
    ((Γ.depth_eq_zero s w).mp (key _ w rfl)).symm⟩

/-! ### Pairs of principal graphs -/

/-- In a connected graph whose edges join vertices of different depths, the depth satisfies the
conditions that determine it. -/
theorem isLevel_toNat_depth {V : Type u} {G : PointedGraph V} (hG : G.IsConnected)
    (h : ∀ v w, G.adj v w ≠ 0 → PointedGraph.depth G v ≠ PointedGraph.depth G w) :
    PointedGraph.IsLevel G fun v => (PointedGraph.depth G v).toNat := by
  have hd (v : V) : PointedGraph.depth G v = ((PointedGraph.depth G v).toNat : ℕ) :=
    (ENat.natCast_toNat (PointedGraph.depth_ne_top hG v)).symm
  have hle {v w : V} (hvw : G.adj v w ≠ 0) :
      (PointedGraph.depth G w).toNat ≤ (PointedGraph.depth G v).toNat + 1 := by
    have := PointedGraph.depth_le_depth_add_one hvw
    rw [hd v, hd w] at this
    exact_mod_cast this
  refine ⟨by rw [PointedGraph.depth_base]; rfl, fun v w hvw => ?_, fun v hv => ?_⟩
  · have h1 := hle hvw
    have h2 := hle (v := w) (w := v) (by rwa [G.adj_comm])
    have h3 : (PointedGraph.depth G v).toNat ≠ (PointedGraph.depth G w).toNat := fun h3 =>
      h v w hvw (by rw [hd v, hd w, h3])
    omega
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (PointedGraph.depth_ne_top hG v)
    rw [← SimpleGraph.Walk.length_reverse] at hp
    generalize p.reverse = q at hp
    cases q with
    | nil => exact absurd rfl hv
    | @cons _ w _ e q =>
      have e' : G.adj v w ≠ 0 := ((SimpleGraph.fromRel_adj _ _ _).1 e).2.elim id fun e => by
        rwa [G.adj_comm]
      refine ⟨w, e', ?_⟩
      have h1 := hle (v := w) (w := v) (by rwa [G.adj_comm])
      have h2 : PointedGraph.depth G w ≤ q.reverse.length := q.reverse.edist_le
      have h3 : (q.length + 1 : ℕ) = PointedGraph.depth G v := hp
      rw [hd w, SimpleGraph.Walk.length_reverse, Nat.cast_le] at h2
      rw [hd v, Nat.cast_inj] at h3
      omega

/-- The vertices of both graphs, as a disjoint union. -/
def vertexSum {V : Bool → Type} : (Σ s, V s) ≃ V true ⊕ V false where
  toFun
    | ⟨true, v⟩ => .inl v
    | ⟨false, w⟩ => .inr w
  invFun := Sum.elim (Sigma.mk true) (Sigma.mk false)
  left_inv := by rintro ⟨_ | _, v⟩ <;> rfl
  right_inv := by rintro (v | w) <;> rfl

/-- The graph pair `Γ` and the pair `P` of principal graphs have the same graphs and the same
duality. -/
def IsSamePair {V : Bool → Type} (Γ : GraphPair V) (P : PrincipalGraphPair (V true) (V false)) :
    Prop :=
  P.principal = Γ.graph true ∧ P.dualPrincipal = Γ.graph false ∧
    ∀ x, P.dual (vertexSum x) = vertexSum (Γ.dual x)

/-- Comparison. Graph pairs are the same as pairs of principal graphs in the sense of
`Published2.PrincipalGraphPair`, where the depths are not part of the data. -/
theorem existsUnique_isSamePair (V : Bool → Type) :
    (∀ Γ : GraphPair V, ∃! P, IsSamePair Γ P) ∧ ∀ P, ∃! Γ : GraphPair V, IsSamePair Γ P := by
  constructor
  · intro Γ
    have hfst (x : Σ s, V s) : (vertexSum x).isLeft = x.1 := by
      obtain ⟨_ | _, v⟩ := x <;> rfl
    have hdepth (x : Σ s, V s) : Sum.elim (Γ.depth true) (Γ.depth false) (vertexSum x) =
        Γ.depth x.1 x.2 := by
      obtain ⟨_ | _, v⟩ := x <;> rfl
    refine ⟨.ofLevel (Γ.graph true) (Γ.graph false) (isLevel_depth Γ true) (isLevel_depth Γ false)
      (fun x => vertexSum (Γ.dual (vertexSum.symm x))) (fun x => ?_) (fun x => ?_) (fun v => ?_)
      fun w => ?_, ⟨rfl, rfl, fun x => ?_⟩, ?_⟩
    · rw [Equiv.symm_apply_apply, Γ.dual_dual, Equiv.apply_symm_apply]
    · rw [hdepth, Γ.depth_dual, ← hdepth, Equiv.apply_symm_apply]
    · rw [hfst]
      exact Γ.dual_fst ⟨true, v⟩
    · rw [← Sum.not_isLeft, hfst, Bool.not_eq_true]
      exact Γ.dual_fst ⟨false, w⟩
    · exact congrArg (fun y => vertexSum (Γ.dual y)) (vertexSum.symm_apply_apply x)
    · rintro ⟨G, H, _, _, _, _, d, _, _, _, _⟩ ⟨rfl, rfl, h⟩
      obtain rfl : d = fun x => vertexSum (Γ.dual (vertexSum.symm x)) := funext fun x => by
        rw [← h, Equiv.apply_symm_apply]
      rfl
  · intro P
    let G : (s : Bool) → PointedGraph (V s)
      | true => P.principal
      | false => P.dualPrincipal
    have hG : ∀ s, PointedGraph.IsLevel (G s) fun v => (PointedGraph.depth (G s) v).toNat
      | true => isLevel_toNat_depth P.isConnected_principal P.depth_ne_principal
      | false => isLevel_toNat_depth P.isConnected_dualPrincipal P.depth_ne_dualPrincipal
    have hd (x : Σ s, V s) : PointedGraph.depth (G x.1) x.2 =
        Sum.elim (PointedGraph.depth P.principal) (PointedGraph.depth P.dualPrincipal)
          (vertexSum x) := by
      obtain ⟨_ | _, v⟩ := x <;> rfl
    have hfst (x : V true ⊕ V false) : (vertexSum.symm x).1 = x.isLeft := by
      rcases x with v | w <;> rfl
    refine ⟨⟨G, fun s v => (PointedGraph.depth (G s) v).toNat,
      fun x => vertexSum.symm (P.dual (vertexSum x)), fun s v => ⟨fun h => ?_, ?_⟩,
      fun s => (hG s).adj, fun s v hv => (hG s).down v ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩,
      ⟨rfl, rfl, fun x => (vertexSum.apply_symm_apply _).symm⟩, ?_⟩
    · by_contra hv
      obtain ⟨w, -, hw⟩ := (hG s).down v hv
      omega
    · rintro rfl
      exact (hG s).base
    · rintro rfl
      exact hv (hG s).base
    · rw [Equiv.apply_symm_apply, P.dual_dual, Equiv.symm_apply_apply]
    · rw [hd, Equiv.apply_symm_apply, P.depth_dual, hd]
    · rw [hfst]
      obtain ⟨_ | _, v⟩ := x
      · rw [← (hG false).mem_evenVertices]
        refine Iff.trans ?_ (P.isRight_dual_inr v)
        rw [← Sum.not_isLeft, Bool.not_eq_true]
        rfl
      · rw [← (hG true).mem_evenVertices]
        exact P.isLeft_dual_inl v
    · rintro Γ ⟨h1, h2, h3⟩
      have h4 : Γ.graph = G := funext fun s => by
        cases s
        exacts [h2.symm, h1.symm]
      have h5 : Γ.depth = fun s v => (PointedGraph.depth (G s) v).toNat := by
        funext s v
        rw [← h4, (isLevel_depth Γ s).depth_eq]
        rfl
      have h6 : Γ.dual = fun x => vertexSum.symm (P.dual (vertexSum x)) := funext fun x => by
        rw [h3, Equiv.symm_apply_apply]
      cases Γ
      subst h4 h5 h6
      rfl

end GraphPairSanity

end Published3
