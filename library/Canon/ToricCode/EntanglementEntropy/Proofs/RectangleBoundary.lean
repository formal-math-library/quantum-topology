import Canon.CombinatorialMap.Witnesses.SquareTorus
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.CombinatorialMap.Homology
import Canon.Lemmas.ToricCode.RectangleEntanglement
import Canon.ToricCode.Region

/-!
# The edges and the boundary of a rectangle of the square torus

For `a, b ≤ L - 2` the edges of an `a × b` rectangle of the `L × L` torus, the sides of its faces,
are the edges with both ends in its block of vertices. Its boundary, the sum modulo two of the
boundaries of its faces, is run by a closed path of `2 (a + b)` edges through distinct vertices.

## Main results

* `ToricCode.Rectangle.mem_rectangleEdges_iff`: the edges of a rectangle in coordinates.
* `ToricCode.Rectangle.mem_rectangleEdges_iff_forall_dart`: their ends are vertices of the block.
* `ToricCode.Rectangle.exists_boundary_path`: its boundary path.
-/

open CombinatorialMapB

namespace ToricCode.Rectangle

variable {L : ℕ} [NeZero L] (i j : ZMod L) {a b : ℕ}

/-- The block of vertices of a rectangle in coordinates. -/
theorem mem_block_succ_iff (ha : a < L) (hb : b < L) (p : ZMod L × ZMod L) :
    p ∈ block (i, j) (a + 1) (b + 1) ↔ InBlock i j a b p := by
  simp only [block, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact (inBlock_coord i j a b (by omega) (by omega)).2 ⟨by omega, by omega⟩
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_coord hp
    exact ⟨(x, y), ⟨by omega, by omega⟩, rfl⟩

variable (ha' : a + 2 ≤ L) (hb' : b + 2 ≤ L)

include ha' hb'

/-- An edge has both ends in the block of vertices exactly when its two ends in coordinates
are. -/
theorem forall_vert_mem_block_iff (e : ZMod L × ZMod L × Fin 2) :
    (∀ d, (squareTorus L).edge d = e → (squareTorus L).vert d ∈ block (i, j) (a + 1) (b + 1)) ↔
      EdgeInBlock i j a b e := by
  simp only [squareTorus_edge, squareTorus_vert,
    mem_block_succ_iff i j (show a < L by omega) (show b < L by omega)]
  obtain ⟨x, y, d⟩ := e
  constructor
  · intro h
    revert d
    refine Fin.forall_fin_two.2 ⟨fun h => ⟨h (x, y, 0) rfl, ?_⟩, fun h => ⟨h (x, y, 1) rfl, ?_⟩⟩
    · simpa using h (x + 1, y, 2) (by simp [squareTorusEdge])
    · simpa using h (x, y + 1, 3) (by simp [squareTorusEdge])
  · rintro ⟨h0, h1⟩ ⟨u, w, k⟩ hd
    fin_cases k <;> simp only [squareTorusEdge, Prod.mk.injEq, sub_eq_iff_eq_add, Fin.isValue]
      at hd <;> obtain ⟨rfl, rfl, rfl⟩ := hd <;> first
        | simpa using h0
        | simpa using h1

/-- The sides of the faces of a rectangle in coordinates. -/
theorem mem_rectangleEdges_iff (ha : 1 ≤ a) (hb : 1 ≤ b) (e : ZMod L × ZMod L × Fin 2) :
    e ∈ rectangleEdges (i, j) a b ↔ EdgeInBlock i j a b e := by
  rw [rectangleEdges, Finset.mem_filter_univ, iff_comm]
  have hface : ∀ x y, x < a → y < b →
      (i + (x : ZMod L), j + (y : ZMod L)) ∈ rectangleFaces (i, j) a b := fun x y hx hy =>
    Finset.mem_image.2 ⟨(x, y), by simp [hx, hy], rfl⟩
  constructor
  · obtain ⟨u, w, d⟩ := e
    intro he
    obtain ⟨x, hx, y, hy, huw⟩ := exists_coord he.1
    simp only [Prod.mk.injEq] at huw
    obtain ⟨rfl, rfl⟩ := huw
    revert d
    refine Fin.forall_fin_two.2 ⟨fun he => ?_, fun he => ?_⟩
    · rw [edgeInBlock_zero i j ha' (by omega) (by omega)] at he
      rcases Nat.lt_or_ge y b with hyb | hyb
      · exact ⟨(i + x, j + y, 0), rfl, hface x y he.1 hyb⟩
      · obtain ⟨y, rfl⟩ : ∃ n, y = n + 1 := ⟨y - 1, by omega⟩
        refine ⟨(i + x + 1, j + ((y + 1 : ℕ) : ZMod L), 2), by simp [squareTorus_edge,
          squareTorusEdge], ?_⟩
        convert hface x y he.1 (by omega) using 1
        simp [squareTorus_face, squareTorusFace, ← add_assoc]
    · rw [edgeInBlock_one i j hb' (by omega) (by omega)] at he
      rcases Nat.lt_or_ge x a with hxa | hxa
      · refine ⟨(i + x, j + y + 1, 3), by simp [squareTorus_edge, squareTorusEdge], ?_⟩
        convert hface x y hxa he.2 using 1
        simp [squareTorus_face, squareTorusFace]
      · obtain ⟨x, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
        refine ⟨(i + ((x + 1 : ℕ) : ZMod L), j + y, 1), rfl, ?_⟩
        convert hface x y (by omega) he.2 using 1
        simp [squareTorus_face, squareTorusFace, ← add_assoc]
  · rintro ⟨d, rfl, hd⟩
    rw [squareTorus_face] at hd
    obtain ⟨⟨x, y⟩, hxy, hp⟩ := Finset.mem_image.1 hd
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxy
    obtain ⟨hx, hy⟩ := hxy
    rw [squareTorus_edge, ← squareTorusCorner_face L d, ← hp]
    generalize d.2.2 = k
    fin_cases k <;> simp only [squareTorusCorner, squareTorusFace, squareTorusEdge, zero_sub,
      sub_zero, sub_neg_eq_add, add_sub_cancel_right, Fin.isValue]
    · exact (edgeInBlock_zero i j ha' (by omega) (by omega)).2 ⟨hx, hy.le⟩
    · rw [add_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_add]
      exact (edgeInBlock_one i j hb' (by omega) (by omega)).2 ⟨hx, hy⟩
    · rw [add_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_add]
      exact (edgeInBlock_zero i j ha' (by omega) (by omega)).2 ⟨hx, hy⟩
    · exact (edgeInBlock_one i j hb' (by omega) (by omega)).2 ⟨hx.le, hy⟩

/-- The edges of a rectangle are the edges with both ends among its vertices. -/
theorem mem_rectangleEdges_iff_forall_dart (ha : 1 ≤ a) (hb : 1 ≤ b)
    (e : ZMod L × ZMod L × Fin 2) :
    e ∈ rectangleEdges (i, j) a b ↔
      ∀ d, (squareTorus L).edge d = e → ∃ x ≤ a, ∃ y ≤ b,
        (squareTorus L).vert d = (i + (x : ZMod L), j + (y : ZMod L)) := by
  rw [mem_rectangleEdges_iff i j ha' hb' ha hb, ← forall_vert_mem_block_iff i j ha' hb']
  refine forall₂_congr fun d _ => ?_
  simp only [block, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
    Nat.lt_succ_iff]
  exact ⟨fun ⟨x, y, ⟨hx, hy⟩, h⟩ => ⟨x, hx, y, hy, h.symm⟩,
    fun ⟨x, hx, y, hy, h⟩ => ⟨x, y, ⟨hx, hy⟩, h.symm⟩⟩

omit ha' hb'

/-- Two paths that meet make a path. -/
theorem isPath_append_of_isPath {D V E F : Type*} [Finite D] {M : CombinatorialMapB D V E F} :
    ∀ {γ γ' : List D} {u v w : V}, M.IsPath γ u v → M.IsPath γ' v w → M.IsPath (γ ++ γ') u w
  | [], _, _, _, _, h, h' => by
    cases h
    exact h'
  | _ :: _, _, _, _, _, h, h' => ⟨h.1, isPath_append_of_isPath h.2 h'⟩

/-- A list of darts each starting where the one before it ends is a path. -/
theorem isPath_map_range_of_step {D V E F : Type*} [Finite D] {M : CombinatorialMapB D V E F}
    (f : ℕ → D) (p : ℕ → V) :
    ∀ n, (∀ k < n, M.vert (f k) = p k ∧ M.vert (M.flip (f k)) = p (k + 1)) →
      M.IsPath ((List.range n).map f) (p 0) (p n) := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro h
    rw [List.range_succ, List.map_append]
    exact isPath_append_of_isPath (ih fun k hk => h k (hk.trans n.lt_succ_self))
      ⟨(h n n.lt_succ_self).1, (h n n.lt_succ_self).2⟩

/-- The chain of a list of darts given by a range is a sum of single edges. -/
theorem pathChain_map_range_append {D V E F : Type*} [Fintype D] [DecidableEq E]
    (M : CombinatorialMapB D V E F) (f : ℕ → D) (n : ℕ) (γ : List D) :
    M.pathChain ((List.range n).map f ++ γ) =
      (∑ k ∈ Finset.range n, Pi.single (M.edge (f k)) 1) + M.pathChain γ := by
  induction n generalizing γ with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.append_assoc, ih, Finset.sum_range_succ,
      List.map_singleton, List.singleton_append, pathChain_cons, add_assoc]

include ha' hb'

/-- The boundary of a rectangle is a closed path through distinct vertices, with `2 (a + b)`
edges, whose chain is the sum of the boundaries of its faces. -/
theorem exists_boundary_path (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ γ w, (squareTorus L).IsPath γ w w ∧ (γ.map (squareTorus L).vert).Nodup ∧
      γ.length = 2 * (a + b) ∧
      (squareTorus L).pathChain γ =
        ∑ p ∈ rectangleFaces (i, j) a b, (squareTorus L).dual.star p := by
  let P : ℕ × ℕ → ZMod L × ZMod L := fun p => (i + (p.1 : ZMod L), j + (p.2 : ZMod L))
  let dart : Fin 4 → ℕ × ℕ → ZMod L × ZMod L × Fin 4 := fun k p => ((P p).1, (P p).2, k)
  refine ⟨(List.range a).map (fun k => dart 0 (k, 0)) ++
    ((List.range b).map (fun k => dart 1 (a, k)) ++
      ((List.range a).map (fun k => dart 2 (a - k, b)) ++
        ((List.range b).map (fun k => dart 3 (0, b - k)) ++ []))), P (0, 0), ?_, ?_, ?_, ?_⟩
  · have hflip : ∀ d, (squareTorus L).vert ((squareTorus L).flip d) =
        ((squareTorusFlipFun L d).1, (squareTorusFlipFun L d).2.1) := fun d => rfl
    have h1 := isPath_map_range_of_step (M := squareTorus L) (fun k => dart 0 (k, 0))
      (fun k => P (k, 0)) a fun k _ => ⟨rfl, by
        simp [hflip, dart, P, squareTorusFlipFun, add_assoc]⟩
    have h2 := isPath_map_range_of_step (M := squareTorus L) (fun k => dart 1 (a, k))
      (fun k => P (a, k)) b fun k _ => ⟨rfl, by
        simp [hflip, dart, P, squareTorusFlipFun, add_assoc]⟩
    have h3 := isPath_map_range_of_step (M := squareTorus L) (fun k => dart 2 (a - k, b))
      (fun k => P (a - k, b)) a fun k hk => ⟨rfl, by
        simp only [hflip, dart, P, squareTorusFlipFun, Fin.isValue, Prod.mk.injEq, and_true]
        rw [add_sub_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_sub (by omega),
          Nat.sub_sub]⟩
    have h4 := isPath_map_range_of_step (M := squareTorus L) (fun k => dart 3 (0, b - k))
      (fun k => P (0, b - k)) b fun k hk => ⟨rfl, by
        simp only [hflip, dart, P, squareTorusFlipFun, Fin.isValue, Prod.mk.injEq, true_and]
        rw [add_sub_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_sub (by omega),
          Nat.sub_sub]⟩
    simp only [Nat.sub_zero, Nat.sub_self] at h3 h4
    rw [List.append_nil]
    exact isPath_append_of_isPath h1 (isPath_append_of_isPath h2 (isPath_append_of_isPath h3 h4))
  · set l : List (ℕ × ℕ) := (List.range a).map (fun k => (k, 0)) ++
      ((List.range b).map (fun k => (a, k)) ++
        ((List.range a).map (fun k => (a - k, b)) ++ (List.range b).map (fun k => (0, b - k))))
      with hl
    have hP : ∀ p ∈ l, p.1 ≤ a ∧ p.2 ≤ b := fun p hp => by
      simp only [hl, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> simp <;> omega
    have hnd : l.Nodup := by
      have inj : ∀ (n : ℕ) (f : ℕ → ℕ × ℕ), (∀ k < n, ∀ k' < n, f k = f k' → k = k') →
          ((List.range n).map f).Nodup := fun n f h => by
        refine List.nodup_range.map_on fun x hx y hy => ?_
        exact h x (List.mem_range.1 hx) y (List.mem_range.1 hy)
      simp only [hl, List.nodup_append, List.mem_append, List.mem_map, List.mem_range]
      refine ⟨inj _ _ ?_, ⟨inj _ _ ?_, ⟨inj _ _ ?_, inj _ _ ?_, ?_⟩, ?_⟩, ?_⟩
      all_goals
        simp only [Prod.mk.injEq, forall_exists_index, and_imp, or_imp, forall_and,
          forall_apply_eq_imp_iff₂, ne_eq]
      all_goals grind
    have hmap := hnd.map_on (f := P) fun p hp q hq h => by
      have := hP p hp
      have := hP q hq
      simp only [P, Prod.mk.injEq, add_right_inj] at h
      have h1 := congrArg ZMod.val h.1
      have h2 := congrArg ZMod.val h.2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1 h2
      exact Prod.ext h1 h2
    simpa [hl, List.map_map, Function.comp_def, squareTorus_vert, dart] using hmap
  · simp
    omega
  · rw [pathChain_map_range_append, pathChain_map_range_append, pathChain_map_range_append,
      pathChain_map_range_append, pathChain_nil, add_zero]
    simp only [squareTorus_dual_star, rectangleFaces, block]
    rw [Finset.sum_image, Finset.sum_product]
    · have tele : ∀ (h : ℕ → ZMod L × ZMod L × Fin 2 → ZMod 2) (n : ℕ),
          ∑ k ∈ Finset.range n, (h k + h (k + 1)) = h 0 + h n := by
        intro h n
        induction n with
        | zero => simp [ZModModule.add_self]
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, add_assoc, ← add_assoc (h n), ZModModule.add_self,
            zero_add]
      let H : ℕ → ℕ → ZMod L × ZMod L × Fin 2 → ZMod 2 := fun x y =>
        Pi.single (i + (x : ZMod L), j + (y : ZMod L), 0) 1
      let V : ℕ → ℕ → ZMod L × ZMod L × Fin 2 → ZMod 2 := fun x y =>
        Pi.single (i + (x : ZMod L), j + (y : ZMod L), 1) 1
      have hface : ∀ x y : ℕ, faceVec L (i + (x : ZMod L), j + (y : ZMod L)) =
          (H x y + H x (y + 1)) + (V x y + V (x + 1) y) := fun x y => by
        simp only [faceVec, H, V, Nat.cast_succ, ← add_assoc]
      have inner : ∀ x : ℕ,
          ∑ y ∈ Finset.range b, faceVec L (i + (x : ZMod L), j + (y : ZMod L)) =
            (H x 0 + H x b) +
              ((∑ y ∈ Finset.range b, V x y) + ∑ y ∈ Finset.range b, V (x + 1) y) := fun x => by
        simp only [hface]
        rw [Finset.sum_add_distrib, tele (fun y => H x y) b, Finset.sum_add_distrib]
      simp only [inner]
      rw [Finset.sum_add_distrib (f := fun x => H x 0 + H x b),
        tele (fun x => ∑ y ∈ Finset.range b, V x y) a, Finset.sum_add_distrib,
        ← Finset.sum_range_reflect (fun x => H x b) a,
        ← Finset.sum_range_reflect (fun y => V 0 y) b]
      have hW : ∑ k ∈ Finset.range a, Pi.single ((squareTorus L).edge (dart 2 (a - k, b))) 1 =
          ∑ k ∈ Finset.range a, H (a - 1 - k) b := Finset.sum_congr rfl fun k hk => by
        rw [Finset.mem_range] at hk
        simp only [squareTorus_edge, dart, P, H, squareTorusEdge, Fin.isValue]
        rw [add_sub_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_sub (by omega),
          Nat.sub_right_comm]
      have hS : ∑ k ∈ Finset.range b, Pi.single ((squareTorus L).edge (dart 3 (0, b - k))) 1 =
          ∑ k ∈ Finset.range b, V 0 (b - 1 - k) := Finset.sum_congr rfl fun k hk => by
        rw [Finset.mem_range] at hk
        simp only [squareTorus_edge, dart, P, V, squareTorusEdge, Fin.isValue]
        rw [add_sub_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_sub (by omega),
          Nat.sub_right_comm]
      rw [hW, hS]
      simp only [squareTorus_edge, dart, P, squareTorusEdge, Fin.isValue, H, V]
      abel
    · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq h
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hq
      simp only [Prod.mk.injEq, add_right_inj] at h
      have h1 := congrArg ZMod.val h.1
      have h2 := congrArg ZMod.val h.2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1 h2
      exact Prod.ext h1 h2

end ToricCode.Rectangle
