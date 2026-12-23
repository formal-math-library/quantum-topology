/-
Tests for efficient graph maps.
-/
import Canon.Lemmas.Published5.CatMap
import Canon.Lemmas.Published5.DumbbellTwist
import Canon.Lemmas.Published5.TorusQuarterTurn
import Canon.Published5.EfficientGraphMap
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Tests for efficient graph maps

The graph map determines the homeomorphism up to homotopy on the punctured surface, and the
homeomorphism permutes the punctures.  The peripheral subgraph is invariant, no power of the graph
map takes another edge into it, and the transition matrix of the other edges is irreducible.

Examples: the linear automorphism of the punctured torus with the matrix `[2, 1; 1, 1]` and the
quarter turn have irreducible and efficient representatives without peripheral loops; the rotation
and the reflection of a sphere with three punctures have one with two peripheral loops, and so has
the identity, along a graph map that takes the other edge over one of the loops.  The quarter turn
also has an irreducible representative which is not efficient, because its square backtracks.
The identity of the punctured torus has no irreducible representative along the same graph, and the
homeomorphisms of an annulus have none along its core.
-/

namespace Published5

namespace EfficientGraphMapSanity

open Set unitInterval

variable {Γ : CombinatorialMap} {S : Type*} [TopologicalSpace S] {A : Finset S}
  {j : Γ.surface ≃ₜ ((A : Set S)ᶜ : Set S)} {P : Set Γ.H} {g : Γ.H → List Γ.H} {φ φ' : S ≃ₜ S}

/-! ### The homeomorphism and its graph map -/

/-- The homeomorphism permutes the punctures. -/
theorem image_eq (h : IsIrreducibleEfficient Γ A j P g φ) : φ '' A = A := by
  obtain ⟨ψ, H, -, h0, -⟩ := h.represents
  refine (eq_of_subset_of_ncard_le (fun a ha => ?_) (ncard_image_of_injective _ φ.injective).le
    (A.finite_toSet.image φ)).symm
  refine ⟨φ.symm a, ?_, φ.apply_symm_apply a⟩
  by_contra hb
  refine (H (0, j.symm ⟨_, hb⟩)).2 ?_
  rw [h0, j.apply_symm_apply, φ.apply_symm_apply]
  exact ha

/-- A point of the unit interval lies in one of `n` equal parts. -/
theorem exists_part {n : ℕ} (hn : n ≠ 0) (x : I) :
    ∃ (i : Fin n) (s : I), n * (x : ℝ) = i + s := by
  rcases x.2.2.eq_or_lt with hx | hx
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact ⟨Fin.last m, 1, by simp [hx]⟩
  · have h0 : 0 ≤ n * (x : ℝ) := mul_nonneg n.cast_nonneg x.2.1
    have h1 : n * (x : ℝ) < n := mul_lt_of_lt_one_right (by positivity) hx
    refine ⟨⟨⌊n * (x : ℝ)⌋₊, (Nat.floor_lt h0).2 h1⟩, ⟨n * x - ⌊n * (x : ℝ)⌋₊, ?_, ?_⟩, by simp⟩
    · linarith [Nat.floor_le h0]
    · linarith [Nat.lt_floor_add_one (n * (x : ℝ))]

/-- Two maps along the same edge paths agree on the graph. -/
theorem eq_of_runsAlong {ψ ψ' : Γ.surface → Γ.surface} (h : RunsAlong Γ ψ g)
    (h' : RunsAlong Γ ψ' g) (a : Γ.H) (x : I) :
    ψ (Γ.stripPoint a x 0) = ψ' (Γ.stripPoint a x 0) := by
  obtain ⟨i, s, hx⟩ := exists_part (mt List.length_eq_zero_iff.1 (h a).1) x
  rw [(h a).2 i x s hx, (h' a).2 i x s hx]

/-- **The graph map determines the homeomorphism** up to homotopy on the punctured surface. -/
theorem homotopic (h : IsIrreducibleEfficient Γ A j P g φ)
    (h' : IsIrreducibleEfficient Γ A j P g φ') :
    ∃ H : C(I × Γ.surface, ((A : Set S)ᶜ : Set S)),
      (∀ z, (H (0, z) : S) = φ (j z)) ∧ ∀ z, (H (1, z) : S) = φ' (j z) := by
  obtain ⟨ψ, H, hψ, h0, h1⟩ := h.represents
  obtain ⟨ψ', H', hψ', h0', h1'⟩ := h'.represents
  have key (f : C(Γ.surface, ((A : Set S)ᶜ : Set S))) :
      f.Homotopic (f.comp ((squeeze Γ).comp (.prodMk (.const _ 1) (.id _)))) :=
    ⟨{ toContinuousMap := f.comp (squeeze Γ)
       map_zero_left z := congrArg f (squeeze_zero Γ z)
       map_one_left _ := rfl }⟩
  let J : C(Γ.surface, ((A : Set S)ᶜ : Set S)) := ⟨j, j.continuous⟩
  have e (H : C(I × Γ.surface, ((A : Set S)ᶜ : Set S))) (ψ : C(Γ.surface, Γ.surface))
      (h1 : ∀ z, H (1, z) = j (ψ z)) : (H.curry 0).Homotopic (J.comp ψ) :=
    ⟨{ toContinuousMap := H, map_zero_left := fun _ => rfl, map_one_left := h1 }⟩
  have hr : (J.comp ψ).comp ((squeeze Γ).comp (.prodMk (.const _ 1) (.id _))) =
      (J.comp ψ').comp ((squeeze Γ).comp (.prodMk (.const _ 1) (.id _))) := by
    ext1 z
    obtain ⟨a, x, hz⟩ := squeeze_one Γ z
    refine congrArg j ?_
    change ψ (squeeze Γ (1, z)) = ψ' (squeeze Γ (1, z))
    rw [hz, eq_of_runsAlong hψ hψ']
  obtain ⟨G⟩ := ((e H ψ h1).trans (key _)).trans (hr ▸ ((e H' ψ' h1').trans (key _)).symm)
  exact ⟨G.toContinuousMap, fun z => (congrArg Subtype.val (G.map_zero_left z)).trans (h0 z),
    fun z => (congrArg Subtype.val (G.map_one_left z)).trans (h0' z)⟩

/-- The notion does not depend on the name of the surface: a homeomorphism `f` carries an
irreducible and efficient representative of `φ` over to one of the conjugate of `φ`. -/
theorem conj {S' : Type*} [TopologicalSpace S'] (f : S ≃ₜ S') {A' : Finset S'}
    {j' : Γ.surface ≃ₜ ((A' : Set S')ᶜ : Set S')} (hA : f '' A = A')
    (hj : ∀ z, (j' z : S') = f (j z)) (h : IsIrreducibleEfficient Γ A j P g φ) :
    IsIrreducibleEfficient Γ A' j' P g ((f.symm.trans φ).trans f) where
  valence := h.valence
  represents := by
    obtain ⟨ψ, H, hψ, h0, h1⟩ := h.represents
    refine ⟨ψ, ⟨fun p => ⟨f (H p), fun hp => ?_⟩, by fun_prop⟩, hψ, fun z => ?_, fun z => ?_⟩
    · rw [← hA] at hp
      exact (H p).2 (f.injective.mem_set_image.1 hp)
    · simp [hj, h0]
    · exact Subtype.ext (by simp [hj, h1])
  isPeripheral := h.isPeripheral
  permutes := h.permutes
  irreducible := h.irreducible
  noBacktracking := h.noBacktracking

/-! ### Edge paths -/

/-- The identity takes every edge along itself. -/
theorem runsAlong_id (Γ : CombinatorialMap) : RunsAlong Γ id fun h => [h] := by
  refine fun h => ⟨List.cons_ne_nil _ _, fun i x s hx => ?_⟩
  obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : x = s := Subtype.ext (by simpa using hx)
  rfl

/-- The edge paths of opposite half-edges have the same number of edges, since they have the same
points at the vertices. -/
theorem length_dvd {ψ : Γ.surface → Γ.surface} (hψ : RunsAlong Γ ψ g) (h : Γ.H) :
    (g h).length ∣ (g (Γ.opp h)).length := by
  have h0 : 0 < (g h).length := List.length_pos_iff.2 (hψ h).1
  have h0' : (0 : ℝ) < (g h).length := by exact_mod_cast h0
  have h1 : (1 : ℝ) ≤ (g h).length := by exact_mod_cast h0
  let x : I := ⟨1 / (g h).length, by positivity, (div_le_one h0').2 h1⟩
  have hx : (g h).length * (x : ℝ) = 1 := mul_one_div_cancel h0'.ne'
  have e := (hψ h).2 ⟨0, h0⟩ x 1 (by simp [hx])
  obtain ⟨i, s, hs⟩ := exists_part (mt List.length_eq_zero_iff.1 (hψ (Γ.opp h)).1) (σ x)
  rw [← stripPoint_opp Γ h x, (hψ (Γ.opp h)).2 i (σ x) s hs] at e
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (i : ℝ) + s = m := by
    by_cases hs1 : (s : ℝ) ∈ Ioo (0 : ℝ) 1
    · rcases eq_or_of_stripPoint_eq hs1 e with h | h
      · exact absurd (congrArg Subtype.val h.2) (by simpa using hs1.2.ne')
      · have := congrArg Subtype.val h.2
        simp at this
        linarith [hs1.1]
    · rcases s.2.1.eq_or_lt with h | h
      · exact ⟨i, by simp [← h]⟩
      · exact ⟨i + 1, by simp [le_antisymm s.2.2 (not_lt.1 fun h' => hs1 ⟨h, h'⟩)]⟩
  have key : ((g (Γ.opp h)).length : ℤ) =
      (g h).length * ((g (Γ.opp h)).length - m : ℤ) := by
    have h2 : ((g (Γ.opp h)).length : ℝ) = (g h).length * ((g (Γ.opp h)).length - m) := by
      rw [← hm, ← hs, coe_symm_eq]
      linear_combination -((g (Γ.opp h)).length : ℝ) * hx
    exact_mod_cast h2
  exact Int.natCast_dvd_natCast.1 ⟨_, key⟩

/-- The edge path of the opposite half-edge is the reversed edge path. -/
theorem opp_path {ψ : Γ.surface → Γ.surface} (hψ : RunsAlong Γ ψ g) (h : Γ.H) :
    g (Γ.opp h) = ((g h).map Γ.opp).reverse := by
  have hl : (g (Γ.opp h)).length = (g h).length :=
    Nat.dvd_antisymm (by simpa [Γ.opp_opp] using length_dvd hψ (Γ.opp h)) (length_dvd hψ h)
  refine List.ext_getElem (by simp [hl]) fun n hn _ => ?_
  have hn1 : n < (g h).length := hl ▸ hn
  have hi : (g h).length - 1 - n < (g h).length := by lia
  have h0 : (0 : ℝ) < (g h).length := by exact_mod_cast (n.zero_le.trans_lt hn1)
  have hc : (((g h).length - 1 - n : ℕ) : ℝ) = (g h).length - 1 - n := by
    rw [Nat.sub_sub, Nat.cast_sub (by lia)]
    push_cast
    ring
  have hn2 : (n : ℝ) + 1 ≤ (g h).length := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  let x : I := ⟨((g h).length - n - 2 / 3) / (g h).length, div_nonneg (by linarith) h0.le,
    (div_le_one h0).2 (by linarith)⟩
  have hx : (g h).length * (x : ℝ) = (g h).length - n - 2 / 3 := mul_div_cancel₀ _ h0.ne'
  have e := (hψ h).2 ⟨_, hi⟩ x ⟨1 / 3, by norm_num, by norm_num⟩ (by rw [hx, hc]; ring)
  have hx' : ((g (Γ.opp h)).length : ℝ) * (σ x : ℝ) = n + 2 / 3 := by
    rw [hl, coe_symm_eq, mul_sub, hx]
    ring
  rw [← stripPoint_opp Γ h x,
    (hψ (Γ.opp h)).2 ⟨n, hn⟩ (σ x) ⟨2 / 3, by norm_num, by norm_num⟩ hx'] at e
  rcases eq_or_of_stripPoint_eq (by norm_num) e.symm with ⟨-, h⟩ | ⟨h, -⟩
  · norm_num at h
  · rw [List.getElem_reverse, List.getElem_map]
    simpa using h

/-- The edge path of a half-edge is connected: each edge starts where the one before it ends. -/
theorem isChain_path {ψ : Γ.surface → Γ.surface} (hψ : RunsAlong Γ ψ g) (h : Γ.H) :
    (g h).IsChain fun a b => Γ.rot.SameCycle (Γ.opp a) b := by
  refine List.isChain_iff_getElem.2 fun n hn => sameCycle_of_stripPoint_eq ?_
  have h0 : (0 : ℝ) < (g h).length := by exact_mod_cast n.succ_pos.trans hn
  have h1 : (n : ℝ) + 1 ≤ (g h).length := by exact_mod_cast hn.le
  have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
  let x : I := ⟨(n + 1) / (g h).length, by positivity, (div_le_one h0).2 h1⟩
  have hx : (g h).length * (x : ℝ) = n + 1 := mul_div_cancel₀ _ h0.ne'
  have e1 := (hψ h).2 ⟨n, n.lt_succ_self.trans hn⟩ x 1 hx
  have e2 := (hψ h).2 ⟨n + 1, hn⟩ x 0 (by simp [hx])
  have e3 := stripPoint_opp Γ (g h)[n] 1
  rw [symm_one] at e3
  exact e3.trans (e1.symm.trans e2)

/-- The powers of a graph map that takes each half-edge to one half-edge do the same. -/
theorem iteratedPath_singleton (t : Γ.H → Γ.H) (k : ℕ) (h : Γ.H) :
    iteratedPath Γ (fun h => [t h]) k h = [t^[k] h] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedPath, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg (List.flatMap _) ih

/-! ### The transition matrix -/

open Classical in
/-- The transition matrix of a graph map: how often the edge path of `e` crosses `e'`. -/
noncomputable def transitionMatrix (Γ : CombinatorialMap) (g : Γ.H → List Γ.H) :
    Matrix Γ.Edge Γ.Edge ℤ :=
  fun e e' => ((g (Quotient.out e)).map Γ.edge).count e'

/-- The two half-edges of an edge. -/
theorem edge_eq_iff {a b : Γ.H} : Γ.edge a = Γ.edge b ↔ b = a ∨ b = Γ.opp a := by
  refine Quotient.eq.trans ⟨fun h => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih ⟨n, rfl⟩ with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, Γ.opp_opp])
  · rintro (rfl | rfl)
    · exact .refl _ _
    · exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)

/-- An entry of the transition matrix is positive when the edge path of one of the two half-edges
crosses the edge. -/
theorem transitionMatrix_pos_iff {ψ : Γ.surface → Γ.surface} (hψ : RunsAlong Γ ψ g) (h : Γ.H)
    (e : Γ.Edge) : 0 < transitionMatrix Γ g (Γ.edge h) e ↔ ∃ a ∈ g h, Γ.edge a = e := by
  classical
  have h1 : 0 < transitionMatrix Γ g (Γ.edge h) e ↔
      ∃ a ∈ g (Quotient.out (Γ.edge h)), Γ.edge a = e := by
    rw [transitionMatrix, Nat.cast_pos, List.count_pos_iff, List.mem_map]
  have h2 : Γ.edge h = Γ.edge (Quotient.out (Γ.edge h)) := (Quotient.out_eq _).symm
  rw [h1]
  rcases edge_eq_iff.1 h2 with h3 | h3
  · rw [h3]
  · rw [h3, opp_path hψ]
    simp only [List.mem_reverse, List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, edge_eq_iff.2 (Or.inr rfl)⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, (edge_eq_iff.2 (Or.inr rfl)).symm⟩

/-- A half-edge of the edge path of a power gives a path in the graph of positive entries. -/
theorem exists_path {ψ : Γ.surface → Γ.surface} (hψ : RunsAlong Γ ψ g) (k : ℕ) {h a : Γ.H}
    (ha : a ∈ iteratedPath Γ g k h) : letI := (transitionMatrix Γ g).toQuiver
    ∃ p : Quiver.Path (Γ.edge h) (Γ.edge a), p.length = k := by
  let := (transitionMatrix Γ g).toQuiver
  induction k generalizing a with
  | zero =>
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    rw [iteratedPath, Function.iterate_succ_apply', List.mem_flatMap] at ha
    obtain ⟨b, hb, ha⟩ := ha
    obtain ⟨p, hp⟩ := ih hb
    exact ⟨p.cons ⟨(transitionMatrix_pos_iff hψ b _).2 ⟨a, ha, rfl⟩⟩, by simp [hp]⟩

/-- A path in the graph of positive entries comes from the edge path of a power. -/
theorem exists_mem_iteratedPath {ψ : Γ.surface → Γ.surface} (hψ : RunsAlong Γ ψ g) (h : Γ.H)
    (e : Γ.Edge) : letI := (transitionMatrix Γ g).toQuiver
    ∀ p : Quiver.Path (Γ.edge h) e, ∃ a ∈ iteratedPath Γ g p.length h, Γ.edge a = e := by
  let := (transitionMatrix Γ g).toQuiver
  intro p
  induction p with
  | nil => exact ⟨h, List.mem_singleton.2 rfl, rfl⟩
  | cons p f ih =>
    obtain ⟨b, hb, rfl⟩ := ih
    obtain ⟨a, ha, hae⟩ := (transitionMatrix_pos_iff hψ b _).1 f.down
    refine ⟨a, ?_, hae⟩
    rw [Quiver.Path.length_cons, iteratedPath, Function.iterate_succ_apply', List.mem_flatMap]
    exact ⟨b, hb, ha⟩

/-- Outside the peripheral subgraph, a power of the graph map takes an edge across a given edge. -/
theorem exists_mem_edge_eq (h : IsIrreducibleEfficient Γ A j P g φ) {a a' : Γ.H}
    (ha : a ∉ peripheralSubgraph Γ P) (ha' : a' ∉ peripheralSubgraph Γ P) :
    ∃ k > 0, ∃ c ∈ iteratedPath Γ g k a, Γ.edge c = Γ.edge a' := by
  obtain ⟨k, hk, hc | hc⟩ := h.irreducible a ha a' ha'
  exacts [⟨k, hk, _, hc, rfl⟩, ⟨k, hk, _, hc, (edge_eq_iff.2 (Or.inr rfl)).symm⟩]

/-- The peripheral subgraph is invariant. -/
theorem mem_peripheralSubgraph (h : IsIrreducibleEfficient Γ A j P g φ) {a b : Γ.H}
    (ha : a ∈ peripheralSubgraph Γ P) (hb : b ∈ g a) : b ∈ peripheralSubgraph Γ P := by
  obtain ⟨e, he⟩ := h.permutes
  rw [he ⟨a, ha⟩, List.mem_singleton] at hb
  exact hb ▸ (e ⟨a, ha⟩).2

/-- At every vertex some edge lies outside the peripheral subgraph. -/
theorem exists_notMem_peripheralSubgraph (h : IsIrreducibleEfficient Γ A j P g φ) (a : Γ.H) :
    ∃ b, Γ.rot.SameCycle a b ∧ b ∉ peripheralSubgraph Γ P := by
  have h1 : Γ.rot.SameCycle a (Γ.rot a) := ⟨1, rfl⟩
  have h2 : Γ.rot.SameCycle a (Γ.rot (Γ.rot a)) := ⟨2, rfl⟩
  have hv := h.valence a
  have hv' := (h.valence (Γ.rot a)).1
  have hP {b c : Γ.H} (hb : b ∈ P) (hc : c ∈ P) (hbc : Γ.rot.SameCycle b c) : b = c :=
    h.isPeripheral.2.2 b hb c hc hbc
  have hP' {b c : Γ.H} (hb : Γ.opp b ∈ P) (hc : Γ.opp c ∈ P) (hbc : Γ.rot.SameCycle b c) :
      b = c := by
    have e (b : Γ.H) : Γ.facePerm (Γ.opp b) = Γ.rot.symm b :=
      congrArg Γ.rot.symm (Γ.opp_opp b)
    refine Γ.rot.symm.injective (hP (e b ▸ h.isPeripheral.1 _ hb) (e c ▸ h.isPeripheral.1 _ hc) ?_)
    exact hbc.symm_apply_left.symm_apply_right
  by_contra! hn
  rcases hn a (.refl _ _) with ha | ha <;> rcases hn _ h1 with hb | hb <;>
    rcases hn _ h2 with hc | hc
  · exact hv.1 (hP ha hb h1).symm
  · exact hv.1 (hP ha hb h1).symm
  · exact hv.2 (hP ha hc h2).symm
  · exact hv' (hP' hb hc (h1.symm.trans h2)).symm
  · exact hv' (hP hb hc (h1.symm.trans h2)).symm
  · exact hv.2 (hP' ha hc h2).symm
  · exact hv.1 (hP' ha hb h1).symm
  · exact hv.1 (hP' ha hb h1).symm

/-- If the surface is infinite, then some edge lies outside the peripheral subgraph. -/
theorem exists_notMem [Infinite S] (h : IsIrreducibleEfficient Γ A j P g φ) :
    ∃ a, a ∉ peripheralSubgraph Γ P := by
  obtain ⟨s, hs⟩ := A.finite_toSet.infinite_compl.nonempty
  obtain ⟨a, -, -⟩ := j.symm ⟨s, hs⟩
  obtain ⟨b, -, hb⟩ := exists_notMem_peripheralSubgraph h a
  exact ⟨b, hb⟩

/-- **No power takes an edge outside the peripheral subgraph into it**: the edges outside are those
which do not end up there. -/
theorem notMem_peripheralSubgraph_iff (h : IsIrreducibleEfficient Γ A j P g φ) (a : Γ.H) :
    a ∉ peripheralSubgraph Γ P ↔ ∀ k, ∃ b ∈ iteratedPath Γ g k a, b ∉ peripheralSubgraph Γ P := by
  let := (transitionMatrix Γ g).toQuiver
  obtain ⟨ψ, -, hψ, -⟩ := h.represents
  constructor
  · intro ha k
    by_contra hk
    push Not at hk
    have h1 (m : ℕ) : ∀ b ∈ iteratedPath Γ g (k + m) a, b ∈ peripheralSubgraph Γ P := by
      induction m with
      | zero => exact hk
      | succ m ih =>
        intro b hb
        rw [← add_assoc, iteratedPath, Function.iterate_succ_apply', List.mem_flatMap] at hb
        obtain ⟨c, hc, hb⟩ := hb
        exact mem_peripheralSubgraph h (ih c hc) hb
    obtain ⟨n, hn, c, hc, hca⟩ := exists_mem_edge_eq h ha ha
    have hp := exists_path hψ n hc
    rw [hca] at hp
    obtain ⟨p, hp⟩ := hp
    have hq (m : ℕ) : ∃ q : Quiver.Path (Γ.edge a) (Γ.edge a), m ≤ q.length := by
      induction m with
      | zero => exact ⟨.nil, le_rfl⟩
      | succ m ih =>
        obtain ⟨q, hq⟩ := ih
        exact ⟨q.comp p, by rw [Quiver.Path.length_comp]; lia⟩
    obtain ⟨q, hq⟩ := hq k
    obtain ⟨b, hb, hba⟩ := exists_mem_iteratedPath hψ a _ q
    have h2 := h1 (q.length - k) b (by rwa [Nat.add_sub_cancel' hq])
    rcases edge_eq_iff.1 hba.symm with rfl | rfl
    exacts [ha h2, ha (h2.symm.imp_left fun h => by rwa [Γ.opp_opp] at h)]
  · intro hk
    obtain ⟨b, hb, h1⟩ := hk 0
    rwa [List.mem_singleton.1 hb] at h1

/-- The edges outside the peripheral subgraph. -/
def outerEdges (Γ : CombinatorialMap) (P : Set Γ.H) : Set Γ.Edge :=
  (Γ.edge '' peripheralSubgraph Γ P)ᶜ

/-- **The transition matrix of the edges outside the peripheral subgraph is irreducible.** -/
theorem isIrreducible_transitionMatrix (h : IsIrreducibleEfficient Γ A j P g φ) :
    ((transitionMatrix Γ g).submatrix (fun e : outerEdges Γ P => e.1)
      fun e => e.1).IsIrreducible := by
  let := ((transitionMatrix Γ g).submatrix (fun e : outerEdges Γ P => e.1) fun e => e.1).toQuiver
  obtain ⟨ψ, -, hψ, -⟩ := h.represents
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun e e' => ?_⟩
  obtain ⟨a, ha⟩ := Quotient.exists_rep e.1
  obtain ⟨a', ha'⟩ := Quotient.exists_rep e'.1
  have key (k : ℕ) (e'' : outerEdges Γ P) :
      ∀ c ∈ iteratedPath Γ g k a, Γ.edge c = e'' → ∃ p : Quiver.Path e e'', p.length = k := by
    induction k generalizing e'' with
    | zero =>
      intro c hc hce
      obtain rfl := List.mem_singleton.1 hc
      obtain rfl : e = e'' := Subtype.ext (ha.symm.trans hce)
      exact ⟨.nil, rfl⟩
    | succ k ih =>
      intro c hc hce
      rw [iteratedPath, Function.iterate_succ_apply', List.mem_flatMap] at hc
      obtain ⟨b, hb, hc⟩ := hc
      have hb' : Γ.edge b ∈ outerEdges Γ P := by
        rintro ⟨d, hd, hdb⟩
        refine e''.2 ⟨c, mem_peripheralSubgraph h ?_ hc, hce⟩
        rcases edge_eq_iff.1 hdb with rfl | rfl
        exacts [hd, hd.symm.imp_right fun h => by rwa [Γ.opp_opp]]
      obtain ⟨p, hp⟩ := ih ⟨_, hb'⟩ b hb rfl
      exact ⟨p.cons ⟨(transitionMatrix_pos_iff hψ b _).2 ⟨c, hc, hce⟩⟩, congrArg (· + 1) hp⟩
  obtain ⟨k, hk, c, hc, hca⟩ := exists_mem_edge_eq h (fun h => e.2 ⟨a, h, ha⟩)
    fun h => e'.2 ⟨a', h, ha'⟩
  obtain ⟨p, hp⟩ := key k e' c hc (hca.trans ha')
  exact ⟨p, hp.symm ▸ hk⟩

/-- **Without peripheral loops** a graph map is irreducible and efficient exactly when the vertices
have valence at least three, it represents the homeomorphism, its transition matrix is irreducible,
and none of its powers backtracks. -/
theorem isIrreducibleEfficient_empty_iff : IsIrreducibleEfficient Γ A j ∅ g φ ↔
    (∀ h, Γ.rot h ≠ h ∧ Γ.rot (Γ.rot h) ≠ h) ∧
    (∃ (ψ : C(Γ.surface, Γ.surface)) (H : C(I × Γ.surface, ((A : Set S)ᶜ : Set S))),
      RunsAlong Γ ψ g ∧ (∀ z, (H (0, z) : S) = φ (j z)) ∧ ∀ z, H (1, z) = j (ψ z)) ∧
    (transitionMatrix Γ g).IsIrreducible ∧
    ∀ k h, (iteratedPath Γ g k h).IsChain fun a b => b ≠ Γ.opp a := by
  let := (transitionMatrix Γ g).toQuiver
  have hr (a : Γ.H) : a ∉ peripheralSubgraph Γ ∅ := fun h => h.elim id id
  constructor
  · intro h
    obtain ⟨ψ, -, hψ, -⟩ := h.represents
    refine ⟨h.valence, h.represents, ⟨fun _ _ => Nat.cast_nonneg _, fun e e' => ?_⟩,
      fun k a => h.noBacktracking k a (hr a)⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep e
    obtain ⟨a', rfl⟩ := Quotient.exists_rep e'
    obtain ⟨k, hk, c, hc, hca⟩ := exists_mem_edge_eq h (hr a) (hr a')
    obtain ⟨q, hq⟩ := exists_path hψ k hc
    change ∃ r : Quiver.Path (Γ.edge a) (Γ.edge a'), 0 < r.length
    rw [← hca]
    exact ⟨q, hq.symm ▸ hk⟩
  · rintro ⟨hv, hr', hi, hb⟩
    refine ⟨hv, hr', ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩,
      ⟨1, fun a => (hr a a.2).elim⟩, fun a _ a' _ => ?_, fun k a _ => hb k a⟩
    obtain ⟨ψ, -, hψ, -⟩ := hr'
    obtain ⟨p, hp⟩ := hi.connected (Γ.edge a) (Γ.edge a')
    obtain ⟨b, hb, hba⟩ := exists_mem_iteratedPath hψ a _ p
    refine ⟨p.length, hp, (edge_eq_iff.1 hba).imp (fun h => ?_) fun h => ?_⟩
    · exact (congrArg (· ∈ _) h).mpr hb
    · exact (congrArg (· ∈ _) ((congrArg Γ.opp h).trans (Γ.opp_opp b))).mpr hb

/-! ### A pseudo-Anosov homeomorphism of the punctured torus -/

/-- The edge paths of the loops and their images run in the positive direction only, those of the
opposite half-edges in the negative one. -/
theorem lt_two_of_mem_iteratedPath (k : ℕ) {h a : Fin 4}
    (ha : a ∈ iteratedPath torusRose catGraphMap k h) : a < 2 ↔ h < 2 := by
  induction k generalizing a with
  | zero => rw [List.mem_singleton.1 ha]
  | succ k ih =>
    rw [iteratedPath, Function.iterate_succ_apply', List.mem_flatMap] at ha
    obtain ⟨b, hb, ha⟩ := ha
    have key : ∀ b a : Fin 4, a ∈ catGraphMap b → (a < 2 ↔ b < 2) := by decide
    exact (key b a ha).trans (ih hb)

/-- The graph map with `a ↦ a a b` and `b ↦ a b` is an **irreducible and efficient representative of
the linear automorphism of the torus** with the matrix `[2, 1; 1, 1]`, relative to the origin. -/
theorem isIrreducibleEfficient_catMap :
    IsIrreducibleEfficient torusRose {0} torusHomeomorph ∅ catGraphMap catMap where
  valence := by
    have key : ∀ h : Fin 4, torusRose.rot h ≠ h ∧ torusRose.rot (torusRose.rot h) ≠ h := by decide
    exact key
  represents := by
    obtain ⟨H⟩ := catMap.homotopic
    refine ⟨catMap.alongPaths, ⟨fun p => Homeomorph.setCongr (by simp) (H p),
      by fun_prop⟩, fun h =>
      ⟨by revert h; decide, catMap.alongPaths_stripPoint h⟩, fun z => ?_, fun z => ?_⟩
    · exact congrArg Subtype.val (H.map_zero_left z)
    · exact congrArg (Homeomorph.setCongr _) (H.map_one_left z)
  isPeripheral := ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  permutes := ⟨1, fun h => h.2.elim False.elim False.elim⟩
  irreducible h _ h' _ := by
    have key : ∀ h h' : Fin 4, h' ∈ iteratedPath torusRose catGraphMap 1 h ∨
      h' + 2 ∈ iteratedPath torusRose catGraphMap 1 h := by decide
    exact ⟨1, one_pos, key h h'⟩
  noBacktracking k h _ := by
    refine (List.pairwise_of_forall_mem_list fun a ha b hb => ?_).isChain
    have key : ∀ a b : Fin 4, (a < 2 ↔ b < 2) → b ≠ a + 2 := by decide
    exact key a b ((lt_two_of_mem_iteratedPath k ha).trans (lt_two_of_mem_iteratedPath k hb).symm)

/-- The automorphism followed by a translation moves the puncture, so it has no such
representative. -/
theorem not_isIrreducibleEfficient_add (v : UnitAddCircle × UnitAddCircle) (hv : v ≠ 0) :
    ¬ IsIrreducibleEfficient torusRose {0} torusHomeomorph ∅ catGraphMap
      (catMap.trans (.addRight v)) := by
  intro h
  have h0 := image_eq h
  simp [catMap.catMap_zero, hv] at h0

/-- The identity of the punctured torus maps every loop to itself.  This graph map is not
irreducible, whatever loops are taken to be peripheral. -/
theorem not_isIrreducibleEfficient_refl (P : Set torusRose.H) :
    ¬ IsIrreducibleEfficient torusRose {0} torusHomeomorph P (fun h => [h]) (.refl _) := by
  intro h
  have hk (k : ℕ) (a : Fin 4) : iteratedPath torusRose (fun h => [h]) k a = [a] :=
    Function.iterate_fixed rfl k
  have hP (a : Fin 4) : a ∉ P := by
    intro ha
    have h1 (a : Fin 4) (ha : a ∈ P) : a + 1 ∈ P :=
      torusRose.facePerm_apply a ▸ h.isPeripheral.1 a ha
    refine h.isPeripheral.2.1 a ha ?_
    have := h1 _ (h1 _ ha)
    rwa [add_assoc] at this
  obtain ⟨k, -, hk'⟩ := h.irreducible (0 : Fin 4) (fun h => h.elim (hP _) (hP _)) (1 : Fin 4)
    fun h => h.elim (hP _) (hP _)
  rw [hk] at hk'
  revert hk'
  decide

/-! ### The quarter turn of the punctured torus -/

/-- The quarter turn of the torus takes the loops `a` and `b` to `b` and `a⁻¹`.  This graph map is
**irreducible and efficient**, although its image of a loop crosses only the other loop. -/
theorem isIrreducibleEfficient_quarterTurn :
    IsIrreducibleEfficient torusRose {0} torusHomeomorph ∅ (fun h => [torusRose.rot h])
      torusQuarterTurn where
  valence := by
    have key : ∀ h : Fin 4, torusRose.rot h ≠ h ∧ torusRose.rot (torusRose.rot h) ≠ h := by decide
    exact key
  represents := by
    refine ⟨torusQuarterTurn.turnGraph, ⟨fun p => Homeomorph.setCongr (by simp)
      (torusQuarterTurn.punctured (torusRose.homeomorph p.2)), by fun_prop⟩, fun h =>
      ⟨List.cons_ne_nil _ _, fun i x s hx => ?_⟩, fun z => rfl, fun z => ?_⟩
    · obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : x = s := Subtype.ext (by simpa using hx)
      exact torusQuarterTurn.turnGraph_stripPoint h x
    · exact congrArg (Homeomorph.setCongr _) (torusRose.homeomorph.apply_symm_apply _).symm
  isPeripheral := ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  permutes := ⟨1, fun h => h.2.elim False.elim False.elim⟩
  irreducible h _ h' _ := by
    have key : ∀ h h' : Fin 4, h' ∈ [h + 1] ∨ h' + 2 ∈ [h + 1] ∨ h' ∈ [h + 1 + 1] ∨
      h' + 2 ∈ [h + 1 + 1] := by decide
    rcases key h h' with h1 | h1 | h1 | h1
    exacts [⟨1, one_pos, Or.inl h1⟩, ⟨1, one_pos, Or.inr h1⟩, ⟨2, two_pos, Or.inl h1⟩,
      ⟨2, two_pos, Or.inr h1⟩]
  noBacktracking k h _ := by
    rw [iteratedPath_singleton]
    exact List.isChain_singleton _

/-- When the vertex is moved once around `b`, the quarter turn takes the loops `a` and `b` to `b`
and `b a⁻¹ b⁻¹`.  This graph map does not backtrack and is irreducible, but it is **not efficient**:
its square takes `b` to `b a⁻¹ b⁻¹ b⁻¹ b a b⁻¹`. -/
theorem not_isIrreducibleEfficient_quarterTurn :
    ¬ IsIrreducibleEfficient torusRose {0} torusHomeomorph ∅ torusQuarterTurn.draggedPath
      torusQuarterTurn := by
  intro h
  have h1 := h.noBacktracking 2 (1 : Fin 4) fun h => h.elim id id
  have h2 : iteratedPath torusRose torusQuarterTurn.draggedPath 2 (1 : Fin 4) =
      ([1, 2, 3, 3, 1, 0, 3] : List (Fin 4)) := rfl
  rw [h2] at h1
  revert h1
  decide

/-! ### Symmetries of a sphere with three punctures -/

/-- The two loops of the dumbbell, each with its puncture on the left. -/
def loops : Set dumbbell.H := ({2, 4} : Set (Fin 6))

/-- The peripheral subgraph contains every edge but the one that joins the two loops. -/
theorem notMem_peripheralSubgraph_loops_iff (h : Fin 6) :
    h ∉ peripheralSubgraph dumbbell loops ↔ h = 0 ∨ h = 1 := by
  have key : ∀ h : Fin 6, ¬ ((h = 2 ∨ h = 4) ∨ dumbbell.opp h = 2 ∨ dumbbell.opp h = 4) ↔
      h = 0 ∨ h = 1 := by decide
  exact key h

/-- An involution of the dumbbell that maps the edge between the loops to itself is irreducible and
efficient relative to the loops. -/
theorem isIrreducibleEfficient_involution {t : Fin 6 → Fin 6} (ht : ∀ h, t (t h) = h)
    (h0 : ∀ h, h = 0 ∨ h = 1 ↔ t h = 0 ∨ t h = 1) {φ : dumbbell.surface ≃ₜ dumbbell.surface}
    (hφ : ∀ h x, φ (dumbbell.stripPoint h x 0) = dumbbell.stripPoint (t h) x 0) :
    IsIrreducibleEfficient dumbbell ∅ (complEmptyHomeomorph _) loops (fun h => [t h]) φ where
  valence := by
    have key : ∀ h : Fin 6, dumbbell.rot h ≠ h ∧ dumbbell.rot (dumbbell.rot h) ≠ h := by decide
    exact key
  represents := by
    refine ⟨⟨φ, φ.continuous⟩, ⟨fun p => complEmptyHomeomorph _ (φ p.2), by fun_prop⟩,
      fun h => ⟨List.cons_ne_nil _ _, fun i x s hx => ?_⟩, fun _ => rfl, fun _ => rfl⟩
    obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : x = s := Subtype.ext (by simpa using hx)
    exact hφ h x
  isPeripheral := by
    have h1 : ∀ h : Fin 6, h = 2 ∨ h = 4 → dumbbell.facePerm h = 2 ∨ dumbbell.facePerm h = 4 := by
      decide
    have h2 : ∀ h : Fin 6, h = 2 ∨ h = 4 → ¬ (dumbbell.opp h = 2 ∨ dumbbell.opp h = 4) := by
      decide
    have h3 : ∀ h : Fin 6, h = 2 ∨ h = 4 → ∀ h' : Fin 6, h' = 2 ∨ h' = 4 →
        dumbbell.rot.SameCycle h h' → h = h' := by decide
    exact ⟨h1, h2, h3⟩
  permutes := ⟨(Equiv.mk t t ht ht).subtypeEquiv fun h => not_iff_not.1
    ((notMem_peripheralSubgraph_loops_iff h).trans
      ((h0 h).trans (notMem_peripheralSubgraph_loops_iff (t h)).symm)), fun _ => rfl⟩
  irreducible h hr h' hr' := by
    have key : ∀ h h' : Fin 6, h = 0 ∨ h = 1 → h' = 0 ∨ h' = 1 →
        h' ∈ [h] ∨ dumbbell.opp h' ∈ [h] := by decide
    exact ⟨1, one_pos, key (t h) h' ((h0 h).1 ((notMem_peripheralSubgraph_loops_iff h).1 hr))
      ((notMem_peripheralSubgraph_loops_iff h').1 hr')⟩
  noBacktracking k h _ := by
    rw [iteratedPath_singleton]
    exact List.isChain_singleton _

/-- The rotation of the sphere with three punctures is **irreducible and efficient relative to the
loops** around two of the punctures, which it exchanges. -/
theorem isIrreducibleEfficient_rotation :
    IsIrreducibleEfficient dumbbell ∅ (complEmptyHomeomorph _) loops
      (fun h => [dumbbell.turn h]) dumbbell.rotation :=
  isIrreducibleEfficient_involution (by decide) (by decide) fun _ _ => rfl

/-- So is the reflection, which reverses the orientation and the direction of both loops. -/
theorem isIrreducibleEfficient_reflection :
    IsIrreducibleEfficient dumbbell ∅ (complEmptyHomeomorph _) loops
      (fun h => [dumbbell.flip h]) dumbbell.reflection :=
  isIrreducibleEfficient_involution (by decide) (by decide) dumbbell.reflect_stripPoint

/-- The edge paths of the twisted edge have one direction. -/
theorem eq_or_of_mem_iteratedPath_twistPath (k : ℕ) {h a : Fin 6}
    (ha : a ∈ iteratedPath dumbbell dumbbell.twistPath k h) :
    (h = 0 → a = 0 ∨ a = 3) ∧ (h = 1 → a = 1 ∨ a = 2) := by
  induction k generalizing a with
  | zero =>
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨Or.inl, Or.inl⟩
  | succ k ih =>
    rw [iteratedPath, Function.iterate_succ_apply', List.mem_flatMap] at ha
    obtain ⟨b, hb, ha⟩ := ha
    have key : ∀ b a : Fin 6, a ∈ dumbbell.twistPath b →
      (b = 0 ∨ b = 3 → a = 0 ∨ a = 3) ∧ (b = 1 ∨ b = 2 → a = 1 ∨ a = 2) := by decide
    exact ⟨fun h => (key b a ha).1 ((ih hb).1 h), fun h => (key b a ha).2 ((ih hb).2 h)⟩

/-- When the vertex of a loop has moved once around it, the identity takes the edge that joins the
loops over this loop and then along itself.  This graph map is **irreducible and efficient** too:
the other edges may run over the peripheral loops. -/
theorem isIrreducibleEfficient_twist :
    IsIrreducibleEfficient dumbbell ∅ (complEmptyHomeomorph _) loops dumbbell.twistPath
      (.refl _) where
  valence := by
    have key : ∀ h : Fin 6, dumbbell.rot h ≠ h ∧ dumbbell.rot (dumbbell.rot h) ≠ h := by decide
    exact key
  represents := by
    obtain ⟨H⟩ := dumbbell.twist_homotopic
    refine ⟨dumbbell.twist.comp (.prodMk (.const _ 1) (.id _)),
      ⟨fun p => complEmptyHomeomorph _ (H p), by fun_prop⟩,
      fun h => ⟨by revert h; decide, dumbbell.twist_one h⟩, fun z => ?_, fun z => ?_⟩
    · exact congrArg (fun z => (complEmptyHomeomorph _ z).1) (H.map_zero_left z)
    · exact congrArg (complEmptyHomeomorph _) (H.map_one_left z)
  isPeripheral := isIrreducibleEfficient_rotation.isPeripheral
  permutes := by
    have key : ∀ h : Fin 6, h = 0 ∨ h = 1 ∨ dumbbell.twistPath h = [h] := by decide
    refine ⟨1, fun h => ?_⟩
    have h1 := mt (notMem_peripheralSubgraph_loops_iff h.1).2 (not_not_intro h.2)
    exact ((key h.1).resolve_left fun h => h1 (Or.inl h)).resolve_left fun h => h1 (Or.inr h)
  irreducible h hr h' hr' := by
    have key : ∀ h h' : Fin 6, h = 0 ∨ h = 1 → h' = 0 ∨ h' = 1 →
        h' ∈ iteratedPath dumbbell dumbbell.twistPath 1 h ∨
          dumbbell.opp h' ∈ iteratedPath dumbbell dumbbell.twistPath 1 h := by decide
    exact ⟨1, one_pos, key h h' ((notMem_peripheralSubgraph_loops_iff h).1 hr)
      ((notMem_peripheralSubgraph_loops_iff h').1 hr')⟩
  noBacktracking k h hr := by
    refine (List.pairwise_of_forall_mem_list fun a ha b hb => ?_).isChain
    have key : ∀ a b : Fin 6, (a = 0 ∨ a = 3) ∧ (b = 0 ∨ b = 3) ∨
      (a = 1 ∨ a = 2) ∧ (b = 1 ∨ b = 2) → b ≠ dumbbell.opp a := by decide
    have ha' := eq_or_of_mem_iteratedPath_twistPath k ha
    have hb' := eq_or_of_mem_iteratedPath_twistPath k hb
    exact key a b (((notMem_peripheralSubgraph_loops_iff h).1 hr).imp
      (fun h => ⟨ha'.1 h, hb'.1 h⟩) fun h => ⟨ha'.2 h, hb'.2 h⟩)

/-- Without peripheral loops the graph map of the rotation is not irreducible: the edge that joins
the two loops never crosses them. -/
theorem not_isIrreducibleEfficient_rotation :
    ¬ IsIrreducibleEfficient dumbbell ∅ (complEmptyHomeomorph _) ∅
      (fun h => [dumbbell.turn h]) dumbbell.rotation := by
  intro h
  have key (k : ℕ) : dumbbell.turn^[k] 0 = 0 ∨ dumbbell.turn^[k] 0 = 1 := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ih | ih <;> rw [ih] <;> decide
  obtain ⟨k, -, hk⟩ := h.irreducible (0 : Fin 6) (fun h => h.elim id id) (2 : Fin 6)
    fun h => h.elim id id
  rw [iteratedPath_singleton] at hk
  rcases key k with h1 | h1 <;> rw [h1] at hk <;> revert hk <;> decide

/-! ### Loops that meet -/

/-- The fat graph with one vertex and two loops side by side.  Its thickening is a sphere with three
punctures. -/
abbrev figureEight : CombinatorialMap where
  H := Fin 4
  rot := ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩
  opp := Equiv.addRight 2
  opp_opp := by decide
  opp_ne := by decide

/-- The two loops of the figure eight surround one puncture each, but they meet, so they do not form
a peripheral subgraph. -/
theorem not_isIrreducibleEfficient_figureEight {A : Finset S}
    {j : figureEight.surface ≃ₜ ((A : Set S)ᶜ : Set S)} (g : figureEight.H → List figureEight.H)
    (φ : S ≃ₜ S) : ¬ IsIrreducibleEfficient figureEight A j ({0, 1} : Set (Fin 4)) g φ := by
  intro h
  have h1 : (0 : Fin 4) = 1 :=
    h.isPeripheral.2.2 (0 : Fin 4) (Or.inl rfl) (1 : Fin 4) (Or.inr rfl) ⟨2, rfl⟩
  exact absurd h1 (by decide)

/-! ### The annulus -/

/-- The fat graph with one loop.  Its thickening is an annulus. -/
abbrev circle : CombinatorialMap where
  H := Fin 2
  rot := Equiv.addRight 1
  opp := Equiv.addRight 1
  opp_opp := by decide
  opp_ne := by decide

/-- The homeomorphisms of an annulus have no irreducible and efficient representative along its
core, which has a vertex of valence two. -/
theorem not_isIrreducibleEfficient_circle {A : Finset S}
    {j : circle.surface ≃ₜ ((A : Set S)ᶜ : Set S)} (P : Set circle.H)
    (g : circle.H → List circle.H) (φ : S ≃ₜ S) : ¬ IsIrreducibleEfficient circle A j P g φ :=
  fun h => (h.valence (0 : Fin 2)).2 rfl

end EfficientGraphMapSanity

end Published5
