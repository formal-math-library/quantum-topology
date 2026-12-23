import Canon.Skein.TQFT.SpineColouring.Basis
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Tests for `RefinedNotions.SpineColouring.basisColourings`

* A maximal tree has one edge less than the graph has vertices, and no cycles.
* The set `B_d` is finite, for every spine, tree and class, while a circle has infinitely many
  colourings of degree `0`.
* At `r = 2` the edges outside the tree have the weight `ω e + 1`.
* For the circle, the spine of a solid torus, `B_0` has `r'` elements.
* For the theta graph, a spine in genus two, `B_0` has `27` elements at `r = 3`.  At `r = 6` it has
  `54`, and `B_1` has `27`.

These are the dimensions of the graded state spaces of a torus and of a surface of genus two.
-/

namespace RefinedNotions.SpineColouring.Sanity

open QuantumSl2 SpineGraph Relation

noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq V] {Γ : SpineGraph V E} {e₁ : E}

/-- A trivalent graph has finitely many vertices. -/
theorem finite_vertices (Γ : SpineGraph V E) : Finite V := by
  have h (v : V) : ∃ x : E × Bool, cond x.2 (Γ.tgt x.1) (Γ.src x.1) = some v := by
    by_contra! hx
    have h1 : (Finset.univ.filter fun e => Γ.src e = some v) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun e _ => hx (e, false)
    have h2 : (Finset.univ.filter fun e => Γ.tgt e = some v) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun e _ => hx (e, true)
    simpa [h1, h2] using Γ.trivalent v
  choose f hf using h
  exact Finite.of_injective f fun v w hvw => Option.some_injective _ (by rw [← hf v, ← hf w, hvw])

/-- Some edge in `S` joins the two vertices. -/
def Joined (Γ : SpineGraph V E) (S : Set E) (a b : V) : Prop :=
  ∃ e ∈ S, s(Γ.src e, Γ.tgt e) = s(some a, some b)

theorem joined_symm (Γ : SpineGraph V E) (S : Set E) : Std.Symm (Joined Γ S) :=
  ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.trans Sym2.eq_swap⟩⟩

/-- Without one of its edges a maximal tree does not link the ends of that edge. -/
theorem exists_not_joined (T : MaximalTree Γ e₁) {e : E} (he : e ∈ T.edges) :
    ∃ a b, Γ.src e = some a ∧ Γ.tgt e = some b ∧
      ¬ ReflTransGen (Joined Γ (T.edges \ {e})) a b := by
  have hR := joined_symm Γ (T.edges \ {e})
  have hmin : ¬ ∀ v w, ReflTransGen (Joined Γ (T.edges \ {e})) v w := fun hall =>
    (T.minimal.2 hall Set.sdiff_subset he).2 rfl
  by_contra! hab
  refine hmin fun v w => ReflTransGen.trans_induction_on (T.minimal.1 v w) (fun _ => .refl) ?_
    fun _ _ => ReflTransGen.trans
  rintro x y ⟨e', he', hxy⟩
  by_cases h : e' = e
  · subst h
    rcases Sym2.eq_iff.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab _ _ h1 h2
    · exact Std.Symm.symm _ _ (hab _ _ h1 h2)
  · exact .single ⟨e', ⟨he', h⟩, hxy⟩

/-- **A maximal tree has one edge less than the graph has vertices.** -/
theorem ncard_edges_add_one [Nonempty V] (T : MaximalTree Γ e₁) :
    T.edges.ncard + 1 = Nat.card V := by
  have := finite_vertices Γ
  choose! a b ha hb hab using fun e (he : e ∈ T.edges) => exists_not_joined T he
  have hs {e : E} (he : e ∈ T.edges) {v w : V} :
      s(a e, b e) = s(v, w) ↔ s(Γ.src e, Γ.tgt e) = s(some v, some w) := by
    simp [ha e he, hb e he]
  have hinj : Set.InjOn (fun e => s(a e, b e)) T.edges := fun e he e' he' h => by
    by_contra hne
    refine hab e he (.single ⟨e', ⟨he', Ne.symm hne⟩, (hs he').1 h.symm⟩)
  let G : SimpleGraph V := .fromEdgeSet ((fun e => s(a e, b e)) '' T.edges)
  have hG {v w : V} : G.Adj v w ↔ Joined Γ T.edges v w ∧ v ≠ w := by
    simp only [G, SimpleGraph.fromEdgeSet_adj, Set.mem_image, Joined]
    exact and_congr_left' (exists_congr fun e => and_congr_right fun he => hs he)
  have hedge : G.edgeSet = (fun e => s(a e, b e)) '' T.edges := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    rintro _ ⟨e, he, rfl⟩ h
    have h : a e = b e := by simpa using h
    exact hab e he (h ▸ .refl)
  have hconn : G.Connected := by
    refine ⟨fun v w => ?_⟩
    refine ReflTransGen.trans_induction_on (T.minimal.1 v w) (fun _ => .rfl) (fun {x y} h => ?_)
      fun _ _ => SimpleGraph.Reachable.trans
    by_cases hxy : x = y
    · exact hxy ▸ .rfl
    · exact (hG.2 ⟨h, hxy⟩).reachable
  have htree : G.IsTree := by
    refine SimpleGraph.isTree_of_minimal_connected ⟨hconn, fun H hH hle v w hvw => ?_⟩
    have hspan : ∀ v w, ReflTransGen (Joined Γ {e ∈ T.edges | s(a e, b e) ∈ H.edgeSet}) v w := by
      refine fun v w => ReflTransGen.mono (fun x y h => ?_) v w
        ((SimpleGraph.reachable_iff_reflTransGen v w).1 (hH v w))
      obtain ⟨⟨e, he, hxy⟩, -⟩ := hG.1 (hle h)
      exact ⟨e, ⟨he, (hs he).2 hxy ▸ h⟩, hxy⟩
    obtain ⟨⟨e, he, hxy⟩, -⟩ := hG.1 hvw
    have := (T.minimal.2 hspan (Set.sep_subset _ _) he).2
    rwa [(hs he).2 hxy] at this
  rw [← (SimpleGraph.isTree_iff_connected_and_card.1 htree).2, hedge, Nat.card_coe_set_eq,
    hinj.ncard_image]

/-- Weights on the edges of a maximal tree whose sum at every vertex is zero are zero. -/
theorem eq_zero_of_tree (T : MaximalTree Γ e₁) {δ : E → ℂ} (h0 : ∀ e ∉ T.edges, δ e = 0)
    (hv : ∀ v, ∑ e, ((if Γ.tgt e = some v then δ e else 0) -
      if Γ.src e = some v then δ e else 0) = 0) : δ = 0 := by
  classical
  have := finite_vertices Γ
  have := Fintype.ofFinite V
  funext e
  by_contra he
  have heT : e ∈ T.edges := by_contra fun hn => he (h0 e hn)
  let R := Joined Γ
  have hR (S : Set E) : Std.Symm (R S) := joined_symm Γ S
  obtain ⟨a, b, ha, hb, hab⟩ := exists_not_joined T heT
  let A : Finset V := Finset.univ.filter fun v => ReflTransGen (R (T.edges \ {e})) a v
  have hA (v : V) : v ∈ A ↔ ReflTransGen (R (T.edges \ {e})) a v := by simp [A]
  have hsum : ∑ v ∈ A, ∑ e, ((if Γ.tgt e = some v then δ e else 0) -
      if Γ.src e = some v then δ e else 0) = 0 := Finset.sum_eq_zero fun v _ => hv v
  rw [Finset.sum_comm, Finset.sum_eq_single e] at hsum
  · have h1 : b ∉ A := fun h => hab ((hA b).1 h)
    have h2 : a ∈ A := (hA a).2 .refl
    simp [ha, hb, h1, h2, Finset.sum_sub_distrib] at hsum
    exact he hsum
  · intro e' _ hne
    by_cases heT' : e' ∈ T.edges
    · cases hs : Γ.src e' with
      | none => simp [(Γ.src_eq_none_iff e').1 hs]
      | some x =>
        cases ht : Γ.tgt e' with
        | none => exact absurd ((Γ.src_eq_none_iff e').2 ht) (by simp [hs])
        | some y =>
          have hxy : R (T.edges \ {e}) x y := ⟨e', ⟨heT', hne⟩, by rw [hs, ht]⟩
          have : x ∈ A ↔ y ∈ A := by
            rw [hA, hA]
            exact ⟨fun h => h.tail hxy, fun h => h.tail (Std.Symm.symm _ _ hxy)⟩
          simp [Finset.sum_sub_distrib, this]
    · simp [h0 e' heT']
  · simp

variable [DecidableEq E] {r : ℕ} [r.AtLeastTwo] {g : E → DegreeGroup} {d : ℤ}

/-- A colouring is determined by its weights. -/
theorem eq_of_weight_eq {c c' : Γ.DegreeColouring e₁ r g d} (h : c.weight = c'.weight) : c = c' := by
  obtain ⟨w, _, _, _, _, _, _, _, _, _, _, _, hc⟩ := c
  obtain ⟨w', _, _, _, _, _, _, _, _, _, _, _, hc'⟩ := c'
  obtain rfl : w = w' := h
  subst hc hc'
  rfl

/-- The sum at a vertex of the graph. The edge `e₁` ends there with the weight of its last piece, and
starts there with that of its first. -/
theorem vertexSum_inl (c : Γ.DegreeColouring e₁ r g d) (v : V) :
    Γ.vertexSum e₁ (splitWeight e₁ c.weight) (.inl v) =
      (∑ e, ((if Γ.tgt e = some v then edgeWeight c e else 0) -
        if Γ.src e = some v then edgeWeight c e else 0)) -
          if Γ.src e₁ = some v then 2 * (rPrime r : ℂ) * d else 0 := by
  have h (e : {e : E // e ≠ e₁}) : edgeWeight c e = c.weight (.inl e) := by
    rw [edgeWeight, dif_neg e.2]
  have h1 : edgeWeight c e₁ = c.weight (.inr 3) := by rw [edgeWeight, dif_pos rfl]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ e₁, vertexSum, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fin.sum_univ_four]
  simp only [h, h1, splitWeight, splitSrc, splitTgt, Sum.elim_inl, Sum.elim_inr]
  simp [c.piece_zero]
  split_ifs <;> ring

/-- A colouring is determined by the weights outside a maximal tree and the sums at the vertices. -/
theorem eq_of_edgeWeight_eq (T : MaximalTree Γ e₁) {c c' : Γ.DegreeColouring e₁ r g d}
    (hT : ∀ e ∉ T.edges, edgeWeight c e = edgeWeight c' e)
    (hv : ∀ v : V, Γ.vertexSum e₁ (splitWeight e₁ c.weight) (.inl v) =
      Γ.vertexSum e₁ (splitWeight e₁ c'.weight) (.inl v)) : c = c' := by
  have h : (fun e => edgeWeight c e - edgeWeight c' e) = 0 := by
    refine eq_zero_of_tree T (fun e he => sub_eq_zero.2 (hT e he)) fun v => ?_
    have h := hv v
    rw [vertexSum_inl, vertexSum_inl, sub_left_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
    refine (Finset.sum_congr rfl fun e _ => ?_).trans h
    split_ifs <;> ring
  have h3 : c.weight (.inr 3) = c'.weight (.inr 3) := by
    simpa [edgeWeight, sub_eq_zero] using congrFun h e₁
  refine eq_of_weight_eq (funext ?_)
  rintro (e | i)
  · simpa [edgeWeight, e.2, sub_eq_zero] using congrFun h e.1
  · have h0 : c.weight (.inr 0) = c'.weight (.inr 0) := by rw [c.piece_zero, c'.piece_zero, h3]
    fin_cases i
    · exact h0
    · exact c.piece_one.trans ((congrArg (· + _) h0).trans c'.piece_one.symm)
    · exact c.piece_two.trans ((congrArg (· + _) h3).trans c'.piece_two.symm)
    · exact h3

/-- The set `B_d` is finite. -/
theorem finite_basisColourings (T : MaximalTree Γ e₁) (ω : E → ℂ) :
    (basisColourings T r ω d).Finite := by
  classical
  have := finite_vertices Γ
  let f (c : Γ.DegreeColouring e₁ r (fun e => ω e) d) : (E → ℂ) × (V → ℂ) :=
    (fun e => if e ∈ T.edges then 0 else edgeWeight c e,
      fun v => Γ.vertexSum e₁ (splitWeight e₁ c.weight) (.inl v))
  refine Set.Finite.of_finite_image (f := f) ?_ fun c _ c' _ h => ?_
  · refine ((Set.Finite.pi fun e => ((weightSetHPos r).finite_toSet.image
      fun h : ℤ => ω e + h).insert 0).prod
      (Set.Finite.pi fun _ : V => (weightSetH r).finite_toSet.image ((↑) : ℤ → ℂ))).subset ?_
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨fun e _ => ?_, fun v _ => ?_⟩
    · by_cases he : e ∈ T.edges
      · exact Or.inl (if_pos he)
      · obtain ⟨h, hh, e'⟩ := hc e he
        exact Or.inr ⟨h, hh, (if_neg he).trans e' |>.symm⟩
    · obtain ⟨h, hh, e'⟩ := c.vertex_sum v
      exact ⟨h, hh, e'.symm⟩
  · refine eq_of_edgeWeight_eq T (fun e he => ?_) fun v => congrFun (congrArg Prod.snd h) v
    simpa [f, he] using congrFun (congrArg Prod.fst h) e

/-- Both `ε` and `-ε` lie in `H_r`. -/
theorem parityShift_mem (r : ℕ) [r.AtLeastTwo] :
    parityShift r ∈ weightSetH r ∧ -parityShift r ∈ weightSetH r := by
  have := Nat.AtLeastTwo.prop (n := r)
  simp only [weightSetH, parityShift, Finset.mem_image, Finset.mem_range]
  split_ifs with h
  · exact ⟨⟨r / 2, by omega, by omega⟩, ⟨r / 2, by omega, by omega⟩⟩
  · exact ⟨⟨r / 2, by omega, by omega⟩, ⟨r / 2 - 1, by omega, by omega⟩⟩

/-- At `r = 2`, where `H_r` has the elements `1` and `-1`, the colourings in `B_d` give every edge
`e` outside the tree the weight `ω e + 1`. -/
theorem edgeWeight_eq_of_two (T : MaximalTree Γ e₁) {ω : E → ℂ}
    {c : Γ.DegreeColouring e₁ 2 (fun e => ω e) d} (hc : c ∈ basisColourings T 2 ω d) {e : E}
    (he : e ∉ T.edges) : edgeWeight c e = ω e + 1 := by
  obtain ⟨h, hh, e'⟩ := hc e he
  have : weightSetHPos 2 = {1} := by decide
  rw [this, Finset.mem_singleton] at hh
  rw [e', hh, Int.cast_one]

/-! ### The circle -/

/-- The spine of a solid torus. -/
def circle : SpineGraph Empty Unit where
  src _ := none
  tgt _ := none
  src_eq_none_iff _ := by simp
  trivalent v := v.elim
  nonempty := ⟨()⟩
  connected _ _ := .refl

/-- Its maximal tree is empty. -/
def circleTree : MaximalTree circle () where
  edges := ∅
  minimal := ⟨fun v => v.elim, fun _ _ _ => Set.empty_subset _⟩
  notMem := Set.notMem_empty _

/-- The colouring of the circle by `α`, for a class whose value on the meridian is not integral. -/
def circleColouring (r : ℕ) [r.AtLeastTwo] {ω α : ℂ} (hα : α ∉ Set.range ((↑) : ℤ → ℂ))
    (h : ∃ n : ℤ, α + (r : ℂ) - 1 - ω = 2 * n) :
    circle.DegreeColouring () r (fun _ => ω) 0 where
  weight := Sum.elim (fun _ => α) ![α, α + parityShift r, α + parityShift r, α]
  mem_typical := by
    have hε : α + parityShift r ∉ Set.range ((↑) : ℤ → ℂ) := fun ⟨n, hn⟩ =>
      hα ⟨n - parityShift r, by rw [Int.cast_sub, hn, add_sub_cancel_right]⟩
    rintro (_ | i)
    · exact Or.inl hα
    · fin_cases i
      exacts [Or.inl hα, Or.inl hε, Or.inl hε, Or.inl hα]
  degree_edge e := (e.2 rfl).elim
  degree_first := by
    obtain ⟨n, hn⟩ := h
    exact QuotientAddGroup.eq_iff_sub_mem.2 ⟨n, by simp [hn, mul_comm]⟩
  degree_last := by
    obtain ⟨n, hn⟩ := h
    exact QuotientAddGroup.eq_iff_sub_mem.2 ⟨n, by simp [hn, mul_comm]⟩
  piece_zero := by simp
  piece_one := rfl
  piece_two := rfl
  closed _ := rfl
  vertex_sum v := v.elim
  point_sum j hj := by
    have : IsEmpty {e : Unit // e ≠ ()} := ⟨fun e => e.2 rfl⟩
    have hu : (Finset.univ : Finset SignType) = {.neg, .zero, .pos} := by decide
    cases j
    · exact absurd rfl hj
    · refine ⟨_, (parityShift_mem r).2, ?_⟩
      simp [vertexSum, Fintype.sum_sum_type, Fin.sum_univ_four, hu, splitWeight, splitSrc,
        splitTgt, circle]
    · refine ⟨_, (parityShift_mem r).1, ?_⟩
      simp [vertexSum, Fintype.sum_sum_type, Fin.sum_univ_four, hu, splitWeight, splitSrc,
        splitTgt, circle]

/-- The circle has infinitely many colourings of degree `0`. -/
theorem infinite_circle (r : ℕ) [r.AtLeastTwo] {ω : ℂ} (hω : ω ∉ Set.range ((↑) : ℤ → ℂ)) :
    Infinite (circle.DegreeColouring () r (fun _ => ω) 0) := by
  have hα (n : ℤ) : ω - r + 1 + 2 * n ∉ Set.range ((↑) : ℤ → ℂ) := fun ⟨m, hm⟩ =>
    hω ⟨m + r - 1 - 2 * n, by push_cast; rw [hm]; ring⟩
  refine Infinite.of_injective (fun n : ℤ => circleColouring r (hα n) ⟨n, by ring⟩) fun n m h => ?_
  simpa [circleColouring] using congrFun (congrArg DegreeColouring.weight h) (.inr 0)

/-- The set `H_r⁺` has `r'` elements. -/
theorem card_weightSetHPos (r : ℕ) : (weightSetHPos r).card = rPrime r := by
  have hinj : Function.Injective fun j : ℕ => 2 * (j : ℤ) - ((r : ℤ) - 1) := fun i j h => by
    simp only at h
    omega
  rw [weightSetHPos, weightSetH, Finset.filter_image, Finset.card_image_of_injective _ hinj, rPrime]
  split_ifs with h
  · rw [Finset.filter_true_of_mem fun _ _ hr => absurd hr (by rwa [Nat.not_even_iff]),
      Finset.card_range]
  · have hr : Even r := by rwa [← Nat.not_odd_iff_even, Nat.odd_iff]
    have : (Finset.range r).filter (fun j : ℕ => Even r → 0 < 2 * (j : ℤ) - ((r : ℤ) - 1)) =
        Finset.Ico (r / 2) r := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, hr, forall_const, Finset.mem_Ico]
      omega
    rw [this, Nat.card_Ico]
    omega

/-- The set `B_0` of the circle consists of the colourings by the elements of `ω + H_r⁺`. Their number
`r'` is the dimension of the state space of the torus. -/
theorem ncard_basisColourings_circle (r : ℕ) [r.AtLeastTwo] {ω : ℂ}
    (hω : ω ∉ Set.range ((↑) : ℤ → ℂ)) :
    (basisColourings circleTree r (fun _ => ω) 0).ncard = rPrime r := by
  have h3 (c : circle.DegreeColouring () r (fun _ => ω) 0) : edgeWeight c () = c.weight (.inr 3) := by
    simp [edgeWeight]
  have hinj : Set.InjOn (fun c => edgeWeight c ()) (basisColourings circleTree r (fun _ => ω) 0) :=
    fun c _ c' _ h => eq_of_edgeWeight_eq circleTree (fun _ _ => h) fun v => v.elim
  have himage : (fun c => edgeWeight c ()) '' basisColourings circleTree r (fun _ => ω) 0 =
      (fun h : ℤ => ω + h) '' weightSetHPos r := by
    ext α
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨h, hh, e⟩ := hc () (Set.notMem_empty _)
      exact ⟨h, hh, e.symm⟩
    · rintro ⟨h, hh, rfl⟩
      have hα : ω + h ∉ Set.range ((↑) : ℤ → ℂ) := fun ⟨m, hm⟩ =>
        hω ⟨m - h, by push_cast; rw [hm]; ring⟩
      have hd : ∃ n : ℤ, ω + h + (r : ℂ) - 1 - ω = 2 * n := by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hh).1
        exact ⟨j, by push_cast; ring⟩
      have e : edgeWeight (circleColouring r hα hd) () = ω + h := by rw [h3]; rfl
      exact ⟨circleColouring r hα hd, fun _ _ => ⟨h, hh, e⟩, e⟩
  rw [← hinj.ncard_image, himage, Set.ncard_image_of_injective _ fun h h' e => by
    simpa using e, Set.ncard_coe_finset, card_weightSetHPos]

/-! ### The theta graph -/

/-- The theta graph: three edges from one vertex to the other. -/
def theta : SpineGraph Bool (Fin 3) where
  src _ := some false
  tgt _ := some true
  src_eq_none_iff _ := by simp
  trivalent v := by cases v <;> decide
  nonempty := ⟨0⟩
  connected _ _ := .single ⟨false, Or.inl rfl, Or.inl rfl⟩

/-- Each edge of the theta graph is a maximal tree. -/
def thetaTree : MaximalTree theta 0 where
  edges := {1}
  minimal := by
    refine ⟨?_, fun T hT hle => ?_⟩
    · rintro (_ | _) (_ | _)
      exacts [.refl, .single ⟨1, rfl, rfl⟩, .single ⟨1, rfl, Sym2.eq_swap⟩, .refl]
    · rintro _ rfl
      rcases (hT false true).cases_head with h | ⟨_, ⟨e, he, -⟩, -⟩
      · exact absurd h (by decide)
      · exact hle he ▸ he
  notMem := by decide

/-- The sum at the second vertex of the theta graph. -/
theorem vertexSum_true {g : Fin 3 → DegreeGroup} (c : theta.DegreeColouring 0 r g d) :
    theta.vertexSum 0 (splitWeight 0 c.weight) (.inl true) =
      edgeWeight c 0 + edgeWeight c 1 + edgeWeight c 2 := by
  rw [vertexSum_inl, Fin.sum_univ_three]
  simp [theta]

/-- The sum at the first vertex of the theta graph. -/
theorem vertexSum_false {g : Fin 3 → DegreeGroup} (c : theta.DegreeColouring 0 r g d) :
    theta.vertexSum 0 (splitWeight 0 c.weight) (.inl false) =
      -(edgeWeight c 0 + edgeWeight c 1 + edgeWeight c 2 + 2 * (rPrime r : ℂ) * d) := by
  rw [vertexSum_inl, Fin.sum_univ_three]
  simp [theta]
  ring

/-- The colouring of degree `d` of the theta graph in which the edges have the weights `w`. -/
def thetaColouring (r : ℕ) [r.AtLeastTwo] (d : ℤ) {ω w : Fin 3 → ℂ}
    (hw : ∀ e, w e ∉ Set.range ((↑) : ℤ → ℂ))
    (h : ∀ e, ∃ n : ℤ, w e + (r : ℂ) - 1 - ω e = 2 * n) {k : ℤ} (hk : w 0 + w 1 + w 2 = k)
    (hk1 : k ∈ weightSetH r) (hk2 : -(k + 2 * rPrime r * d) ∈ weightSetH r) :
    theta.DegreeColouring 0 r (fun e => ω e) d where
  weight := Sum.elim (fun e => w e) ![w 0 + 2 * (rPrime r : ℂ) * d,
    w 0 + 2 * (rPrime r : ℂ) * d + parityShift r, w 0 + parityShift r, w 0]
  mem_typical := by
    have hs (m : ℤ) : w 0 + m ∉ Set.range ((↑) : ℤ → ℂ) := fun ⟨n, hn⟩ =>
      hw 0 ⟨n - m, by rw [Int.cast_sub, hn, add_sub_cancel_right]⟩
    rintro (e | i)
    · exact Or.inl (hw e)
    · fin_cases i
      · exact Or.inl (by simpa using hs (2 * rPrime r * d))
      · exact Or.inl (by simpa [add_assoc] using hs (2 * rPrime r * d + parityShift r))
      · exact Or.inl (hs _)
      · exact Or.inl (hw 0)
  degree_edge e := by
    obtain ⟨n, hn⟩ := h e
    exact QuotientAddGroup.eq_iff_sub_mem.2 ⟨n, by simp [hn, mul_comm]⟩
  degree_first := by
    obtain ⟨n, hn⟩ := h 0
    refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨n + rPrime r * d, ?_⟩
    simp
    linear_combination -hn
  degree_last := by
    obtain ⟨n, hn⟩ := h 0
    exact QuotientAddGroup.eq_iff_sub_mem.2 ⟨n, by simp [hn, mul_comm]⟩
  piece_zero := by simp
  piece_one := rfl
  piece_two := rfl
  closed h := by simp [theta] at h
  vertex_sum v := by
    have hE : (Finset.univ : Finset {e : Fin 3 // e ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    have hu : (Finset.univ : Finset SignType) = {.neg, .zero, .pos} := by decide
    cases v
    · refine ⟨_, hk2, ?_⟩
      simp [vertexSum, Fintype.sum_sum_type, Fin.sum_univ_four, hE, hu, splitWeight, splitSrc,
        splitTgt, theta]
      linear_combination -hk
    · refine ⟨_, hk1, ?_⟩
      simp [vertexSum, Fintype.sum_sum_type, Fin.sum_univ_four, hE, hu, splitWeight, splitSrc,
        splitTgt, theta]
      linear_combination hk
  point_sum j hj := by
    have hE : (Finset.univ : Finset {e : Fin 3 // e ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    have hu : (Finset.univ : Finset SignType) = {.neg, .zero, .pos} := by decide
    cases j
    · exact absurd rfl hj
    · refine ⟨_, (parityShift_mem r).2, ?_⟩
      simp [vertexSum, Fintype.sum_sum_type, Fin.sum_univ_four, hE, hu, splitWeight, splitSrc,
        splitTgt, theta]
    · refine ⟨_, (parityShift_mem r).1, ?_⟩
      simp [vertexSum, Fintype.sum_sum_type, Fin.sum_univ_four, hE, hu, splitWeight, splitSrc,
        splitTgt, theta]

/-- The number of elements of `B_d` for the theta graph. There are `r'` choices for each of the two
edges outside the tree, and the weight of the third edge is given by the sum at a vertex. -/
theorem ncard_basisColourings_theta (r : ℕ) [r.AtLeastTwo] (d : ℤ) {ω : Fin 3 → ℂ}
    (hω : ∀ e, ω e ∉ Set.range ((↑) : ℤ → ℂ)) (h0 : ω 0 + ω 1 + ω 2 = 0) :
    (basisColourings thetaTree r ω d).ncard = rPrime r ^ 2 *
      ((weightSetH r).filter fun k => -(k + 2 * rPrime r * d) ∈ weightSetH r).card := by
  let F (c : theta.DegreeColouring 0 r (fun e => ω e) d) : ℂ × ℂ × ℂ :=
    (edgeWeight c 0, edgeWeight c 2, edgeWeight c 0 + edgeWeight c 1 + edgeWeight c 2)
  have hinj : Set.InjOn F (basisColourings thetaTree r ω d) := by
    intro c _ c' _ h
    simp only [F, Prod.mk.injEq] at h
    refine eq_of_edgeWeight_eq thetaTree (fun e he => ?_) fun v => ?_
    · fin_cases e
      exacts [h.1, absurd rfl he, h.2.1]
    · cases v
      · rw [vertexSum_false, vertexSum_false, h.2.2]
      · rw [vertexSum_true, vertexSum_true, h.2.2]
  let K := (weightSetH r).filter fun k => -(k + 2 * rPrime r * d) ∈ weightSetH r
  have himage : F '' basisColourings thetaTree r ω d =
      (fun p : ℤ × ℤ × ℤ => (ω 0 + p.1, ω 2 + p.2.1, (p.2.2 : ℂ))) ''
        (weightSetHPos r ×ˢ weightSetHPos r ×ˢ K : Finset _) := by
    ext p
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨a, ha, ea⟩ := hc 0 thetaTree.notMem
      obtain ⟨b, hb, eb⟩ := hc 2 (show (2 : Fin 3) ≠ 1 by decide)
      obtain ⟨k, hk, ek⟩ := c.vertex_sum true
      obtain ⟨k', hk', ek'⟩ := c.vertex_sum false
      rw [vertexSum_true] at ek
      rw [vertexSum_false, ek] at ek'
      have e : k' = -(k + 2 * rPrime r * d) := by exact_mod_cast ek'.symm
      refine ⟨(a, b, k), ?_, by simp [F, ea, eb, ← ek]⟩
      exact Finset.mem_product.2 ⟨ha, Finset.mem_product.2 ⟨hb, Finset.mem_filter.2 ⟨hk, e ▸ hk'⟩⟩⟩
    · rintro ⟨⟨a, b, k⟩, hp, rfl⟩
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, K, Finset.mem_filter] at hp
      obtain ⟨ha, hb, hk, hk'⟩ := hp
      let w : Fin 3 → ℂ := ![ω 0 + a, ω 1 + (k - a - b : ℤ), ω 2 + b]
      have hw (e) : w e ∉ Set.range ((↑) : ℤ → ℂ) := by
        have h (e) (m : ℤ) : ω e + m ∉ Set.range ((↑) : ℤ → ℂ) := fun ⟨n, hn⟩ =>
          hω e ⟨n - m, by rw [Int.cast_sub, hn, add_sub_cancel_right]⟩
        fin_cases e
        exacts [h 0 _, h 1 _, h 2 _]
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.mem_filter.1 ha).1
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hb).1
      obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hk
      have hd (e) : ∃ n : ℤ, w e + (r : ℂ) - 1 - ω e = 2 * n := by
        fin_cases e
        · exact ⟨i, by simp [w, ← hi]; ring⟩
        · exact ⟨l - i - j + r - 1, by simp [w, ← hi, ← hj, ← hl]; ring⟩
        · exact ⟨j, by simp [w, ← hj]; ring⟩
      have hs : w 0 + w 1 + w 2 = k := by
        simp [w]
        linear_combination h0
      let c := thetaColouring r d hw hd hs hk hk'
      have hc (e) : edgeWeight c e = w e := by fin_cases e <;> rfl
      refine ⟨c, fun e he => ?_, ?_⟩
      · fin_cases e
        exacts [⟨a, ha, hc 0⟩, absurd rfl he, ⟨b, hb, hc 2⟩]
      · simp only [F, hc, hs]
        rfl
  rw [← hinj.ncard_image, himage, Set.ncard_image_of_injective _ fun p q e => by
    simpa [Prod.ext_iff] using e, Set.ncard_coe_finset, Finset.card_product, Finset.card_product,
    card_weightSetHPos, sq, mul_assoc]

/-- In genus two the state space has dimension `27` in degree `0` at `r = 3`. At `r = 6` it has
dimension `54` in degree `0` and `27` in degrees `1` and `-1`. -/
theorem ncard_basisColourings_theta_three_six {ω : Fin 3 → ℂ}
    (hω : ∀ e, ω e ∉ Set.range ((↑) : ℤ → ℂ)) (h0 : ω 0 + ω 1 + ω 2 = 0) :
    (basisColourings thetaTree 3 ω 0).ncard = 27 ∧ (basisColourings thetaTree 3 ω 1).ncard = 0 ∧
      (basisColourings thetaTree 6 ω 0).ncard = 54 ∧
        (basisColourings thetaTree 6 ω 1).ncard = 27 ∧
          (basisColourings thetaTree 6 ω (-1)).ncard = 27 := by
  simp only [ncard_basisColourings_theta _ _ hω h0]
  decide

end

end RefinedNotions.SpineColouring.Sanity
