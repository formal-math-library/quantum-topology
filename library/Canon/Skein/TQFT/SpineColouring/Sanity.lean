/-
Tests for the degree d colourings of the modified graph of a spine.
-/
import Canon.Skein.TQFT.SpineColouring

/-!
# Tests for `SpineGraph.DegreeColouring`

The theta graph, two vertices with three edges from the first to the second, is the graph of a
spine in genus two, and a circle without vertices that in genus one.

* No trivalent graph has one vertex; neither two circles, nor two theta graphs side by side, nor
  the graph without edges is the graph of a spine.
* A graph with a circle is that circle; any other has `3` times as many edge pairs as vertices,
  `2 |E| = 3 |V|`, as the `3g - 3` edges and `2g - 2` vertices of a spine in genus `g`.
* The modified theta graph: each old vertex and each point on `e₁` has three edge ends, each free
  end one; the pieces follow each other in the order `e₀, e₀', e₁', e₁`.
* At `r = 6` there is a colouring of degree `0` with `e₁ = 1/3` and one of degree `1` with
  `e₀, e₀', e₁', e₁ = 17/3, 20/3, 2/3, -1/3`, and none of degree `2`; at `r = 3` one of degree
  `0` with all weights `2/3`.
* For every colouring `e₀' - e₁' = 2 r' d`, the degree of `e₀'` is that of `e₁` moved by `ε`, the
  values of `g` at a vertex of the theta graph add up to `0`, and the middle new edge carries
  `σ^d`, the others `V₀`.
* On a circle there is a colouring of degree `0` and none of another degree.
-/

namespace SpineGraph.SpineColouringSanity

open QuantumSl2

noncomputable section


/-- The theta graph. -/
def theta : SpineGraph Bool (Fin 3) where
  src _ := some false
  tgt _ := some true
  src_eq_none_iff _ := by simp
  trivalent v := by cases v <;> decide
  nonempty := ⟨0⟩
  connected _ _ := .single ⟨false, Or.inl rfl, Or.inl rfl⟩

/-- The circle. -/
def circle : SpineGraph Empty Unit where
  src _ := none
  tgt _ := none
  src_eq_none_iff _ := by simp
  trivalent v := v.elim
  nonempty := ⟨()⟩
  connected _ _ := .refl

/-- No trivalent graph has exactly one vertex: its edge ends there come in pairs. -/
theorem isEmpty_one_vertex (E : Type) [Fintype E] : IsEmpty (SpineGraph Unit E) := by
  refine ⟨fun G => ?_⟩
  have h : (Finset.univ.filter fun e => G.src e = some ()) =
      Finset.univ.filter fun e => G.tgt e = some () := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h := G.src_eq_none_iff e
    cases hs : G.src e <;> cases ht : G.tgt e <;> simp_all
  have := G.trivalent ()
  rw [h] at this
  omega

/-- An edge linked to a circle is that circle. -/
theorem eq_of_circle {V E : Type} [Fintype E] [DecidableEq V] (G : SpineGraph V E) {e : E}
    (he : G.src e = none) (e' : E) : e' = e := by
  rcases (G.connected e e').cases_head with rfl | ⟨c, ⟨v, h | h, -⟩, -⟩
  · rfl
  · simp [he] at h
  · simp [(G.src_eq_none_iff e).1 he] at h

/-- Two circles are not connected. -/
theorem isEmpty_two_circles : IsEmpty (SpineGraph Empty Bool) :=
  ⟨fun G => Bool.false_ne_true (eq_of_circle G (e := true)
    (Option.eq_none_iff_forall_ne_some.2 fun v => v.elim) false)⟩

/-- The graph without edges is no spine. -/
theorem isEmpty_no_edge : IsEmpty (SpineGraph Empty Empty) :=
  ⟨fun G => G.nonempty.elim fun e => e.elim⟩

/-- Two theta graphs side by side are trivalent and not connected. -/
theorem not_two_thetas (G : SpineGraph (Bool × Bool) (Bool × Fin 3))
    (hs : ∀ e, G.src e = some (e.1, false)) : ¬ ∀ e, G.tgt e = some (e.1, true) := by
  intro ht
  have key : ∀ e, Relation.ReflTransGen (fun a b => ∃ v, (G.src a = some v ∨ G.tgt a = some v) ∧
      (G.src b = some v ∨ G.tgt b = some v)) (true, 0) e → e.1 = true := by
    intro e he
    induction he with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨v, hb, hc⟩ := hbc
      simp only [hs, ht, Option.some.injEq] at hb hc
      rcases hb with rfl | rfl <;> rcases hc with hc | hc <;>
        simpa [ih] using congrArg Prod.fst hc
  exact Bool.false_ne_true (key _ (G.connected (true, 0) (false, 0)))

/-- Without a circle the edge ends count twice the edges and thrice the vertices. -/
theorem two_mul_card_edges {V E : Type} [Fintype E] [Fintype V] [DecidableEq V]
    (G : SpineGraph V E) (h : ∃ e, G.src e ≠ none) :
    2 * Fintype.card E = 3 * Fintype.card V := by
  obtain ⟨e₀, he₀⟩ := h
  have hs : ∀ e, G.src e ≠ none := fun e he => he₀ (eq_of_circle G he e₀ ▸ he)
  have ht : ∀ e, G.tgt e ≠ none := fun e he => hs e ((G.src_eq_none_iff e).2 he)
  choose a ha using fun e => Option.ne_none_iff_exists'.1 (hs e)
  choose b hb using fun e => Option.ne_none_iff_exists'.1 (ht e)
  have h1 := Finset.card_eq_sum_card_fiberwise (f := a)
    (fun e _ => Finset.mem_univ (a e)) (s := Finset.univ)
  have h2 := Finset.card_eq_sum_card_fiberwise (f := b)
    (fun e _ => Finset.mem_univ (b e)) (s := Finset.univ)
  have h3 : ∀ v, (Finset.univ.filter fun e => a e = v).card +
      (Finset.univ.filter fun e => b e = v).card = 3 := fun v => by
    simpa [ha, hb] using G.trivalent v
  calc 2 * Fintype.card E = ∑ v, ((Finset.univ.filter fun e => a e = v).card +
        (Finset.univ.filter fun e => b e = v).card) := by
        rw [Finset.sum_add_distrib, ← h1, ← h2, Finset.card_univ, two_mul]
    _ = 3 * Fintype.card V := by simp [h3, mul_comm]

/-- The number of edge ends at a vertex of the modified theta graph. -/
def valence (v : SplitVertex Bool) : ℕ :=
  (Finset.univ.filter fun x => theta.splitSrc (0 : Fin 3) x = some v).card +
    (Finset.univ.filter fun x => theta.splitTgt (0 : Fin 3) x = some v).card

/-- The old vertices and the points on `e₁` are trivalent and the free ends univalent. -/
theorem valence_eq :
    (∀ v : Bool, valence (.inl v) = 3) ∧ (∀ j : SignType, valence (.inr (.inl j)) = 3) ∧
      ∀ j : SignType, valence (.inr (.inr j)) = 1 := by
  decide

/-- The pieces of `e₁` follow each other from its initial to its final vertex through the points
`-1`, `0`, `1`. -/
theorem pieces_chain :
    theta.splitSrc (0 : Fin 3) (.inl (.inr 0)) = some (.inl false) ∧
      theta.splitTgt (0 : Fin 3) (.inl (.inr 0)) = some (.inr (.inl .neg)) ∧
      theta.splitSrc (0 : Fin 3) (.inl (.inr 1)) = some (.inr (.inl .neg)) ∧
      theta.splitTgt (0 : Fin 3) (.inl (.inr 2)) = some (.inr (.inl .pos)) ∧
      theta.splitTgt (0 : Fin 3) (.inl (.inr 3)) = some (.inl true) := by
  decide

/-- A sum over the edges of the modified theta graph. -/
theorem sum_splitEdge (F : SplitEdge (0 : Fin 3) → ℂ) :
    ∑ x, F x = F (.inl (.inl ⟨1, by decide⟩)) + F (.inl (.inl ⟨2, by decide⟩)) +
      F (.inl (.inr 0)) + F (.inl (.inr 1)) + F (.inl (.inr 2)) + F (.inl (.inr 3)) +
      F (.inr .neg) + F (.inr .zero) + F (.inr .pos) := by
  have h : (Finset.univ : Finset {e : Fin 3 // e ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have h' : (Finset.univ : Finset SignType) = {.neg, .zero, .pos} := by decide
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_four, h, h']
  simp [Finset.sum_insert]
  ring

/-- The vertex sums on the theta graph: what enters the second vertex, and minus what leaves the
first. -/
theorem vertexSum_theta (w : {e : Fin 3 // e ≠ 0} ⊕ Fin 4 → ℂ) :
    theta.vertexSum 0 (splitWeight 0 w) (.inl true) =
        w (.inl ⟨1, by decide⟩) + w (.inl ⟨2, by decide⟩) + w (.inr 3) ∧
      theta.vertexSum 0 (splitWeight 0 w) (.inl false) =
        -(w (.inl ⟨1, by decide⟩) + w (.inl ⟨2, by decide⟩) + w (.inr 0)) := by
  constructor <;> rw [vertexSum, sum_splitEdge] <;>
    simp [splitWeight, splitSrc, splitTgt, theta]; ring

/-- The sums at the two outer points on `e₁`. -/
theorem vertexSum_point (w : {e : Fin 3 // e ≠ 0} ⊕ Fin 4 → ℂ) :
    theta.vertexSum 0 (splitWeight 0 w) (.inr (.inl .neg)) = w (.inr 0) - w (.inr 1) ∧
      theta.vertexSum 0 (splitWeight 0 w) (.inr (.inl .pos)) = w (.inr 2) - w (.inr 3) := by
  constructor <;> rw [vertexSum, sum_splitEdge] <;>
    simp [splitWeight, splitSrc, splitTgt, theta] <;> ring

/-- The pieces alone give the sum at the middle point, `σ^d` not entering it. -/
theorem vertexSum_middle (w : {e : Fin 3 // e ≠ 0} ⊕ Fin 4 → ℂ) :
    theta.vertexSum 0 (splitWeight 0 w) (.inr (.inl .zero)) = w (.inr 1) - w (.inr 2) := by
  rw [vertexSum, sum_splitEdge]
  simp [splitWeight, splitSrc, splitTgt, theta]
  ring

/-- A number `n / 3` with `n` prime to `3` is a weight in `C̈`. -/
theorem mem_typicalColours (r : ℕ) {n : ℤ} (hn : n % 3 ≠ 0) : (n : ℂ) / 3 ∈ typicalColours r := by
  refine Or.inl ?_
  rintro ⟨m, hm⟩
  have : n = 3 * m := by
    have e : (n : ℂ) = ((3 * m : ℤ) : ℂ) := by
      push_cast
      linear_combination -3 * hm
    exact_mod_cast e
  omega

/-- Two numbers that differ by an even integer agree in `ℂ/2ℤ`. -/
theorem coe_eq_of_sub_eq {a b : ℂ} (n : ℤ) (h : a - b = 2 * n) :
    (a : DegreeGroup) = (b : DegreeGroup) :=
  (QuotientAddGroup.eq_iff_sub_mem).2 ⟨n, by simp [h, mul_comm]⟩

/-- The last two pieces are not the first two. -/
theorem piece_ne : (3 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 1 ∧ (3 : Fin 4) ≠ 2 ∧ (2 : Fin 4) ≠ 0 ∧
    (2 : Fin 4) ≠ 1 := by
  decide

/-- At `r = 6`, with `g = -1/3 + 5` on all edges, there is a colouring of degree `1` with the
pieces `17/3, 20/3, 2/3, -1/3`. -/
theorem exists_thetaColouring_six :
    ∃ c : theta.DegreeColouring (0 : Fin 3) 6 (fun _ => ((14 / 3 : ℂ) : DegreeGroup)) 1,
      c.weight (.inr 0) = 17 / 3 ∧ c.weight (.inr 1) = 20 / 3 ∧ c.weight (.inr 2) = 2 / 3 ∧
        c.weight (.inr 3) = -1 / 3 := by
  refine ⟨{
    weight := Sum.elim (fun _ => -1 / 3) fun i =>
      if i = 0 then 17 / 3 else if i = 1 then 20 / 3 else if i = 2 then 2 / 3 else -1 / 3
    mem_typical := ?_
    degree_edge := fun _ => coe_eq_of_sub_eq 0 (by norm_num)
    degree_first := coe_eq_of_sub_eq 3 (by norm_num)
    degree_last := coe_eq_of_sub_eq 0 (by norm_num [piece_ne])
    piece_zero := by norm_num [rPrime, piece_ne]
    piece_one := by norm_num [parityShift]
    piece_two := by norm_num [parityShift, piece_ne]
    closed := fun h => by simp [theta] at h
    vertex_sum := ?_
    point_sum := ?_ }, rfl, rfl, rfl, rfl⟩
  · rintro (e | i)
    · simpa using mem_typicalColours 6 (n := -1) (by decide)
    · fin_cases i
      · simpa using mem_typicalColours 6 (n := 17) (by decide)
      · simpa using mem_typicalColours 6 (n := 20) (by decide)
      · simpa using mem_typicalColours 6 (n := 2) (by decide)
      · simpa using mem_typicalColours 6 (n := -1) (by decide)
  · intro v
    cases v
    · exact ⟨-5, by decide, by rw [(vertexSum_theta _).2]; norm_num⟩
    · exact ⟨-1, by decide, by rw [(vertexSum_theta _).1]; norm_num [piece_ne]⟩
  · intro j hj
    cases j
    · exact absurd rfl hj
    · exact ⟨-1, by decide, by rw [(vertexSum_point _).1]; norm_num⟩
    · exact ⟨1, by decide, by rw [(vertexSum_point _).2]; norm_num [piece_ne]⟩

/-- At `r = 3`, with `g = 2/3` on all edges, there is a colouring of degree `0` with all weights
`2/3`. -/
theorem exists_thetaColouring_three :
    ∃ c : theta.DegreeColouring (0 : Fin 3) 3 (fun _ => ((2 / 3 : ℂ) : DegreeGroup)) 0,
      ∀ x, c.weight x = 2 / 3 := by
  refine ⟨{
    weight := fun _ => 2 / 3
    mem_typical := fun _ => by simpa using mem_typicalColours 3 (n := 2) (by decide)
    degree_edge := fun _ => coe_eq_of_sub_eq 1 (by norm_num)
    degree_first := coe_eq_of_sub_eq 1 (by norm_num)
    degree_last := coe_eq_of_sub_eq 1 (by norm_num)
    piece_zero := by simp
    piece_one := by simp [parityShift]
    piece_two := by simp [parityShift]
    closed := fun _ => rfl
    vertex_sum := ?_
    point_sum := ?_ }, fun _ => rfl⟩
  · intro v
    cases v
    · exact ⟨-2, by decide, by rw [(vertexSum_theta _).2]; norm_num⟩
    · exact ⟨2, by decide, by rw [(vertexSum_theta _).1]; norm_num⟩
  · intro j hj
    cases j
    · exact absurd rfl hj
    · exact ⟨0, by decide, by rw [(vertexSum_point _).1]; norm_num⟩
    · exact ⟨0, by decide, by rw [(vertexSum_point _).2]; norm_num⟩

/-- At `r = 6` there is no colouring of degree `2` of the theta graph: the two vertex sums would
differ by `12`. -/
theorem not_nonempty_thetaColouring_two (g : Fin 3 → DegreeGroup) :
    IsEmpty (theta.DegreeColouring (0 : Fin 3) 6 g 2) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨h, hh, e⟩ := c.vertex_sum true
  obtain ⟨k, hk, e'⟩ := c.vertex_sum false
  rw [(vertexSum_theta c.weight).1] at e
  rw [(vertexSum_theta c.weight).2, c.piece_zero] at e'
  have : (h : ℂ) + k = ((-12 : ℤ) : ℂ) := by
    rw [← e, ← e']
    simp [rPrime]
    ring
  have hs : h + k = -12 := by exact_mod_cast this
  simp only [weightSetH, Finset.mem_image, Finset.mem_range] at hh hk
  obtain ⟨i, -, rfl⟩ := hh
  obtain ⟨j, -, rfl⟩ := hk
  omega

/-- The middle point needs no condition: `e₀' - e₁' = 2 r' d`, the weight of `σ^d`. -/
theorem piece_one_sub_piece_two {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {Γ : SpineGraph V E} {e₁ : E} {r : ℕ} [r.AtLeastTwo] {g : E → DegreeGroup} {d : ℤ}
    (c : Γ.DegreeColouring e₁ r g d) :
    c.weight (.inr 1) - c.weight (.inr 2) = 2 * (rPrime r : ℂ) * d := by
  rw [c.piece_one, c.piece_two, c.piece_zero]
  ring

/-- In a colouring of degree `1` for `r = 6` the sum at the middle point is `6`, which is not in
`H₆`: the rule of the vertices cannot be asked there. -/
theorem middle_sum_not_mem {g : Fin 3 → DegreeGroup}
    (c : theta.DegreeColouring (0 : Fin 3) 6 g 1) :
    ¬ ∃ h ∈ weightSetH 6,
      theta.vertexSum 0 (splitWeight 0 c.weight) (.inr (.inl .zero)) = h := by
  rintro ⟨h, hh, e⟩
  rw [vertexSum_middle, piece_one_sub_piece_two c] at e
  have h6 : h = 6 := by
    have : ((h : ℤ) : ℂ) = ((6 : ℤ) : ℂ) := by rw [← e]; norm_num [rPrime]
    exact_mod_cast this
  subst h6
  revert hh
  decide

/-- The degree of `e₀'` is the value of `g` on `e₁` moved by `ε`. -/
theorem degree_piece_one {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {Γ : SpineGraph V E} {e₁ : E} {r : ℕ} [r.AtLeastTwo] {g : E → DegreeGroup} {d : ℤ}
    (c : Γ.DegreeColouring e₁ r g d) :
    ((c.weight (.inr 1) + (r : ℂ) - 1 : ℂ) : DegreeGroup) =
      g e₁ + ((parityShift r : ℂ) : DegreeGroup) := by
  rw [← c.degree_first, c.piece_one, ← QuotientAddGroup.mk_add]
  exact congrArg _ (by ring)

/-- The values of `g` at a vertex of the theta graph add up to zero, as those of a cohomology
class do on the meridians. -/
theorem sum_degree_eq_zero {r : ℕ} [r.AtLeastTwo] {g : Fin 3 → DegreeGroup} {d : ℤ}
    (c : theta.DegreeColouring (0 : Fin 3) r g d) : g 0 + g 1 + g 2 = 0 := by
  obtain ⟨h, hh, e⟩ := c.vertex_sum true
  rw [(vertexSum_theta c.weight).1] at e
  simp only [weightSetH, Finset.mem_image, Finset.mem_range] at hh
  obtain ⟨i, -, rfl⟩ := hh
  rw [← c.degree_last, ← c.degree_edge ⟨1, by decide⟩, ← c.degree_edge ⟨2, by decide⟩,
    ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
  refine ⟨(i : ℤ) + r - 1, ?_⟩
  simp only [zsmul_eq_mul]
  push_cast at e ⊢
  linear_combination -e

/-- The middle new edge carries `σ^d` and the outer ones `V₀`. -/
theorem colour_new
    (c : theta.DegreeColouring (0 : Fin 3) 6 (fun _ => ((14 / 3 : ℂ) : DegreeGroup)) 1) :
    c.colour (.inr 0) = WeightModule.sigmaPow 6 1 ∧
      c.colour (.inr 1) = WeightModule.typical 6 0 (Or.inr ⟨0, by simp⟩) ∧
      c.colour (.inr (-1)) = WeightModule.typical 6 0 (Or.inr ⟨0, by simp⟩) := by
  rw [c.colour_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- On a circle there are colourings of degree `0` only. -/
theorem circle_iff {d : ℤ} :
    Nonempty (circle.DegreeColouring () 3 (fun _ => ((2 / 3 : ℂ) : DegreeGroup)) d) ↔ d = 0 := by
  constructor
  · rintro ⟨c⟩
    have h := c.closed rfl
    rw [c.piece_zero] at h
    simpa [rPrime] using h
  · rintro rfl
    refine ⟨{
      weight := fun _ => 2 / 3
      mem_typical := fun _ => by simpa using mem_typicalColours 3 (n := 2) (by decide)
      degree_edge := fun e => (e.2 rfl).elim
      degree_first := coe_eq_of_sub_eq 1 (by norm_num)
      degree_last := coe_eq_of_sub_eq 1 (by norm_num)
      piece_zero := by simp
      piece_one := by simp [parityShift]
      piece_two := by simp [parityShift]
      closed := fun _ => rfl
      vertex_sum := fun v => v.elim
      point_sum := ?_ }⟩
    intro j hj
    refine ⟨0, by decide, ?_⟩
    have h' : (Finset.univ : Finset SignType) = {.neg, .zero, .pos} := by decide
    have : IsEmpty {e : Unit // e ≠ ()} := ⟨fun e => e.2 rfl⟩
    cases j
    · exact absurd rfl hj
    all_goals
      simp [vertexSum, Fintype.sum_sum_type, Fin.sum_univ_four, h', splitWeight, splitSrc,
        splitTgt, circle]

end

end SpineGraph.SpineColouringSanity
