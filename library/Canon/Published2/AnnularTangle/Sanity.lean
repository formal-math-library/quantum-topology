/-
Tests for `Canon.Published2.AnnularTangle`.
-/
import Canon.Lemmas.Checks.GraphPlanarAlgebra.Edges
import Canon.Lemmas.Links2.AnnularTangle.GraphAction
import Canon.Lemmas.Links2.AnnularTangle.Pairings
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Basis
import Canon.PlanarAlgebra.AnnularTL.Diagram
import Canon.PlanarAlgebra.GraphPlanarAlgebra.Sanity
import Canon.Published2.AnnularTangle

/-!
# Tests for caps, cups and the rotation

The tangles act on the functions on the loops of a bipartite graph.  A cap undoes a cup up to the
loop value, and a neighbouring cap undoes it exactly.  The rotation turns the loops, so that its
eigenvalues on lowest weight vectors are roots of unity.  On pairings of points they act by joining
points as their names say.
-/

namespace Published2.AnnularTangle.Sanity

open ShadedPlanar BipartiteMultigraph

variable {V : Type*} [Fintype V] {G : BipartiteMultigraph V} {lam : V → ℝ}
  (hlam : IsSpinVector lam) {s : Bool} {m : ℕ}

/-- A cap on a cup closes a loop, which has the value `δ`. -/
theorem act_cap_cup {δ : ℝ} (hδ : G.IsPerronFrobenius δ lam) (f : G.Loop (s, m) → ℂ)
    (i : Fin (2 * m + 1)) :
    (G.planarAlgebra lam hlam).act (cap s m i)
      (fun _ => (G.planarAlgebra lam hlam).act (cup s m i) fun _ => f) = (δ : ℂ) • f := by
  funext l
  obtain ⟨⟨v, γ⟩, hl⟩ := l
  obtain ⟨i, hi⟩ := i
  obtain ⟨α, β, rfl, rfl⟩ : ∃ α β : List G.Dart, α.length = i ∧ α ++ β = γ :=
    ⟨γ.take i, γ.drop i, by have := hl.2.1; simp at this ⊢; omega, List.take_append_drop _ _⟩
  have hu : lam (vertexAt (v, α ++ β) α.length) ≠ 0 := (hlam _).ne'
  refine (act_cap hlam _ _ _).trans ?_
  have key (e : Σ w : V, Fin (G.adj (vertexAt (v, α ++ β) α.length) w)) :
      extend ((G.planarAlgebra lam hlam).act (cup s m ⟨_, hi⟩) fun _ => f)
        (v, (α ++ β).take α.length ++
          ([⟨_, e.1, e.2⟩, Dart.rev ⟨_, e.1, e.2⟩] ++ (α ++ β).drop α.length)) =
      (Real.sqrt (lam e.1 / lam (vertexAt (v, α ++ β) α.length)) : ℂ) * f ⟨_, hl⟩ := by
    have h : G.IsLoop (s, m + 1)
        (v, α ++ (⟨_, e.1, e.2⟩ : G.Dart) :: Dart.rev ⟨_, e.1, e.2⟩ :: β) :=
      ⟨hl.1, by have := hl.2.1; simp at this ⊢; omega, isPath_insert hl.2.2 rfl⟩
    rw [← Checks.HalfTop.extend_of_isLoop f hl]
    have h' := (Checks.HalfTop.extend_of_isLoop
      ((G.planarAlgebra lam hlam).act (cup s m ⟨_, hi⟩) fun _ => f) h).trans (act_cup hlam f hi h)
    rw [if_pos rfl] at h'
    simpa using h'
  refine (Finset.sum_congr rfl fun e _ => congrArg _ (key e)).trans ?_
  simp only [← mul_assoc, Checks.HalfTop.sqrt_mul_sqrt_div lam hlam]
  rw [← Finset.sum_mul]
  refine congrArg (· * f ⟨_, hl⟩) ?_
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
    ← Finset.sum_div]
  rw [div_eq_iff (Complex.ofReal_ne_zero.2 hu)]
  exact_mod_cast hδ.2.2 _

/-- A cap that joins one end of a cup to the next point straightens the string. -/
theorem act_cap_succ_cup (f : G.Loop (s, m) → ℂ) (i : Fin (2 * m)) :
    (G.planarAlgebra lam hlam).act (cap s m i.succ)
      (fun _ => (G.planarAlgebra lam hlam).act (cup s m i.castSucc) fun _ => f) = f := by
  classical
  funext l
  obtain ⟨⟨v, γ⟩, hl⟩ := l
  obtain ⟨i, hi⟩ := i
  obtain ⟨α, c, β, rfl, rfl⟩ : ∃ α c β, α.length = i ∧ α ++ c :: β = γ := by
    have hi : i < γ.length := hi.trans_eq hl.2.1.symm
    exact ⟨γ.take i, γ[i], γ.drop (i + 1), by simp; omega, by simp⟩
  have hc : vertexAt (v, α ++ c :: β) (Fin.succ ⟨α.length, hi⟩) = c.dst :=
    Checks.HalfTop.vertexAt_append_cons v α c β
  refine (act_cap hlam _ _ _).trans ?_
  rw [hc]
  have key (e : Σ w : V, Fin (G.adj c.dst w)) :
      extend ((G.planarAlgebra lam hlam).act (cup s m ⟨α.length, Nat.lt_succ_of_lt hi⟩) fun _ => f)
        (v, (α ++ c :: β).take (α.length + 1) ++
          ([⟨_, e.1, e.2⟩, Dart.rev ⟨_, e.1, e.2⟩] ++ (α ++ c :: β).drop (α.length + 1))) =
      if e = ⟨c.src, c.rev.index⟩ then
        (Real.sqrt (lam c.dst / lam c.src) : ℂ) * f ⟨_, hl⟩ else 0 := by
    have h : G.IsLoop (s, m + 1) (v, α ++ c :: (⟨_, e.1, e.2⟩ : G.Dart) ::
        Dart.rev ⟨_, e.1, e.2⟩ :: β) := by
      have := isPath_insert (α := α ++ [c]) (β := β) (d := ⟨c.dst, e.1, e.2⟩)
        (by simpa using hl.2.2) (by simpa using hc)
      exact ⟨hl.1, by have := hl.2.1; simp at this ⊢; omega, by simpa using this⟩
    have hrow : (α ++ c :: β).take (α.length + 1) ++
        ([⟨_, e.1, e.2⟩, Dart.rev ⟨_, e.1, e.2⟩] ++ (α ++ c :: β).drop (α.length + 1)) =
          α ++ c :: ⟨_, e.1, e.2⟩ :: Dart.rev ⟨_, e.1, e.2⟩ :: β := by
      simp [List.take_append, List.drop_append, List.take_of_length_le (Nat.le_succ α.length),
        List.drop_eq_nil_of_le (Nat.le_succ α.length)]
    rw [hrow, Checks.HalfTop.extend_of_isLoop _ h, ← Checks.HalfTop.extend_of_isLoop f hl]
    refine (act_cup hlam f _ h).trans ?_
    by_cases he : e = ⟨c.src, c.rev.index⟩
    · subst he
      rw [if_pos rfl]
      exact if_pos rfl
    · rw [if_neg he, if_neg fun h => he ?_]
      rw [Dart.mk.injEq] at h
      exact Sigma.ext h.2.1 h.2.2
  refine (Finset.sum_congr rfl fun e _ => congrArg _ (key e)).trans ?_
  rw [Finset.sum_eq_single ⟨c.src, c.rev.index⟩ (fun e _ he => by rw [if_neg he, mul_zero])
    (by simp), if_pos rfl, ← mul_assoc, Checks.HalfTop.sqrt_div_mul_sqrt_div lam hlam,
    div_self (hlam _).ne', Real.sqrt_one, Complex.ofReal_one, one_mul]

omit [Fintype V] in
/-- A loop turned by two edges is a loop. -/
theorem isLoop_rotate {c : Colour} {v : V} {a b : G.Dart} {γ : List G.Dart}
    (h : G.IsLoop c (v, a :: b :: γ)) : G.IsLoop c (b.dst, γ ++ [a, b]) := by
  obtain ⟨hv, hγ, rfl, hb, hp⟩ := h
  refine ⟨?_, by simp at hγ ⊢; omega, hp.append ⟨rfl, hb, rfl⟩⟩
  have h₁ := Checks.GraphEdges.side_dst a
  have h₂ := Checks.GraphEdges.side_dst b
  exact h₂.trans ((congrArg _ ((congrArg _ hb).trans h₁)).trans ((Bool.not_not _).trans hv))

open Classical in
/-- The tangle with a cap and a cup is the composite of the two. -/
theorem act_cup_cap (f : G.Loop (s, m + 1) → ℂ) (i : Fin (2 * m + 1)) :
    (G.planarAlgebra lam hlam).act (cup s m i)
      (fun _ => (G.planarAlgebra lam hlam).act (cap s m i) fun _ => f) =
    (G.planarAlgebra lam hlam).act (capCup s m i) fun _ => f := by
  funext ⟨⟨v, γ⟩, hl⟩
  obtain ⟨i, hi⟩ := i
  obtain ⟨α, d, e, β, rfl, rfl⟩ : ∃ α d e β, α.length = i ∧ α ++ d :: e :: β = γ := by
    have h : i + 1 < γ.length := by
      have := hl.2.1
      simp at this
      omega
    exact ⟨γ.take i, γ[i], γ[i + 1], γ.drop (i + 2), by simp; omega, by simp⟩
  refine ((act_capCup hlam f hi rfl hl).trans (Eq.trans ?_ (act_cup hlam _ hi hl).symm)).symm
  by_cases he : e = d.rev
  · subst he
    obtain ⟨hv, hp⟩ := isPath_remove hl.2.2
    have h : G.IsLoop (s, m) (v, α ++ β) := ⟨hl.1, by have := hl.2.1; simp at this ⊢; omega, hp⟩
    rw [if_pos rfl, if_pos rfl, Checks.HalfTop.extend_of_isLoop _ h]
    refine congrArg _ ((act_cap hlam f ⟨_, hi⟩ ⟨_, h⟩).trans ?_).symm
    obtain ⟨u, w, k⟩ := d
    obtain rfl : vertexAt (v, α ++ β) α.length = u := hv
    simp
  · rw [if_neg he, if_neg he]

/-- The rotation turns the loops, two edges at a time. -/
theorem extend_iterate_rotation (f : G.Loop (s, m + 1) → ℂ) {v w : V} (k : ℕ) {α β : List G.Dart}
    (hα : α.length = 2 * k) (hp : IsPath v α w) (hl : G.IsLoop (s, m + 1) (v, α ++ β)) :
    (lam v : ℂ) * extend ((fun f => (G.planarAlgebra lam hlam).act (rotation s m) fun _ => f)^[k] f)
      (v, α ++ β) = lam w * extend f (w, β ++ α) := by
  induction k generalizing v α β with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hα
    obtain rfl : v = w := hp
    simp
  | succ k ih =>
    match α, hα with
    | ⟨_, _, i⟩ :: ⟨a, b, j⟩ :: α, hα =>
      obtain ⟨rfl, rfl, hp⟩ := hp
      have hl' : G.IsLoop (s, m + 1) (b, α ++ (β ++ [⟨_, a, i⟩, ⟨a, b, j⟩])) := by
        simpa using isLoop_rotate hl
      have h₂ := ih (by simp at hα; omega) hp hl'
      rw [Function.iterate_succ_apply', Checks.HalfTop.extend_of_isLoop _ hl]
      refine (congrArg _ (act_rotation hlam _ (γ := α ++ β) hl)).trans ?_
      rw [List.append_assoc] at h₂ ⊢
      rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hlam _).ne')]
      exact h₂

/-- The last cap is a cap up to turns: the rotation moves its string to the points 1 and 2. -/
theorem act_rotation_lastCap (f : G.Loop (s, m + 2) → ℂ) {i : Fin (2 * (m + 1) + 1)}
    (hi : i.1 = 1) : (G.planarAlgebra lam hlam).act (rotation s m)
      (fun _ => (G.planarAlgebra lam hlam).act (lastCap s (m + 1)) fun _ => f) =
    (G.planarAlgebra lam hlam).act (cap s (m + 1) i)
      (fun _ => (G.planarAlgebra lam hlam).act (rotation s (m + 1)) fun _ => f) := by
  obtain ⟨_, hi'⟩ := i
  obtain rfl := hi
  funext ⟨⟨v, γ⟩, hl⟩
  match γ, hl with
  | ⟨u, _, i⟩ :: ⟨a, x, j⟩ :: γ, hl =>
    obtain ⟨rfl, rfl, hp⟩ := hl.2.2
    have h := isLoop_rotate hl
    have h' : G.IsLoop (s, m + 1) (x, (γ ++ [⟨u, a, i⟩]) ++ [⟨a, x, j⟩]) := by simpa using h
    refine (act_rotation hlam _ hl).trans (Eq.trans ?_ (act_cap hlam _ _ _).symm)
    have e : (⟨_, h⟩ : G.Loop (s, m + 1)) = ⟨_, h'⟩ := Subtype.ext (by simp)
    rw [Checks.HalfTop.extend_of_isLoop _ h, e]
    refine (congrArg _ (act_lastCap_succ hlam f h')).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h₁ : G.IsLoop (s, m + 2) (u, (⟨u, a, i⟩ : G.Dart) :: ⟨a, e.1, e.2⟩ ::
        Dart.rev ⟨a, e.1, e.2⟩ :: ⟨a, x, j⟩ :: γ) :=
      ⟨hl.1, by have := hl.2.1; simp at this ⊢; omega, rfl, rfl, rfl, rfl, hp⟩
    have h₂ := (Checks.HalfTop.extend_of_isLoop
      ((G.planarAlgebra lam hlam).act (rotation s (m + 1)) fun _ => f) h₁).trans
        (act_rotation hlam f h₁)
    refine Eq.trans ?_ (congrArg _ h₂.symm)
    have ha : (lam a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hlam a).ne'
    have hx : (lam x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hlam x).ne'
    change _ = (Real.sqrt (lam e.1 / lam a) : ℂ) * _
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    field_simp

/-- The rotation of a disc with `2 * (m + 1)` points has the order `m + 1`. -/
theorem iterate_rotation (f : G.Loop (s, m + 1) → ℂ) :
    (fun f => (G.planarAlgebra lam hlam).act (rotation s m) fun _ => f)^[m + 1] f = f := by
  funext ⟨⟨v, γ⟩, hl⟩
  have h := extend_iterate_rotation hlam f (m + 1) (β := []) hl.2.1 hl.2.2 (by simpa using hl)
  rw [List.nil_append, List.append_nil, Checks.HalfTop.extend_of_isLoop _ hl,
    Checks.HalfTop.extend_of_isLoop _ hl] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hlam v).ne') h

/-- The rotation is linear. -/
theorem act_rotation_smul (c : ℂ) (f : G.Loop (s, m + 1) → ℂ) :
    (G.planarAlgebra lam hlam).act (rotation s m) (fun _ => c • f) =
      c • (G.planarAlgebra lam hlam).act (rotation s m) fun _ => f := by
  funext ⟨⟨v, γ⟩, hl⟩
  match γ, hl with
  | ⟨_, _, i⟩ :: ⟨a, b, j⟩ :: γ, hl =>
    obtain ⟨rfl, rfl, -⟩ := hl.2.2
    refine (act_rotation hlam _ hl).trans
      (Eq.trans ?_ (congrArg (c * ·) (act_rotation hlam _ hl)).symm)
    rw [Checks.HalfTop.extend_of_isLoop _ (isLoop_rotate hl),
      Checks.HalfTop.extend_of_isLoop _ (isLoop_rotate hl)]
    exact mul_left_comm _ _ _

/-- The eigenvalue of the rotation on a lowest weight vector of weight `m + 1` is a root of unity
of this order. -/
theorem pow_eq_one {ω : ℂ} {x : G.Loop (s, m + 1) → ℂ}
    (h : IsLowestWeightVector (G.planarAlgebra lam hlam) ω x) (hx : x ≠ 0) : ω ^ (m + 1) = 1 := by
  have key (k : ℕ) :
      (fun f => (G.planarAlgebra lam hlam).act (rotation s m) fun _ => f)^[k] x = ω ^ k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, act_rotation_smul, h.act_rotation, smul_smul, pow_succ]
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
  exact (mul_eq_right₀ hl).1 (congrFun ((key (m + 1)).symm.trans (iterate_rotation hlam x)) l)

section Segment

open BipartiteMultigraph.Sanity

variable {n : ℕ} (f : (segment n).Loop (false, 1) → ℂ)

theorem extend_roundTrip (i j : Fin n) :
    extend f (false, [edge i, (edge j).rev]) = f (roundTrip i j) :=
  dif_pos (roundTrip i j).2

/-- For two vertices joined by edges, the functions on the loops of length two are matrices, with
rows and columns for the edges.  The cap has their trace as its value. -/
theorem act_cap_segment : (((segment n).planarAlgebra 1 fun _ => one_pos).act (cap false 0 0)
    fun _ => f) (point n false) = ∑ i, f (roundTrip i i) := by
  refine (act_cap _ f 0 _).trans ((sum_segment _).trans (Finset.sum_congr rfl fun i _ => ?_))
  rw [← extend_roundTrip f]
  simp [edge, vertexAt, point]

/-- So has the last cap, whose value is a function on the other vertex. -/
theorem act_lastCap_segment : (((segment n).planarAlgebra 1 fun _ => one_pos).act (lastCap false 0)
    fun _ => f) (point n true) = ∑ i, f (roundTrip i i) := by
  refine (act_lastCap_zero _ f (point n true).2).trans
    ((sum_segment_true _).trans (Finset.sum_congr rfl fun i _ => ?_))
  rw [← extend_roundTrip f]
  simp [edge, Dart.rev]
  rfl

/-- The lowest weight vectors of weight one are the matrices of trace zero. -/
theorem isLowestWeightVector_segment :
    IsLowestWeightVector (m := 0) ((segment n).planarAlgebra 1 fun _ => one_pos) 1 f ↔
      ∑ i, f (roundTrip i i) = 0 := by
  refine ⟨fun h => act_cap_segment f ▸ congrFun (h.act_cap 0) _, fun h => ⟨fun i => ?_, ?_, ?_⟩⟩
  · obtain rfl : i = 0 := Fin.ext (by omega)
    funext ⟨⟨v, γ⟩, hv, hγ, _⟩
    obtain rfl : v = false := hv
    obtain rfl := List.length_eq_zero_iff.1 hγ
    exact (act_cap_segment f).trans h
  · funext ⟨⟨v, γ⟩, hv, hγ, _⟩
    obtain rfl : v = true := hv
    obtain rfl := List.length_eq_zero_iff.1 hγ
    exact (act_lastCap_segment f).trans h
  · exact (iterate_rotation _ f).trans (one_smul ℂ f).symm

/-- A cap and a cup together send a matrix to a multiple of the unit matrix. -/
theorem exists_act_capCup_segment (n : ℕ) : ∃ i, ∀ (f : (segment n).Loop (false, 1) → ℂ) (j k),
    (((segment n).planarAlgebra 1 fun _ => one_pos).act (capCup false 0 i) fun _ => f)
      (roundTrip j k) = if j = k then ∑ i, f (roundTrip i i) else 0 := by
  classical
  refine ⟨⟨0, one_pos⟩, fun f j k => ?_⟩
  refine (act_capCup (G := segment n) (s := false) (m := 0) (fun _ => one_pos) f (α := [])
    (β := []) (d := edge j) (e := (edge k).rev) one_pos rfl (roundTrip j k).2).trans ?_
  have h : (edge k).rev = (edge j).rev ↔ j = k :=
    ⟨fun h => (edge_injective (by simpa [Dart.rev_rev] using congrArg Dart.rev h)).symm,
      fun h => h ▸ rfl⟩
  refine if_congr h ?_ rfl
  refine (congrArg ((Real.sqrt (1 / 1) : ℂ) * ·) ((sum_segment _).trans (Finset.sum_congr rfl
    fun i _ => congrArg ((Real.sqrt (1 / 1) : ℂ) * ·) (extend_roundTrip f i i)))).trans ?_
  simp

end Segment

section Closures

variable {P : Colour → Type} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {O : Operations P}
  {ω : ℂ}

/-- The two closures of a lowest weight vector of weight one are zero. -/
theorem act_closeRight_eq_zero {x : P (false, 1)} (h : IsLowestWeightVector (m := 0) O ω x) :
    O.act (Picture.closeRight false 1) (fun _ => x) = 0 :=
  h.act_cap 0

theorem act_closeLeft_eq_zero {x : P (false, 1)} (h : IsLowestWeightVector (m := 0) O ω x) :
    O.act (Picture.closeLeft false 1) (fun _ => x) = 0 :=
  h.act_lastCap

/-- A lowest weight vector that is not zero has one eigenvalue. -/
theorem eigenvalue_unique {x : P (s, m + 1)} {ω' : ℂ} (h : IsLowestWeightVector O ω x)
    (h' : IsLowestWeightVector O ω' x) (hx : x ≠ 0) : ω = ω' :=
  smul_left_injective ℂ hx (h.act_rotation.symm.trans h'.act_rotation)

end Closures

/-- The inclusion of one space of a planar algebra in the next is a cup. -/
theorem exists_cup_eq_incl (s : Bool) (m : ℕ) : ∃ i, cup s m i = Picture.incl s m :=
  ⟨⟨m, by omega⟩, rfl⟩

/-- If only one edge ends at a vertex, a lowest weight vector of weight one is zero at the loop that
starts there and runs back and forth along this edge. -/
theorem eq_zero_of_leaf {ω : ℂ} {x : G.Loop (s, 1) → ℂ}
    (h : IsLowestWeightVector (m := 0) (G.planarAlgebra lam hlam) ω x) {v w : V}
    {i : Fin (G.adj v w)} (hv : ∀ e : Σ w, Fin (G.adj v w), e = ⟨w, i⟩) (hs : G.side v = s) :
    extend x (v, [⟨v, w, i⟩, Dart.rev ⟨v, w, i⟩]) = 0 := by
  have h₁ := (act_cap hlam x 0 ⟨(v, []), hs, rfl, rfl⟩).symm.trans (congrFun (h.act_cap 0) _)
  have h₂ := (Fintype.sum_eq_single ⟨w, i⟩ fun e he => absurd (hv e) he).symm.trans h₁
  refine (mul_eq_zero.1 h₂).resolve_left (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ?_))
  exact div_pos (hlam _) (hlam _)

/-- So it is at the loop that runs back and forth along this edge from its other end. -/
theorem eq_zero_of_leaf' {ω : ℂ} {x : G.Loop (s, 1) → ℂ}
    (h : IsLowestWeightVector (m := 0) (G.planarAlgebra lam hlam) ω x) {v w : V}
    {i : Fin (G.adj v w)} (hv : ∀ e : Σ w, Fin (G.adj v w), e = ⟨w, i⟩) (hs : G.side v = !s) :
    extend x (w, [Dart.rev ⟨v, w, i⟩, ⟨v, w, i⟩]) = 0 := by
  have h₁ := (act_lastCap_zero hlam x ⟨hs, rfl, rfl⟩).symm.trans (congrFun h.act_lastCap _)
  have h₂ := (Fintype.sum_eq_single ⟨w, i⟩ fun e he => absurd (hv e) he).symm.trans h₁
  refine (mul_eq_zero.1 ((mul_eq_zero.1 h₂).resolve_left ?_)).resolve_left
    (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (div_pos (hlam _) (hlam _))))
  exact div_ne_zero (Complex.ofReal_ne_zero.2 (hlam _).ne') (Complex.ofReal_ne_zero.2 (hlam _).ne')

open BipartiteMultigraph.Sanity in
/-- The path with three vertices has no lowest weight vector of weight one at its middle vertex. -/
theorem eq_zero_of_path3 {ω : ℂ} {x : path3.Loop (true, 1) → ℂ}
    (h : IsLowestWeightVector (m := 0) (path3.planarAlgebra 1 fun _ => one_pos) ω x) : x = 0 := by
  funext ⟨⟨v, γ⟩, hl⟩
  match γ, hl with
  | [⟨_, _, i⟩, ⟨a, b, j⟩], hl =>
    obtain ⟨rfl, rfl, rfl⟩ := hl.2.2
    have h₁ : ∀ a b, path3.adj a b ≤ 1 := by decide
    have h₂ : ∀ a : Fin 3, a ≠ 1 → ∀ (i : Fin (path3.adj a 1)) (e : Σ w, Fin (path3.adj a w)),
        e = ⟨1, i⟩ := by decide
    obtain rfl : b = 1 := by simpa [path3] using hl.1
    have ha : a ≠ 1 := by
      rintro rfl
      exact j.elim0
    obtain rfl : i = j.cast (path3.adj_comm a 1) :=
      Fin.ext (by have := i.2.trans_le (h₁ 1 a); have := j.2.trans_le (h₁ a 1); simp; omega)
    exact (Checks.HalfTop.extend_of_isLoop x hl).symm.trans
      (eq_zero_of_leaf' _ h (h₂ a ha j) (by simp [path3, ha]))

/-- A function of six numbers of edges, which the rotation by two places multiplies by `ω`. -/
def rotated (ω : ℂ) : List ℕ → ℂ
  | [0, 1, 0, 1, 0, 2] => 1
  | [0, 1, 0, 2, 0, 1] => ω
  | [0, 2, 0, 1, 0, 1] => ω ^ 2
  | _ => 0

/-- The function is zero if two neighbours are equal. -/
theorem rotated_eq_zero {ω : ℂ} {a b c d e f : ℕ}
    (h : a = b ∨ b = c ∨ c = d ∨ d = e ∨ e = f ∨ f = a) : rotated ω [a, b, c, d, e, f] = 0 := by
  unfold rotated
  split
  case h_4 => rfl
  all_goals simp_all

/-- The rotation by two places multiplies it by `ω`. -/
theorem rotated_rotate {ω : ℂ} (hω : ω ^ 3 = 1) (a b c d e f : ℕ) :
    rotated ω [c, d, e, f, a, b] = ω * rotated ω [a, b, c, d, e, f] := by
  unfold rotated
  split <;> split <;> simp_all [pow_succ']

/-- For two vertices joined by three edges there are lowest weight vectors of weight three with any
cube root of unity as their eigenvalue. -/
theorem isLowestWeightVector_rotated {ω : ℂ} (hω : ω ^ 3 = 1) :
    IsLowestWeightVector (s := false) (m := 2)
      ((BipartiteMultigraph.Sanity.segment 3).planarAlgebra 1 fun _ => one_pos) ω
        fun l => rotated ω (l.1.2.map fun d => d.index.1) := by
  have key (r : (BipartiteMultigraph.Sanity.segment 3).Row)
      (hr : rotated ω (r.2.map fun d => d.index.1) = 0) :
      extend (c := (false, 3)) (fun l => rotated ω (l.1.2.map fun d => d.index.1)) r = 0 := by
    unfold extend
    split_ifs
    exacts [hr, rfl]
  refine ⟨fun i => ?_, ?_, ?_⟩
  · funext ⟨⟨v, γ⟩, hl⟩
    refine (act_cap _ _ i _).trans (Finset.sum_eq_zero fun e _ => mul_eq_zero_of_right _ (key _ ?_))
    match γ, hl with
    | [a, b, c, d], hl => fin_cases i <;> exact rotated_eq_zero (by simp [Dart.rev])
  · refine (act_lastCap_eq_zero_iff _ _).2 fun v γ hl => Finset.sum_eq_zero fun e _ =>
      mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (key _ ?_))
    match γ, hl with
    | [a, b, c, d], hl => exact rotated_eq_zero (by simp [Dart.rev])
  · funext ⟨⟨v, γ⟩, hl⟩
    match γ, hl with
    | [⟨_, _, i⟩, ⟨a, b, j⟩, c, d, e, f], hl =>
      obtain ⟨rfl, rfl, h⟩ := hl.2.2
      refine (act_rotation _ _ (γ := [c, d, e, f]) hl).trans ?_
      rw [Checks.HalfTop.extend_of_isLoop _ (isLoop_rotate hl)]
      exact (by simp : _ = _).trans (rotated_rotate hω _ _ _ _ _ _)

section Pairings

open TemperleyLiebB

/-- If no closed string arises, a tangle with one disc takes a pairing of the points of the disc to
a pairing of its own points. -/
theorem act_pairing {X Y : Colour} (δ : ℝ) (T : Picture (fun _ : Unit => X) Y)
    (D : Diagram 0 (2 * X.2)) (D' : Diagram 0 (2 * Y.2))
    (h : stackDiagrams (fun _ => D) 0 T.word _ T.valid (Diagram.id 0, 0) = (D', 0)) :
    (temperleyLieb δ).act T (fun _ => Finsupp.single D 1) = Finsupp.single D' 1 :=
  (temperleyLieb_act_single_eq δ T (fun _ => D) h).trans (by rw [pow_zero])

/-- The cap between the points 1 and 2 makes one string of the pairing (0 1)(2 3). -/
theorem act_cap_pairing (δ : ℝ) : (temperleyLieb δ).act (cap false 1 1)
    (fun _ => Finsupp.single (⟨Sum.map id ![1, 0, 3, 2], by decide⟩ : Diagram 0 4) 1) =
      Finsupp.single (⟨Sum.map id ![1, 0], by decide⟩ : Diagram 0 2) 1 :=
  act_pairing δ _ _ _ (by decide +kernel)

/-- The last cap joins the points 7 and 0 and moves the point 2 to 0: it takes (0 1)(2 3)(4 7)(5 6)
to (0 1)(2 5)(3 4). -/
theorem act_lastCap_pairing (δ : ℝ) : (temperleyLieb δ).act (lastCap false 3)
    (fun _ => Finsupp.single (⟨Sum.map id ![1, 0, 3, 2, 7, 6, 5, 4], by decide⟩ : Diagram 0 8) 1) =
      Finsupp.single (⟨Sum.map id ![1, 0, 5, 4, 3, 2], by decide⟩ : Diagram 0 6) 1 :=
  act_pairing δ _ _ _ (by decide +kernel)

/-- The cup between the points 1 and 2 stands inside the string of the pairing (0 1). -/
theorem act_cup_pairing (δ : ℝ) : (temperleyLieb δ).act (cup false 1 1)
    (fun _ => Finsupp.single (⟨Sum.map id ![1, 0], by decide⟩ : Diagram 0 2) 1) =
      Finsupp.single (⟨Sum.map id ![3, 2, 1, 0], by decide⟩ : Diagram 0 4) 1 :=
  act_pairing δ _ _ _ (by decide +kernel)

/-- The last cup joins the points 7 and 0 and moves the point 0 to 2: it takes (0 1)(2 5)(3 4) to
(0 7)(1 4)(2 3)(5 6). -/
theorem act_lastCup_pairing (δ : ℝ) : (temperleyLieb δ).act (lastCup false 3)
    (fun _ => Finsupp.single (⟨Sum.map id ![1, 0, 5, 4, 3, 2], by decide⟩ : Diagram 0 6) 1) =
      Finsupp.single (⟨Sum.map id ![7, 4, 3, 2, 1, 6, 5, 0], by decide⟩ : Diagram 0 8) 1 :=
  act_pairing δ _ _ _ (by decide +kernel)

/-- The cap and the cup between the points 1 and 2 take (0 1)(2 3) to (0 3)(1 2). -/
theorem act_capCup_pairing (δ : ℝ) : (temperleyLieb δ).act (capCup false 1 1)
    (fun _ => Finsupp.single (⟨Sum.map id ![1, 0, 3, 2], by decide⟩ : Diagram 0 4) 1) =
      Finsupp.single (⟨Sum.map id ![3, 2, 1, 0], by decide⟩ : Diagram 0 4) 1 :=
  act_pairing δ _ _ _ (by decide +kernel)

/-- The last cap and cup, between the points 5 and 0, take (0 1)(2 5)(3 4) to (0 5)(1 2)(3 4). -/
theorem act_lastCapCup_pairing (δ : ℝ) : (temperleyLieb δ).act (lastCapCup false 2)
    (fun _ => Finsupp.single (⟨Sum.map id ![1, 0, 5, 4, 3, 2], by decide⟩ : Diagram 0 6) 1) =
      Finsupp.single (⟨Sum.map id ![5, 2, 1, 4, 3, 0], by decide⟩ : Diagram 0 6) 1 :=
  act_pairing δ _ _ _ (by decide +kernel)

/-- The rotation moves every point by two places: it takes (0 1)(2 5)(3 4) to (2 3)(4 1)(5 0). -/
theorem act_rotation_pairing (δ : ℝ) : (temperleyLieb δ).act (rotation false 2)
    (fun _ => Finsupp.single (⟨Sum.map id ![1, 0, 5, 4, 3, 2], by decide⟩ : Diagram 0 6) 1) =
      Finsupp.single (⟨Sum.map id ![5, 4, 3, 2, 1, 0], by decide⟩ : Diagram 0 6) 1 :=
  act_pairing δ _ _ _ (by decide +kernel)

/-- The rotation by two points of the annular Temperley–Lieb diagrams joins `i` to `i + 2`. -/
private theorem arc_rotation {n : ℕ} (i : Fin n) :
    ∃ q, (AnnularTL.Diagram.rotation n 2).arc (.inl (0, i)) =
      .inr (q, ⟨(i + 2) % n, Nat.mod_lt _ i.pos⟩) := by
  refine ⟨_, congrArg Sum.inr (Prod.ext rfl (Fin.ext ?_))⟩
  change (((0 : ℤ) * n + (i : ℕ) + 2) % n).toNat = (i + 2) % n
  rw [zero_mul, zero_add]
  exact Int.toNat_natCast ((i + 2) % n)

/-- The tangle turns every pairing of the points of its disc like the annular Temperley–Lieb diagram
of the same name: it joins the ends of two strings of this diagram that start at joined points. -/
theorem act_rotation_eq (δ : ℝ) (D D' : Diagram 0 (2 * (m + 1)))
    (h : ∀ i j i' j' q r, D.1 (.inr i) = .inr j →
      (AnnularTL.Diagram.rotation _ 2).arc (.inl (0, i)) = .inr (q, i') →
      (AnnularTL.Diagram.rotation _ 2).arc (.inl (0, j)) = .inr (r, j') →
      D'.1 (.inr i') = .inr j') :
    (temperleyLieb δ).act (rotation s m) (fun _ => Finsupp.single D 1) = Finsupp.single D' 1 := by
  refine (isRel_rotation δ D).ext (isRel_box D') fun _ B => ?_
  have key (i) : ∃ j, D.1 (.inr i) = .inr j ∧
      D'.1 (.inr ⟨(i + 2) % _, Nat.mod_lt _ i.pos⟩) = .inr ⟨(j + 2) % _, Nat.mod_lt _ i.pos⟩ := by
    rcases h' : D.1 (.inr i) with a | j
    · exact a.elim0
    · obtain ⟨q, hq⟩ := arc_rotation i
      obtain ⟨r, hr⟩ := arc_rotation j
      exact ⟨j, rfl, h i j _ _ q r h' hq hr⟩
  constructor
  · rintro hB (i | i)
    · exact i.elim0
    · obtain ⟨i, rfl⟩ : ∃ j : Fin (2 * (m + 1)), ⟨(j + 2) % _, Nat.mod_lt _ j.pos⟩ = i :=
        ⟨⟨(i + 2 * m) % _, Nat.mod_lt _ i.pos⟩, Fin.ext ((Nat.mod_add_mod _ _ _).trans
          ((Nat.add_mod_right i _).trans (Nat.mod_eq_of_lt i.2)))⟩
      obtain ⟨j, h₁, h₂⟩ := key i
      have := hB (.inr i)
      rw [h₁] at this
      rw [h₂]
      exact this
  · rintro hB (i | i)
    · exact i.elim0
    · obtain ⟨j, h₁, h₂⟩ := key i
      have := hB (.inr ⟨(i + 2) % _, Nat.mod_lt _ i.pos⟩)
      rw [h₂] at this
      rw [h₁]
      exact this

end Pairings

end Published2.AnnularTangle.Sanity
