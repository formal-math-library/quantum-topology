import Canon.Skein.QuantumTrace.Bonahon
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section

open Set unitInterval CombinatorialTriangulation
open scoped MatrixGroups Manifold UpperHalfPlane

namespace BonahonSanity

/-- The single ideal triangle `T₁`: `disjointTriangles Unit` realised on its own cut surface. -/
def T₁ : (disjointTriangles Unit).IdealRealization (disjointTriangles Unit).CutSurface where
  toFun := ContinuousMap.id _
  isQuotientMap := Topology.IsQuotientMap.id
  apply_eq_iff x y := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [show x = y from h]; exact .refl _
    · change x = y
      induction h with
      | rel a b hab => obtain ⟨f, g, i, j, t, hne, hs, -⟩ := hab; exact absurd hs hne
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem triangleEdge_apply (i : Fin 3) (t : I) (j : Fin 3) :
    (triangleEdge i t).1 j =
      (1 - (t : ℝ)) * (Pi.single i 1 : Fin 3 → ℝ) j + t * (Pi.single (i + 1) 1 : Fin 3 → ℝ) j := by
  simp [triangleEdge]

/-- The barycentre of the ideal triangle. -/
def bary : (disjointTriangles Unit).CutSurface :=
  ⟨(), ⟨fun _ => 1 / 3, by simp only [stdSimplex, Set.mem_ofPred_eq, Fin.sum_univ_three]; norm_num⟩,
    fun _ => by show (1 / 3 : ℝ) ≠ 1; norm_num⟩

/-- The midpoint `e₁(1/2) = (1/2, 1/2, 0)` of the side `0`. -/
def mid : (disjointTriangles Unit).CutSurface :=
  ⟨(), ⟨triangleEdge 0 ⟨1 / 2, by norm_num, by norm_num⟩, fun j => by
    rw [triangleEdge_apply]; fin_cases j <;> simp⟩⟩

theorem bary_notMem (e : (disjointTriangles Unit).Edge) : bary ∉ T₁.edge e := by
  rintro ⟨x, hx, i, t, -, h⟩
  have hx' : x = bary := hx
  subst hx'
  have := congrArg (fun p : stdSimplex ℝ (Fin 3) => p.1 (i + 2)) h
  simp only [triangleEdge_apply] at this
  fin_cases i <;> simp [bary] at this

theorem mid_mem : mid ∈ T₁.edge ((), 0) := ⟨mid, rfl, 0, _, rfl, rfl⟩

/-- A curve missing every edge has exactly one state (the empty one). -/
theorem curveState_const_bary : Nat.card (T₁.CurveState (ContinuousMap.const Circle bary)) = 1 := by
  have : IsEmpty {θ : Circle // ContinuousMap.const Circle bary θ ∈ ⋃ e, T₁.edge e} :=
    ⟨fun θ => by obtain ⟨e, he⟩ := mem_iUnion.1 θ.2; exact bary_notMem e he⟩
  exact Nat.card_unique

/-- A curve on an edge has two distinct states (all `+`, all `-`). -/
theorem curveState_const_mid :
    ∃ s₁ s₂ : T₁.CurveState (ContinuousMap.const Circle mid), s₁ ≠ s₂ :=
  ⟨fun _ => 1, fun _ => -1, fun h => by
    have := congrFun h ⟨1, mem_iUnion.2 ⟨((), 0), mid_mem⟩⟩
    exact absurd this (by decide)⟩

theorem normalCoordinates_mid : T₁.normalCoordinates {mid} ((), 0) = 1 := by
  show ({mid} ∩ T₁.edge ((), 0)).ncard = 1
  rw [inter_eq_left.2 (singleton_subset_iff.2 mid_mem), ncard_singleton]

theorem normalCoordinates_bary (e : (disjointTriangles Unit).Edge) :
    T₁.normalCoordinates {bary} e = 0 := by
  show ({bary} ∩ T₁.edge e).ncard = 0
  rw [singleton_inter_eq_empty.2 (bary_notMem e), ncard_empty]

/-- With no interior edge every side is a boundary side, positively oriented. -/
theorem liftedOrientation_disjoint (ε : ∀ e, (disjointTriangles Unit).IsInteriorEdge e →
      {q : (disjointTriangles Unit).Face × Fin 3 // (disjointTriangles Unit).side q.1 q.2 = e})
    (p : Unit × Fin 3) : liftedOrientation ε p = true := by
  have h : ¬ (disjointTriangles Unit).IsInteriorEdge ((disjointTriangles Unit).side p.1 p.2) := by
    intro h2
    have h1 : Nat.card {q : (disjointTriangles Unit).Face × Fin 3 //
        (disjointTriangles Unit).side q.1 q.2 = (disjointTriangles Unit).side p.1 p.2} = 1 :=
      Nat.card_eq_one_iff_exists.2 ⟨⟨p, rfl⟩, fun q => Subtype.ext q.2⟩
    exact absurd (h1.symm.trans h2) (by decide)
  unfold liftedOrientation; rw [dif_neg h]

/-- The side of an interior edge not chosen by `ε` runs against its parametrisation. -/
theorem liftedOrientation_of_ne {Δ : CombinatorialTriangulation}
    (ε : ∀ e, Δ.IsInteriorEdge e → {q : Δ.Face × Fin 3 // Δ.side q.1 q.2 = e})
    (p : Δ.Face × Fin 3) (h : Δ.IsInteriorEdge (Δ.side p.1 p.2)) (hp : p ≠ (ε _ h).1) :
    liftedOrientation ε p = false := by
  unfold liftedOrientation; rw [dif_pos h]; simpa using hp

/-- At an end over an interior edge the lifted state is the value chosen there. -/
theorem liftedState_of_mem {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]
    (T : Δ.IdealRealization X) (D : Set X) (s : ↥(D \ T.interiorEdges) → ℤˣ)
    (r : ↥(D ∩ T.interiorEdges) → ℤˣ) (x : Δ.CutSurface) (hx : T.toFun x ∈ D)
    (h : T.toFun x ∈ T.interiorEdges) : T.liftedState D s r x hx = r ⟨_, hx, h⟩ := by
  unfold IdealRealization.liftedState; rw [dif_pos h]

/-- At an end of the diagram itself the lifted state is the state of the diagram. -/
theorem liftedState_of_notMem {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]
    (T : Δ.IdealRealization X) (D : Set X) (s : ↥(D \ T.interiorEdges) → ℤˣ)
    (r : ↥(D ∩ T.interiorEdges) → ℤˣ) (x : Δ.CutSurface) (hx : T.toFun x ∈ D)
    (h : T.toFun x ∉ T.interiorEdges) : T.liftedState D s r x hx = s ⟨_, hx, h⟩ := by
  unfold IdealRealization.liftedState; rw [dif_neg h]

/-- On a boundary side the `o`-order is the order of the parameter. -/
theorem liftedOrderLT_disjoint (ε : ∀ e, (disjointTriangles Unit).IsInteriorEdge e →
      {q : (disjointTriangles Unit).Face × Fin 3 // (disjointTriangles Unit).side q.1 q.2 = e})
    (p : Unit × Fin 3) (s t : I) : liftedOrderLT ε p s t ↔ s < t := by
  unfold liftedOrderLT; rw [liftedOrientation_disjoint]; rfl

/-- `T₁` has no interior edges, so a stated diagram on it is its own lift, with signs of both
kinds. -/
theorem liftedState_T₁ (D : Set (disjointTriangles Unit).CutSurface)
    (s : (disjointTriangles Unit).CutSurface → ℤˣ) (r : ↥(D ∩ T₁.interiorEdges) → ℤˣ)
    (x : (disjointTriangles Unit).CutSurface) (hx : T₁.toFun x ∈ D) :
    T₁.liftedState D (fun y => s y.1) r x hx = s x := by
  have h : T₁.toFun x ∉ T₁.interiorEdges := by
    simp only [IdealRealization.interiorEdges, mem_iUnion, not_exists]
    intro e he _
    have h1 : Nat.card {q : (disjointTriangles Unit).Face × Fin 3 //
        (disjointTriangles Unit).side q.1 q.2 = e} = 1 :=
      Nat.card_eq_one_iff_exists.2 ⟨⟨e, rfl⟩, fun q => Subtype.ext q.2⟩
    exact absurd (h1.symm.trans he) (by decide)
  unfold IdealRealization.liftedState; rw [dif_neg h]; rfl

/-- On the side of an interior edge not chosen by `ε` the `o`-order reverses the parameter. -/
theorem liftedOrderLT_of_ne {Δ : CombinatorialTriangulation}
    (ε : ∀ e, Δ.IsInteriorEdge e → {q : Δ.Face × Fin 3 // Δ.side q.1 q.2 = e})
    (p : Δ.Face × Fin 3) (h : Δ.IsInteriorEdge (Δ.side p.1 p.2)) (hp : p ≠ (ε _ h).1)
    (s t : I) : liftedOrderLT ε p s t ↔ t < s := by
  unfold liftedOrderLT; rw [liftedOrientation_of_ne ε p h hp]; rfl

theorem statesCompatible_restrict {Δ : CombinatorialTriangulation} {X : Type*}
    [TopologicalSpace X] (R : Δ.SplitRealization X) (K bK : Set (X × I)) (g : X × I → ℤˣ) :
    R.StatesCompatible K bK (fun _ x => g x.1) := fun _ _ _ _ _ => rfl

theorem not_statesCompatible {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]
    (R : Δ.SplitRealization X) (K bK : Set (X × I)) (s : ∀ c, R.pieceBoundary K bK c → ℤˣ)
    (c d : Unit ⊕ Δ.Face ⊕ Δ.Edge) (x : X × I) (hc : x ∈ R.pieceBoundary K bK c)
    (hd : x ∈ R.pieceBoundary K bK d) (hne : s c ⟨x, hc⟩ ≠ s d ⟨x, hd⟩) :
    ¬ R.StatesCompatible K bK s := fun h => hne (h c d x hc hd)

/-- The empty link has no boundary points on any piece: every family is compatible. -/
theorem statesCompatible_empty {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]
    (R : Δ.SplitRealization X) (s : ∀ c, R.pieceBoundary ∅ ∅ c → ℤˣ) :
    R.StatesCompatible ∅ ∅ s := by
  intro c d x hc _
  rcases c with _ | _ | _ <;> simp [SplitRealization.pieceBoundary] at hc

/-- A point of a side `i` of `T_f` (`0 < t < 1`) of `K` lies on the boundary of the triangle piece
of `f` and of the bigon piece of its edge `Δ.side f i`: two pieces share a point. -/
theorem mem_pieceBoundary_triangle_inter_bigon {Δ : CombinatorialTriangulation} {X : Type*}
    [TopologicalSpace X] (R : Δ.SplitRealization X) (K bK : Set (X × I)) (f : Δ.Face)
    (i : Fin 3) (t : I) (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1) (h : I)
    (p : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) (hp : p.1 = triangleEdge i t)
    (hK : (R.toFun (.inl ⟨f, p⟩), h) ∈ K) :
    (R.toFun (.inl ⟨f, p⟩), h) ∈ R.pieceBoundary K bK (.inr (.inl f)) ∩
      R.pieceBoundary K bK (.inr (.inr (Δ.side f i))) := by
  refine ⟨⟨hK, p, i, t, hp, rfl⟩, hK, ?_⟩
  have hs : 0 < ((σ t : I) : ℝ) ∧ ((σ t : I) : ℝ) < 1 := by
    simp only [coe_symm_eq]; constructor <;> linarith [ht.1, ht.2]
  have key : ∀ k : Fin 2, Real.sin (Real.pi * (((σ t : I) : ℝ) + (k : ℕ))) ≠ 0 := by
    have hsin : 0 < Real.sin (Real.pi * ((σ t : I) : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hs.1])
        (by nlinarith [Real.pi_pos, hs.2])
    intro k
    fin_cases k
    · simpa using hsin.ne'
    · simpa [mul_add, Real.sin_add_pi] using hsin.ne'
  set k := R.slot f i
  have hq : bigonSideArc k (σ t) ∈ Surface.idealBigon 1 (-1) := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, bigonSideArc, Complex.norm_exp_ofReal_mul_I]
    · have him : (bigonSideArc k (σ t)).im ≠ 0 := by
        rw [bigonSideArc, Complex.exp_ofReal_mul_I_im]; exact key k
      rintro (h1 | h1) <;> rw [h1] at him <;> simp at him
  refine ⟨⟨_, hq⟩, k, σ t, rfl, ?_⟩
  exact ((R.apply_eq_iff _ _).2 (.rel _ _ ⟨f, i, t, p, ⟨_, hq⟩, rfl, hp, rfl, rfl⟩)).symm

/-- Whenever `K` meets the interior of a side, some family of states is not compatible. -/
theorem exists_not_statesCompatible {Δ : CombinatorialTriangulation} {X : Type*}
    [TopologicalSpace X] (R : Δ.SplitRealization X) (K bK : Set (X × I)) (f : Δ.Face)
    (i : Fin 3) (t : I) (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1) (h : I)
    (p : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) (hp : p.1 = triangleEdge i t)
    (hK : (R.toFun (.inl ⟨f, p⟩), h) ∈ K) :
    ∃ s : ∀ c, R.pieceBoundary K bK c → ℤˣ, ¬ R.StatesCompatible K bK s := by
  classical
  obtain ⟨h₁, h₂⟩ := mem_pieceBoundary_triangle_inter_bigon R K bK f i t ht h p hp hK
  refine ⟨fun c _ => if c = .inr (.inl f) then 1 else -1, fun hc => ?_⟩
  have := hc _ _ _ h₁ h₂
  simp at this

/-- The arc `α` (`k = (1, 0, 0)`) misses the side `a` ... -/
theorem thetaDiagram_inter_side_zero : thetaDiagram ![1, 0, 0] ∩ idealTriangleSide 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨⟨_, i, m, hm⟩, _, h0⟩ => ?_
  have hpos : (0 : ℝ) < x.1 (i + 2) := by rw [hm]; positivity
  have hi : i = 0 := by
    by_contra hne
    have : ![1, 0, 0] i = 0 := by fin_cases i <;> simp_all
    exact absurd m.2 (by omega)
  subst hi
  linarith

/-- ... and meets the side `b`. -/
theorem thetaDiagram_inter_side_one : (thetaDiagram ![1, 0, 0] ∩ idealTriangleSide 1).Nonempty := by
  have hx : ![(0 : ℝ), 1 / 4, 3 / 4] ∈ stdSimplex ℝ (Fin 3) := by
    simp only [stdSimplex, Set.mem_ofPred_eq, Fin.sum_univ_three]
    exact ⟨fun x => by fin_cases x <;> norm_num, by show (0 : ℝ) + 1 / 4 + 3 / 4 = 1; norm_num⟩
  have ht : (⟨_, hx⟩ : stdSimplex ℝ (Fin 3)) ∈ idealTriangle := fun j => by
    fin_cases j <;> norm_num
  exact ⟨⟨_, hx⟩, ⟨ht, 0, ⟨0, by simp⟩, by simp; norm_num⟩, ht, by simp⟩

theorem thetaBoundary_subset (k : Fin 3 → ℕ) : thetaBoundary k ⊆ ⋃ i, idealTriangleSide i :=
  inter_subset_right

theorem thetaMonomial_one_one_zero {A : Type*} [Monoid A] (g : Fin 3 → A) :
    thetaMonomial g ![1, 1, 0] = g 0 * g 1 := by
  simp [thetaMonomial]

theorem det_crossingMatrix (i j : Fin 3) (t : ℤ) : (crossingMatrix i j t).det = 1 := by
  rcases Int.units_eq_one_or t.negOnePow with h | h <;>
    unfold crossingMatrix <;> split_ifs <;> simp [h, Matrix.det_fin_two_of]

theorem crossingMatrix_left_zero : crossingMatrix 0 2 0 = !![1, 1; 0, 1] := by
  rw [crossingMatrix, if_pos (by decide)]
  simp [Int.negOnePow_zero]

theorem crossingMatrix_one (i j : Fin 3) : crossingMatrix i j 1 = -crossingMatrix i j 0 := by
  unfold crossingMatrix
  split_ifs <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [Int.negOnePow_one, Int.negOnePow_zero]

/-- For every `Δ` and every choice `ε`, each edge is carried by exactly one side of `∂S̃` on which
`o` runs along the parametrisation: the side chosen by `ε` for an interior edge, the one side of a
boundary edge.
Catalogue: qt-con-lifted-orientation-o-of-the-boundary-of-the-split-surface. -/
theorem card_liftedOrientation_true {Δ : CombinatorialTriangulation}
    (ε : ∀ e, Δ.IsInteriorEdge e → {q : Δ.Face × Fin 3 // Δ.side q.1 q.2 = e}) (e : Δ.Edge) :
    Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e ∧ liftedOrientation ε p = true} = 1 := by
  classical
  have hpos : ∀ (e : Δ.Edge) (h : Δ.IsInteriorEdge e) (p : Δ.Face × Fin 3),
      Δ.side p.1 p.2 = e → p = (ε e h).1 → liftedOrientation ε p = true := by
    intro e h p hpe hp
    subst hpe
    unfold liftedOrientation
    rw [dif_pos h]
    simpa using hp
  have hch : ∀ (e : Δ.Edge) (h : Δ.IsInteriorEdge e) (p : Δ.Face × Fin 3),
      Δ.side p.1 p.2 = e → liftedOrientation ε p = true → p = (ε e h).1 := by
    intro e h p hpe hp
    subst hpe
    unfold liftedOrientation at hp
    rw [dif_pos h] at hp
    simpa using hp
  by_cases h : Δ.IsInteriorEdge e
  · refine Nat.card_eq_one_iff_exists.2
      ⟨⟨(ε e h).1, (ε e h).2, hpos e h _ (ε e h).2 rfl⟩, fun q => Subtype.ext ?_⟩
    exact hch e h q.1 q.2.1 q.2.2
  · have hc := Δ.card_side e
    have h1 : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      exact hc.resolve_right h
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)).trans h1
    constructor
    · exact fun hp => hp.1
    · intro hp
      refine ⟨hp, ?_⟩
      have h' : ¬ Δ.IsInteriorEdge (Δ.side p.1 p.2) := by rw [hp]; exact h
      unfold liftedOrientation
      rw [dif_neg h']

/-- For every `Δ` and every choice `ε`, the sides of `∂S̃` on which `o` runs against the
parametrisation are exactly as many as the interior edges of `Δ`: one for each interior edge, the
side that `ε` does not choose; none on a boundary edge.
Catalogue: qt-con-lifted-orientation-o-of-the-boundary-of-the-split-surface. -/
theorem card_liftedOrientation_false {Δ : CombinatorialTriangulation}
    (ε : ∀ e, Δ.IsInteriorEdge e → {q : Δ.Face × Fin 3 // Δ.side q.1 q.2 = e}) :
    Nat.card {p : Δ.Face × Fin 3 // liftedOrientation ε p = false} =
      Nat.card {e : Δ.Edge // Δ.IsInteriorEdge e} := by
  classical
  have hint : ∀ p : Δ.Face × Fin 3, liftedOrientation ε p = false →
      Δ.IsInteriorEdge (Δ.side p.1 p.2) := by
    intro p hp
    by_contra h
    unfold liftedOrientation at hp
    rw [dif_neg h] at hp
    exact absurd hp (by decide)
  have hne : ∀ (e : Δ.Edge) (h : Δ.IsInteriorEdge e) (p : Δ.Face × Fin 3),
      Δ.side p.1 p.2 = e → liftedOrientation ε p = false → p ≠ (ε e h).1 := by
    intro e h p hpe hp
    subst hpe
    unfold liftedOrientation at hp
    rw [dif_pos h] at hp
    simpa using hp
  have hneg : ∀ (e : Δ.Edge) (h : Δ.IsInteriorEdge e) (p : Δ.Face × Fin 3),
      Δ.side p.1 p.2 = e → p ≠ (ε e h).1 → liftedOrientation ε p = false := by
    intro e h p hpe hp
    subst hpe
    unfold liftedOrientation
    rw [dif_pos h]
    simpa using hp
  have two : ∀ {α : Type} [Fintype α], Nat.card α = 2 →
      ∀ a b c : α, a ≠ c → b ≠ c → a = b := by
    intro α _ h2 a b c hac hbc
    by_contra hab
    have h3 : ({a, b, c} : Finset α).card = 3 :=
      Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
    have := Finset.card_le_univ ({a, b, c} : Finset α)
    rw [h3, ← Nat.card_eq_fintype_card, h2] at this
    omega
  refine Nat.card_eq_of_bijective
    (fun p => ⟨Δ.side p.1.1 p.1.2, hint p.1 p.2⟩) ⟨fun p q hpq => ?_, fun e => ?_⟩
  · obtain ⟨p, hp⟩ := p
    obtain ⟨q, hq⟩ := q
    have he : Δ.side p.1 p.2 = Δ.side q.1 q.2 := congrArg Subtype.val hpq
    have hq0 := hint q hq
    have := two (α := {r : Δ.Face × Fin 3 // Δ.side r.1 r.2 = Δ.side q.1 q.2}) hq0
      ⟨p, he⟩ ⟨q, rfl⟩ (ε _ hq0)
      (fun H => hne _ hq0 p he hp (congrArg Subtype.val H))
      (fun H => hne _ hq0 q rfl hq (congrArg Subtype.val H))
    have hpq' : p = q := congrArg Subtype.val this
    exact Subtype.ext hpq'
  · obtain ⟨e, h⟩ := e
    obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.1 (show Nat.card
      {r : Δ.Face × Fin 3 // Δ.side r.1 r.2 = e} = 2 from h)
    by_cases hx : x = ε e h
    · have hy : y.1 ≠ (ε e h).1 := fun H => hxy (hx.trans (Subtype.ext H).symm)
      exact ⟨⟨y.1, hneg e h y.1 y.2 hy⟩, Subtype.ext y.2⟩
    · have hx' : x.1 ≠ (ε e h).1 := fun H => hx (Subtype.ext H)
      exact ⟨⟨x.1, hneg e h x.1 x.2 hx'⟩, Subtype.ext x.2⟩

end BonahonSanity
