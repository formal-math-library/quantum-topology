import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing.FramingFreeEmbedding

noncomputable section
open JacobiDiagram (HalfEdge)

namespace JacobiDiagram
variable {X : TangleSkeleton} {Y : Type*}

/-- `D` is a diagram of chords each of which has both feet on one component: every half-edge of
`D` is a foot, paired with a foot of the same component. On one strand these are exactly the chord
diagrams.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def IsSelfChordDiagram (D : JacobiDiagram X Y) : Prop :=
  ∀ e ∈ D.ends, ∃ j t t', e = .foot j t ∧ D.pair e = .foot j t'

open Classical in
/-- The number of feet of `D` on the component `j` (twice the number of chords on `j` when `D`
is a diagram of such chords).

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def feetOn (D : JacobiDiagram X Y) (j : Fin X.circles ⊕ Fin X.arcs) : ℕ :=
  (D.ends.filter fun e => ∃ t, e = .foot j t).card

open Classical in
/-- The chord weight of a diagram: `∏_j (−θ_j)^{(chords on j)}` if every half-edge of `D` lies on
a chord with both feet on one component, `0` otherwise (in particular `0` if `D` has a trivalent
vertex or a leg). On one strand this is `(−θ)^{deg D}` on chord diagrams and `0` on diagrams with
trivalent vertices, the first factor of `φ` in the source's Exercise 3.16; `θ_j` is the formal
variable `MvPolynomial.X j`, not yet a diagram.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def selfChordWeight (R : Type*) [CommRing R] (D : JacobiDiagram X Y) :
    MvPolynomial (Fin X.circles ⊕ Fin X.arcs) R :=
  if D.IsSelfChordDiagram then ∏ j, (-MvPolynomial.X j) ^ (D.feetOn j / 2) else 0

/-- The chord weight extended linearly to the free module on diagrams.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def linearSelfChordWeight (R : Type*) [CommRing R] :
    (JacobiDiagram X Y →₀ R) →ₗ[R] MvPolynomial (Fin X.circles ⊕ Fin X.arcs) R :=
  Finsupp.linearCombination R (selfChordWeight R)

/-- A diagram with a trivalent vertex is not a diagram of chords.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem not_isSelfChordDiagram_of_inner_mem {D : JacobiDiagram X Y} {v : ℕ} {k : Fin 3}
    (h : HalfEdge.inner v k ∈ D.ends) : ¬ D.IsSelfChordDiagram := fun hD => by
  obtain ⟨j, t, t', he, -⟩ := hD _ h
  cases he

/-- The chord weight vanishes on a diagram with a trivalent vertex.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem selfChordWeight_of_inner_mem (R : Type*) [CommRing R] {D : JacobiDiagram X Y} {v : ℕ}
    {k : Fin 3} (h : HalfEdge.inner v k ∈ D.ends) : selfChordWeight R D = 0 :=
  if_neg (not_isSelfChordDiagram_of_inner_mem h)

/-- A renaming carries the half-edges of `D` to those of `D'`.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem mem_ends_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (e : HalfEdge X Y) : σ e ∈ D'.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]

/-- The inverse of a renaming is a renaming back.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isRelabel_symm {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') : IsRelabel σ.symm D' D := fun e => by
  have := h (σ.symm e)
  rw [Equiv.apply_symm_apply] at this
  rw [this, Equiv.symm_apply_apply]

/-- A renaming that keeps every foot on its component (and makes no other half-edge a foot)
carries diagrams of chords to diagrams of chords.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isSelfChordDiagram_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)}
    {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D')
    (hσ : ∀ e j, (∃ t, σ e = .foot j t) ↔ ∃ t, e = .foot j t) (hD : D.IsSelfChordDiagram) :
    D'.IsSelfChordDiagram := by
  intro e' he'
  have hm : σ.symm e' ∈ D.ends := (mem_ends_of_isRelabel h _).1 (by rwa [Equiv.apply_symm_apply])
  obtain ⟨j, t, t', he, hp⟩ := hD (σ.symm e') hm
  obtain ⟨s, hs⟩ := (hσ (σ.symm e') j).2 ⟨t, he⟩
  obtain ⟨s', hs'⟩ := (hσ (D.pair (σ.symm e')) j).2 ⟨t', hp⟩
  rw [Equiv.apply_symm_apply] at hs
  refine ⟨j, s, s', hs, ?_⟩
  have := h (σ.symm e')
  rw [Equiv.apply_symm_apply] at this
  rw [this, hs']

open Classical in
/-- A renaming that keeps every foot on its component keeps the number of feet on each component.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem feetOn_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (hσ : ∀ e j, (∃ t, σ e = .foot j t) ↔ ∃ t, e = .foot j t)
    (j : Fin X.circles ⊕ Fin X.arcs) : D'.feetOn j = D.feetOn j := by
  unfold feetOn
  refine Finset.card_bij' (fun e _ => σ.symm e) (fun e _ => σ e) (fun e he => ?_)
    (fun e he => ?_) (fun e _ => Equiv.apply_symm_apply σ e) (fun e _ => Equiv.symm_apply_apply σ e)
  · rw [Finset.mem_filter] at he ⊢
    refine ⟨(mem_ends_of_isRelabel h _).1 (by rw [Equiv.apply_symm_apply]; exact he.1), ?_⟩
    have := hσ (σ.symm e) j
    rw [Equiv.apply_symm_apply] at this
    exact this.1 he.2
  · rw [Finset.mem_filter] at he ⊢
    exact ⟨(mem_ends_of_isRelabel h _).2 he.1, (hσ e j).2 he.2⟩

/-- A renaming that keeps every foot on its component keeps the chord weight.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem selfChordWeight_of_isRelabel (R : Type*) [CommRing R] {σ : Equiv.Perm (HalfEdge X Y)}
    {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D')
    (hσ : ∀ e j, (∃ t, σ e = .foot j t) ↔ ∃ t, e = .foot j t) :
    selfChordWeight R D' = selfChordWeight R D := by
  have hσ' : ∀ e j, (∃ t, σ.symm e = .foot j t) ↔ ∃ t, e = .foot j t := fun e j => by
    have := hσ (σ.symm e) j
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  unfold selfChordWeight
  by_cases hD : D.IsSelfChordDiagram
  · rw [if_pos (isSelfChordDiagram_of_isRelabel h hσ hD), if_pos hD]
    exact Finset.prod_congr rfl fun j _ => by rw [feetOn_of_isRelabel h hσ]
  · rw [if_neg hD,
      if_neg fun hD' => hD (isSelfChordDiagram_of_isRelabel (isRelabel_symm h) hσ' hD')]

open Classical in
/-- The chord weight kills every relator: renaming, AS, IHX and STU.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem linearSelfChordWeight_relator (R : Type*) [CommRing R] {r : JacobiDiagram X Y →₀ R}
    (hr : Relator R true r) : linearSelfChordWeight R r = 0 := by
  have w1 : ∀ D : JacobiDiagram X Y,
      linearSelfChordWeight R (.single D 1) = selfChordWeight R D := fun D => by
    simp [linearSelfChordWeight]
  have inner_mem : ∀ {D : JacobiDiagram X Y} {a b : HalfEdge X Y}, D.pair a = b → a ≠ b →
      a ∈ D.ends := fun {D a b} hp hne => by
    by_contra hn
    exact hne (((D.pair_eq_self a).2 hn).symm.trans hp)
  rcases hr with ⟨⟨σ, hσ, hin, hleg, φ, hfoot, -, -⟩⟩ | ⟨-, ⟨v, hv, hr⟩⟩ |
    ⟨-, ⟨u, w, huw, hp, h12, h23⟩⟩ | ⟨⟨v, j, t, t', htt, hS0, -, hTU, -⟩⟩
  · have hf : ∀ e j, (∃ t, σ e = .foot j t) ↔ ∃ t, e = .foot j t := by
      intro e j
      cases e with
      | inner v k =>
        obtain ⟨w, r, hw⟩ := hin v
        simp [hw]
      | leg y n =>
        obtain ⟨m, hm⟩ := hleg y n
        simp [hm]
      | foot j' s => simp [hfoot]
    rw [map_sub, w1, w1, selfChordWeight_of_isRelabel R hσ hf, sub_self]
  · have hv' := (mem_ends_of_isRelabel hr (HalfEdge.inner v 0)).2 hv
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at hv'
    rw [map_add, w1, w1, selfChordWeight_of_inner_mem R hv, selfChordWeight_of_inner_mem R hv',
      add_zero]
  · have h1 := inner_mem hp (by simpa using huw)
    have hfix : (Equiv.swap (HalfEdge.inner u 1 : HalfEdge X Y) (HalfEdge.inner u 2) *
        Equiv.swap (HalfEdge.inner u 2 : HalfEdge X Y) (HalfEdge.inner w 1))
          (HalfEdge.inner u 0) = HalfEdge.inner u 0 := by
      have h0 : Equiv.swap (HalfEdge.inner u 2 : HalfEdge X Y) (HalfEdge.inner w 1)
          (HalfEdge.inner u 0) = HalfEdge.inner u 0 :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
      rw [Equiv.Perm.mul_apply, h0, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    have h2 := (mem_ends_of_isRelabel h12 (HalfEdge.inner u 0)).2 h1
    rw [hfix] at h2
    have h3 := (mem_ends_of_isRelabel h23 (HalfEdge.inner u 0)).2 h2
    rw [hfix] at h3
    rw [map_add, map_add, w1, w1, w1, selfChordWeight_of_inner_mem R h1,
      selfChordWeight_of_inner_mem R h2, selfChordWeight_of_inner_mem R h3, add_zero, add_zero]
  · have hS := inner_mem hS0 (by simp)
    have hf : ∀ e i, (∃ s, Equiv.swap (HalfEdge.foot j t : HalfEdge X Y) (.foot j t') e =
        .foot i s) ↔ ∃ s, e = .foot i s := by
      intro e i
      by_cases h1 : e = .foot j t
      · subst h1
        simp
      · by_cases h2 : e = .foot j t'
        · subst h2
          simp
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [map_add, map_sub, w1, w1, w1, selfChordWeight_of_inner_mem R hS,
      selfChordWeight_of_isRelabel R hTU hf, zero_sub, neg_add_cancel]

/-- A restriction to all the half-edges of `D` is `D`.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem restrict_eq_self_of_eq_ends (D : JacobiDiagram X Y) (S : Finset (HalfEdge X Y))
    (h : D.IsUnionOfComponents S) (hS : S = D.ends) : D.restrict S h = D := by
  subst hS
  ext e
  · rfl
  · simp only [restrict]
    split_ifs with he
    · rfl
    · exact ((D.pair_eq_self e).2 he).symm

/-- The part of `D` on no half-edge has chord weight `1`.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem selfChordWeight_restrict_empty (R : Type*) [CommRing R] (D : JacobiDiagram X Y)
    (h : D.IsUnionOfComponents ∅) : selfChordWeight R (D.restrict ∅ h) = 1 := by
  unfold selfChordWeight
  rw [if_pos (show (D.restrict ∅ h).IsSelfChordDiagram from
    fun e he => absurd he (Finset.notMem_empty e))]
  exact Finset.prod_eq_one fun j _ => by simp [feetOn, restrict]

open Classical in
/-- A nonempty part of `D` has chord weight without constant term: it is `0`, or it has a chord,
whose `−θ_j` divides the weight.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem aeval_zero_selfChordWeight_restrict (R : Type*) [CommRing R] (D : JacobiDiagram X Y)
    (S : Finset (HalfEdge X Y)) (h : D.IsUnionOfComponents S) (hS : S ≠ ∅) :
    MvPolynomial.aeval (fun _ => (0 : R)) (selfChordWeight R (D.restrict S h)) = 0 := by
  unfold selfChordWeight
  split_ifs with hD
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hS
    obtain ⟨j, t, t', rfl, hp⟩ := hD _ he
    have hne : t ≠ t' := by
      rintro rfl
      exact ((D.restrict S h).pair_eq_self _).1 hp he
    have hp' : D.pair (.foot j t) = .foot j t' := by simpa [restrict, he] using hp
    have hm : HalfEdge.foot j t' ∈ S := hp' ▸ h.2.1 _ he
    have h2 : 2 ≤ (D.restrict S h).feetOn j := by
      unfold feetOn
      calc 2 = ({.foot j t, .foot j t'} : Finset (HalfEdge X Y)).card :=
            (Finset.card_pair (by simpa using hne)).symm
        _ ≤ _ := Finset.card_le_card fun e he' => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at he'
            rcases he' with rfl | rfl
            · exact Finset.mem_filter.2 ⟨he, _, rfl⟩
            · exact Finset.mem_filter.2 ⟨hm, _, rfl⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [map_pow, map_neg, MvPolynomial.aeval_X, neg_zero,
      zero_pow (Nat.div_pos h2 two_pos).ne']
  · exact map_zero _

end JacobiDiagram

namespace JacobiDiagram.ThetaInsertion
variable {X : TangleSkeleton} {Y : Type*}

/-- The renaming moving every foot of the interval `a` two places up (room for `θ_a` below).

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def shift (a : Fin X.arcs) : HalfEdge X Y → HalfEdge X Y
  | .inner v k => .inner v k
  | .leg y n => .leg y n
  | .foot j t => if j = .inr a then .foot j (t + 2) else .foot j t

/-- The left inverse of `shift` (the two lowest places of `a` go to the lowest).

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def unshift (a : Fin X.arcs) : HalfEdge X Y → HalfEdge X Y
  | .inner v k => .inner v k
  | .leg y n => .leg y n
  | .foot j t => if j = .inr a then .foot j (t - 2) else .foot j t

/-- `unshift` undoes `shift`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem unshift_shift (a : Fin X.arcs) (e : HalfEdge X Y) : unshift a (shift a e) = e := by
  cases e with
  | inner v k => rfl
  | leg y n => rfl
  | foot j t => by_cases h : j = .inr a <;> simp [shift, unshift, h]

/-- `shift` is injective.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem shift_injective (a : Fin X.arcs) : Function.Injective (shift (Y := Y) a) :=
  Function.LeftInverse.injective (unshift_shift a)

/-- `shift` never reaches the two lowest places of `a`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem shift_ne (a : Fin X.arcs) (e : HalfEdge X Y) (s : ℕ) (hs : s < 2) :
    shift a e ≠ .foot (.inr a) s := by
  cases e with
  | inner v k => simp [shift]
  | leg y n => simp [shift]
  | foot j t =>
    by_cases h : j = .inr a
    · simp only [shift, h, if_true, ne_eq, HalfEdge.foot.injEq, true_and]
      omega
    · intro h'
      simp only [shift, h, if_false] at h'
      exact h (HalfEdge.foot.inj h').1

/-- Away from the two lowest places of `a`, `shift` undoes `unshift`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem shift_unshift (a : Fin X.arcs) (e : HalfEdge X Y) (h0 : e ≠ .foot (.inr a) 0)
    (h1 : e ≠ .foot (.inr a) 1) : shift a (unshift a e) = e := by
  cases e with
  | inner v k => rfl
  | leg y n => rfl
  | foot j t =>
    by_cases h : j = .inr a
    · subst h
      have : 2 ≤ t := by
        by_contra ht
        interval_cases t
        · exact h0 rfl
        · exact h1 rfl
      simp only [unshift, shift, if_true, HalfEdge.foot.injEq, true_and]
      omega
    · simp [shift, unshift, h]

open Classical in
/-- `θ_a · D` on a diagram: the isolated chord on the places `0, 1` of the interval `a`, below
the feet of `D` on `a`, which move two places up (the product `Θ · D_J` of the source, `Θ` at the
start of `a`).

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def insertTheta (a : Fin X.arcs) (D : JacobiDiagram X Y) : JacobiDiagram X Y where
  ends := insert (.foot (.inr a) 0) (insert (.foot (.inr a) 1)
    (D.ends.map ⟨shift a, shift_injective a⟩))
  pair e := if e = .foot (.inr a) 0 then .foot (.inr a) 1 else
    if e = .foot (.inr a) 1 then .foot (.inr a) 0 else shift a (D.pair (unshift a e))
  pair_pair e := by
    by_cases h0 : e = .foot (.inr a) 0
    · subst h0
      simp
    · by_cases h1 : e = .foot (.inr a) 1
      · subst h1
        simp
      · rw [if_neg h0, if_neg h1, if_neg (shift_ne a _ 0 (by omega)),
          if_neg (shift_ne a _ 1 (by omega)), unshift_shift, D.pair_pair, shift_unshift a e h0 h1]
  pair_eq_self e := by
    by_cases h0 : e = .foot (.inr a) 0
    · subst h0
      simp
    · by_cases h1 : e = .foot (.inr a) 1
      · subst h1
        simp
      · rw [if_neg h0, if_neg h1]
        have he : e = shift a (unshift a e) := (shift_unshift a e h0 h1).symm
        simp only [Finset.mem_insert, h0, h1, false_or, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hp ⟨e₀, he₀, hs⟩
          rw [← hs, unshift_shift] at hp
          exact (D.pair_eq_self e₀).1 (shift_injective a hp) he₀
        · intro hn
          have hu : unshift a e ∉ D.ends := fun hu => hn ⟨_, hu, he.symm⟩
          rw [(D.pair_eq_self _).2 hu]
          exact he.symm
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_map,
      Function.Embedding.coeFn_mk] at h ⊢
    obtain ⟨e₀, he₀, hs⟩ := h
    have : e₀ = .inner v k := by rw [← unshift_shift a e₀, hs]; rfl
    subst this
    exact ⟨_, D.inner_mem v k k' he₀, rfl⟩

/-- The inserted chord is isolated: its feet are the places `0 < 1` of `a`, with none between.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem insertTheta_hasIsolatedChord (a : Fin X.arcs) (D : JacobiDiagram X Y) :
    (insertTheta a D).HasIsolatedChord :=
  ⟨.inr a, 0, 1, Nat.zero_lt_one, if_pos rfl, Or.inl fun s h0 h1 => by omega⟩

/-- The partner of a moved half-edge is the moved partner.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem insertTheta_pair_shift (a : Fin X.arcs) (D : JacobiDiagram X Y) (u : HalfEdge X Y) :
    (insertTheta a D).pair (shift a u) = shift a (D.pair u) := by
  simp only [insertTheta, if_neg (shift_ne a u 0 (by omega)), if_neg (shift_ne a u 1 (by omega)),
    unshift_shift]

/-- A moved half-edge lies in `θ_a · D` exactly when it lay in `D`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem shift_mem_insertTheta (a : Fin X.arcs) (D : JacobiDiagram X Y) (u : HalfEdge X Y) :
    shift a u ∈ (insertTheta a D).ends ↔ u ∈ D.ends := by
  simp only [insertTheta, Finset.mem_insert, shift_ne a u 0 (by omega),
    shift_ne a u 1 (by omega), false_or, Finset.mem_map, Function.Embedding.coeFn_mk,
    (shift_injective a).eq_iff, exists_eq_right]

open Classical in
/-- `shift` carries a swap to the swap of the moved half-edges.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem shift_swap (a : Fin X.arcs) (x y e : HalfEdge X Y) :
    shift a (Equiv.swap x y e) = Equiv.swap (shift a x) (shift a y) (shift a e) := by
  simp only [Equiv.swap_apply_def, (shift_injective a).eq_iff]
  split_ifs <;> rfl

/-- A renaming of `D` that moves along with `shift` and fixes the new chord is a renaming of
`θ_a · D`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isRelabel_insertTheta (a : Fin X.arcs) {σ τ : Equiv.Perm (HalfEdge X Y)}
    {D D' : JacobiDiagram X Y} (h : JacobiDiagram.IsRelabel σ D D')
    (h0 : τ (.foot (.inr a) 0) = .foot (.inr a) 0) (h1 : τ (.foot (.inr a) 1) = .foot (.inr a) 1)
    (hτ : ∀ e, τ (shift a e) = shift a (σ e)) :
    JacobiDiagram.IsRelabel τ (insertTheta a D) (insertTheta a D') := by
  intro e
  by_cases e0 : e = .foot (.inr a) 0
  · subst e0
    rw [h0]
    simp only [insertTheta, if_true]
    exact h1.symm
  · by_cases e1 : e = .foot (.inr a) 1
    · subst e1
      rw [h1]
      simp only [insertTheta, if_true, if_neg (show HalfEdge.foot (Y := Y) (.inr a) 1 ≠
        .foot (.inr a) 0 by simp)]
      exact h0.symm
    · rw [← shift_unshift a e e0 e1, hτ, insertTheta_pair_shift, insertTheta_pair_shift, hτ, h]

/-- The place of the foot `t` of `j` after the move.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def shiftPos (a : Fin X.arcs) (j : Fin X.circles ⊕ Fin X.arcs) (t : ℕ) : ℕ :=
  if j = .inr a then t + 2 else t

/-- `shift` on a foot.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem shift_foot (a : Fin X.arcs) (j : Fin X.circles ⊕ Fin X.arcs) (t : ℕ) :
    shift (Y := Y) a (.foot j t) = .foot j (shiftPos a j t) := by
  by_cases h : j = .inr a <;> simp [shift, shiftPos, h]

open Classical in
/-- The insertion carries an STU triple to an STU triple.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isSTU_insertTheta (a : Fin X.arcs) {S T U : JacobiDiagram X Y}
    (h : JacobiDiagram.IsSTU S T U) :
    JacobiDiagram.IsSTU (insertTheta a S) (insertTheta a T) (insertTheta a U) := by
  obtain ⟨v, j, t, t', hlt, hS0, hnone, hTU, hT⟩ := h
  have hv1 : (insertTheta a S).pair (.inner v 1) = shift a (S.pair (.inner v 1)) :=
    insertTheta_pair_shift a S (HalfEdge.inner v 1)
  have hv2 : (insertTheta a S).pair (.inner v 2) = shift a (S.pair (.inner v 2)) :=
    insertTheta_pair_shift a S (HalfEdge.inner v 2)
  have hin2 : ∀ x : HalfEdge X Y, shift a x = .inner v 2 ↔ x = .inner v 2 := fun x =>
    (shift_injective a).eq_iff' rfl
  have hex : ∀ u : HalfEdge X Y, (∃ k, shift a u = .inner v k) ↔ ∃ k, u = .inner v k :=
    fun u => exists_congr fun k => (shift_injective a).eq_iff' rfl
  refine ⟨v, j, shiftPos a j t, shiftPos a j t', ?_, ?_, ?_, ?_, ?_⟩
  · unfold shiftPos
    split_ifs <;> omega
  · rw [← shift_foot, ← hS0]
    exact insertTheta_pair_shift a S (HalfEdge.inner v 0)
  · intro s hs1 hs2 hmem
    by_cases hj : j = .inr a
    · subst hj
      simp only [shiftPos, if_true] at hs1 hs2
      have hs : HalfEdge.foot (Y := Y) (.inr a) s = shift a (.foot (.inr a) (s - 2)) := by
        rw [shift_foot]
        simp only [shiftPos, if_true, HalfEdge.foot.injEq, true_and]
        omega
      rw [hs, shift_mem_insertTheta] at hmem
      exact hnone (s - 2) (by omega) (by omega) hmem
    · simp only [shiftPos, hj, if_false] at hs1 hs2
      have hs : HalfEdge.foot (Y := Y) j s = shift a (.foot j s) := by
        rw [shift_foot]
        simp [shiftPos, hj]
      rw [hs, shift_mem_insertTheta] at hmem
      exact hnone s hs1 hs2 hmem
  · rw [← shift_foot, ← shift_foot]
    refine isRelabel_insertTheta a hTU (Equiv.swap_apply_of_ne_of_ne
      (shift_ne a _ 0 (by omega)).symm (shift_ne a _ 0 (by omega)).symm)
      (Equiv.swap_apply_of_ne_of_ne (shift_ne a _ 1 (by omega)).symm
        (shift_ne a _ 1 (by omega)).symm) fun e => (shift_swap a _ _ e).symm
  · rw [← shift_foot, ← shift_foot, hv1, hv2]
    intro e
    by_cases e0 : e = .foot (.inr a) 0
    · subst e0
      rw [if_neg (shift_ne a _ 0 (by omega)).symm, if_neg (shift_ne a _ 0 (by omega)).symm,
        if_neg (by simp), if_neg (shift_ne a _ 0 (by omega)).symm,
        if_neg (shift_ne a _ 0 (by omega)).symm]
      simp [insertTheta]
    · by_cases e1 : e = .foot (.inr a) 1
      · subst e1
        rw [if_neg (shift_ne a _ 1 (by omega)).symm, if_neg (shift_ne a _ 1 (by omega)).symm,
          if_neg (by simp), if_neg (shift_ne a _ 1 (by omega)).symm,
          if_neg (shift_ne a _ 1 (by omega)).symm]
        simp [insertTheta]
      · rw [← shift_unshift a e e0 e1, insertTheta_pair_shift, insertTheta_pair_shift,
          hT (unshift a e)]
        simp only [(shift_injective a).eq_iff, hin2, hex]
        split_ifs <;> rfl

open Classical in
/-- A renaming `σ` lifted to `θ_a · D`: moved along with `shift`, the new chord fixed.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def liftPerm (a : Fin X.arcs) (σ : Equiv.Perm (HalfEdge X Y)) : Equiv.Perm (HalfEdge X Y) where
  toFun e := if e = .foot (.inr a) 0 ∨ e = .foot (.inr a) 1 then e else shift a (σ (unshift a e))
  invFun e := if e = .foot (.inr a) 0 ∨ e = .foot (.inr a) 1 then e else
    shift a (σ.symm (unshift a e))
  left_inv e := by
    by_cases h : e = .foot (.inr a) 0 ∨ e = .foot (.inr a) 1
    · simp only [if_pos h]
    · dsimp only
      rw [if_neg h, if_neg (not_or.2 ⟨shift_ne a _ 0 (by omega), shift_ne a _ 1 (by omega)⟩),
        unshift_shift, σ.symm_apply_apply, shift_unshift a e (not_or.1 h).1 (not_or.1 h).2]
  right_inv e := by
    by_cases h : e = .foot (.inr a) 0 ∨ e = .foot (.inr a) 1
    · simp only [if_pos h]
    · dsimp only
      rw [if_neg h, if_neg (not_or.2 ⟨shift_ne a _ 0 (by omega), shift_ne a _ 1 (by omega)⟩),
        unshift_shift, σ.apply_symm_apply, shift_unshift a e (not_or.1 h).1 (not_or.1 h).2]

/-- The lifted renaming moves along with `shift`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem liftPerm_shift (a : Fin X.arcs) (σ : Equiv.Perm (HalfEdge X Y)) (e : HalfEdge X Y) :
    liftPerm a σ (shift a e) = shift a (σ e) := by
  simp only [liftPerm, Equiv.coe_fn_mk]
  rw [if_neg (not_or.2 ⟨shift_ne a _ 0 (by omega), shift_ne a _ 1 (by omega)⟩), unshift_shift]

/-- The lifted renaming fixes the feet of the new chord.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem liftPerm_low (a : Fin X.arcs) (σ : Equiv.Perm (HalfEdge X Y)) (s : ℕ) (hs : s < 2) :
    liftPerm a σ (.foot (.inr a) s) = .foot (.inr a) s := by
  simp only [liftPerm, Equiv.coe_fn_mk]
  rw [if_pos]
  interval_cases s <;> simp

/-- The insertion carries a renaming to a renaming (the order of the feet on each interval, and
their cyclic order on each circle, is kept).

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isIso_insertTheta (a : Fin X.arcs) {D D' : JacobiDiagram X Y}
    (h : JacobiDiagram.IsIso D D') :
    JacobiDiagram.IsIso (insertTheta a D) (insertTheta a D') := by
  obtain ⟨σ, hσ, hin, hleg, φ, hfoot, hmono, hcyc⟩ := h
  have hτ := liftPerm_shift a σ
  refine ⟨liftPerm a σ, isRelabel_insertTheta a hσ (liftPerm_low a σ 0 (by omega))
    (liftPerm_low a σ 1 (by omega)) hτ, fun v => ?_, fun y n => ?_, ?_⟩
  · obtain ⟨w, r, h⟩ := hin v
    exact ⟨w, r, fun k => (hτ (HalfEdge.inner v k)).trans (by rw [h k]; rfl)⟩
  · obtain ⟨m, h⟩ := hleg y n
    exact ⟨m, (hτ (HalfEdge.leg y n)).trans (by rw [h]; rfl)⟩
  have mem_a : ∀ s, 2 ≤ s → (HalfEdge.foot (.inr a) s ∈ (insertTheta a D).ends ↔
      HalfEdge.foot (.inr a) (s - 2) ∈ D.ends) := fun s hs => by
    rw [show HalfEdge.foot (Y := Y) (.inr a) s = shift a (.foot (.inr a) (s - 2)) by
      rw [shift_foot]; simp only [shiftPos, if_true, HalfEdge.foot.injEq, true_and]; omega,
      shift_mem_insertTheta]
  have mem_ne : ∀ j s, j ≠ .inr a → (HalfEdge.foot j s ∈ (insertTheta a D).ends ↔
      HalfEdge.foot j s ∈ D.ends) := fun j s hj => by
    have e : shift a (HalfEdge.foot (Y := Y) j s) = .foot j s := by
      rw [shift_foot]; simp [shiftPos, hj]
    rw [← shift_mem_insertTheta a D (.foot j s), e]
  let φ' : Fin X.circles ⊕ Fin X.arcs → ℕ → ℕ := fun j t =>
    if j = .inr a then (if t < 2 then t else φ j (t - 2) + 2) else φ j t
  have mono : ∀ a' s t, HalfEdge.foot (.inr a') s ∈ (insertTheta a D).ends →
      HalfEdge.foot (.inr a') t ∈ (insertTheta a D).ends → s < t →
        φ' (.inr a') s < φ' (.inr a') t := by
    intro a' s t hs ht hst
    by_cases ha : a' = a
    · subst ha
      simp only [φ', if_true]
      split_ifs with h1 h2 h2
      · exact hst
      · omega
      · omega
      · have := hmono a' (s - 2) (t - 2) ((mem_a s (by omega)).1 hs) ((mem_a t (by omega)).1 ht)
          (by omega)
        omega
    · have hj : (Sum.inr a' : Fin X.circles ⊕ Fin X.arcs) ≠ .inr a :=
        fun h => ha (Sum.inr_injective h)
      simp only [φ', hj, if_false]
      exact hmono a' s t ((mem_ne _ s hj).1 hs) ((mem_ne _ t hj).1 ht) hst
  refine ⟨φ', fun j t => ?_, mono, ?_⟩
  · by_cases hj : j = .inr a
    · subst hj
      by_cases ht : t < 2
      · have hφ : φ' (.inr a) t = t := by
          simp only [φ']
          rw [if_pos trivial, if_pos ht]
        rw [liftPerm_low a σ t ht, hφ]
      · have hφ : φ' (.inr a) t = φ (.inr a) (t - 2) + 2 := by
          simp only [φ']
          rw [if_pos trivial, if_neg ht]
        rw [show HalfEdge.foot (Y := Y) (.inr a) t = shift a (.foot (.inr a) (t - 2)) by
          rw [shift_foot]; simp only [shiftPos, if_true, HalfEdge.foot.injEq, true_and]; omega,
          hτ, hfoot, shift_foot, hφ]
        unfold shiftPos
        rw [if_pos rfl]
    · rw [show HalfEdge.foot (Y := Y) j t = shift a (.foot j t) by
        rw [shift_foot]; simp [shiftPos, hj], hτ, hfoot, shift_foot]
      simp [φ', shiftPos, hj]
  · intro j s t u hs ht hu hst htu
    by_cases hj : j = .inr a
    · subst hj
      exact Or.inl ⟨mono a s t hs ht hst, mono a t u ht hu htu⟩
    · simp only [φ', hj, if_false]
      exact hcyc j s t u ((mem_ne j s hj).1 hs) ((mem_ne j t hj).1 ht) ((mem_ne j u hj).1 hu)
        hst htu

/-- The insertion on a generator of the free module.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem lmapDomain_insertTheta_single (R : Type*) [CommRing R] (a : Fin X.arcs)
    (D : JacobiDiagram X Y) :
    Finsupp.lmapDomain R R (insertTheta a) (.single D 1) = .single (insertTheta a D) 1 := by
  simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The insertion carries every relator (renaming, AS, IHX, STU) to a relator.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem insertTheta_relator (R : Type*) [CommRing R] (a : Fin X.arcs)
    {r : JacobiDiagram X Y →₀ R} (hr : JacobiDiagram.Relator R true r) :
    Finsupp.lmapDomain R R (insertTheta a) r ∈
      Submodule.span R {r | JacobiDiagram.Relator R true r} := by
  classical
  have inner_fix : ∀ (v w : ℕ) (k l : Fin 3) (s : ℕ),
      Equiv.swap (HalfEdge.inner v k : HalfEdge X Y) (.inner w l) (.foot (.inr a) s) =
        .foot (.inr a) s := fun v w k l s => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have inner_comm : ∀ (v w : ℕ) (k l : Fin 3) (e : HalfEdge X Y),
      Equiv.swap (HalfEdge.inner v k : HalfEdge X Y) (.inner w l) (shift a e) =
        shift a (Equiv.swap (.inner v k) (.inner w l) e) := fun v w k l e =>
    (shift_swap a (HalfEdge.inner v k) (HalfEdge.inner w l) e).symm
  rcases hr with ⟨hiso⟩ | ⟨hb, ⟨v, hv, hrel⟩⟩ | ⟨hb, ⟨u, w, huw, hp, h12, h23⟩⟩ | ⟨hstu⟩
  · rw [map_sub, lmapDomain_insertTheta_single, lmapDomain_insertTheta_single]
    exact Submodule.subset_span (JacobiDiagram.Relator.iso (isIso_insertTheta a hiso))
  · rw [map_add, lmapDomain_insertTheta_single, lmapDomain_insertTheta_single]
    refine Submodule.subset_span (JacobiDiagram.Relator.as hb ⟨v, ?_, ?_⟩)
    · exact (shift_mem_insertTheta a _ (HalfEdge.inner v 0)).2 hv
    · exact isRelabel_insertTheta a hrel (inner_fix _ _ _ _ 0) (inner_fix _ _ _ _ 1)
        (inner_comm _ _ _ _)
  · rw [map_add, map_add, lmapDomain_insertTheta_single, lmapDomain_insertTheta_single,
      lmapDomain_insertTheta_single]
    have fix : ∀ s, (Equiv.swap (HalfEdge.inner u 1 : HalfEdge X Y) (.inner u 2) *
        Equiv.swap (HalfEdge.inner u 2 : HalfEdge X Y) (.inner w 1)) (.foot (.inr a) s) =
          .foot (.inr a) s := fun s => by
      rw [Equiv.Perm.mul_apply, inner_fix, inner_fix]
    have comm : ∀ e, (Equiv.swap (HalfEdge.inner u 1 : HalfEdge X Y) (.inner u 2) *
        Equiv.swap (HalfEdge.inner u 2 : HalfEdge X Y) (.inner w 1)) (shift a e) =
          shift a ((Equiv.swap (HalfEdge.inner u 1 : HalfEdge X Y) (.inner u 2) *
            Equiv.swap (HalfEdge.inner u 2 : HalfEdge X Y) (.inner w 1)) e) := fun e => by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, inner_comm, inner_comm]
    refine Submodule.subset_span (JacobiDiagram.Relator.ihx hb ⟨u, w, huw, ?_, ?_, ?_⟩)
    · exact (insertTheta_pair_shift a _ (HalfEdge.inner u 0)).trans (congrArg (shift a) hp)
    · exact isRelabel_insertTheta a h12 (fix 0) (fix 1) comm
    · exact isRelabel_insertTheta a h23 (fix 0) (fix 1) comm
  · rw [map_add, map_sub, lmapDomain_insertTheta_single, lmapDomain_insertTheta_single,
      lmapDomain_insertTheta_single]
    exact Submodule.subset_span (JacobiDiagram.Relator.stu (isSTU_insertTheta a hstu))

/-- A half-edge that `shift` sends to a foot of `j` is a foot of `j`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem exists_foot_of_shift (a : Fin X.arcs) {e : HalfEdge X Y}
    {j : Fin X.circles ⊕ Fin X.arcs} : (∃ t, shift a e = .foot j t) ↔ ∃ t, e = .foot j t := by
  constructor
  · rintro ⟨t, h⟩
    cases e with
    | inner v k => simp [shift] at h
    | leg y n => simp [shift] at h
    | foot j₀ t₀ =>
      rw [shift_foot] at h
      obtain ⟨rfl, -⟩ := HalfEdge.foot.inj h
      exact ⟨t₀, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, shift_foot a j t⟩

/-- `θ_a · D` is a diagram of chords on single components exactly when `D` is.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isSelfChordDiagram_insertTheta (a : Fin X.arcs) (D : JacobiDiagram X Y) :
    (insertTheta a D).IsSelfChordDiagram ↔ D.IsSelfChordDiagram := by
  constructor
  · intro h e he
    obtain ⟨j, t, t', h1, h2⟩ := h (shift a e) ((shift_mem_insertTheta a D e).2 he)
    obtain ⟨s, rfl⟩ := (exists_foot_of_shift a).1 ⟨t, h1⟩
    rw [insertTheta_pair_shift] at h2
    obtain ⟨s', hs'⟩ := (exists_foot_of_shift a).1 ⟨t', h2⟩
    exact ⟨_, s, s', rfl, hs'⟩
  · intro h e he
    by_cases h0 : e = .foot (.inr a) 0
    · subst h0
      exact ⟨.inr a, 0, 1, rfl, if_pos rfl⟩
    · by_cases h1 : e = .foot (.inr a) 1
      · subst h1
        exact ⟨.inr a, 1, 0, rfl, (if_neg (by simp)).trans (if_pos rfl)⟩
      · rw [← shift_unshift a e h0 h1] at he ⊢
        obtain ⟨j, t, t', h2, h3⟩ := h _ ((shift_mem_insertTheta a D _).1 he)
        rw [insertTheta_pair_shift, h3, h2, shift_foot, shift_foot]
        exact ⟨j, _, _, rfl, rfl⟩

open Classical in
/-- `θ_a · D` has two more feet on `a` than `D`, and as many on every other component.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem feetOn_insertTheta (a : Fin X.arcs) (D : JacobiDiagram X Y)
    (j : Fin X.circles ⊕ Fin X.arcs) :
    (insertTheta a D).feetOn j = D.feetOn j + if j = .inr a then 2 else 0 := by
  have hmap : ((D.ends.map ⟨shift a, shift_injective a⟩).filter fun e => ∃ t, e = .foot j t) =
      (D.ends.filter fun e => ∃ t, e = .foot j t).map ⟨shift a, shift_injective a⟩ := by
    rw [Finset.filter_map]
    congr 1
    exact Finset.filter_congr fun e _ => by
      simp only [Function.comp_apply, Function.Embedding.coeFn_mk]
      exact exists_foot_of_shift a
  unfold feetOn insertTheta
  simp only
  rw [Finset.filter_insert, Finset.filter_insert, hmap]
  by_cases hj : j = .inr a
  · subst hj
    have n0 : HalfEdge.foot (Y := Y) (.inr a) 0 ∉ insert (.foot (.inr a) 1)
        ((D.ends.filter fun e => ∃ t, e = .foot (.inr a) t).map
          ⟨shift a, shift_injective a⟩) := by
      simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, not_or]
      exact ⟨by simp, fun ⟨e, _, he⟩ => shift_ne a e 0 (by omega) he⟩
    have n1 : HalfEdge.foot (Y := Y) (.inr a) 1 ∉
        (D.ends.filter fun e => ∃ t, e = .foot (.inr a) t).map
          ⟨shift a, shift_injective a⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      exact fun ⟨e, _, he⟩ => shift_ne a e 1 (by omega) he
    rw [if_pos ⟨0, rfl⟩, if_pos ⟨1, rfl⟩, if_pos rfl, Finset.card_insert_of_notMem n0,
      Finset.card_insert_of_notMem n1, Finset.card_map]
  · have h0 : ¬ ∃ t, HalfEdge.foot (Y := Y) (.inr a) 0 = .foot j t := by
      rintro ⟨t, h⟩
      exact hj (HalfEdge.foot.inj h).1.symm
    have h1 : ¬ ∃ t, HalfEdge.foot (Y := Y) (.inr a) 1 = .foot j t := by
      rintro ⟨t, h⟩
      exact hj (HalfEdge.foot.inj h).1.symm
    rw [if_neg h0, if_neg h1, if_neg hj, Finset.card_map, add_zero]

open Classical in
/-- The chord weight of `θ_a · D` is `−θ_a` times that of `D`: the insertion matches the
multiplication by `−θ_a` on the weights, as the source's `(−Θ)^{n−|J|}` asks.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem selfChordWeight_insertTheta (R : Type*) [CommRing R] (a : Fin X.arcs)
    (D : JacobiDiagram X Y) :
    selfChordWeight R (insertTheta a D) = -MvPolynomial.X (.inr a) * selfChordWeight R D := by
  unfold selfChordWeight
  rw [if_congr (isSelfChordDiagram_insertTheta a D) rfl rfl]
  split_ifs
  · have hθ : -MvPolynomial.X (R := R) (Sum.inr a : Fin X.circles ⊕ Fin X.arcs) =
        ∏ j, (if (Sum.inr a : Fin X.circles ⊕ Fin X.arcs) = j then -MvPolynomial.X j else 1) := by
      simp [Finset.prod_ite_eq]
    rw [hθ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [feetOn_insertTheta]
    by_cases hj : j = .inr a
    · subst hj
      rw [if_pos rfl, if_pos rfl, Nat.add_div_right _ two_pos, pow_succ, mul_comm]
    · rw [if_neg hj, if_neg (Ne.symm hj), add_zero, one_mul]
  · rw [mul_zero]

/-- `shift` of one interval leaves the feet of another interval where they are.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem shift_foot_ne (a b : Fin X.arcs) (hab : a ≠ b) (s : ℕ) :
    shift (Y := Y) a (.foot (.inr b) s) = .foot (.inr b) s := by
  simp [shift, Ne.symm hab]

/-- The moves of two intervals commute.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem shift_comm (a b : Fin X.arcs) (e : HalfEdge X Y) :
    shift a (shift b e) = shift b (shift a e) := by
  cases e with
  | inner v k => rfl
  | leg y n => rfl
  | foot j t => simp only [shift_foot, shiftPos]; split_ifs <;> simp_all

/-- Isolated chords put on two different intervals, in either order, give the same diagram.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem insertTheta_comm (a b : Fin X.arcs) (hab : a ≠ b) (D : JacobiDiagram X Y) :
    insertTheta a (insertTheta b D) = insertTheta b (insertTheta a D) := by
  have key : ∀ e : HalfEdge X Y,
      (∃ s, s < 2 ∧ e = .foot (.inr a) s) ∨ (∃ s, s < 2 ∧ e = .foot (.inr b) s) ∨
        ∃ u, e = shift a (shift b u) := by
    intro e
    by_cases h0 : e = .foot (.inr a) 0
    · exact Or.inl ⟨0, by omega, h0⟩
    by_cases h1 : e = .foot (.inr a) 1
    · exact Or.inl ⟨1, by omega, h1⟩
    have he := (shift_unshift a e h0 h1).symm
    by_cases g0 : unshift a e = .foot (.inr b) 0
    · rw [g0, shift_foot_ne a b hab] at he
      exact Or.inr (Or.inl ⟨0, by omega, he⟩)
    by_cases g1 : unshift a e = .foot (.inr b) 1
    · rw [g1, shift_foot_ne a b hab] at he
      exact Or.inr (Or.inl ⟨1, by omega, he⟩)
    exact Or.inr (Or.inr ⟨unshift b (unshift a e), by rw [shift_unshift b _ g0 g1]; exact he⟩)
  have hmemA : ∀ s, s < 2 → ∀ E : JacobiDiagram X Y, HalfEdge.foot (.inr a) s ∈
      (insertTheta a E).ends := fun s hs E => by
    interval_cases s <;> simp [insertTheta]
  have pairA : ∀ E : JacobiDiagram X Y, ∀ s, s < 2 → (insertTheta a E).pair (.foot (.inr a) s) =
      .foot (.inr a) (1 - s) := fun E s hs => by
    interval_cases s <;> simp [insertTheta]
  have pairB : ∀ E : JacobiDiagram X Y, ∀ s, s < 2 → (insertTheta b E).pair (.foot (.inr b) s) =
      .foot (.inr b) (1 - s) := fun E s hs => by
    interval_cases s <;> simp [insertTheta]
  have hmemB : ∀ s, s < 2 → ∀ E : JacobiDiagram X Y, HalfEdge.foot (.inr b) s ∈
      (insertTheta b E).ends := fun s hs E => by
    interval_cases s <;> simp [insertTheta]
  ext e
  · rcases key e with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨u, rfl⟩
    · rw [← shift_foot_ne b a (Ne.symm hab) s, shift_mem_insertTheta,
        shift_foot_ne b a (Ne.symm hab) s]
      exact iff_of_true (hmemA s hs _) (hmemA s hs _)
    · rw [← shift_foot_ne a b hab s, shift_mem_insertTheta, shift_foot_ne a b hab s]
      exact iff_of_true (hmemB s hs _) (hmemB s hs _)
    · rw [shift_mem_insertTheta, shift_mem_insertTheta, shift_comm, shift_mem_insertTheta,
        shift_mem_insertTheta]
  · rcases key e with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨u, rfl⟩
    · rw [pairA _ s hs]
      conv_rhs => rw [← shift_foot_ne b a (Ne.symm hab) s]
      rw [insertTheta_pair_shift, pairA _ s hs, shift_foot_ne b a (Ne.symm hab)]
    · rw [pairB _ s hs]
      conv_lhs => rw [← shift_foot_ne a b hab s]
      rw [insertTheta_pair_shift, pairB _ s hs, shift_foot_ne a b hab]
    · rw [insertTheta_pair_shift, insertTheta_pair_shift, shift_comm a b u, insertTheta_pair_shift,
        insertTheta_pair_shift, shift_comm]

end JacobiDiagram.ThetaInsertion

namespace JacobiSpace

/-- The chord weight on `A(X ∪ Y)`: the class of a diagram `D` goes to `∏_j (−θ_j)^{(chords on j)}`
if every half-edge of `D` lies on a chord with both feet on one component, to `0` otherwise; it is
well defined since it kills renaming, AS, IHX and STU. On one strand it is the first factor
`D₁ ↦ (−θ)^{deg D₁}` (chord diagrams) or `0` (trivalent vertices) of the source's `φ`, `θ` a
formal variable. Any commutative ring (the print has vector spaces over a field of characteristic
zero); uncompleted.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def selfChordWeight (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*) :
    JacobiSpace R X Y →ₗ[R] MvPolynomial (Fin X.circles ⊕ Fin X.arcs) R :=
  Submodule.liftQ _ (JacobiDiagram.linearSelfChordWeight R) (Submodule.span_le.2 fun _ hr =>
    LinearMap.mem_ker.2 (JacobiDiagram.linearSelfChordWeight_relator R hr))

/-- The chord weight on the class of a diagram.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem selfChordWeight_mk (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (D : JacobiDiagram X Y) :
    selfChordWeight R X Y (Submodule.Quotient.mk (.single D 1)) =
      JacobiDiagram.selfChordWeight R D := by
  simp [selfChordWeight, JacobiDiagram.linearSelfChordWeight]

/-- `θ_a · x` on `A(X ∪ Y)`: the isolated chord put at the start of the interval `a` (below every
foot of `a`), well defined because the insertion carries renaming, AS, IHX and STU relators to
relators. This is the product `Θ · D` of the source on the interval `a`, at one end of it; that
the place does not matter (the sliding of an isolated chord) is not proved here.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def insertTheta (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*} (a : Fin X.arcs) :
    JacobiSpace R X Y →ₗ[R] JacobiSpace R X Y :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain R R (JacobiDiagram.ThetaInsertion.insertTheta a))
    (Submodule.span_le.2 fun _ hr =>
      JacobiDiagram.ThetaInsertion.insertTheta_relator R a hr)

/-- `θ_a ·` on the class of a diagram.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem insertTheta_mk (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*} (a : Fin X.arcs)
    (D : JacobiDiagram X Y) :
    insertTheta R a (Submodule.Quotient.mk (.single D 1)) =
      Submodule.Quotient.mk (.single (JacobiDiagram.ThetaInsertion.insertTheta a D) 1) := by
  rw [insertTheta, Submodule.mapQ_apply,
    JacobiDiagram.ThetaInsertion.lmapDomain_insertTheta_single]

/-- `θ^s ·` on `A(X ∪ Y)`: the insertion of `s_a` isolated chords at the start of each interval
`a`, intervals taken in their order. The exponents of the circle variables are not read (they
act as `1`): the canonical embedding is for `X` without circles, and no insertion on a circle is
built here.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def insertMonomial (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (s : (Fin X.circles ⊕ Fin X.arcs) →₀ ℕ) : Module.End R (JacobiSpace R X Y) :=
  ((List.finRange X.arcs).map fun a => insertTheta R a ^ s (.inr a)).prod

open scoped TensorProduct in
/-- The action `R[θ_j] ⊗ A(X ∪ Y) → A(X ∪ Y)` of the formal isolated chords by insertion: the
monomial `θ^s` acts by `insertMonomial s` (circle variables act as `1`, see there).

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def thetaAction (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*) :
    MvPolynomial (Fin X.circles ⊕ Fin X.arcs) R ⊗[R] JacobiSpace R X Y →ₗ[R]
      JacobiSpace R X Y :=
  TensorProduct.lift ((MvPolynomial.basisMonomials _ R).constr R (insertMonomial R))

open scoped TensorProduct in
/-- The splitting off of the chords with both feet on one component, with formal `θ_j`:
`(w ⊗ id) ∘ Δ : A(X ∪ Y) → R[θ_j] ⊗ A(X ∪ Y)`, `Δ` the coproduct and `w` the chord weight, so the
class of `D` goes to `∑_S w(D_S) ⊗ D_{∖S}` over the unions `S` of components of `D`. On one strand,
for a chord diagram `D` of order `n`, this is `∑_{J ⊆ [D]} (−θ)^{n−|J|} ⊗ D_J`: the source's
`φ ∘ Δ` (Exercise 3.16) and the deframing operator `p(D) = ∑_{J ⊆ [D]} (−Θ)^{n−|J|} · D_J`, before
the product that puts `θ` back into the diagram (`thetaAction`, `deframe` below). It is not the
embedding; it is the formal first step of it.

See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def chordWeightSplit (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*) :
    JacobiSpace R X Y →ₗ[R] MvPolynomial (Fin X.circles ⊕ Fin X.arcs) R ⊗[R] JacobiSpace R X Y :=
  TensorProduct.map (selfChordWeight R X Y) LinearMap.id ∘ₗ coproduct R X Y

/-- The deframing operator `p = act ∘ (w ⊗ id) ∘ Δ` on `A(X ∪ Y)`: on a chord diagram `D` of
order `n` on one interval, `p(D) = ∑_{J ⊆ [D]} (−Θ)^{n−|J|} · D_J`, `Θ` put at the start of the
interval. Circle variables `θ_j` act as `1` (see `insertMonomial`), not the print's `p`;
meant for `X` without circles. Descent: `Canonical.lean`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def deframe (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*) :
    JacobiSpace R X Y →ₗ[R] JacobiSpace R X Y :=
  thetaAction R X Y ∘ₗ chordWeightSplit R X Y

/-- `θ_a · x` lies in the framing relations: it is a combination of diagrams with an isolated
chord.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem insertTheta_mem_framingRelations (R : Type*) [CommRing R] {X : TangleSkeleton}
    {Y : Type*} (a : Fin X.arcs) (x : JacobiSpace R X Y) :
    insertTheta R a x ∈ framingRelations R X Y := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction r using Finsupp.induction_linear with
  | zero => rw [Submodule.Quotient.mk_zero, map_zero]; exact zero_mem _
  | add f g hf hg => rw [Submodule.Quotient.mk_add, map_add]; exact add_mem hf hg
  | single D c =>
    rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, map_smul, insertTheta_mk]
    exact Submodule.smul_mem _ c (Submodule.subset_span
      ⟨_, JacobiDiagram.ThetaInsertion.insertTheta_hasIsolatedChord a D, rfl⟩)

/-- A monomial with a positive exponent on some interval inserts an isolated chord, so its action
lands in the framing relations.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem insertMonomial_mem_framingRelations (R : Type*) [CommRing R] {X : TangleSkeleton}
    {Y : Type*} (s : (Fin X.circles ⊕ Fin X.arcs) →₀ ℕ) (hs : ∃ a, s (.inr a) ≠ 0)
    (x : JacobiSpace R X Y) : insertMonomial R s x ∈ framingRelations R X Y := by
  unfold insertMonomial
  obtain ⟨a, ha⟩ := hs
  have key : ∀ l : List (Fin X.arcs), a ∈ l → ∀ y : JacobiSpace R X Y,
      (l.map fun b => insertTheta R b ^ s (.inr b)).prod y ∈ framingRelations R X Y := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons b l ih =>
      intro hal y
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      by_cases hb : s (.inr b) = 0
      · rw [hb, pow_zero, Module.End.one_apply]
        refine ih ?_ y
        rcases List.mem_cons.1 hal with rfl | h
        · exact absurd hb ha
        · exact h
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hb
        rw [hk, pow_succ', Module.End.mul_apply]
        exact insertTheta_mem_framingRelations R b _
  exact key _ (List.mem_finRange a) x

open scoped TensorProduct in
/-- For `X` without circles, the action of `q ⊗ y` is `q(0) • y` modulo the framing relations:
every monomial but the constant one inserts an isolated chord.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem mkQ_thetaAction (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (hX : X.circles = 0) (q : MvPolynomial (Fin X.circles ⊕ Fin X.arcs) R)
    (y : JacobiSpace R X Y) :
    (framingRelations R X Y).mkQ (thetaAction R X Y (q ⊗ₜ y)) =
      (framingRelations R X Y).mkQ (MvPolynomial.aeval (fun _ => (0 : R)) q • y) := by
    induction q using MvPolynomial.induction_on' with
    | monomial s c =>
      have hm : MvPolynomial.monomial s c = c • MvPolynomial.monomial s (1 : R) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [thetaAction, TensorProduct.lift.tmul, hm, map_smul,
        ← congrFun (MvPolynomial.coe_basisMonomials _ R) s, Module.Basis.constr_basis,
        congrFun (MvPolynomial.coe_basisMonomials _ R) s, ← hm, MvPolynomial.aeval_monomial]
      by_cases hs : s = 0
      · subst hs
        have h1 : insertMonomial R (X := X) (Y := Y) 0 = 1 := by
          unfold insertMonomial
          simp
        simp [h1]
      · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hs
        obtain ⟨a, rfl⟩ : ∃ a, i = .inr a := by
          rcases i with c | a
          · exact absurd hX (by have := c.pos; omega)
          · exact ⟨a, rfl⟩
        have h0 : (s.prod fun n e => ((fun _ => (0 : R)) n) ^ e) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (zero_pow hi)
        rw [h0, mul_zero, zero_smul, map_zero, LinearMap.smul_apply, map_smul,
          Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero _).2 (insertMonomial_mem_framingRelations R s ⟨a, hi⟩ y),
          smul_zero]
    | add p q hp hq =>
      rw [TensorProduct.add_tmul, map_add, map_add, hp, hq, map_add, add_smul, map_add]

open scoped TensorProduct in
open Classical in
/-- The splitting is the identity at `θ = 0`: setting every `θ_j` to `0` in
`(w ⊗ id)(Δx)` gives `1 ⊗ x`, since only the empty part of a diagram has a weight with a constant
term. (The formal form of `p(D) ≡ D` modulo the ideal `(Θ)`.)

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem chordWeightSplit_aeval_zero (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*)
    (x : JacobiSpace R X Y) :
    TensorProduct.map (MvPolynomial.aeval (fun _ => (0 : R))).toLinearMap LinearMap.id
      (chordWeightSplit R X Y x) = 1 ⊗ₜ x := by
  have key : ∀ D : JacobiDiagram X Y,
      TensorProduct.map (MvPolynomial.aeval (fun _ => (0 : R))).toLinearMap LinearMap.id
        (chordWeightSplit R X Y (Submodule.Quotient.mk (.single D 1))) =
          1 ⊗ₜ Submodule.Quotient.mk (.single D 1) := fun D => by
    simp only [chordWeightSplit, LinearMap.comp_apply, coproduct, Submodule.liftQ_apply,
      JacobiDiagram.linearCoproduct, Finsupp.linearCombination_single, one_smul]
    rw [JacobiDiagram.coproduct, map_sum, map_sum, map_sum,
      Finset.sum_eq_single ∅ ?_ (fun h => absurd (Finset.empty_mem_powerset _) h)]
    · have u0 : D.IsUnionOfComponents ∅ := ⟨Finset.empty_subset _, by simp, by simp⟩
      rw [dif_pos u0]
      simp only [TensorProduct.map_tmul, Submodule.mkQ_apply, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, selfChordWeight_mk,
        JacobiDiagram.selfChordWeight_restrict_empty, map_one]
      erw [JacobiDiagram.restrict_eq_self_of_eq_ends D _ _ Finset.sdiff_empty]
    · intro S _ hS
      by_cases hU : D.IsUnionOfComponents S
      · rw [dif_pos hU]
        simp only [TensorProduct.map_tmul, Submodule.mkQ_apply, AlgHom.toLinearMap_apply,
          selfChordWeight_mk, JacobiDiagram.aeval_zero_selfChordWeight_restrict R D S hU hS,
          TensorProduct.zero_tmul]
      · rw [dif_neg hU, map_zero, map_zero, map_zero]
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, hf, hg, TensorProduct.tmul_add]
  | single D c =>
    rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, map_smul, map_smul, key,
      TensorProduct.tmul_smul]

open scoped TensorProduct in
/-- For `X` without circles, `p(x) ≡ x` modulo the framing relations: the deframing operator is
the identity on `A'(X ∪ Y)` (every term but `x` carries an inserted isolated chord). With the
sliding of an isolated chord (not proved here) this makes `p` induce a section of
`A(X ∪ Y) → A'(X ∪ Y)`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem mkQ_deframe (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (hX : X.circles = 0) (x : JacobiSpace R X Y) :
    (framingRelations R X Y).mkQ (deframe R X Y x) = (framingRelations R X Y).mkQ x := by
  have hmaps : (framingRelations R X Y).mkQ ∘ₗ thetaAction R X Y =
      (framingRelations R X Y).mkQ ∘ₗ (TensorProduct.lid R (JacobiSpace R X Y)).toLinearMap ∘ₗ
        TensorProduct.map (MvPolynomial.aeval (fun _ => (0 : R))).toLinearMap LinearMap.id :=
    TensorProduct.ext' fun q y => by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
      exact mkQ_thetaAction R hX q y
  have := congrArg (fun f => f (chordWeightSplit R X Y x)) hmaps
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
  rw [deframe, LinearMap.comp_apply, this, chordWeightSplit_aeval_zero, TensorProduct.lid_tmul,
    one_smul]

end JacobiSpace
