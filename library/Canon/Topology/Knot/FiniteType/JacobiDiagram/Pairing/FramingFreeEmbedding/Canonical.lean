import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing.FramingFreeEmbedding.ChordWeight
import Canon.Topology.Knot.FiniteType.JacobiDiagram.FootExtend

noncomputable section
open JacobiDiagram (HalfEdge)

namespace JacobiDiagram.ChordSlide
variable {X : TangleSkeleton} {Y : Type*}

/-- The partner of `x` is `y` exactly when `x` is the partner of `y`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem pair_eq_iff (D : JacobiDiagram X Y) {x y : HalfEdge X Y} :
    D.pair x = y ↔ x = D.pair y :=
  ⟨fun h => h ▸ (D.pair_pair x).symm, fun h => h ▸ D.pair_pair y⟩

/-- A half-edge of `D` is not its own partner.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem pair_ne_self_of_mem (D : JacobiDiagram X Y) {x : HalfEdge X Y} (h : x ∈ D.ends) :
    D.pair x ≠ x := fun h' => (D.pair_eq_self x).1 h' h

/-- The partner of a half-edge of `D` is a half-edge of `D`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem pair_mem (D : JacobiDiagram X Y) {x : HalfEdge X Y} (h : x ∈ D.ends) :
    D.pair x ∈ D.ends := by
  by_contra hn
  have := (D.pair_eq_self (D.pair x)).2 hn
  rw [D.pair_pair] at this
  exact pair_ne_self_of_mem D h this.symm

/-- `D` with its half-edges renamed by a permutation `σ` that keeps the three slots of each
vertex at that vertex (in any order). With `σ` a swap of two slots this is the other side of an
AS relation; with `σ` a swap of two feet, the crossed diagram of an STU relation.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def permute (σ : Equiv.Perm (HalfEdge X Y))
    (hσ : ∀ v k, ∃ k', σ.symm (.inner v k) = .inner v k') (D : JacobiDiagram X Y) :
    JacobiDiagram X Y where
  ends := D.ends.map σ.toEmbedding
  pair e := σ (D.pair (σ.symm e))
  pair_pair e := by simp only [Equiv.symm_apply_apply, D.pair_pair, Equiv.apply_symm_apply]
  pair_eq_self e := by
    rw [Finset.mem_map_equiv, ← D.pair_eq_self, ← Equiv.eq_symm_apply]
  inner_mem v k k' h := by
    obtain ⟨l, hl⟩ := hσ v k
    obtain ⟨l', hl'⟩ := hσ v k'
    rw [Finset.mem_map_equiv, hl] at h
    rw [Finset.mem_map_equiv, hl']
    exact D.inner_mem v l l' h

/-- `permute σ D` is `D` renamed by `σ`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isRelabel_permute (σ : Equiv.Perm (HalfEdge X Y))
    (hσ : ∀ v k, ∃ k', σ.symm (.inner v k) = .inner v k') (D : JacobiDiagram X Y) :
    IsRelabel σ D (permute σ hσ D) := fun e => by
  show σ (D.pair (σ.symm (σ e))) = _
  rw [Equiv.symm_apply_apply]

/-- The half-edges of `permute σ D`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem mem_permute {σ : Equiv.Perm (HalfEdge X Y)}
    {hσ : ∀ v k, ∃ k', σ.symm (.inner v k) = .inner v k'} {D : JacobiDiagram X Y}
    {e : HalfEdge X Y} : e ∈ (permute σ hσ D).ends ↔ σ.symm e ∈ D.ends :=
  Finset.mem_map_equiv

/-- The pairing of `permute σ D`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem permute_pair {σ : Equiv.Perm (HalfEdge X Y)}
    {hσ : ∀ v k, ∃ k', σ.symm (.inner v k) = .inner v k'} {D : JacobiDiagram X Y}
    {e : HalfEdge X Y} : (permute σ hσ D).pair e = σ (D.pair (σ.symm e)) :=
  rfl

open Classical in
/-- A swap of two feet keeps every slot of every vertex.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem swapFeet_keeps (j j' : Fin X.circles ⊕ Fin X.arcs) (p q : ℕ) :
    ∀ v k, ∃ k', (Equiv.swap (HalfEdge.foot j p : HalfEdge X Y) (.foot j' q)).symm
      (.inner v k) = .inner v k' := fun _ k =>
  ⟨k, by rw [Equiv.symm_swap]; exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)⟩

open Classical in
/-- A swap of the slots `1, 2` of one vertex keeps the slots of every vertex together.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem swapSlots_keeps (u : ℕ) :
    ∀ v k, ∃ k', (Equiv.swap (HalfEdge.inner u 1 : HalfEdge X Y) (.inner u 2)).symm
      (.inner v k) = .inner v k' := fun v k => by
  rw [Equiv.symm_swap]
  by_cases h : v = u
  · subst h
    exact ⟨Equiv.swap 1 2 k, by fin_cases k <;> simp [Equiv.swap_apply_def]⟩
  · exact ⟨k, Equiv.swap_apply_of_ne_of_ne (by simp [h]) (by simp [h])⟩

/-- The facts about two feet `P ≠ Q` of `D`, not partners, and a vertex name `v` unused in `D`,
that the construction `graft` reads.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem graft_facts (D : JacobiDiagram X Y) (v : ℕ) {P Q : HalfEdge X Y} (hP : P ∈ D.ends)
    (hQ : Q ∈ D.ends) (hne : P ≠ Q) (hPQ : D.pair P ≠ Q)
    (hv : ∀ k, HalfEdge.inner v k ∉ D.ends) :
    (∀ k, P ≠ .inner v k) ∧ (∀ k, Q ≠ .inner v k) ∧ (∀ k, D.pair P ≠ .inner v k) ∧
      (∀ k, D.pair Q ≠ .inner v k) ∧ D.pair P ≠ P ∧ D.pair Q ≠ Q ∧ D.pair Q ≠ P ∧
      D.pair P ≠ D.pair Q ∧ (∀ k, D.pair (.inner v k) = .inner v k) := by
  refine ⟨fun k h => hv k (h ▸ hP), fun k h => hv k (h ▸ hQ),
    fun k h => hv k (h ▸ pair_mem D hP), fun k h => hv k (h ▸ pair_mem D hQ),
    pair_ne_self_of_mem D hP, pair_ne_self_of_mem D hQ, fun h => hPQ ?_, fun h => hne ?_,
    fun k => (D.pair_eq_self _).2 (hv k)⟩
  · rw [← h, D.pair_pair]
  · rw [← D.pair_pair P, h, D.pair_pair]

open Classical in
/-- `D` with the feet `P`, `Q` (not partners) joined through a new trivalent vertex `v`: slot `0`
on `P`, slot `1` on the old partner of `Q`, slot `2` on the old partner of `P`; the foot `Q` is
removed (`Q` is no slot of a vertex). For `P`, `Q` adjacent feet of one component, `P` the lower,
this is the diagram `S` of the STU relation whose `T` is `D` (`isSTU_graft`).

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def graft (D : JacobiDiagram X Y) (v : ℕ) (P Q : HalfEdge X Y) (hP : P ∈ D.ends)
    (hQ : Q ∈ D.ends) (hne : P ≠ Q) (hPQ : D.pair P ≠ Q)
    (hv : ∀ k, HalfEdge.inner v k ∉ D.ends) (hQf : ∀ w k, Q ≠ .inner w k) :
    JacobiDiagram X Y where
  ends := insert (.inner v 0) (insert (.inner v 1) (insert (.inner v 2) (D.ends.erase Q)))
  pair x := if x = .inner v 0 then P else if x = P then .inner v 0 else
    if x = .inner v 1 then D.pair Q else if x = D.pair Q then .inner v 1 else
    if x = .inner v 2 then D.pair P else if x = D.pair P then .inner v 2 else
    if x = Q then Q else D.pair x
  pair_pair x := by
    obtain ⟨hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hpi⟩ := graft_facts D v hP hQ hne hPQ hv
    have hiP : ∀ k, HalfEdge.inner v k ≠ P := fun k h => hPi k h.symm
    have hiQ : ∀ k, HalfEdge.inner v k ≠ Q := fun k h => hQi k h.symm
    have hiA : ∀ k, HalfEdge.inner v k ≠ D.pair P := fun k h => hAi k h.symm
    have hiB : ∀ k, HalfEdge.inner v k ≠ D.pair Q := fun k h => hBi k h.symm
    have hs := And.intro hne.symm (And.intro hAP.symm (And.intro hBQ.symm
      (And.intro hBP.symm (And.intro hAB.symm hPQ.symm))))
    by_cases h0 : x = .inner v 0
    · subst h0; simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs]
    by_cases h1 : x = P
    · subst h1; simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs]
    by_cases h2 : x = .inner v 1
    · subst h2; simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs]
    by_cases h3 : x = D.pair Q
    · rw [h3]; simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs]
    by_cases h4 : x = .inner v 2
    · subst h4; simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs]
    by_cases h5 : x = D.pair P
    · rw [h5]; simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs]
    by_cases h6 : x = Q
    · subst h6; simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs]
    have g : ∀ y, x ≠ D.pair y → D.pair x ≠ y := fun y h h' => h ((pair_eq_iff D).1 h')
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
    rw [if_neg (g _ (by rwa [hpi])), if_neg (g _ h5), if_neg (g _ (by rwa [hpi])),
      if_neg (g _ (by rwa [D.pair_pair])), if_neg (g _ (by rwa [hpi])),
      if_neg (g _ (by rwa [D.pair_pair])), if_neg (g _ h3), D.pair_pair]
  pair_eq_self x := by
    obtain ⟨hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hpi⟩ := graft_facts D v hP hQ hne hPQ hv
    have hiP : ∀ k, HalfEdge.inner v k ≠ P := fun k h => hPi k h.symm
    have hiQ : ∀ k, HalfEdge.inner v k ≠ Q := fun k h => hQi k h.symm
    have hiA : ∀ k, HalfEdge.inner v k ≠ D.pair P := fun k h => hAi k h.symm
    have hiB : ∀ k, HalfEdge.inner v k ≠ D.pair Q := fun k h => hBi k h.symm
    have hs := And.intro hne.symm (And.intro hAP.symm (And.intro hBQ.symm
      (And.intro hBP.symm (And.intro hAB.symm hPQ.symm))))
    have hm := And.intro hP (And.intro (pair_mem D hP) (pair_mem D hQ))
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases h0 : x = .inner v 0
    · subst h0
      simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs, hm]
    by_cases h1 : x = P
    · subst h1
      simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs, hm]
    by_cases h2 : x = .inner v 1
    · subst h2
      simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs, hm]
    by_cases h3 : x = D.pair Q
    · rw [h3]
      simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs, hm]
    by_cases h4 : x = .inner v 2
    · subst h4
      simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs, hm]
    by_cases h5 : x = D.pair P
    · rw [h5]
      simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs, hm]
    by_cases h6 : x = Q
    · subst h6
      simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs, hm]
    rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
      D.pair_eq_self]
    simp [h0, h2, h4, h6]
  inner_mem w k k' h := by
    simp only [Finset.mem_insert, Finset.mem_erase] at h ⊢
    by_cases hw : w = v
    · subst hw
      fin_cases k' <;> simp
    · have hk : HalfEdge.inner w k ∈ D.ends := by
        rcases h with h | h | h | ⟨-, h⟩ <;> first | exact h | simp [hw] at h
      exact Or.inr (Or.inr (Or.inr ⟨fun h' => hQf w k' h'.symm, D.inner_mem w k k' hk⟩))

open Classical in
/-- Away from the new vertex, the two feet and their old partners, `graft` keeps the pairing.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem graft_pair_of_ne (D : JacobiDiagram X Y) (v : ℕ) {P Q : HalfEdge X Y} (hP : P ∈ D.ends)
    (hQ : Q ∈ D.ends) (hne : P ≠ Q) (hPQ : D.pair P ≠ Q) (hv : ∀ k, HalfEdge.inner v k ∉ D.ends)
    (hQf : ∀ w k, Q ≠ .inner w k) {e : HalfEdge X Y} (hi : ∀ k, e ≠ .inner v k) (h1 : e ≠ P)
    (h2 : e ≠ Q) (h3 : e ≠ D.pair P) (h4 : e ≠ D.pair Q) :
    (graft D v P Q hP hQ hne hPQ hv hQf).pair e = D.pair e := by
  show (if _ then _ else _) = _
  rw [if_neg (hi 0), if_neg h1, if_neg (hi 1), if_neg h4, if_neg (hi 2), if_neg h3, if_neg h2]

open Classical in
/-- The pairing of `graft` at the new vertex, the foot `P`, the old partners, and the removed
foot `Q`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem graft_pair (D : JacobiDiagram X Y) (v : ℕ) {P Q : HalfEdge X Y} (hP : P ∈ D.ends)
    (hQ : Q ∈ D.ends) (hne : P ≠ Q) (hPQ : D.pair P ≠ Q) (hv : ∀ k, HalfEdge.inner v k ∉ D.ends)
    (hQf : ∀ w k, Q ≠ .inner w k) :
    let G := graft D v P Q hP hQ hne hPQ hv hQf
    G.pair (.inner v 0) = P ∧ G.pair P = .inner v 0 ∧ G.pair (.inner v 1) = D.pair Q ∧
      G.pair (D.pair Q) = .inner v 1 ∧ G.pair (.inner v 2) = D.pair P ∧
      G.pair (D.pair P) = .inner v 2 ∧ G.pair Q = Q := by
  obtain ⟨hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, -⟩ := graft_facts D v hP hQ hne hPQ hv
  have hiP : ∀ k, HalfEdge.inner v k ≠ P := fun k h => hPi k h.symm
  have hiQ : ∀ k, HalfEdge.inner v k ≠ Q := fun k h => hQi k h.symm
  have hiA : ∀ k, HalfEdge.inner v k ≠ D.pair P := fun k h => hAi k h.symm
  have hiB : ∀ k, HalfEdge.inner v k ≠ D.pair Q := fun k h => hBi k h.symm
  have hs := And.intro hne.symm (And.intro hAP.symm (And.intro hBQ.symm
    (And.intro hBP.symm (And.intro hAB.symm hPQ.symm))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> show (if _ then _ else _) = _ <;>
    simp [hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hiP, hiQ, hiA, hiB, hne, hPQ, hs]

/-- An unused vertex name.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem exists_fresh (D : JacobiDiagram X Y) : ∃ v, ∀ k, HalfEdge.inner v k ∉ D.ends := by
  refine ⟨D.ends.sup fun e => match e with | .inner w _ => w + 1 | _ => 0, fun k h => ?_⟩
  exact Nat.not_succ_le_self _
    (Finset.le_sup (f := fun e : HalfEdge X Y => match e with | .inner w _ => w + 1 | _ => 0) h)

open Classical in
/-- STU for `graft`: for adjacent feet `p < q` of one component (no foot of `D` strictly
between), not partners, `graft D v p q = D − D'`, `D'` the diagram `D` with the two feet crossed.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isSTU_graft (D : JacobiDiagram X Y) (v : ℕ) (j : Fin X.circles ⊕ Fin X.arcs) {p q : ℕ}
    (hpq : p < q) (hP : .foot j p ∈ D.ends) (hQ : .foot j q ∈ D.ends)
    (hPQ : D.pair (.foot j p) ≠ .foot j q) (hv : ∀ k, HalfEdge.inner v k ∉ D.ends)
    (hgap : ∀ s, p < s → s < q → .foot j s ∉ D.ends) :
    IsSTU (graft D v (.foot j p) (.foot j q) hP hQ
        (fun h => absurd (HalfEdge.foot.inj h).2 hpq.ne) hPQ hv (fun _ _ => by simp)) D
      (permute (Equiv.swap (.foot j p) (.foot j q)) (swapFeet_keeps j j p q) D) := by
  have hne : (HalfEdge.foot j p : HalfEdge X Y) ≠ .foot j q :=
    fun h => absurd (HalfEdge.foot.inj h).2 hpq.ne
  obtain ⟨hPi, hQi, hAi, hBi, hAP, hBQ, hBP, hAB, hpi⟩ := graft_facts D v hP hQ hne hPQ hv
  set S := graft D v (.foot j p) (.foot j q) hP hQ hne hPQ hv (fun _ _ => by simp) with hSdef
  have hS1 : S.pair (.inner v 1) = D.pair (.foot j q) := by
    show (if _ then _ else _) = _
    simp
  have hS2 : S.pair (.inner v 2) = D.pair (.foot j p) := by
    show (if _ then _ else _) = _
    simp [hBi, fun k => (hBi k).symm]
  refine ⟨v, j, p, q, hpq, ?_, fun s hs1 hs2 hs => ?_, isRelabel_permute _ _ D, fun e => ?_⟩
  · show (if _ then _ else _) = _
    rw [if_pos rfl]
  · simp only [S, graft, Finset.mem_insert, Finset.mem_erase] at hs
    rcases hs with h | h | h | ⟨h, h'⟩
    · simp at h
    · simp at h
    · simp at h
    · rcases Nat.lt_or_ge s q with hl | hl
      · exact hgap s hs1 hl h'
      · exact h (by rw [show s = q by omega])
  rw [hS1, hS2, if_neg (hBi 2), if_neg (hBi 2)]
  by_cases e1 : e = .foot j p
  · rw [if_pos e1, e1]
  rw [if_neg e1]
  by_cases e2 : e = .foot j q
  · rw [if_pos e2, e2]
  rw [if_neg e2]
  by_cases e3 : ∃ k, e = .inner v k
  · obtain ⟨k, rfl⟩ := e3
    rw [if_pos ⟨k, rfl⟩, hpi]
  rw [if_neg e3]
  have e3' : ∀ k, e ≠ .inner v k := fun k h => e3 ⟨k, h⟩
  by_cases e4 : e = D.pair (.foot j q)
  · rw [if_pos e4, e4, D.pair_pair]
  rw [if_neg e4]
  by_cases e5 : e = D.pair (.foot j p)
  · rw [if_pos e5, e5, D.pair_pair]
  rw [if_neg e5, graft_pair_of_ne D v hP hQ hne hPQ hv _ e3' e1 e2 e5 e4]

open Classical in
/-- One step of the sliding: on a component `j`, a chord `c` with feet `t < t'` and no foot
between them, and the foot `f` at `r < t` just below it (no foot strictly between `r` and `t'`
but `t`). Then in `A(X ∪ Y)` the diagram equals the one with `c` at `(r, t)` and `f` at `t'`
(the feet renamed by the swaps of `r, t` and then of `t, t'`): STU on the two feet of `c`, the
two trivalent diagrams cancelling by AS and a renaming.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem slide_step (R : Type*) [CommRing R] (D : JacobiDiagram X Y)
    (j : Fin X.circles ⊕ Fin X.arcs) {r t t' : ℕ} (hrt : r < t) (htt : t < t')
    (hr : .foot j r ∈ D.ends) (hc : D.pair (.foot j t) = .foot j t')
    (hgap : ∀ s, r < s → s < t' → s ≠ t → .foot j s ∉ D.ends) :
    (Submodule.Quotient.mk (.single D 1) : JacobiSpace R X Y) =
      Submodule.Quotient.mk (.single (permute (Equiv.swap (.foot j t) (.foot j t'))
        (swapFeet_keeps j j t t') (permute (Equiv.swap (.foot j r) (.foot j t))
          (swapFeet_keeps j j r t) D)) 1) := by
  obtain ⟨v, hv⟩ := exists_fresh D
  have nrt : r ≠ t := hrt.ne
  have ntt : t ≠ t' := htt.ne
  have nrt' : r ≠ t' := by omega
  have hc' : D.pair (.foot j t') = .foot j t := by rw [← hc, D.pair_pair]
  have ht : HalfEdge.foot j t ∈ D.ends := by
    by_contra hn
    rw [(D.pair_eq_self _).2 hn] at hc
    exact ntt (HalfEdge.foot.inj hc).2
  have ht' : HalfEdge.foot j t' ∈ D.ends := hc ▸ pair_mem D ht
  set A := D.pair (.foot j r) with hAdef
  have hAA : D.pair A = .foot j r := D.pair_pair _
  have hAr : A ≠ .foot j r := pair_ne_self_of_mem D hr
  have hAt : A ≠ .foot j t := fun h => by
    have := hAA; rw [h, hc] at this; exact nrt' (HalfEdge.foot.inj this).2.symm
  have hAt' : A ≠ .foot j t' := fun h => by
    have := hAA; rw [h, hc'] at this; exact nrt (HalfEdge.foot.inj this).2.symm
  have hAi : ∀ k, A ≠ .inner v k := fun k h => hv k (h ▸ pair_mem D hr)
  have hpi : ∀ k, D.pair (.inner v k) = .inner v k := fun k => (D.pair_eq_self _).2 (hv k)
  have hne1 : (HalfEdge.foot j r : HalfEdge X Y) ≠ .foot j t :=
    fun h => absurd (HalfEdge.foot.inj h).2 nrt
  have hne2 : (HalfEdge.foot j t : HalfEdge X Y) ≠ .foot j t' :=
    fun h => absurd (HalfEdge.foot.inj h).2 ntt
  set U := permute (Equiv.swap (.foot j r) (.foot j t)) (swapFeet_keeps j j r t) D with hU
  have h1 := isSTU_graft D v j hrt hr ht hAt hv fun s h1 h2 => hgap s h1 (by omega) (by omega)
  set S := graft D v (.foot j r) (.foot j t) hr ht
    (fun h => absurd (HalfEdge.foot.inj h).2 hrt.ne) hAt hv (fun _ _ => by simp) with hS
  have sw_t : Equiv.swap (HalfEdge.foot j r : HalfEdge X Y) (.foot j t) (.foot j t) = .foot j r :=
    Equiv.swap_apply_right _ _
  have sw_t' : Equiv.swap (HalfEdge.foot j r : HalfEdge X Y) (.foot j t) (.foot j t') =
      .foot j t' := Equiv.swap_apply_of_ne_of_ne (fun h => nrt' (HalfEdge.foot.inj h).2.symm)
        (fun h => ntt (HalfEdge.foot.inj h).2.symm)
  have sw_A : Equiv.swap (HalfEdge.foot j r : HalfEdge X Y) (.foot j t) A = A :=
    Equiv.swap_apply_of_ne_of_ne hAr hAt
  have hUt : U.pair (.foot j t) = A := by
    rw [permute_pair, Equiv.symm_swap, sw_t, ← hAdef, sw_A]
  have hUt' : U.pair (.foot j t') = .foot j r := by
    rw [permute_pair, Equiv.symm_swap, sw_t', hc', Equiv.swap_apply_right]
  have hUtm : HalfEdge.foot j t ∈ U.ends := by
    rw [mem_permute, Equiv.symm_swap, sw_t]; exact hr
  have hUt'm : HalfEdge.foot j t' ∈ U.ends := by
    rw [mem_permute, Equiv.symm_swap, sw_t']; exact ht'
  have hUv : ∀ k, HalfEdge.inner v k ∉ U.ends := fun k => by
    rw [mem_permute, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    exact hv k
  have hUA : U.pair (.foot j t) ≠ .foot j t' := by rw [hUt]; exact hAt'
  have h2 := isSTU_graft U v j htt hUtm hUt'm hUA hUv fun s h1 h2 => by
    rw [mem_permute, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := (HalfEdge.foot.inj h).2; omega)
      (fun h => by have := (HalfEdge.foot.inj h).2; omega)]
    exact hgap s (by omega) h2 (by omega)
  set S₂ := graft U v (.foot j t) (.foot j t') hUtm hUt'm
    (fun h => absurd (HalfEdge.foot.inj h).2 htt.ne) hUA hUv (fun _ _ => by simp) with hS₂
  set S' := permute (Equiv.swap (.inner v 1) (.inner v 2)) (swapSlots_keeps v) S with hS'
  have h3 : IsAS S S' := ⟨v, by simp [S, graft], isRelabel_permute _ _ S⟩
  have h4 : IsIso S' S₂ := by
    obtain ⟨g0, gP, g1, gB, g2, gA, gQ⟩ := graft_pair D v hr ht
      (fun h => absurd (HalfEdge.foot.inj h).2 hrt.ne) hAt hv (fun _ _ => by simp)
    obtain ⟨k0, kP, k1, kB, k2, kA, kQ⟩ := graft_pair U v hUtm hUt'm
      (fun h => absurd (HalfEdge.foot.inj h).2 htt.ne) hUA hUv (fun _ _ => by simp)
    rw [hc] at g1 gB
    rw [hUt'] at k1 kB
    rw [hUt] at k2 kA
    rw [← hS] at g0 gP g1 gB g2 gA gQ
    rw [← hS₂] at k0 kP k1 kB k2 kA kQ
    have sw0 : Equiv.swap (HalfEdge.inner v 1 : HalfEdge X Y) (.inner v 2) (.inner v 0) =
        .inner v 0 := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    let ρ : Equiv.Perm (HalfEdge X Y) := Equiv.swap (.foot j t) (.foot j t') *
      (Equiv.swap (.inner v 0) (.inner v 1) * Equiv.swap (.inner v 1) (.inner v 2))
    have ρv : ∀ k, ρ (.inner v k) = .inner v (k + 1) := by
      intro k
      fin_cases k <;> simp [ρ, Equiv.swap_apply_def]
    have ρw : ∀ w k, w ≠ v → ρ (.inner w k) = .inner w k := by
      intro w k hw
      simp [ρ, Equiv.swap_apply_def, hw]
    have ρl : ∀ y n, ρ (.leg y n) = .leg y n := by
      intro y n
      simp [ρ, Equiv.swap_apply_def]
    have ρf : ∀ j' s, ρ (.foot j' s) =
        .foot j' (if j' = j then Equiv.swap t t' s else s) := by
      intro j' s
      by_cases hj : j' = j
      · subst hj
        simp [ρ, Equiv.swap_apply_def]
        split_ifs <;> simp_all
      · simp [ρ, Equiv.swap_apply_def, hj]
    have ρr : ρ (.foot j r) = .foot j r := by
      rw [ρf, if_pos rfl, Equiv.swap_apply_of_ne_of_ne nrt nrt']
    have ρt : ρ (.foot j t) = .foot j t' := by rw [ρf, if_pos rfl, Equiv.swap_apply_left]
    have ρt' : ρ (.foot j t') = .foot j t := by rw [ρf, if_pos rfl, Equiv.swap_apply_right]
    have sw : ∀ e : HalfEdge X Y, (∀ k, e ≠ .inner v k) →
        Equiv.swap (HalfEdge.inner v 1 : HalfEdge X Y) (.inner v 2) e = e :=
      fun e he => Equiv.swap_apply_of_ne_of_ne (he 1) (he 2)
    have swF : ∀ j' s, Equiv.swap (HalfEdge.inner v 1 : HalfEdge X Y) (.inner v 2)
        (.foot j' s) = .foot j' s := fun j' s => sw _ fun k => by simp
    have ρA : ρ A = A := by
      simp only [ρ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (hAi 1) (hAi 2), Equiv.swap_apply_of_ne_of_ne (hAi 0)
        (hAi 1), Equiv.swap_apply_of_ne_of_ne hAt hAt']
    have hmem : ∀ s, HalfEdge.foot j s ∈ S'.ends → s ≤ r ∨ t' ≤ s := by
      intro s hs
      rw [mem_permute, Equiv.symm_swap, swF] at hs
      simp only [S, graft, Finset.mem_insert, Finset.mem_erase] at hs
      rcases hs with h | h | h | ⟨h, h'⟩
      · simp at h
      · simp at h
      · simp at h
      · by_contra hn
        exact hgap s (by omega) (by omega) (fun e => h (by rw [e])) h'
    have mono : ∀ s u, HalfEdge.foot j s ∈ S'.ends → HalfEdge.foot j u ∈ S'.ends → s < u →
        Equiv.swap t t' s < Equiv.swap t t' u := by
      intro s u hs hu hsu
      have e1 := hmem s hs
      have e2 := hmem u hu
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega
    refine ⟨ρ, fun e => ?_, fun w => ?_, fun y n => ⟨n, ρl y n⟩,
      fun j' s => if j' = j then Equiv.swap t t' s else s, ρf, fun a s u hs hu hsu => ?_,
      fun j' s t₀ u hs ht₀ hu h1 h2 => ?_⟩
    · rw [permute_pair, Equiv.symm_swap]
      by_cases e0 : e = .inner v 0
      · subst e0
        rw [ρv, sw0, g0, swF, ρr]
        exact k1
      by_cases e1 : e = .inner v 1
      · subst e1
        rw [ρv, Equiv.swap_apply_left, g2, sw _ hAi, ρA]
        exact k2
      by_cases e2 : e = .inner v 2
      · subst e2
        rw [ρv, Equiv.swap_apply_right, g1, swF, ρt']
        exact k0
      have ei : ∀ k, e ≠ .inner v k := fun k => by
        fin_cases k
        · exact e0
        · exact e1
        · exact e2
      rw [sw e ei]
      by_cases er : e = .foot j r
      · subst er
        rw [gP, sw0, ρv, ρr]
        exact kB
      by_cases et : e = .foot j t
      · subst et
        rw [gQ, swF, ρt]
        exact kQ
      by_cases et' : e = .foot j t'
      · subst et'
        rw [gB, Equiv.swap_apply_left, ρv, ρt']
        exact kP
      by_cases eA : e = A
      · rw [eA, gA, Equiv.swap_apply_right, ρv, ρA]
        exact kA
      have ρe : ρ e = e := by
        simp only [ρ, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (ei 1) (ei 2), Equiv.swap_apply_of_ne_of_ne (ei 0)
          (ei 1), Equiv.swap_apply_of_ne_of_ne et et']
      have pe : ∀ y, e ≠ D.pair y → D.pair e ≠ y := fun y h h' => h ((pair_eq_iff D).1 h')
      have di : ∀ k, D.pair e ≠ .inner v k := fun k => pe _ (by rw [hpi]; exact ei k)
      have dt : D.pair e ≠ .foot j t := pe _ (by rw [hc]; exact et')
      have dt' : D.pair e ≠ .foot j t' := pe _ (by rw [hc']; exact et)
      have dr : D.pair e ≠ .foot j r := pe _ eA
      rw [graft_pair_of_ne D v hr ht _ hAt hv _ ei er et eA (by rw [hc]; exact et'), ρe,
        graft_pair_of_ne U v hUtm hUt'm _ hUA hUv _ ei et et' (by rw [hUt]; exact eA)
          (by rw [hUt']; exact er), sw _ di]
      rw [permute_pair, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne er et,
        Equiv.swap_apply_of_ne_of_ne dr dt]
      simp only [ρ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (di 1) (di 2), Equiv.swap_apply_of_ne_of_ne (di 0)
        (di 1), Equiv.swap_apply_of_ne_of_ne dt dt']
    · by_cases hw : w = v
      · subst hw
        exact ⟨w, 1, ρv⟩
      · exact ⟨w, 0, fun k => by rw [ρw w k hw, add_zero]⟩
    · by_cases ha : (Sum.inr a : Fin X.circles ⊕ Fin X.arcs) = j
      · simp only [if_pos ha]
        rw [ha] at hs hu
        exact mono s u hs hu hsu
      · simp only [if_neg ha]
        exact hsu
    · by_cases hj : j' = j
      · simp only [if_pos hj]
        rw [hj] at hs ht₀ hu
        exact Or.inl ⟨mono s t₀ hs ht₀ h1, mono t₀ u ht₀ hu h2⟩
      · simp only [if_neg hj]
        exact Or.inl ⟨h1, h2⟩
  have key : (Finsupp.single D 1 : JacobiDiagram X Y →₀ R) - .single
      (permute (Equiv.swap (.foot j t) (.foot j t')) (swapFeet_keeps j j t t') U) 1 =
      (.single S 1 + .single S' 1) - (.single S' 1 - .single S₂ 1) -
        (.single S 1 - .single D 1 + .single U 1) -
        (.single S₂ 1 - .single U 1 + .single (permute (Equiv.swap (.foot j t) (.foot j t'))
          (swapFeet_keeps j j t t') U) 1) := by abel
  refine (Submodule.Quotient.eq _).2 ?_
  rw [key]
  refine sub_mem (sub_mem (sub_mem ?_ ?_) ?_) ?_ <;> refine Submodule.subset_span ?_
  · exact Relator.as rfl h3
  · exact Relator.iso h4
  · exact Relator.stu h1
  · exact Relator.stu h2

open Classical in
/-- Removing a chord (its two feet `t`, `t'` on `j`) leaves a union of components.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isUnionOfComponents_removeChord (D : JacobiDiagram X Y)
    (j : Fin X.circles ⊕ Fin X.arcs) {t t' : ℕ} (hc : D.pair (.foot j t) = .foot j t') :
    D.IsUnionOfComponents (D.ends \ {HalfEdge.foot j t, HalfEdge.foot j t'}) := by
  refine ⟨Finset.sdiff_subset, fun e he => ?_, fun v k k' hv => ?_⟩
  · simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at he ⊢
    refine ⟨pair_mem D he.1, fun h => he.2.2 ?_, fun h => he.2.1 ?_⟩
    · rw [(pair_eq_iff D).1 h, hc]
    · rw [(pair_eq_iff D).1 h, ← hc, D.pair_pair]
  · simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv ⊢
    exact ⟨D.inner_mem v k k' hv.1, by simp, by simp⟩

open Classical in
/-- `D` with the chord whose feet are `t`, `t'` on the component `j` taken out.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def removeChord (D : JacobiDiagram X Y) (j : Fin X.circles ⊕ Fin X.arcs) (t t' : ℕ)
    (hc : D.pair (.foot j t) = .foot j t') : JacobiDiagram X Y :=
  D.restrict (D.ends \ {HalfEdge.foot j t, HalfEdge.foot j t'})
    (isUnionOfComponents_removeChord D j hc)

open Classical in
/-- The half-edges of `removeChord`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem mem_removeChord {D : JacobiDiagram X Y} {j : Fin X.circles ⊕ Fin X.arcs} {t t' : ℕ}
    {hc : D.pair (.foot j t) = .foot j t'} {e : HalfEdge X Y} :
    e ∈ (removeChord D j t t' hc).ends ↔ e ∈ D.ends ∧ e ≠ .foot j t ∧ e ≠ .foot j t' := by
  show e ∈ D.ends \ {HalfEdge.foot j t, HalfEdge.foot j t'} ↔ _
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]

open Classical in
/-- The pairing of `removeChord` on its half-edges is that of `D`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem removeChord_pair {D : JacobiDiagram X Y} {j : Fin X.circles ⊕ Fin X.arcs} {t t' : ℕ}
    {hc : D.pair (.foot j t) = .foot j t'} {e : HalfEdge X Y}
    (he : e ∈ (removeChord D j t t' hc).ends) : (removeChord D j t t' hc).pair e = D.pair e :=
  if_pos he

open Classical in
/-- The positions on the interval `a` moved by a permutation `g` of `ℕ`; every other half-edge
stays.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def arcPerm (a : Fin X.arcs) (g : Equiv.Perm ℕ) : Equiv.Perm (HalfEdge X Y) where
  toFun e := match e with
    | .foot j s => if j = .inr a then .foot j (g s) else .foot j s
    | e => e
  invFun e := match e with
    | .foot j s => if j = .inr a then .foot j (g.symm s) else .foot j s
    | e => e
  left_inv e := by
    cases e with
    | inner v k => rfl
    | leg y n => rfl
    | foot j s => by_cases h : j = .inr a <;> simp [h]
  right_inv e := by
    cases e with
    | inner v k => rfl
    | leg y n => rfl
    | foot j s => by_cases h : j = .inr a <;> simp [h]

/-- `arcPerm` on a foot.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem arcPerm_foot (a : Fin X.arcs) (g : Equiv.Perm ℕ) (j : Fin X.circles ⊕ Fin X.arcs)
    (s : ℕ) : arcPerm (Y := Y) a g (.foot j s) = .foot j (if j = .inr a then g s else s) := by
  by_cases h : j = .inr a <;> simp [arcPerm, h]

open Classical in
/-- The bottom case of the sliding: if no foot of the interval `a` lies below the upper foot `t'`
of the chord `(t, t')` but `t`, then `D` is a renaming of `θ_a · (D without the chord)`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isIso_insertTheta_removeChord (D : JacobiDiagram X Y) (a : Fin X.arcs) {t t' : ℕ}
    (htt : t < t') (hc : D.pair (.foot (.inr a) t) = .foot (.inr a) t')
    (hlow : ∀ s, s < t' → s ≠ t → .foot (.inr a) s ∉ D.ends) :
    IsIso (ThetaInsertion.insertTheta a (removeChord D (.inr a) t t' hc)) D := by
  set E := removeChord D (.inr a) t t' hc with hE
  set T := ThetaInsertion.insertTheta a E with hT
  obtain ⟨N, hN⟩ : ∃ N, ∀ s, HalfEdge.foot (.inr a) s ∈ D.ends → s < N := by
    refine ⟨D.ends.sup fun e => match e with | .foot _ s => s + 1 | _ => 0, fun s hs => ?_⟩
    exact Nat.lt_of_succ_le
      (Finset.le_sup (f := fun e : HalfEdge X Y => match e with | .foot _ s => s + 1 | _ => 0) hs)
  have hEa : ∀ s, HalfEdge.foot (.inr a) s ∈ E.ends → t' < s := by
    intro s hs
    rw [mem_removeChord] at hs
    by_contra hn
    exact hlow s (by
      rcases Nat.lt_or_ge s t' with h | h
      · exact h
      · exact absurd (le_antisymm (not_lt.1 hn) h ▸ rfl) hs.2.2) (fun h => hs.2.1 (h ▸ rfl)) hs.1
  let F : Finset ℕ := (Finset.range (N + 2)).filter fun u =>
    u < 2 ∨ HalfEdge.foot (.inr a) (u - 2) ∈ E.ends
  let φ : ℕ → ℕ := fun u => if u = 0 then t else if u = 1 then t' else u - 2
  have hinj : Set.InjOn φ F := by
    intro u hu w hw h
    simp only [F, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hu hw
    have a1 : u < 2 ∨ t' < u - 2 := hu.2.imp id (hEa _)
    have a2 : w < 2 ∨ t' < w - 2 := hw.2.imp id (hEa _)
    simp only [φ] at h
    split_ifs at h <;> omega
  set g := JacobiDiagram.extendPerm F φ with hg
  have gF : ∀ u ∈ F, g u = φ u := fun u hu => JacobiDiagram.extendPerm_apply hinj hu
  have hFE : ∀ s, HalfEdge.foot (.inr a) s ∈ E.ends → s + 2 ∈ F := fun s hs => by
    have := hN s (mem_removeChord.1 hs).1
    simp only [F, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Or.inr (by simpa using hs)⟩
  have g0 : g 0 = t := (gF 0 (by simp [F])).trans (by simp [φ])
  have g1 : g 1 = t' := (gF 1 (by simp [F])).trans (by simp [φ])
  have gs : ∀ s, HalfEdge.foot (.inr a) s ∈ E.ends → g (s + 2) = s := fun s hs => by
    rw [gF _ (hFE s hs)]; simp [φ]
  set σ : Equiv.Perm (HalfEdge X Y) := arcPerm a g with hσ
  have σshift : ∀ x ∈ E.ends, σ (ThetaInsertion.shift a x) = x := by
    intro x hx
    cases x with
    | inner v k => rfl
    | leg y n => rfl
    | foot j s =>
      rw [ThetaInsertion.shift_foot, arcPerm_foot]
      by_cases hj : j = .inr a
      · subst hj
        simp only [ThetaInsertion.shiftPos, if_true]
        rw [gs s hx]
      · simp [ThetaInsertion.shiftPos, hj]
  have memT : ∀ u, HalfEdge.foot (.inr a) u ∈ T.ends → u ∈ F := by
    intro u hu
    by_cases hu2 : u < 2
    · simp only [F, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, Or.inl hu2⟩
    · have : HalfEdge.foot (Y := Y) (.inr a) u =
          ThetaInsertion.shift a (.foot (.inr a) (u - 2)) := by
        rw [ThetaInsertion.shift_foot]; simp only [ThetaInsertion.shiftPos, if_true]
        congr 1; omega
      rw [this, ThetaInsertion.shift_mem_insertTheta] at hu
      have := hFE _ hu
      rwa [show u - 2 + 2 = u by omega] at this
  have mono : ∀ u w, HalfEdge.foot (.inr a) u ∈ T.ends → HalfEdge.foot (.inr a) w ∈ T.ends →
      u < w → g u < g w := by
    intro u w hu hw huw
    have fu := memT u hu
    have fw := memT w hw
    rw [gF u fu, gF w fw]
    simp only [F, Finset.mem_filter, Finset.mem_range] at fu fw
    have a1 : u < 2 ∨ t' < u - 2 := fu.2.imp id (hEa _)
    have a2 : w < 2 ∨ t' < w - 2 := fw.2.imp id (hEa _)
    simp only [φ]
    split_ifs <;> omega
  refine ⟨σ, fun e => ?_, fun v => ⟨v, 0, fun k => by rw [add_zero]; rfl⟩, fun y n => ⟨n, rfl⟩,
    fun j u => if j = .inr a then g u else u, fun j u => arcPerm_foot a g j u,
    fun a' u w hu hw huw => ?_, fun j u w z hu hw hz h1 h2 => ?_⟩
  · by_cases e0 : e = .foot (.inr a) 0
    · subst e0
      rw [show T.pair (.foot (.inr a) 0) = .foot (.inr a) 1 by simp [T, ThetaInsertion.insertTheta],
        arcPerm_foot, arcPerm_foot, if_pos rfl, if_pos rfl, g0, g1, hc]
    by_cases e1 : e = .foot (.inr a) 1
    · subst e1
      rw [show T.pair (.foot (.inr a) 1) = .foot (.inr a) 0 by simp [T, ThetaInsertion.insertTheta],
        arcPerm_foot, arcPerm_foot, if_pos rfl, if_pos rfl, g0, g1, ← hc, D.pair_pair]
    obtain ⟨e₀, rfl⟩ : ∃ e₀, e = ThetaInsertion.shift a e₀ :=
      ⟨_, (ThetaInsertion.shift_unshift a e e0 e1).symm⟩
    rw [ThetaInsertion.insertTheta_pair_shift]
    by_cases he : e₀ ∈ E.ends
    · rw [σshift _ he, σshift _ (pair_mem E he), removeChord_pair he]
    · rw [(E.pair_eq_self _).2 he]
      apply (D.pair_eq_self _).2
      intro hm
      cases e₀ with
      | inner v k => exact he (mem_removeChord.2 ⟨hm, by simp, by simp⟩)
      | leg y n => exact he (mem_removeChord.2 ⟨hm, by simp, by simp⟩)
      | foot j s =>
        rw [ThetaInsertion.shift_foot, arcPerm_foot] at hm
        by_cases hj : j = .inr a
        · subst hj
          simp only [ThetaInsertion.shiftPos, if_true] at hm
          set p := g (s + 2) with hp
          by_cases pt : p = t
          · rw [← g0] at pt; exact absurd (g.injective pt) (by omega)
          by_cases pt' : p = t'
          · rw [← g1] at pt'; exact absurd (g.injective pt') (by omega)
          have hpE : HalfEdge.foot (.inr a) p ∈ E.ends :=
            mem_removeChord.2 ⟨hm, fun h => pt (HalfEdge.foot.inj h).2,
              fun h => pt' (HalfEdge.foot.inj h).2⟩
          have h2 := g.injective ((gs p hpE).trans hp)
          have hps : p = s := by omega
          exact he (hps ▸ hpE)
        · simp only [ThetaInsertion.shiftPos, hj, if_false] at hm
          exact he (mem_removeChord.2 ⟨hm, fun h => hj (HalfEdge.foot.inj h).1,
            fun h => hj (HalfEdge.foot.inj h).1⟩)
  · by_cases ha : (Sum.inr a' : Fin X.circles ⊕ Fin X.arcs) = .inr a
    · simp only [if_pos ha]
      rw [ha] at hu hw
      exact mono u w hu hw huw
    · simp only [if_neg ha]
      exact huw
  · by_cases hj : j = .inr a
    · simp only [if_pos hj]
      rw [hj] at hu hw hz
      exact Or.inl ⟨mono u w hu hw h1, mono w z hw hz h2⟩
    · simp only [if_neg hj]
      exact Or.inl ⟨h1, h2⟩

open Classical in
/-- After one step of the sliding (`slide_step`), the chord sits at `(r, t)`: its feet are
partners.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem slide_step_pair (D : JacobiDiagram X Y) (j : Fin X.circles ⊕ Fin X.arcs) {r t t' : ℕ}
    (hrt : r < t) (htt : t < t') (hc : D.pair (.foot j t) = .foot j t') :
    (permute (Equiv.swap (.foot j t) (.foot j t')) (swapFeet_keeps j j t t')
      (permute (Equiv.swap (.foot j r) (.foot j t)) (swapFeet_keeps j j r t) D)).pair
        (.foot j r) = .foot j t := by
  have nrt' : r ≠ t' := by omega
  rw [permute_pair, permute_pair, Equiv.symm_swap, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne (fun h => hrt.ne (HalfEdge.foot.inj h).2)
      (fun h => nrt' (HalfEdge.foot.inj h).2), Equiv.swap_apply_left, hc,
    Equiv.swap_apply_of_ne_of_ne (fun h => nrt' (HalfEdge.foot.inj h).2.symm)
      (fun h => htt.ne (HalfEdge.foot.inj h).2.symm), Equiv.swap_apply_right]

open Classical in
/-- After one step of the sliding, the diagram without the chord is a renaming of the one
before (the foot at `r` moved to `t'`, where nothing lies between).

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isIso_removeChord_step (D : JacobiDiagram X Y) (j : Fin X.circles ⊕ Fin X.arcs)
    {r t t' : ℕ} (hrt : r < t) (htt : t < t') (hc : D.pair (.foot j t) = .foot j t')
    (hgap : ∀ s, r < s → s < t' → s ≠ t → .foot j s ∉ D.ends) :
    IsIso (removeChord D j t t' hc)
      (removeChord (permute (Equiv.swap (.foot j t) (.foot j t')) (swapFeet_keeps j j t t')
        (permute (Equiv.swap (.foot j r) (.foot j t)) (swapFeet_keeps j j r t) D)) j r t
          (slide_step_pair D j hrt htt hc)) := by
  set D₂ := permute (Equiv.swap (.foot j t) (.foot j t')) (swapFeet_keeps j j t t')
    (permute (Equiv.swap (.foot j r) (.foot j t)) (swapFeet_keeps j j r t) D) with hD₂
  set E := removeChord D j t t' hc with hE
  set E₂ := removeChord D₂ j r t (slide_step_pair D j hrt htt hc) with hE₂
  have nrt : r ≠ t := hrt.ne
  have ntt : t ≠ t' := htt.ne
  have nrt' : r ≠ t' := by omega
  set s1 := Equiv.swap (HalfEdge.foot j r : HalfEdge X Y) (.foot j t) with hs1
  set s2 := Equiv.swap (HalfEdge.foot j t : HalfEdge X Y) (.foot j t') with hs2
  set σ := Equiv.swap (HalfEdge.foot j r : HalfEdge X Y) (.foot j t') with hσ
  have mem2 : ∀ e, e ∈ D₂.ends ↔ s1 (s2 e) ∈ D.ends := fun e => by
    rw [hD₂, mem_permute, mem_permute, Equiv.symm_swap, Equiv.symm_swap]
  have pair2 : ∀ e, D₂.pair e = s2 (s1 (D.pair (s1 (s2 e)))) := fun e => by
    rw [hD₂, permute_pair, permute_pair, Equiv.symm_swap, Equiv.symm_swap]
  have fne : ∀ {p q : ℕ}, p ≠ q → (HalfEdge.foot j p : HalfEdge X Y) ≠ .foot j q :=
    fun h h' => h (HalfEdge.foot.inj h').2
  have K : ∀ e, e ≠ .foot j t → e ≠ .foot j t' → s1 (s2 (σ e)) = e := by
    intro e h1 h2
    by_cases h0 : e = .foot j r
    · subst h0
      rw [hσ, Equiv.swap_apply_left, hs2, Equiv.swap_apply_right, hs1, Equiv.swap_apply_right]
    · rw [hσ, Equiv.swap_apply_of_ne_of_ne h0 h2, hs2, Equiv.swap_apply_of_ne_of_ne h1 h2, hs1,
        Equiv.swap_apply_of_ne_of_ne h0 h1]
  have K' : ∀ e, e ≠ .foot j t → e ≠ .foot j t' → s2 (s1 e) = σ e := by
    intro e h1 h2
    conv_lhs => rw [← K e h1 h2]
    rw [Equiv.swap_apply_self, Equiv.swap_apply_self]
  have σt : σ (.foot j t) = .foot j t :=
    Equiv.swap_apply_of_ne_of_ne (fne nrt).symm (fne ntt)
  have memE : ∀ s, HalfEdge.foot j s ∈ E.ends → s ≤ r ∨ t' < s := by
    intro s hs
    rw [mem_removeChord] at hs
    by_contra hn
    rcases Nat.lt_or_ge s t' with h | h
    · exact hgap s (by omega) h (fun e => hs.2.1 (by rw [e])) hs.1
    · exact hs.2.2 (by rw [show s = t' by omega])
  have mono : ∀ s u, HalfEdge.foot j s ∈ E.ends → HalfEdge.foot j u ∈ E.ends → s < u →
      Equiv.swap r t' s < Equiv.swap r t' u := by
    intro s u hs hu hsu
    have e1 := memE s hs
    have e2 := memE u hu
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  refine ⟨σ, fun e => ?_, fun v => ⟨v, 0, fun k => ?_⟩, fun y n => ⟨n, ?_⟩,
    fun j' s => if j' = j then Equiv.swap r t' s else s, fun j' s => ?_,
    fun a s u hs hu hsu => ?_, fun j' s u w hs hu hw h1 h2 => ?_⟩
  · by_cases he : e ∈ E.ends
    · obtain ⟨heD, het, het'⟩ := mem_removeChord.1 he
      have hy := pair_mem E he
      rw [removeChord_pair he] at hy
      obtain ⟨-, hyt, hyt'⟩ := mem_removeChord.1 hy
      have hσE : σ e ∈ E₂.ends := by
        refine mem_removeChord.2 ⟨(mem2 _).2 (by rw [K e het het']; exact heD), fun h => ?_,
          fun h => ?_⟩
        · apply het'
          rw [← Equiv.swap_apply_self (HalfEdge.foot j r) (.foot j t') e, ← hσ, h, hσ,
            Equiv.swap_apply_left]
        · apply het
          rw [← Equiv.swap_apply_self (HalfEdge.foot j r) (.foot j t') e, ← hσ, h, σt]
      rw [removeChord_pair hσE, removeChord_pair he, pair2, K e het het', K' _ hyt hyt']
    · rw [(E.pair_eq_self _).2 he]
      apply (E₂.pair_eq_self _).2
      intro hm
      obtain ⟨hmD, hmr, hmt⟩ := mem_removeChord.1 hm
      have h1 : e ≠ .foot j t := fun h => hmt (by rw [h, σt])
      have h2 : e ≠ .foot j t' := fun h => hmr (by rw [h, hσ, Equiv.swap_apply_right])
      rw [mem2, K e h1 h2] at hmD
      exact he (mem_removeChord.2 ⟨hmD, h1, h2⟩)
  · rw [add_zero, hσ]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  · rw [hσ]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  · by_cases hj : j' = j
    · subst hj
      simp only [hσ, Equiv.swap_apply_def, if_true, HalfEdge.foot.injEq, true_and]
      split_ifs <;> simp_all
    · simp [hσ, Equiv.swap_apply_def, hj]
  · by_cases ha : (Sum.inr a : Fin X.circles ⊕ Fin X.arcs) = j
    · simp only [if_pos ha]
      rw [ha] at hs hu
      exact mono s u hs hu hsu
    · simp only [if_neg ha]
      exact hsu
  · by_cases hj : j' = j
    · simp only [if_pos hj]
      rw [hj] at hs hu hw
      exact Or.inl ⟨mono s u hs hu h1, mono u w hu hw h2⟩
    · simp only [if_neg hj]
      exact Or.inl ⟨h1, h2⟩

open Classical in
/-- The sliding, by induction on the number of feet of `a` below the chord.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem slide_aux (R : Type*) [CommRing R] (a : Fin X.arcs) (n : ℕ) :
    ∀ (D : JacobiDiagram X Y) (t t' : ℕ) (htt : t < t')
      (hc : D.pair (.foot (.inr a) t) = .foot (.inr a) t')
      (_ : ∀ s, t < s → s < t' → .foot (.inr a) s ∉ D.ends),
      ((Finset.range t).filter fun s => HalfEdge.foot (.inr a) s ∈ D.ends).card = n →
      (Submodule.Quotient.mk (.single D 1) : JacobiSpace R X Y) =
        JacobiSpace.insertTheta R a
          (Submodule.Quotient.mk (.single (removeChord D (.inr a) t t' hc) 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D t t' htt hc hgap hn
  by_cases h0 : ((Finset.range t).filter fun s => HalfEdge.foot (.inr a) s ∈ D.ends) = ∅
  · have hlow : ∀ s, s < t' → s ≠ t → HalfEdge.foot (.inr a) s ∉ D.ends := by
      intro s hs hst hm
      rcases Nat.lt_or_gt_of_ne hst with h | h
      · have : s ∈ (Finset.range t).filter fun s => HalfEdge.foot (.inr a) s ∈ D.ends :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 h, hm⟩
        rw [h0] at this
        exact Finset.notMem_empty _ this
      · exact hgap s h hs hm
    rw [JacobiSpace.insertTheta_mk]
    exact ((Submodule.Quotient.eq _).2 (Submodule.subset_span
      (Relator.iso (isIso_insertTheta_removeChord D a htt hc hlow)))).symm
  · have hne := Finset.nonempty_iff_ne_empty.2 h0
    set r := ((Finset.range t).filter fun s => HalfEdge.foot (.inr a) s ∈ D.ends).max' hne
      with hrdef
    have hrm := Finset.max'_mem _ hne
    rw [← hrdef, Finset.mem_filter, Finset.mem_range] at hrm
    obtain ⟨hrt, hr⟩ := hrm
    have hmax : ∀ s, s < t → HalfEdge.foot (.inr a) s ∈ D.ends → s ≤ r := fun s hs hm =>
      Finset.le_max' _ s (Finset.mem_filter.2 ⟨Finset.mem_range.2 hs, hm⟩)
    have hgap' : ∀ s, r < s → s < t' → s ≠ t → HalfEdge.foot (.inr a) s ∉ D.ends := by
      intro s h1 h2 h3 hm
      rcases Nat.lt_or_gt_of_ne h3 with h | h
      · exact absurd (hmax s h hm) (by omega)
      · exact hgap s h h2 hm
    rw [slide_step R D (.inr a) hrt htt hr hc hgap']
    set D₂ := permute (Equiv.swap (.foot (.inr a) t) (.foot (.inr a) t'))
      (swapFeet_keeps (.inr a) (.inr a) t t') (permute (Equiv.swap (.foot (.inr a) r)
        (.foot (.inr a) t)) (swapFeet_keeps (.inr a) (.inr a) r t) D) with hD₂
    have mem2 : ∀ s, s ≠ r → s ≠ t → s ≠ t' →
        (HalfEdge.foot (.inr a) s ∈ D₂.ends ↔ HalfEdge.foot (.inr a) s ∈ D.ends) := by
      intro s h1 h2 h3
      rw [hD₂, mem_permute, mem_permute, Equiv.symm_swap, Equiv.symm_swap,
        Equiv.swap_apply_of_ne_of_ne (fun h => h2 (HalfEdge.foot.inj h).2)
          (fun h => h3 (HalfEdge.foot.inj h).2),
        Equiv.swap_apply_of_ne_of_ne (fun h => h1 (HalfEdge.foot.inj h).2)
          (fun h => h2 (HalfEdge.foot.inj h).2)]
    have hgap₂ : ∀ s, r < s → s < t → HalfEdge.foot (.inr a) s ∉ D₂.ends := fun s h1 h2 => by
      rw [mem2 s (by omega) (by omega) (by omega)]
      exact hgap' s h1 (by omega) (by omega)
    have hlt : ((Finset.range r).filter fun s => HalfEdge.foot (.inr a) s ∈ D₂.ends).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hs ⊢
        exact ⟨by omega, (mem2 s (by omega) (by omega) (by omega)).1 hs.2⟩
      · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_range.2 hrt, hr⟩)
        rw [Finset.mem_filter, Finset.mem_range] at this
        omega
    rw [ih _ hlt D₂ r t hrt (slide_step_pair D (.inr a) hrt htt hc) hgap₂ rfl]
    congr 1
    exact ((Submodule.Quotient.eq _).2 (Submodule.subset_span
      (Relator.iso (isIso_removeChord_step D (.inr a) hrt htt hc hgap')))).symm

/-- The sliding of an isolated chord: in `A(X ∪ Y)` a diagram with a chord `(t, t')` on the
interval `a`, no foot of `a` between its feet, is `θ_a · (the diagram without that chord)`, the
isolated chord put at the start of `a`. So the product `Θ · D` does not depend on the place of
`Θ` on the interval.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem slide (R : Type*) [CommRing R] (a : Fin X.arcs) (D : JacobiDiagram X Y) {t t' : ℕ}
    (htt : t < t') (hc : D.pair (.foot (.inr a) t) = .foot (.inr a) t')
    (hgap : ∀ s, t < s → s < t' → .foot (.inr a) s ∉ D.ends) :
    (Submodule.Quotient.mk (.single D 1) : JacobiSpace R X Y) =
      JacobiSpace.insertTheta R a
        (Submodule.Quotient.mk (.single (removeChord D (.inr a) t t' hc) 1)) :=
  slide_aux R a _ D t t' htt hc hgap rfl

/-- In a monoid, a product of powers of pairwise commuting elements, one exponent raised by one,
is the product times that element.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem list_prod_pow_add_ite {M ι : Type*} [Monoid M] [DecidableEq ι] (F : ι → M)
    (hF : ∀ a b, Commute (F a) (F b)) (e : ι → ℕ) (a : ι) :
    ∀ l : List ι, l.Nodup → (l.map fun b => F b ^ (e b + if b = a then 1 else 0)).prod =
      (l.map fun b => F b ^ e b).prod * if a ∈ l then F a else 1
  | [], _ => by simp
  | b :: l, h => by
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 h
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      list_prod_pow_add_ite F hF e a l hl]
    by_cases hba : b = a
    · subst hba
      have hcomm : Commute (F b) (l.map fun c => F c ^ e c).prod :=
        Commute.list_prod_right _ _ fun x hx => by
          obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
          exact (hF b c).pow_right _
      rw [if_pos rfl, if_neg hb, if_pos (by simp), mul_one, pow_succ, mul_assoc, hcomm.eq,
        ← mul_assoc]
    · rw [if_neg hba, add_zero, mul_assoc]
      congr 2
      simp [List.mem_cons, Ne.symm hba]

end JacobiDiagram.ChordSlide

namespace JacobiSpace

/-- Isolated chords put on two intervals commute, as operators on `A(X ∪ Y)`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem insertTheta_comm (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (a b : Fin X.arcs) : insertTheta (Y := Y) R a * insertTheta R b =
      insertTheta R b * insertTheta R a := by
  by_cases hab : a = b
  · rw [hab]
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lsingle_apply,
    Module.End.mul_apply, insertTheta_mk, JacobiDiagram.ThetaInsertion.insertTheta_comm a b hab]

/-- `θ^s` on `A(X ∪ Y)` followed by one more `θ_a` is `θ^{s + e_a}`: inserting the monomial
`s + e_a` equals the product of inserting `s` and inserting `θ_a`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem insertMonomial_add_single (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (s : (Fin X.circles ⊕ Fin X.arcs) →₀ ℕ) (a : Fin X.arcs) :
    insertMonomial (Y := Y) R (s + Finsupp.single (.inr a) 1) =
      insertMonomial R s * insertTheta R a := by
  classical
  have key := JacobiDiagram.ChordSlide.list_prod_pow_add_ite (fun b => insertTheta (Y := Y) R b)
    (fun a b => insertTheta_comm R a b) (fun b => s (.inr b)) a (List.finRange X.arcs)
    (List.nodup_finRange _)
  rw [if_pos (List.mem_finRange a)] at key
  unfold insertMonomial
  rw [← key]
  congr 2
  funext b
  congr 1
  rw [Finsupp.add_apply, Finsupp.single_apply]
  congr 1
  by_cases h : b = a
  · simp [h]
  · rw [if_neg (fun h' => h (Sum.inr_injective h').symm), if_neg h]

open scoped TensorProduct in
/-- The action of a monomial: `c θ^s ⊗ y ↦ c • θ^s · y`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem thetaAction_monomial (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (s : (Fin X.circles ⊕ Fin X.arcs) →₀ ℕ) (c : R) (y : JacobiSpace R X Y) :
    thetaAction R X Y (MvPolynomial.monomial s c ⊗ₜ y) = c • insertMonomial R s y := by
  have hm : MvPolynomial.monomial s c = c • MvPolynomial.monomial s (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [thetaAction, TensorProduct.lift.tmul, hm, map_smul,
    ← congrFun (MvPolynomial.coe_basisMonomials _ R) s, Module.Basis.constr_basis]
  rfl

open scoped TensorProduct in
/-- Multiplying the weight by `θ_a` is inserting `θ_a` into the diagram:
`act(θ_a q ⊗ y) = act(q ⊗ θ_a · y)`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem thetaAction_X_mul (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (a : Fin X.arcs) (q : MvPolynomial (Fin X.circles ⊕ Fin X.arcs) R) (y : JacobiSpace R X Y) :
    thetaAction R X Y ((MvPolynomial.X (.inr a) * q) ⊗ₜ y) =
      thetaAction R X Y (q ⊗ₜ insertTheta R a y) := by
  induction q using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm, thetaAction_monomial,
      thetaAction_monomial, insertMonomial_add_single, Module.End.mul_apply]
  | add p q hp hq =>
    rw [mul_add, TensorProduct.add_tmul, map_add, hp, hq, TensorProduct.add_tmul, map_add]

end JacobiSpace

namespace JacobiDiagram.ChordSlide
variable {X : TangleSkeleton} {Y : Type*}

open Classical in
/-- A union of components `T` of `D` not holding the chord `(P, Q)`, with the chord added, is
again a union of components, and conversely.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isUnionOfComponents_insert_iff (D : JacobiDiagram X Y) {j : Fin X.circles ⊕ Fin X.arcs}
    {t t' : ℕ} (hc : D.pair (.foot j t) = .foot j t') (hP : HalfEdge.foot j t ∈ D.ends)
    {T : Finset (HalfEdge X Y)} (hPT : HalfEdge.foot j t ∉ T) (hQT : HalfEdge.foot j t' ∉ T) :
    D.IsUnionOfComponents (insert (.foot j t) (insert (.foot j t') T)) ↔
      D.IsUnionOfComponents T := by
  have hQP : D.pair (.foot j t') = .foot j t := by rw [← hc, D.pair_pair]
  have hQ : HalfEdge.foot j t' ∈ D.ends := hc ▸ pair_mem D hP
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun e he => h1 (by simp [he]), fun e he => ?_, fun v k k' hv => ?_⟩
    · have := h2 e (by simp [he])
      simp only [Finset.mem_insert] at this
      rcases this with h | h | h
      · have h' : e = .foot j t' := by rw [(pair_eq_iff D).1 h, hc]
        exact absurd (h' ▸ he) hQT
      · have h' : e = .foot j t := by rw [(pair_eq_iff D).1 h, hQP]
        exact absurd (h' ▸ he) hPT
      · exact h
    · have := h3 v k k' (by simp [hv])
      simpa using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun e he => ?_, fun e he => ?_, fun v k k' hv => ?_⟩
    · simp only [Finset.mem_insert] at he
      rcases he with rfl | rfl | he
      · exact hP
      · exact hQ
      · exact h1 he
    · simp only [Finset.mem_insert] at he ⊢
      rcases he with rfl | rfl | he
      · exact Or.inr (Or.inl hc)
      · exact Or.inl hQP
      · exact Or.inr (Or.inr (h2 e he))
    · simp only [Finset.mem_insert] at hv ⊢
      rcases hv with h | h | h
      · simp at h
      · simp at h
      · exact Or.inr (Or.inr (h3 v k k' h))

open Classical in
/-- A set holding one foot of a chord and not the other is no union of components.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem not_isUnionOfComponents_insert (D : JacobiDiagram X Y) {P Q : HalfEdge X Y}
    (hc : D.pair P = Q) (hne : P ≠ Q) {T : Finset (HalfEdge X Y)} (hQT : Q ∉ T) :
    ¬ D.IsUnionOfComponents (insert P T) := fun h => by
  have := h.2.1 P (Finset.mem_insert_self _ _)
  rw [hc, Finset.mem_insert] at this
  rcases this with h' | h'
  · exact hne h'.symm
  · exact hQT h'

open Classical in
/-- The chord weight of a part holding the chord `(t, t')` of the interval `a` is `−θ_a` times
that of the part without it.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem selfChordWeight_restrict_insert (R : Type*) [CommRing R] (D : JacobiDiagram X Y)
    (a : Fin X.arcs) {t t' : ℕ} (htt : t ≠ t')
    (hc : D.pair (.foot (.inr a) t) = .foot (.inr a) t') {T : Finset (HalfEdge X Y)}
    (hPT : HalfEdge.foot (.inr a) t ∉ T) (hQT : HalfEdge.foot (.inr a) t' ∉ T)
    (hT : D.IsUnionOfComponents T)
    (hT' : D.IsUnionOfComponents (insert (.foot (.inr a) t) (insert (.foot (.inr a) t') T))) :
    selfChordWeight R (D.restrict _ hT') =
      -MvPolynomial.X (.inr a) * selfChordWeight R (D.restrict T hT) := by
  have hQP : D.pair (.foot (.inr a) t') = .foot (.inr a) t := by rw [← hc, D.pair_pair]
  have hPQ : (HalfEdge.foot (.inr a) t : HalfEdge X Y) ≠ .foot (.inr a) t' :=
    fun h => htt (HalfEdge.foot.inj h).2
  have hiff : (D.restrict _ hT').IsSelfChordDiagram ↔ (D.restrict T hT).IsSelfChordDiagram := by
    constructor
    · intro h e he
      have he' : e ∈ insert (HalfEdge.foot (.inr a) t) (insert (.foot (.inr a) t') T) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)
      obtain ⟨j, s, s', h1, h2⟩ := h e he'
      refine ⟨j, s, s', h1, ?_⟩
      have e1 : (D.restrict _ hT').pair e = D.pair e := if_pos he'
      have e2 : (D.restrict T hT).pair e = D.pair e := if_pos he
      rw [e2, ← e1, h2]
    · intro h e he
      have e1 : (D.restrict _ hT').pair e = D.pair e := if_pos he
      rw [e1]
      change e ∈ insert _ (insert _ T) at he
      simp only [Finset.mem_insert] at he
      rcases he with rfl | rfl | he
      · exact ⟨.inr a, t, t', rfl, hc⟩
      · exact ⟨.inr a, t', t, rfl, hQP⟩
      · obtain ⟨j, s, s', h1, h2⟩ := h e he
        have e2 : (D.restrict T hT).pair e = D.pair e := if_pos he
        exact ⟨j, s, s', h1, e2 ▸ h2⟩
  have hfeet : ∀ j, (D.restrict _ hT').feetOn j =
      (D.restrict T hT).feetOn j + if j = .inr a then 2 else 0 := by
    intro j
    unfold feetOn
    change ((insert _ (insert _ T)).filter _).card = (T.filter _).card + _
    rw [Finset.filter_insert, Finset.filter_insert]
    by_cases hj : j = .inr a
    · subst hj
      have n1 : HalfEdge.foot (.inr a) t' ∉ T.filter fun e => ∃ s, e = HalfEdge.foot (.inr a) s :=
        fun h => hQT (Finset.mem_filter.1 h).1
      have n0 : HalfEdge.foot (.inr a) t ∉
          insert (HalfEdge.foot (.inr a) t') (T.filter fun e => ∃ s, e = .foot (.inr a) s) := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hPQ, fun h => hPT (Finset.mem_filter.1 h).1⟩
      rw [if_pos ⟨t, rfl⟩, if_pos ⟨t', rfl⟩, if_pos rfl, Finset.card_insert_of_notMem n0,
        Finset.card_insert_of_notMem n1]
    · have h0 : ¬ ∃ s, HalfEdge.foot (Y := Y) (.inr a) t = .foot j s := by
        rintro ⟨s, h⟩
        exact hj (HalfEdge.foot.inj h).1.symm
      have h1 : ¬ ∃ s, HalfEdge.foot (Y := Y) (.inr a) t' = .foot j s := by
        rintro ⟨s, h⟩
        exact hj (HalfEdge.foot.inj h).1.symm
      rw [if_neg h0, if_neg h1, if_neg hj, add_zero]
  unfold selfChordWeight
  rw [if_congr hiff rfl rfl]
  split_ifs
  · have hθ : -MvPolynomial.X (R := R) (Sum.inr a : Fin X.circles ⊕ Fin X.arcs) =
        ∏ j, (if (Sum.inr a : Fin X.circles ⊕ Fin X.arcs) = j then -MvPolynomial.X j else 1) := by
      simp [Finset.prod_ite_eq]
    rw [hθ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hfeet]
    by_cases hj : j = .inr a
    · subst hj
      rw [if_pos rfl, if_pos rfl, Nat.add_div_right _ two_pos, pow_succ, mul_comm]
    · rw [if_neg hj, if_neg (Ne.symm hj), add_zero, one_mul]
  · rw [mul_zero]

open Classical in
/-- The complement part of a diagram with the chord `(t, t')` isolated on the interval `a`:
`[D_{∖T}] = θ_a · [D_{∖(T ∪ chord)}]` (the sliding, on the part).

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem mk_restrict_sdiff (R : Type*) [CommRing R] (D : JacobiDiagram X Y) (a : Fin X.arcs)
    {t t' : ℕ} (htt : t < t') (hc : D.pair (.foot (.inr a) t) = .foot (.inr a) t')
    (hgap : ∀ s, t < s → s < t' → .foot (.inr a) s ∉ D.ends)
    (hP : HalfEdge.foot (.inr a) t ∈ D.ends) {T : Finset (HalfEdge X Y)}
    (hPT : HalfEdge.foot (.inr a) t ∉ T) (hQT : HalfEdge.foot (.inr a) t' ∉ T)
    (h : D.IsUnionOfComponents (D.ends \ T))
    (h' : D.IsUnionOfComponents
      (D.ends \ insert (.foot (.inr a) t) (insert (.foot (.inr a) t') T))) :
    (Submodule.Quotient.mk (.single (D.restrict _ h) 1) : JacobiSpace R X Y) =
      JacobiSpace.insertTheta R a (Submodule.Quotient.mk (.single (D.restrict _ h') 1)) := by
  have hPm : HalfEdge.foot (.inr a) t ∈ D.ends \ T := Finset.mem_sdiff.2 ⟨hP, hPT⟩
  have hc2 : (D.restrict _ h).pair (.foot (.inr a) t) = .foot (.inr a) t' := by
    rw [← hc]; exact if_pos hPm
  have hgap2 : ∀ s, t < s → s < t' → HalfEdge.foot (.inr a) s ∉ (D.restrict _ h).ends :=
    fun s h1 h2 hm => hgap s h1 h2 (Finset.mem_sdiff.1 hm).1
  rw [slide R a _ htt hc2 hgap2]
  congr 3
  apply JacobiDiagram.eq_of_ends_eq_of_pair_eq
  · ext e
    rw [mem_removeChord]
    change e ∈ D.ends \ T ∧ _ ↔ e ∈ D.ends \ _
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
    tauto
  · intro e he
    rw [removeChord_pair he]
    have he2 := (mem_removeChord.1 he).1
    change (if e ∈ D.ends \ T then _ else _) = if e ∈ D.ends \ _ then _ else _
    rw [if_pos (show e ∈ D.ends \ T from he2), if_pos]
    obtain ⟨h1, h2, h3⟩ := mem_removeChord.1 he
    change e ∈ D.ends \ T at h1
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at h1 ⊢
    exact ⟨h1.1, h2, h3, h1.2⟩

open Classical in
/-- The complement of a union of components is a union of components.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem isUnionOfComponents_sdiff (D : JacobiDiagram X Y) {S : Finset (HalfEdge X Y)}
    (h : D.IsUnionOfComponents S) : D.IsUnionOfComponents (D.ends \ S) := by
  refine ⟨Finset.sdiff_subset, fun e he => ?_, fun v k k' hv => ?_⟩
  · simp only [Finset.mem_sdiff] at he ⊢
    exact ⟨pair_mem D he.1, fun hp => he.2 (D.pair_pair e ▸ h.2.1 _ hp)⟩
  · simp only [Finset.mem_sdiff] at hv ⊢
    exact ⟨D.inner_mem v k k' hv.1, fun h' => hv.2 (h.2.2 v k' k h')⟩

open Classical in
/-- The coproduct of a diagram, `∑_S D_S ⊗ D_{∖S}`, with the complement's proof named.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem coproduct_eq (R : Type*) [CommRing R] (D : JacobiDiagram X Y) :
    JacobiDiagram.coproduct R D = ∑ S ∈ D.ends.powerset,
      if h : D.IsUnionOfComponents S then .single (D.restrict S h) 1 ⊗ₜ
        .single (D.restrict (D.ends \ S) (isUnionOfComponents_sdiff D h)) 1 else 0 :=
  rfl

end JacobiDiagram.ChordSlide

namespace JacobiSpace

open JacobiDiagram.ChordSlide in
open scoped TensorProduct in
open Classical in
/-- The deframing operator kills every diagram with an isolated chord on an interval: in
`Δ(D) = ∑_S D_S ⊗ D_{∖S}` the parts `S` without the chord and `S ∪ chord` cancel in pairs (the
weight gains `−θ_a`, the complement loses the chord, which the sliding turns into `θ_a ·`).

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem deframe_mk_of_chord (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (D : JacobiDiagram X Y) (a : Fin X.arcs) {t t' : ℕ} (htt : t < t')
    (hc : D.pair (.foot (.inr a) t) = .foot (.inr a) t')
    (hgap : ∀ s, t < s → s < t' → .foot (.inr a) s ∉ D.ends) :
    deframe R X Y (Submodule.Quotient.mk (.single D 1)) = 0 := by
  set P : HalfEdge X Y := .foot (.inr a) t with hPdef
  set Q : HalfEdge X Y := .foot (.inr a) t' with hQdef
  have hne : P ≠ Q := fun h => htt.ne (HalfEdge.foot.inj h).2
  have hQP : D.pair Q = P := by rw [← hc, D.pair_pair]
  have hPm : P ∈ D.ends := by
    by_contra hn
    rw [(D.pair_eq_self _).2 hn] at hc
    exact hne hc
  have hQm : Q ∈ D.ends := hc ▸ pair_mem D hPm
  simp only [deframe, chordWeightSplit, LinearMap.comp_apply, coproduct, Submodule.liftQ_apply,
    JacobiDiagram.linearCoproduct, Finsupp.linearCombination_single, one_smul]
  rw [coproduct_eq, map_sum, map_sum, map_sum]
  let F : Finset (HalfEdge X Y) → JacobiSpace R X Y := fun S =>
    thetaAction R X Y (TensorProduct.map (selfChordWeight R X Y) LinearMap.id
      (TensorProduct.map (Submodule.mkQ _) (Submodule.mkQ _)
        (if h : D.IsUnionOfComponents S then .single (D.restrict S h) 1 ⊗ₜ
          .single (D.restrict (D.ends \ S) (isUnionOfComponents_sdiff D h)) 1 else 0)))
  show ∑ S ∈ D.ends.powerset, F S = 0
  have zero : ∀ S, ¬ D.IsUnionOfComponents S → F S = 0 := fun S h => by
    simp only [F, dif_neg h, map_zero]
  have main : ∀ T, P ∉ T → Q ∉ T → F T + F (insert P (insert Q T)) = 0 := by
    intro T hPT hQT
    by_cases hU : D.IsUnionOfComponents T
    · have hU' := (isUnionOfComponents_insert_iff D hc hPm hPT hQT).2 hU
      rw [hPdef, hQdef]
      simp only [F, dif_pos hU, dif_pos hU', TensorProduct.map_tmul, Submodule.mkQ_apply,
        LinearMap.id_apply, selfChordWeight_mk]
      rw [selfChordWeight_restrict_insert R D a htt.ne hc hPT hQT hU hU', neg_mul,
        TensorProduct.neg_tmul, map_neg, thetaAction_X_mul,
        mk_restrict_sdiff R D a htt hc hgap hPm hPT hQT _ (isUnionOfComponents_sdiff D hU'),
        add_neg_cancel]
    · rw [zero T hU, zero _ fun h => hU ((isUnionOfComponents_insert_iff D hc hPm hPT hQT).1 h),
        add_zero]
  have onlyP : ∀ S, P ∈ S → Q ∉ S → ¬ D.IsUnionOfComponents S := fun S hP hQ h =>
    hQ (hc ▸ h.2.1 P hP)
  have onlyQ : ∀ S, Q ∈ S → P ∉ S → ¬ D.IsUnionOfComponents S := fun S hQ hP h =>
    hP (hQP ▸ h.2.1 Q hQ)
  refine Finset.sum_involution (fun S _ => symmDiff S {P, Q}) (fun S hS => ?_)
    (fun S hS _ h => ?_) (fun S hS => ?_) (fun S hS => symmDiff_symmDiff_cancel_right _ _)
  · by_cases hP : P ∈ S <;> by_cases hQ : Q ∈ S
    · have e1 : symmDiff S {P, Q} = S \ {P, Q} := by
        ext e; simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (h | ⟨h, h'⟩)
          · exact h
          · rcases h with rfl | rfl <;> contradiction
        · intro h; exact Or.inl h
      have e2 : S = insert P (insert Q (S \ {P, Q})) := by
        ext e; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · intro h; tauto
        · rintro (rfl | rfl | ⟨h, -⟩) <;> assumption
      have := main (S \ {P, Q}) (by simp) (by simp)
      rw [← e2] at this
      show F S + F (symmDiff S {P, Q}) = 0
      rw [e1, add_comm]
      exact this
    · show F S + F (symmDiff S {P, Q}) = 0
      rw [zero S (onlyP S hP hQ), zero _ (onlyQ _ (by simp [Finset.mem_symmDiff, hQ])
        (by simp [Finset.mem_symmDiff, hP])), add_zero]
    · show F S + F (symmDiff S {P, Q}) = 0
      rw [zero S (onlyQ S hQ hP), zero _ (onlyP _ (by simp [Finset.mem_symmDiff, hP])
        (by simp [Finset.mem_symmDiff, hQ])), add_zero]
    · have e1 : symmDiff S {P, Q} = insert P (insert Q S) := by
        ext e; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact Or.inr (Or.inr h)
          · tauto
        · rintro (rfl | rfl | h)
          · exact Or.inr ⟨Or.inl rfl, hP⟩
          · exact Or.inr ⟨Or.inr rfl, hQ⟩
          · refine Or.inl ⟨h, ?_⟩
            rintro (rfl | rfl) <;> contradiction
      show F S + F (symmDiff S {P, Q}) = 0
      rw [e1]
      exact main S hP hQ
  · have := Finset.ext_iff.1 h P
    simp [Finset.mem_symmDiff] at this
  · rw [Finset.mem_powerset] at hS ⊢
    intro e he
    rw [Finset.mem_symmDiff] at he
    rcases he with ⟨he, -⟩ | ⟨he, -⟩
    · exact hS he
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hPm
      · exact hQm

/-- For `X` without circles the deframing operator kills the framing relations: every diagram
with an isolated chord sits on an interval.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem framingRelations_le_ker_deframe (R : Type*) [CommRing R] {X : TangleSkeleton}
    {Y : Type*} (hX : X.circles = 0) :
    framingRelations R X Y ≤ LinearMap.ker (deframe R X Y) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨D, ⟨j, t, t', htt, hc, hgap⟩, rfl⟩
  rcases j with c | a
  · exact absurd c.2 (by omega)
  · rcases hgap with hgap | ⟨hl, -⟩
    · exact LinearMap.mem_ker.2 (deframe_mk_of_chord R D a htt hc fun s h1 h2 => hgap s h1 h2)
    · simp at hl

/-- CDM Exercise 4.4.6 (3) for `X` without circles: `p` is a projector, `p² = p`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem deframe_deframe (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (hX : X.circles = 0) (x : JacobiSpace R X Y) :
    deframe R X Y (deframe R X Y x) = deframe R X Y x := by
  have h : deframe R X Y x - x ∈ framingRelations R X Y :=
    (Submodule.Quotient.eq _).1 (mkQ_deframe R hX x)
  have := framingRelations_le_ker_deframe (Y := Y) R hX h
  rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at this

/-- CDM Exercise 4.4.6 (4) for `X` without circles: the kernel of `p` is exactly the span of the
diagrams with an isolated chord.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem ker_deframe (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (hX : X.circles = 0) : LinearMap.ker (deframe R X Y) = framingRelations R X Y := by
  refine le_antisymm (fun x hx => ?_) (framingRelations_le_ker_deframe R hX)
  have h := (Submodule.Quotient.eq _).1 (mkQ_deframe (Y := Y) R hX x)
  rw [LinearMap.mem_ker.1 hx, zero_sub] at h
  exact (Submodule.neg_mem_iff _).1 h

end JacobiSpace

namespace FramingFreeJacobiSpace

/-- The canonical embedding `A'(X) ↪ A(X)` of Bar-Natan–Le–Thurston §3.1, for `X` without
circles: the map induced on `A'(X ∪ Y)` by the deframing operator `p = act ∘ (w ⊗ id) ∘ Δ`,
which on a chord diagram `D` of one interval is `p(D) = ∑_{J ⊆ [D]} (−Θ)^{n−|J|} · D_J` (the
isolated chords `θ` split off), well defined since `p` kills every diagram with an isolated chord.
Over any commutative ring (the print has vector spaces over a field of characteristic zero: a
widening; no division is used). On several intervals each chord with both feet on one interval
carries that interval's `θ` and a chord joining two intervals weighs `0`: the print's formula is
for one strand, this extension is the library's.
That it is the print's embedding, unspecified on p. 11, is not proved here.
See more: bar-natan-le-thurston-wheels, §3.1, unnumbered, pdf p. 11.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def canonicalEmbedding (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*)
    (hX : X.circles = 0) : FramingFreeJacobiSpace R X Y →ₗ[R] JacobiSpace R X Y :=
  (JacobiSpace.framingRelations R X Y).liftQ (JacobiSpace.deframe R X Y)
    (JacobiSpace.framingRelations_le_ker_deframe R hX)

/-- The canonical embedding on the class of `x` is `p(x)`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem canonicalEmbedding_mk (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (hX : X.circles = 0) (x : JacobiSpace R X Y) :
    canonicalEmbedding R X Y hX (Submodule.Quotient.mk x) = JacobiSpace.deframe R X Y x :=
  Submodule.liftQ_apply _ _ _

/-- The canonical embedding is a section of the quotient map `A(X) → A'(X)`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem mkQ_comp_canonicalEmbedding (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (hX : X.circles = 0) :
    (JacobiSpace.framingRelations R X Y).mkQ ∘ₗ canonicalEmbedding R X Y hX = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, canonicalEmbedding_mk,
    LinearMap.id_apply]
  simpa using JacobiSpace.mkQ_deframe R hX x

/-- The canonical embedding is injective.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem canonicalEmbedding_injective (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    (hX : X.circles = 0) : Function.Injective (canonicalEmbedding R X Y hX) :=
  Function.LeftInverse.injective (g := (JacobiSpace.framingRelations R X Y).mkQ) fun x =>
    LinearMap.congr_fun (mkQ_comp_canonicalEmbedding R hX) x

/-- The canonical embedding `A'(X) ↪ A(X)` (`X` without circles) as a term of
`FramingFreeJacobiSpace.Embedding`: the deframing operator `p` made a section of the quotient map.
See more: bar-natan-le-thurston-wheels, §3.1, unnumbered, pdf p. 11.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def Embedding.canonical (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*)
    (hX : X.circles = 0) : FramingFreeJacobiSpace.Embedding R X Y where
  toLinearMap := canonicalEmbedding R X Y hX
  mkQ_comp := mkQ_comp_canonicalEmbedding R hX
  circles_eq_zero := hX

end FramingFreeJacobiSpace
