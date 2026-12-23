import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing.Sanity


noncomputable section
open Classical
open JacobiDiagram (HalfEdge)
namespace JacobiDiagram.PairingSanity
variable (R : Type*) [CommRing R]


theorem walk_partner {β : Type*} {E G : β → β} (hE : Function.Involutive E)
    (hG : Function.Involutive G) (S : Finset β) (hES : ∀ x ∈ S, E x ∈ S)
    (hGS : ∀ x ∈ S, G x ∈ S) (hmove : ∀ x ∈ S, E x ≠ x) {a : β} (ha : a ∈ S)
    (hGa : G a = a) :
    ∃ m, G ((G ∘ E)^[m] a) = (G ∘ E)^[m] a ∧ (G ∘ E)^[m] a ≠ a ∧
      ∀ c, Relation.ReflTransGen (fun x z => z = E x ∨ z = G x) a c → G c = c →
        c = a ∨ c = (G ∘ E)^[m] a := by
  have hS : ∀ k, (G ∘ E)^[k] a ∈ S := by
    intro k
    induction k with
    | zero => exact ha
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hGS _ (hES _ ih)
  have hinj : Function.Injective (G ∘ E) := hG.injective.comp hE.injective
  have hper : ∃ n, 0 < n ∧ (G ∘ E)^[n] a = a := by
    obtain ⟨i, j, hij, h⟩ := S.finite_toSet.exists_lt_map_eq_of_forall_mem
      (f := fun k => (G ∘ E)^[k] a) fun k => Finset.mem_coe.2 (hS k)
    refine ⟨j - i, by omega, hinj.iterate i ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]
    exact h.symm
  obtain ⟨hn0, hna⟩ := Nat.find_spec hper
  have hmin : ∀ m, 0 < m → (G ∘ E)^[m] a = a → Nat.find hper ≤ m :=
    fun m hm h => Nat.find_min' hper ⟨hm, h⟩
  generalize Nat.find hper = n at hn0 hna hmin
  have hdist : ∀ i j, i < j → j < n → (G ∘ E)^[i] a ≠ (G ∘ E)^[j] a := by
    intro i j hij hjn h
    have h' : (G ∘ E)^[i] ((G ∘ E)^[j - i] a) = (G ∘ E)^[i] a := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]
      exact h.symm
    have := hmin (j - i) (by omega) (hinj.iterate i h')
    omega
  have hEk : ∀ k, k < n → E ((G ∘ E)^[k] a) = (G ∘ E)^[n - 1 - k] a := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 : G (E ((G ∘ E)^[n - 1] a)) = a := by
        have h := hna
        rw [show n = n - 1 + 1 by omega, Function.iterate_succ_apply'] at h
        exact h
      have h2 : E ((G ∘ E)^[n - 1] a) = a := by
        have := congrArg G h1
        rwa [hG, hGa] at this
      calc E ((G ∘ E)^[0] a) = E (E ((G ∘ E)^[n - 1] a)) := by rw [h2]; rfl
        _ = (G ∘ E)^[n - 1 - 0] a := hE _
    | succ k ih =>
      intro hk
      have hw : (G ∘ E)^[n - 1 - k] a = G (E ((G ∘ E)^[n - 1 - (k + 1)] a)) := by
        rw [show n - 1 - k = n - 1 - (k + 1) + 1 by omega, Function.iterate_succ_apply']
        rfl
      rw [Function.iterate_succ_apply', Function.comp_apply, ih (by omega), hw, hG, hE]
  have hGk : ∀ k, 0 < k → k < n → G ((G ∘ E)^[k] a) = (G ∘ E)^[n - k] a := by
    intro k hk0 hkn
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply', Function.comp_apply, hG, hEk k (by omega),
      show n - 1 - k = n - (k + 1) by omega]
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, by omega⟩
    · exact absurd (by rw [hEk m (by omega), show n - 1 - m = m by omega]) (hmove _ (hS m))
  have hreach : ∀ c, Relation.ReflTransGen (fun x z => z = E x ∨ z = G x) a c →
      ∃ k, k < n ∧ c = (G ∘ E)^[k] a := by
    intro c hc
    induction hc with
    | refl => exact ⟨0, hn0, rfl⟩
    | tail _ hs ih =>
      obtain ⟨k, hk, rfl⟩ := ih
      rcases hs with rfl | rfl
      · exact ⟨n - 1 - k, by omega, hEk k hk⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact ⟨0, hn0, by simp only [Function.iterate_zero_apply, hGa]⟩
        · exact ⟨n - k, by omega, hGk k hk0 hk⟩
  refine ⟨m, ?_, fun h => ?_, fun c hc hGc => ?_⟩
  · rw [hGk m (by omega) (by omega), show n - m = m by omega]
  · have := hmin m (by omega) h
    omega
  · obtain ⟨k, hk, rfl⟩ := hreach c hc
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact Or.inl (Function.iterate_zero_apply _ _)
    · right
      rw [hGk k hk0 hk] at hGc
      have : k = m := by
        by_contra hne
        rcases lt_or_gt_of_ne (show n - k ≠ k by omega) with h | h
        · exact hdist _ _ h hk hGc
        · exact hdist _ _ h (by omega) hGc.symm
      rw [this]

def LegAlive {X : TangleSkeleton} {Y : Type*} (y : Y) (D : JacobiDiagram X Y)
    (C : JacobiDiagram (.twist 0) Unit) (M : Finset (ℕ × ℕ))
    (a : HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit) : Prop :=
  (∃ x ∈ D.ends, a = .inl x ∧ ∀ p ∈ M, x ≠ .leg y p.1) ∨
    ∃ x ∈ C.ends, a = .inr x ∧ ∀ p ∈ M, x ≠ .leg () p.2

def LegStep {X : TangleSkeleton} {Y : Type*} (y : Y) (D : JacobiDiagram X Y)
    (C : JacobiDiagram (.twist 0) Unit) (M : Finset (ℕ × ℕ))
    (a b : HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit) : Prop :=
  (∃ x ∈ D.ends, a = .inl x ∧ b = .inl (D.pair x)) ∨
    (∃ x ∈ C.ends, a = .inr x ∧ b = .inr (C.pair x)) ∨ ∃ p ∈ M,
      a = .inl (.leg y p.1) ∧ b = .inr (.leg () p.2) ∨
        a = .inr (.leg () p.2) ∧ b = .inl (.leg y p.1)

def legMate {X : TangleSkeleton} {Y : Type*} (y : Y) (M : Finset (ℕ × ℕ)) :
    HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit → HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit
  | .inl (.leg y' n) => if y' = y ∧ n ∈ M.image Prod.fst then
      .inr (.leg () (∑ p ∈ M.filter (·.1 = n), p.2)) else .inl (.leg y' n)
  | .inr (.leg u m) => if m ∈ M.image Prod.snd then
      .inl (.leg y (∑ p ∈ M.filter (·.2 = m), p.1)) else .inr (.leg u m)
  | a => a

theorem legMate_pair {X : TangleSkeleton} {Y : Type*} {y : Y} {M : Finset (ℕ × ℕ)}
    (h₁ : Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ))) (h₂ : Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ)))
    {p : ℕ × ℕ} (hp : p ∈ M) :
    legMate (X := X) y M (.inl (.leg y p.1)) = .inr (.leg () p.2) ∧
      legMate (X := X) y M (.inr (.leg () p.2)) = .inl (.leg y p.1) := by
  have hf₁ : M.filter (·.1 = p.1) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun hq => h₁ hq.1 hp hq.2, fun hq => ?_⟩
    subst hq
    exact ⟨hp, rfl⟩
  have hf₂ : M.filter (·.2 = p.2) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun hq => h₂ hq.1 hp hq.2, fun hq => ?_⟩
    subst hq
    exact ⟨hp, rfl⟩
  constructor
  · rw [legMate, if_pos ⟨rfl, Finset.mem_image_of_mem _ hp⟩, hf₁, Finset.sum_singleton]
  · rw [legMate, if_pos (Finset.mem_image_of_mem _ hp), hf₂, Finset.sum_singleton]

theorem legMate_cases {X : TangleSkeleton} {Y : Type*} {y : Y} {M : Finset (ℕ × ℕ)}
    (h₁ : Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ))) (h₂ : Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ)))
    (x : HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit) :
    legMate y M x = x ∨ ∃ p ∈ M,
      x = .inl (.leg y p.1) ∧ legMate y M x = .inr (.leg () p.2) ∨
        x = .inr (.leg () p.2) ∧ legMate y M x = .inl (.leg y p.1) := by
  rcases x with (⟨v, k⟩ | ⟨y', n⟩ | ⟨j, t⟩) | (⟨v, k⟩ | ⟨u, m⟩ | ⟨j, t⟩)
  · exact Or.inl rfl
  · by_cases h : y' = y ∧ n ∈ M.image Prod.fst
    · obtain ⟨rfl, hn⟩ := h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hn
      exact Or.inr ⟨p, hp, Or.inl ⟨rfl, (legMate_pair h₁ h₂ hp).1⟩⟩
    · exact Or.inl (by rw [legMate, if_neg h])
  · exact Or.inl rfl
  · exact Or.inl rfl
  · by_cases h : m ∈ M.image Prod.snd
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
      exact Or.inr ⟨p, hp, Or.inr ⟨rfl, (legMate_pair h₁ h₂ hp).2⟩⟩
    · exact Or.inl (by rw [legMate, if_neg h])
  · exact Or.inl rfl

theorem legGluing_partner {X : TangleSkeleton} {Y : Type*} {y : Y} {D : JacobiDiagram X Y}
    {C : JacobiDiagram (.twist 0) Unit} {M : Finset (ℕ × ℕ)}
    (hM : M ⊆ D.legIndices y ×ˢ C.legIndices ()) (h₁ : Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ)))
    (h₂ : Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ))) {a : HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit}
    (ha : LegAlive y D C M a) :
    ∃ b, LegAlive y D C M b ∧ a ≠ b ∧ Relation.ReflTransGen (LegStep y D C M) a b ∧
      ∀ c, LegAlive y D C M c → Relation.ReflTransGen (LegStep y D C M) a c →
        c = a ∨ c = b := by
  have hE : Function.Involutive (Sum.map D.pair C.pair) := by
    rintro (x | x)
    · exact congrArg Sum.inl (D.pair_pair x)
    · exact congrArg Sum.inr (C.pair_pair x)
  have hG : Function.Involutive (legMate (X := X) y M) := by
    intro x
    rcases legMate_cases (y := y) h₁ h₂ x with h | ⟨p, hp, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · rw [h, h]
    · rw [h, (legMate_pair h₁ h₂ hp).2]
    · rw [h, (legMate_pair h₁ h₂ hp).1]
  have hES : ∀ x ∈ D.ends.disjSum C.ends, Sum.map D.pair C.pair x ∈ D.ends.disjSum C.ends := by
    rintro (x | x) hx
    · exact Finset.inl_mem_disjSum.2 (pair_mem D (Finset.inl_mem_disjSum.1 hx))
    · exact Finset.inr_mem_disjSum.2 (pair_mem C (Finset.inr_mem_disjSum.1 hx))
  have hGS : ∀ x ∈ D.ends.disjSum C.ends, legMate y M x ∈ D.ends.disjSum C.ends := by
    intro x hx
    rcases legMate_cases (y := y) h₁ h₂ x with h | ⟨p, hp, ⟨-, h⟩ | ⟨-, h⟩⟩
    · rw [h]; exact hx
    · rw [h]
      exact Finset.inr_mem_disjSum.2 (Finset.mem_preimage.1 (Finset.mem_product.1 (hM hp)).2)
    · rw [h]
      exact Finset.inl_mem_disjSum.2 (Finset.mem_preimage.1 (Finset.mem_product.1 (hM hp)).1)
  have hmove : ∀ x ∈ D.ends.disjSum C.ends, Sum.map D.pair C.pair x ≠ x := by
    rintro (x | x) hx h
    · exact (D.pair_eq_self x).1 (Sum.inl_injective h) (Finset.inl_mem_disjSum.1 hx)
    · exact (C.pair_eq_self x).1 (Sum.inr_injective h) (Finset.inr_mem_disjSum.1 hx)
  have hAS : ∀ a, LegAlive y D C M a → a ∈ D.ends.disjSum C.ends := by
    rintro a (⟨x, hx, rfl, -⟩ | ⟨x, hx, rfl, -⟩)
    · exact Finset.inl_mem_disjSum.2 hx
    · exact Finset.inr_mem_disjSum.2 hx
  have hfix : ∀ a, LegAlive y D C M a → legMate y M a = a := by
    intro a ha
    rcases legMate_cases (y := y) h₁ h₂ a with h | ⟨p, hp, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact h
    · exfalso
      rcases ha with ⟨x, -, hx, hne⟩ | ⟨x, -, hx, -⟩
      · exact hne p hp (Sum.inl_injective hx).symm
      · cases hx
    · exfalso
      rcases ha with ⟨x, -, hx, -⟩ | ⟨x, -, hx, hne⟩
      · cases hx
      · exact hne p hp (Sum.inr_injective hx).symm
  have halive : ∀ b ∈ D.ends.disjSum C.ends, legMate y M b = b → LegAlive y D C M b := by
    rintro (x | x) hb hG
    · refine Or.inl ⟨x, Finset.inl_mem_disjSum.1 hb, rfl, fun p hp hx => ?_⟩
      subst hx
      rw [(legMate_pair h₁ h₂ hp).1] at hG
      cases hG
    · refine Or.inr ⟨x, Finset.inr_mem_disjSum.1 hb, rfl, fun p hp hx => ?_⟩
      subst hx
      rw [(legMate_pair h₁ h₂ hp).2] at hG
      cases hG
  have haS := hAS a ha
  have hS : ∀ k, (legMate y M ∘ Sum.map D.pair C.pair)^[k] a ∈ D.ends.disjSum C.ends := by
    intro k
    induction k with
    | zero => exact haS
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hGS _ (hES _ ih)
  have reach : ∀ k, Relation.ReflTransGen (LegStep y D C M) a
      ((legMate y M ∘ Sum.map D.pair C.pair)^[k] a) := by
    intro k
    induction k with
    | zero => exact .refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hedge : LegStep y D C M ((legMate y M ∘ Sum.map D.pair C.pair)^[k] a)
          (Sum.map D.pair C.pair ((legMate y M ∘ Sum.map D.pair C.pair)^[k] a)) := by
        have hu := hS k
        generalize (legMate y M ∘ Sum.map D.pair C.pair)^[k] a = u at hu ⊢
        rcases u with x | x
        · exact Or.inl ⟨x, Finset.inl_mem_disjSum.1 hu, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨x, Finset.inr_mem_disjSum.1 hu, rfl, rfl⟩)
      refine (ih.tail hedge).trans ?_
      show Relation.ReflTransGen _
        (Sum.map D.pair C.pair ((legMate y M ∘ Sum.map D.pair C.pair)^[k] a))
        (legMate y M (Sum.map D.pair C.pair ((legMate y M ∘ Sum.map D.pair C.pair)^[k] a)))
      generalize Sum.map D.pair C.pair ((legMate y M ∘ Sum.map D.pair C.pair)^[k] a) = v
      rcases legMate_cases (y := y) h₁ h₂ v with h | ⟨p, hp, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
      · rw [h]
      · exact .single (Or.inr (Or.inr ⟨p, hp, Or.inl ⟨rfl, h⟩⟩))
      · exact .single (Or.inr (Or.inr ⟨p, hp, Or.inr ⟨rfl, h⟩⟩))
  have hstep : ∀ x z, LegStep y D C M x z → z = Sum.map D.pair C.pair x ∨ z = legMate y M x := by
    rintro x z (⟨w, -, rfl, rfl⟩ | ⟨w, -, rfl, rfl⟩ | ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (legMate_pair h₁ h₂ hp).1.symm
    · exact Or.inr (legMate_pair h₁ h₂ hp).2.symm
  have hmono : ∀ {c}, Relation.ReflTransGen (LegStep y D C M) a c → Relation.ReflTransGen
      (fun x z => z = Sum.map D.pair C.pair x ∨ z = legMate y M x) a c := by
    intro c h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (hstep _ _ hs)
  obtain ⟨m, hGm, hne, huniq⟩ := walk_partner hE hG _ hES hGS hmove haS (hfix a ha)
  exact ⟨_, halive _ (hS m) hGm, hne.symm, reach m,
    fun c hc hr => huniq c (hmono hr) (hfix c hc)⟩

end JacobiDiagram.PairingSanity
end
