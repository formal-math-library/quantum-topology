import Canon.Topology.Knot.FiniteType.JacobiDiagram.RelabelKit

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

universe u₂ u₅

section Walk

variable {β : Type u₅} {E G : β → β}

/-- Moving `E` across the steps `G ∘ E`: `E ∘ (G ∘ E)^[k] = (E ∘ G)^[k] ∘ E`. -/
theorem comp_iterate_comm (k : ℕ) (x : β) :
    E ((G ∘ E)^[k] x) = (E ∘ G)^[k] (E x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' (G ∘ E), Function.iterate_succ_apply' (E ∘ G), ← ih]
    rfl

/-- For two involutions, the steps `E ∘ G` undo the steps `G ∘ E`. -/
theorem iterate_comp_undo (hE : Function.Involutive E) (hG : Function.Involutive G) (k : ℕ)
    (x : β) : (E ∘ G)^[k] ((G ∘ E)^[k] x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply (E ∘ G), Function.iterate_succ_apply' (G ∘ E)]
    show (E ∘ G)^[k] (E (G (G (E ((G ∘ E)^[k] x))))) = x
    rw [hG, hE, ih]

/-- The steps `G ∘ E` from a point of `S` stay in `S` when `S` is closed under `E` and `G`. -/
theorem iterate_comp_mem (S : Finset β) (hES : ∀ x ∈ S, E x ∈ S) (hGS : ∀ x ∈ S, G x ∈ S)
    {a : β} (ha : a ∈ S) (k : ℕ) : (G ∘ E)^[k] a ∈ S := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hGS _ (hES _ ih)

/-- The other end of a walk alternating two involutions `E` and `G` on a finite set `S` closed
under both, `E` moving every point of `S`: from a point `a` of `S` fixed by `G`, some number of
steps `G ∘ E` reaches a point fixed by `G` other than `a`. -/
theorem exists_iterate_comp_fixed (hE : Function.Involutive E) (hG : Function.Involutive G)
    (S : Finset β) (hES : ∀ x ∈ S, E x ∈ S) (hGS : ∀ x ∈ S, G x ∈ S)
    (hmove : ∀ x ∈ S, E x ≠ x) {a : β} (ha : a ∈ S) (hGa : G a = a) :
    ∃ m, G ((G ∘ E)^[m] a) = (G ∘ E)^[m] a ∧ (G ∘ E)^[m] a ≠ a := by
  classical
  have hS := iterate_comp_mem S hES hGS ha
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
  have hEk : ∀ k, k < n → E ((G ∘ E)^[k] a) = (G ∘ E)^[n - 1 - k] a := by
    intro k hk
    have hEa : E a = (E ∘ G) a := by
      show E a = E (G a)
      rw [hGa]
    have e : (E ∘ G)^[k + 1] a = (G ∘ E)^[n - 1 - k] a := by
      calc (E ∘ G)^[k + 1] a
          = (E ∘ G)^[k + 1] ((G ∘ E)^[(k + 1) + (n - 1 - k)] a) := by
            rw [show k + 1 + (n - 1 - k) = n by omega, hna]
        _ = (G ∘ E)^[n - 1 - k] a := by
            rw [Function.iterate_add_apply (G ∘ E), iterate_comp_undo hE hG]
    rw [comp_iterate_comm (E := E) (G := G), hEa, ← Function.iterate_succ_apply (E ∘ G), ← e]
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine ⟨m' + 1, ?_, fun h => ?_⟩
    · have h1 : E ((G ∘ E)^[m'] a) = (G ∘ E)^[m' + 1] a := by
        rw [hEk m' (by omega), show n - 1 - m' = m' + 1 by omega]
      have h2 : (G ∘ E)^[m' + 1] a = G (E ((G ∘ E)^[m'] a)) :=
        Function.iterate_succ_apply' _ _ _
      rw [← h1]
      exact (h1.trans h2).symm
    · have := hmin (m' + 1) (by omega) h
      omega
  · refine absurd ?_ (hmove _ (hS m))
    rw [hEk m (by omega), show n - 1 - m = m by omega]

end Walk

section Gluing

variable {X : TangleSkeleton} {Y : Type u₂}

/-- The other end of an edge of a diagram is again a half-edge of the diagram. -/
theorem _root_.JacobiWheels.pair_mem_ends_of_mem {X' : TangleSkeleton} {Y' : Type u₅}
    {D : JacobiDiagram X' Y'} {e : HalfEdge X' Y'} (he : e ∈ D.ends) : D.pair e ∈ D.ends := by
  by_contra hn
  exact (D.pair_eq_self e).1 (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) he

/-- The edge involution of a gluing: each half-edge of `D` or of `C` goes to the other end of its
edge (a half-edge not in the diagram stays). -/
def glueEdge (D : JacobiDiagram X Y) (C : JacobiDiagram (.twist 0) Unit) :
    HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit → HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit :=
  Sum.map D.pair C.pair

/-- The gluing involution: the `y`-leg `n` of `D` and the leg `m` of `C` are exchanged for
`(n, m) ∈ M` (the partner read off as a sum over the pairs of `M` with that first or second
coordinate); the other half-edges stay. -/
def glueMate [DecidableEq Y] (y : Y) (M : Finset (ℕ × ℕ)) :
    HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit → HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit
  | .inl (.leg y' n) => if y' = y ∧ n ∈ M.image Prod.fst then
      .inr (.leg () (∑ p ∈ M.filter (·.1 = n), p.2)) else .inl (.leg y' n)
  | .inr (.leg u m) => if m ∈ M.image Prod.snd then
      .inl (.leg y (∑ p ∈ M.filter (·.2 = m), p.1)) else .inr (.leg u m)
  | a => a

/-- Along a matching injective in the first coordinate, the partner of `p.1` is `p.2`. -/
theorem sum_filter_fst_eq {M : Finset (ℕ × ℕ)} (h₁ : Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ)))
    {p : ℕ × ℕ} (hp : p ∈ M) : ∑ q ∈ M.filter (·.1 = p.1), q.2 = p.2 := by
  have hf : M.filter (·.1 = p.1) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun hq => h₁ hq.1 hp hq.2, fun hq => ?_⟩
    subst hq
    exact ⟨hp, rfl⟩
  rw [hf, Finset.sum_singleton]

/-- Along a matching injective in the second coordinate, the partner of `p.2` is `p.1`. -/
theorem sum_filter_snd_eq {M : Finset (ℕ × ℕ)} (h₂ : Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ)))
    {p : ℕ × ℕ} (hp : p ∈ M) : ∑ q ∈ M.filter (·.2 = p.2), q.1 = p.1 := by
  have hf : M.filter (·.2 = p.2) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun hq => h₂ hq.1 hp hq.2, fun hq => ?_⟩
    subst hq
    exact ⟨hp, rfl⟩
  rw [hf, Finset.sum_singleton]

/-- `glueMate` on a glued `y`-leg of `D`. -/
theorem glueMate_inl [DecidableEq Y] {y : Y} {M : Finset (ℕ × ℕ)}
    (h₁ : Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ))) {p : ℕ × ℕ} (hp : p ∈ M) :
    glueMate (X := X) y M (.inl (.leg y p.1)) = .inr (.leg () p.2) := by
  rw [glueMate, if_pos ⟨rfl, Finset.mem_image_of_mem _ hp⟩, sum_filter_fst_eq h₁ hp]

/-- `glueMate` on a glued leg of `C`. -/
theorem glueMate_inr [DecidableEq Y] {y : Y} {M : Finset (ℕ × ℕ)}
    (h₂ : Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ))) {p : ℕ × ℕ} (hp : p ∈ M) :
    glueMate (X := X) y M (.inr (.leg () p.2)) = .inl (.leg y p.1) := by
  rw [glueMate, if_pos (Finset.mem_image_of_mem _ hp), sum_filter_snd_eq h₂ hp]

/-- `glueMate` fixes a half-edge or exchanges the two legs of a pair of `M`. -/
theorem glueMate_cases [DecidableEq Y] {y : Y} {M : Finset (ℕ × ℕ)}
    (h₁ : Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ))) (h₂ : Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ)))
    (x : HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit) :
    glueMate y M x = x ∨ ∃ p ∈ M,
      x = .inl (.leg y p.1) ∧ glueMate y M x = .inr (.leg () p.2) ∨
        x = .inr (.leg () p.2) ∧ glueMate y M x = .inl (.leg y p.1) := by
  rcases x with (⟨v, k⟩ | ⟨y', n⟩ | ⟨j, t⟩) | (⟨v, k⟩ | ⟨u, m⟩ | ⟨j, t⟩)
  · exact Or.inl rfl
  · by_cases h : y' = y ∧ n ∈ M.image Prod.fst
    · obtain ⟨rfl, hn⟩ := h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hn
      exact Or.inr ⟨p, hp, Or.inl ⟨rfl, glueMate_inl h₁ hp⟩⟩
    · exact Or.inl (by rw [glueMate, if_neg h])
  · exact Or.inl rfl
  · exact Or.inl rfl
  · by_cases h : m ∈ M.image Prod.snd
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
      exact Or.inr ⟨p, hp, Or.inr ⟨rfl, glueMate_inr h₂ hp⟩⟩
    · exact Or.inl (by rw [glueMate, if_neg h])
  · exact Or.inl rfl

/-- `glueMate` is an involution for a matching injective both ways. -/
theorem glueMate_involutive [DecidableEq Y] {y : Y} {M : Finset (ℕ × ℕ)}
    (h₁ : Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ))) (h₂ : Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ))) :
    Function.Involutive (glueMate (X := X) y M) := by
  intro x
  rcases glueMate_cases (y := y) h₁ h₂ x with h | ⟨p, hp, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
  · rw [h, h]
  · rw [h, glueMate_inr h₂ hp]
  · rw [h, glueMate_inl h₁ hp]

/-- `glueEdge` is an involution. -/
theorem glueEdge_involutive (D : JacobiDiagram X Y) (C : JacobiDiagram (.twist 0) Unit) :
    Function.Involutive (glueEdge D C) := by
  rintro (x | x)
  · exact congrArg Sum.inl (D.pair_pair x)
  · exact congrArg Sum.inr (C.pair_pair x)

/-- A survivor is fixed by `glueMate`. -/
theorem glueMate_eq_of_glueAlive [DecidableEq Y] {y : Y} {D : JacobiDiagram X Y}
    {C : JacobiDiagram (.twist 0) Unit} {M : Finset (ℕ × ℕ)}
    (h₁ : Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ))) (h₂ : Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ)))
    {a : HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit} (ha : JacobiWheels.GlueAlive y D C M a) :
    glueMate y M a = a := by
  rcases glueMate_cases (y := y) h₁ h₂ a with h | ⟨p, hp, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
  · exact h
  · exfalso
    rcases ha with ⟨x, -, hx, hne⟩ | ⟨x, -, hx, -⟩
    · exact hne p hp (Sum.inl_injective hx).symm
    · cases hx
  · exfalso
    rcases ha with ⟨x, -, hx, -⟩ | ⟨x, -, hx, hne⟩
    · cases hx
    · exact hne p hp (Sum.inr_injective hx).symm

/-- A half-edge of `D ⊔ C` fixed by `glueMate` is a survivor. -/
theorem glueAlive_of_glueMate_eq [DecidableEq Y] {y : Y} {D : JacobiDiagram X Y}
    {C : JacobiDiagram (.twist 0) Unit} {M : Finset (ℕ × ℕ)}
    (h₁ : Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ))) (h₂ : Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ)))
    {b : HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit} (hb : b ∈ D.ends.disjSum C.ends)
    (hG : glueMate y M b = b) : JacobiWheels.GlueAlive y D C M b := by
  rcases b with x | x
  · refine Or.inl ⟨x, Finset.inl_mem_disjSum.1 hb, rfl, fun p hp hx => ?_⟩
    subst hx
    rw [glueMate_inl h₁ hp] at hG
    cases hG
  · refine Or.inr ⟨x, Finset.inr_mem_disjSum.1 hb, rfl, fun p hp hx => ?_⟩
    subst hx
    rw [glueMate_inr h₂ hp] at hG
    cases hG

/-- `GluePartner`, PROVED: from a survivor of a gluing along a matching of legs, the path of
steps reaches another survivor (the half-way point of its orbit under `glueMate ∘ glueEdge`). -/
theorem gluePartner : GluePartner (X := X) (Y := Y) := by
  classical
  intro y D C M hM h₁ h₂ a ha
  have hES : ∀ x ∈ D.ends.disjSum C.ends, glueEdge D C x ∈ D.ends.disjSum C.ends := by
    rintro (x | x) hx
    · exact Finset.inl_mem_disjSum.2
        (JacobiWheels.pair_mem_ends_of_mem (Finset.inl_mem_disjSum.1 hx))
    · exact Finset.inr_mem_disjSum.2
        (JacobiWheels.pair_mem_ends_of_mem (Finset.inr_mem_disjSum.1 hx))
  have hGS : ∀ x ∈ D.ends.disjSum C.ends, glueMate y M x ∈ D.ends.disjSum C.ends := by
    intro x hx
    rcases glueMate_cases (y := y) h₁ h₂ x with h | ⟨p, hp, ⟨-, h⟩ | ⟨-, h⟩⟩
    · rw [h]; exact hx
    · rw [h]
      exact Finset.inr_mem_disjSum.2 (mem_legIndices.1 (Finset.mem_product.1 (hM hp)).2)
    · rw [h]
      exact Finset.inl_mem_disjSum.2 (mem_legIndices.1 (Finset.mem_product.1 (hM hp)).1)
  have hmove : ∀ x ∈ D.ends.disjSum C.ends, glueEdge D C x ≠ x := by
    rintro (x | x) hx h
    · exact (D.pair_eq_self x).1 (Sum.inl_injective h) (Finset.inl_mem_disjSum.1 hx)
    · exact (C.pair_eq_self x).1 (Sum.inr_injective h) (Finset.inr_mem_disjSum.1 hx)
  have haS : a ∈ D.ends.disjSum C.ends := by
    rcases ha with ⟨x, hx, rfl, -⟩ | ⟨x, hx, rfl, -⟩
    · exact Finset.inl_mem_disjSum.2 hx
    · exact Finset.inr_mem_disjSum.2 hx
  have hS := iterate_comp_mem _ hES hGS haS
  have reach : ∀ k, Relation.ReflTransGen (JacobiWheels.GlueStep y D C M) a
      ((glueMate y M ∘ glueEdge D C)^[k] a) := by
    intro k
    induction k with
    | zero => exact .refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hedge : JacobiWheels.GlueStep y D C M ((glueMate y M ∘ glueEdge D C)^[k] a)
          (glueEdge D C ((glueMate y M ∘ glueEdge D C)^[k] a)) := by
        have hu := hS k
        generalize (glueMate y M ∘ glueEdge D C)^[k] a = u at hu ⊢
        rcases u with x | x
        · exact Or.inl ⟨x, Finset.inl_mem_disjSum.1 hu, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨x, Finset.inr_mem_disjSum.1 hu, rfl, rfl⟩)
      refine (ih.tail hedge).trans ?_
      show Relation.ReflTransGen _ (glueEdge D C ((glueMate y M ∘ glueEdge D C)^[k] a))
        (glueMate y M (glueEdge D C ((glueMate y M ∘ glueEdge D C)^[k] a)))
      generalize glueEdge D C ((glueMate y M ∘ glueEdge D C)^[k] a) = v
      rcases glueMate_cases (y := y) h₁ h₂ v with h | ⟨p, hp, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
      · rw [h]
      · exact .single (Or.inr (Or.inr ⟨p, hp, Or.inl ⟨rfl, h⟩⟩))
      · exact .single (Or.inr (Or.inr ⟨p, hp, Or.inr ⟨rfl, h⟩⟩))
  obtain ⟨m, hGm, hne⟩ := exists_iterate_comp_fixed (glueEdge_involutive D C)
    (glueMate_involutive h₁ h₂) _ hES hGS hmove haS (glueMate_eq_of_glueAlive h₁ h₂ ha)
  exact ⟨_, glueAlive_of_glueMate_eq h₁ h₂ (hS m) hGm, hne.symm, reach m⟩

end Gluing

end JacobiDiagram
