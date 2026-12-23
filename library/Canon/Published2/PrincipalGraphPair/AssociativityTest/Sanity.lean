import Canon.Lemmas.Links2.PrincipalGraphPair.SelfDualHaagerup
import Canon.Published2.PrincipalGraphPair.AssociativityTest

/-!
# Tests of the associativity test

A pair satisfies the associativity constraint exactly when it passes the test at every depth. The
test at depth `n` depends on the part of the pair up to depth `n` only. The Haagerup graphs with all
even vertices self-dual pass the test at depth five and fail it at depth six.
-/

namespace Published2.PrincipalGraphPair.AssociativityTest.Sanity

open Published2.PointedGraph

variable {V W V' W' : Type} (P : PrincipalGraphPair V W) (Q : PrincipalGraphPair V' W')

/-- The depth of a vertex of a pair. -/
noncomputable def pairDepth : V ⊕ W → ℕ∞ :=
  Sum.elim (depth P.principal) (depth P.dualPrincipal)

/-- Depths are finite. -/
theorem exists_pairDepth_eq (x : V ⊕ W) : ∃ n : ℕ, pairDepth P x = n := by
  have h : pairDepth P x ≠ ⊤ := by
    cases x
    exacts [depth_ne_top P.isConnected_principal _, depth_ne_top P.isConnected_dualPrincipal _]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  exact ⟨n, hn.symm⟩

/-- Characterisation. The associativity constraint holds exactly when the test is passed at every
depth. -/
theorem isAssociative_iff_forall_isAssociativeBelow :
    P.IsAssociative ↔ ∀ n, P.IsAssociativeBelow n := by
  refine ⟨fun h n x y _ _ => h x y, fun h x y => ?_⟩
  obtain ⟨m, hm⟩ := exists_pairDepth_eq P x
  obtain ⟨n, hn⟩ := exists_pairDepth_eq P y
  refine h (m + n + 1) x y ?_ ?_
  · change pairDepth P x < _
    rw [hm]
    exact_mod_cast (by omega : m < m + n + 1)
  · change pairDepth P y ≤ _
    rw [hn]
    exact_mod_cast (by omega : n ≤ m + n + 1)

/-- The depths of the ends of an edge differ by at most one. -/
theorem pairDepth_le_add_one {x y : V ⊕ W} (h : P.adj x y ≠ 0) :
    pairDepth P y ≤ pairDepth P x + 1 := by
  cases x <;> cases y
  · exact depth_le_depth_add_one h
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact depth_le_depth_add_one h

/-- A map of the middle vertices that keeps the numbers of edges gives a map of the paths. -/
theorem nonempty_embedding {Z Z' : Type} {a b : Z → ℕ} {a' b' : Z' → ℕ}
    (g : ∀ z, a z ≠ 0 → b z ≠ 0 → Z') (hg : ∀ z w h1 h2 h3 h4, g z h1 h2 = g w h3 h4 → z = w)
    (ha : ∀ z h1 h2, a' (g z h1 h2) = a z) (hb : ∀ z h1 h2, b' (g z h1 h2) = b z) :
    Nonempty ((Σ z, Fin (a z) × Fin (b z)) ↪ Σ z, Fin (a' z) × Fin (b' z)) := by
  refine ⟨⟨fun p => ⟨g p.1 p.2.1.pos.ne' p.2.2.pos.ne', Fin.cast (ha _ _ _).symm p.2.1,
    Fin.cast (hb _ _ _).symm p.2.2⟩, ?_⟩⟩
  rintro ⟨z, i, j⟩ ⟨w, i', j'⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := hg _ _ _ _ _ _ h1
  have h3 := eq_of_heq h2
  simp only [Prod.mk.injEq, Fin.cast_inj] at h3
  rw [h3.1, h3.2]

/-- The dual of a vertex of depth at most `n`. -/
def dualBelow {n : ℕ} (x : {x // pairDepth P x ≤ n}) : {x // pairDepth P x ≤ n} :=
  ⟨P.dual x, (P.depth_dual x).trans_le x.2⟩

variable {P Q} in
/-- Two pairs agree up to depth `n`: a bijection of their vertices of depth at most `n` keeps
depths, edges and duals. -/
structure AgreeBelow {n : ℕ} (f : {x // pairDepth P x ≤ n} ≃ {x // pairDepth Q x ≤ n}) : Prop where
  depth : ∀ x, pairDepth Q (f x) = pairDepth P x
  adj : ∀ x y, Q.adj (f x) (f y) = P.adj x y
  dual : ∀ x, Q.dual (f x) = f (dualBelow P x)

namespace AgreeBelow

variable {P Q} {n : ℕ} {f : {x // pairDepth P x ≤ n} ≃ {x // pairDepth Q x ≤ n}}

/-- The inverse bijection. -/
theorem symm (h : AgreeBelow f) : AgreeBelow f.symm where
  depth x := by simpa using (h.depth (f.symm x)).symm
  adj x y := by simpa using (h.adj (f.symm x) (f.symm y)).symm
  dual x := by
    have h1 := h.dual (f.symm x)
    rw [f.apply_symm_apply] at h1
    have h2 : dualBelow Q x = f (dualBelow P (f.symm x)) := Subtype.ext h1
    rw [h2, f.symm_apply_apply]
    rfl

/-- The bijection maps the paths of either kind. -/
theorem nonempty_embedding (h : AgreeBelow f) {x y : {x // pairDepth P x ≤ n}}
    (hx : pairDepth P x < n) :
    Nonempty ((Σ z, Fin (P.adj x z) × Fin (P.adj (P.dual z) (P.dual y))) ↪
      Σ z, Fin (Q.adj (f x) z) × Fin (Q.adj (Q.dual z) (Q.dual (f y)))) ∧
    Nonempty ((Σ z, Fin (P.adj (P.dual x) (P.dual z)) × Fin (P.adj z y)) ↪
      Σ z, Fin (Q.adj (Q.dual (f x)) (Q.dual z)) × Fin (Q.adj z (f y))) := by
  have hle : ∀ {a b : V ⊕ W}, pairDepth P a < n → P.adj a b ≠ 0 → pairDepth P b ≤ n :=
    fun ha hab => (pairDepth_le_add_one P hab).trans (Order.add_one_le_of_lt ha)
  have hd : ∀ a, pairDepth P (P.dual a) = pairDepth P a := P.depth_dual
  constructor
  · refine Sanity.nonempty_embedding (fun z h1 _ => f ⟨z, hle hx h1⟩) ?_ ?_ ?_
    · intro z w h1 h2 h3 h4 h5
      exact congrArg Subtype.val (f.injective (Subtype.ext h5))
    · exact fun z _ _ => h.adj x _
    · intro z _ _
      rw [h.dual, h.dual, h.adj]
      rfl
  · refine Sanity.nonempty_embedding
      (fun z h1 _ => f ⟨z, by rw [← hd]; exact hle (by rwa [hd]) h1⟩) ?_ ?_ ?_
    · intro z w h1 h2 h3 h4 h5
      exact congrArg Subtype.val (f.injective (Subtype.ext h5))
    · intro z _ _
      rw [h.dual, h.dual, h.adj]
      rfl
    · exact fun z _ _ => h.adj _ y

/-- The bijection gives equally many paths of either kind. -/
theorem nonempty_equiv (h : AgreeBelow f) {x y : {x // pairDepth P x ≤ n}}
    (hx : pairDepth P x < n) :
    Nonempty ((Σ z, Fin (P.adj x z) × Fin (P.adj (P.dual z) (P.dual y))) ≃
      Σ z, Fin (Q.adj (f x) z) × Fin (Q.adj (Q.dual z) (Q.dual (f y)))) ∧
    Nonempty ((Σ z, Fin (P.adj (P.dual x) (P.dual z)) × Fin (P.adj z y)) ≃
      Σ z, Fin (Q.adj (Q.dual (f x)) (Q.dual z)) × Fin (Q.adj z (f y))) := by
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := h.nonempty_embedding (y := y) hx
  have h1 := h.symm.nonempty_embedding (x := f x) (y := f y) (by rwa [h.depth])
  rw [f.symm_apply_apply, f.symm_apply_apply] at h1
  obtain ⟨⟨a'⟩, ⟨b'⟩⟩ := h1
  exact ⟨a.antisymm a', b.antisymm b'⟩

/-- Property. The test at depth `n` depends on the part of the pair up to depth `n` only. -/
theorem isAssociativeBelow_iff (h : AgreeBelow f) : P.IsAssociativeBelow n ↔ Q.IsAssociativeBelow n := by
  constructor
  · intro h1 x y hx hy
    obtain ⟨x, rfl⟩ : ∃ x', (f x').1 = x := ⟨f.symm ⟨x, hx.le⟩, by simp⟩
    obtain ⟨y, rfl⟩ : ∃ y', (f y').1 = y := ⟨f.symm ⟨y, hy⟩, by simp⟩
    have hx' : pairDepth P x < n := by rwa [← h.depth]
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := h.nonempty_equiv (y := y) hx'
    obtain ⟨c⟩ := h1 x y hx' y.2
    exact ⟨a.symm.trans (c.trans b)⟩
  · intro h1 x y hx hy
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := h.nonempty_equiv (x := ⟨x, hx.le⟩) (y := ⟨y, hy⟩) hx
    obtain ⟨c⟩ := h1 (f ⟨x, hx.le⟩) (f ⟨y, hy⟩) (by
      change pairDepth Q _ < _
      rwa [h.depth]) (f ⟨y, hy⟩).2
    exact ⟨a.trans (c.trans b.symm)⟩

end AgreeBelow

/-! ### Example -/

/-- Example. With all even vertices self-dual the Haagerup graphs pass the test at depth five: the
error is not visible yet. -/
theorem isAssociativeBelow_five_selfDualHaagerup : selfDualHaagerup.IsAssociativeBelow 5 := by
  intro x y hx hy
  rw [nonempty_paths_equiv_iff]
  have h : ∀ x y, haagerupDepth x < 5 → haagerupDepth y ≤ 5 →
      ∑ z, selfDualHaagerup.adj x z * selfDualHaagerup.adj (selfDualHaagerup.dual z)
        (selfDualHaagerup.dual y) = ∑ z, selfDualHaagerup.adj (selfDualHaagerup.dual x)
          (selfDualHaagerup.dual z) * selfDualHaagerup.adj z y := by
    decide
  exact h x y (Nat.cast_lt.1 ((depth_haagerup x).symm.trans_lt hx))
    (Nat.cast_le.1 ((depth_haagerup y).symm.trans_le hy))

/-- At depth six they fail it. -/
theorem not_isAssociativeBelow_six_selfDualHaagerup : ¬ selfDualHaagerup.IsAssociativeBelow 6 := by
  intro h
  have h1 := h (.inl 5) (.inr 6) ((depth_haagerup _).trans_lt (by decide))
    ((depth_haagerup _).trans_le (by decide))
  rw [nonempty_paths_equiv_iff] at h1
  revert h1
  decide

end Published2.PrincipalGraphPair.AssociativityTest.Sanity
