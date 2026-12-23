import Canon.Topology.Knot.FiniteType.JacobiDiagram.RelabelKit

noncomputable section

open JacobiDiagram (HalfEdge)

local notation "𝕎" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1

namespace JacobiDiagram.RelabelKitSanity

universe u₁

variable (R : Type u₁) [CommRing R]

/-- The foot at position `t` on the circle of `○`. -/
abbrev f₀ (t : ℕ) : HalfEdge 𝕎 Empty := .foot (.inl ⟨0, Nat.one_pos⟩) t

/-- The one-chord diagram on `○`, its chord from position `a` to position `b`. -/
def chordAt (a b : ℕ) (hab : a ≠ b) : JacobiDiagram 𝕎 Empty where
  ends := {f₀ a, f₀ b}
  pair := Equiv.swap (f₀ a) (f₀ b)
  pair_pair e := Equiv.swap_apply_self _ _ e
  pair_eq_self e := by
    have hne : f₀ a ≠ f₀ b := fun h => hab (HalfEdge.foot.inj h).2
    rw [Finset.mem_insert, Finset.mem_singleton, ← not_ne_iff, Equiv.swap_apply_ne_self_iff]
    exact ⟨fun h h' => h ⟨hne, h'⟩, fun h h' => h h'.2⟩
  inner_mem v k _ h := by
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> cases h

/-- The half-edges of `chordAt a b`. -/
theorem mem_chordAt_ends {a b : ℕ} {hab : a ≠ b} {e : HalfEdge 𝕎 Empty} :
    e ∈ (chordAt a b hab).ends ↔ e = f₀ a ∨ e = f₀ b :=
  show e ∈ ({f₀ a, f₀ b} : Finset _) ↔ _ by rw [Finset.mem_insert, Finset.mem_singleton]

/-- The renaming of positions `0 ↦ 3`, `1 ↦ 5`. -/
abbrev φ₁ : Equiv.Perm ℕ := Equiv.swap 0 3 * Equiv.swap 1 5

/-- The chord at `{0, 1}` is isomorphic to the chord at `{3, 5}`. -/
theorem isIso_chordAt : IsIso (chordAt 0 1 (by decide)) (chordAt 3 5 (by decide)) := by
  have h0 : f₀ 3 = footPerm φ₁ (f₀ 0) := congrArg (HalfEdge.foot _) (by decide)
  have h1 : f₀ 5 = footPerm φ₁ (f₀ 1) := congrArg (HalfEdge.foot _) (by decide)
  refine ⟨footPerm φ₁, fun e => ?_, fun v => ⟨v, 0, fun k => ?_⟩, fun y => y.elim,
    fun _ => φ₁, fun j t => rfl, fun a s t hs _ _ => ?_, fun j s t u _ _ hu hst htu => ?_⟩
  · show Equiv.swap (f₀ 3) (f₀ 5) (footPerm φ₁ e) = footPerm φ₁ (Equiv.swap (f₀ 0) (f₀ 1) e)
    rw [h0, h1, Equiv.swap_apply_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  · rw [add_zero]; rfl
  · rcases mem_chordAt_ends.1 hs with h | h <;> cases h
  · have : u ≤ 1 := by
      rcases mem_chordAt_ends.1 hu with h | h <;> have := (HalfEdge.foot.inj h).2 <;> omega
    omega

/-- As a relator: `strut₀₁ − strut₃₅` on `○` is a renaming relator. -/
theorem relator_chordAt :
    Relator R true (.single (chordAt 0 1 (by decide)) 1 - .single (chordAt 3 5 (by decide)) 1) :=
  .iso isIso_chordAt

universe u₂

/-- `D` has no trivalent vertex. -/
def InnerFree {X : TangleSkeleton} {Y : Type u₂} (D : JacobiDiagram X Y) : Prop :=
  ∀ e ∈ D.ends, e.isInner = false

/-- A renaming keeping trivalent slots trivalent keeps `InnerFree`. -/
theorem innerFree_iff_of_isRelabel {X : TangleSkeleton} {Y : Type u₂}
    {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y} (hσ : IsRelabel σ D D')
    (hin : ∀ e, (σ e).isInner = e.isInner) : InnerFree D ↔ InnerFree D' := by
  refine ⟨fun h e he => ?_, fun h e he => ?_⟩
  · rw [← Equiv.apply_symm_apply σ e] at he ⊢
    rw [hin]
    exact h _ ((mem_ends_iff_of_isRelabel hσ _).1 he)
  · rw [← hin]
    exact h _ ((mem_ends_iff_of_isRelabel hσ e).2 he)

/-- A diagram with a trivalent slot is not `InnerFree`. -/
theorem not_innerFree {X : TangleSkeleton} {Y : Type u₂} {D : JacobiDiagram X Y} {v : ℕ}
    {k : Fin 3} (hv : HalfEdge.inner v k ∈ D.ends) : ¬ InnerFree D := fun h => by
  cases h _ hv

/-- A swap of two nonzero slots fixes every slot `0` (for any decidability instance). -/
theorem swap_inner_zero {X : TangleSkeleton} {Y : Type u₂} {inst : DecidableEq (HalfEdge X Y)}
    (v w x : ℕ) {k l : Fin 3} (hk : k ≠ 0) (hl : l ≠ 0) :
    @Equiv.swap _ inst (.inner v k) (.inner w l) (.inner x 0) = .inner x 0 :=
  @Equiv.swap_apply_of_ne_of_ne _ inst _ _ _ (fun h => hk (HalfEdge.inner.inj h).2.symm)
    (fun h => hl (HalfEdge.inner.inj h).2.symm)

/-- A swap of two feet keeps trivalent slots trivalent (for any decidability instance). -/
theorem swap_foot_isInner {X : TangleSkeleton} {Y : Type u₂} {inst : DecidableEq (HalfEdge X Y)}
    (j : Fin X.circles ⊕ Fin X.arcs) (t t' : ℕ) (e : HalfEdge X Y) :
    (@Equiv.swap _ inst (.foot j t) (.foot j t') e).isInner = e.isInner := by
  rw [@Equiv.swap_apply_def _ inst]
  split_ifs with h1 h2
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rfl

open Classical in
/-- The functional `ε` on `○`: one on a diagram without trivalent vertex, zero otherwise. -/
def ε : (JacobiDiagram 𝕎 Empty →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun D => if InnerFree D then 1 else 0

open Classical in
/-- `ε` on a basis vector. -/
theorem ε_single (D : JacobiDiagram 𝕎 Empty) :
    ε R (.single D 1) = if InnerFree D then 1 else 0 := by
  rw [ε, Finsupp.linearCombination_single, one_smul]

/-- `ε` vanishes on a basis vector with a trivalent slot. -/
theorem ε_single_of_mem {D : JacobiDiagram 𝕎 Empty} {v : ℕ} {k : Fin 3}
    (hv : HalfEdge.inner v k ∈ D.ends) : ε R (.single D 1) = 0 := by
  rw [ε_single, if_neg (not_innerFree hv)]

/-- `ε` agrees on diagrams related by a renaming that keeps trivalent slots trivalent. -/
theorem ε_single_eq {σ : Equiv.Perm (HalfEdge 𝕎 Empty)} {D D' : JacobiDiagram 𝕎 Empty}
    (hσ : IsRelabel σ D D') (hin : ∀ e, (σ e).isInner = e.isInner) :
    ε R (.single D 1) = ε R (.single D' 1) := by
  rw [ε_single, ε_single]
  by_cases hD : InnerFree D
  · rw [if_pos hD, if_pos ((innerFree_iff_of_isRelabel hσ hin).1 hD)]
  · rw [if_neg hD, if_neg fun h => hD ((innerFree_iff_of_isRelabel hσ hin).2 h)]

/-- `ε` kills every relator on `○` (renaming, AS, IHX and STU). -/
theorem ε_relator {r : JacobiDiagram 𝕎 Empty →₀ R} (hr : Relator R true r) : ε R r = 0 := by
  cases hr with
  | @iso D D' h =>
    obtain ⟨σ, hσ, hv, -, φ, hf, -⟩ := h
    have hin : ∀ e, (σ e).isInner = e.isInner := by
      rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
      · obtain ⟨w, r, hw⟩ := hv v; rw [hw]; rfl
      · exact y.elim
      · rw [hf]; rfl
    rw [map_sub, ε_single_eq R hσ hin, sub_self]
  | @as D D' _ h =>
    obtain ⟨v, hv, hσ⟩ := h
    have hv' := (mem_ends_iff_of_isRelabel hσ _).2 hv
    rw [swap_inner_zero v v v (by decide) (by decide)] at hv'
    rw [map_add, ε_single_of_mem R hv, ε_single_of_mem R hv', add_zero]
  | @ihx D₁ D₂ D₃ _ h =>
    obtain ⟨u, w, huw, hp, h12, h23⟩ := h
    have hfix : ∀ {inst : DecidableEq (HalfEdge 𝕎 Empty)},
        (@Equiv.swap _ inst (.inner u 1) (.inner u 2) * @Equiv.swap _ inst (.inner u 2)
          (.inner w 1)) (.inner u 0) = .inner u 0 := by
      intro inst
      rw [Equiv.Perm.mul_apply, swap_inner_zero u w u (by decide) (by decide),
        swap_inner_zero u u u (by decide) (by decide)]
    have h1 : HalfEdge.inner u 0 ∈ D₁.ends := by
      by_contra hn
      rw [(D₁.pair_eq_self _).2 hn] at hp
      exact huw (HalfEdge.inner.inj hp).1
    have h2 := (mem_ends_iff_of_isRelabel h12 _).2 h1
    rw [hfix] at h2
    have h3 := (mem_ends_iff_of_isRelabel h23 _).2 h2
    rw [hfix] at h3
    rw [map_add, map_add, ε_single_of_mem R h1, ε_single_of_mem R h2, ε_single_of_mem R h3,
      add_zero, add_zero]
  | @stu S T U h =>
    obtain ⟨v, j, t, t', -, hS0, -, hTU, -⟩ := h
    have hS : HalfEdge.inner v 0 ∈ S.ends := by
      by_contra hn
      rw [(S.pair_eq_self _).2 hn] at hS0
      cases hS0
    rw [map_add, map_sub, ε_single_of_mem R hS, ε_single_eq R hTU (swap_foot_isInner j t t'),
      zero_sub, neg_add_cancel]

/-- The one-chord diagram has no trivalent vertex. -/
theorem innerFree_chordAt (a b : ℕ) (hab : a ≠ b) : InnerFree (chordAt a b hab) :=
  fun e he => by rcases mem_chordAt_ends.1 he with rfl | rfl <;> rfl

/-- the class of the one-chord diagram in `A(○)` is not `0` (no framing relation; `A(○)` is
not trivial). -/
theorem chordAt_class_ne_zero [Nontrivial R] :
    (Submodule.Quotient.mk (.single (chordAt 0 1 (by decide)) 1) : JacobiSpace R 𝕎 Empty) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  have hker : Submodule.span R {r : JacobiDiagram 𝕎 Empty →₀ R | Relator R true r} ≤
      LinearMap.ker (ε R) :=
    Submodule.span_le.2 fun r hr => LinearMap.mem_ker.2 (ε_relator R hr)
  have h1 := LinearMap.mem_ker.1 (hker h)
  rw [ε_single, if_pos (innerFree_chordAt 0 1 (by decide))] at h1
  exact one_ne_zero h1

end JacobiDiagram.RelabelKitSanity
