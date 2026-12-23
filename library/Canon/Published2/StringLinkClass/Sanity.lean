/-
Tests for the group of moves of the link-homotopy classes of string links.
-/
import Canon.Published2.StringLinkClass
import Canon.Knot.DiscStringLink.Markov.Sanity

/-!
# Tests for the group of moves

The orbits of the group are the classes of the string links with link-homotopic closures
(`linkHomotopic_closure_iff`).  On two strands the group is trivial (`moveGroup_two`), on three it
is not (`moveGroup_three_ne_bot`).
-/

namespace Published2.StringLinkClass.Tests

open DiscStringLink DiscStringLink.ClassSanity unitInterval

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc}

/-- A homomorphism that kills a unit kills its inverse. -/
theorem map_inv_eq_one {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) {u : Mˣ}
    (h : f (u : M) = 1) : f (↑u⁻¹ : M) = 1 := by
  have h1 := map_mul f ↑u⁻¹ (u : M)
  rw [Units.inv_mul, map_one, h, mul_one] at h1
  exact h1.symm

/-- Conjugation by an element `y` of the kernel of a split homomorphism `δ`, on the factor in the
kernel alone, is a permutation. -/
theorem exists_perm {M N : Type*} [Monoid M] [Monoid N] (hM : ∀ a : M, IsUnit a) (δ : M →* N)
    (s : N →* M) (h : ∀ a, δ (s a) = a) {y : Mˣ} (hy : δ y = 1) :
    ∃ π : Equiv.Perm M, ∀ x, ∃ k, δ k = 1 ∧ x = k * s (δ x) ∧ π x = y * k * ↑y⁻¹ * s (δ x) := by
  choose w hw using fun x => hM (s (δ x))
  have hk (x : M) : δ (x * ↑(w x)⁻¹) = 1 := by
    have h1 : δ (w x) = δ x := by rw [hw, h]
    rw [map_mul, ← h1, ← map_mul, Units.mul_inv, map_one]
  let f (y : Mˣ) (x : M) : M := y * (x * ↑(w x)⁻¹) * ↑y⁻¹ * w x
  have hf {y : Mˣ} (hy : δ y = 1) (x : M) : f y⁻¹ (f y x) = x := by
    have h1 : δ (f y x) = δ x := by
      simp only [f]
      rw [map_mul, map_mul, map_mul, hy, map_inv_eq_one δ hy, hk, hw, h, one_mul, one_mul, one_mul]
    have h2 : w (f y x) = w x := Units.ext (by rw [hw, hw, h1])
    change ↑y⁻¹ * (f y x * ↑(w (f y x))⁻¹) * ↑(y⁻¹)⁻¹ * ↑(w (f y x)) = x
    rw [h2, inv_inv]
    simp only [f, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, Units.inv_mul, mul_one]
  refine ⟨⟨f y, f y⁻¹, hf hy, fun x => ?_⟩, fun x => ⟨x * ↑(w x)⁻¹, hk x, ?_, ?_⟩⟩
  · have h1 := hf (map_inv_eq_one δ hy) x
    rwa [inv_inv] at h1
  · rw [← hw, Units.inv_mul_cancel_right]
  · rw [← hw]
    rfl

/-- Property: every move is the action of an element of the group. -/
theorem exists_mem_moveGroup_of_isMove {α : Fin (n + 1) → C(I, ℂ)} {x x' : HomotopyClass p}
    (h : HomotopyClass.IsMove α x x') : ∃ π ∈ moveGroup (p := p) α, π x = x' := by
  obtain ⟨-, ⟨g, rfl⟩ | ⟨i, hα, k, u, y, hk, hy, hu, rfl, rfl⟩⟩ := h
  · exact ⟨g.mulLeft.trans g⁻¹.mulRight, Subgroup.subset_closure (Or.inl ⟨g, fun _ => rfl⟩), rfl⟩
  · obtain ⟨s, hs, hsec⟩ := LinkHomotopy.exists_insertionHom hα
    obtain ⟨π, hπ⟩ := exists_perm LinkHomotopy.isUnit_homotopyClass
      (HomotopyClass.sublinkHom i.succAboveEmb) s hsec hy
    refine ⟨π, Subgroup.subset_closure (Or.inr ⟨i, y, hy, fun x => ?_⟩), ?_⟩
    · obtain ⟨k, hk, hx, hx'⟩ := hπ x
      exact ⟨k, _, hk, (hs _ _).2 rfl, hx, hx'⟩
    · obtain ⟨k', hk', hx, hx'⟩ := hπ (k * u)
      rw [(hs _ _).1 hu] at hx hx'
      obtain ⟨v, rfl⟩ := LinkHomotopy.isUnit_homotopyClass u
      rw [hx', (Units.mul_left_inj v).1 hx]

/-- Property: the orbits of the group are the classes of the string links with link-homotopic
closures. -/
theorem linkHomotopic_closure_iff {α : Fin (n + 1) → C(I, ℂ)} (hα : ∀ i, IsEscapeArc p i (α i))
    (γ γ' : DiscStringLink p) : Knot.LinkHomotopic γ.closure γ'.closure ↔
      ∃ π ∈ moveGroup (p := p) α, π (.mk γ) = .mk γ' := by
  constructor
  · intro h
    have h1 : LinkHomotopy.Moves α (LinkHomotopy.classEquiv p (.mk γ))
        (LinkHomotopy.classEquiv p (.mk γ')) :=
      LinkHomotopy.Star.moves_of_linkHomotopic hα (c := LinkHomotopy.Config.ofDisc γ)
        (c' := LinkHomotopy.Config.ofDisc γ') (by
          rwa [LinkHomotopy.Config.closure_ofDisc, LinkHomotopy.Config.closure_ofDisc])
    have h2 : Relation.ReflTransGen (HomotopyClass.IsMove α) (.mk γ) (.mk γ') := by
      simpa [LinkHomotopy.Moves] using h1
    generalize HomotopyClass.mk γ' = y at h2
    induction h2 with
    | refl => exact ⟨1, one_mem _, rfl⟩
    | tail _ hmove ih =>
      obtain ⟨π, hπ, h3⟩ := ih
      obtain ⟨π', hπ', h4⟩ := exists_mem_moveGroup_of_isMove hmove
      exact ⟨π' * π, mul_mem hπ' hπ, (congrArg π' h3).trans h4⟩
  · rintro ⟨π, hπ, h⟩
    induction hπ using Subgroup.closure_induction generalizing γ γ' with
    | mem π hπ =>
      refine LinkHomotopy.linkHomotopic_closure_of_isMove hα (h ▸ ⟨hα, ?_⟩)
      rcases hπ with ⟨g, hg⟩ | ⟨i, y, hy, hπ⟩
      · exact Or.inl ⟨g, hg _⟩
      · obtain ⟨k, u, hk, hu, hx, hx'⟩ := hπ (.mk γ)
        exact Or.inr ⟨i, hα i, k, u, y, hk, hy, hu, hx, hx'⟩
    | one => exact MarkovSanity.closure_linkHomotopic (HomotopyClass.mk_eq_mk_iff.1 h)
    | mul π π' _ _ hπ hπ' =>
      obtain ⟨δ, hδ⟩ := (π' (.mk γ)).exists_mk_eq
      exact (hπ' γ δ hδ.symm).trans (hπ δ γ' ((congrArg π hδ).trans h))
    | inv π _ hπ => exact (hπ γ' γ ((congrArg π h.symm).trans (π.apply_symm_apply _))).symm

/-- Value: on two strands the group is trivial, because the classes commute. -/
theorem moveGroup_two (q : Fin 2 ↪ openDisc) (α : Fin 2 → C(I, ℂ)) :
    moveGroup (p := q) α = ⊥ := by
  obtain ⟨e⟩ := homotopyClass_two q
  have hc (x y : HomotopyClass q) : x * y = y * x :=
    e.injective (by rw [map_mul, map_mul, mul_comm])
  refine Subgroup.closure_eq_bot_iff.2 fun π hπ => Equiv.ext fun x => ?_
  rcases hπ with ⟨g, hg⟩ | ⟨i, y, -, hπ⟩
  · rw [hg, hc g, Units.mul_inv_cancel_right]
    rfl
  · obtain ⟨k, u, -, -, hx, hx'⟩ := hπ x
    rw [hx', hc y, Units.mul_inv_cancel_right, ← hx]
    rfl

/-- Example: on three strands the group is not trivial. -/
theorem moveGroup_three_ne_bot (q : Fin 3 ↪ openDisc) (α : Fin 3 → C(I, ℂ)) :
    moveGroup (p := q) α ≠ ⊥ := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : HomotopyClass q, x * y ≠ y * x := by
    simpa only [not_forall] using
      SplittingSanity.not_commutative_three (LinkHomotopy.isIterated_homotopyClass q)
  obtain ⟨g, rfl⟩ := LinkHomotopy.isUnit_homotopyClass x
  intro h
  have h1 : g.mulLeft.trans g⁻¹.mulRight ∈ moveGroup (p := q) α :=
    Subgroup.subset_closure (Or.inl ⟨g, fun _ => rfl⟩)
  rw [h, Subgroup.mem_bot] at h1
  have h2 : ↑g * y * ↑g⁻¹ = y := DFunLike.congr_fun h1 y
  exact hxy ((Units.mul_inv_eq_iff_eq_mul g).1 h2)

end Published2.StringLinkClass.Tests
