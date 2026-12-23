/-
Tests for the Garside element of an Artin monoid.
-/
import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.Lemmas.Links3.Coxeter.Longest
import Canon.Lemmas.Links3.Coxeter.SimpleElement
import Canon.Lemmas.Links3.Coxeter.WeakMeet
import Canon.Published3.Coxeter.GarsideElement
import Canon.Published3.Garside.GarsideMonoid

/-!
# Tests for the Garside element of an Artin monoid

* The Garside element is a left and right multiple of every simple element, and one itself.
* Its square is central.
* It is a Garside element in the sense of Garside monoids.
* In type `A₂` it is `σ₀ σ₁ σ₀`.
-/

namespace Published3.Coxeter.GarsideElementSanity

open ArtinMonoid CoxeterSystem

variable {B : Type*} (M : CoxeterMatrix B)

/-- The factors of a simple element are simple elements. -/
theorem exists_eq_simpleElement {a b : ArtinMonoid M} {w : M.Group}
    (h : a * b = simpleElement M w) :
    ∃ u, a = simpleElement M u ∧ b = simpleElement M (u⁻¹ * w) := by
  let f (s : B) : M.Group × Multiplicative ℕ := (M.toCoxeterSystem.simple s, .ofAdd 1)
  have hf (ω : List B) :
      (ω.map f).prod = (M.toCoxeterSystem.wordProd ω, .ofAdd ω.length) := by
    induction ω with
    | nil => rfl
    | cons s ω ih =>
      rw [List.map_cons, List.prod_cons, ih, wordProd_cons, List.length_cons, add_comm]
      rfl
  let φ : ArtinMonoid M →* M.Group × Multiplicative ℕ := PresentedMonoid.lift f (by
    rintro _ _ ⟨s, t, -, -, rfl, rfl⟩
    rw [FreeMonoid.lift_ofList, FreeMonoid.lift_ofList, hf, hf, wordProd_braidWord_eq]
    simp [braidWord, M.symmetric t s])
  have hφ (ω : List B) : φ (ω.map (generator M)).prod =
      (M.toCoxeterSystem.wordProd ω, .ofAdd ω.length) := by
    rw [map_list_prod, List.map_map, ← hf]
    rfl
  have hw (x : ArtinMonoid M) : ∃ ω : List B, x = (ω.map (generator M)).prod := by
    have hx : x ∈ Submonoid.closure (Set.range (generator M)) :=
      (PresentedMonoid.closure_range_of (braidRel M)).symm ▸ Submonoid.mem_top x
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact ⟨[s], (mul_one _).symm⟩
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨ω, rfl⟩ := hx
      obtain ⟨ω', rfl⟩ := hy
      exact ⟨ω ++ ω', by rw [List.map_append, List.prod_append]⟩
  obtain ⟨ω, rfl⟩ := hw a
  obtain ⟨ω', rfl⟩ := hw b
  obtain ⟨ω₀, hω₀, rfl⟩ := M.toCoxeterSystem.exists_isReduced w
  rw [simpleElement_wordProd M hω₀, ← List.prod_append, ← List.map_append] at h
  have h1 := congrArg φ h
  rw [hφ, hφ, Prod.mk.injEq, Multiplicative.ofAdd.injective.eq_iff] at h1
  have hr : M.toCoxeterSystem.IsReduced (ω ++ ω') := by
    rw [CoxeterSystem.IsReduced, h1.1, h1.2, hω₀.eq]
  have hl := hr.take ω.length
  have hl' := hr.drop ω.length
  rw [List.take_left] at hl
  rw [List.drop_left] at hl'
  refine ⟨_, (simpleElement_wordProd M hl).symm, ?_⟩
  rw [← h1.1, wordProd_append, inv_mul_cancel_left, simpleElement_wordProd M hl']

variable [Finite M.Group]

/-- The longest element of the Coxeter group. -/
noncomputable abbrev longest : M.Group :=
  M.toCoxeterSystem.parabolicLongestElement Set.univ inferInstance

theorem length_le (w : M.Group) :
    M.toCoxeterSystem.length w ≤ M.toCoxeterSystem.length (longest M) := by
  have h := (Set.exists_max_image (M.toCoxeterSystem.parabolicSubgroup Set.univ : Set M.Group)
    M.toCoxeterSystem.length (Set.toFinite _) ⟨1, one_mem _⟩).choose_spec.2 w
  refine h ?_
  rw [parabolicSubgroup, Set.image_univ, M.toCoxeterSystem.subgroup_closure_range_simple]
  exact Subgroup.mem_top w

theorem length_add (w : M.Group) :
    M.toCoxeterSystem.length w + M.toCoxeterSystem.length (w⁻¹ * longest M) =
      M.toCoxeterSystem.length (longest M) :=
  le_of_forall_isLeftDescent (fun i => lt_of_le_of_ne (length_le M _)
    (M.toCoxeterSystem.length_simple_mul_ne _ i)) w

/-- The Garside element is a right multiple of every simple element. -/
theorem simpleElement_mul_eq (w : M.Group) :
    simpleElement M w * simpleElement M (w⁻¹ * longest M) = garsideElement M := by
  rw [simpleElement_mul M (by rw [mul_inv_cancel_left, length_add]), mul_inv_cancel_left]
  rfl

theorem longest_inv : (longest M)⁻¹ = longest M := by
  have h := length_add M (longest M)⁻¹
  rw [inv_inv, length_inv] at h
  exact inv_eq_of_mul_eq_one_left (M.toCoxeterSystem.length_eq_zero_iff.1 (by omega))

/-- A simple element passes the Garside element and becomes a simple element. -/
theorem simpleElement_mul_garsideElement (w : M.Group) :
    simpleElement M w * garsideElement M =
      garsideElement M * simpleElement M (longest M * w * longest M) := by
  have h := simpleElement_mul_eq M (w⁻¹ * longest M)
  rw [mul_inv_rev, inv_inv, longest_inv] at h
  nth_rw 1 [← h]
  rw [← mul_assoc, simpleElement_mul_eq]

theorem simpleElement_sq_comm (w : M.Group) :
    simpleElement M w * garsideElement M ^ 2 = garsideElement M ^ 2 * simpleElement M w := by
  have h : longest M * (longest M * w * longest M) * longest M = w := by
    have hl : longest M * longest M = 1 := by
      nth_rw 1 [← longest_inv]
      exact inv_mul_cancel _
    rw [mul_assoc, mul_assoc, hl, mul_one, ← mul_assoc, hl, one_mul]
  rw [pow_two, ← mul_assoc, simpleElement_mul_garsideElement, mul_assoc,
    simpleElement_mul_garsideElement, h, mul_assoc]

/-- The square of the Garside element is central. -/
theorem garsideElement_sq_comm (x : ArtinMonoid M) :
    x * garsideElement M ^ 2 = garsideElement M ^ 2 * x := by
  have h : x ∈ Submonoid.closure (Set.range (generator M)) :=
    (PresentedMonoid.closure_range_of (braidRel M)).symm ▸ Submonoid.mem_top x
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [← simpleElement_simple, simpleElement_sq_comm]
  | one => rw [one_mul, mul_one]
  | mul x y _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- The Garside element of an Artin monoid is a Garside element in the sense of Garside monoids. -/
theorem isGarsideElement_garsideElement : IsGarsideElement (garsideElement M) where
  dvd_iff a := by
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨u, rfl, -⟩ := exists_eq_simpleElement M hb.symm
      refine ⟨simpleElement M (longest M * u⁻¹), ?_⟩
      rw [← simpleElement_mul_eq M (longest M * u⁻¹), mul_inv_rev, inv_inv, inv_mul_cancel_right]
    · rintro ⟨b, hb⟩
      obtain ⟨u, -, rfl⟩ := exists_eq_simpleElement M hb.symm
      exact ⟨_, (simpleElement_mul_eq M _).symm⟩
  closure_divisors := by
    refine top_le_iff.1 ((PresentedMonoid.closure_range_of (braidRel M)).symm.le.trans
      (Submonoid.closure_mono ?_))
    rintro _ ⟨s, rfl⟩
    change generator M s ∣ garsideElement M
    rw [← simpleElement_simple]
    exact ⟨_, (simpleElement_mul_eq M _).symm⟩

/-- An element with all simple reflections as left descents is the longest one. -/
theorem eq_longest {u : M.Group} (h : ∀ i, M.toCoxeterSystem.IsLeftDescent u i) :
    u = longest M := by
  have h1 : _ + _ = _ := le_of_forall_isLeftDescent h (longest M)
  have h2 := length_le M u
  exact (inv_mul_eq_one.1 (M.toCoxeterSystem.length_eq_zero_iff.1 (by omega))).symm

/-- In type `A₂` the Garside element is `σ₀ σ₁ σ₀`. -/
theorem garsideElement_typeA [Finite (CoxeterMatrix.A 2).Group] :
    garsideElement (.A 2) = generator (.A 2) 0 * generator (.A 2) 1 * generator (.A 2) 0 := by
  let cs := (CoxeterMatrix.A 2).toCoxeterSystem
  have h0 : cs.IsReduced [0, 1, 0] :=
    isReduced_alternatingWord cs (i := 1) (j := 0) (k := 3) (Or.inr (by decide))
  have h1 : cs.IsReduced [1, 0, 1] :=
    isReduced_alternatingWord cs (i := 0) (j := 1) (k := 3) (Or.inr (by decide))
  have h01 : cs.wordProd [0, 1, 0] = cs.wordProd [1, 0, 1] := cs.wordProd_braidWord_eq 1 0
  have hu : cs.wordProd [0, 1, 0] = longest (.A 2) := by
    refine eq_longest _ fun i => ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact isLeftDescent_of_isReduced_cons h0
    · rw [h01]
      exact isLeftDescent_of_isReduced_cons h1
  have h := simpleElement_wordProd _ h0
  rw [hu] at h
  exact h.trans (by simp [mul_assoc])

/-- The Coxeter group of type `A₂` is finite. -/
example : Finite (CoxeterMatrix.A 2).Group :=
  Finite.of_injective _ (SymmetricCoxeter.π_injective 2)

end Published3.Coxeter.GarsideElementSanity
