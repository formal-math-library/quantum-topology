/-
Tests of the presentations of the groups of closed orbifolds with cone points.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.QuotientGroup
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Published3.Seifert.Orbifold

/-!
# The group of a closed orbifold with cone points, tested

The numbers of generators, the groups of the spindles, of the projective plane and of the orientable
surfaces, and the values of the orientation character.
-/

namespace Published3.SeifertOrbifoldSanity

open Published3.Seifert

/-- An orientable base has two generators for each handle, and one for each cone point. -/
theorem card_generator_orientable (g r : ℕ) : Nat.card (Generator g r true) = r + 2 * g := by
  let e : Generator g r true ≃ Fin r ⊕ Fin g ⊕ Fin g :=
    { toFun := fun x => match x with
        | .a i => .inl i
        | .u j => .inr (.inl j)
        | .v j => .inr (.inr j)
      invFun := fun x => match x with
        | .inl i => .a i
        | .inr (.inl j) => .u j
        | .inr (.inr j) => .v j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with i | j | j <;> rfl }
  rw [Nat.card_congr e]
  simp [two_mul]

/-- A base that is not orientable has one generator for each crosscap and each cone point. -/
theorem card_generator_nonorientable (g r : ℕ) : Nat.card (Generator g r false) = r + g := by
  let e : Generator g r false ≃ Fin r ⊕ Fin g :=
    { toFun := fun x => match x with
        | .a i => .inl i
        | .v j => .inr j
      invFun := fun x => match x with
        | .inl i => .a i
        | .inr j => .v j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with i | j <;> rfl }
  rw [Nat.card_congr e]
  simp

variable {o : Bool} {g r : ℕ} {α : Fin r → ℕ}

/-- All loops on an orientable surface keep the orientation. -/
theorem sign_orientable (x : Generator g r true) : x.sign = 1 := by
  cases x <;> rfl

/-- The generators that reverse the orientation are the cores of the crosscaps. -/
theorem sign_nonorientable (x : Generator g r false) : x.sign = -1 ↔ ∃ j, x = .v j := by
  rcases x with i | j | j
  · exact iff_of_false (by decide : (1 : ℤˣ) ≠ -1) fun ⟨_, h⟩ => nomatch h
  · exact iff_of_true rfl ⟨j, rfl⟩

/-- The generator of a cone point has the order of the cone point for an exponent. -/
theorem base_of_a_pow (i : Fin r) : (PresentedGroup.of (.a i) : OrbifoldGroup o g α) ^ α i = 1 := by
  have h := PresentedGroup.one_of_mem (rels := orbifoldRelators o g α)
    (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  rwa [map_pow] at h

/-- Elements of a group that satisfy the relations are the values of a homomorphism from the
orbifold fundamental group. -/
theorem exists_base_hom {G : Type*} [Group G] (y : Generator g r o → G)
    (h1 : ∀ i, y (.a i) ^ α i = 1) (h2 : FreeGroup.lift y (orbifoldWord g r o) = 1) :
    ∃ f : OrbifoldGroup o g α →* G, ∀ x, f (PresentedGroup.of x) = y x := by
  have hr : ∀ w ∈ orbifoldRelators o g α, FreeGroup.lift y w = 1 := by
    rintro w (rfl | ⟨i, rfl⟩)
    · exact h2
    · simpa using h1 i
  exact ⟨PresentedGroup.toGroup hr, fun x => PresentedGroup.toGroup.of hr⟩

/-- The orbifold fundamental group of the spindle, a sphere with two cone points of the orders `m`
and `n`, is cyclic of order `gcd m n`; so that of the teardrop is trivial. -/
theorem card_spindle (m n : ℕ) : Nat.card (OrbifoldGroup true 0 ![m, n]) = m.gcd n := by
  set x : OrbifoldGroup true 0 ![m, n] := PresentedGroup.of (.a 0) with hx
  set y : OrbifoldGroup true 0 ![m, n] := PresentedGroup.of (.a 1) with hy
  have hxm : x ^ m = 1 := base_of_a_pow (α := ![m, n]) 0
  have hyn : y ^ n = 1 := base_of_a_pow (α := ![m, n]) 1
  have hxy : y = x⁻¹ := by
    have h := PresentedGroup.one_of_mem (rels := orbifoldRelators true 0 ![m, n])
      (Set.mem_insert _ _)
    simp only [orbifoldWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      map_mul] at h
    exact (inv_eq_of_mul_eq_one_right h).symm
  have hz : Subgroup.zpowers x = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i | j | j, rfl⟩
    · fin_cases i
      · exact Subgroup.mem_zpowers _
      · change y ∈ Subgroup.zpowers x
        exact hxy ▸ Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
    · exact j.elim0
    · exact j.elim0
  have hm (k : ℕ) (hk : m.gcd n ∣ k) :
      Multiplicative.ofAdd (1 : ZMod (m.gcd n)) ^ k = 1 := by
    rw [← ofAdd_nsmul, nsmul_one, (ZMod.natCast_eq_zero_iff _ _).mpr hk, ofAdd_zero]
  obtain ⟨f, hf⟩ := exists_base_hom (o := true) (g := 0) (α := ![m, n]) (fun z => match z with
      | .a i => ![Multiplicative.ofAdd (1 : ZMod (m.gcd n)), (Multiplicative.ofAdd 1)⁻¹] i
      | .u j => j.elim0
      | .v j => j.elim0)
    (fun i => by
      fin_cases i
      · exact hm m (Nat.gcd_dvd_left m n)
      · exact (inv_pow _ _).trans (inv_eq_one.mpr (hm n (Nat.gcd_dvd_right m n))))
    (by simp [orbifoldWord, List.ofFn_succ])
  rw [← Subgroup.card_top, ← hz, Nat.card_zpowers]
  refine Nat.dvd_antisymm (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hxm) ?_) ?_
  · rw [← orderOf_inv, ← hxy]
    exact orderOf_dvd_of_pow_eq_one hyn
  · have h := orderOf_map_dvd f x
    rw [hf] at h
    change orderOf (Multiplicative.ofAdd (1 : ZMod (m.gcd n))) ∣ orderOf x at h
    rwa [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at h

/-- The orientation character is trivial for an orientable base. -/
theorem orientationCharacter_orientable :
    orientationCharacter α = (1 : OrbifoldGroup true g α →* ℤˣ) :=
  PresentedGroup.ext fun x => by cases x <;> exact PresentedGroup.toGroup.of _

/-- The orientation character is not trivial for a base with crosscaps. -/
theorem orientationCharacter_nonorientable (hg : 0 < g) :
    Function.Surjective (orientationCharacter α : OrbifoldGroup false g α →* ℤˣ) := by
  intro e
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨PresentedGroup.of (.v ⟨0, hg⟩), PresentedGroup.toGroup.of _⟩

/-- The fundamental group of the projective plane has two elements, and the one that is not trivial
reverses the orientation. -/
theorem projectivePlane_bijective :
    Function.Bijective (orientationCharacter ![] : OrbifoldGroup false 1 ![] →* ℤˣ) := by
  refine ⟨(injective_iff_map_eq_one _).mpr fun x hx => ?_,
    orientationCharacter_nonorientable Nat.one_pos⟩
  set v : OrbifoldGroup false 1 ![] := PresentedGroup.of (.v 0) with hv
  have h2 : v ^ 2 = 1 := by
    have h := PresentedGroup.one_of_mem (rels := orbifoldRelators false 1 ![]) (Set.mem_insert _ _)
    simp only [orbifoldWord, List.ofFn_zero, List.ofFn_succ, List.prod_nil, List.prod_cons, one_mul,
      mul_one, map_pow] at h
    exact h
  have hz : x ∈ Subgroup.zpowers v := by
    have : Subgroup.zpowers v = ⊤ := by
      rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨i | j | j, rfl⟩
      · exact i.elim0
      · fin_cases j
        exact Subgroup.mem_zpowers _
    exact this ▸ Subgroup.mem_top x
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hs : orientationCharacter ![] v = -1 := PresentedGroup.toGroup.of _
  rw [map_zpow, hs] at hx
  rcases Int.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [zpow_mul, zpow_ofNat, h2, one_zpow]
  · rw [zpow_add, zpow_mul, zpow_ofNat, neg_one_sq, one_zpow, one_mul, zpow_one] at hx
    exact absurd hx (by decide)

/-- Without cone points the orbifold fundamental group of an orientable base of genus at least two
is a surface group. -/
theorem isSurfaceGroup_base (hg : 2 ≤ g) : IsSurfaceGroup (OrbifoldGroup true g ![]) := by
  have hrel {H : Type} [Group H] (φ : FreeGroup (Fin g ⊕ Fin g) →* H) :
      φ (SurfaceGroup.relator g) = (List.ofFn fun j => φ (.of (.inl j)) * φ (.of (.inr j)) *
        (φ (.of (.inl j)))⁻¹ * (φ (.of (.inr j)))⁻¹).prod := by
    simp only [SurfaceGroup.relator, map_list_prod, List.map_ofFn, Function.comp_def,
      commutatorElement_def, map_mul, map_inv]
  have hword {H : Type} [Group H] (φ : FreeGroup (Generator g 0 true) →* H) :
      φ (orbifoldWord g 0 true) = (List.ofFn fun j => φ (.of (.u j)) * φ (.of (.v j)) *
        (φ (.of (.u j)))⁻¹ * (φ (.of (.v j)))⁻¹).prod := by
    simp only [orbifoldWord, map_list_prod, List.map_ofFn, Function.comp_def, List.ofFn_zero,
      List.prod_nil, one_mul, map_mul, map_inv]
  obtain ⟨f, hf⟩ := exists_base_hom (o := true) (g := g) (α := ![])
    (fun x => match x with
      | .a i => i.elim0
      | .u j => (PresentedGroup.of (.inl j) : SurfaceGroup g)
      | .v j => PresentedGroup.of (.inr j)) (fun i => i.elim0) (by
        simp only [hword, FreeGroup.lift_apply_of]
        exact (hrel _).symm.trans (PresentedGroup.one_of_mem rfl))
  have hr : ∀ w ∈ ({SurfaceGroup.relator g} : Set (FreeGroup (Fin g ⊕ Fin g))), FreeGroup.lift
      (fun x => (PresentedGroup.of (x.elim .u .v) : OrbifoldGroup true g ![])) w = 1 := by
    rintro w rfl
    simp only [hrel, FreeGroup.lift_apply_of]
    exact (hword _).symm.trans (PresentedGroup.one_of_mem (Set.mem_insert _ _))
  refine ⟨g, hg, ⟨MonoidHom.toMulEquiv f (PresentedGroup.toGroup hr)
    (PresentedGroup.ext fun x => ?_) (PresentedGroup.ext fun x => ?_)⟩⟩
  · rcases x with i | j | j
    · exact i.elim0
    · simp [hf]
    · simp [hf]
  · rcases x with j | j <;> simp [hf]

end Published3.SeifertOrbifoldSanity
