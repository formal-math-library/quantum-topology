/-
Tests of the presentations of the groups of closed Seifert fibre spaces.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Canon.Published3.Seifert.Group

/-!
# The group of a closed Seifert fibre space, tested

The regular fibre generates the kernel of the projection onto the group of the base, and an element
acts on it by its orientation character.  The two directions of the fibres give isomorphic groups.
The groups of the lens spaces, of the 3-sphere fibred by trefoils and of the Poincaré sphere are as
they should be, and over the projective plane the fibre is not central.
-/

namespace Published3.SeifertGroupSanity

open Published3.Seifert

section Fibre

variable {o : Bool} {g r : ℕ} (b : ℤ) (p : Fin r → ℕ × ℤ)

/-- Conjugation by a generator of the base carries the fibre to its power by the sign. -/
theorem conj_of (x : Generator g r o) :
    (PresentedGroup.of (some x) : SeifertGroup o g b p)⁻¹ * PresentedGroup.of none *
      PresentedGroup.of (some x) = PresentedGroup.of none ^ (x.sign : ℤ) := by
  have h := PresentedGroup.one_of_mem (rels := seifertRelators o g b p)
    (Set.mem_insert_of_mem _ (Or.inl ⟨x, rfl⟩))
  rw [map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at h
  exact h

/-- The projection onto the group of the base orbifold keeps its generators. -/
theorem toOrbifold_of (x : Generator g r o) :
    toOrbifold b p (PresentedGroup.of (some x)) = PresentedGroup.of x :=
  PresentedGroup.toGroup.of _

/-- The projection onto the group of the base orbifold kills the fibre. -/
theorem toOrbifold_fibre :
    toOrbifold b p (PresentedGroup.of none : SeifertGroup o g b p) = 1 :=
  PresentedGroup.toGroup.of _

/-- An element of the group of a Seifert fibre space commutes with the fibre if its image preserves
the orientation of the base, and otherwise inverts the fibre by conjugation. -/
theorem conj_fibre (x : SeifertGroup o g b p) :
    x⁻¹ * PresentedGroup.of none * x =
      PresentedGroup.of none ^ (orientationCharacter _ (toOrbifold b p x) : ℤ) := by
  have hx : x ∈ Subgroup.closure (Set.range PresentedGroup.of) :=
    PresentedGroup.closure_range_of (seifertRelators o g b p) ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨x | x, rfl⟩ := hx
    · simp [toOrbifold_fibre]
    · rw [conj_of, toOrbifold_of, orientationCharacter, PresentedGroup.toGroup.of]
  | one => simp
  | mul x y _ _ hx hy =>
    have h1 (n : ℤ) : y⁻¹ * PresentedGroup.of none ^ n * y =
        (y⁻¹ * PresentedGroup.of none * y) ^ n := by
      simpa using (conj_zpow (i := n) (a := y⁻¹) (b := PresentedGroup.of none)).symm
    calc (x * y)⁻¹ * PresentedGroup.of none * (x * y)
        = y⁻¹ * (x⁻¹ * PresentedGroup.of none * x) * y := by group
      _ = _ := by rw [hx, h1, hy, ← zpow_mul, map_mul, map_mul, Units.val_mul, mul_comm]
  | inv x _ hx =>
    rw [map_inv, map_inv, Int.units_inv_eq_self, inv_inv]
    rcases Int.units_eq_one_or (orientationCharacter _ (toOrbifold b p x)) with h | h <;>
      rw [h] at hx ⊢
    · rw [Units.val_one, zpow_one, mul_assoc, inv_mul_eq_iff_eq_mul] at hx
      rw [Units.val_one, zpow_one, ← hx, mul_inv_cancel_right]
    · rw [Units.val_neg, Units.val_one, zpow_neg_one] at hx ⊢
      rw [← inv_inj, inv_inv, mul_inv_rev, mul_inv_rev, inv_inv, ← hx]
      group

/-- The fibre generates a normal subgroup. -/
theorem normal_zpowers_fibre :
    (Subgroup.zpowers (PresentedGroup.of none : SeifertGroup o g b p)).Normal := by
  refine ⟨fun n hn x => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  have h := conj_fibre b p x⁻¹
  rw [inv_inv] at h
  rw [← conj_zpow, h]
  exact Subgroup.zpow_mem _ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _) _

/-- The long relator of the base is the power of the fibre by `b`. -/
theorem mk_orbifoldWord :
    PresentedGroup.mk (seifertRelators o g b p) (FreeGroup.map some (orbifoldWord g r o)) =
      PresentedGroup.of none ^ b := by
  have h := PresentedGroup.one_of_mem (rels := seifertRelators o g b p) (Set.mem_insert _ _)
  rwa [map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at h

/-- The Seifert invariants `(α, β)` of an exceptional fibre give the relation `a ^ α = h ^ (-β)`. -/
theorem of_a_pow (i : Fin r) :
    (PresentedGroup.of (some (.a i)) : SeifertGroup o g b p) ^ (p i).1 =
      PresentedGroup.of none ^ (-(p i).2) := by
  have h := PresentedGroup.one_of_mem (rels := seifertRelators o g b p)
    (Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩))
  rw [map_mul, map_zpow, map_pow, mul_eq_one_iff_eq_inv, ← zpow_neg] at h
  exact h

/-- The group of a Seifert fibre space maps onto the group of the base orbifold. -/
theorem toOrbifold_surjective : Function.Surjective (toOrbifold (orientable := o) (g := g) b p) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨x, rfl⟩
  exact ⟨_, toOrbifold_of b p x⟩

/-- The kernel of the projection onto the group of the base orbifold is the cyclic group that a
regular fibre generates. -/
theorem ker_toOrbifold :
    (toOrbifold b p).ker = Subgroup.zpowers (PresentedGroup.of none : SeifertGroup o g b p) := by
  refine le_antisymm (fun x hx => ?_) ?_
  · have hN := normal_zpowers_fibre (o := o) (g := g) b p
    set N := Subgroup.zpowers (PresentedGroup.of none : SeifertGroup o g b p)
    have hf : (FreeGroup.lift fun x => QuotientGroup.mk' N (PresentedGroup.of (some x))) =
        ((QuotientGroup.mk' N).comp (PresentedGroup.mk _)).comp (FreeGroup.map some) :=
      FreeGroup.ext_hom _ _ fun x => by simp [PresentedGroup.of]
    have hh (k : ℤ) : QuotientGroup.mk' N (PresentedGroup.of none ^ k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k)
    have hr : ∀ w ∈ orbifoldRelators o g fun i => (p i).1,
        FreeGroup.lift (fun x => QuotientGroup.mk' N (PresentedGroup.of (some x))) w = 1 := by
      rintro w (rfl | ⟨i, rfl⟩)
      · rw [hf, MonoidHom.comp_apply, MonoidHom.comp_apply, mk_orbifoldWord, hh]
      · rw [map_pow, FreeGroup.lift_apply_of, ← map_pow, of_a_pow, hh]
    have hc : (PresentedGroup.toGroup hr).comp (toOrbifold b p) = QuotientGroup.mk' N :=
      PresentedGroup.ext fun x => by
        rcases x with _ | x
        · rw [MonoidHom.comp_apply, toOrbifold_fibre, map_one, ← zpow_one (PresentedGroup.of none), hh]
        · rw [MonoidHom.comp_apply, toOrbifold_of, PresentedGroup.toGroup.of]
    refine (QuotientGroup.eq_one_iff x).mp (?_ : QuotientGroup.mk' N x = 1)
    rw [← hc, MonoidHom.comp_apply, hx, map_one]
  · rw [Subgroup.zpowers_le]
    exact toOrbifold_fibre b p

variable {b p} {G : Type*} [Group G]

/-- Elements of a group that satisfy the relations are the values of a homomorphism from the group
of the Seifert fibre space. -/
theorem exists_hom (y : Generator g r o → G) (h : G)
    (h1 : ∀ x, (y x)⁻¹ * h * y x = h ^ (x.sign : ℤ)) (h2 : ∀ i, y (.a i) ^ (p i).1 * h ^ (p i).2 = 1)
    (h3 : FreeGroup.lift y (orbifoldWord g r o) = h ^ b) :
    ∃ f : SeifertGroup o g b p →* G, f (PresentedGroup.of none) = h ∧
      ∀ x, f (PresentedGroup.of (some x)) = y x := by
  have hf : (FreeGroup.lift fun x : Option (Generator g r o) => x.elim h y).comp
      (FreeGroup.map some) = FreeGroup.lift y := FreeGroup.ext_hom _ _ fun x => by simp
  have hr : ∀ w ∈ seifertRelators o g b p,
      FreeGroup.lift (fun x : Option (Generator g r o) => x.elim h y) w = 1 := by
    rintro w (rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩)
    · rw [map_mul, ← MonoidHom.comp_apply, hf, h3]
      simp
    · simp [h1]
    · simpa using h2 i
  exact ⟨PresentedGroup.toGroup hr, PresentedGroup.toGroup.of hr, fun x => PresentedGroup.toGroup.of hr⟩

/-- Factors that commute with an element `h` may be multiplied by it one by one. -/
theorem prod_ofFn_mul {n : ℕ} (x : Fin n → G) (h : G) (hx : ∀ i, Commute (x i) h) :
    (List.ofFn fun i => x i * h).prod = (List.ofFn x).prod * h ^ n ∧
      Commute (List.ofFn x).prod h := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun i => x i.succ) fun i => hx i.succ
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, h1]
    refine ⟨?_, (hx 0).mul_left h2⟩
    rw [mul_assoc, ← mul_assoc h, ← h2.eq, pow_succ']
    simp only [mul_assoc]

/-- The class of the loop round a cone point commutes with the fibre. -/
theorem commute_a (i : Fin r) : Commute (PresentedGroup.of (some (.a i)) : SeifertGroup o g b p)
    (PresentedGroup.of none) := by
  have h := conj_of b p (.a i : Generator g r o)
  have hs : (Generator.a i : Generator g r o).sign = 1 := by cases o <;> rfl
  rw [hs, Units.val_one, zpow_one, mul_assoc, inv_mul_eq_iff_eq_mul] at h
  exact h.symm

/-- If the invariants `b` and `(α, β)` are replaced by `-b - r` and `(α, α - β)`, the new group maps
to the old one, the new fibre to the inverse of the old one. -/
theorem exists_reverse_hom {b b' : ℤ} {p p' : Fin r → ℕ × ℤ} (hb : b' = -b - r)
    (hp : ∀ i, p' i = ((p i).1, (p i).1 - (p i).2)) (e : Generator g r o → ℕ)
    (he : ∀ i, e (.a i) = 1) (he' : ∀ x, (∀ i, x ≠ .a i) → e x = 0) :
    ∃ f : SeifertGroup o g b' p' →* SeifertGroup o g b p,
      f (PresentedGroup.of none) = (PresentedGroup.of none)⁻¹ ∧ ∀ x,
        f (PresentedGroup.of (some x)) = PresentedGroup.of (some x) * PresentedGroup.of none ^ e x := by
  set h : SeifertGroup o g b p := PresentedGroup.of none with hh
  refine exists_hom (b := b') (p := p') (fun x => PresentedGroup.of (some x) * h ^ e x) h⁻¹
    (fun x => ?_) (fun i => ?_) ?_
  · calc _ = (h ^ e x)⁻¹ * ((PresentedGroup.of (some x))⁻¹ * h * PresentedGroup.of (some x))⁻¹ *
          h ^ e x := by group
      _ = _ := by rw [hh, conj_of]; group
  · rw [hp, he, pow_one, (commute_a i).mul_pow, of_a_pow, ← hh, ← zpow_natCast, inv_zpow',
      ← zpow_add, ← zpow_add]
    simp
  · have hw := mk_orbifoldWord (o := o) (g := g) b p
    obtain ⟨h1, h2⟩ := prod_ofFn_mul
      (fun i => (PresentedGroup.of (some (.a i)) : SeifertGroup o g b p)) h fun i => commute_a i
    have key (w : SeifertGroup o g b p)
        (hw : (List.ofFn fun i => PresentedGroup.of (some (.a i))).prod * w = h ^ b) :
        (List.ofFn fun i => PresentedGroup.of (some (.a i)) * h).prod * w = h⁻¹ ^ (-b - r : ℤ) := by
      rw [h1, (h2.pow_right r).eq, mul_assoc, hw, ← zpow_natCast, ← zpow_add, inv_zpow']
      congr 1
      ring
    have hu (x : Generator g r o) (hx : ∀ i, x ≠ .a i) :
        PresentedGroup.of (some x) * h ^ e x = PresentedGroup.of (some x) := by
      rw [he' x hx, pow_zero, mul_one]
    have hv (j : Fin g) := hu (.v j) fun i => nofun
    subst hb
    cases o
    · simp only [orbifoldWord, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_pow,
        FreeGroup.map.of, FreeGroup.lift_apply_of, he, pow_one, hv] at hw ⊢
      exact key _ hw
    · have hu' (j : Fin g) := hu (.u j) fun i => nofun
      simp only [orbifoldWord, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv,
        FreeGroup.map.of, FreeGroup.lift_apply_of, he, pow_one, hv, hu'] at hw ⊢
      exact key _ hw

/-- The invariants `(b; (α₁, β₁), …, (α_r, β_r))` and
`(-b - r; (α₁, α₁ - β₁), …, (α_r, α_r - β_r))`, which belong to the two directions of the fibres,
give isomorphic groups. -/
theorem nonempty_reverse (b : ℤ) (p : Fin r → ℕ × ℤ) :
    Nonempty (SeifertGroup o g b p ≃*
      SeifertGroup o g (-b - r) fun i => ((p i).1, (p i).1 - (p i).2)) := by
  let e : Generator g r o → ℕ := fun x => match x with
    | .a _ => 1
    | .u _ => 0
    | .v _ => 0
  have he' (x : Generator g r o) (hx : ∀ i, x ≠ .a i) : e x = 0 := by
    rcases x with i | j | j
    · exact absurd rfl (hx i)
    · rfl
    · rfl
  obtain ⟨f, hf, hf'⟩ := exists_reverse_hom (b := b) (p := p) rfl (fun i => rfl) e (fun i => rfl) he'
  obtain ⟨k, hk, hk'⟩ := exists_reverse_hom (b' := b) (p' := p) (b := -b - r)
    (p := fun i => ((p i).1, (p i).1 - (p i).2)) (by ring) (fun i => by simp) e (fun i => rfl) he'
  refine ⟨MonoidHom.toMulEquiv k f (PresentedGroup.ext fun x => ?_) (PresentedGroup.ext fun x => ?_)⟩
  · rcases x with _ | x
    · simp [hk, hf]
    · simp [hk', hf', hf]
  · rcases x with _ | x
    · simp [hk, hf]
    · simp [hk', hf', hk]

end Fibre

section Values

/-- Over the sphere without exceptional fibres the group is cyclic of order `|b|`, and infinite for
`b = 0`: the fundamental group of a lens space, of the 3-sphere for `b = 1`. -/
theorem card_sphere (b : ℤ) : Nat.card (SeifertGroup true 0 b ![]) = b.natAbs := by
  have hw : orbifoldWord 0 0 true = 1 := by simp [orbifoldWord]
  have hh : (PresentedGroup.of none : SeifertGroup true 0 b ![]) ^ b = 1 := by
    rw [← mk_orbifoldWord, hw, map_one, map_one]
  have hz : Subgroup.zpowers (PresentedGroup.of none : SeifertGroup true 0 b ![]) = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨_ | x, rfl⟩
    · exact Subgroup.mem_zpowers _
    · rcases x with i | j | j <;> exact Fin.elim0 ‹_›
  obtain ⟨f, hf, -⟩ := exists_hom (o := true) (g := 0) (b := b) (p := ![])
    (fun _ => (1 : Multiplicative (ZMod b.natAbs))) (Multiplicative.ofAdd 1)
    (fun x => by rcases x with i | j | j <;> exact Fin.elim0 ‹_›) (fun i => i.elim0) (by
      rw [hw, map_one, ← ofAdd_zsmul, zsmul_one, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (Int.natAbs_dvd.mpr dvd_rfl), ofAdd_zero])
  rw [← Subgroup.card_top, ← hz, Nat.card_zpowers]
  refine Nat.dvd_antisymm ?_ ?_
  · exact Int.natCast_dvd.mp (orderOf_dvd_iff_zpow_eq_one.mpr hh)
  · have := orderOf_map_dvd f (PresentedGroup.of none)
    rwa [hf, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at this

/-- The 3-sphere fibred by trefoil knots has the invariants `(-1; (2, 1), (3, 1))`, and its group is
trivial. -/
theorem subsingleton_trefoilFibration :
    Subsingleton (SeifertGroup true 0 (-1) ![(2, 1), (3, 1)]) := by
  set h : SeifertGroup true 0 (-1) ![(2, 1), (3, 1)] := PresentedGroup.of none with hh
  set x : SeifertGroup true 0 (-1) ![(2, 1), (3, 1)] := PresentedGroup.of (some (.a 0)) with hx
  set y : SeifertGroup true 0 (-1) ![(2, 1), (3, 1)] := PresentedGroup.of (some (.a 1)) with hy
  have h1 : x ^ 2 = h⁻¹ := by simpa using of_a_pow (o := true) (g := 0) (-1) ![(2, 1), (3, 1)] 0
  have h2 : y ^ 3 = h⁻¹ := by simpa using of_a_pow (o := true) (g := 0) (-1) ![(2, 1), (3, 1)] 1
  have h3 : x * y = h⁻¹ := by
    have := mk_orbifoldWord (o := true) (g := 0) (-1) ![(2, 1), (3, 1)]
    simp only [orbifoldWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      map_mul, FreeGroup.map.of, zpow_neg_one] at this
    exact this
  have hxy : y = x := by
    rw [← h1, pow_two] at h3
    exact mul_left_cancel h3
  have hx1 : x = 1 := by
    rw [hxy, ← h1, pow_succ] at h2
    simpa using h2
  have hh1 : h = 1 := by rw [hx1, one_pow] at h1; exact inv_eq_one.mp h1.symm
  have htop : (⊥ : Subgroup (SeifertGroup true 0 (-1) ![(2, 1), (3, 1)])) = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨_ | x, rfl⟩
    · exact hh1
    · rcases x with i | j | j
      · fin_cases i
        · exact hx1
        · exact hxy.trans hx1
      · exact j.elim0
      · exact j.elim0
  exact Subgroup.subsingleton_iff.mp (subsingleton_of_bot_eq_top htop)

/-- The group of the Poincaré sphere, with the invariants `(-1; (2, 1), (3, 1), (5, 1))`, is
perfect: it has no homomorphism to a commutative group except the trivial one. -/
theorem poincare_perfect {A : Type*} [CommGroup A]
    (f : SeifertGroup true 0 (-1) ![(2, 1), (3, 1), (5, 1)] →* A) : f = 1 := by
  have h1 := congrArg f (of_a_pow (o := true) (g := 0) (-1) ![(2, 1), (3, 1), (5, 1)] 0)
  have h2 := congrArg f (of_a_pow (o := true) (g := 0) (-1) ![(2, 1), (3, 1), (5, 1)] 1)
  have h3 := congrArg f (of_a_pow (o := true) (g := 0) (-1) ![(2, 1), (3, 1), (5, 1)] 2)
  have h4 := congrArg f (mk_orbifoldWord (o := true) (g := 0) (-1) ![(2, 1), (3, 1), (5, 1)])
  simp only [orbifoldWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    map_mul, FreeGroup.map.of, zpow_neg_one, map_inv] at h4
  change f (PresentedGroup.of (some (.a 0))) *
    (f (PresentedGroup.of (some (.a 1))) * f (PresentedGroup.of (some (.a 2)))) = _ at h4
  set X := f (PresentedGroup.of (some (.a 0)))
  set Y := f (PresentedGroup.of (some (.a 1)))
  set Z := f (PresentedGroup.of (some (.a 2)))
  set H := f (PresentedGroup.of none)
  have e1 : 2 • Additive.ofMul X = -Additive.ofMul H :=
    congrArg Additive.ofMul (show X ^ 2 = H⁻¹ by simpa using h1)
  have e2 : 3 • Additive.ofMul Y = -Additive.ofMul H :=
    congrArg Additive.ofMul (show Y ^ 3 = H⁻¹ by simpa using h2)
  have e3 : 5 • Additive.ofMul Z = -Additive.ofMul H :=
    congrArg Additive.ofMul (show Z ^ 5 = H⁻¹ by simpa using h3)
  have e4 : Additive.ofMul X + (Additive.ofMul Y + Additive.ofMul Z) = -Additive.ofMul H := h4
  have hH : Additive.ofMul H = 0 := by
    linear_combination (norm := module) (15 : ℤ) • e1 + (10 : ℤ) • e2 + (6 : ℤ) • e3 - (30 : ℤ) • e4
  have hX : Additive.ofMul X = 0 := by
    linear_combination (norm := module)
      (-7 : ℤ) • e1 - (5 : ℤ) • e2 - (3 : ℤ) • e3 + (15 : ℤ) • e4
  have hY : Additive.ofMul Y = 0 := by
    linear_combination (norm := module)
      (-5 : ℤ) • e1 - (3 : ℤ) • e2 - (2 : ℤ) • e3 + (10 : ℤ) • e4
  have hZ : Additive.ofMul Z = 0 := by
    linear_combination (norm := module)
      (-3 : ℤ) • e1 - (2 : ℤ) • e2 - e3 + (6 : ℤ) • e4
  refine PresentedGroup.ext fun x => ?_
  rcases x with _ | i | j | j
  · exact hH
  · fin_cases i
    · exact hX
    · exact hY
    · exact hZ
  · exact j.elim0
  · exact j.elim0

/-- The group of the Poincaré sphere is not trivial: it maps onto the group of the rotations of an
icosahedron, which permute five objects. -/
theorem poincare_nontrivial : Nontrivial (SeifertGroup true 0 (-1) ![(2, 1), (3, 1), (5, 1)]) := by
  obtain ⟨s, t, h2, h3, h5, hs⟩ : ∃ s t : Equiv.Perm (Fin 5),
      s ^ 2 = 1 ∧ t ^ 3 = 1 ∧ (s * t) ^ 5 = 1 ∧ s ≠ 1 := by
    refine ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 2 4, by decide, by decide,
      Equiv.ext fun i => ?_, by decide⟩
    revert i
    decide
  obtain ⟨f, -, hy⟩ := exists_hom (b := -1) (p := ![(2, 1), (3, 1), (5, 1)])
    (fun x : Generator 0 3 true => match x with
      | .a i => ![s, t, (s * t)⁻¹] i
      | .u j => j.elim0
      | .v j => j.elim0) 1 (by simp) (fun i => by
        fin_cases i
        · simpa using h2
        · simpa using h3
        · change (s * t)⁻¹ ^ 5 * 1 ^ (1 : ℤ) = 1
          rw [inv_pow, h5, inv_one, one_zpow, mul_one])
    (by simp [orbifoldWord, List.ofFn_succ, ← mul_assoc])
  refine ⟨PresentedGroup.of (some (.a 0)), 1, fun h => hs ?_⟩
  exact ((hy (.a 0)).symm.trans (congrArg f h)).trans (map_one f)

/-- Over the projective plane with `b = 0` and no exceptional fibre the regular fibre has infinite
order and is not central. -/
theorem projectivePlane_fibre :
    orderOf (PresentedGroup.of none : SeifertGroup false 1 0 ![]) = 0 ∧
      ¬ Commute (PresentedGroup.of none : SeifertGroup false 1 0 ![])
        (PresentedGroup.of (some (.v 0))) := by
  obtain ⟨f, hf, hy⟩ := exists_hom (o := false) (g := 1) (b := 0) (p := ![])
    (fun _ => DihedralGroup.sr (0 : ZMod 0)) (DihedralGroup.r 1)
    (fun x => by
      rcases x with i | j | j
      · exact i.elim0
      · simp [Generator.sign])
    (fun i => i.elim0) (by simp [orbifoldWord, pow_two])
  refine ⟨?_, fun h => ?_⟩
  · have := orderOf_map_dvd f (PresentedGroup.of none)
    rw [hf, DihedralGroup.orderOf_r_one] at this
    exact Nat.eq_zero_of_zero_dvd this
  · have := h.map f
    rw [hf, hy] at this
    exact absurd this.eq (by simp)

end Values

end Published3.SeifertGroupSanity
