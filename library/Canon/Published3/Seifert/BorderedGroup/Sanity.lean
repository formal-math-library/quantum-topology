/-
Tests of the presentations of the groups of Seifert fibre spaces with boundary.
-/
import Canon.Published3.GroupTheory.NonorientableSurfaceGroup
import Canon.Published3.Seifert.BorderedGroup
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The group of a Seifert fibre space with boundary, tested

Without holes the group is that of the closed space with `b = 0`.  An element acts on the regular
fibre by its orientation character.  The groups of the fibred solid tori, of the thickened torus, of
the lens spaces and of the two fibrations of the twisted interval bundle over the Klein bottle are
as they should be.
-/

namespace Published3.BorderedGroupSanity

open Published3.Seifert BorderedGroup Multiplicative

section General

variable {o : Bool} {g n r : ℕ} (p : Fin r → ℕ × ℤ)

/-- A space without boundary has the group of the closed Seifert fibre space with `b = 0`. -/
theorem exists_closed : ∃ e : BorderedGroup o g 0 p ≃* SeifertGroup o g 0 p,
    e fibre = PresentedGroup.of none ∧
      ∀ x : Generator g r o, e (PresentedGroup.of (some x)) = PresentedGroup.of (some x) := by
  have h : borderedRelators o g 0 p = seifertRelators o g 0 p := by
    rw [seifertRelators, neg_zero, zpow_zero, mul_one]
    rfl
  unfold BorderedGroup fibre
  rw [h]
  exact ⟨MulEquiv.refl _, rfl, fun _ => rfl⟩

/-- The values of the orientation character on the generators. -/
theorem orientationCharacter_of :
    orientationCharacter p (fibre : BorderedGroup o g n p) = 1 ∧ ∀ x : Generator g (r + n) o,
      orientationCharacter p (PresentedGroup.of (some x)) = x.sign :=
  ⟨PresentedGroup.toGroup.of _, fun _ => PresentedGroup.toGroup.of _⟩

/-- An element commutes with the fibre if it preserves the orientation of the base, and otherwise
inverts the fibre by conjugation. -/
theorem conj_fibre (x : BorderedGroup o g n p) :
    x⁻¹ * fibre * x = fibre ^ (orientationCharacter p x : ℤ) := by
  have hx : x ∈ Subgroup.closure (Set.range PresentedGroup.of) :=
    PresentedGroup.closure_range_of (borderedRelators o g n p) ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_ | x, rfl⟩ := hx
    · rw [show orientationCharacter p (PresentedGroup.of none) = 1 from
        (orientationCharacter_of (o := o) (g := g) (n := n) p).1]
      simp [fibre]
    · have h := PresentedGroup.one_of_mem (rels := borderedRelators o g n p)
        (Set.mem_insert_of_mem _ (Or.inl ⟨x, rfl⟩))
      beta_reduce at h
      rw [map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at h
      rw [(orientationCharacter_of p).2]
      exact h
  | one => simp
  | mul x y _ _ hx hy =>
    have h1 (k : ℤ) : y⁻¹ * fibre ^ k * y = (y⁻¹ * fibre * y) ^ k := by
      simpa using (conj_zpow (i := k) (a := y⁻¹) (b := fibre)).symm
    calc (x * y)⁻¹ * fibre * (x * y) = y⁻¹ * (x⁻¹ * fibre * x) * y := by group
      _ = _ := by rw [hx, h1, hy, ← zpow_mul, map_mul, Units.val_mul, mul_comm]
  | inv x _ hx =>
    have key : x * (x⁻¹ * fibre * x) * x⁻¹ = fibre := by group
    rw [hx] at key
    rcases Int.units_eq_one_or (orientationCharacter p x) with h | h <;>
      simp only [map_inv, Int.units_inv_eq_self, inv_inv, h, Units.val_one, Units.val_neg, zpow_one,
        zpow_neg] at key ⊢
    · exact key
    · calc x * fibre * x⁻¹ = (x * fibre⁻¹ * x⁻¹)⁻¹ := by group
        _ = fibre⁻¹ := by rw [key]

/-- The relations of the exceptional fibres and of the base. -/
theorem relations :
    (∀ i, (PresentedGroup.of (some (.a (Fin.castAdd n i))) : BorderedGroup o g n p) ^ (p i).1 *
      fibre ^ (p i).2 = 1) ∧
    PresentedGroup.mk (borderedRelators o g n p)
      (FreeGroup.map some (orbifoldWord g (r + n) o)) = 1 := by
  refine ⟨fun i => ?_, PresentedGroup.one_of_mem (Set.mem_insert _ _)⟩
  have h := PresentedGroup.one_of_mem (rels := borderedRelators o g n p)
    (Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩))
  rwa [map_mul, map_pow, map_zpow] at h

variable {p}

/-- Elements of a group that satisfy the relations are the values of a homomorphism. -/
theorem exists_hom {G : Type*} [Group G] (y : Generator g (r + n) o → G) (h : G)
    (h1 : ∀ x, (y x)⁻¹ * h * y x = h ^ (x.sign : ℤ))
    (h2 : ∀ i, y (.a (Fin.castAdd n i)) ^ (p i).1 * h ^ (p i).2 = 1)
    (h3 : FreeGroup.lift y (orbifoldWord g (r + n) o) = 1) :
    ∃ f : BorderedGroup o g n p →* G, f fibre = h ∧
      ∀ x, f (PresentedGroup.of (some x)) = y x := by
  have hf : (FreeGroup.lift fun x : Option (Generator g (r + n) o) => x.elim h y).comp
      (FreeGroup.map some) = FreeGroup.lift y := FreeGroup.ext_hom _ _ fun x => by simp
  have hr : ∀ w ∈ borderedRelators o g n p,
      FreeGroup.lift (fun x : Option (Generator g (r + n) o) => x.elim h y) w = 1 := by
    rintro w (rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩)
    · rw [← MonoidHom.comp_apply, hf, h3]
    · simp [h1]
    · simpa using h2 i
  exact ⟨PresentedGroup.toGroup hr, PresentedGroup.toGroup.of hr,
    fun x => PresentedGroup.toGroup.of hr⟩

/-- The homomorphism from the group of a boundary torus on the two basis vectors. -/
theorem boundaryHom_single (j : Fin n) :
    boundaryHom j (ofAdd (Pi.single 0 1)) = (boundaryLoop j : BorderedGroup o g n p) ∧
      boundaryHom j (ofAdd (Pi.single 1 1)) = (fibre : BorderedGroup o g n p) := by
  simp [boundaryHom]

/-- Its image is the subgroup of the boundary torus. -/
theorem range_boundaryHom (j : Fin n) :
    (boundaryHom j).range = (boundarySubgroup j : Subgroup (BorderedGroup o g n p)) := by
  have h1 : (boundaryLoop j : BorderedGroup o g n p) ∈ boundarySubgroup j :=
    Subgroup.subset_closure (Or.inl rfl)
  have h2 : (fibre : BorderedGroup o g n p) ∈ boundarySubgroup j :=
    Subgroup.subset_closure (Or.inr rfl)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact mul_mem (zpow_mem h1 _) (zpow_mem h2 _)
  · rw [boundarySubgroup, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨_, (boundaryHom_single j).1⟩
    · exact ⟨_, (boundaryHom_single j).2⟩

end General

section Values

/-- **The thickened torus**: over an annulus without cone points the group is that of either
boundary torus. -/
theorem bijective_boundaryHom_annulus :
    Function.Bijective (boundaryHom 0 : _ →* BorderedGroup true 0 2 ![]) := by
  have hr := (relations (o := true) (g := 0) (n := 2) ![]).2
  set G := BorderedGroup true 0 2 ![]
  have h1 : (boundaryLoop 0 : G) * boundaryLoop 1 = 1 := by
    simp only [orbifoldWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      map_mul, FreeGroup.map.of] at hr
    exact hr
  obtain ⟨f, hf, hf'⟩ := exists_hom (o := true) (g := 0) (n := 2) (p := ![])
    (fun x => match x with
      | .a i => ![ofAdd (Pi.single 0 1 : Fin 2 → ℤ), (ofAdd (Pi.single 0 1))⁻¹] i
      | .u j => j.elim0
      | .v j => j.elim0) (ofAdd (Pi.single 1 1))
    (fun x => by rcases x with i | j | j <;> first | exact j.elim0 | simp [Generator.sign])
    (fun i => i.elim0) (by simp [orbifoldWord, List.ofFn_succ])
  refine ⟨Function.LeftInverse.injective (g := f) fun v => ?_, ?_⟩
  · have h0 : f (boundaryLoop 0) = ofAdd (Pi.single 0 1) := hf' (.a 0)
    change f (boundaryLoop 0 ^ v.toAdd 0 * fibre ^ v.toAdd 1) = v
    rw [map_mul, map_zpow, map_zpow, h0, hf]
    refine toAdd.injective (funext fun i => ?_)
    fin_cases i <;> simp
  · rw [← MonoidHom.range_eq_top, range_boundaryHom, eq_top_iff, ← PresentedGroup.closure_range_of,
      Subgroup.closure_le]
    have h0 : (boundaryLoop 0 : G) ∈ boundarySubgroup (0 : Fin 2) :=
      Subgroup.subset_closure (Or.inl rfl)
    rintro _ ⟨_ | i | j | j, rfl⟩
    · exact Subgroup.subset_closure (Or.inr rfl)
    · fin_cases i
      · exact h0
      · have h2 : (boundaryLoop 1 : G) ∈ boundarySubgroup (0 : Fin 2) := by
          rw [eq_inv_of_mul_eq_one_right h1]
          exact inv_mem h0
        exact h2
    · exact j.elim0
    · exact j.elim0

/-- **Fibred solid tori**: over a disc with one cone point, with coprime invariants `(α, β)`, the
group is infinite cyclic.  The regular fibre runs `α` times along the core, the boundary circle of
the base `β` times. -/
theorem exists_solidTorus {α : ℕ} {β : ℤ} (h : IsCoprime (α : ℤ) β) :
    ∃ e : BorderedGroup true 0 1 ![(α, β)] ≃* Multiplicative ℤ,
      e fibre = ofAdd (α : ℤ) ∧ e (boundaryLoop 0) = ofAdd β := by
  obtain ⟨t, s, hts⟩ := h
  have hr := relations (o := true) (g := 0) (n := 1) ![(α, β)]
  set G := BorderedGroup true 0 1 ![(α, β)]
  set a : G := PresentedGroup.of (some (.a 0)) with ha
  have h1 : a ^ α * (fibre : G) ^ β = 1 := hr.1 0
  have h2 : a * boundaryLoop 0 = 1 := by
    have h := hr.2
    simp only [orbifoldWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      map_mul, FreeGroup.map.of] at h
    exact h
  have hc : Commute a fibre := by
    have h := conj_fibre ![(α, β)] a
    rw [(orientationCharacter_of ![(α, β)]).2] at h
    rw [Generator.sign, Units.val_one, zpow_one, mul_assoc, inv_mul_eq_iff_eq_mul] at h
    exact h.symm
  obtain ⟨f, hf, hf'⟩ := exists_hom (o := true) (g := 0) (n := 1) (p := ![(α, β)])
    (fun x => match x with
      | .a i => ![ofAdd (-β), ofAdd β] i
      | .u j => j.elim0
      | .v j => j.elim0) (ofAdd (α : ℤ))
    (fun x => by rcases x with i | j | j <;> first | exact j.elim0 | simp [Generator.sign])
    (fun i => by
      fin_cases i
      refine toAdd.injective ?_
      simp [mul_comm])
    (by simp [orbifoldWord, List.ofFn_succ])
  have hfa : f a = ofAdd (-β) := hf' (.a 0)
  have h3 : (a ^ (-s) * (fibre : G) ^ t) ^ (α : ℤ) = fibre := by
    rw [(hc.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, neg_mul, mul_comm s, ← mul_neg,
      zpow_mul, zpow_natCast, eq_inv_of_mul_eq_one_left h1, inv_zpow', neg_neg, ← zpow_mul,
      ← zpow_add, show β * s + t * α = 1 by linear_combination hts, zpow_one]
  have h4 : (a ^ (-s) * (fibre : G) ^ t) ^ (-β) = a := by
    rw [(hc.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, show t * -β = β * -t by ring,
      zpow_mul _ β, eq_inv_of_mul_eq_one_right h1, inv_zpow', neg_neg, ← zpow_natCast, ← zpow_mul,
      ← zpow_add,
      show -s * -β + α * t = 1 by linear_combination hts, zpow_one]
  set k := zpowersHom G (a ^ (-s) * (fibre : G) ^ t)
  have hk : k (f a) = a := by rw [hfa]; exact h4
  refine ⟨MonoidHom.toMulEquiv f k (PresentedGroup.ext fun x => ?_) (MonoidHom.ext_mint ?_), hf,
    hf' (.a 1)⟩
  · rcases x with _ | i | j | j
    · exact (congrArg k hf).trans h3
    · fin_cases i
      · exact hk
      · change k (f (boundaryLoop 0)) = boundaryLoop 0
        rw [eq_inv_of_mul_eq_one_right h2, map_inv, map_inv, hk]
    · exact j.elim0
    · exact j.elim0
  · refine toAdd.injective ?_
    change toAdd (f ((a ^ (-s) * (fibre : G) ^ t) ^ (1 : ℤ))) = 1
    rw [zpow_one, map_mul, map_zpow, map_zpow, hfa, hf]
    simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, smul_eq_mul]
    linear_combination hts

/-- **Lens spaces**: over the sphere with a single cone point the group is cyclic, and it has `|β|`
elements if the exceptional fibre has the invariants `(α, β)`. -/
theorem card_lensSpace (α : ℕ) (β : ℤ) :
    Nat.card (BorderedGroup true 0 0 ![(α, β)]) = β.natAbs := by
  obtain ⟨h0, h1⟩ := relations (o := true) (g := 0) (n := 0) ![(α, β)]
  set G := BorderedGroup true 0 0 ![(α, β)]
  set a : G := PresentedGroup.of (some (.a 0))
  have ha : a = 1 := by
    simp only [orbifoldWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      FreeGroup.map.of] at h1
    exact h1
  have hβ : (fibre : G) ^ β = 1 := by
    have h : a ^ α * (fibre : G) ^ β = 1 := h0 0
    rwa [ha, one_pow, one_mul] at h
  have hG : Subgroup.zpowers (fibre : G) = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨_ | i | j | j, rfl⟩
    · exact Subgroup.mem_zpowers _
    · fin_cases i
      exact Set.mem_of_eq_of_mem ha (one_mem (Subgroup.zpowers (fibre : G)))
    · exact j.elim0
    · exact j.elim0
  obtain ⟨f, hf, -⟩ := exists_hom (o := true) (g := 0) (n := 0) (p := ![(α, β)])
    (fun _ => (1 : Multiplicative (ZMod β.natAbs))) (ofAdd 1)
    (fun x => by rcases x with i | j | j <;> first | exact j.elim0 | simp [Generator.sign])
    (fun i => by
      obtain rfl := Subsingleton.elim i 0
      refine toAdd.injective ?_
      simp [ZMod.intCast_zmod_eq_zero_iff_dvd])
    (by simp [orbifoldWord])
  rw [← Subgroup.card_top, ← hG, Nat.card_zpowers]
  refine Nat.dvd_antisymm (Int.natCast_dvd.1 (orderOf_dvd_iff_zpow_eq_one.2 hβ)) ?_
  have h := orderOf_map_dvd f (fibre : G)
  rwa [hf, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at h

/-- The relation of the group of the Klein bottle. -/
theorem klein_rel : KleinBottleGroup.generator 1 * KleinBottleGroup.generator 0 *
    KleinBottleGroup.generator 1 = KleinBottleGroup.generator 0 := by
  rw [← mul_inv_eq_one]
  exact PresentedGroup.one_of_mem (rels := {kleinBottleRelator}) rfl

/-- Elements `x` and `y` with `y x y = x` are the values of a homomorphism from the group of the
Klein bottle. -/
theorem exists_klein_hom {G : Type*} [Group G] {x y : G} (h : y * x * y = x) :
    ∃ f : KleinBottleGroup →* G, f (KleinBottleGroup.generator 0) = x ∧
      f (KleinBottleGroup.generator 1) = y := by
  have hr : ∀ w ∈ ({kleinBottleRelator} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift ![x, y] w = 1 := by
    rintro w rfl
    simp [kleinBottleRelator, h]
  exact ⟨PresentedGroup.toGroup hr, PresentedGroup.toGroup.of hr, PresentedGroup.toGroup.of hr⟩

/-- **The twisted interval bundle over the Klein bottle**, fibred over the Möbius band: its group is
that of the Klein bottle, the regular fibre being the generator that is inverted. -/
theorem exists_kleinBottle_moebius : ∃ e : BorderedGroup false 1 1 ![] ≃* KleinBottleGroup,
    e fibre = KleinBottleGroup.generator 1 ∧
      e (boundaryLoop 0) = (KleinBottleGroup.generator 0 ^ 2)⁻¹ := by
  have hr := (relations (o := false) (g := 1) (n := 1) ![]).2
  set G := BorderedGroup false 1 1 ![]
  set v : G := PresentedGroup.of (some (.v 0)) with hv
  have h1 : boundaryLoop 0 * v ^ 2 = 1 := by
    simp only [orbifoldWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      map_mul, map_pow, FreeGroup.map.of] at hr
    exact hr
  have h2 : (fibre : G) * v * fibre = v := by
    have h := conj_fibre ![] v
    rw [(orientationCharacter_of ![]).2] at h
    rw [Generator.sign, Units.val_neg, Units.val_one, zpow_neg_one, mul_assoc,
      inv_mul_eq_iff_eq_mul] at h
    rw [h, inv_mul_cancel_right]
  have hx := klein_rel
  set X := KleinBottleGroup.generator 0 with hX
  set Y := KleinBottleGroup.generator 1 with hY
  have hc : X ^ 2 * Y = Y * X ^ 2 := by
    have h : X * Y = Y⁻¹ * X := by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hx]
    have h' : X * Y⁻¹ = Y * X := by rw [mul_inv_eq_iff_eq_mul, hx]
    rw [pow_two, mul_assoc, h, ← mul_assoc, h', mul_assoc]
  obtain ⟨f, hf, hf'⟩ := exists_hom (o := false) (g := 1) (n := 1) (p := ![])
    (fun x => match x with
      | .a _ => (X ^ 2)⁻¹
      | .v _ => X) Y
    (fun x => by
      rcases x with i | j | j
      · rw [inv_inv, hc, mul_inv_cancel_right]
        simp [Generator.sign]
      · change X⁻¹ * Y * X = Y ^ (-1 : ℤ)
        rw [zpow_neg_one, eq_inv_iff_mul_eq_one, mul_assoc, mul_assoc, ← mul_assoc Y, hx,
          inv_mul_cancel])
    (fun i => i.elim0) (by simp [orbifoldWord, List.ofFn_succ])
  obtain ⟨k, hk, hk'⟩ := exists_klein_hom h2
  refine ⟨MonoidHom.toMulEquiv f k (PresentedGroup.ext fun x => ?_)
    (PresentedGroup.ext fun i => ?_), hf, hf' (.a _)⟩
  · rcases x with _ | i | j | j
    · exact (congrArg k hf).trans hk'
    · fin_cases i
      refine (congrArg k (hf' (.a 0))).trans ?_
      rw [map_inv, map_pow, hk, ← eq_inv_of_mul_eq_one_left h1]
      rfl
    · fin_cases j
      exact (congrArg k (hf' (.v 0))).trans hk
  · fin_cases i
    · exact (congrArg f hk).trans (hf' (.v 0))
    · exact (congrArg f hk').trans hf

/-- The twisted interval bundle over the Klein bottle, fibred over the disc with two cone points of
order two: here the regular fibre is the square of the other generator. -/
theorem exists_kleinBottle_disc :
    ∃ e : BorderedGroup true 0 1 ![(2, 1), (2, -1)] ≃* KleinBottleGroup,
    e fibre = KleinBottleGroup.generator 0 ^ 2 ∧
      e (boundaryLoop 0) = (KleinBottleGroup.generator 1)⁻¹ := by
  obtain ⟨hr, hr'⟩ := relations (o := true) (g := 0) (n := 1) ![(2, 1), (2, -1)]
  set G := BorderedGroup true 0 1 ![(2, 1), (2, -1)]
  set a : G := PresentedGroup.of (some (.a 0))
  set b : G := PresentedGroup.of (some (.a 1))
  have h0 : a ^ 2 * fibre = 1 := by simpa using hr 0
  have h1 : b ^ 2 = fibre := by
    have h : b ^ 2 * (fibre : G) ^ (-1 : ℤ) = 1 := hr 1
    rwa [zpow_neg_one, mul_inv_eq_one] at h
  have h2 : a * b * boundaryLoop 0 = 1 := by
    simp only [orbifoldWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      map_mul, FreeGroup.map.of] at hr'
    rw [mul_assoc]
    exact hr'
  have hx := klein_rel
  set X := KleinBottleGroup.generator 0 with hX
  set Y := KleinBottleGroup.generator 1 with hY
  have hc : Commute (X ^ 2) Y := by
    have h : X * Y = Y⁻¹ * X := by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hx]
    have h' : X * Y⁻¹ = Y * X := by rw [mul_inv_eq_iff_eq_mul, hx]
    rw [Commute, SemiconjBy, pow_two, mul_assoc, h, ← mul_assoc, h', mul_assoc]
  have hc' : ∀ z ∈ ({X⁻¹, X * Y, Y⁻¹} : Set KleinBottleGroup), z⁻¹ * X ^ 2 * z = X ^ 2 := by
    have hX' : Commute (X ^ 2) X := (Commute.refl X).pow_left 2
    rintro z hz
    have h : Commute (X ^ 2) z := by
      rcases hz with rfl | rfl | rfl
      exacts [hX'.inv_right, hX'.mul_right hc, hc.inv_right]
    rw [mul_assoc, h.eq, inv_mul_cancel_left]
  obtain ⟨f, hf, hf'⟩ := exists_hom (o := true) (g := 0) (n := 1) (p := ![(2, 1), (2, -1)])
    (fun x => match x with
      | .a i => ![X⁻¹, X * Y, Y⁻¹] i
      | .u j => j.elim0
      | .v j => j.elim0) (X ^ 2)
    (fun x => by
      rcases x with i | j | j
      · rw [show (Generator.a i : Generator 0 (2 + 1) true).sign = 1 from rfl, Units.val_one,
          zpow_one]
        fin_cases i
        exacts [hc' _ (Or.inl rfl), hc' _ (Or.inr (Or.inl rfl)), hc' _ (Or.inr (Or.inr rfl))]
      · exact j.elim0
      · exact j.elim0)
    (fun i => by
      fin_cases i
      · change X⁻¹ ^ 2 * (X ^ 2) ^ (1 : ℤ) = 1
        rw [zpow_one, inv_pow, inv_mul_cancel]
      · change (X * Y) ^ 2 * (X ^ 2) ^ (-1 : ℤ) = 1
        rw [zpow_neg_one, mul_inv_eq_one, pow_two, pow_two, mul_assoc, ← mul_assoc Y, hx])
    (by simp [orbifoldWord, List.ofFn_succ])
  have hk : a * b * a⁻¹ * (a * b) = a⁻¹ := by
    rw [mul_assoc, inv_mul_cancel_left, mul_assoc, ← pow_two, h1]
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← mul_assoc, ← pow_two, h0]
  obtain ⟨k, hk, hk'⟩ := exists_klein_hom hk
  refine ⟨MonoidHom.toMulEquiv f k (PresentedGroup.ext fun x => ?_)
    (PresentedGroup.ext fun i => ?_), hf, hf' (.a 2)⟩
  · rcases x with _ | i | j | j
    · refine (congrArg k hf).trans ?_
      rw [map_pow, hk, inv_pow, ← eq_inv_of_mul_eq_one_right h0]
      rfl
    · fin_cases i
      · refine (congrArg k (hf' (.a 0))).trans ?_
        change k X⁻¹ = a
        rw [map_inv, hk, inv_inv]
      · refine (congrArg k (hf' (.a 1))).trans ?_
        change k (X * Y) = b
        rw [map_mul, hk, hk', inv_mul_cancel_left]
      · refine (congrArg k (hf' (.a 2))).trans ?_
        change k Y⁻¹ = boundaryLoop 0
        rw [map_inv, hk', ← eq_inv_of_mul_eq_one_right h2]
    · exact j.elim0
    · exact j.elim0
  · fin_cases i
    · refine (congrArg f hk).trans ?_
      rw [map_inv, hf' (.a 0)]
      exact inv_inv X
    · refine (congrArg f hk').trans ?_
      rw [map_mul, hf' (.a 0), hf' (.a 1)]
      exact inv_mul_cancel_left X Y

end Values

end Published3.BorderedGroupSanity
