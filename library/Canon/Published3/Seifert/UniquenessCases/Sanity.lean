/-
Tests for the cases of the uniqueness of Seifert fibrations.
-/
import Canon.Lemmas.FurtherTheory.FlatSeifertSymbols
import Canon.Manifold3.ExceptionalList
import Canon.Manifold3.SeifertExceptional
import Canon.Published3.Seifert.Base.Sanity
import Canon.Published3.Seifert.Group.Sanity
import Canon.Published3.Seifert.UniquenessCases
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Tests for the cases of the uniqueness of Seifert fibrations

* The base is a triangle orbifold exactly when it is a sphere and there are three exceptional
  fibres.
* The fibrations over a triangle orbifold are small exactly when the first homology group is finite.
  The Poincaré sphere is small; the flat manifold over the sphere with three cone points of order
  `3` is not.
* The half-turn manifold has two different fibrations, both on the list of exceptions.  The
  Hantzsche–Wendt manifold is on the list; the Poincaré sphere and the circle bundles of Euler
  number one over the torus and the Klein bottle are not.
* The fibrations that are not unique up to isomorphism are on the list.  For Euler number zero the
  list is that of the exceptional symbols of the classification and the 3-torus.
-/

namespace Published3.Seifert

open Manifold3
open scoped Manifold

/-! ### Triangle orbifolds -/

/-- Property. The base is a triangle orbifold exactly when it is a sphere and there are exactly
three exceptional fibres. -/
theorem hasTriangleBase_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I : SeifertSymbol}
    (h : S.HasInvariants o I) :
    HasTriangleBase I ↔
      Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧ (exceptionalPoints S).ncard = 3 := by
  obtain ⟨hB, r, V, -, β, hV, -, -, -, -, hI⟩ := h
  have hr : Multiset.card I.pairs = r := by simp [hI]
  have hcard : (exceptionalPoints S).ncard = r := by
    rw [SeifertBaseSanity.exceptionalPoints_eq_of_isTubeSystem hV, ← Set.image_univ]
    refine (Set.ncard_image_of_injective Set.univ
      (hV.injective_centre.comp (Fin.succ_injective r))).trans ?_
    rw [Set.ncard_univ, Nat.card_fin]
  rw [HasTriangleBase, hcard, hr, ← and_assoc]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · simpa [h.1, h.2] using hB
  · exact Surface.closedType_unique hB (b' := true) (g' := 0) (by simpa using h)

/-- Non-example. The 3-sphere fibred by trefoils has two exceptional fibres only. -/
theorem not_hasTriangleBase_trefoil : ¬ HasTriangleBase ⟨-1, true, 0, {(2, 1), (3, 1)}⟩ :=
  fun h => absurd h.2.2 (by decide)

/-! ### Small manifolds -/

/-- Property. The invariants of a fibration over a sphere with three cone points are small exactly
when the first homology group of the 3-manifold is finite. -/
theorem isSmallTriangle_iff_finite (b : ℤ) (p : Fin 3 → ℕ × ℤ) (hp : ∀ i, (p i).1 ≠ 0) :
    IsSmallTriangle ⟨b, true, 0, Finset.univ.val.map p⟩ ↔
      Finite (Abelianization (SeifertGroup true 0 b p)) := by
  have hp' : ∀ i, ((p i).1 : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hp i)
  have he : symbolEulerNumber ⟨b, true, 0, Finset.univ.val.map p⟩ =
      -(b + ((p 0).2 / (p 0).1 + (p 1).2 / (p 1).1 + (p 2).2 / (p 2).1)) := by
    rw [symbolEulerNumber, Multiset.map_map]
    exact congrArg (fun x : ℚ => -(b + x)) (Fin.sum_univ_three fun i => ((p i).2 / (p i).1 : ℚ))
  have hw : ∀ {G : Type} [Group G] (y : Generator 0 3 true → G),
      FreeGroup.lift y (orbifoldWord 0 3 true) = y (.a 0) * y (.a 1) * y (.a 2) := fun y => by
    simp [orbifoldWord, mul_assoc]
  rw [IsSmallTriangle, and_iff_right ⟨rfl, rfl, by simp⟩, he, neg_ne_zero]
  constructor
  · intro h
    let f : SeifertGroup true 0 b p →* Abelianization (SeifertGroup true 0 b p) := Abelianization.of
    let t := f (PresentedGroup.of none)
    let x : Fin 3 → Abelianization (SeifertGroup true 0 b p) := fun i =>
      f (PresentedGroup.of (some (.a i)))
    have hgen : ∀ H : Subgroup (Abelianization (SeifertGroup true 0 b p)), t ∈ H →
        (∀ i, x i ∈ H) → H = ⊤ := by
      refine fun H ht hx => (Subgroup.eq_top_iff' H).2 fun a => ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
      refine PresentedGroup.generated_by _ (H.comap f) (fun j => ?_) g
      match j with
      | none => exact ht
      | some (.a i) => exact hx i
      | some (.u j) => exact j.elim0
      | some (.v j) => exact j.elim0
    have h1 : ∀ i, x i ^ (p i).1 = t ^ (-(p i).2) := fun i => by
      simpa only [map_pow, map_zpow] using
        congrArg f (SeifertGroupSanity.of_a_pow (o := true) (g := 0) b p i)
    have h2 : x 0 * x 1 * x 2 = t ^ b := by
      have h3 := congrArg f (SeifertGroupSanity.mk_orbifoldWord (o := true) (g := 0) b p)
      have h4 : (f.comp (PresentedGroup.mk (seifertRelators true 0 b p))).comp
          (FreeGroup.map some) = FreeGroup.lift fun y => f (PresentedGroup.of (some y)) :=
        FreeGroup.ext_hom _ _ fun y => by simp [PresentedGroup.of]
      rw [map_zpow] at h3
      rw [← h3, ← hw fun y => f (PresentedGroup.of (some y)), ← h4]
      rfl
    have ht : IsOfFinOrder t := by
      refine isOfFinOrder_iff_zpow_eq_one.2 ⟨b * ((p 0).1 * (p 1).1 * (p 2).1) +
        ((p 0).2 * ((p 1).1 * (p 2).1) + (p 1).2 * ((p 0).1 * (p 2).1) +
          (p 2).2 * ((p 0).1 * (p 1).1)), fun h0 => h ?_, ?_⟩
      · have h5 := congrArg (Int.cast : ℤ → ℚ) h0
        push_cast at h5
        have := hp' 0
        have := hp' 1
        have := hp' 2
        field_simp
        linear_combination h5
      · have h6 : ∀ i n, (p i).1 * n = (p 0).1 * (p 1).1 * (p 2).1 →
            x i ^ ((p 0).1 * (p 1).1 * (p 2).1) = t ^ (-((p i).2 * (n : ℤ))) := fun i n hn => by
          rw [← hn, pow_mul, h1, ← zpow_natCast, ← zpow_mul, neg_mul]
        have h7 := congrArg (· ^ ((p 0).1 * (p 1).1 * (p 2).1)) h2
        simp only [mul_pow] at h7
        rw [h6 0 ((p 1).1 * (p 2).1) (by ring), h6 1 ((p 0).1 * (p 2).1) (by ring),
          h6 2 ((p 0).1 * (p 1).1) (by ring), ← zpow_natCast, ← zpow_mul, ← zpow_add,
          ← zpow_add] at h7
        rw [zpow_add, mul_eq_one_iff_eq_inv, ← zpow_neg]
        push_cast at h7
        rw [← h7]
        congr 1
        ring
    have : Group.FG (Abelianization (SeifertGroup true 0 b p)) :=
      Group.fg_iff.2 ⟨insert t (Set.range x), hgen _ (Subgroup.subset_closure (Set.mem_insert _ _))
        fun i => Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩),
          (Set.finite_range x).insert t⟩
    exact CommGroup.finite_of_fg_isMulTorsion _ (CommGroup.torsion_eq_top_iff.1
      (hgen _ ht fun i => IsOfFinOrder.of_pow (h1 i ▸ ht.zpow) (hp i)))
  · intro hfin h
    let y : Generator 0 3 true → Multiplicative ℚ := fun
      | .a i => .ofAdd (-((p i).2 / (p i).1 : ℚ))
      | _ => 1
    have h2 : ∀ i, y (.a i) ^ (p i).1 * Multiplicative.ofAdd (1 : ℚ) ^ (p i).2 = 1 := fun i => by
      have := hp' i
      refine Multiplicative.toAdd.injective ?_
      simp only [y, toAdd_mul, toAdd_pow, toAdd_zpow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul,
        zsmul_eq_mul, mul_one]
      field_simp
      ring
    obtain ⟨f, hf, -⟩ := SeifertGroupSanity.exists_hom (o := true) (g := 0) (b := b) (p := p) y
      (.ofAdd 1) (fun x => by cases x <;> simp [Generator.sign]) h2 (by
        rw [hw]
        refine Multiplicative.toAdd.injective ?_
        simp only [y, toAdd_mul, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one]
        linear_combination -h)
    obtain ⟨n, hn, h3⟩ := isOfFinOrder_iff_pow_eq_one.1
      (isOfFinOrder_of_finite (Abelianization.of
        (PresentedGroup.of none : SeifertGroup true 0 b p)))
    have h4 := congrArg (Abelianization.lift f) h3
    rw [map_pow, Abelianization.lift_apply_of, hf, (Abelianization.lift f).map_one] at h4
    have h5 := congrArg Multiplicative.toAdd h4
    simp [hn.ne'] at h5

/-- Example. The Poincaré sphere is small. -/
theorem isSmallTriangle_poincare : IsSmallTriangle ⟨-1, true, 0, {(2, 1), (3, 1), (5, 1)}⟩ :=
  ⟨⟨rfl, rfl, rfl⟩, by norm_num [symbolEulerNumber]⟩

/-- Non-example. The flat manifold over the sphere with three cone points of order `3` has Euler
number zero, so it is not small. -/
theorem not_isSmallTriangle_flat :
    HasTriangleBase ⟨-1, true, 0, {(3, 1), (3, 1), (3, 1)}⟩ ∧
      ¬ IsSmallTriangle ⟨-1, true, 0, {(3, 1), (3, 1), (3, 1)}⟩ :=
  ⟨⟨rfl, rfl, rfl⟩, fun h => h.2 (by norm_num [symbolEulerNumber])⟩

/-! ### The list of exceptions -/

/-- Example. The half-turn manifold has a fibration over the Klein bottle and one over the sphere
with four exceptional fibres; both have their invariants on the list. -/
theorem isIsotopyException_halfTurn (o : Manifold.Orientation (𝓡 3) Manifold.HalfTurn) :
    ∃ (S S' : SeifertFibration Manifold.HalfTurn) (I I' : SeifertSymbol),
      S.HasInvariants o I ∧ S'.HasInvariants o I' ∧ I.orientableBase ≠ I'.orientableBase ∧
        IsIsotopyException I ∧ IsIsotopyException I' := by
  obtain ⟨S, -, h⟩ := FurtherTheory.halfTurn_kleinSymbol o
  obtain ⟨S', -, h'⟩ := FurtherTheory.halfTurn_sphereSymbol o
  exact ⟨S, S', _, _, h, h', by simp, .inr (.inr (.inr ⟨by norm_num [symbolEulerNumber], by simp⟩)),
    .inr (.inr (.inr ⟨by norm_num [symbolEulerNumber, Multiset.replicate_succ], .inr (.inl
      ⟨rfl, rfl, rfl⟩)⟩))⟩

/-- Example. The Hantzsche–Wendt manifold is on the list. -/
theorem isIsotopyException_hantzscheWendt (o : Manifold.Orientation (𝓡 3) Manifold.HantzscheWendt) :
    ∃ (S : SeifertFibration Manifold.HantzscheWendt) (I : SeifertSymbol),
      S.HasInvariants o I ∧ IsIsotopyException I := by
  obtain ⟨S, -, h⟩ := FurtherTheory.hantzscheWendt_symbol o
  exact ⟨S, _, h, .inr (.inr (.inr ⟨by norm_num [symbolEulerNumber, Multiset.replicate_succ],
    .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))⟩))⟩

/-- Value. A circle bundle over the torus, without exceptional fibres, is on the list only if it is
the 3-torus, with `b = 0`. -/
theorem isIsotopyException_torusBundle_iff (b : ℤ) :
    IsIsotopyException ⟨b, true, 1, 0⟩ ↔ b = 0 := by
  simp [IsIsotopyException, symbolEulerNumber]

/-- Value. A circle bundle over the Klein bottle with orientable total space is on the list only if
it is the half-turn manifold, with `b = 0`. -/
theorem isIsotopyException_kleinBundle_iff (b : ℤ) :
    IsIsotopyException ⟨b, false, 2, 0⟩ ↔ b = 0 := by
  simp [IsIsotopyException, symbolEulerNumber]

/-- Example. The prism manifold over the sphere with cone points of orders `2`, `2`, `3` is on the
list. -/
theorem isIsotopyException_prism : IsIsotopyException ⟨-1, true, 0, {(2, 1), (2, 1), (3, 1)}⟩ :=
  .inr (.inl ⟨rfl, rfl, 3, rfl⟩)

/-- Non-example. The Poincaré sphere is not on the list. -/
theorem not_isIsotopyException_poincare :
    ¬ IsIsotopyException ⟨-1, true, 0, {(2, 1), (3, 1), (5, 1)}⟩ := by
  rintro (⟨-, -, h⟩ | ⟨-, -, n, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
  · exact absurd h (by decide)
  · have h1 := congrArg (Multiset.count 2) h
    simp at h1
  · exact absurd h (by decide)
  · norm_num [symbolEulerNumber] at h

/-- Property. Every fibration of a closed manifold that is not unique up to isomorphism is on the
list. -/
theorem isIsotopyException_of_isSymbol {I : SeifertSymbol}
    (h : FurtherTheory.IsExceptionalManifold.IsSymbol I) : IsIsotopyException I := by
  obtain h | ⟨h1, h2, x, h⟩ | ⟨h1, h2, h3, -⟩ | rfl | rfl := h
  · exact .inl h
  · exact .inr (.inl ⟨h1, h2, x.1, by simp [h]⟩)
  · exact .inr (.inr (.inl ⟨h1, h2, h3⟩))
  · exact .inr (.inr (.inr ⟨by norm_num [symbolEulerNumber], by simp⟩))
  · exact .inr (.inr (.inr ⟨by norm_num [symbolEulerNumber], by simp⟩))

/-- Property. Among the fibrations with Euler number zero, those on the list are those that the
classification excepts and the 3-torus. -/
theorem isIsotopyException_iff_isExceptional {I : SeifertSymbol} (he : symbolEulerNumber I = 0) :
    IsIsotopyException I ↔
      I.IsExceptional ∨ (I.orientableBase = true ∧ I.genus = 1 ∧ I.pairs = 0) := by
  have h3 : (∃ n, I.pairs.map Prod.fst = {2, 2, n}) ↔
      Multiset.card I.pairs = 3 ∧ 2 ≤ Multiset.count 2 (I.pairs.map Prod.fst) := by
    constructor
    · rintro ⟨n, h⟩
      have h1 := congrArg Multiset.card h
      rw [Multiset.card_map] at h1
      rw [h]
      exact ⟨h1, by simp⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 h2)
      have h4 := congrArg Multiset.card ht
      rw [Multiset.card_map, Multiset.card_add, Multiset.card_replicate, h1] at h4
      obtain ⟨n, rfl⟩ := Multiset.card_eq_one.1 (show Multiset.card t = 1 by omega)
      exact ⟨n, ht⟩
  have hr : ∀ k, I.pairs.map Prod.fst = Multiset.replicate k 2 ↔
      Multiset.card I.pairs = k ∧ ∀ x ∈ I.pairs, x.1 = 2 := fun k => by
    rw [Multiset.eq_replicate, Multiset.card_map]
    simp
  rw [IsIsotopyException, SeifertSymbol.IsExceptional, h3, show ({2, 2, 2, 2} : Multiset ℕ) =
    Multiset.replicate 4 2 from rfl, show ({2, 2} : Multiset ℕ) = Multiset.replicate 2 2 from rfl,
    hr, hr, Multiset.card_eq_zero, and_iff_right he]
  simp only [or_comm, or_left_comm]

end Published3.Seifert
