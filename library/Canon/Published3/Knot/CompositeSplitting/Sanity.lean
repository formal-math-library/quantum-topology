/-
Tests for the splittings of the exterior of a composite knot.
-/
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Knot.TrefoilExteriorConjugates
import Canon.Lemmas.Links3.Knot.CollarProduct
import Canon.Lemmas.Links3.Knot.UnknotExterior
import Canon.Published3.Knot.CompositeSplitting

/-!
# Tests for `Published3.CompositeSplitting`

* Without holes the disc is the closed unit disc.
* Example: the exterior of the great circle has a splitting without summands.
* Example: the exterior of any knot has splittings into the exterior of the knot itself and any
  number of exteriors of trivial knots.
* Non-examples: there is no splitting without summands for a trefoil, nor for the great circle with
  a tubular neighbourhood that is twisted once.
* Without summands the exterior is a solid torus.
* The meridians of the summands are meridians of the knot.
-/

namespace Published3

namespace CompositeSplittingSanity

open Metric Set Knot

variable {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

theorem discWithHoles_zero : discWithHoles 0 = closedBall 0 1 := by
  ext p
  simp [discWithHoles]

/-- **The trivial knot** is a connected sum without summands. -/
theorem nonempty_unknot {K : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {μ : Fin 0 → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hμ : ∀ i, IsOrientedNeighbourhood (K i) (μ i)) :
    Nonempty (CompositeSplitting (UnknotExterior.isOrientedNeighbourhood 0) hμ) := by
  refine ⟨{
    product := ⟨fun x => ⟨UnknotExterior.slice (x.1, x.2),
      UnknotExterior.slice_mem_exterior 0 x.1.2.1⟩,
      (UnknotExterior.continuous_slice.comp (by fun_prop)).subtype_mk _⟩
    summand := fun i => i.elim0
    product_outer := fun p z w hp => Subtype.ext ?_
    product_eq_iff := fun i => i.elim0
    product_injective := fun x y h => ?_
    summand_injective := fun i => i.elim0
    disjoint_summand := fun i => i.elim0
    range_union := ?_ }⟩
  · change UnknotExterior.slice ((p : ℂ), w) = UnknotExterior.tube 0 (z, w)
    rw [UnknotExterior.tube_eq_slice, hp, zpow_zero, one_mul]
  · have h := UnknotExterior.slice_injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  · refine eq_univ_of_forall fun y => Or.inl ⟨(⟨(UnknotExterior.coord 0 y).1,
      UnknotExterior.norm_coord_le y, fun i => i.elim0⟩, (UnknotExterior.coord 0 y).2),
      Subtype.ext (UnknotExterior.slice_coord y)⟩

variable {K : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {μ : Fin 0 → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The framings add up: for the tubular neighbourhood of the trivial knot that is twisted once,
there is no splitting without summands. -/
theorem isEmpty_twisted (hμ : ∀ i, IsOrientedNeighbourhood (K i) (μ i)) :
    IsEmpty (CompositeSplitting (UnknotExterior.isOrientedNeighbourhood 1) hμ) := by
  refine ⟨fun S => ?_⟩
  let g (q : closedBall (0 : ℂ) 1) : neighbourhoodExterior (UnknotExterior.tube 1) :=
    S.product (⟨q, mem_closedBall_zero_iff.1 q.2, fun i => i.elim0⟩, 1)
  refine UnknotExterior.not_retraction (g := fun q => OpenBook.z₂ (g q).1.1) ?_ (fun q => ?_)
    fun q hq => ?_
  · exact OpenBook.continuous_z₂.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      (S.product.continuous.comp (by fun_prop))))
  · exact norm_pos_iff.1 (UnknotExterior.norm_pos (UnknotExterior.mem_exterior_iff.1 (g q).2))
  · obtain ⟨z, hz⟩ : ∃ z : Circle, (q : ℂ) = z := ⟨⟨q, mem_sphere_zero_iff_norm.2 hq⟩, rfl⟩
    have h1 : (g q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        UnknotExterior.tube 1 (z, ((1 : Circle) : ℂ)) :=
      congrArg Subtype.val (S.product_outer ⟨q, _⟩ z 1 hz)
    rw [UnknotExterior.tube_eq_slice, zpow_one, mul_one] at h1
    rw [hz]
    obtain ⟨-, h2⟩ := (UnknotExterior.slice_eq_iff _ _).1 h1.symm
    refine (div_eq_iff ?_).2 h2
    exact_mod_cast (UnknotExterior.norm_pos (UnknotExterior.mem_exterior_iff.1 (g q).2)).ne'

/-- Without summands the exterior is a solid torus. -/
theorem nonempty_homeomorph {h : IsOrientedNeighbourhood k ν}
    {hμ : ∀ i, IsOrientedNeighbourhood (K i) (μ i)} (S : CompositeSplitting h hμ) :
    Nonempty (closedBall (0 : ℂ) 1 × Circle ≃ₜ neighbourhoodExterior ν) := by
  rw [← discWithHoles_zero]
  have : CompactSpace (discWithHoles 0) :=
    isCompact_iff_compactSpace.1 (discWithHoles_zero ▸ isCompact_closedBall 0 1)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := .ofBijective S.product
    ⟨S.product_injective, fun y => ?_⟩) S.product.continuous⟩
  rcases S.range_union.ge (mem_univ y) with hy | hy
  · exact hy
  · exact (mem_iUnion.1 hy).elim fun i => i.elim0

/-- **The trefoil** is not a connected sum without summands. -/
theorem exists_trefoil_isEmpty (hμ : ∀ i, IsOrientedNeighbourhood (K i) (μ i)) :
    ∃ (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsOrientedNeighbourhood k ν), IsEmpty (CompositeSplitting h hμ) := by
  obtain ⟨ν, hν, hor, x, m, -, -, g, n, -, -, hne⟩ := exists_trefoil_exterior_conjugates
  refine ⟨fun z => ν (z, 0), ν, ⟨hν, fun _ => rfl, hor⟩, ⟨fun S => hne ?_⟩⟩
  obtain ⟨e⟩ := nonempty_homeomorph S
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨u⟩ := ContractibleSpace.hequiv (closedBall (0 : ℂ) 1) PUnit.{1}
  let E : ContinuousMap.HomotopyEquiv (neighbourhoodExterior ν) Circle :=
    e.symm.toHomotopyEquiv.trans
      ((u.prodCongr (.refl Circle)).trans (Homeomorph.punitProd Circle).toHomotopyEquiv)
  have hc (a b : FundamentalGroup (neighbourhoodExterior ν) x) : a * b = b * a :=
    (FundamentalGroup.mulEquivOfHomotopyEquiv E x).injective (by
      rw [map_mul, map_mul]
      exact FundamentalGroup.mul_comm_of_isTopologicalGroup _ _ _)
  have h (a b : FundamentalGroup (neighbourhoodExterior ν) x) : a * b * a⁻¹ = b := by
    rw [hc a, mul_inv_cancel_right]
  exact h n (Path.Homotopic.Quotient.mk m)

/-- The disc with holes lies in the annulus around its first hole. -/
theorem discWithHoles_subset (m : ℕ) : discWithHoles (m + 1) ⊆ annulus m := fun p hp =>
  ⟨by simpa [norm_mul, ← Nat.cast_add_one, -Nat.cast_add] using hp.2 0, hp.1⟩

/-- The place of a point of the `j`-th additional exterior, over the hole `j + 1`. -/
noncomputable def placed (m : ℕ) (j : Fin m) :
    C(neighbourhoodExterior (UnknotExterior.tube 0), annulus m × Circle) where
  toFun x := (⟨(j + 1 + (UnknotExterior.coord 0 x).1 / 4) / (m + 1), by
    have h := UnknotExterior.norm_coord_le x
    set q := (UnknotExterior.coord 0 x).1
    have hj : (j : ℝ) + 1 ≤ m := by exact_mod_cast j.2
    have h1 : (0 : ℝ) < m + 1 := by positivity
    have hm : ‖(m + 1 : ℂ)‖ = m + 1 := by exact_mod_cast Complex.norm_natCast (m + 1)
    have hj' : ‖(j + 1 : ℂ)‖ = j + 1 := by exact_mod_cast Complex.norm_natCast (j + 1)
    have h4 : ‖q / 4‖ ≤ 1 / 4 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith
    have hlow := norm_sub_le_norm_add (j + 1 : ℂ) (q / 4)
    have hupp := norm_add_le (j + 1 : ℂ) (q / 4)
    rw [hj'] at hlow hupp
    have hj0 : (0 : ℝ) ≤ j := by positivity
    constructor
    · rw [norm_div, hm, mul_div_cancel₀ _ h1.ne']
      linarith
    · rw [norm_div, hm, div_le_one h1]
      linarith⟩, (UnknotExterior.coord 0 x).2)
  continuous_toFun :=
    (((continuous_const.add ((continuous_fst.comp (UnknotExterior.coord 0).continuous).div_const
      _)).div_const _).subtype_mk _).prodMk
        (continuous_snd.comp (UnknotExterior.coord 0).continuous)

theorem coe_placed {m : ℕ} (j : Fin m) (x : neighbourhoodExterior (UnknotExterior.tube 0)) :
    (m + 1) * ((placed m j x).1 : ℂ) = j + 1 + (UnknotExterior.coord 0 x).1 / 4 :=
  mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero m)

theorem placed_injective {m : ℕ} (j : Fin m) : Function.Injective (placed m j) := by
  intro x y hxy
  have h1 : (UnknotExterior.coord 0 x).1 = (UnknotExterior.coord 0 y).1 := by
    have := coe_placed j x
    rw [hxy, coe_placed] at this
    simpa using this.symm
  have h2 : (UnknotExterior.coord 0 x).2 = (UnknotExterior.coord 0 y).2 :=
    (Prod.ext_iff.1 hxy).2
  refine Subtype.ext ((UnknotExterior.slice_coord x).symm.trans ?_)
  rw [Prod.ext h1 h2, UnknotExterior.slice_coord]

/-- The additional exteriors lie apart from the exterior of `k`. -/
theorem collar_placed_notMem (h : IsOrientedNeighbourhood k ν) {m : ℕ} (j : Fin m)
    (x : neighbourhoodExterior (UnknotExterior.tube 0)) :
    (collar h m (placed m j x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
      neighbourhoodExterior ν := by
  rw [collar_mem_iff]
  intro h4
  obtain ⟨z, hz⟩ := exists_circle_eq h4
  rw [coe_placed] at hz
  have h5 : ((j : ℕ) + 1 : ℂ) = z / 4 - (UnknotExterior.coord 0 x).1 / 4 := eq_sub_of_add_eq hz
  have h6 := norm_sub_le ((z : ℂ) / 4) ((UnknotExterior.coord 0 x).1 / 4)
  have hj : ‖((j : ℕ) + 1 : ℂ)‖ = (j : ℕ) + 1 := by
    exact_mod_cast Complex.norm_natCast ((j : ℕ) + 1)
  rw [← h5, hj, norm_div, norm_div, Circle.norm_coe, Complex.norm_ofNat] at h6
  have h7 := UnknotExterior.norm_coord_le x
  have h8 : (0 : ℝ) ≤ (j : ℕ) := by positivity
  linarith

/-- The additional exteriors lie apart from each other. -/
theorem eq_of_placed_eq {m : ℕ} {i j : Fin m}
    {x y : neighbourhoodExterior (UnknotExterior.tube 0)} (hxy : placed m i x = placed m j y) :
    i = j := by
  have h := coe_placed i x
  rw [hxy, coe_placed] at h
  have h5 : ((j : ℤ) - (i : ℤ) : ℂ) =
      (UnknotExterior.coord 0 x).1 / 4 - (UnknotExterior.coord 0 y).1 / 4 := by
    push_cast
    linear_combination h
  have h6 := norm_sub_le ((UnknotExterior.coord 0 x).1 / 4) ((UnknotExterior.coord 0 y).1 / 4)
  rw [← h5, norm_div, norm_div, Complex.norm_ofNat, ← Int.cast_sub, Complex.norm_intCast] at h6
  have h7 := UnknotExterior.norm_coord_le x
  have h8 := UnknotExterior.norm_coord_le y
  have h9 : |((j : ℤ) - (i : ℤ) : ℤ)| < 1 := by
    have : |(((j : ℤ) - (i : ℤ) : ℤ) : ℝ)| < 1 := by linarith
    exact_mod_cast this
  exact Fin.ext (by have := Int.abs_lt_one_iff.1 h9; omega)

/-- The collar meets an additional exterior over the circle of its hole. -/
theorem collar_eq_placed_iff (h : IsOrientedNeighbourhood k ν) {m : ℕ} (j : Fin m)
    (p : discWithHoles (m + 1)) (w : Circle) (x : neighbourhoodExterior (UnknotExterior.tube 0)) :
    collar h m (⟨p, discWithHoles_subset m p.2⟩, w) = collar h m (placed m j x) ↔
      ∃ z : Circle, ((m + 1 : ℕ) : ℂ) * p = (j.succ : ℕ) + z / 4 ∧
        x = (UnknotExterior.isOrientedNeighbourhood 0).boundaryPoint (z, w) := by
  constructor
  · intro hx
    obtain ⟨hp, hw⟩ := Prod.ext_iff.1 (collar_injective h m hx)
    have hp' : (m + 1) * (p : ℂ) = j + 1 + (UnknotExterior.coord 0 x).1 / 4 := by
      rw [← coe_placed, ← hp]
    have hq := p.2.2 j.succ
    have e : ((m + 1 : ℕ) : ℂ) * p - ((j.succ : ℕ) : ℂ) = (UnknotExterior.coord 0 x).1 / 4 := by
      rw [Fin.val_succ, Nat.cast_add_one, Nat.cast_add_one, hp', add_sub_cancel_left]
    rw [e, norm_div, Complex.norm_ofNat, div_le_div_iff_of_pos_right four_pos] at hq
    refine ⟨⟨(UnknotExterior.coord 0 x).1, mem_sphere_zero_iff_norm.2
      (le_antisymm (UnknotExterior.norm_coord_le x) hq)⟩, sub_eq_iff_eq_add'.1 e, Subtype.ext ?_⟩
    refine (UnknotExterior.slice_coord x).symm.trans ?_
    have hw : w = (UnknotExterior.coord 0 x).2 := hw
    change _ = UnknotExterior.tube 0 (_, w)
    rw [UnknotExterior.tube_eq_slice, zpow_zero, one_mul, hw]
  · rintro ⟨z, hz, rfl⟩
    have e : UnknotExterior.coord 0
        ((UnknotExterior.isOrientedNeighbourhood 0).boundaryPoint (z, w)) = ((z : ℂ), w) := by
      refine UnknotExterior.slice_injective ((UnknotExterior.slice_coord _).trans ?_)
      change UnknotExterior.tube 0 (z, w) = _
      rw [UnknotExterior.tube_eq_slice, zpow_zero, one_mul]
    refine congrArg _ (Prod.ext (Subtype.ext ?_) (congrArg Prod.snd e).symm)
    refine mul_left_cancel₀ (a := (m + 1 : ℂ)) (by exact_mod_cast Nat.succ_ne_zero m) ?_
    rw [coe_placed, e]
    simpa using hz

/-- A point over the inside of a hole lies in the additional exterior. -/
theorem placed_slice {m : ℕ} (j : Fin m) {p : annulus m}
    (hp : ‖((m + 1 : ℕ) : ℂ) * p - (j.succ : ℕ)‖ < 1 / 4) (w : Circle) :
    placed m j ⟨UnknotExterior.slice (4 * (((m + 1 : ℕ) : ℂ) * p - (j.succ : ℕ)), w),
      UnknotExterior.slice_mem_exterior 0 (by
        rw [norm_mul, Complex.norm_ofNat]
        linarith)⟩ = (p, w) := by
  set x : neighbourhoodExterior (UnknotExterior.tube 0) := ⟨_, _⟩
  have e : UnknotExterior.coord 0 x = (4 * (((m + 1 : ℕ) : ℂ) * p - (j.succ : ℕ)), w) :=
    UnknotExterior.slice_injective (UnknotExterior.slice_coord x)
  refine Prod.ext (Subtype.ext ?_) (Prod.ext_iff.1 e).2
  refine mul_left_cancel₀ (a := (m + 1 : ℂ)) (by exact_mod_cast Nat.succ_ne_zero m) ?_
  rw [coe_placed, e]
  push_cast [Fin.val_succ]
  ring

/-- **Adding trivial knots** to any knot. -/
theorem nonempty_add_unknots (h : IsOrientedNeighbourhood k ν) (m : ℕ) :
    Nonempty (CompositeSplitting (isOrientedNeighbourhood_halve h)
      (UnknotExterior.isOrientedNeighbourhood_cons h m)) := by
  refine ⟨{
    product := (collar h m).comp ⟨fun x => (⟨x.1, discWithHoles_subset m x.1.2⟩, x.2), by fun_prop⟩
    summand := Fin.cases ⟨inclusion (exterior_subset_halve ν), continuous_inclusion
        (exterior_subset_halve ν)⟩
      fun j => (collar h m).comp (placed m j)
    product_outer := fun p z w hp => collar_outer h _ z w hp
    product_eq_iff := Fin.cases (fun p w x => ?first) fun j p w x => ?further
    product_injective := fun x y hxy => ?product
    summand_injective := Fin.cases (inclusion_injective (exterior_subset_halve ν))
      fun j x y hxy => ?summand
    disjoint_summand := fun i j hij => ?disjoint
    range_union := ?union }⟩
  case first =>
    constructor
    · intro hx
      have hx' : (collar h m (⟨p, discWithHoles_subset m p.2⟩, w) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x := congrArg Subtype.val hx
      obtain ⟨z, hz⟩ := exists_circle_eq ((collar_mem_iff h _).1 (hx' ▸ x.2))
      refine ⟨z, by simpa using hz, Subtype.ext ?_⟩
      rw [← hx', collar_inner h hz]
      rfl
    · rintro ⟨z, hz, rfl⟩
      exact Subtype.ext (collar_inner h (by simpa using hz) w)
  case further => exact collar_eq_placed_iff h j p w x
  case product =>
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (collar_injective h m hxy)
    exact Prod.ext (Subtype.ext (congrArg (fun q : annulus m => (q : ℂ)) h1)) h2
  case summand => exact placed_injective j (collar_injective h m hxy)
  case disjoint =>
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact hij rfl
      | succ j => exact collar_placed_notMem h j y (congrArg Subtype.val hy ▸ x.2)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact collar_placed_notMem h i x (congrArg Subtype.val hy ▸ y.2)
      | succ j => exact hij (congrArg _ (eq_of_placed_eq (collar_injective h m hy).symm))
  case union =>
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ neighbourhoodExterior ν
    · exact Or.inr (mem_iUnion.2 ⟨0, ⟨y, hy⟩, rfl⟩)
    obtain ⟨⟨p, w⟩, rfl⟩ := exists_collar_eq h m y hy
    by_cases hp : (p : ℂ) ∈ discWithHoles (m + 1)
    · exact Or.inl ⟨(⟨p, hp⟩, w), rfl⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), ‖((m + 1 : ℕ) : ℂ) * p - (i : ℕ)‖ < 1 / 4 := by
      by_contra! hc
      exact hp ⟨p.2.2, hc⟩
    induction i using Fin.cases with
    | zero =>
      refine absurd p.2.1 (not_le.2 ?_)
      have hm : ‖((m + 1 : ℕ) : ℂ)‖ = m + 1 := by exact_mod_cast Complex.norm_natCast (m + 1)
      rwa [Fin.val_zero, Nat.cast_zero, sub_zero, norm_mul, hm] at hi
    | succ j => exact Or.inr (mem_iUnion.2 ⟨j.succ, _,
        congrArg (collar h m) (placed_slice j hi w)⟩)

/-- A segment in the disc with holes, from the top of the `i`-th hole up to the unit circle. -/
theorem segment_mem {n : ℕ} (i : Fin n) {y : ℝ} (h1 : 1 / 4 ≤ n * y)
    (h2 : (i / n : ℝ) ^ 2 + y ^ 2 ≤ 1) : (⟨(i : ℝ) / n, y⟩ : ℂ) ∈ discWithHoles n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  refine ⟨?_, fun j => ?_⟩
  · rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk]
    linarith
  · have hre : ((n : ℂ) * (⟨(i : ℝ) / n, y⟩ : ℂ) - (j : ℕ)).re = (i : ℕ) - (j : ℕ) := by
      simp [mul_div_cancel₀ _ hn.ne']
    have him : ((n : ℂ) * (⟨(i : ℝ) / n, y⟩ : ℂ) - (j : ℕ)).im = n * y := by simp
    by_cases hij : i = j
    · refine le_trans ?_ (Complex.abs_im_le_norm _)
      rw [him]
      exact h1.trans (le_abs_self _)
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [hre]
      have : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
        Int.one_le_abs (sub_ne_zero.2 fun h => hij (Fin.ext (by exact_mod_cast h)))
      have h' : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by exact_mod_cast this
      linarith

/-- **The meridians of the summands are meridians of the knot**: the meridian circles of the `i`-th
summand can be moved to meridian circles of `k` in the exterior. -/
theorem meridian_homotopic {h : IsOrientedNeighbourhood k ν} {n : ℕ}
    {K : Fin n → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {μ : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {hμ : ∀ i, IsOrientedNeighbourhood (K i) (μ i)} (S : CompositeSplitting h hμ) (i : Fin n) :
    ∃ (z z' : Circle) (F : C(unitInterval × Circle, neighbourhoodExterior ν)),
      ∀ w, F (0, w) = S.summand i ((hμ i).boundaryPoint (z, w)) ∧
        F (1, w) = h.boundaryPoint (z', w) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := by positivity
  have hx : (i / n : ℝ) ≤ 1 - 1 / n := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one hn]
    exact hi
  have hx0 : (0 : ℝ) ≤ i / n := by positivity
  have hn1 : (1 / n : ℝ) ≤ 1 := by linarith
  have hn0 : (0 : ℝ) < 1 / n := by positivity
  set y₁ := √(1 - (i / n : ℝ) ^ 2)
  have hy : y₁ ^ 2 = 1 - (i / n : ℝ) ^ 2 := Real.sq_sqrt (by nlinarith)
  have hy0 : 0 ≤ y₁ := Real.sqrt_nonneg _
  have hy1 : 1 / n * (1 / 4) ≤ y₁ := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  let y (t : unitInterval) : ℝ := (1 - t) * (1 / n * (1 / 4)) + t * y₁
  have hmem (t : unitInterval) : (⟨(i : ℝ) / n, y t⟩ : ℂ) ∈ discWithHoles n := by
    have ht := t.2.1
    have ht' := t.2.2
    have h1 : 1 / n * (1 / 4) ≤ y t := by
      simp only [y]
      nlinarith
    have h2 : y t ≤ y₁ := by
      simp only [y]
      nlinarith
    refine segment_mem i ?_ ?_
    · calc (1 / 4 : ℝ) = n * (1 / n * (1 / 4)) := by
            rw [← mul_assoc, mul_one_div_cancel hn.ne', one_mul]
        _ ≤ n * y t := mul_le_mul_of_nonneg_left h1 hn.le
    · have h3 : 0 ≤ y t := (by positivity : (0 : ℝ) ≤ 1 / n * (1 / 4)).trans h1
      have := pow_le_pow_left₀ h3 h2 2
      linarith
  have hc : Continuous fun t : unitInterval => (⟨(i : ℝ) / n, y t⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (f := fun t : unitInterval => ((i : ℝ) / n, y t))
      (by fun_prop)
  have hz : ‖(⟨(i : ℝ) / n, y 1⟩ : ℂ)‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [Complex.sq_norm, Complex.normSq_mk]
    simp only [y, Set.Icc.coe_one]
    nlinarith
  refine ⟨⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩,
    ⟨⟨(i : ℝ) / n, y 1⟩, mem_sphere_zero_iff_norm.2 hz⟩,
    S.product.comp ⟨fun x => (⟨_, hmem x.1⟩, x.2),
      ((hc.comp continuous_fst).subtype_mk _).prodMk continuous_snd⟩, fun w => ⟨?_, ?_⟩⟩
  · refine (S.product_eq_iff i _ w _).2 ⟨_, ?_, rfl⟩
    apply Complex.ext <;> simp [y]
    · field_simp
    · field_simp
  · exact S.product_outer _ _ w rfl

end CompositeSplittingSanity

end Published3
