/-
Tests for the cyclic cover of a space branched along the zeros of a complex function.
-/
import Canon.Published3.Covering.RootCover
import Canon.Published3.Covering.AlgebraicFunction
import Canon.Lemmas.BranchedCover.SphereFlattening
import Canon.Lemmas.Checks.Knot.UnknotCyclicCovers

/-!
# Tests for `Published3.rootCover`

* Over a point where the function does not vanish lie `n` points, over a zero one point.
* Off the zeros of a continuous function the projection is a covering map, and two points over the
  same point differ by an `n`-th root of unity.
* The cover of the plane branched at the origin is the plane with the projection `z ↦ z ^ n`.
* The cover of the 3-sphere in `ℂ²` given by the second coordinate is its double cover branched
  along the great circle, in the sense of the cyclic covers branched along a knot.
* For `n = 1` the projection is a homeomorphism; for `f = 1` and `n = 2` the cover is not connected.
* Off the zeros the cover is the root covering of the polynomials `w ^ n - f x`.
-/

namespace Published3.rootCover

open Set Topology Polynomial

variable {X : Type*} {f : X → ℂ} {n : ℕ}

/-- A complex number other than zero has `n` roots of order `n`. -/
theorem encard_setOf_pow_eq (hn : n ≠ 0) {a : ℂ} (ha : a ≠ 0) : {w : ℂ | w ^ n = a}.encard = n := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a (Nat.pos_of_ne_zero hn)
  have h1 : {w : ℂ | w ^ n = a} = (nthRoots n a).toFinset := by
    ext w
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_nthRoots (Nat.pos_of_ne_zero hn), mem_ofPred_eq]
  rw [h1, encard_coe_eq_coe_finsetCard,
    Multiset.toFinset_card_of_nodup ((Complex.isPrimitiveRoot_exp n hn).nthRoots_nodup ha),
    (Complex.isPrimitiveRoot_exp n hn).card_nthRoots, if_pos ⟨u, hu⟩]

/-- There are `n` points over a point where the function does not vanish. -/
theorem encard_preimage_proj (hn : n ≠ 0) {x : X} (hx : f x ≠ 0) :
    (proj f n ⁻¹' {x}).encard = n := by
  rw [← encard_setOf_pow_eq hn hx]
  refine encard_congr ⟨fun p => ⟨p.1.1.2, ?_⟩, fun w => ⟨⟨(x, w.1), w.2⟩, rfl⟩, fun p => ?_,
    fun w => rfl⟩
  · exact Eq.trans p.1.2 (congrArg f p.2)
  · exact Subtype.ext (Subtype.ext (Prod.ext (Eq.symm p.2) rfl))

/-- There is one point over a zero of the function. -/
theorem existsUnique_proj_eq (hn : n ≠ 0) {x : X} (hx : f x = 0) : ∃! p, proj f n p = x := by
  refine ⟨⟨(x, 0), by rw [rootCover, mem_ofPred_eq, zero_pow hn, hx]⟩, rfl, fun p hp => ?_⟩
  refine Subtype.ext (Prod.ext hp (eq_zero_of_pow_eq_zero (n := n) ?_))
  rw [show p.1.2 ^ n = f p.1.1 from p.2, show p.1.1 = x from hp, hx]

/-- Two points lie over the same point when they differ by an `n`-th root of unity. -/
theorem proj_eq_iff (hn : n ≠ 0) (p q : rootCover f n) :
    proj f n p = proj f n q ↔ ∃ ζ : ℂ, ζ ^ n = 1 ∧ (q : X × ℂ) = (p.1.1, ζ * p.1.2) := by
  constructor
  · intro h
    have h1 : p.1.2 ^ n = q.1.2 ^ n := by
      rw [show p.1.2 ^ n = f p.1.1 from p.2, show q.1.2 ^ n = f q.1.1 from q.2]
      exact congrArg f h
    by_cases h0 : p.1.2 = 0
    · refine ⟨1, one_pow n, Prod.ext h.symm ?_⟩
      rw [h0, mul_zero]
      exact eq_zero_of_pow_eq_zero (n := n) (by rw [← h1, h0, zero_pow hn])
    · refine ⟨q.1.2 / p.1.2, ?_, Prod.ext h.symm (div_mul_cancel₀ _ h0).symm⟩
      rw [div_pow, ← h1, div_self (pow_ne_zero n h0)]
  · rintro ⟨ζ, -, h⟩
    exact (congrArg Prod.fst h).symm

/-- Off the zeros of a continuous function the projection is a covering map. -/
theorem isCoveringMapOn_proj [TopologicalSpace X] (hf : Continuous f) (hn : n ≠ 0) :
    IsCoveringMapOn (proj f n) {x | f x ≠ 0} := fun x hx =>
  let h : rootCover f n ≃ₜ {p : X × ℂ // f p.1 = p.2 ^ n} :=
    Homeomorph.setCongr (Set.ext fun _ => eq_comm)
  ((BranchedCover.isEvenlyCovered_pullback_fst hf (isCoveringMapOn_npow n
    (Nat.cast_ne_zero.2 hn) (f x) hx)).comp_homeomorph h).to_isEvenlyCovered_preimage

/-- **The cover of the plane branched at the origin**: the plane with the projection
`z ↦ z ^ n`. -/
theorem exists_homeomorph_plane (n : ℕ) :
    ∃ h : ℂ ≃ₜ rootCover (id : ℂ → ℂ) n, ∀ z, proj id n (h z) = z ^ n :=
  ⟨{ toFun := fun z => ⟨(z ^ n, z), rfl⟩
     invFun := fun p => p.1.2
     left_inv := fun _ => rfl
     right_inv := fun p => Subtype.ext (Prod.ext p.2 rfl)
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop }, fun _ => rfl⟩

/-- **The double cover of the 3-sphere branched along the great circle** is the cover given by the
second complex coordinate, which vanishes on the circle. -/
theorem isCyclicBranchedCoveringOverKnot_proj :
    IsCyclicBranchedCoveringOverKnot Sphere3.greatCircle 2
      (proj (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (⟨x.1 2, x.1 3⟩ : ℂ)) 2) := by
  obtain ⟨Q, hQ⟩ := Checks.CyclicCovers.exists_homeomorph_roots 2
  have h2 : IsCyclicBranchedCoveringOverKnot Sphere3.greatCircle 2 Sphere3.polarCover :=
    { toIsBranchedCoveringOverLink := Sphere3.isBranchedCoveringOverLink_polarCover
      isTame := Sphere3.isTame_greatCircle
      isConnected_preimage_compl := by
        rw [Sphere3.preimage_polarCover_compl_greatCircle]
        exact Sphere3.isConnected_compl_greatCircle
      range_map := fun x => (Sphere3.range_map_restrictPreimage_polarCover_eq_iff x 2).2 rfl }
  let h : rootCover (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (⟨x.1 2, x.1 3⟩ : ℂ)) 2 ≃ₜ Checks.CyclicCovers.Roots 2 :=
    Homeomorph.setCongr (Set.ext fun _ => eq_comm)
  have h3 : proj _ 2 = Sphere3.polarCover ∘ (h.trans Q) := by
    funext p
    have h4 : BranchedCover.polarDouble ⟨(Q (h p)).1 2, (Q (h p)).1 3⟩ = ⟨p.1.1.1 2, p.1.1.1 3⟩ := by
      refine Eq.trans ?_ p.2
      rw [BranchedCover.polarDouble_eq_sq, show (⟨(Q (h p)).1 2, (Q (h p)).1 3⟩ : ℂ) =
        BranchedCover.sqrtScale.symm p.1.2 from ?_, Homeomorph.apply_symm_apply]
      refine (hQ (h p)).2.2.trans ?_
      rw [pow_one]
      rfl
    exact Sphere3.ext_coord (hQ (h p)).1.symm (hQ (h p)).2.1.symm (congrArg Complex.re h4).symm
      (congrArg Complex.im h4).symm
  rw [h3]
  exact h2.comp_homeomorph _

/-- For `n = 1` the projection is a homeomorphism. -/
theorem isHomeomorph_proj_one [TopologicalSpace X] (hf : Continuous f) :
    IsHomeomorph (proj f 1) :=
  (Homeomorph.mk (Equiv.mk (proj f 1) (fun x => ⟨(x, f x), pow_one _⟩)
    (fun p => Subtype.ext (Prod.ext rfl ((pow_one _).symm.trans p.2).symm)) fun _ => rfl)
    (by unfold proj; fun_prop) (by fun_prop)).isHomeomorph

/-- The double cover given by the constant function `1` is not connected. -/
theorem not_preconnectedSpace_one [TopologicalSpace X] [Nonempty X] :
    ¬ PreconnectedSpace (rootCover (fun _ : X => 1) 2) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ))
    (f := fun p : rootCover (fun _ : X => 1) 2 => p.1.2.re) (by fun_prop)
    ⟨⟨(x, -1), neg_one_sq⟩, by norm_num⟩ ⟨⟨(x, 1), one_pow 2⟩, by norm_num⟩
  obtain h1 | h1 := sq_eq_one_iff.1 (show p.1.2 ^ 2 = 1 from p.2) <;>
    norm_num [h1] at hp

/-- Off the zeros the cover is the root covering of the polynomials `w ^ n - f x`. -/
theorem mem_and_ne_zero_iff (hn : 2 ≤ n) (p : X × ℂ) :
    p ∈ rootCover f n ∧ f p.1 ≠ 0 ↔
      p.1 ∉ AlgebraicFunction.singularSet (fun x => (Polynomial.X ^ n - C (f x) : ℂ[X])) n ∧
        (Polynomial.X ^ n - C (f p.1) : ℂ[X]).eval p.2 = 0 := by
  have h1 : ∀ w, (Polynomial.X ^ n - C (f p.1) : ℂ[X]).eval w = 0 ↔ w ^ n = f p.1 := fun w => by
    simp [sub_eq_zero]
  have h2 : p.1 ∉ AlgebraicFunction.singularSet (fun x => (Polynomial.X ^ n - C (f x) : ℂ[X])) n ↔
      f p.1 ≠ 0 := by
    rw [AlgebraicFunction.singularSet, mem_ofPred_eq, not_not]
    simp only [h1]
    refine ⟨fun h h0 => ?_, encard_setOf_pow_eq (by omega)⟩
    rw [h0, show {w : ℂ | w ^ n = 0} = {0} from ?_, encard_singleton] at h
    · norm_cast at h
      omega
    · ext w
      simp [show n ≠ 0 by omega]
  rw [h1, h2, and_comm]
  rfl

end Published3.rootCover
