/-
Tests for the domains of combinatorial Heegaard diagrams.
-/
import Canon.Lemmas.Links2.CurveMap.Examples
import Canon.Published2.CurveMap.Domain
import Canon.Published2.CurveMap.Sanity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the domains of combinatorial Heegaard diagrams

* `IsNice`: the sphere cut into bigons is nice, without any basepoint; the diagram of genus two with
  a single region of twelve corners is nice only when this region has the basepoint.
* `IsConnectingDomain`: the upper half of the unit disc is a domain from `-1` to `1` and not from
  `1` to `-1`; domains can be added and reversed; the crossings at which a domain is balanced.
* `eulerMeasure`: the values on regions, additivity, and the Euler characteristic as the value on
  the whole surface.
* `pointMeasure`: the average over the four corners.
* `maslovIndex`: a bigon has index `1`, and the whole surface of genus two has index `2`.
-/

namespace Published2.CurveMap.DomainSanity

open Examples

variable {D V E F : Type*} [Finite D] (M : CurveMap D V E F)

/-! ### Nice diagrams -/

/-- Example. The regions of the real line and the unit circle in the sphere are bigons, so that this
diagram is nice, even without basepoints. -/
theorem isNice_sphere : sphere.IsNice ∅ := fun d _ => .inl (card_face_sphere d)

/-- Non-example. The diagram of genus two without basepoint. -/
theorem not_isNice_lShape : ¬ lShape.IsNice ∅ := fun h => by
  have := h (0, 0) (Set.notMem_empty _)
  rw [IsSquareAt, card_face_lShape] at this
  omega

/-- Example. With a basepoint in its only region this diagram is nice. -/
theorem isNice_lShape : lShape.IsNice {0} := fun _ hd => absurd (Subsingleton.elim _ _) hd

/-! ### Domains -/

/-- Example. The upper half disc is a domain from `-1` to `1`; it avoids the outside of the disc. -/
theorem isConnectingDomain_halfDisc : sphere.IsConnectingDomain {0, 3} {1} {0} halfDisc where
  isRegionConstant := by
    unfold IsRegionConstant
    decide
  eq_zero := by
    decide
  boundary v := by
    have key : ∀ v : Fin 2, halfDisc (sphere.rot (v, 0)) +
        halfDisc (sphere.rot (sphere.rot (sphere.rot (v, 0)))) - halfDisc (v, 0) -
          halfDisc (sphere.rot (sphere.rot (v, 0))) =
        (if v = 0 then 1 else 0) - if v = 1 then 1 else 0 := by
      decide
    have h : sphere.edge (v, 0) ∈ sphere.first := by
      fin_cases v
      exacts [.inl rfl, .inr rfl]
    refine (firstBoundary_vert sphere halfDisc h).trans ?_
    convert key v <;> rfl

/-- Non-example. It is no domain from `1` to `-1`. -/
theorem not_isConnectingDomain_halfDisc : ¬ sphere.IsConnectingDomain {0, 3} {0} {1} halfDisc :=
  fun h => by
    have h1 := (h.boundary 0).symm.trans (isConnectingDomain_halfDisc.boundary 0)
    simp at h1

/-- Non-example. It does not avoid the region `1`, the upper inner half. -/
theorem not_isConnectingDomain_avoiding :
    ¬ sphere.IsConnectingDomain {1} {1} {0} halfDisc := fun h =>
  one_ne_zero (h.eq_zero (0, 1) rfl)

/-- Non-example. Two corners of different regions are no domain, even if each is at the right
crossing. -/
theorem not_isConnectingDomain_corners : ¬ sphere.IsConnectingDomain ∅ {1} {0}
    (fun d => if d = (0, 1) ∨ d = (1, 2) then 1 else 0) := fun h =>
  absurd (h.isRegionConstant (0, 1) (1, 0) rfl) (by decide)

/-- The boundary is additive. -/
theorem firstBoundary_add (f g : D → ℤ) (v : V) :
    M.firstBoundary (f + g) v = M.firstBoundary f v + M.firstBoundary g v := by
  obtain ⟨d, rfl, hd⟩ : ∃ d, M.vert d = v ∧ M.edge d ∈ M.first := by
    obtain ⟨d, rfl⟩ := M.vert_surjective v
    by_cases hd : M.edge d ∈ M.first
    · exact ⟨d, rfl, hd⟩
    · exact ⟨M.rot d, (CurveMapSanity.vert_eq_iff M d _).2 (.inr (.inl rfl)),
        (M.edge_rot_mem_iff d).2 hd⟩
  simp only [firstBoundary_vert M _ hd, Pi.add_apply]
  ring

/-- The boundary of the zero chain is zero. -/
theorem firstBoundary_zero (v : V) : M.firstBoundary 0 v = 0 := by
  simp [firstBoundary]

variable {M} {w : Set F} {x y z : Set V} {f g : D → ℤ}

/-- Property. Domains from `x` to `y` and from `y` to `z` add up to a domain from `x` to `z`. -/
theorem isConnectingDomain_add (hf : M.IsConnectingDomain w x y f)
    (hg : M.IsConnectingDomain w y z g) : M.IsConnectingDomain w x z (f + g) where
  isRegionConstant d d' h := congrArg₂ (· + ·) (hf.1 d d' h) (hg.1 d d' h)
  eq_zero d h := by rw [Pi.add_apply, hf.2 d h, hg.2 d h, add_zero]
  boundary v := by
    rw [firstBoundary_add, hf.3, hg.3]
    ring

/-- Property. The negative of a domain from `x` to `y` is a domain from `y` to `x`. -/
theorem isConnectingDomain_neg (hf : M.IsConnectingDomain w x y f) :
    M.IsConnectingDomain w y x (-f) where
  isRegionConstant d d' h := congrArg Neg.neg (hf.1 d d' h)
  eq_zero d h := by rw [Pi.neg_apply, hf.2 d h, neg_zero]
  boundary v := by
    have h := firstBoundary_add M f (-f) v
    rw [add_neg_cancel, firstBoundary_zero, hf.3] at h
    linear_combination -h

/-- Link. A domain from `x` to `y` is balanced at the crossings that belong to both or to neither of
`x` and `y`. -/
theorem isBalancedAt_iff (hf : M.IsConnectingDomain w x y f) (v : V) :
    M.IsBalancedAt f v ↔ (v ∈ x ↔ v ∈ y) := by
  rw [IsBalancedAt, hf.boundary v]
  by_cases hx : v ∈ x <;> by_cases hy : v ∈ y <;> simp [hx, hy]

/-! ### The Euler measure -/

variable (M)

/-- The Euler measure as a finite sum. -/
theorem eulerMeasure_eq_sum [Fintype D] (f : D → ℤ) : M.eulerMeasure f =
    ∑ d, (f d : ℚ) * (1 / Nat.card {d' // M.face d' = M.face d} - 1 / 4) :=
  finsum_eq_sum_of_fintype _

/-- Value. The Euler measure of the upper half disc, a bigon, is `1 / 2`. -/
theorem eulerMeasure_halfDisc : sphere.eulerMeasure halfDisc = 1 / 2 := by
  simp only [eulerMeasure_eq_sum, card_face_sphere]
  simp [halfDisc, Fintype.sum_prod_type, Fin.sum_univ_succ]
  norm_num

/-- Property. The Euler measure is additive. -/
theorem eulerMeasure_add (f g : D → ℤ) :
    M.eulerMeasure (f + g) = M.eulerMeasure f + M.eulerMeasure g := by
  have := Fintype.ofFinite D
  simp only [eulerMeasure_eq_sum, ← Finset.sum_add_distrib, Pi.add_apply, Int.cast_add, add_mul]

/-- The number of darts of a face is not zero. -/
theorem card_face_ne_zero (p : F) : (Nat.card {d // M.face d = p} : ℚ) ≠ 0 := by
  obtain ⟨d, hd⟩ := M.face_surjective p
  have : Nonempty {d // M.face d = p} := ⟨⟨d, hd⟩⟩
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

/-- A sum over the corners, by regions. -/
theorem sum_eq_sum_face [Fintype D] [Fintype F] (u : F → ℚ) :
    ∑ d, u (M.face d) = ∑ p, Nat.card {d // M.face d = p} * u p := by
  classical
  rw [← (Equiv.sigmaFiberEquiv M.face).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_congr rfl fun (d : {d // M.face d = p}) _ =>
    show u (M.face (Equiv.sigmaFiberEquiv M.face ⟨p, d⟩)) = u p from congrArg u d.2]
  simp [Nat.card_eq_fintype_card]

/-- Value. The Euler measure of a region with `n` corners is `1 - n / 4`. -/
theorem eulerMeasure_region (p : F) : M.eulerMeasure (Set.indicator {d | M.face d = p} 1) =
    1 - Nat.card {d // M.face d = p} / 4 := by
  classical
  have := Fintype.ofFinite D
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite F
  have h := card_face_ne_zero M p
  have key := sum_eq_sum_face M fun q =>
    (if q = p then (1 : ℚ) else 0) * (1 / Nat.card {d' // M.face d' = q} - 1 / 4)
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at key
  rw [eulerMeasure_eq_sum]
  refine (Finset.sum_congr rfl fun d _ => ?_).trans (key.trans ?_)
  · simp [Set.indicator_apply]
  · field_simp

/-- Property. The Euler measure of the whole surface is its Euler characteristic. -/
theorem eulerMeasure_one : M.eulerMeasure 1 = Nat.card V - Nat.card E + Nat.card F := by
  classical
  have := Fintype.ofFinite D
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite F
  have hE := CurveMapSanity.card_edge M
  have hD := CurveMapSanity.card_eq_mul (CurveMapSanity.card_vert M)
  rw [eulerMeasure_eq_sum]
  simp only [Pi.one_apply, Int.cast_one, one_mul, Finset.sum_sub_distrib]
  rw [sum_eq_sum_face M fun q => 1 / Nat.card {d' // M.face d' = q},
    Finset.sum_congr rfl fun q _ => mul_one_div_cancel (card_face_ne_zero M q)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
    hD, hE]
  push_cast
  ring

/-! ### The point measure and the index -/

/-- The point measure as a finite sum. -/
theorem pointMeasure_eq_sum [Fintype D] (x : Set V) [DecidablePred (· ∈ x)] (f : D → ℤ) :
    M.pointMeasure x f = ∑ d, if M.vert d ∈ x then (f d : ℚ) / 4 else 0 := by
  rw [pointMeasure, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun d _ => finsum_eq_if

/-- Value. The point measure at a crossing is the average over its four corners. -/
theorem pointMeasure_singleton (f : D → ℤ) (d : D) : M.pointMeasure {M.vert d} f =
    (f d + f (M.rot d) + f (M.rot (M.rot d)) + f (M.rot (M.rot (M.rot d)))) / 4 := by
  classical
  have := Fintype.ofFinite D
  have h1 : ∀ e, M.rot e ≠ e := CurveMapSanity.rot_ne M
  have h2 := M.rot_two_ne
  have h3 : M.rot (M.rot (M.rot d)) ≠ d := fun h => h1 d (by
    have := M.rot_four d
    rwa [h] at this)
  have hs : (Finset.univ.filter fun e => M.vert e ∈ ({M.vert d} : Set V)) =
      {d, M.rot d, M.rot (M.rot d), M.rot (M.rot (M.rot d))} := by
    ext e
    simp [CurveMapSanity.vert_eq_iff]
  rw [pointMeasure_eq_sum, ← Finset.sum_filter, hs, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_pair (h1 _).symm]
  · ring
  · simp [(h1 _).symm, (h2 _).symm]
  · simp [(h1 _).symm, (h2 _).symm, h3.symm]

/-- Value. The upper half disc has one of the four corners at each crossing. -/
theorem pointMeasure_halfDisc (v : Fin 2) : sphere.pointMeasure {v} halfDisc = 1 / 4 := by
  have h : ∀ d, sphere.vert d = d.1 := fun _ => rfl
  rw [pointMeasure_eq_sum]
  fin_cases v <;> simp [h, halfDisc, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- Value. The upper half disc is a bigon, and its index is `1`. -/
theorem maslovIndex_halfDisc : sphere.maslovIndex {1} {0} halfDisc = 1 := by
  rw [maslovIndex, eulerMeasure_halfDisc, pointMeasure_halfDisc, pointMeasure_halfDisc]
  norm_num

/-- Value. On a surface of genus two, with two crossings in the generator, the whole surface has
index `2`. -/
theorem maslovIndex_lShape : lShape.maslovIndex {1, 2} {1, 2} 1 = 2 := by
  have h : ∀ d, lShape.vert d = d.1 := fun _ => rfl
  rw [maslovIndex, eulerMeasure_one, pointMeasure_eq_sum]
  simp only [h, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp
  norm_num

end Published2.CurveMap.DomainSanity
