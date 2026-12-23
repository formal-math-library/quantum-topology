/-
Tests for the Moore spaces of cyclic groups.
-/
import Canon.Lemmas.Links3.CyclicMoore.Homology
import Canon.Lemmas.Links3.CyclicMoore.ProjectivePlane
import Canon.Lemmas.Links3.CyclicMoore.Sphere
import Canon.Published3.StableHomotopy.CyclicMooreSpace
import Canon.Topology.MooreSpace.Sanity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for `Published3.mooreSetoid` and `Published3.cyclicMooreSpace`

* The relation: a point of the unit circle is equivalent to `m` points, a point inside the disc to
  itself alone; `1` and `-1` are equivalent exactly when `m` is even.
* The space is a Moore space `M(ℤ / m, 1)` for `m ≥ 1`, and the sphere `M(ℤ, 2)` for `m = 0`.
  For `m = 2` it is the projective plane.  It is contractible for `m = 1` alone, and different
  numbers give spaces that are not homeomorphic.
* The base point is the class of the `m`-th roots of unity.
-/

namespace Published3

open Metric Topology

/-- The points `1` and `-1` of the boundary are glued exactly when `m` is even. -/
theorem mooreSetoid_one_neg_one_iff (m : ℕ) :
    mooreSetoid m ⟨1, by simp⟩ ⟨-1, by simp⟩ ↔ Even m := by
  refine Iff.trans (?_ : _ ↔ (1 : ℂ) ^ m = (-1) ^ m) ?_
  · constructor
    · rintro (h | ⟨-, -, h⟩)
      · have := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ).re) h
        norm_num at this
      · exact h
    · exact fun h => Or.inr ⟨norm_one, (norm_neg _).trans norm_one, h⟩
  · rw [one_pow, eq_comm, neg_one_pow_eq_one_iff_even (by norm_num)]

/-- The opposite points `1 / 2` and `-1 / 2` inside the disc are never glued. -/
theorem not_mooreSetoid_half (m : ℕ) :
    ¬ mooreSetoid m ⟨1 / 2, by norm_num⟩ ⟨-1 / 2, by norm_num⟩ := by
  rintro (h | ⟨h, -, -⟩)
  · have := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ).re) h
    norm_num at this
  · norm_num at h

/-- **The boundary runs `m` times around the circle**: a point of the unit circle is equivalent to
exactly `m` points of the disc. -/
theorem card_mooreSetoid (m : ℕ) [NeZero m] {u : closedBall (0 : ℂ) 1} (hu : ‖(u : ℂ)‖ = 1) :
    Nat.card {v // mooreSetoid m u v} = m := by
  have hu0 : (u : ℂ) ≠ 0 := norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)
  have hζ : ∀ ζ : rootsOfUnity m ℂ, ‖((ζ : ℂˣ) : ℂ) * u‖ = 1 := fun ζ => by
    rw [norm_mul, hu, mul_one]
    exact Complex.norm_eq_one_of_mem_rootsOfUnity ζ.2
  have hp : ∀ ζ : rootsOfUnity m ℂ, ((ζ : ℂˣ) : ℂ) ^ m = 1 := fun ζ =>
    (mem_rootsOfUnity' m _).1 ζ.2
  refine (Nat.card_congr (Equiv.ofBijective (fun ζ : rootsOfUnity m ℂ =>
    (⟨⟨((ζ : ℂˣ) : ℂ) * u, mem_closedBall_zero_iff.2 (hζ ζ).le⟩, Or.inr ⟨hu, hζ ζ, by
      rw [mul_pow, hp, one_mul]⟩⟩ : {v // mooreSetoid m u v})) ⟨fun ζ ξ h => ?_, ?_⟩)).symm.trans
    (Complex.card_rootsOfUnity m)
  · have h' := congrArg (fun v : {v // mooreSetoid m u v} => (v.1 : ℂ)) h
    exact Subtype.ext (Units.ext (mul_right_cancel₀ hu0 h'))
  · rintro ⟨v, hv⟩
    have hv' : ‖(v : ℂ)‖ = 1 ∧ (u : ℂ) ^ m = (v : ℂ) ^ m := by
      rcases hv with rfl | ⟨-, hv, h⟩
      exacts [⟨hu, rfl⟩, ⟨hv, h⟩]
    have hz : ((v : ℂ) / u) ^ m = 1 := by rw [div_pow, ← hv'.2, div_self (pow_ne_zero m hu0)]
    refine ⟨rootsOfUnity.mkOfPowEq _ hz, Subtype.ext (Subtype.ext ?_)⟩
    exact div_mul_cancel₀ _ hu0

/-- **The Moore space of a finite cyclic group.**  For `m ≥ 1` the space is a Moore space
`M(ℤ / m, 1)`. -/
theorem isMooreSpace_cyclicMooreSpace (m : ℕ) [NeZero m] :
    IsMooreSpace (ZMod m) 1 (cyclicMooreSpace m).right :=
  CyclicMoore.isMooreSpace m

/-- For `m = 0` the space is the sphere, a Moore space `M(ℤ, 2)`. -/
theorem isMooreSpace_cyclicMooreSpace_zero : IsMooreSpace ℤ 2 (cyclicMooreSpace 0).right :=
  (isMooreSpace_onePoint 2).of_homeomorph CyclicMoore.homeomorphSphere.symm

/-- The Moore space of the group of order two is the projective plane. -/
theorem isProjectivePlane_cyclicMooreSpace_two :
    Surface.IsProjectivePlane (cyclicMooreSpace 2).right :=
  CyclicMoore.isProjectivePlane

/-- The space is contractible for the trivial group alone. -/
theorem contractibleSpace_cyclicMooreSpace_iff (m : ℕ) :
    ContractibleSpace (cyclicMooreSpace m).right ↔ m = 1 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨-, -, -, ⟨e⟩, -, -⟩ := isMooreSpace_cyclicMooreSpace_zero
      have := TopCat.subsingleton_reducedSingularHomology_of_contractibleSpace ℤ
        (cyclicMooreSpace 0).right 2
      exact absurd (e.symm.toEquiv.subsingleton) (not_subsingleton ℤ)
    · have : NeZero m := ⟨hm.ne'⟩
      obtain ⟨-, -, -, ⟨e⟩, -, -⟩ := isMooreSpace_cyclicMooreSpace m
      have := TopCat.subsingleton_reducedSingularHomology_of_contractibleSpace ℤ
        (cyclicMooreSpace m).right 1
      exact ZMod.subsingleton_iff.1 e.symm.toEquiv.subsingleton
  · rintro rfl
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    let e : closedBall (0 : ℂ) 1 ≃ₜ CyclicMoore.Space 1 :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (CyclicMoore.proj 1)
        ⟨fun u v h => ((CyclicMoore.proj_eq_iff 1).1 h).elim id fun h => Subtype.ext (by
          simpa using h.2.2), CyclicMoore.proj_surjective 1⟩) (CyclicMoore.proj 1).continuous
    exact e.symm.contractibleSpace

/-- Different numbers give spaces that are not homeomorphic. -/
theorem nonempty_homeomorph_cyclicMooreSpace_iff (m n : ℕ) :
    Nonempty ((cyclicMooreSpace m).right ≃ₜ (cyclicMooreSpace n).right) ↔ m = n := by
  have key : ∀ (m : ℕ) [NeZero m], ¬ Nonempty ((cyclicMooreSpace m).right ≃ₜ
      (cyclicMooreSpace 0).right) := fun m _ ⟨e⟩ =>
    not_subsingleton ℤ (isMooreSpace_cyclicMooreSpace_zero.subsingleton_of_ne
      ((isMooreSpace_cyclicMooreSpace m).of_homeomorph e) (by decide))
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨Homeomorph.refl _⟩⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm <;> rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · have : NeZero n := ⟨hn.ne'⟩
    exact absurd ⟨e.symm⟩ (key n)
  · have : NeZero m := ⟨hm.ne'⟩
    exact absurd ⟨e⟩ (key m)
  · have : NeZero m := ⟨hm.ne'⟩
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨f⟩ := ((isMooreSpace_cyclicMooreSpace m).of_homeomorph e).nonempty_addEquiv
      (isMooreSpace_cyclicMooreSpace n)
    simpa using Nat.card_congr f.toEquiv

/-- The base point is the class of the `m`-th roots of unity. -/
theorem pt_cyclicMooreSpace_eq_iff (m : ℕ) (u : closedBall (0 : ℂ) 1) :
    (cyclicMooreSpace m).pt = Quotient.mk (mooreSetoid m) u ↔ ‖(u : ℂ)‖ = 1 ∧ (u : ℂ) ^ m = 1 := by
  refine (CyclicMoore.proj_eq_iff m (u := ⟨1, by simp⟩) (v := u)).trans ⟨?_, ?_⟩
  · rintro (rfl | ⟨-, h, h'⟩)
    · simp
    · exact ⟨h, h'.symm.trans (one_pow m)⟩
  · exact fun h => Or.inr ⟨norm_one, h.1, (one_pow m).trans h.2.symm⟩

end Published3
