/-
Tests of splittings along a partition of the components and of split unions of sublinks.
-/
import Canon.StandardForms.SplitAlong
import Canon.Knot.SplitUnionOfKnots.Sanity
import Canon.Knot.Basic.Sanity

/-!
# Tests for splittings along a partition

One class imposes nothing; unlinks are split into their components; two classes give back the
split union of two links and a splitting into two or more classes gives a split link; components
of different classes have linking number zero, so the Hopf link is split into no two classes.
The split union of the sublinks is the split union of the knots for injective maps and the link
itself for constant ones.
-/

namespace StandardForms

open scoped Manifold
open Metric Knot

namespace SplitAlongSanity

variable {n : ℕ} {ι : Type*}

/-- The property depends only on the isotopy class. -/
theorem isSplitAlong_congr {L K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {c : Fin n → ι}
    (h : L.IsotopicB K) : IsSplitAlong L c ↔ IsSplitAlong K c := by
  constructor
  · rintro ⟨L', p, r, hiso, hd, hb⟩
    exact ⟨L', p, r, h.symm.trans hiso, hd, hb⟩
  · rintro ⟨L', p, r, hiso, hd, hb⟩
    exact ⟨L', p, r, h.trans hiso, hd, hb⟩

/-- Composing with an injective map keeps the classes and the property. -/
theorem isSplitAlong_comp {κ : Type*} [Nonempty ι] {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {c : Fin n → ι} (g : ι → κ) (hg : Function.Injective g) (h : IsSplitAlong L c) :
    IsSplitAlong L (g ∘ c) := by
  obtain ⟨L', p, r, hiso, hd, hb⟩ := h
  refine ⟨L', p ∘ Function.invFun g, r ∘ Function.invFun g, hiso, ?_, fun i t => ?_⟩
  · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ hab
    simp only [Function.comp_apply, Function.leftInverse_invFun hg _]
    exact hd ⟨i, rfl⟩ ⟨j, rfl⟩ (fun h => hab (congrArg g h))
  · simp only [Function.comp_apply, Function.leftInverse_invFun hg _]
    exact hb i t

/-- A single class imposes nothing: a link lies in a ball. -/
theorem isSplitAlong_const (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (a : ι) :
    IsSplitAlong L (fun _ => a) := by
  obtain ⟨R, hR⟩ := (Link.Sanity.isCompact_carrier L).isBounded.subset_closedBall 0
  refine ⟨L, fun _ => 0, fun _ => R, Link.IsotopicB.refl _, ?_, fun i t => hR ?_⟩
  · intro x hx y hy h
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, rfl⟩ := hy
    exact (h rfl).elim
  · exact Set.mem_iUnion.2 ⟨i, t, rfl⟩

/-- Example: the trivial link is split into its components. -/
theorem isSplitAlong_unlink (n : ℕ) : IsSplitAlong (unlink n) (id : Fin n → Fin n) := by
  refine ⟨unlink n, fun i => !₂[3 * ((i : ℕ) : ℝ), 0, 0], fun _ => 1, Link.IsotopicB.refl _,
    fun i _ j _ hij => closedBall_disjoint_closedBall (lt_dist_of_sq_lt ?_), fun i t => ?_⟩
  · have hne : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by
      have := Fin.val_ne_of_ne hij
      omega
    have h1 : (1 : ℝ) ≤ (((i : ℕ) : ℝ) - (j : ℕ)) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs hne)
    simp
    nlinarith
  · rw [mem_closedBall]
    refine dist_le_of_sq_le zero_le_one ?_
    rw [unlink_apply]
    simp

/-- Two classes give back the split union of two links. -/
theorem isSplitUnion_iff {m k : ℕ} (L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + k)) (hm : 0 < m) (hk : 0 < k) :
    L₁.IsSplitUnion L₂ L ↔
      IsSplitAlong L (Fin.addCases (fun _ => false) (fun _ => true)) ∧
        (L.sublink (Fin.castAddEmb k)).IsotopicB L₁ ∧
        (L.sublink (Fin.natAddEmb m)).IsotopicB L₂ := by
  constructor
  · intro h
    obtain ⟨L', p₁, p₂, r₁, r₂, hiso, hd, ⟨ha, h₁⟩, hb, h₂⟩ := h
    refine ⟨⟨L', fun b => if b then p₂ else p₁, fun b => if b then r₂ else r₁, hiso, ?_, ?_⟩,
      (hiso.sublink _).trans ha, (hiso.sublink _).trans hb⟩
    · rintro (_ | _) - (_ | _) - hab
      · exact absurd rfl hab
      · exact hd
      · exact hd.symm
      · exact absurd rfl hab
    · intro i t
      induction i using Fin.addCases with
      | left a => simpa using h₁ a t
      | right b => simpa using h₂ b t
  · rintro ⟨⟨L', p, r, hiso, hd, hb⟩, ha, hb'⟩
    refine ⟨L', p false, p true, r false, r true, hiso,
      hd ⟨Fin.castAdd k ⟨0, hm⟩, Fin.addCases_left _⟩ ⟨Fin.natAdd m ⟨0, hk⟩, Fin.addCases_right _⟩
        Bool.false_ne_true,
      ⟨(hiso.symm.sublink _).trans ha, fun i t => ?_⟩, (hiso.symm.sublink _).trans hb',
      fun j t => ?_⟩
    · simpa using hb (Fin.castAdd k i) t
    · simpa using hb (Fin.natAdd m j) t

/-- Example: the Hopf link with a distant circle is split into the Hopf link and the circle. -/
theorem isSplitAlong_hopfWithCircle :
    IsSplitAlong hopfWithCircle
      (Fin.addCases (fun _ => false) (fun _ => true) : Fin (2 + 1) → Bool) :=
  ((isSplitUnion_iff hopfLink unknot hopfWithCircle two_pos one_pos).1
    SplitUnionSanity.isSplitUnion_hopfWithCircle).1

/-- Components of different classes have linking number zero. -/
theorem linkingNumber_eq_zero {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {c : Fin n → ι}
    (h : IsSplitAlong L c) {i j : Fin n} (hij : c i ≠ c j) : L.linkingNumber i j = 0 := by
  obtain ⟨L', p, r, hiso, hd, hb⟩ := h
  have hne : i ≠ j := fun e => hij (congrArg c e)
  let f : Fin (1 + 1) ↪ Fin n := ⟨![i, j], by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hne, hne.symm]⟩
  rw [hiso.linkingNumber_eq]
  have hs := SplitUnionSanity.linkingNumber_eq_zero_of_isSplitUnion
    (SplitUnionSanity.isSplitUnion_sublink (L'.sublink f) (p (c i)) (p (c j)) (r (c i)) (r (c j))
      (hd ⟨i, rfl⟩ ⟨j, rfl⟩ hij)
      (fun a t => by fin_cases a; exact hb i t)
      (fun a t => by fin_cases a; exact hb j t)) 0 0
  rw [Link.linkingNumber_sublink] at hs
  exact hs

/-- Non-example: the Hopf link is not split into two classes. -/
theorem not_isSplitAlong_hopfLink (c : Fin 2 → ι) (hc : c 0 ≠ c 1) :
    ¬IsSplitAlong hopfLink c := fun h => by
  have h0 := linkingNumber_eq_zero h hc
  rw [Link.linkingNumber_hopfLink (i := 0) (j := 1) (by decide)] at h0
  exact absurd h0 (by norm_num)

/-- Non-example: the Hopf link is not split into its two circles. -/
theorem not_isSplitAlong_hopfLink_id : ¬IsSplitAlong hopfLink (id : Fin 2 → Fin 2) :=
  not_isSplitAlong_hopfLink id (by decide)

/-- Example: the trivial link with two components forms a single class. -/
theorem isSplitAlong_unlink_const : IsSplitAlong (unlink 2) (fun _ => (0 : Fin 2)) :=
  isSplitAlong_const _ _

/-- A splitting into two or more classes gives a split link. -/
theorem isSplitLink_of_isSplitAlong {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {c : Fin n → ι}
    (h : IsSplitAlong L c) {i j : Fin n} (hij : c i ≠ c j) : L.IsSplitLink := by
  obtain ⟨L', p, r, hiso, hd, hb⟩ := h
  have hr : ∀ k, 0 ≤ r (c k) := fun k => dist_nonneg.trans (hb k 0)
  classical
  have hgap : ∀ k, c k ≠ c i → r (c i) + r (c k) < dist (p (c i)) (p (c k)) := fun k hk =>
    (disjoint_closedBall_closedBall_iff (hr i) (hr k)).1 (hd ⟨i, rfl⟩ ⟨k, rfl⟩ (Ne.symm hk))
  set S := Finset.univ.filter fun k => c k ≠ c i with hS
  have hSne : S.Nonempty := ⟨j, by simpa [hS] using Ne.symm hij⟩
  obtain ⟨k₀, hk₀, hmin⟩ :=
    S.exists_min_image (fun k => dist (p (c i)) (p (c k)) - r (c k)) hSne
  have hpos : r (c i) < dist (p (c i)) (p (c k₀)) - r (c k₀) := by
    have := hgap k₀ (by simpa [hS] using hk₀)
    linarith
  obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_between hpos
  refine ⟨L', p (c i), ρ, {k | c k = c i}, hiso, ⟨i, rfl⟩, ⟨j, Ne.symm hij⟩, fun k hk t => ?_,
    fun k hk t => ?_⟩
  · have hm := hb k t
    rw [show c k = c i from hk] at hm
    exact lt_of_le_of_lt hm hρ₁
  · have hm : dist (L' k t) (p (c k)) ≤ r (c k) := hb k t
    have hk' := hmin k (by simpa [hS] using hk)
    have := dist_triangle (p (c i)) (L' k t) (p (c k))
    rw [dist_comm (p (c i)) (L' k t)] at this
    linarith

/-- For weights that are all different the notion is the split union of the components. -/
theorem isSplitUnionOfSublinks_iff_of_injective
    (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (c : Fin n → ι)
    (hc : Function.Injective c) :
    IsSplitUnionOfSublinks K c K' ↔ K'.IsSplitUnionOfKnots (fun i => K.component i) := by
  have hfib : ∀ i, c ⁻¹' {c i} = {i} := fun i => by
    ext x
    exact hc.eq_iff
  constructor
  · rintro ⟨L', hK', ⟨L'', p, r, hiso, hd, hb⟩, hsub⟩
    refine ⟨L'', p ∘ c, r ∘ c, hK'.trans hiso.toSphere, fun i j hij => hd ⟨i, rfl⟩ ⟨j, rfl⟩
      (fun e => hij (hc e)), fun i => ⟨?_, hb i⟩⟩
    exact (hiso.component i).toSphere.symm.trans
      (hsub 1 ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩ (c i)
        (by rw [hfib]; exact Set.range_const))
  · rintro ⟨L', p, r, hK', hd, hb⟩
    refine ⟨L', hK', ⟨L', Function.extend c p 0, Function.extend c r 0, Link.IsotopicB.refl _,
      ?_, fun i t => ?_⟩, fun m f a hf => ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      rw [hc.extend_apply, hc.extend_apply, hc.extend_apply, hc.extend_apply]
      exact hd fun e => hij (congrArg c e)
    · rw [hc.extend_apply, hc.extend_apply]
      exact (hb i).2 t
    · have hall : ∀ x y, f x = f y := fun x y => hc <| by
        have hx : f x ∈ c ⁻¹' {a} := hf ▸ Set.mem_range_self x
        have hy : f y ∈ c ⁻¹' {a} := hf ▸ Set.mem_range_self y
        exact Eq.trans hx (Eq.symm hy)
      rcases m with _ | _ | m
      · exact Link.isotopic_of_zero _ _
      · have e : f = ⟨fun _ => f 0, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩ := by
          ext x
          obtain rfl : x = 0 := Subsingleton.elim (α := Fin 1) x 0
          rfl
        rw [e]
        exact (hb (f 0)).1
      · exact absurd (f.injective (hall 0 1)) (by simp)

/-- For equal weights the split union of the sublinks is the link itself. -/
theorem isSplitUnionOfSublinks_const
    (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (a : ι) :
    IsSplitUnionOfSublinks K (fun _ => a) K' ↔ K'.IsotopicB K := by
  constructor
  · rintro ⟨L', hK', -, hsub⟩
    exact hK'.trans (hsub n (Function.Embedding.refl _) a
      (by ext x; simp))
  · intro h
    obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
    refine ⟨k, h.trans hk, isSplitAlong_const k a, fun m f b hf => ?_⟩
    exact hk.symm.sublink f

/-- Non-example: the trivial link is no split union of the whole Hopf link. -/
theorem not_isSplitUnionOfSublinks_unlink :
    ¬IsSplitUnionOfSublinks hopfLink.toSphere (fun _ => (0 : Fin 2)) (unlink 2).toSphere := fun h =>
  SplitUnionOfKnotsSanity.not_isSplitUnionOfKnots_hopfLink _
    ((SplitUnionOfKnotsSanity.isSplitUnionOfKnots_congr (fun _ => Link.IsotopicB.refl _)
      ((isSplitUnionOfSublinks_const _ _ _).1 h)).1
        (SplitUnionOfKnotsSanity.isSplitUnionOfKnots_unlink 2))

/-- Example: the Hopf link with a distant circle is the split union of its two sublinks. -/
theorem isSplitUnionOfSublinks_hopfWithCircle :
    IsSplitUnionOfSublinks hopfWithCircle.toSphere
      (Fin.addCases (fun _ => false) (fun _ => true) : Fin (2 + 1) → Bool)
      hopfWithCircle.toSphere :=
  ⟨hopfWithCircle, Link.IsotopicB.refl _, isSplitAlong_hopfWithCircle,
    fun _ _ _ _ => Link.IsotopicB.refl _⟩

/-- Example: the split union of the two circles of the Hopf link exists, and it is not the Hopf
link: the link whose sublinks are placed apart need not be split itself. -/
theorem exists_isSplitUnionOfSublinks_hopfLink :
    ∃ K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      IsSplitUnionOfSublinks hopfLink.toSphere (id : Fin 2 → Fin 2) K' ∧
        ¬K'.IsotopicB hopfLink.toSphere := by
  obtain ⟨K', hK'⟩ := SplitUnionOfKnotsSanity.exists_isSplitUnionOfKnots
    fun i => hopfLink.toSphere.component i
  refine ⟨K', (isSplitUnionOfSublinks_iff_of_injective _ _ id Function.injective_id).2 hK',
    fun hiso => ?_⟩
  exact SplitUnionOfKnotsSanity.not_isSplitUnionOfKnots_hopfLink _
    ((SplitUnionOfKnotsSanity.isSplitUnionOfKnots_congr (fun _ => Link.IsotopicB.refl _) hiso).1
      hK')

/-- Non-example: the Hopf link is no split union of its two components. -/
theorem not_isSplitUnionOfSublinks_hopfLink
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) :
    ¬IsSplitUnionOfSublinks K (id : Fin 2 → Fin 2) hopfLink.toSphere := fun h =>
  SplitUnionOfKnotsSanity.not_isSplitUnionOfKnots_hopfLink _
    ((isSplitUnionOfSublinks_iff_of_injective K _ id Function.injective_id).1 h)

/-- Non-example: the Hopf link with a distant circle is no split union of all three components. -/
theorem not_isSplitUnionOfSublinks_hopfWithCircle
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3) :
    ¬IsSplitUnionOfSublinks K (id : Fin 3 → Fin 3) hopfWithCircle.toSphere := by
  rintro ⟨L', hiso, hs, -⟩
  have h := linkingNumber_eq_zero ((isSplitAlong_congr (Link.isotopic_toSphere_iff.1 hiso)).2 hs)
    (i := Fin.castLEEmb (by norm_num : 2 ≤ 3) 0) (j := Fin.castLEEmb (by norm_num : 2 ≤ 3) 1)
    (by decide)
  rw [← Link.linkingNumber_sublink, hopfWithCircle_sublink,
    Link.linkingNumber_hopfLink (i := 0) (j := 1) (by decide)] at h
  exact absurd h (by norm_num)

end SplitAlongSanity

end StandardForms
