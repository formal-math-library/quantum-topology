/-
Tests of the mirrors of right-angled reflection groups, of the walls and of the chamber group.
-/
import Canon.Lemmas.Hyperbolic.Reflection.HalfPairs
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Canon.Published3.Hyperbolic.MirrorFamily
import Canon.Published3.Hyperbolic.PlaneNormal.Sanity
import Canon.Published3.Hyperbolic.RightAngledFamily.Sanity
import Mathlib.NumberTheory.Real.Irrational

namespace Published3.Hyperbolic.MirrorFamilySanity

open Complex ComplexConjugate OrientedPlane PlaneNormalSanity
open _root_.Hyperbolic (Wall)

noncomputable section

/-! ### One mirror, or two that cross -/

/-- A single plane is the mirror of a group of order two. -/
theorem isMirrorFamily_singleton {u : OrientedPlane} {o : _root_.Hyperbolic.UpperHalfSpace}
    (h : 0 < u.side o) : IsMirrorFamily {u} o where
  side_pos := by rintro _ rfl; exact h
  finite _ _ := (Set.finite_singleton u).subset fun _ hv => hv.1
  reflect_mem := by rintro _ rfl _ rfl; exact .inr (by rw [reflect_self, reverse_reverse]; rfl)
  orthogonal_or_disjoint := by rintro _ rfl _ rfl h; exact absurd rfl h

/-- Two orthogonal planes are the mirrors of a group of order four. -/
theorem isMirrorFamily_orthogonal :
    IsMirrorFamily {⟨0, 1, 0, by simp⟩, ⟨0, I, 0, by simp⟩} (.mk (1 + I) 1 one_pos) where
  side_pos := by rintro _ (rfl | rfl) <;> simp [side]
  finite _ _ := (Set.toFinite _).subset fun _ hv => hv.1
  reflect_mem := by
    rintro _ (rfl | rfl) _ (rfl | rfl)
    · exact .inr (by rw [reflect_self, reverse_reverse]; exact .inl rfl)
    · exact .inl (.inr (by simp [reflect, lorentzProduct]))
    · exact .inl (.inl (by simp [reflect, lorentzProduct]))
    · exact .inr (by rw [reflect_self, reverse_reverse]; exact .inr rfl)
  orthogonal_or_disjoint := by
    rintro _ (rfl | rfl) _ (rfl | rfl) h
    exacts [absurd rfl h, .inl (by simp [lorentzProduct]), .inl (by simp [lorentzProduct]),
      absurd rfl h]

/-- The single mirror is a wall. -/
theorem isWall_singleton (u : OrientedPlane) : IsWall {u} u := by
  obtain ⟨p, hp, -⟩ := Wall.exists_value_eq_zero ⟨u.a, u.b, u.d, u.normSq_sub_mul⟩ (.mk 0 1 one_pos)
  exact ⟨rfl, p, by rw [side_eq, hp, zero_div], fun v hv hvu => absurd hv hvu⟩

/-! ### Parallel mirrors -/

/-- The sign of the positive side of the `k`-th parallel mirror. -/
def sign (k : ℤ) : ℝ := if k ≤ 0 then 1 else -1

/-- The signs are `1` and `-1`. -/
theorem sign_mul_self (k : ℤ) : sign k * sign k = 1 := by
  rw [sign]
  split_ifs <;> norm_num

/-- The vertical plane over the line `Re z = k`, oriented towards the points with `Re z = 1 / 2`. -/
def parallel (k : ℤ) : OrientedPlane where
  a := 0
  b := sign k
  d := -2 * k * sign k
  normSq_sub_mul := by rw [normSq_ofReal, sign_mul_self, zero_mul, sub_zero]

/-- The side function of a parallel mirror. -/
theorem side_parallel (k : ℤ) (p : _root_.Hyperbolic.UpperHalfSpace) :
    (parallel k).side p = sign k * (p.z.re - k) / p.t := by
  have hp := p.t_pos.ne'
  simp only [side, parallel, conj_ofReal, re_ofReal_mul]
  field_simp
  ring

/-- The points of a parallel mirror. -/
theorem re_eq_of_side_parallel {k : ℤ} {p : _root_.Hyperbolic.UpperHalfSpace}
    (h : (parallel k).side p = 0) : p.z.re = k := by
  rwa [side_parallel, div_eq_zero_iff, or_iff_left p.t_pos.ne', mul_eq_zero,
    or_iff_right fun h => by simpa [h] using sign_mul_self k, sub_eq_zero] at h

/-- The planes `Re z = k` for the integers `k` are the mirrors of an infinite dihedral group. -/
theorem isMirrorFamily_parallel : IsMirrorFamily (Set.range parallel) (.mk (1 / 2) 1 one_pos) where
  side_pos := by
    rintro _ ⟨k, rfl⟩
    rw [side_parallel, sign]
    split_ifs with hk
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      norm_num
      linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast not_le.1 hk
      norm_num
      linarith
  finite p r := by
    obtain ⟨N, hN⟩ := exists_nat_ge (|p.z.re| + p.t * (Real.exp r - 1))
    refine ((Set.finite_Icc (-N : ℤ) N).image parallel).subset ?_
    rintro _ ⟨⟨k, rfl⟩, q, hq, hk⟩
    refine ⟨k, ?_, rfl⟩
    replace hk := re_eq_of_side_parallel hk
    have h₁ : |q.z.re - p.z.re| ≤ p.t * (Real.exp r - 1) := calc
      |q.z.re - p.z.re| = |(q.z - p.z).re| := by rw [sub_re]
      _ ≤ dist q.z p.z := (abs_re_le_norm _).trans (dist_eq _ _).ge
      _ ≤ dist q.coords p.coords := le_max_left _ _
      _ ≤ p.t * (Real.exp (dist q p) - 1) := _root_.Hyperbolic.UpperHalfSpace.dist_coords_le q p
      _ ≤ p.t * (Real.exp r - 1) := by gcongr; exacts [p.t_pos.le, hq]
    have h₂ := abs_sub_abs_le_abs_sub q.z.re p.z.re
    have h₃ : |(k : ℝ)| ≤ N := by rw [← hk]; linarith
    exact ⟨by exact_mod_cast (abs_le.1 h₃).1, by exact_mod_cast (abs_le.1 h₃).2⟩
  reflect_mem := by
    rintro _ ⟨k, rfl⟩ _ ⟨m, rfl⟩
    have h₁ : (parallel k).lorentzProduct (parallel m) = sign k * sign m := by
      simp [lorentzProduct, parallel]
    have h₂ := sign_mul_self k
    have h₃ : (parallel k).reflect (parallel m) = ⟨0, (-sign m : ℝ), 2 * (2 * k - m) * sign m, by
        simpa using sign_mul_self m⟩ := by
      refine OrientedPlane.ext ?_ (Complex.ext ?_ ?_) ?_ <;>
        simp only [reflect, h₁] <;> simp [parallel]
      · linear_combination -2 * sign m * h₂
      · linear_combination 4 * k * sign m * h₂
    rw [h₃]
    have h₄ : sign (2 * k - m) = -sign m ∨ sign (2 * k - m) = sign m := by
      rw [sign, sign]
      split_ifs <;> simp
    refine h₄.imp (fun h => ⟨2 * k - m, ?_⟩) fun h => ⟨2 * k - m, ?_⟩ <;>
      refine OrientedPlane.ext ?_ (Complex.ext ?_ ?_) ?_ <;> simp [reverse, h, parallel]
  orthogonal_or_disjoint := by
    rintro _ ⟨k, rfl⟩ _ ⟨m, rfl⟩ hkm
    exact Or.inr fun p hp hp' => hkm (congrArg parallel (by
      exact_mod_cast (re_eq_of_side_parallel hp).symm.trans (re_eq_of_side_parallel hp')))

/-! ### Walls -/

/-- The walls of the chamber between two neighbouring parallel mirrors are these two mirrors. -/
theorem isWall_parallel (u : OrientedPlane) :
    IsWall (Set.range parallel) u ↔ u = parallel 0 ∨ u = parallel 1 := by
  have hinj : Function.Injective parallel := fun k m h => by
    have h₁ : (parallel m).side (.mk k 1 one_pos) = 0 := by rw [← h, side_parallel]; simp
    simpa using re_eq_of_side_parallel h₁
  constructor
  · rintro ⟨⟨k, rfl⟩, p, hp, h⟩
    have hk := re_eq_of_side_parallel hp
    by_contra! hne
    have h₀ := h _ ⟨0, rfl⟩ hne.1.symm
    have h₁ := h _ ⟨1, rfl⟩ hne.2.symm
    rw [side_parallel, hk, div_pos_iff_of_pos_right p.t_pos] at h₀ h₁
    norm_num [sign] at h₀ h₁
    have h₁ : k < 1 := by exact_mod_cast h₁
    omega
  · have h : ∀ k : ℤ, k = 0 ∨ k = 1 → IsWall (Set.range parallel) (parallel k) := by
      refine fun k hk => ⟨⟨k, rfl⟩, .mk k 1 one_pos, by simp [side_parallel], ?_⟩
      rintro _ ⟨m, rfl⟩ hm
      have hm : m ≠ k := fun h => hm (congrArg parallel h)
      rw [side_parallel, div_pos_iff_of_pos_right (_root_.Hyperbolic.UpperHalfSpace.t_pos _), sign]
      split_ifs with h₀
      · have : (m : ℝ) < k := by exact_mod_cast (by omega : m < k)
        simpa using this
      · have : (k : ℝ) < m := by exact_mod_cast (by omega : k < m)
        simpa using this
    rintro (rfl | rfl)
    exacts [h 0 (.inl rfl), h 1 (.inr rfl)]

/-- Each of two parallel planes is a wall of the chamber between them. -/
theorem isWall_pair : IsWall {⟨0, 1, 0, by simp⟩, ⟨0, -1, 2, by simp⟩} ⟨0, 1, 0, by simp⟩ := by
  refine ⟨by simp, .mk 0 1 one_pos, by simp [side], ?_⟩
  rintro _ (rfl | rfl) h
  exacts [absurd rfl h, by simp [side]]

/-- A plane that contains only an edge of the chamber is not a wall. -/
theorem not_isWall_edge : ¬ IsWall
    {⟨0, 1, 0, by simp⟩, ⟨0, I, 0, by simp⟩, ⟨0, ⟨3 / 5, 4 / 5⟩, 0, by norm_num [normSq_apply]⟩}
    ⟨0, ⟨3 / 5, 4 / 5⟩, 0, by norm_num [normSq_apply]⟩ := by
  rintro ⟨-, p, hp, h⟩
  have h₁ := h ⟨0, 1, 0, by simp⟩ (by simp) (by norm_num [Complex.ext_iff])
  have h₂ := h ⟨0, I, 0, by simp⟩ (by simp) (by norm_num [Complex.ext_iff])
  simp [side, p.t_pos, p.t_pos.ne'] at hp h₁ h₂
  linarith

variable {H : Set OrientedPlane} {o : _root_.Hyperbolic.UpperHalfSpace}

/-- Two mirrors that do not meet keep a common point between them, or one of them separates the
other one from it. -/
theorem lorentzProduct_of_disjoint {u v : OrientedPlane} (h : ∀ p, u.side p = 0 → v.side p ≠ 0) :
    u.lorentzProduct v ≤ -1 ∨ 1 ≤ u.lorentzProduct v := by
  by_contra! hlt
  obtain ⟨p, hp, hp'⟩ := Wall.exists_value_eq_zero_pair
    (u := ⟨u.a, u.b, u.d, u.normSq_sub_mul⟩) (v := ⟨v.a, v.b, v.d, v.normSq_sub_mul⟩)
    (abs_lt.2 hlt)
  exact h p (by rw [side_eq, hp, zero_div]) (by rw [side_eq, hp', zero_div])

/-- The Lorentzian product changes its sign with the orientation of a plane. -/
theorem lorentzProduct_reverse (u v : OrientedPlane) :
    u.reverse.lorentzProduct v = -u.lorentzProduct v := by
  simp [lorentzProduct, reverse]
  ring

/-- For two disjoint planes the sum or the difference of the two side functions has a constant
sign. -/
theorem side_add_pos {u v : OrientedPlane} (h : u.lorentzProduct v ≤ -1)
    {p : _root_.Hyperbolic.UpperHalfSpace} (hp : 0 < u.side p + v.side p)
    (q : _root_.Hyperbolic.UpperHalfSpace) : 0 < u.side q + v.side q := by
  rw [side_eq, side_eq] at hp ⊢
  linarith [Wall.value_add_pos (u := ⟨u.a, u.b, u.d, u.normSq_sub_mul⟩)
    (v := ⟨v.a, v.b, v.d, v.normSq_sub_mul⟩) q h (o := p) (by linarith)]

/-- A mirror is a wall exactly when no other mirror separates it from the point. -/
theorem isWall_iff (h : IsMirrorFamily H o) {u : OrientedPlane} :
    IsWall H u ↔ u ∈ H ∧ ∀ v ∈ H, v ≠ u → ∃ p, u.side p = 0 ∧ 0 < v.side p := by
  refine ⟨fun ⟨hu, p, hp, hp'⟩ => ⟨hu, fun v hv hvu => ⟨p, hp, hp' v hv hvu⟩⟩, ?_⟩
  rintro ⟨hu, hw⟩
  obtain ⟨q, hq, k, hk, hval⟩ := Wall.exists_value_eq_zero ⟨u.a, u.b, u.d, u.normSq_sub_mul⟩ o
  have hq : u.side q = 0 := by rw [side_eq, hq, zero_div]
  refine ⟨hu, q, hq, fun v hv hvu => ?_⟩
  have hv₀ := h.side_pos v hv
  rcases h.orthogonal_or_disjoint u hu v hv hvu.symm with h₀ | hd
  · rw [side_eq] at hv₀ ⊢
    have h₀ : Wall.inner ⟨u.a, u.b, u.d, u.normSq_sub_mul⟩ ⟨v.a, v.b, v.d, v.normSq_sub_mul⟩ = 0 :=
      h₀
    rw [hval, h₀, zero_mul, sub_zero]
    linarith [mul_pos hk hv₀]
  · obtain ⟨p, hp, hp'⟩ := hw v hv hvu
    rcases lorentzProduct_of_disjoint hd with h₁ | h₁
    · simpa [hq] using side_add_pos h₁ (add_pos (h.side_pos u hu) hv₀) q
    · simpa [hq, side_reverse] using side_add_pos (u := u.reverse) (v := v) (p := p)
        (by rw [lorentzProduct_reverse]; linarith) (by simpa [side_reverse, hp] using hp') q

/-- The walls of the chamber of a mirror family bound a right-angled polyhedron. -/
theorem isRightAngled_walls (h : IsMirrorFamily H o) :
    IsRightAngled fun u : {u // IsWall H u} => u.1 where
  nonempty := ⟨o, fun u => h.side_pos u.1 u.2.1⟩
  pairwise := by
    rintro ⟨u, hu, p, hp, hp'⟩ ⟨v, hv, q, hq, hq'⟩ huv
    have huv : u ≠ v := fun h => huv (Subtype.ext h)
    refine (h.orthogonal_or_disjoint u hu v hv huv).imp_right fun hd => ?_
    refine (lorentzProduct_of_disjoint hd).resolve_right fun h₁ => ?_
    have h₂ := side_add_pos (u := u.reverse) (v := v) (p := p)
      (by rw [lorentzProduct_reverse]; linarith)
      (by simpa [side_reverse, hp] using hp' v hv huv.symm) q
    rw [side_reverse, hq, add_zero] at h₂
    linarith [hq' u hu huv]

/-! ### Families that are no mirrors of a right-angled group -/

/-- The point has to lie on the positive side of the mirrors. -/
theorem not_isMirrorFamily_negative :
    ¬ IsMirrorFamily {⟨0, 1, 0, by simp⟩} (.mk (-1) 1 one_pos) := fun h => by
  have := h.side_pos _ rfl
  norm_num [side] at this

/-- Two parallel planes are not all the mirrors of the group that they generate. -/
theorem not_isMirrorFamily_pair :
    ¬ IsMirrorFamily {⟨0, 1, 0, by simp⟩, ⟨0, -1, 2, by simp⟩} (.mk (1 / 2) 1 one_pos) := by
  intro h
  have := h.reflect_mem ⟨0, 1, 0, by simp⟩ (by simp) ⟨0, -1, 2, by simp⟩ (by simp)
  norm_num [reflect, reverse, lorentzProduct, OrientedPlane.ext_iff, Complex.ext_iff] at this

/-- The mirrors of a group of order six, which meet at an angle of 60 degrees. -/
theorem not_isMirrorFamily_angle : ¬ IsMirrorFamily
    {⟨0, 1, 0, by simp⟩, ⟨1, ⟨1 / 2, 0⟩, -3 / 4, by norm_num [normSq_apply]⟩,
      ⟨1, ⟨-1 / 2, 0⟩, -3 / 4, by norm_num [normSq_apply]⟩} (.mk 2 1 one_pos) := fun h => by
  have := h.orthogonal_or_disjoint ⟨0, 1, 0, by simp⟩ (by simp)
    ⟨1, ⟨1 / 2, 0⟩, -3 / 4, by norm_num [normSq_apply]⟩ (by simp) (by simp)
  rcases this with h | h
  · norm_num [lorentzProduct] at h
  · refine h (.mk 0 (√3 / 2) (by positivity)) (by simp [side]) ?_
    norm_num [side, div_pow]

/-- The planes `Re z = q` for the rational numbers `q` are not locally finite. -/
theorem not_isMirrorFamily_rational : ¬ IsMirrorFamily
    {u | 0 < u.side (.mk (√2 : ℝ) 1 one_pos) ∧ u.a = 0 ∧
      ∃ (q : ℚ) (s : ℝ), u.b = s ∧ u.d = q * s} (.mk (√2 : ℝ) 1 one_pos) := fun h => by
  let f : ℚ → OrientedPlane := fun q => ⟨0, 1, -2 * q, by simp⟩
  let p (x : ℝ) : _root_.Hyperbolic.UpperHalfSpace := .mk x 1 one_pos
  have hf : Function.Injective f := fun q r h => by simpa [f] using congrArg OrientedPlane.d h
  refine Set.infinite_of_injOn_mapsTo (s := Set.Icc 0 1) hf.injOn (fun q hq => ?_)
    (Set.Icc_infinite zero_lt_one) (h.finite (p 0) (dist (p 1) (p 0)))
  have h₀ : 0 ≤ (q : ℝ) := by exact_mod_cast hq.1
  have h₁ : (q : ℝ) ≤ 1 := by exact_mod_cast hq.2
  have h₂ : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨⟨?_, rfl, -2 * q, 1, by simp [f], by simp [f]⟩, p q, ?_, ?_⟩
  · simp [f, side]
    linarith
  · rw [Metric.mem_closedBall, ← abs_of_nonneg (dist_nonneg (x := p _)),
      ← abs_of_nonneg (dist_nonneg (x := p 1)), ← Real.cosh_le_cosh]
    simp [_root_.Hyperbolic.UpperHalfSpace.cosh_dist, p]
    nlinarith
  · simp [f, side, p]

/-! ### The chamber group -/

variable {ι : Type*} {u : ι → OrientedPlane}
  {Γ : Subgroup (_root_.Hyperbolic.UpperHalfSpace ≃ᵢ _root_.Hyperbolic.UpperHalfSpace)}

/-- A group that permutes the planes preserves the chamber. -/
theorem chamberGroup_of_isPermutedBy (h : IsPermutedBy u Γ) : chamberGroup Γ u = Γ := by
  refine le_antisymm (fun g hg => hg.1) fun g hg => ⟨hg, ?_⟩
  obtain ⟨σ, hσ⟩ := h g hg
  ext p
  obtain ⟨p, rfl⟩ := g.surjective p
  rw [g.injective.mem_set_image]
  exact (forall_congr' fun i => by rw [hσ]).trans σ.forall_congr_right

/-- No element of the reflection group but the identity preserves the chamber. -/
theorem chamberGroup_reflectionGroup (h : IsRightAngled u) :
    chamberGroup (reflectionGroup u) u = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  obtain ⟨p, hp⟩ := h.nonempty
  exact RightAngledFamilySanity.eq_one_of_apply_mem h hg.1 hp fun i =>
    (hg.2.subset (Set.mem_image_of_mem g hp) i).le

/-- On the geodesic segment between two points every side function is a weighted mean of its values
at the ends, up to a positive factor. -/
theorem exists_side_eq_add (p q : _root_.Hyperbolic.UpperHalfSpace) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (h : 0 < α + β) :
    ∃ x, ∃ k > 0, ∀ v : OrientedPlane, v.side x = k * (α * v.side p + β * v.side q) := by
  have hp := p.t_pos
  have hq := q.t_pos
  obtain ⟨A, hA⟩ : ∃ A, A = α / p.t := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = β / q.t := ⟨_, rfl⟩
  have hA₀ : 0 ≤ A := hA ▸ by positivity
  have hB₀ : 0 ≤ B := hB ▸ by positivity
  have hD : 0 < A + B := by
    rcases hα.eq_or_lt with rfl | hα
    · have : 0 < B := hB ▸ div_pos (by linarith) hq
      linarith
    · have : 0 < A := hA ▸ div_pos hα hp
      linarith
  have hΔ : 0 < (A * p.t ^ 2 + B * q.t ^ 2) * (A + B) + A * B * normSq (p.z - q.z) := by
    have h₁ : 0 < A * p.t ^ 2 + B * q.t ^ 2 := by
      rcases hA₀.eq_or_lt with h₀ | h₀
      · have : 0 < B := by linarith
        positivity
      · positivity
    have := normSq_nonneg (p.z - q.z)
    positivity
  obtain ⟨m, hm, hm'⟩ : ∃ m > 0, m ^ 2 = _ := ⟨_, Real.sqrt_pos.2 hΔ, Real.sq_sqrt hΔ.le⟩
  refine ⟨.mk ((A * p.z + B * q.z) / (A + B : ℝ)) (m / (A + B)) (div_pos hm hD), m⁻¹,
    inv_pos.2 hm, fun v => ?_⟩
  have hα' : α = A * p.t := by rw [hA]; field_simp
  have hβ' : β = B * q.t := by rw [hB]; field_simp
  rw [hα', hβ']
  simp only [side, _root_.Hyperbolic.UpperHalfSpace.mk_z, _root_.Hyperbolic.UpperHalfSpace.mk_t,
    normSq_apply, mul_re, conj_re, conj_im, div_ofReal_re, div_ofReal_im, add_re,
    add_im, ofReal_re, ofReal_im, mul_im, sub_re, sub_im] at hm' ⊢
  field_simp
  linear_combination v.a * hm'

/-- An isometry that normalises the reflection group and carries one point of the open chamber into
the closed chamber carries every point of the open chamber into it. -/
theorem apply_mem_openChamber (h : IsRightAngled u)
    {g : _root_.Hyperbolic.UpperHalfSpace ≃ᵢ _root_.Hyperbolic.UpperHalfSpace}
    (hg : ∀ r ∈ reflectionGroup u, g⁻¹ * r * g ∈ reflectionGroup u)
    {p : _root_.Hyperbolic.UpperHalfSpace} (hp : p ∈ openChamber u) (hgp : g p ∈ closedChamber u)
    {q : _root_.Hyperbolic.UpperHalfSpace} (hq : q ∈ openChamber u) : g q ∈ openChamber u := by
  have key : ∀ x ∈ openChamber u, ∀ i, (u i).side (g x) ≠ 0 := fun x hx i hi => by
    have h₁ := (reflection_eq_self_iff _ _).2 hi
    have h₂ := RightAngledFamilySanity.eq_one_of_apply_mem h
      (hg _ (Subgroup.subset_closure ⟨i, rfl⟩)) hx (by
        rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, h₁, IsometryEquiv.inv_apply_self]
        exact fun i => (hx i).le)
    rw [mul_assoc, inv_mul_eq_one, right_eq_mul] at h₂
    have h₃ : (u i).reflection x = x := congrArg (fun g : _ ≃ᵢ _ => g x) h₂
    exact (hx i).ne' ((reflection_eq_self_iff _ _).1 h₃)
  intro i
  by_contra! hi
  have hpi : 0 < (u i).side (g p) := (hgp i).lt_of_ne' (key p hp i)
  obtain ⟨v, hv⟩ := Wall.exists_value_apply_eq g⁻¹ ⟨(u i).a, (u i).b, (u i).d, (u i).normSq_sub_mul⟩
  let w : OrientedPlane := ⟨v.a, v.b, v.d, v.normal⟩
  have hw : ∀ x, w.side x = (u i).side (g x) := fun x => by
    rw [side_eq, side_eq, ← hv, IsometryEquiv.inv_apply_self]
  obtain ⟨x, k, hk, hx⟩ := exists_side_eq_add p q (α := -w.side q) (β := w.side p)
    (by rw [hw]; linarith) (by rw [hw]; exact hpi.le) (by rw [hw, hw]; linarith)
  refine key x (fun j => ?_) i (by rw [← hw, hx]; ring)
  rw [hx, hw, hw]
  have h₁ := hp j
  have h₂ := hq j
  have h₃ : 0 ≤ -(u i).side (g q) := by linarith
  positivity

/-- A group that contains the reflection group as a normal subgroup is a semidirect product of it
and the chamber group. -/
theorem existsUnique_mul_mem_chamberGroup [Finite ι] (h : IsRightAngled u)
    (hΓ : reflectionGroup u ≤ Γ)
    (hn : ∀ g ∈ Γ, ∀ r ∈ reflectionGroup u, g⁻¹ * r * g ∈ reflectionGroup u)
    {g : _root_.Hyperbolic.UpperHalfSpace ≃ᵢ _root_.Hyperbolic.UpperHalfSpace} (hg : g ∈ Γ) :
    ∃! r, r ∈ reflectionGroup u ∧ r * g ∈ chamberGroup Γ u := by
  obtain ⟨p, hp⟩ := h.nonempty
  obtain ⟨q, ⟨hq, r, hr, hrq⟩, -⟩ := RightAngledFamilySanity.existsUnique_mem_closedChamber h (g p)
  have hf := Γ.mul_mem (hΓ hr) hg
  have h₁ : ∀ x ∈ openChamber u, (r * g) x ∈ openChamber u := fun x =>
    apply_mem_openChamber h (hn _ hf) hp (by rwa [IsometryEquiv.mul_apply, hrq])
  have h₂ : ∀ x ∈ openChamber u, (r * g)⁻¹ x ∈ openChamber u := fun x =>
    apply_mem_openChamber h (hn _ (Γ.inv_mem hf)) (h₁ p hp) (by
      rw [IsometryEquiv.inv_apply_self]; exact fun i => (hp i).le)
  have hrg : r * g ∈ chamberGroup Γ u := ⟨hf, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun x hx => h₁ x hx)
    fun x hx => ⟨_, h₂ x hx, IsometryEquiv.apply_inv_self _ _⟩⟩
  refine ⟨r, ⟨hr, hrg⟩, fun s ⟨hs, hsg⟩ => ?_⟩
  have h₃ := Subgroup.mul_mem _ hsg (Subgroup.inv_mem _ hrg)
  rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left] at h₃
  have h₄ : s * r⁻¹ ∈ chamberGroup (reflectionGroup u) u :=
    ⟨Subgroup.mul_mem _ hs (Subgroup.inv_mem _ hr), h₃.2⟩
  rw [chamberGroup_reflectionGroup h, Subgroup.mem_bot] at h₄
  exact mul_inv_eq_one.1 h₄

end

end Published3.Hyperbolic.MirrorFamilySanity
