import Canon.Other.Proofs.Lemmas.FiniteGauge.PathClasses
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Charts

/-!
# The quarters of the surface of the rounded handlebody

The two planes of symmetry cut the surface into four quarters, each contractible and each
containing the point furthest to the left. A loop based there is a product of switches, each of
which goes out in one quarter and comes back in another.
-/

noncomputable section

open Set Filter
open scoped Topology unitInterval Manifold ContDiff
open Path.Homotopic.Quotient (mk)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The sign of a side. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- A sign squares to one. -/
@[simp] theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]

/-- A sign squares to one. -/
@[simp] theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by rw [sq, sign_mul_self]

variable (g) in
/-- The quarter of the surface on given sides of the vertical and of the horizontal plane of
symmetry. -/
def quarter (q : Bool × Bool) : Set (Surface g) :=
  {p | 0 ≤ sign q.1 * incl p 1 ∧ 0 ≤ sign q.2 * incl p 2}

variable (g) in
/-- The point of the surface furthest to the left. -/
def base : Surface g :=
  ⟨!₂[-(3 * (g : ℝ) + 2), 0, 0], by
    show rounded g _ = 0
    rw [rounded, profile_eq_zero (k := none) (by simp [factor]; ring)]
    simp⟩

variable (g) in
/-- The coordinates of the base point. -/
@[simp] theorem incl_base : incl (base g) = !₂[-(3 * (g : ℝ) + 2), 0, 0] := rfl

/-- The base point is in every quarter. -/
theorem base_mem (q : Bool × Bool) : base g ∈ quarter g q := by simp [quarter]

/-- A point of the closed planar region. -/
def InRegion (g : ℕ) (w : ℝ × ℝ) : Prop := ∀ k, 0 ≤ factor g k !₂[w.1, w.2, 0]

variable (g) in
/-- The point of the surface over a point of the plane, above or below. -/
def lift (b : Bool) (w : ℝ × ℝ) : Surface g :=
  ofPoint (base g) !₂[w.1, w.2, sign b * √(profile g !₂[w.1, w.2, 0])]

/-- The coordinates of the lifted point. -/
theorem incl_lift (b : Bool) {w : ℝ × ℝ} (hw : InRegion g w) :
    incl (lift g b w) = !₂[w.1, w.2, sign b * √(profile g !₂[w.1, w.2, 0])] := by
  refine incl_ofPoint _ ?_
  show rounded g _ = 0
  rw [rounded, profile_congr (q' := !₂[w.1, w.2, 0]) (by simp) (by simp)]
  simp [mul_pow, Real.sq_sqrt (profile_nonneg_of_factor_nonneg hw)]

/-- A lifted point is in the quarters of its sides. -/
theorem lift_mem {q : Bool × Bool} {w : ℝ × ℝ} (hw : InRegion g w) (h : 0 ≤ sign q.1 * w.2) :
    lift g q.2 w ∈ quarter g q := by
  simp only [quarter, mem_ofPred_eq, incl_lift q.2 hw]
  refine ⟨by simp [h], ?_⟩
  simp [← mul_assoc, Real.sqrt_nonneg]

/-- The horizontal coordinates of a point of the surface. -/
def plane (p : Surface g) : ℝ × ℝ := (incl p 0, incl p 1)

/-- The horizontal coordinates are continuous. -/
theorem continuous_plane : Continuous (plane (g := g)) := by
  have := isEmbedding_incl (f := regular g) |>.continuous
  unfold plane; fun_prop

/-- The horizontal coordinates are smooth. -/
theorem contMDiff_plane : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ (plane (g := g)) :=
  (((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).prod
    (EuclideanSpace.proj (1 : Fin 3))).contMDiff).comp contMDiff_incl

/-- The horizontal coordinates lie in the planar region. -/
theorem inRegion_plane (p : Surface g) : InRegion g (plane p) := fun k => by
  have := factor_incl_nonneg p k
  cases k <;> simpa [plane, factor] using this

/-- A point is the lift of its horizontal coordinates on its side. -/
theorem lift_plane {b : Bool} {p : Surface g} (h : 0 ≤ sign b * incl p 2) :
    lift g b (plane p) = p := by
  refine isEmbedding_incl.injective ?_
  rw [incl_lift b (inRegion_plane p)]
  have hs : √(profile g !₂[incl p 0, incl p 1, 0]) = sign b * incl p 2 := by
    rw [profile_congr (q' := incl p) (by simp) (by simp), ← sq_height p, Real.sqrt_sq_eq_abs]
    cases b <;> simp [sign] at h ⊢ <;> assumption
  ext i
  fin_cases i <;> simp [plane, hs, ← mul_assoc]

/-- Lifting is continuous on the planar region. -/
theorem continuous_lift {X : Type*} [TopologicalSpace X] (b : Bool) {f : X → ℝ × ℝ}
    (hf : Continuous f) (h : ∀ x, InRegion g (f x)) : Continuous fun x => lift g b (f x) := by
  rw [isEmbedding_incl.continuous_iff]
  have := (contDiff_profile g).continuous
  simp only [Function.comp_def, incl_lift b (h _)]
  fun_prop

/-- The outer arc on one side over an abscissa. -/
def rim (g : ℕ) (x : ℝ) : ℝ := √((3 * (g : ℝ) + 2) ^ 2 - x ^ 2)

/-- A point of the rim on a side over an abscissa. -/
def rimPoint (g : ℕ) (s : Bool) (x : ℝ) : Surface g := lift g true (x, sign s * rim g x)

/-- Moving a point away from the axis, up to the rim, stays in the region. -/
theorem inRegion_of_le {w : ℝ × ℝ} (hw : InRegion g w) {y : ℝ} (h₁ : |w.2| ≤ |y|)
    (h₂ : |y| ≤ rim g w.1) : InRegion g (w.1, y) := fun k => by
  have hk := hw k
  cases k with
  | none =>
    simp only [factor] at hk ⊢
    have h3 : y ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 - w.1 ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg y) h₂ 2
      rwa [sq_abs, rim, Real.sq_sqrt (by simp at hk; nlinarith [sq_nonneg w.2])] at this
    simp; linarith
  | some i =>
    have := sq_le_sq.2 h₁
    simp [factor] at hk ⊢
    linarith

/-- Points of the rim are in the region. -/
theorem inRegion_rim {x : ℝ} (hx : x ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2) {b : Bool} :
    InRegion g (x, sign b * rim g x) := fun k => by
  have h0 : factor g none !₂[x, sign b * rim g x, 0] = 0 := by
    simp [factor, mul_pow, rim, Real.sq_sqrt (sub_nonneg.2 hx)]
  rcases eq_or_ne k none with rfl | hk
  · exact h0.ge
  · exact (factor_pos_of_nonpos h0.le hk.symm).le

variable (g) in
/-- Each quarter is contractible. -/
theorem contractibleSpace_quarter (q : Bool × Bool) : ContractibleSpace (quarter g q) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨base g, base_mem q⟩, ?_⟩
  set R : ℝ := 3 * (g : ℝ) + 2
  have hx : ∀ p : Surface g, incl p 0 ^ 2 + incl p 1 ^ 2 ≤ R ^ 2 := fun p => by
    simpa [factor] using factor_incl_nonneg p none
  have hu : ∀ p : quarter g q, |incl p.1 1| ≤ rim g (incl p.1 0) := fun p => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [hx p.1])
  let w₁ : I × quarter g q → ℝ × ℝ := fun z => (incl z.2.1 0,
    sign q.1 * ((1 - (z.1 : ℝ)) * (sign q.1 * incl z.2.1 1) + z.1 * rim g (incl z.2.1 0)))
  have hy₁ : ∀ z : I × quarter g q, 0 ≤ sign q.1 * (w₁ z).2 ∧ InRegion g (w₁ z) := fun z => by
    have ha := z.2.2.1
    have hb : sign q.1 * incl z.2.1 1 = |incl z.2.1 1| := by
      cases h : q.1 <;> simp [h, sign] at ha ⊢ <;>
        [exact (abs_of_nonpos ha).symm; exact (abs_of_nonneg ha).symm]
    have hs := z.1.2
    have hval : 0 ≤ (1 - (z.1 : ℝ)) * (sign q.1 * incl z.2.1 1) + z.1 * rim g (incl z.2.1 0) := by
      nlinarith [hu z.2, abs_nonneg (incl z.2.1 1), hs.1, hs.2]
    refine ⟨by simpa [w₁, ← mul_assoc] using hval,
      inRegion_of_le (w := plane z.2.1) (inRegion_plane _) ?_ ?_⟩ <;>
    · simp only [plane, abs_mul, show |sign q.1| = 1 by cases q.1 <;> simp [sign],
        one_mul, abs_of_nonneg hval]
      nlinarith [hu z.2, hs.1, hs.2]
  let w₂ : I × quarter g q → ℝ × ℝ := fun z =>
    ((1 - (z.1 : ℝ)) * incl z.2.1 0 + z.1 * -R,
      sign q.1 * rim g ((1 - (z.1 : ℝ)) * incl z.2.1 0 + z.1 * -R))
  have hy₂ : ∀ z : I × quarter g q, 0 ≤ sign q.1 * (w₂ z).2 ∧ InRegion g (w₂ z) := fun z => by
    refine ⟨by simp only [w₂, ← mul_assoc, sign_mul_self, one_mul]; exact Real.sqrt_nonneg _,
      inRegion_rim ?_⟩
    have h0 : incl z.2.1 0 ^ 2 ≤ R ^ 2 := by linarith [hx z.2.1, sq_nonneg (incl z.2.1 1)]
    have hR : 0 ≤ R := by positivity
    obtain ⟨hl, hr⟩ := abs_le.1 ((sq_le_sq.1 h0).trans_eq (abs_of_nonneg hR))
    have hs := z.1.2
    rw [sq_le_sq, abs_of_nonneg hR]
    exact abs_le.2 ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have hc := isEmbedding_incl (f := regular g) |>.continuous
  have hcw₁ : Continuous w₁ := by unfold w₁ rim; fun_prop
  have hcw₂ : Continuous w₂ := by unfold w₂ rim; fun_prop
  let H₁ : C(I × quarter g q, quarter g q) :=
    ⟨fun z => ⟨lift g q.2 (w₁ z), lift_mem (hy₁ z).2 (hy₁ z).1⟩,
      (continuous_lift _ hcw₁ fun z => (hy₁ z).2).subtype_mk _⟩
  let H₂ : C(I × quarter g q, quarter g q) :=
    ⟨fun z => ⟨lift g q.2 (w₂ z), lift_mem (hy₂ z).2 (hy₂ z).1⟩,
      (continuous_lift _ hcw₂ fun z => (hy₂ z).2).subtype_mk _⟩
  let f : C(quarter g q, quarter g q) := H₁.comp ⟨fun p => ((1 : I), p), by fun_prop⟩
  refine (ContinuousMap.Homotopic.trans (g := f) ⟨⟨H₁, fun p => Subtype.ext ?_, fun p => rfl⟩⟩
    ⟨⟨H₂, fun p => Subtype.ext ?_, fun p => Subtype.ext ?_⟩⟩)
  · show lift g q.2 (w₁ (0, p)) = p.1
    convert lift_plane p.2.2 using 2
    simp [w₁, plane, ← mul_assoc]
  · show lift g q.2 (w₂ (0, p)) = lift g q.2 (w₁ (1, p))
    simp [w₁, w₂]
  · show lift g q.2 (w₂ (1, p)) = base g
    convert lift_plane (p := base g) (b := q.2) (by simp) using 2
    simp [w₂, plane, rim, R]
    right; ring_nf; simp

/-- Paths in a quarter with the same ends are homotopic. -/
theorem path_homotopic {q : Bool × Bool} {a b : Surface g} {γ δ : Path a b}
    (hγ : range γ ⊆ quarter g q) (hδ : range δ ⊆ quarter g q) : γ.Homotopic δ := by
  have := contractibleSpace_quarter g q
  exact IsSimplyConnected.path_homotopic
    (inferInstanceAs (SimplyConnectedSpace (quarter g q))) hγ hδ

/-- Every point of a quarter is joined to the base point within it. -/
theorem joinedIn_base {q : Bool × Bool} {p : Surface g} (hp : p ∈ quarter g q) :
    JoinedIn (quarter g q) (base g) p := by
  have := contractibleSpace_quarter g q
  exact (isPathConnected_iff_pathConnectedSpace.2 inferInstance).joinedIn _ (base_mem q) _ hp

/-- The reverse of a concatenation is the concatenation of the reverses. -/
theorem symm_trans {a b c : Surface g} (γ : Path.Homotopic.Quotient a b)
    (δ : Path.Homotopic.Quotient b c) : (γ.trans δ).symm = δ.symm.trans γ.symm := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]

/-- The class of the paths in a quarter from the base point. -/
def ray {q : Bool × Bool} {p : Surface g} (hp : p ∈ quarter g q) :
    Path.Homotopic.Quotient (base g) p :=
  mk (joinedIn_base hp).somePath

/-- The class of any path in a quarter from the base point is the ray. -/
theorem mk_eq_ray {q : Bool × Bool} {p : Surface g} (hp : p ∈ quarter g q) {γ : Path (base g) p}
    (hγ : range γ ⊆ quarter g q) : mk γ = ray hp :=
  Path.Homotopic.Quotient.eq.2 (path_homotopic hγ
    (range_subset_iff.2 (joinedIn_base hp).somePath_mem))

/-- The ray to the base point is trivial. -/
theorem ray_base {q : Bool × Bool} (h : base g ∈ quarter g q) :
    ray h = .refl (base g) :=
  (mk_eq_ray h (γ := Path.refl _) (by simpa using h)).symm.trans
    (Path.Homotopic.Quotient.mk_refl _)

/-- A path in a quarter carries ray to ray. -/
theorem ray_trans_mk {q : Bool × Bool} {a b : Surface g} (ha : a ∈ quarter g q)
    (hb : b ∈ quarter g q) {γ : Path a b} (hγ : range γ ⊆ quarter g q) :
    (ray ha).trans (mk γ) = ray hb := by
  rw [ray, ← Path.Homotopic.Quotient.mk_trans]
  refine mk_eq_ray hb ?_
  rw [Path.trans_range]
  exact union_subset (range_subset_iff.2 (joinedIn_base ha).somePath_mem) hγ

/-- The switch at a point of two quarters: out by one and back by the other. -/
def switch {q q' : Bool × Bool} {p : Surface g} (hp : p ∈ quarter g q) (hp' : p ∈ quarter g q') :
    FundamentalGroup (Surface g) (base g) :=
  FundamentalGroup.fromPath ((ray hp').trans (ray hp).symm)

/-- A switch from a quarter to itself is trivial. -/
@[simp] theorem switch_self {q : Bool × Bool} {p : Surface g} (hp : p ∈ quarter g q) :
    switch hp hp = 1 :=
  Path.Homotopic.Quotient.trans_symm _

/-- Switches compose. -/
theorem switch_mul_switch {q q' q'' : Bool × Bool} {p : Surface g} (h : p ∈ quarter g q)
    (h' : p ∈ quarter g q') (h'' : p ∈ quarter g q'') :
    switch h h' * switch h' h'' = switch h h'' := by
  simp only [switch, FundamentalGroup.mul_def]
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (ray h').symm]
  simp

/-- Reversing a switch inverts it. -/
theorem switch_inv {q q' : Bool × Bool} {p : Surface g} (h : p ∈ quarter g q)
    (h' : p ∈ quarter g q') : (switch h h')⁻¹ = switch h' h :=
  inv_eq_of_mul_eq_one_right (by rw [switch_mul_switch, switch_self])

/-- The switches at the base point are trivial. -/
theorem switch_base {q q' : Bool × Bool} (h : base g ∈ quarter g q)
    (h' : base g ∈ quarter g q') : switch h h' = 1 := by
  rw [switch, ray_base, ray_base]
  exact Path.Homotopic.Quotient.trans_symm _

/-- A switch is constant along a path in both quarters. -/
theorem switch_eq_of_joinedIn {q q' : Bool × Bool} {a b : Surface g}
    (hab : JoinedIn (quarter g q ∩ quarter g q') a b) (ha : a ∈ quarter g q)
    (ha' : a ∈ quarter g q') (hb : b ∈ quarter g q) (hb' : b ∈ quarter g q') :
    switch hb hb' = switch ha ha' := by
  have hr : range hab.somePath ⊆ quarter g q ∩ quarter g q' :=
    range_subset_iff.2 hab.somePath_mem
  simp only [switch, ← ray_trans_mk ha hb (hr.trans inter_subset_left),
    ← ray_trans_mk ha' hb' (hr.trans inter_subset_right)]
  rw [symm_trans, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (mk hab.somePath)]
  simp

/-- Near each point the surface has a simply connected neighbourhood each point of which is
joined to it there by a path in one quarter. -/
theorem exists_nhds_quarter (x : Surface g) :
    ∃ N : Set (Surface g), IsOpen N ∧ x ∈ N ∧ IsSimplyConnected N ∧
      ∀ p ∈ N, ∃ (q : Bool × Bool) (γ : Path p x), range γ ⊆ N ∧ range γ ⊆ quarter g q := by
  classical
  obtain ⟨d, hd, hd2, hd1⟩ : ∃ d : Fin 3,
      fderiv ℝ (rounded g) (incl x) (EuclideanSpace.single d 1) ≠ 0 ∧
        (d = 2 → incl x 2 ≠ 0) ∧ (d = 1 → incl x 1 ≠ 0) := by
    by_cases hz : incl x 2 = 0
    · obtain ⟨k, hk⟩ := (height_eq_zero_iff x).1 hz
      obtain ⟨c, hc, h0, h1⟩ := exists_fderiv_rounded_horizontal hk hz
      by_cases hy : incl x 1 = 0
      · refine ⟨0, h0 ▸ mul_ne_zero (fun ha => ?_) hc, by simp, by simp⟩
        cases k with
        | none => simp [factor, centre] at hk ha; nlinarith [Nat.cast_nonneg (α := ℝ) g]
        | some i => simp [factor, centre] at hk ha; nlinarith
      · exact ⟨1, h1 ▸ mul_ne_zero hy hc, by simp, fun _ => hy⟩
    · exact ⟨2, by simpa [fderiv_rounded_vertical] using hz, fun _ => hz, by simp⟩
  let W : Set (Surface g) := {p | ∀ j : Fin 3, incl x j ≠ 0 → 0 < incl x j * incl p j}
  have hc := isEmbedding_incl (f := regular g) |>.continuous
  have hW : W ∈ 𝓝 x := by
    refine IsOpen.mem_nhds ?_ fun j hj => mul_self_pos.2 hj
    simp only [W, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (by fun_prop)
  obtain ⟨N, hN, hxN, hNW, hsc, hγ⟩ := exists_graph_nhds x d hd hW
  refine ⟨N, hN, hxN, hsc, fun p hp => ?_⟩
  obtain ⟨γ, hrange, hlin⟩ := hγ p hp
  let b : Fin 3 → Bool := fun j =>
    if incl x j ≠ 0 then decide (0 ≤ incl x j) else decide (0 ≤ incl p j)
  have key : ∀ j : Fin 3, ∀ t, 0 ≤ sign (b j) * incl (γ t) j ∨ j = d ∧ incl x j = 0 := by
    intro j t
    by_cases hj : incl x j = 0
    · by_cases hjd : j = d
      · exact Or.inr ⟨hjd, hj⟩
      · left
        rw [hlin t j hjd, hj, mul_zero, add_zero]
        have ht : (0 : ℝ) ≤ 1 - t := by linarith [t.2.2]
        by_cases hp0 : 0 ≤ incl p j <;> simp [b, hj, hp0, sign] <;>
          nlinarith
    · left
      have h := hNW (hrange ⟨t, rfl⟩) j hj
      by_cases hx0 : 0 ≤ incl x j <;> simp [b, hj, hx0, sign] <;> nlinarith
  refine ⟨(b 1, b 2), γ, hrange, range_subset_iff.2 fun t => ⟨?_, ?_⟩⟩
  · exact (key 1 t).resolve_right fun h => hd1 h.1.symm h.2
  · exact (key 2 t).resolve_right fun h => hd2 h.1.symm h.2

/-- The switches generate the fundamental group. -/
theorem eq_top_of_switch_mem {S : Subgroup (FundamentalGroup (Surface g) (base g))}
    (hS : ∀ (q q' : Bool × Bool) (p : Surface g) (h : p ∈ quarter g q) (h' : p ∈ quarter g q'),
      switch h h' ∈ S) : S = ⊤ := by
  refine (Subgroup.eq_top_iff' S).2 fun γ => ?_
  choose N hN hxN hsc hq using exists_nhds_quarter (g := g)
  have main := PathClass.induction_of_local hN (fun x => ⟨x, hxN x⟩)
    (R := fun a b c => ∀ (q q' : Bool × Bool) (ha : a ∈ quarter g q) (hb : b ∈ quarter g q'),
      FundamentalGroup.fromPath (((ray ha).trans c).trans (ray hb).symm) ∈ S)
    (fun a b c u v hu hv q q' ha hc => ?_) (fun x a b u hu q q' ha hb => ?_) γ
    (true, true) (true, true) (base_mem _) (base_mem _)
  · have e : (Path.Homotopic.Quotient.refl (base g)).symm = .refl (base g) := by
      rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
    simpa [ray_base, e] using main
  · obtain ⟨m, -, -, hm⟩ : ∃ (m : Bool × Bool) (_ : True) (_ : True), b ∈ quarter g m :=
      ⟨(decide (0 ≤ incl b 1), decide (0 ≤ incl b 2)), trivial, trivial, by
        by_cases h1 : 0 ≤ incl b 1 <;> by_cases h2 : 0 ≤ incl b 2 <;>
          simp [quarter, sign, h1, h2] <;> simp only [not_le] at * <;> (try constructor) <;>
          linarith⟩
    have h := S.mul_mem (hv m q' hm hc) (hu q m ha hm)
    rw [FundamentalGroup.mul_def] at h
    convert h using 1
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (ray hm).symm]
    simp
  · obtain ⟨m, δ, hδN, hδ⟩ := hq x a (hu ⟨0, u.source⟩)
    obtain ⟨m', ε, hεN, hε⟩ := hq x b (hu ⟨1, u.target⟩)
    have he : mk u = (mk δ).trans (mk ε).symm := by
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.Quotient.eq.2 ((hsc x).path_homotopic hu (by
        rw [Path.trans_range, Path.symm_range]; exact union_subset hδN hεN))
    have ham : a ∈ quarter g m := hδ ⟨0, δ.source⟩
    have hxm : x ∈ quarter g m := hδ ⟨1, δ.target⟩
    have hbm : b ∈ quarter g m' := hε ⟨0, ε.source⟩
    have hxm' : x ∈ quarter g m' := hε ⟨1, ε.target⟩
    have h := S.mul_mem (S.mul_mem (hS _ _ b hb hbm) (hS _ _ x hxm' hxm)) (hS _ _ a ham ha)
    simp only [switch, FundamentalGroup.mul_def, ← ray_trans_mk ham hxm hδ,
      ← ray_trans_mk hbm hxm' hε] at h
    rw [he]
    convert h using 1
    simp only [FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc, symm_trans]
    rw [← Path.Homotopic.Quotient.trans_assoc (ray ham).symm,
      ← Path.Homotopic.Quotient.trans_assoc (ray hbm).symm]
    simp

end Canon.StandardSurface

end
