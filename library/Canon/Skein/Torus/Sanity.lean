/-
Tests for the slope curves of `Canon.Skein.Torus`.
-/
import Canon.Skein.Torus
import Canon.Surface.Curve
import Canon.Surface.Multicurve
import Canon.Lemmas.Torus.CircleCurve
import Canon.Lemmas.Torus.Automorphism
import Canon.Lemmas.Surface.Circle
import Mathlib.Tactic
import Mathlib.Topology.Separation.Connected

/-!
# Tests for slope curves on the torus

* Values: the curves of slopes `(1, 0)`, `(0, 1)`, `(1, 1)`, `(1, -1)`, as maps and as sets of
  points; the set of points `(z ^ p, z ^ q)` for the pair `(0, 0)`.
* Examples: for coprime `(p, q)` the curve of slope `(p, q)` is a topological embedding of the
  circle, and its set of points is a simple closed curve that is not contractible and bounds no
  disc, so it is a multicurve.
* Non-examples: the points `(z ^ 0, z ^ 0)` form a single point; the parametrisation of slope
  `(2, 0)` is not injective; the map `z ↦ (z ^ p, z ^ q)` is injective only for coprime pairs.
* Properties: the curve of slope `(-p, -q)` is the curve of slope `(p, q)` run backwards, and is
  another oriented curve with the same points; two coprime slopes give the same oriented curve
  only if they are equal, and the same points only if they are equal up to sign; a character of
  the torus of degree one on the curve; the number `|p * s - q * r|` of intersection points of
  two curves; the action of integer matrices; reduction of a pair by its greatest common
  divisor.
-/

namespace Skein

namespace TorusSanity

open Topology

/-! ### Values of `torusCurve` -/

/-- The curve of slope `(1, 0)` is the first circle factor at the point `1` of the second. -/
theorem torusCurve_one_zero : torusCurve 1 0 = {x | x.2 = 1} := by
  ext ⟨a, b⟩
  simp only [torusCurve, Set.mem_range, Prod.mk.injEq, zpow_one, zpow_zero, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, -, h⟩
    exact h.symm
  · intro h
    exact ⟨a, rfl, h.symm⟩

/-- The curve of slope `(0, 1)` is the second circle factor at the point `1` of the first. -/
theorem torusCurve_zero_one : torusCurve 0 1 = {x | x.1 = 1} := by
  ext ⟨a, b⟩
  simp only [torusCurve, Set.mem_range, Prod.mk.injEq, zpow_one, zpow_zero, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, h, -⟩
    exact h.symm
  · intro h
    exact ⟨b, h.symm, rfl⟩

/-- The curve of slope `(1, 1)` is the diagonal. -/
theorem torusCurve_one_one : torusCurve 1 1 = {x | x.1 = x.2} := by
  ext ⟨a, b⟩
  simp only [torusCurve, Set.mem_range, Prod.mk.injEq, zpow_one, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    rfl
  · intro h
    exact ⟨a, rfl, h⟩

/-- The curve of slope `(1, -1)` is the anti-diagonal. -/
theorem torusCurve_one_neg_one : torusCurve 1 (-1) = {x | x.1 * x.2 = 1} := by
  ext ⟨a, b⟩
  simp only [torusCurve, Set.mem_range, Prod.mk.injEq, zpow_one, zpow_neg, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact mul_inv_cancel z
  · intro h
    exact ⟨a, rfl, (eq_inv_of_mul_eq_one_right h).symm⟩

/-- Multiples of a slope give the same curve. -/
theorem torusCurve_mul {g : ℤ} (hg : g ≠ 0) (p q : ℤ) :
    torusCurve (g * p) (g * q) = torusCurve p q :=
  Torus.range_slopeMap_mul hg p q

/-- The curve of slope `(0, 0)` is a single point. -/
theorem torusCurve_zero_zero : torusCurve 0 0 = {((1 : Circle), (1 : Circle))} :=
  Torus.range_slopeMap_zero

/-- The parametrisation `z ↦ (z ^ p, z ^ q)` is injective exactly when `p` and `q` are
coprime. -/
theorem torusCurve_param_injective_iff {p q : ℤ} :
    (Function.Injective fun z : Circle => (z ^ p, z ^ q)) ↔ IsCoprime p q :=
  Torus.slopeMap_injective_iff

/-- For coprime `(p, q)` the curve of slope `(p, q)` is the kernel of the character
`x ↦ x.1 ^ (-q) * x.2 ^ p` of the torus. -/
theorem torusCurve_eq_kernel {p q : ℤ} (h : IsCoprime p q) :
    torusCurve p q = {x | x.1 ^ (-q) * x.2 ^ p = 1} :=
  Torus.range_slopeMap_eq_kernel h

/-- Opposite slopes give the same curve. -/
theorem torusCurve_neg (p q : ℤ) : torusCurve (-p) (-q) = torusCurve p q := by
  ext x
  simp only [torusCurve, Set.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z⁻¹, by simp⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z⁻¹, by simp⟩

/-- The parametrisation `z ↦ (z ^ p, z ^ q)` is injective when `p` and `q` are coprime. -/
theorem torusCurve_param_injective {p q : ℤ} (h : IsCoprime p q) :
    Function.Injective fun z : Circle => (z ^ p, z ^ q) := by
  obtain ⟨u, v, huv⟩ := h
  intro z z' hzz
  simp only [Prod.mk.injEq] at hzz
  have key : ∀ y : Circle, y = (y ^ p) ^ u * (y ^ q) ^ v := by
    intro y
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p u, mul_comm q v, huv, zpow_one]
  rw [key z, key z', hzz.1, hzz.2]

/-- The parametrisation of the curve of slope `(2, 0)` is not injective. -/
theorem torusCurve_param_two_zero_not_injective :
    ¬ Function.Injective fun z : Circle => (z ^ (2 : ℤ), z ^ (0 : ℤ)) := by
  intro h
  have h1 : ((-1 : Circle) ^ (2 : ℤ), (-1 : Circle) ^ (0 : ℤ)) =
      ((1 : Circle) ^ (2 : ℤ), (1 : Circle) ^ (0 : ℤ)) := by
    simp
  have h2 : (-1 : Circle) = 1 := h h1
  have h3 : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg _ h2
  norm_num at h3

/-! ### Slope curves as simple closed curves -/

/-- For coprime `(p, q)` the curve of slope `(p, q)` is a simple closed curve on the torus. -/
theorem isSimpleClosedCurve_torusCurve {p q : ℤ} (h : IsCoprime p q) :
    Surface.IsSimpleClosedCurve (torusCurve p q) :=
  ⟨_, Torus.isEmbedding_slopeMap h, rfl⟩

/-- The curve of slope `(0, 0)` is not a simple closed curve. -/
theorem not_isSimpleClosedCurve_torusCurve_zero_zero :
    ¬ Surface.IsSimpleClosedCurve (torusCurve 0 0) := by
  rintro ⟨γ, hγ, h⟩
  rw [torusCurve_zero_zero] at h
  have a : γ 1 ∈ ({((1 : Circle), (1 : Circle))} : Set (Circle × Circle)) :=
    h ▸ Set.mem_range_self 1
  have b : γ (-1) ∈ ({((1 : Circle), (1 : Circle))} : Set (Circle × Circle)) :=
    h ▸ Set.mem_range_self (-1)
  rw [Set.mem_singleton_iff] at a b
  exact Circle.neg_ne_self 1 (hγ.injective (a.trans b.symm)).symm

/-- The curve of slope `(p, q)` is a simple closed curve exactly when `(p, q) ≠ (0, 0)`: it is
then the curve of the reduced slope. -/
theorem isSimpleClosedCurve_torusCurve_iff {p q : ℤ} :
    Surface.IsSimpleClosedCurve (torusCurve p q) ↔ (p ≠ 0 ∨ q ≠ 0) := by
  constructor
  · intro h
    by_contra hpq
    rw [not_or, not_not, not_not] at hpq
    rw [hpq.1, hpq.2] at h
    exact not_isSimpleClosedCurve_torusCurve_zero_zero h
  · intro h
    have hpos : 0 < Int.gcd p q := by
      rw [Int.gcd_pos_iff]
      exact h
    obtain ⟨g, p', q', hg, hcop, rfl, rfl⟩ := Int.exists_gcd_one' hpos
    have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
    rw [mul_comm p', mul_comm q', torusCurve_mul hg']
    exact isSimpleClosedCurve_torusCurve (Int.isCoprime_iff_gcd_eq_one.2 hcop)

/-- For coprime `(p, q)` the curve of slope `(p, q)` is not contractible in the torus: the
character `x ↦ x.1 ^ a * x.2 ^ b` with `a p + b q = 1` restricts to a degree one map on it. -/
theorem not_isContractibleCurve_torusCurve {p q : ℤ} (h : IsCoprime p q) :
    ¬ Surface.IsContractibleCurve (torusCurve p q) := by
  rintro ⟨γ', hγ', hrange, hnull⟩
  obtain ⟨a, b, hab⟩ := h
  let γ : C(Circle, Circle × Circle) := ⟨fun z => (z ^ p, z ^ q), Torus.continuous_slopeMap p q⟩
  have hγ : IsEmbedding γ := Torus.isEmbedding_slopeMap ⟨a, b, hab⟩
  have hnull' : γ.Nullhomotopic :=
    Circle.nullhomotopic_of_range_eq hγ' hγ hrange hnull
  let r : C(Circle × Circle, Circle) :=
    ⟨fun x => x.1 ^ a * x.2 ^ b, by fun_prop⟩
  refine Circle.not_nullhomotopic_of_comp_eq_id γ r (fun z => ?_) hnull'
  show (z ^ p) ^ a * (z ^ q) ^ b = z
  rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p a, mul_comm q b, hab, zpow_one]

/-- For coprime `(p, q)` the curve of slope `(p, q)` bounds no disc in the torus. -/
theorem not_boundsDisk_torusCurve {p q : ℤ} (h : IsCoprime p q) :
    ¬ Surface.BoundsDisk (torusCurve p q) := by
  rintro ⟨f, hf, hC⟩
  refine not_isContractibleCurve_torusCurve h
    ⟨(⟨f, hf.continuous⟩ : C(_, Circle × Circle)).comp Circle.toClosedBall,
      hf.comp Circle.isEmbedding_toClosedBall, ?_, Circle.nullhomotopic_of_extends_closedBall _⟩
  rw [ContinuousMap.coe_comp, Set.range_comp, Circle.range_toClosedBall]
  exact hC

/-- For coprime `(p, q)` the curve of slope `(p, q)` is a multicurve with one component. -/
theorem isMulticurve_torusCurve {p q : ℤ} (h : IsCoprime p q) :
    Surface.IsMulticurve (torusCurve p q) := by
  refine ⟨1, fun _ => torusCurve p q, fun _ => ⟨isSimpleClosedCurve_torusCurve h,
    not_boundsDisk_torusCurve h⟩, ?_, ?_⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · ext x
    simp

/-! ### Intersections -/

/-- The curves of slopes `(1, 0)` and `(0, 1)` meet in exactly one point. -/
theorem torusCurve_one_zero_inter_zero_one :
    torusCurve 1 0 ∩ torusCurve 0 1 = {((1 : Circle), (1 : Circle))} :=
  Torus.range_slopeMap_one_zero_inter

/-- The curves of slopes `(1, 1)` and `(1, -1)` meet in exactly two points. -/
theorem torusCurve_one_one_inter_one_neg_one :
    torusCurve 1 1 ∩ torusCurve 1 (-1) =
      {((1 : Circle), (1 : Circle)), ((-1 : Circle), (-1 : Circle))} := by
  ext ⟨a, b⟩
  simp only [torusCurve, Set.mem_inter_iff, Set.mem_range, Prod.mk.injEq, zpow_one, zpow_neg,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨z, rfl, rfl⟩, ⟨u, h1, h2⟩⟩
    subst h1
    have hu : u * u = 1 := by
      nth_rewrite 1 [← h2]
      exact inv_mul_cancel u
    have hc : ((u : ℂ) - 1) * ((u : ℂ) + 1) = 0 := by
      have : (u : ℂ) * (u : ℂ) = 1 := by exact_mod_cast congrArg (fun w : Circle => (w : ℂ)) hu
      linear_combination this
    rcases mul_eq_zero.1 hc with h | h
    · left
      have : u = 1 := Circle.ext (by simpa using sub_eq_zero.1 h)
      exact ⟨this, this⟩
    · right
      have : u = -1 := Circle.ext (by simpa using eq_neg_of_add_eq_zero_left h)
      exact ⟨this, this⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨1, rfl, rfl⟩, ⟨1, rfl, by simp⟩⟩
    · exact ⟨⟨-1, rfl, rfl⟩, ⟨-1, rfl, by simp⟩⟩

/-- Curves of coprime slopes `(p, q)` and `(r, s)` with `p * s - q * r ≠ 0` meet in exactly
`|p * s - q * r|` points. -/
theorem ncard_torusCurve_inter {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s)
    (hd : p * s - q * r ≠ 0) :
    (torusCurve p q ∩ torusCurve r s).ncard = (p * s - q * r).natAbs :=
  Torus.ncard_range_slopeMap_inter hpq hrs hd

/-- The curve of a coprime slope is an infinite set. -/
theorem infinite_torusCurve {p q : ℤ} (h : IsCoprime p q) : (torusCurve p q).Infinite := by
  have : Nontrivial Circle := ⟨⟨1, -1, fun h => by
    have h' := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at h'⟩⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  exact Set.infinite_range_of_injective (Torus.slopeMap_injective h)

/-- Two coprime slopes give the same curve exactly when they agree up to a common sign. -/
theorem torusCurve_eq_iff {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s) :
    torusCurve p q = torusCurve r s ↔ (r = p ∧ s = q) ∨ (r = -p ∧ s = -q) := by
  constructor
  · intro h
    have hd : p * s - q * r = 0 := by
      by_contra hd
      have hn := ncard_torusCurve_inter hpq hrs hd
      rw [← h, Set.inter_self] at hn
      have hfin : (torusCurve p q).Finite :=
        Set.finite_of_ncard_ne_zero (by rw [hn]; exact Int.natAbs_ne_zero.2 hd)
      exact infinite_torusCurve hpq hfin
    obtain ⟨a, b, hab⟩ := hpq
    have hr : r = p * (a * r + b * s) := by linear_combination (-r) * hab - b * hd
    have hs : s = q * (a * r + b * s) := by linear_combination (-s) * hab + a * hd
    have hk : IsUnit (a * r + b * s) := by
      obtain ⟨c, d, hcd⟩ := hrs
      refine IsUnit.of_mul_eq_one (c * p + d * q) ?_
      linear_combination (exp := 1) hcd - c * hr - d * hs
    rcases Int.isUnit_iff.1 hk with hk1 | hk1
    · left
      rw [hk1] at hr hs
      exact ⟨by linarith, by linarith⟩
    · right
      rw [hk1] at hr hs
      exact ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · unfold torusCurve
      exact (Torus.range_slopeMap_neg p q).symm

/-! ### The oriented curve of a coprime slope -/

/-- The points of the curve of slope `(p, q)` are the points `(z ^ p, z ^ q)`. -/
theorem range_torusSlopeCurve {p q : ℤ} (h : IsCoprime p q) :
    Set.range (torusSlopeCurve p q h) = torusCurve p q :=
  rfl

/-- The curve of slope `(1, 0)` runs once along the first circle factor, at the point `1` of
the second, in the direction of increasing argument. -/
theorem torusSlopeCurve_one_zero (z : Circle) :
    torusSlopeCurve 1 0 isCoprime_one_left z = (z, 1) := by
  show (z ^ (1 : ℤ), z ^ (0 : ℤ)) = (z, 1)
  rw [zpow_one, zpow_zero]

/-- The curve of slope `(0, 1)` runs once along the second circle factor, at the point `1` of
the first. -/
theorem torusSlopeCurve_zero_one (z : Circle) :
    torusSlopeCurve 0 1 isCoprime_one_right z = (1, z) := by
  show (z ^ (0 : ℤ), z ^ (1 : ℤ)) = (1, z)
  rw [zpow_one, zpow_zero]

/-- The points of the curve of slope `(1, 0)` form the first circle factor. -/
theorem range_torusSlopeCurve_one_zero :
    Set.range (torusSlopeCurve 1 0 isCoprime_one_left) = {x | x.2 = 1} :=
  torusCurve_one_zero

/-- The points of the curve of slope `(0, 1)` form the second circle factor. -/
theorem range_torusSlopeCurve_zero_one :
    Set.range (torusSlopeCurve 0 1 isCoprime_one_right) = {x | x.1 = 1} :=
  torusCurve_zero_one

/-- The points of the curve of slope `(1, 1)` form the diagonal. -/
theorem range_torusSlopeCurve_one_one :
    Set.range (torusSlopeCurve 1 1 isCoprime_one_left) = {x | x.1 = x.2} :=
  torusCurve_one_one

/-- The points of the curve of slope `(1, -1)` form the anti-diagonal. -/
theorem range_torusSlopeCurve_one_neg_one :
    Set.range (torusSlopeCurve 1 (-1) isCoprime_one_left) = {x | x.1 * x.2 = 1} :=
  torusCurve_one_neg_one

/-- The curve of slope `(p, q)` winds `p` times along the first circle factor and `q` times
along the second: its two coordinates are the maps `z ↦ z ^ p` and `z ↦ z ^ q` of the circle. -/
theorem fst_snd_torusSlopeCurve {p q : ℤ} (h : IsCoprime p q) (z : Circle) :
    (torusSlopeCurve p q h z).1 = z ^ p ∧ (torusSlopeCurve p q h z).2 = z ^ q :=
  ⟨rfl, rfl⟩

/-- A character `x ↦ x.1 ^ a * x.2 ^ b` of the torus with `a * p + b * q = 1` has degree one on
the curve of slope `(p, q)`: it sends the point of parameter `z` back to `z`. -/
theorem character_torusSlopeCurve {p q a b : ℤ} (hab : a * p + b * q = 1) (z : Circle) :
    (torusSlopeCurve p q ⟨a, b, hab⟩ z).1 ^ a * (torusSlopeCurve p q ⟨a, b, hab⟩ z).2 ^ b = z := by
  show (z ^ p) ^ a * (z ^ q) ^ b = z
  rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p a, mul_comm q b, hab, zpow_one]

/-- The curve of slope `(-p, -q)` is the curve of slope `(p, q)` run backwards. -/
theorem torusSlopeCurve_neg_neg {p q : ℤ} (h : IsCoprime p q) (z : Circle) :
    torusSlopeCurve (-p) (-q) h.neg_neg z = torusSlopeCurve p q h z⁻¹ := by
  show (z ^ (-p), z ^ (-q)) = (z⁻¹ ^ p, z⁻¹ ^ q)
  rw [zpow_neg, zpow_neg, inv_zpow, inv_zpow]

/-- Opposite slopes give curves with the same points. -/
theorem range_torusSlopeCurve_neg_neg {p q : ℤ} (h : IsCoprime p q) :
    Set.range (torusSlopeCurve (-p) (-q) h.neg_neg) = Set.range (torusSlopeCurve p q h) :=
  torusCurve_neg p q

/-- Two coprime slopes give the same oriented curve only if they are equal: the oriented curves
of given slope are indexed by the coprime pairs. -/
theorem torusSlopeCurve_eq_iff {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s) :
    torusSlopeCurve p q hpq = torusSlopeCurve r s hrs ↔ p = r ∧ q = s := by
  have key : ∀ m n : ℤ, (∀ z : Circle, z ^ m = z ^ n) → m = n := by
    intro m n hmn
    by_contra hne
    have hd : m - n ≠ 0 := sub_ne_zero.2 hne
    have hall : {z : Circle | z ^ (m - n) = 1} = Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [zpow_sub, hmn z, mul_inv_cancel]
    have hcard := Torus.ncard_zpow_eq_one hd
    rw [hall] at hcard
    have hfin : (Set.univ : Set Circle).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [hcard]; exact Int.natAbs_ne_zero.2 hd)
    have : Nontrivial Circle := ⟨⟨1, -1, fun h => by
      have h' := congrArg (fun z : Circle => (z : ℂ)) h
      norm_num at h'⟩⟩
    have hinf : Infinite Circle := PreconnectedSpace.infinite
    exact Set.infinite_univ hfin
  constructor
  · intro h
    have hz : ∀ z : Circle, (z ^ p, z ^ q) = (z ^ r, z ^ s) := fun z =>
      congrArg (fun γ : Circle ↪ Circle × Circle => γ z) h
    exact ⟨key p r fun z => congrArg Prod.fst (hz z), key q s fun z => congrArg Prod.snd (hz z)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The curves of slopes `(p, q)` and `(-p, -q)` are different oriented curves. -/
theorem torusSlopeCurve_neg_neg_ne {p q : ℤ} (h : IsCoprime p q) :
    torusSlopeCurve (-p) (-q) h.neg_neg ≠ torusSlopeCurve p q h := by
  intro heq
  obtain ⟨hp, hq⟩ := (torusSlopeCurve_eq_iff h.neg_neg h).1 heq
  obtain ⟨a, b, hab⟩ := h
  have hp0 : p = 0 := by linarith
  have hq0 : q = 0 := by linarith
  rw [hp0, hq0] at hab
  norm_num at hab

/-- The hypothesis of `torusSlopeCurve` is sharp: the map `z ↦ (z ^ p, z ^ q)` is injective,
that is, a simple closed curve, exactly for the coprime pairs, where it is the slope curve.  For a
pair that is not coprime, such as `(2, 0)`, `(2, 2)` or `(0, 0)`, it is no simple closed curve. -/
theorem injective_iff_exists_torusSlopeCurve {p q : ℤ} :
    (Function.Injective fun z : Circle => (z ^ p, z ^ q)) ↔
      ∃ h : IsCoprime p q, ⇑(torusSlopeCurve p q h) = fun z : Circle => (z ^ p, z ^ q) :=
  ⟨fun hinj => ⟨torusCurve_param_injective_iff.1 hinj, rfl⟩,
    fun ⟨h, _⟩ => torusCurve_param_injective h⟩

/-- The curve of a coprime slope is a topological embedding of the circle into the torus. -/
theorem isEmbedding_torusSlopeCurve {p q : ℤ} (h : IsCoprime p q) :
    IsEmbedding (torusSlopeCurve p q h) :=
  Torus.isEmbedding_slopeMap h

/-- The points of the curve of a coprime slope form a simple closed curve on the torus. -/
theorem isSimpleClosedCurve_range_torusSlopeCurve {p q : ℤ} (h : IsCoprime p q) :
    Surface.IsSimpleClosedCurve (Set.range (torusSlopeCurve p q h)) :=
  isSimpleClosedCurve_torusCurve h

/-- The curve of a coprime slope is not contractible in the torus. -/
theorem not_isContractibleCurve_range_torusSlopeCurve {p q : ℤ} (h : IsCoprime p q) :
    ¬ Surface.IsContractibleCurve (Set.range (torusSlopeCurve p q h)) :=
  not_isContractibleCurve_torusCurve h

/-- The curve of a coprime slope bounds no disc in the torus. -/
theorem not_boundsDisk_range_torusSlopeCurve {p q : ℤ} (h : IsCoprime p q) :
    ¬ Surface.BoundsDisk (Set.range (torusSlopeCurve p q h)) :=
  not_boundsDisk_torusCurve h

/-- The points of the curve of a coprime slope form a multicurve with one component. -/
theorem isMulticurve_range_torusSlopeCurve {p q : ℤ} (h : IsCoprime p q) :
    Surface.IsMulticurve (Set.range (torusSlopeCurve p q h)) :=
  isMulticurve_torusCurve h

/-- The curves of slopes `(1, 0)` and `(0, 1)` meet in exactly one point. -/
theorem range_torusSlopeCurve_one_zero_inter_zero_one :
    Set.range (torusSlopeCurve 1 0 isCoprime_one_left) ∩
        Set.range (torusSlopeCurve 0 1 isCoprime_one_right) =
      {((1 : Circle), (1 : Circle))} :=
  torusCurve_one_zero_inter_zero_one

/-- Curves of coprime slopes `(p, q)` and `(r, s)` with `p * s - q * r ≠ 0` meet in exactly
`|p * s - q * r|` points. -/
theorem ncard_range_torusSlopeCurve_inter {p q r s : ℤ} (hpq : IsCoprime p q)
    (hrs : IsCoprime r s) (hd : p * s - q * r ≠ 0) :
    (Set.range (torusSlopeCurve p q hpq) ∩ Set.range (torusSlopeCurve r s hrs)).ncard =
      (p * s - q * r).natAbs :=
  ncard_torusCurve_inter hpq hrs hd

/-- Two coprime slopes give curves with the same points exactly when they agree up to a common
sign. -/
theorem range_torusSlopeCurve_eq_iff {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s) :
    Set.range (torusSlopeCurve p q hpq) = Set.range (torusSlopeCurve r s hrs) ↔
      (r = p ∧ s = q) ∨ (r = -p ∧ s = -q) :=
  torusCurve_eq_iff hpq hrs

/-- An automorphism `x ↦ (x.1 ^ a * x.2 ^ b, x.1 ^ c * x.2 ^ d)` of the torus, with
`a * d - b * c = 1`, carries the curve of slope `(p, q)` to the curve of slope
`(a * p + b * q, c * p + d * q)`, with its direction. -/
theorem linMap_torusSlopeCurve {a b c d : ℤ} (hdet : a * d - b * c = 1) {p q : ℤ}
    (h : IsCoprime p q) (z : Circle) :
    Torus.linMap a b c d (torusSlopeCurve p q h z) =
      torusSlopeCurve (a * p + b * q) (c * p + d * q)
        (by
          obtain ⟨u, v, huv⟩ := h
          exact ⟨u * d - v * c, v * a - u * b, by linear_combination (a * d - b * c) * huv + hdet⟩) z := by
  show Torus.linMap a b c d (z ^ p, z ^ q) = (z ^ (a * p + b * q), z ^ (c * p + d * q))
  simp only [Torus.linMap]
  rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p a,
    mul_comm q b, mul_comm p c, mul_comm q d]

/-! ### Automorphisms of the torus -/

/-- The automorphism `x ↦ (x.1 ^ a * x.2 ^ b, x.1 ^ c * x.2 ^ d)` of the torus carries the
curve of slope `(p, q)` onto the curve of slope `(a * p + b * q, c * p + d * q)`. -/
theorem linMap_image_torusCurve (a b c d p q : ℤ) :
    Torus.linMap a b c d '' torusCurve p q = torusCurve (a * p + b * q) (c * p + d * q) :=
  Torus.linMap_image_range_slopeMap a b c d p q

end TorusSanity

end Skein
