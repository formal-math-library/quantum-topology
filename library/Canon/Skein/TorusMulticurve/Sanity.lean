/-
Tests for the links of the torus and of the once-punctured torus labelled by pairs of integers,
of `Canon.Skein.TorusMulticurve`.
-/
import Canon.Skein.TorusMulticurve
import Canon.Skein.Torus
import Canon.Skein.Torus.Sanity
import Canon.Skein.TorusThreaded
import Canon.Skein.CurveClass
import Canon.Skein.Functoriality
import Canon.Surface.Multicurve
import Canon.Surface.Peripheral
import Canon.Lemmas.Skein.TorusMulticurve
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Surface.Curve
import Mathlib.Tactic

/-!
# Tests for the links labelled by pairs of integers

For the torus:

* Values: the pair `(0, 0)` labels the empty link; the links labelled `(1, 0)`, `(0, 1)`,
  `(1, 1)`, `(1, -1)` are the circles `x₂ = -1`, `x₁ = -1`, `x₁ = -x₂`, `x₁ x₂ = -1`; the link
  labelled `(2, 0)` is the pair of circles `x₂ = i` and `x₂ = -i`.
* Properties: `v` and `-v` label the same link; no link passes through `(1, 1)`; for a coprime
  pair the link is a translate of the curve of that slope of `Skein.torusSlopeCurve`, and is
  isotopic to it; in general it is the union of `gcd (p, q)` pairwise disjoint translates of the
  curve of the reduced slope, and a multicurve: none of its components bounds a disc.
* In the skein algebra: the class of the link is the power `gcd (p, q)` of the class of the
  curve of the reduced slope, for every orientation; `(1, 0) * (0, 1) = A (1, 1) + A⁻¹ (1, -1)`;
  the classes of the links labelled by the pairs of a half-plane are linearly independent and
  span the skein algebra, so different pairs of it label different links; the threaded element
  `(p, q)_T` is the Chebyshev polynomial of the class of the link of the reduced pair, and
  `(2, 0)_T` is the class of the link labelled `(2, 0)` minus `2`.
* Non-examples: the link labelled `(2, 0)` is not a simple closed curve, and its class is not the
  threaded element `(2, 0)_T`.

For the once-punctured torus:

* Values and properties: `(0, 0)` labels the empty link, `(1, 0)` the circle `x₂ = -1`; `v` and
  `-v` label the same link; filling in the puncture carries the link labelled `v` onto the link
  of the torus labelled `v`, and its class to the class of that link.
* In the skein algebra: the class of the link labelled by `g` times a coprime pair is the
  `g`-th power of the class of the link of that pair; `(1, 0) * (0, 1) = A (1, 1) + A⁻¹ (1, -1)`
  for the orientation restricted from the torus; there is a loop round the puncture whose class
  is central, and the products of its powers and of the classes of the labelled links form a
  basis.
* Non-example: the class of that loop is not the class of a labelled link.
-/

noncomputable section

namespace Skein

namespace TorusMulticurveSanity

open scoped Manifold ContDiff

open Polynomial Set

/-! ### Values on the torus -/

/-- The pair `(0, 0)` labels the empty link. -/
theorem torusMulticurve_zero : torusMulticurve 0 = ∅ :=
  Skein.torusMulticurve_zero

/-- The link labelled `(1, 0)` is the first circle factor at the point `-1` of the second. -/
theorem torusMulticurve_one_zero : torusMulticurve (1, 0) = {x | x.2 = -1} := by
  ext x
  simp only [torusMulticurve, mem_ofPred_eq, zpow_zero, zpow_one]
  exact ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩

/-- The link labelled `(0, 1)` is the second circle factor at the point `-1` of the first. -/
theorem torusMulticurve_zero_one : torusMulticurve (0, 1) = {x | x.1 = -1} := by
  ext x
  simp only [torusMulticurve, mem_ofPred_eq, zpow_zero, zpow_one]

/-- The link labelled `(1, 1)` is the antidiagonal `x₁ = -x₂`. -/
theorem torusMulticurve_one_one : torusMulticurve (1, 1) = {x | x.1 = -x.2} := by
  ext x
  simp only [torusMulticurve, mem_ofPred_eq, zpow_one]

/-- The link labelled `(1, -1)` is the circle `x₁ x₂ = -1`. -/
theorem torusMulticurve_one_neg_one : torusMulticurve (1, -1) = {x | x.1 * x.2 = -1} := by
  ext x
  simp only [torusMulticurve, mem_ofPred_eq, zpow_neg, zpow_one]
  constructor
  · intro h
    have h' : x.2 = -x.1⁻¹ := by rw [h, neg_neg]
    rw [h', mul_neg, mul_inv_cancel]
  · intro h
    rw [eq_inv_mul_of_mul_eq h, mul_neg, mul_one, neg_neg]

/-- A point of the circle has square `-1` exactly when it is `i` or `-i`. -/
theorem circle_one_eq_neg_sq_iff (z : Circle) :
    (1 : Circle) = -z ^ (2 : ℤ) ↔
      z = Circle.exp (Real.pi / 2) ∨ z = -Circle.exp (Real.pi / 2) := by
  have hI : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have key : ((z : ℂ)) ^ 2 = -1 ↔ (z : ℂ) = Complex.I ∨ (z : ℂ) = -Complex.I := by
    constructor
    · intro h
      have h0 : ((z : ℂ) - Complex.I) * ((z : ℂ) + Complex.I) = 0 := by
        linear_combination h - Complex.I_sq
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact Or.inl (sub_eq_zero.1 h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
    · rintro (h | h) <;> rw [h] <;> simp
  have h1 : (1 : Circle) = -z ^ (2 : ℤ) ↔ ((z : ℂ)) ^ 2 = -1 := by
    rw [Circle.ext_iff, Circle.coe_one, Circle.coe_neg, Circle.coe_zpow, zpow_ofNat]
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [h1, key, Circle.ext_iff, Circle.ext_iff, Circle.coe_neg, hI]

/-- The link labelled `(2, 0)` is made of two parallel copies of the first circle factor, at the
points `i` and `-i` of the second. -/
theorem torusMulticurve_two_zero :
    torusMulticurve (2, 0) =
      {x | x.2 = Circle.exp (Real.pi / 2)} ∪ {x | x.2 = -Circle.exp (Real.pi / 2)} := by
  ext x
  simp only [torusMulticurve, mem_ofPred_eq, zpow_zero, mem_union]
  exact circle_one_eq_neg_sq_iff x.2

/-! ### Properties on the torus -/

/-- The pairs `(p, q)` and `(-p, -q)` label the same link. -/
theorem torusMulticurve_neg (v : ℤ × ℤ) : torusMulticurve (-v) = torusMulticurve v :=
  Skein.torusMulticurve_neg v

/-- No labelled link passes through the point `(1, 1)`, which the once-punctured torus lacks. -/
theorem one_notMem_torusMulticurve (v : ℤ × ℤ) : (1 : Circle × Circle) ∉ torusMulticurve v :=
  Skein.one_notMem_torusMulticurve v

/-- For coprime `p` and `q` the link labelled `(p, q)` is a translate of the curve of slope
`(p, q)` of `Skein.torusSlopeCurve`. -/
theorem exists_torusMulticurve_eq_image_torusSlopeCurve {p q : ℤ} (h : IsCoprime p q) :
    ∃ α β : ℝ, torusMulticurve (p, q) =
      (fun x : Circle × Circle => (Circle.exp α * x.1, Circle.exp β * x.2)) ''
        range (torusSlopeCurve p q h) :=
  exists_torusMulticurve_eq_image_of_isCoprime h

/-- For coprime `p` and `q` the curve of slope `(p, q)` is isotopic to the link labelled
`(p, q)`. -/
theorem isotopicB_torusSlopeCurve_torusMulticurve {p q : ℤ} (h : IsCoprime p q) :
    Surface.IsotopicB (range (torusSlopeCurve p q h)) (torusMulticurve (p, q)) := by
  obtain ⟨α, β, hαβ⟩ := exists_torusMulticurve_eq_image_of_isCoprime h
  rw [hαβ]
  exact isotopicB_image_torus_translate _ α β

/-- **The copies.**  The link labelled by a pair `(p, q) ≠ (0, 0)` with greatest common divisor
`g` is the union of `g` pairwise disjoint translates of the curve of the reduced slope
`(p / g, q / g)`. -/
theorem exists_torusMulticurve_eq_iUnion {v : ℤ × ℤ} (hv : v ≠ 0) :
    ∃ α β : Fin (Int.gcd v.1 v.2) → ℝ,
      torusMulticurve v =
          ⋃ k, (fun p : Circle × Circle => (Circle.exp (α k) * p.1, Circle.exp (β k) * p.2)) ''
            torusCurve (v.1 / (Int.gcd v.1 v.2 : ℤ)) (v.2 / (Int.gcd v.1 v.2 : ℤ)) ∧
        Pairwise (Function.onFun Disjoint fun k =>
          (fun p : Circle × Circle => (Circle.exp (α k) * p.1, Circle.exp (β k) * p.2)) ''
            torusCurve (v.1 / (Int.gcd v.1 v.2 : ℤ)) (v.2 / (Int.gcd v.1 v.2 : ℤ))) :=
  Skein.exists_torusMulticurve_eq_iUnion hv

/-- **No trivial components.**  Every labelled link is a multicurve of the torus: a union of
finitely many pairwise disjoint simple closed curves none of which bounds a disc. -/
theorem isMulticurve_torusMulticurve (v : ℤ × ℤ) : Surface.IsMulticurve (torusMulticurve v) := by
  by_cases hv : v = 0
  · subst hv
    rw [Skein.torusMulticurve_zero]
    exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  · obtain ⟨-, hco, -, -⟩ := gcd_pos_and_isCoprime_div_gcd hv
    obtain ⟨α, β, h1, h2⟩ := Skein.exists_torusMulticurve_eq_iUnion hv
    refine ⟨_, _, fun k => ⟨?_, fun hb => ?_⟩, h2, h1⟩
    · exact (Surface.isSimpleClosedCurve_image_homeomorph
        ((Homeomorph.mulLeft (Circle.exp (α k))).prodCongr
          (Homeomorph.mulLeft (Circle.exp (β k)))) _).2
        (TorusSanity.isSimpleClosedCurve_torusCurve hco)
    · exact TorusSanity.not_boundsDisk_torusCurve hco
        ((Surface.boundsDisk_image_homeomorph
          ((Homeomorph.mulLeft (Circle.exp (α k))).prodCongr
            (Homeomorph.mulLeft (Circle.exp (β k)))) _).1 hb)

/-! ### The classes in the skein algebra of the torus -/

section Torus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **The class of a labelled link.**  In the skein algebra of the torus, with any orientation,
the class of the link labelled by `(p, q)` with greatest common divisor `g` is the `g`-th power
of the class of the curve of the reduced slope `(p / g, q / g)`: the class of `g` parallel
copies of that curve. -/
theorem curveClass_torusMulticurve
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (v : ℤ × ℤ) :
    curveClass o R A (torusMulticurve v) =
      curveClass o R A
        (torusCurve (v.1 / (Int.gcd v.1 v.2 : ℤ)) (v.2 / (Int.gcd v.1 v.2 : ℤ))) ^
          Int.gcd v.1 v.2 :=
  Skein.curveClass_torusMulticurve R A o v

/-- For coprime `p` and `q` the link labelled `(p, q)` has the class of the curve of slope
`(p, q)` of `Skein.torusSlopeCurve`: the translation does not change the class. -/
theorem curveClass_torusMulticurve_eq_curveClass_torusSlopeCurve
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) {p q : ℤ}
    (h : IsCoprime p q) :
    curveClass o R A (torusMulticurve (p, q)) =
      curveClass o R A (range (torusSlopeCurve p q h)) :=
  curveClass_torusMulticurve_of_isCoprime R A o h

/-- The class of the link labelled `(0, 0)` is the unit, the class of the empty link. -/
theorem curveClass_torusMulticurve_zero
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    curveClass o R A (torusMulticurve 0) = 1 := by
  rw [Skein.curveClass_torusMulticurve]
  simp

/-- The class of the link labelled `(2, 0)` is the square of the class of the link labelled
`(1, 0)`. -/
theorem curveClass_torusMulticurve_two_zero
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    curveClass o R A (torusMulticurve (2, 0)) = curveClass o R A (torusMulticurve (1, 0)) ^ 2 := by
  rw [curveClass_torusMulticurve_of_isCoprime R A o isCoprime_one_left,
    Skein.curveClass_torusMulticurve]
  norm_num

/-- **Two curves crossing once.**  In the skein algebra of the torus with its standard
orientation, `(1, 0) * (0, 1) = A (1, 1) + A⁻¹ (1, -1)` for the classes of the labelled links. -/
theorem curveClass_torusMulticurve_one_zero_mul_zero_one :
    curveClass Surface.torusOrientation R A (torusMulticurve (1, 0)) *
        curveClass Surface.torusOrientation R A (torusMulticurve (0, 1)) =
      (A : R) • curveClass Surface.torusOrientation R A (torusMulticurve (1, 1)) +
        ((A⁻¹ : Rˣ) : R) • curveClass Surface.torusOrientation R A (torusMulticurve (1, -1)) :=
  curveClass_torusMulticurve_mul_of_det_eq_one R A (u := (1, 0)) (w := (0, 1)) (by norm_num)

/-- The product of the classes of the links labelled `u` and `w`, when `det (u, w) = 1`. -/
theorem curveClass_torusMulticurve_mul_of_det_eq_one {u w : ℤ × ℤ}
    (h : u.1 * w.2 - u.2 * w.1 = 1) :
    curveClass Surface.torusOrientation R A (torusMulticurve u) *
        curveClass Surface.torusOrientation R A (torusMulticurve w) =
      (A : R) • curveClass Surface.torusOrientation R A (torusMulticurve (u + w)) +
        ((A⁻¹ : Rˣ) : R) • curveClass Surface.torusOrientation R A (torusMulticurve (u - w)) :=
  Skein.curveClass_torusMulticurve_mul_of_det_eq_one R A h

/-- **The labelled links are linearly independent.**  The classes of the links labelled by the
pairs `(p, q)` with `0 < p`, or `p = 0` and `0 ≤ q`, one from each pair `v`, `-v`, are linearly
independent in the skein algebra of the torus, over every ring and at every parameter. -/
theorem linearIndepOn_curveClass_torusMulticurve :
    LinearIndepOn R
      (fun v : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusMulticurve v))
      {v | 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)} :=
  Skein.linearIndepOn_curveClass_torusMulticurve R A

/-- **The labelled links span the skein algebra of the torus.** -/
theorem span_range_curveClass_torusMulticurve :
    Submodule.span R (range fun v : ℤ × ℤ =>
      curveClass Surface.torusOrientation R A (torusMulticurve v)) = ⊤ :=
  Skein.span_range_curveClass_torusMulticurve R A

/-- Different pairs of the half-plane label links with different classes, over a nontrivial
ring: the labelling is faithful up to the sign of the pair. -/
theorem injOn_curveClass_torusMulticurve [Nontrivial R] :
    InjOn (fun v : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusMulticurve v))
      {v | 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)} :=
  (Skein.linearIndepOn_curveClass_torusMulticurve R A).injOn

/-- The threaded element `(p, q)_T` of a pair `(p, q) ≠ (0, 0)` with greatest common divisor `g`
is the Chebyshev polynomial `T_g` of the class of the link labelled by the reduced pair
`(p / g, q / g)`. -/
theorem torusThreaded_eq_aeval_curveClass_torusMulticurve {v : ℤ × ℤ} (hv : v ≠ 0) :
    torusThreaded R A v =
      aeval (curveClass Surface.torusOrientation R A
        (torusMulticurve (v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ))))
        (Chebyshev.C R (Int.gcd v.1 v.2 : ℤ)) := by
  obtain ⟨-, hco, -, -⟩ := gcd_pos_and_isCoprime_div_gcd hv
  rw [curveClass_torusMulticurve_of_isCoprime R A _ hco]
  rfl

/-- The threaded element `(2, 0)_T` is the class of the link labelled `(2, 0)` minus `2`. -/
theorem torusThreaded_two_zero_eq_curveClass_torusMulticurve_sub :
    torusThreaded R A (2, 0) =
      curveClass Surface.torusOrientation R A (torusMulticurve (2, 0)) - 2 := by
  rw [curveClass_torusMulticurve_two_zero,
    curveClass_torusMulticurve_of_isCoprime R A _ isCoprime_one_left]
  have h : torusThreaded R A (2, 0) =
      aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
        (Chebyshev.C R (2 : ℤ)) := by
    unfold torusThreaded
    norm_num
  rw [h, Chebyshev.C_two]
  simp [map_ofNat]

end Torus

/-! ### Non-examples on the torus -/

/-- The link labelled `(2, 0)` is not a simple closed curve: it has two components. -/
theorem not_isSimpleClosedCurve_torusMulticurve_two_zero :
    ¬ Surface.IsSimpleClosedCurve (torusMulticurve (2, 0)) := by
  rintro ⟨γ, hγ, hrange⟩
  have hconn : IsPreconnected (range γ) := isPreconnected_range hγ.continuous
  rw [hrange, torusMulticurve_two_zero] at hconn
  have hne : Circle.exp (Real.pi / 2) ≠ -Circle.exp (Real.pi / 2) :=
    (Circle.neg_ne_self _).symm
  have hU : IsOpen {x : Circle × Circle | x.2 ≠ Circle.exp (Real.pi / 2)} :=
    isOpen_ne_fun continuous_snd continuous_const
  have hV : IsOpen {x : Circle × Circle | x.2 ≠ -Circle.exp (Real.pi / 2)} :=
    isOpen_ne_fun continuous_snd continuous_const
  obtain ⟨x, hx, hx1, hx2⟩ := hconn _ _ hU hV
    (by
      rintro x (hx | hx)
      · exact Or.inr (by rw [mem_ofPred_eq] at hx ⊢; rw [hx]; exact hne)
      · exact Or.inl (by rw [mem_ofPred_eq] at hx ⊢; rw [hx]; exact hne.symm))
    ⟨(1, -Circle.exp (Real.pi / 2)), Or.inr rfl, hne.symm⟩
    ⟨(1, Circle.exp (Real.pi / 2)), Or.inl rfl, hne⟩
  rcases hx with hx | hx
  · exact hx1 hx
  · exact hx2 hx

/-- Over the complex numbers, at a sixth root of unity, the class of the link labelled `(2, 0)`
is not the threaded element `(2, 0)_T`. -/
theorem curveClass_torusMulticurve_two_zero_ne_torusThreaded :
    curveClass Surface.torusOrientation ℂ SixthRoot.unit (torusMulticurve (2, 0)) ≠
      torusThreaded ℂ SixthRoot.unit (2, 0) := by
  intro h
  have h2 := torusThreaded_two_zero_eq_curveClass_torusMulticurve_sub ℂ SixthRoot.unit
  rw [← h] at h2
  have h3 := congrArg (SkeinAlgebra.augmentation Surface.torusOrientation ℂ SixthRoot.unit
    SixthRoot.unit_add_inv) h2
  have h1 : ∀ C : Set (Circle × Circle),
      SkeinAlgebra.augmentation Surface.torusOrientation ℂ SixthRoot.unit
      SixthRoot.unit_add_inv (curveClass Surface.torusOrientation ℂ SixthRoot.unit C) = 1 :=
    fun C => SkeinAlgebra.augmentation_mk _ _ _ _ _
  rw [map_sub, h1, map_ofNat] at h3
  norm_num at h3

/-! ### The once-punctured torus -/

/-- The pair `(0, 0)` labels the empty link of the punctured torus. -/
theorem puncturedTorusMulticurve_zero : puncturedTorusMulticurve 0 = ∅ :=
  Skein.puncturedTorusMulticurve_zero

/-- The link of the punctured torus labelled `(1, 0)` is the circle `x₂ = -1`. -/
theorem puncturedTorusMulticurve_one_zero :
    puncturedTorusMulticurve (1, 0) =
      {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} := by
  ext x
  show (x : Circle × Circle) ∈ torusMulticurve (1, 0) ↔ _
  rw [torusMulticurve_one_zero]
  rfl

/-- The pairs `(p, q)` and `(-p, -q)` label the same link of the punctured torus. -/
theorem puncturedTorusMulticurve_neg (v : ℤ × ℤ) :
    puncturedTorusMulticurve (-v) = puncturedTorusMulticurve v :=
  Skein.puncturedTorusMulticurve_neg v

/-- Filling in the puncture carries the link of the punctured torus labelled by `v` onto the
link of the torus labelled by `v`: the labelling of the two surfaces is the same. -/
theorem image_val_puncturedTorusMulticurve (v : ℤ × ℤ) :
    (Subtype.val : Surface.puncturedTorus → Circle × Circle) '' puncturedTorusMulticurve v =
      torusMulticurve v :=
  Skein.image_val_puncturedTorusMulticurve v

section PuncturedTorus

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **Parallel copies.**  The class of the link of the punctured torus labelled by `g` times a
coprime pair `u` is the `g`-th power of the class of the link labelled by `u`. -/
theorem curveClass_puncturedTorusMulticurve_smul {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (g : ℕ) :
    curveClass o' R A (puncturedTorusMulticurve ((g : ℤ) • u)) =
      curveClass o' R A (puncturedTorusMulticurve u) ^ g :=
  Skein.curveClass_puncturedTorusMulticurve_smul o' R A hu g

/-- **Filling in the puncture.**  The map of skein modules induced by the inclusion of the
thickened punctured torus into the thickened torus, a notion of `Skein.SkeinModule.map`, sends
the class of the link of the punctured torus labelled by `v` to the class of the link of the
torus labelled by `v`. -/
theorem map_curveClass_puncturedTorusMulticurve
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (ho : o'.Preserves o (Subtype.val : Surface.puncturedTorus → Circle × Circle)) (v : ℤ × ℤ) :
    SkeinModule.map (thickenedOrientation o') (thickenedOrientation o) R A
        (Prod.map Subtype.val id) (curveClass o' R A (puncturedTorusMulticurve v)) =
      curveClass o R A (torusMulticurve v) :=
  Skein.map_curveClass_puncturedTorusMulticurve o' R A ho v

/-- **Two curves crossing once.**  When the inclusion into the torus carries the orientation of
the punctured torus to the standard orientation of the torus,
`(1, 0) * (0, 1) = A (1, 1) + A⁻¹ (1, -1)` for the classes of the labelled links of the
punctured torus. -/
theorem curveClass_puncturedTorusMulticurve_one_zero_mul_zero_one
    (hp : o'.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle)) :
    curveClass o' R A (puncturedTorusMulticurve (1, 0)) *
        curveClass o' R A (puncturedTorusMulticurve (0, 1)) =
      (A : R) • curveClass o' R A (puncturedTorusMulticurve (1, 1)) +
        ((A⁻¹ : Rˣ) : R) • curveClass o' R A (puncturedTorusMulticurve (1, -1)) :=
  curveClass_puncturedTorusMulticurve_mul_of_det_eq_one o' R A hp (u := (1, 0)) (w := (0, 1))
    (by norm_num)

/-- **The boundary curve as a scalar.**  There is a loop `C` round the puncture whose class is
central in the skein algebra of the once-punctured torus, and such that the products of the
powers of the class of `C` and of the classes of the links labelled by the pairs `(p, q)` with
`0 < p`, or `p = 0` and `0 ≤ q`, are linearly independent and span the skein algebra: the
labelled links form a basis over the polynomials in the class of the loop round the puncture. -/
theorem exists_isPeripheralLoop_basis_puncturedTorusMulticurve :
    ∃ C : Set Surface.puncturedTorus, Surface.IsPeripheralLoop C ∧
      curveClass o' R A C ∈ Subalgebra.center R (SkeinAlgebra o' R A) ∧
      LinearIndepOn R
        (fun x : ℕ × ℤ × ℤ =>
          curveClass o' R A C ^ x.1 * curveClass o' R A (puncturedTorusMulticurve x.2))
        {x | 0 < x.2.1 ∨ (x.2.1 = 0 ∧ 0 ≤ x.2.2)} ∧
      Submodule.span R (range fun x : ℕ × ℤ × ℤ =>
        curveClass o' R A C ^ x.1 * curveClass o' R A (puncturedTorusMulticurve x.2)) = ⊤ :=
  Skein.exists_isPeripheralLoop_basis_puncturedTorusMulticurve o' R A

/-- **The loop round the puncture is not a labelled link.**  Over a nontrivial ring there is a
loop round the puncture whose class differs from the classes of all the labelled links of the
punctured torus. -/
theorem exists_isPeripheralLoop_curveClass_puncturedTorusMulticurve_ne [Nontrivial R] :
    ∃ C : Set Surface.puncturedTorus, Surface.IsPeripheralLoop C ∧
      ∀ v : ℤ × ℤ, curveClass o' R A (puncturedTorusMulticurve v) ≠ curveClass o' R A C :=
  exists_isPeripheralLoop_curveClass_ne o' R A

end PuncturedTorus

end TorusMulticurveSanity

end Skein

end
