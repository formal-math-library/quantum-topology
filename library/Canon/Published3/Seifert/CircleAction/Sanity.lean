import Canon.Knot.Torus
import Canon.Lemmas.FurtherTheory.SeifertInvariants.WeightedSphere
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Lemmas.Links3.Seifert.SphereFibres
import Canon.Lemmas.Manifold3.SeifertFibred.TubeModel
import Canon.Manifold3.SeifertInvariants
import Canon.Published3.Seifert.CircleAction

/-!
# Tests for circle actions with Seifert fibres for orbits

The solid torus: the orbits of the action of type `(p, q)` are the fibres of the fibred solid torus
(`orbitRel_solidTorusAction`), the action is continuous, and for coprime `p`, `q` a point off the
core has trivial stabiliser and a point of the core one of order `|q|`
(`stabilizer_solidTorusAction`, `ncard_stabilizer_core`).

The 3-sphere: the fibration of type `(a, b)` makes it the union of two fibred solid tori of types
`(a, b)` and `(b, a)` (`exists_solidTori_sphereFibration`), the torus knot `T(b, a)` is a fibre
(`carrier_torusKnot_mem_classes`), for `a = b = 1` the fibres are the intersections with complex
lines (`sphereFibres_one_one_iff`), for `b = 0` the partition has points for classes
(`not_exists_fibres_eq_sphereFibres_one_zero`), and the Seifert invariants are those of the
literature (`hasInvariants_sphereFibration`).
-/

namespace Published3.Seifert.CircleActionSanity

open Manifold3 Metric Set
open scoped Topology

/-! ### The circle action on the solid torus -/

/-- The orbits of the circle action of type `(p, q)` are the fibres of the fibred solid torus of
type `(p, q)`. -/
theorem orbitRel_solidTorusAction (p q : ℤ) :
    let _ := solidTorusAction p q
    MulAction.orbitRel Circle (closedBall (0 : ℂ) 1 × Circle) = fibredSolidTorus p q := by
  intro _
  ext x y
  refine ⟨fun ⟨θ, h⟩ => (fibredSolidTorus p q).symm ⟨θ, ?_, ?_⟩, fun h => ?_⟩
  · exact (congrArg (fun a : closedBall (0 : ℂ) 1 × Circle => (a.1 : ℂ)) h).symm
  · exact (congrArg Prod.snd h).symm
  · obtain ⟨θ, h₁, h₂⟩ := (fibredSolidTorus p q).symm h
    exact ⟨θ, Prod.ext (Subtype.ext h₁.symm) h₂.symm⟩

/-- In type `(1, 2)` the imaginary unit turns the disc through a quarter and the circle through a
half turn. -/
theorem solidTorusAction_one_two (x : closedBall (0 : ℂ) 1 × Circle) {θ : Circle}
    (hθ : (θ : ℂ) = Complex.I) :
    let _ := solidTorusAction 1 2
    ((θ • x).1 : ℂ) = Complex.I * (x.1 : ℂ) ∧ ((θ • x).2 : ℂ) = -(x.2 : ℂ) := by
  constructor
  · change ((θ ^ (1 : ℤ) : Circle) : ℂ) * (x.1 : ℂ) = _
    rw [zpow_one, hθ]
  · change ((θ ^ (2 : ℤ) * x.2 : Circle) : ℂ) = _
    rw [Circle.coe_mul, Circle.coe_zpow, hθ]
    norm_num

/-- The circle action is continuous. -/
theorem continuous_solidTorusAction (p q : ℤ) :
    let _ := solidTorusAction p q
    Continuous fun a : Circle × (closedBall (0 : ℂ) 1 × Circle) => a.1 • a.2 :=
  continuous_solidTorusAct p q

/-- For coprime `p` and `q` the action is free off the core of the solid torus. -/
theorem stabilizer_solidTorusAction {p q : ℤ} (hpq : IsCoprime p q)
    {x : closedBall (0 : ℂ) 1 × Circle} (hx : (x.1 : ℂ) ≠ 0) :
    let _ := solidTorusAction p q
    MulAction.stabilizer Circle x = ⊥ := by
  intro _
  rw [eq_bot_iff]
  intro θ (hθ : solidTorusAct p q θ x = x)
  exact solidTorusAct_injective hpq hx (hθ.trans (solidTorusAct_one p q x).symm)

/-- The stabiliser of a point of the core has `|q|` elements: the core is an exceptional orbit of
multiplicity `|q|`. -/
theorem ncard_stabilizer_core {p q : ℤ} (hq : q ≠ 0) (w : Circle) :
    let _ := solidTorusAction p q
    (MulAction.stabilizer Circle
      ((⟨0, by simp⟩, w) : closedBall (0 : ℂ) 1 × Circle) : Set Circle).ncard = q.natAbs := by
  intro _
  rw [← ncard_zpow_eq_one hq]
  congr 1
  ext θ
  change ((⟨(θ ^ p : Circle) * 0, _⟩, θ ^ q * w) : closedBall (0 : ℂ) 1 × Circle) = _ ↔ θ ^ q = 1
  simp

/-! ### The fibrations of the 3-sphere -/

/-- The 3-sphere with the fibration of type `(a, b)` is the union of two solid tori, one a fibred
solid torus of type `(a, b)` and the other one of type `(b, a)`. -/
theorem exists_solidTori_sphereFibration {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ∃ (V W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (eV : V ≃ₜ closedBall (0 : ℂ) 1 × Circle) (eW : W ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      V ∪ W = univ ∧
        (sphereFibration a b hab ha hb).fibres.comap Subtype.val =
          (fibredSolidTorus a b).comap eV ∧
        (sphereFibration a b hab ha hb).fibres.comap Subtype.val =
          (fibredSolidTorus b a).comap eW := by
  obtain ⟨S, hS, V, W, eV, eW, hVW, hV, hW⟩ := exists_seifertFibration_sphere_solidTori hab ha hb
  have h : S.fibres = (sphereFibration a b hab ha hb).fibres := Setoid.ext hS
  refine ⟨V, W, eV, eW, hVW, ?_, ?_⟩
  · rw [← h]
    exact Setoid.ext hV
  · rw [← h]
    exact Setoid.ext hW

/-- The circles `u = 0` and `v = 0` are fibres of each of the fibrations of the 3-sphere. -/
theorem axes_mem_classes {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    {x | x.1 0 = 0 ∧ x.1 1 = 0} ∈ (sphereFibration a b hab ha hb).fibres.classes ∧
      {x | x.1 2 = 0 ∧ x.1 3 = 0} ∈ (sphereFibration a b hab ha hb).fibres.classes := by
  have h : ∀ {n : ℤ} {v w : ℂ}, n ≠ 0 → ‖v‖ = 1 → ‖w‖ = 1 →
      ∃ θ : Circle, w = (θ ^ n : Circle) * v := fun {n v w} hn hv hw => by
      obtain ⟨c, rfl⟩ : ∃ c : Circle, (c : ℂ) = v := ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, rfl⟩
      obtain ⟨d, rfl⟩ : ∃ d : Circle, (d : ℂ) = w := ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩
      obtain ⟨θ, hθ⟩ := exists_zpow_eq hn (d / c)
      exact ⟨θ, by rw [hθ, ← Circle.coe_mul, div_mul_cancel]⟩
  constructor
  · refine ⟨WeightedAction.ofCoord 0 1 (by simp), Set.ext fun y => ?_⟩
    have hy := WeightedAction.norm_sq_add_norm_sq y
    refine (Complex.ext_iff (z := WeightedAction.fstCoord y) (w := 0)).symm.trans ⟨fun h₀ => ?_, ?_⟩
    · obtain ⟨θ, hθ⟩ := h hb (w := 1) (by simpa [h₀, pow_eq_one_iff_of_nonneg] using hy) (by simp)
      exact (show WeightedAction.IsOrbit a b y _ from ⟨θ, by simp [h₀], by simpa using hθ⟩)
    · rintro (⟨θ, h₁, -⟩ : WeightedAction.IsOrbit a b y _)
      exact (mul_eq_zero.1 (h₁.symm.trans (by simp))).resolve_left (Circle.coe_ne_zero _)
  · refine ⟨WeightedAction.ofCoord 1 0 (by simp), Set.ext fun y => ?_⟩
    have hy := WeightedAction.norm_sq_add_norm_sq y
    refine (Complex.ext_iff (z := WeightedAction.sndCoord y) (w := 0)).symm.trans ⟨fun h₀ => ?_, ?_⟩
    · obtain ⟨θ, hθ⟩ := h ha (w := 1) (by simpa [h₀, pow_eq_one_iff_of_nonneg] using hy) (by simp)
      exact (show WeightedAction.IsOrbit a b y _ from ⟨θ, by simpa using hθ, by simp [h₀]⟩)
    · rintro (⟨θ, -, h₁⟩ : WeightedAction.IsOrbit a b y _)
      exact (mul_eq_zero.1 (h₁.symm.trans (by simp))).resolve_left (Circle.coe_ne_zero _)

/-- The torus knot `T(b, a)` is a fibre of the fibration of type `(a, b)` of the 3-sphere. -/
theorem carrier_torusKnot_mem_classes {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Int.gcd b a = 1) :
    (Knot.torusKnot b a h).carrier ∈ (sphereFibration a b hab ha hb).fibres.classes := by
  have hK : ∀ t : ℝ,
      WeightedAction.fstCoord (Knot.torusKnot b a h 0 t) =
        ((Circle.exp t ^ a : Circle) : ℂ) * ((1 / √2 : ℝ) : ℂ) ∧
      WeightedAction.sndCoord (Knot.torusKnot b a h 0 t) =
        ((Circle.exp t ^ b : Circle) : ℂ) * ((1 / √2 : ℝ) : ℂ) := fun t => by
    have e : ∀ n : ℤ, ((Circle.exp t ^ n : Circle) : ℂ) = ⟨Real.cos (n * t), Real.sin (n * t)⟩ :=
      fun n => by
        rw [← Circle.exp_zsmul, zsmul_eq_mul, Circle.coe_exp, ← Complex.exp_ofReal_mul_I_re,
          ← Complex.exp_ofReal_mul_I_im]
    simp only [WeightedAction.fstCoord, WeightedAction.sndCoord, Knot.coe_torusKnot, e]
    generalize (1 / √2 : ℝ) = r
    constructor <;> apply Complex.ext <;> simp [Knot.torusPoint, mul_comm]
  have hr : ∀ t, WeightedAction.IsOrbit a b (Knot.torusKnot b a h 0 0) (Knot.torusKnot b a h 0 t) :=
    fun t => ⟨Circle.exp t, by simp [(hK t).1, (hK 0).1], by simp [(hK t).2, (hK 0).2]⟩
  refine ⟨Knot.torusKnot b a h 0 0, Set.ext fun y => ?_⟩
  simp only [Knot.Link.carrier, mem_iUnion, mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨i, t, rfl⟩
    obtain rfl := Subsingleton.elim i 0
    exact (sphereFibres a b).symm (hr t)
  · intro hy
    obtain ⟨θ, h₁, h₂⟩ : WeightedAction.IsOrbit a b _ _ := (sphereFibres a b).symm hy
    obtain ⟨t, rfl⟩ := Circle.exp_surjective θ
    exact ⟨0, t, WeightedAction.ext_coord (by simp [h₁, (hK t).1, (hK 0).1])
      (by simp [h₂, (hK t).2, (hK 0).2])⟩

/-- In the Hopf fibration, of type `(1, 1)`, two points of the 3-sphere lie on one fibre exactly
when they lie on one complex line through the origin. -/
theorem sphereFibres_one_one_iff (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereFibres 1 1 x y ↔
      (⟨x.1 0, x.1 1⟩ : ℂ) * ⟨y.1 2, y.1 3⟩ = (⟨y.1 0, y.1 1⟩ : ℂ) * ⟨x.1 2, x.1 3⟩ := by
  constructor
  · rintro ⟨θ, h₁, h₂⟩
    rw [h₁, h₂]
    ring
  · intro h
    have hx := WeightedAction.norm_sq_add_norm_sq x
    have hy := WeightedAction.norm_sq_add_norm_sq y
    change WeightedAction.IsOrbit 1 1 x y
    simp only [WeightedAction.IsOrbit, WeightedAction.fstCoord, WeightedAction.sndCoord] at hx hy ⊢
    generalize (⟨x.1 0, x.1 1⟩ : ℂ) = a at *
    generalize (⟨x.1 2, x.1 3⟩ : ℂ) = b at *
    generalize (⟨y.1 0, y.1 1⟩ : ℂ) = c at *
    generalize (⟨y.1 2, y.1 3⟩ : ℂ) = d at *
    have hab : starRingEnd ℂ a * a + starRingEnd ℂ b * b = 1 := by
      rw [Complex.conj_mul', Complex.conj_mul']
      exact_mod_cast hx
    have h₁ : c = (starRingEnd ℂ a * c + starRingEnd ℂ b * d) * a := by
      linear_combination (-c) * hab - starRingEnd ℂ b * h
    have h₂ : d = (starRingEnd ℂ a * c + starRingEnd ℂ b * d) * b := by
      linear_combination (-d) * hab + starRingEnd ℂ a * h
    generalize starRingEnd ℂ a * c + starRingEnd ℂ b * d = θ at h₁ h₂
    have hθ : ‖θ‖ = 1 := by
      rw [h₁, h₂, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, hx, mul_one] at hy
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg θ) two_ne_zero).1 hy
    obtain ⟨η, rfl⟩ : ∃ η : Circle, (η : ℂ) = θ := ⟨⟨θ, mem_sphere_zero_iff_norm.2 hθ⟩, rfl⟩
    exact ⟨η, by rw [zpow_one]; exact h₁, by rw [zpow_one]; exact h₂⟩

/-- For `b = 0` the points with `u = 0` are classes by themselves, so that the partition of type
`(1, 0)` is none of a Seifert fibration. -/
theorem not_exists_fibres_eq_sphereFibres_one_zero :
    ¬ ∃ S : SeifertFibration (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      S.fibres = sphereFibres 1 0 := by
  rintro ⟨S, hS⟩
  have hx : ({WeightedAction.ofCoord 0 1 (by simp)} : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      ∈ S.fibres.classes := by
    rw [hS]
    refine ⟨WeightedAction.ofCoord 0 1 (by simp), Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
    · rintro rfl
      exact (sphereFibres 1 0).refl _
    · obtain ⟨θ, h₁, h₂⟩ : WeightedAction.IsOrbit 1 0 _ _ := (sphereFibres 1 0).symm hy
      exact WeightedAction.ext_coord (by simp [h₁]) (by simp [h₂])
  obtain ⟨g⟩ := S.isCircle _ hx
  have := g.symm.injective.subsingleton
  have h : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ (Subsingleton.elim _ _)
  norm_num at h

/-- The Seifert invariants of the fibration of type `(a, b)` of the 3-sphere: the base is the
2-sphere and there are two exceptional fibres, of multiplicities `b` and `a`. -/
theorem hasInvariants_sphereFibration {a b : ℕ} (hab : IsCoprime (a : ℤ) b) (ha : 2 ≤ a)
    (hb : 2 ≤ b) {x y : ℤ} (hxy : x * a + y * b = 1) :
    (sphereFibration a b hab (by omega) (by omega)).HasInvariants (Manifold.sphereOrientation 3)
      ⟨0, true, 0, {(b, x), (a, y)}⟩ := by
  have h := WeightedAction.hasInvariants (S := sphereFibration a b hab (by omega) (by omega))
    (fun _ _ => Iff.rfl) (Nat.isCoprime_iff_coprime.1 hab) (by omega) (by omega) hxy
  simpa [Multiset.filter_singleton, show a ≠ 1 by omega, show b ≠ 1 by omega] using h

/-- The fibres of type `(a, b)` of the 3-sphere are the orbits of the circle action with the
exponents `a` and `b` on the unit sphere of `ℂ²`. -/
theorem sphereFibres_iff_exists_circleAction (a b : ℤ)
    {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {z w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hz₀ : z.1 0 = ⟨x.1 0, x.1 1⟩) (hz₁ : z.1 1 = ⟨x.1 2, x.1 3⟩) (hw₀ : w.1 0 = ⟨y.1 0, y.1 1⟩)
    (hw₁ : w.1 1 = ⟨y.1 2, y.1 3⟩) :
    sphereFibres a b x y ↔ ∃ θ : Circle, Published2.ThreeSphere.circleAction a b θ z = w :=
  sphereFibres_iff_circleAction a b hz₀ hz₁ hw₀ hw₁

end Published3.Seifert.CircleActionSanity
