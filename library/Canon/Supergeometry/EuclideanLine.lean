/-
Points of the super Euclidean line and of its isometry group.
-/
import Canon.Supergeometry.OddPath.Operations
import Canon.Lemmas.Supergeometry.Points

/-!
# The super Euclidean line `ℝ^{1|1}`

Everything is described through points over a superalgebra `A`: a point of `ℝ^{1|1}` is an even and
an odd element of `A`, and an isometry is a translation followed by a reflection of the odd
coordinate.

## Main definitions

* `SuperCommAlgebra.LinePoint A`: the points of `ℝ^{1|1}` over `A`.
* `SuperCommAlgebra.LineIsometry A`: the points of `Iso(ℝ^{1|1}) = ℝ^{1|1} ⋊ {±1}` over `A`,
  with its group structure and its action on `LinePoint A`.
* `Supermanifold.body a x`: the value at the point `x` of a function `a`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace SuperCommAlgebra

/-- A point over `A` of the super Euclidean line `ℝ^{1|1}`: an even element, the time, and an odd
element.

See more: stolz-teichner-supersymmetric-field-theories p.47
See more: stolz-teichner-supersymmetric-field-theories p.48
Convention: real superalgebras, as the source allows in dimension `1|1`; over the functions of a real supermanifold the body of an even function is then real, so that nothing more is asked of the time. -/
@[ext]
structure LinePoint (A : SuperCommAlgebra.{u}) : Type u where
  /-- The even coordinate. -/
  time : A
  /-- The odd coordinate. -/
  odd : A
  parity_time : A.parity time = time
  parity_odd : A.parity odd = -odd

/-- A point over `A` of the super Euclidean group `Iso(ℝ^{1|1}) = ℝ^{1|1} ⋊ Spin(1)`: a time
shift `a`, and a point `(η, s)` of the isometries of the odd line, namely an odd translation `η`
and a sign `s`; it moves `(t, θ)` to `(a + t + η s θ, η + s θ)`.

See more: stolz-teichner-supersymmetric-field-theories p.47
See more: stolz-teichner-supersymmetric-field-theories p.48
Convention: the pairing is `Γ(η ⊗ θ) = η θ`, over `ℝ` the other choice `-η θ` being this one with time reversed; the points of `Spin(1) = {±1}` over a base are the even square roots of one. -/
@[ext]
structure LineIsometry (A : SuperCommAlgebra.{u}) : Type u where
  /-- The time shift. -/
  shift : A
  /-- The odd translation and the sign. -/
  oddIsometry : OddIsometry A
  parity_shift : A.parity shift = shift

namespace LineIsometry

variable {A B : SuperCommAlgebra.{u}}

/-- The odd translation of an isometry. -/
abbrev translation (g : LineIsometry A) : A :=
  g.oddIsometry.translation

/-- The sign of an isometry, by which it multiplies the odd coordinate. -/
abbrev sign (g : LineIsometry A) : A :=
  g.oddIsometry.sign

theorem parity_cocycle (g h : OddIsometry A) :
    A.parity (g.translation * (g.sign * h.translation)) =
      g.translation * (g.sign * h.translation) := by
  rw [map_mul, map_mul, g.parity_translation, g.parity_sign, h.parity_translation, mul_neg,
    neg_mul_neg]

theorem parity_shift_zero : A.parity 0 = 0 :=
  map_zero _

theorem parity_shift_add (g h : LineIsometry A) :
    A.parity (g.shift + h.shift + g.translation * (g.sign * h.translation)) =
      g.shift + h.shift + g.translation * (g.sign * h.translation) := by
  simp only [map_add, g.parity_shift, h.parity_shift]
  rw [parity_cocycle]

theorem parity_shift_neg (g : LineIsometry A) : A.parity (-g.shift) = -g.shift := by
  rw [map_neg, g.parity_shift]

theorem parity_shift_map (f : Hom A B) (g : LineIsometry A) :
    B.parity (f g.shift) = f g.shift := by
  rw [← f.map_parity, g.parity_shift]

theorem parity_time_apply (g : LineIsometry A) (p : LinePoint A) :
    A.parity (g.shift + p.time + g.translation * (g.sign * p.odd)) =
      g.shift + p.time + g.translation * (g.sign * p.odd) := by
  simp only [map_add, map_mul, g.parity_shift, p.parity_time, translation, sign,
    g.oddIsometry.parity_translation, g.oddIsometry.parity_sign, p.parity_odd, mul_neg, neg_mul,
    neg_neg]

theorem parity_odd_apply (g : LineIsometry A) (p : LinePoint A) :
    A.parity (g.translation + g.sign * p.odd) = -(g.translation + g.sign * p.odd) := by
  simp only [map_add, map_mul, translation, sign, g.oddIsometry.parity_translation,
    g.oddIsometry.parity_sign, p.parity_odd, mul_neg, neg_add]

instance : One (LineIsometry A) := ⟨⟨0, 1, parity_shift_zero⟩⟩

instance : Mul (LineIsometry A) :=
  ⟨fun g h => ⟨g.shift + h.shift + g.translation * (g.sign * h.translation),
    g.oddIsometry * h.oddIsometry, parity_shift_add g h⟩⟩

instance : Inv (LineIsometry A) :=
  ⟨fun g => ⟨-g.shift, g.oddIsometry⁻¹, parity_shift_neg g⟩⟩

@[simp] theorem shift_one : (1 : LineIsometry A).shift = 0 := rfl
@[simp] theorem oddIsometry_one : (1 : LineIsometry A).oddIsometry = 1 := rfl
@[simp] theorem shift_mul (g h : LineIsometry A) :
    (g * h).shift = g.shift + h.shift + g.translation * (g.sign * h.translation) := rfl
@[simp] theorem oddIsometry_mul (g h : LineIsometry A) :
    (g * h).oddIsometry = g.oddIsometry * h.oddIsometry := rfl
@[simp] theorem shift_inv (g : LineIsometry A) : g⁻¹.shift = -g.shift := rfl
@[simp] theorem oddIsometry_inv (g : LineIsometry A) : g⁻¹.oddIsometry = g.oddIsometry⁻¹ := rfl

/-- The group structure of the super Euclidean group on points: the product of
`(a, η, s)` and `(b, η', s')` is `(a + b + η s η', η + s η', s s')`, the semidirect product with
the sign of the group `(a, η) (b, η') = (a + b + η η', η + η')`.

See more: stolz-teichner-supersymmetric-field-theories p.47 -/
instance group : Group (LineIsometry A) where
  mul_assoc g h k := by
    refine LineIsometry.ext ?_ (mul_assoc _ _ _)
    have e : g.sign * h.translation * (g.sign * h.sign * k.translation) =
        h.translation * (h.sign * k.translation) := by
      have c : ∀ b, g.sign * b = b * g.sign := fun b => A.even_comm _ b g.oddIsometry.parity_sign
      rw [c h.translation, mul_assoc, ← mul_assoc g.sign, ← mul_assoc g.sign,
        g.oddIsometry.sign_mul_sign, one_mul]
    simp only [shift_mul, translation, sign, oddIsometry_mul, OddIsometry.translation_mul,
      OddIsometry.sign_mul] at e ⊢
    rw [add_mul, e, mul_add, mul_add, mul_assoc g.oddIsometry.sign h.oddIsometry.sign]
    abel
  one_mul g := LineIsometry.ext (by simp [translation, sign]) (one_mul _)
  mul_one g := LineIsometry.ext (by simp [translation, sign]) (mul_one _)
  inv_mul_cancel g := by
    refine LineIsometry.ext ?_ (inv_mul_cancel _)
    have hm := congrArg OddIsometry.translation (inv_mul_cancel g.oddIsometry)
    rw [OddIsometry.translation_mul, OddIsometry.translation_one, add_comm,
      add_eq_zero_iff_eq_neg] at hm
    simp only [shift_mul, shift_inv, translation, sign, oddIsometry_inv, shift_one, hm, mul_neg,
      OddIsometry.translation_mul_self, neg_add_cancel, neg_zero, add_zero]

/-- The reflection `(t, θ) ↦ (t, s θ)`. -/
def reflection (s : A) (hs : A.parity s = s) (hss : s * s = 1) : LineIsometry A :=
  ⟨0, OddIsometry.ofParts s 0 hs hss (by simp), parity_shift_zero⟩

/-- An isometry carried along a homomorphism of superalgebras. -/
def map (f : Hom A B) (g : LineIsometry A) : LineIsometry B :=
  ⟨f g.shift, g.oddIsometry.map f, parity_shift_map f g⟩

/-- The image of a point under an isometry. -/
def apply (g : LineIsometry A) (p : LinePoint A) : LinePoint A where
  time := g.shift + p.time + g.translation * (g.sign * p.odd)
  odd := g.translation + g.sign * p.odd
  parity_time := parity_time_apply g p
  parity_odd := parity_odd_apply g p

theorem apply_one (p : LinePoint A) : (1 : LineIsometry A).apply p = p :=
  LinePoint.ext (by simp [apply, translation, sign]) (by simp [apply, translation, sign])

theorem apply_mul (g h : LineIsometry A) (p : LinePoint A) :
    (g * h).apply p = g.apply (h.apply p) := by
  have e : g.sign * h.translation * (g.sign * h.sign * p.odd) =
      h.translation * (h.sign * p.odd) := by
    rw [A.even_comm _ h.translation g.oddIsometry.parity_sign, mul_assoc, ← mul_assoc g.sign,
      ← mul_assoc g.sign, g.oddIsometry.sign_mul_sign, one_mul]
  simp only [translation, sign] at e
  refine LinePoint.ext ?_ ?_ <;>
    simp only [apply, translation, sign, shift_mul, oddIsometry_mul, OddIsometry.translation_mul,
      OddIsometry.sign_mul]
  · rw [add_mul, e, mul_add, mul_add, mul_assoc g.oddIsometry.sign h.oddIsometry.sign]
    abel
  · rw [mul_add, mul_assoc]
    abel

end LineIsometry

theorem LinePoint.parity_time_map {A B : SuperCommAlgebra.{u}} (f : Hom A B) (p : LinePoint A) :
    B.parity (f p.time) = f p.time := by
  rw [← f.map_parity, p.parity_time]

theorem LinePoint.parity_odd_map {A B : SuperCommAlgebra.{u}} (f : Hom A B) (p : LinePoint A) :
    B.parity (f p.odd) = -f p.odd := by
  rw [← f.map_parity, p.parity_odd, map_neg]

/-- A point carried along a homomorphism of superalgebras. -/
def LinePoint.map {A B : SuperCommAlgebra.{u}} (f : Hom A B) (p : LinePoint A) : LinePoint B where
  time := f p.time
  odd := f p.odd
  parity_time := parity_time_map f p
  parity_odd := parity_odd_map f p

theorem LineIsometry.map_apply {A B : SuperCommAlgebra.{u}} (f : Hom A B) (g : LineIsometry A)
    (p : LinePoint A) : (g.apply p).map f = (g.map f).apply (p.map f) := by
  refine LinePoint.ext ?_ ?_ <;>
    simp [LinePoint.map, LineIsometry.apply, LineIsometry.map, LineIsometry.translation,
      LineIsometry.sign, OddIsometry.map, map_add, map_mul]

end SuperCommAlgebra

namespace Supermanifold

/-- The value at a point of a function: the augmentation of its expansion in a chart around the
point. -/
def body {S : Supermanifold.{u}} (a : S.functions ⊤) (x : S.space) : ℝ :=
  ExteriorAlgebra.algebraMapInv
    (S.chartEval x (S.mem_chartDomain x) (V := ⊤) trivial a)

theorem onGlobal_comp {L M N : Supermanifold.{u}} (g : Hom M N) (f : Hom L M)
    (a : N.functions ⊤) : (g.comp f).onGlobal a = f.onGlobal (g.onGlobal a) := by
  change L.restrict _ ((f.pullback _) (g.pullback ⊤ a)) =
    L.restrict _ (f.pullback ⊤ (M.restrict _ (g.pullback ⊤ a)))
  rw [f.pullback_restrict, L.restrict_restrict]

end Supermanifold

end
