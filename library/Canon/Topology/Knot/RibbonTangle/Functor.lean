import Canon.Topology.Knot.RibbonTangle
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set Topology CategoryTheory MonoidalCategory Limits ModularFunctor ModularFunctor.LabelSet
open scoped TensorProduct unitInterval

noncomputable section

universe u v w w₁ w₂ w₃

variable {M : Type u} [TopologicalSpace M] {ι : Type v}

structure TangleFunctor {D : Type w} [Category.{w₂} D] [MonoidalCategory D] [RightRigidCategory D]
    [Preadditive D] [HasBinaryBiproducts D] {C : Type w₁} [Category.{w₃} C] [MonoidalCategory C]
    (Tang : RibbonTangleCategory D C) where
  toFunctor : C ⥤ D
  [monoidal : toFunctor.Monoidal]
  obj_down : ∀ a, toFunctor.obj (Tang.obj [(a, false)]) ≅ a
  obj_up : ∀ a, toFunctor.obj (Tang.obj [(a, true)]) ≅ aᘁ
  map_cabling : ∀ (T : RibbonTangle D) (j : Fin T.annuli) (a b : D) (T' : RibbonTangle D)
    (hx : T'.source = T.source) (hy : T'.target = T.target), T.label (.inr j) = a ⊗ b →
    T.IsCabling j a b T' →
      toFunctor.map (Tang.toHom T) = eqToHom (congrArg (toFunctor.obj ∘ Tang.obj) hx.symm) ≫
        toFunctor.map (Tang.toHom T') ≫ eqToHom (congrArg (toFunctor.obj ∘ Tang.obj) hy)
  map_biprod : ∀ (T : RibbonTangle D) (j : Fin T.annuli) (a b : D), T.label (.inr j) = (a ⊞ b) →
    toFunctor.map (Tang.toHom T) =
      (toFunctor.map (Tang.toHom (T.relabel j a)) :
        toFunctor.obj (Tang.obj T.source) ⟶ toFunctor.obj (Tang.obj T.target)) +
      (toFunctor.map (Tang.toHom (T.relabel j b)) :
        toFunctor.obj (Tang.obj T.source) ⟶ toFunctor.obj (Tang.obj T.target))
  map_deletion : ∀ (T : RibbonTangle D) (j : Fin T.annuli) (T' : RibbonTangle D)
    (hx : T'.source = T.source) (hy : T'.target = T.target), T.label (.inr j) = 𝟙_ D →
    T.IsDeletion j T' →
      toFunctor.map (Tang.toHom T) = eqToHom (congrArg (toFunctor.obj ∘ Tang.obj) hx.symm) ≫
        toFunctor.map (Tang.toHom T') ≫ eqToHom (congrArg (toFunctor.obj ∘ Tang.obj) hy)

attribute [instance] TangleFunctor.monoidal


namespace RibbonTangle

def dropMarked {α : Type*} : List α → List Bool → List α
  | [], _ => []
  | p :: x, [] => p :: x
  | _ :: x, true :: m => dropMarked x m
  | p :: x, false :: m => p :: dropMarked x m

end RibbonTangle

namespace TangleFunctor

def readEnds {D : Type w} [Category.{w₂} D] [MonoidalCategory D] [RightRigidCategory D] :
    List (D × Bool) → D
  | [] => 𝟙_ D
  | p :: x => (if p.2 then p.1ᘁ else p.1) ⊗ readEnds x

def unitDualIso {D : Type w} [Category.{w₂} D] [MonoidalCategory D] [RightRigidCategory D] :
    @HasRightDual.rightDual D _ _ (𝟙_ D) (RightRigidCategory.rightDual _) ≅ 𝟙_ D :=
  rightDualIso (@HasRightDual.exact _ _ _ _ (RightRigidCategory.rightDual (𝟙_ D))) exactPairingUnit

def unitEndIso {D : Type w} [Category.{w₂} D] [MonoidalCategory D] [RightRigidCategory D] :
    ∀ (p : D × Bool), p.1 = 𝟙_ D → ((if p.2 then p.1ᘁ else p.1) ≅ 𝟙_ D)
  | (_, true), h => eqToIso (by rw [h]; rfl) ≪≫ unitDualIso
  | (_, false), h => eqToIso h

def dropIso {D : Type w} [Category.{w₂} D] [MonoidalCategory D] [RightRigidCategory D] :
    ∀ (x : List (D × Bool)) (m : List Bool),
      (∀ (i : ℕ) (hi : i < x.length) (hm : i < m.length), m[i] = true → x[i].1 = 𝟙_ D) →
      (readEnds x ≅ readEnds (RibbonTangle.dropMarked x m))
  | [], _, _ => Iso.refl _
  | _ :: _, [], _ => Iso.refl _
  | (a, d) :: x, true :: m, h =>
    (unitEndIso (a, d) (h 0 (Nat.succ_pos _) (Nat.succ_pos _) rfl) ⊗ᵢ
      dropIso x m fun i hi hm hmi => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hm) hmi) ≪≫
      λ_ _
  | (_, _) :: x, false :: m, h =>
    Iso.refl _ ⊗ᵢ
      dropIso x m fun i hi hm hmi => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hm) hmi

end TangleFunctor


namespace RibbonTangle

def IsComponentDeletion {Lab : Type w} (T : RibbonTangle Lab) (c : Fin T.bands ⊕ Fin T.annuli)
    (T' : RibbonTangle Lab) : Prop :=
  match c with
  | .inl b => ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      (∀ p : ℝ × ℝ, 0 < fderiv ℝ f p (1, 0)) ∧
      T'.IsAssembledFrom (flagMap (fun p => (f (p.1, p.2.2), p.2.1, p.2.2)) ''
        ⋃ (c') (_ : c' ≠ .inl b), T.flagsOf c')
  | .inr j => T.IsDeletion j T'

end RibbonTangle

namespace TangleFunctor

variable {D : Type w} [Category.{w₂} D] [MonoidalCategory D] [RightRigidCategory D]
  [Preadditive D] [HasBinaryBiproducts D] {C : Type w₁} [Category.{w₃} C] [MonoidalCategory C]
  {Tang : RibbonTangleCategory D C}

def objIso (F : TangleFunctor Tang) :
    ∀ x : List (D × Bool), F.toFunctor.obj (Tang.obj x) ≅ readEnds x
  | [] => F.toFunctor.mapIso Tang.unit.symm ≪≫ (Functor.Monoidal.εIso F.toFunctor).symm
  | (a, d) :: x =>
    F.toFunctor.mapIso (Tang.μ [(a, d)] x).symm ≪≫ (Functor.Monoidal.μIso F.toFunctor _ _).symm ≪≫
      ((match d with
        | true => F.obj_up a
        | false => F.obj_down a) ⊗ᵢ objIso F x)

def MapBandDeletion (F : TangleFunctor Tang) : Prop :=
  ∀ (T : RibbonTangle D) (b : Fin T.bands) (T' : RibbonTangle D) (ms mt : List Bool)
    (hs₁ : ∀ (i : ℕ) (hi : i < T.source.length) (hm : i < ms.length), ms[i] = true →
      T.source[i].1 = 𝟙_ D)
    (ht₁ : ∀ (i : ℕ) (hi : i < T.target.length) (hm : i < mt.length), mt[i] = true →
      T.target[i].1 = 𝟙_ D)
    (hs : T'.source = RibbonTangle.dropMarked T.source ms)
    (ht : T'.target = RibbonTangle.dropMarked T.target mt),
    T.label (.inl b) = 𝟙_ D →
    (∀ k : Fin T.source.length, ms[(k : ℕ)]? = some true ↔ ∃ e, T.slot (b, e) = .inl k) →
    (∀ k : Fin T.target.length, mt[(k : ℕ)]? = some true ↔ ∃ e, T.slot (b, e) = .inr k) →
    T.IsComponentDeletion (.inl b) T' →
      F.toFunctor.map (Tang.toHom T) =
        (objIso F _).hom ≫ (dropIso _ ms hs₁).hom ≫ eqToHom (congrArg readEnds hs.symm) ≫
          (objIso F _).inv ≫ F.toFunctor.map (Tang.toHom T') ≫ (objIso F _).hom ≫
          eqToHom (congrArg readEnds ht) ≫ (dropIso _ mt ht₁).inv ≫ (objIso F _).inv

end TangleFunctor


namespace RibbonTangle

/-- The offset `w(s) = (s - 1/2)/2` of the point with transverse parameter `s` from the core of a
standard ribbon end: `ribbonEnd k up h s` is `(k ± w(s), 0, h)`, with `+` when the band points
upwards there.

See more: V. G. Turaev, Quantum Invariants of Knots and 3-Manifolds (1994), chapter I;
N. Reshetikhin and V. Turaev, Ribbon graphs and their invariants,
Comm. Math. Phys. 127 (1990). -/
def stdOffset (s : ℝ) : ℝ := (s - 1 / 2) / 2

/-- The standard cup: the band `(t, s) ↦ p` that turns by half a turn (the angle `π`), in the
plane `y = 0`, from slot `0` of the top level, entered downwards, to slot `1` of the top level,
left upwards. With `u(t) = Real.smoothTransition (2t - 1/2)` (`0` for `t ≤ 1/4`, `1` for
`t ≥ 3/4`), `α(t) = π u(t)`, `λ(t) = t (1 - u(t)) + (1 - t) u(t)` and `r(s) = 1/2 + w(s)`,
`w = stdOffset`:
`p = (1/2 - r(s) cos α(t), 0, 1 - λ(t) - (r(s)/2) sin α(t))`.
For `t ≤ 1/4` this is `(-w(s), 0, 1 - t)`, the end `ribbonEnd 0 false (1 - t) s`, and for
`t ≥ 3/4` it is `(1 + w(s), 0, t)`, the end `ribbonEnd 1 true t s`: the band is exactly straight
near both ends, as the field `straight` of `RibbonTangle` asks. The same formula is smooth on
`ℝ × ℝ`, with injective derivative wherever `s ≥ 0`, and the band stays strictly between the
levels except at its two ends.

Conventions: the end `t = 0` sits at slot `0` (`x = 0`) and points downwards, the end `t = 1`
sits at slot `1` (`x = 1`) and points upwards, matching the target `[(a, false), (a, true)]` of
`RibbonTangleFunctor.map_cup`; the band lies in the plane `y = 0` and its preferred side, the one
into which `∂p/∂t × ∂p/∂s` points, is the front `y > 0` at every point of the band.
The explicit parametrisation is the library's own choice of a representative of the generator
(the cup is defined in the sources up to isotopy only).

See more: V. G. Turaev, Quantum Invariants of Knots and 3-Manifolds (1994), chapter I;
N. Reshetikhin and V. Turaev, Ribbon graphs and their invariants,
Comm. Math. Phys. 127 (1990). -/
def stdCupPoint (p : I × I) : ℝ × ℝ × ℝ :=
  (1 / 2 - (1 / 2 + stdOffset p.2) *
      Real.cos (Real.pi * Real.smoothTransition (2 * (p.1 : ℝ) - 1 / 2)), 0,
    1 - ((p.1 : ℝ) * (1 - Real.smoothTransition (2 * (p.1 : ℝ) - 1 / 2)) +
        (1 - (p.1 : ℝ)) * Real.smoothTransition (2 * (p.1 : ℝ) - 1 / 2)) -
      (1 / 2 + stdOffset p.2) / 2 *
        Real.sin (Real.pi * Real.smoothTransition (2 * (p.1 : ℝ) - 1 / 2)))

/-- `T` is the standard cup: it has one band and no annulus, and its band is `stdCupPoint`.

Conventions: as for `stdCupPoint`; the test is read with source `[]` and target
`[(a, false), (a, true)]` in `RibbonTangleFunctor.map_cup`. The explicit parametrisation is the
library's own choice of a representative of the generator.

Original citation: Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: Brochier, Virtual tangles and fiber functors, arXiv:1602.03080, Definition 1.2; Theorem 1.3
(after Reshetikhin and Turaev, 1990). -/
def IsStdCup {Lab : Type w} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = stdCupPoint p

/-- The standard cap: the standard cup reflected in the height, `z ↦ 1 - z`, and in the vertical
plane `x = 1/2`, `x ↦ 1 - x`, with both parameters reversed by `σ = unitInterval.symm`:
if `stdCupPoint (σ t, σ s) = (x, 0, z)` then `stdCapPoint (t, s) = (1 - x, 0, 1 - z)`.
For `t ≤ 1/4` it is `(w(s), 0, t)`, the end `ribbonEnd 0 true t s`, and for `t ≥ 3/4` it is
`(1 - w(s), 0, 1 - t)`, the end `ribbonEnd 1 false (1 - t) s`: straight near both ends.

Conventions: the end `t = 0` sits at slot `0` (`x = 0`) of the bottom level and points upwards
into the slab, the end `t = 1` sits at slot `1` (`x = 1`) of the bottom level and points
downwards, matching the source `[(a, true), (a, false)]` of `RibbonTangleFunctor.map_cap`; the band
lies in the plane `y = 0` and its preferred side is the front `y > 0` at every point of the band,
as for `ribbonEnd` (the two reflections and the two reversals together keep the side). The
explicit parametrisation is the library's own choice of a representative of the generator.

Original citation: Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: Brochier, Virtual tangles and fiber functors, arXiv:1602.03080, Definition 1.2; Theorem 1.3
(after Reshetikhin and Turaev, 1990). -/
def stdCapPoint (p : I × I) : ℝ × ℝ × ℝ :=
  (1 - (stdCupPoint (σ p.1, σ p.2)).1, 0, 1 - (stdCupPoint (σ p.1, σ p.2)).2.2)

/-- `T` is the standard cap: it has one band and no annulus, and its band is `stdCapPoint`.

Conventions: as for `stdCapPoint`; the test is read with source `[(a, true), (a, false)]` and
target `[]` in `RibbonTangleFunctor.map_cap`. The explicit parametrisation is the library's own
choice of a representative of the generator.

Original citation: Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: Brochier, Virtual tangles and fiber functors, arXiv:1602.03080, Definition 1.2; Theorem 1.3
(after Reshetikhin and Turaev, 1990). -/
def IsStdCap {Lab : Type w} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = stdCapPoint p


/-- The height in the slab of the point at core parameter `t` of a strand of the standard crossing
directed by `d`: `t` for a strand directed upwards (`d = true`, its `t = 0` end on the bottom level)
and `1 - t` for a strand directed downwards (`d = false`, its `t = 0` end on the top level).

Conventions: the explicit parametrisation is the library's own choice of a representative of the
generator; the sources define the generators up to isotopy.

See more: V. G. Turaev, Quantum Invariants of Knots and 3-Manifolds (1994), chapter I;
N. Reshetikhin and V. Turaev, Ribbon graphs and their invariants,
Comm. Math. Phys. 127 (1990). -/
def stdCrossHeight (d : Bool) (t : ℝ) : ℝ := if d then t else 1 - t

/-- The angle through which the two strands of the standard crossing have turned, at height `z`,
about the vertical axis `x = 1/2, y = 0`: `π · Real.smoothTransition (3z - 1)`, where
`Real.smoothTransition` is Mathlib's smooth step (`0` on `(-∞, 0]`, `1` on `[1, ∞)`, smooth).
So it is `0` for `z ≤ 1/3`, `π` for `z ≥ 2/3`, `π/2` at `z = 1/2`, and smooth in `z`; the
strands are vertical and straight near both levels.

Conventions: the explicit parametrisation is the library's own choice of a representative of the
generator.

See more: V. G. Turaev, Quantum Invariants of Knots and 3-Manifolds (1994), chapter I;
N. Reshetikhin and V. Turaev, Ribbon graphs and their invariants,
Comm. Math. Phys. 127 (1990). -/
def stdCrossAngle (z : ℝ) : ℝ := Real.pi * Real.smoothTransition (3 * z - 1)

/-- The point at parameter `p = (t, s)` of strand `i` (`i = 0, 1`), directed by `d`, of the
standard crossing of sign `ε`. At height `z = stdCrossHeight d t` and angle
`φ = stdCrossAngle z` it is `(1/2 ∓ cos φ / 2 ± (s - 1/2)/2, ∓ sin φ / 2, z)`: the core of
strand `0` sits at `(1/2 - cos φ / 2, -sin φ / 2)` when `ε = true` (at
`(1/2 - cos φ / 2, sin φ / 2)` when `ε = false`), the core of strand `1` at the antipodal point
of the circle of radius `1/2` about `(1/2, 0)`, and the band is the horizontal segment of
half-width `1/4` about the core, traversed towards increasing `x` when the strand points upwards
and towards decreasing `x` when it points downwards, as `ribbonEnd` is.

So strand `0` runs from slot `0` of the bottom level to slot `1` of the top level and strand `1`
from slot `1` of the bottom level to slot `0` of the top level. For `ε = true`, seen from above
(from large `z`), the pair of strands turns anticlockwise as the height grows, the same sense as
the standard twist `stdTwistPoint`; in coordinates, at height `1/2` the core of strand `1` is at
`(1/2, 1/2)` (it has `y > 0`) and that of strand `0` at `(1/2, -1/2)`. For `ε = false` the pair
turns clockwise seen from above, and at height `1/2` strand `0` is the one with `y > 0`. Near
both levels each strand is the vertical strip over its standard end, and at every point of each
strand the preferred side is the front `y > 0`.

Conventions: the explicit parametrisation is the library's own choice of a representative of the
generator; which sign `ε` is matched with the braiding `β` and which with `β⁻¹` is fixed by the
field `map_crossing` of `RibbonTangleFunctor`.

See more: V. G. Turaev, Quantum Invariants of Knots and 3-Manifolds (1994), chapter I;
N. Reshetikhin and V. Turaev, Ribbon graphs and their invariants,
Comm. Math. Phys. 127 (1990). -/
def stdCrossPoint (ε : Bool) (i : Fin 2) (d : Bool) (p : I × I) : ℝ × ℝ × ℝ :=
  ((1 / 2 + (if i = 0 then -1 else 1) * Real.cos (stdCrossAngle (stdCrossHeight d p.1)) / 2) +
      (if d then 1 else -1) * ((p.2 : ℝ) - 1 / 2) / 2,
    (if decide (i = 0) = ε then -1 else 1) * Real.sin (stdCrossAngle (stdCrossHeight d p.1)) / 2,
    stdCrossHeight d p.1)

/-- `T` is the standard crossing of sign `ε` whose strands `0` and `1` are directed by `d₀` and
`d₁`: it has two bands and no annulus, and band `b` is parametrised exactly by
`stdCrossPoint ε b d_b`. A ribbon tangle that passes the test and has source
`[(a, d₀), (b, d₁)]` and target `[(b, d₁), (a, d₀)]`, for the colours `a`, `b` of its strands,
is one that `map_crossing` reads.

Conventions: the explicit parametrisation is the library's own choice of a representative of the
generator; the test asks for this representative, not for a tangle isotopic to it.

Original citation: Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: Brochier, Virtual tangles and fiber functors, arXiv:1602.03080, Definition 1.2; Theorem 1.3
(after Reshetikhin and Turaev, 1990). -/
def IsStdCrossing {Lab : Type w} (T : RibbonTangle Lab) (ε d₀ d₁ : Bool) : Prop :=
  ∃ h : T.bands = 2, T.annuli = 0 ∧ ∀ (b : Fin T.bands) (p : I × I),
    T.toFun (.inl (b, p)) = stdCrossPoint ε (Fin.cast h b) (![d₀, d₁] (Fin.cast h b)) p

/-- The standard full twist of one ribbon pointing upwards, as a map of the parameter square
`I × I` to space: the point `(t, s)` goes to `(cos θ(t) · w(s), sin θ(t) · w(s), t)` with
`w(s) = (s - 1/2)/2` and `θ(t) = 2π · Real.smoothTransition (3t - 1)`, where
`Real.smoothTransition` is Mathlib's smooth step (`0` on `(-∞, 0]`, `1` on `[1, ∞)`, smooth).

Conventions: the core parameter `t` is also the height, so the band runs from the bottom level
(the end `t = 0`, slot `0` of the source) to the top level (the end `t = 1`, slot `0` of the
target), pointing upwards at both ends. For `t ≤ 1/3` and for `t ≥ 2/3` the point is
`(w(s), 0, t) = ribbonEnd 0 true t s`, the vertical strip over the standard upward end at
`x = 0`, so there the preferred side (the side into which `∂p/∂t × ∂p/∂s = (0, 1/2, 0)`
points) faces the front `y > 0`. For `1/3 ≤ t ≤ 2/3` the transverse segment turns exactly once,
by the angle `2π`, about the vertical axis `x = y = 0`: seen from above (from large `z`) it turns
anticlockwise as the height grows, the same sense as the pair of strands of the standard crossing
of sign `true`; the preferred side turns with it. The same formula on all of `ℝ × ℝ` is smooth,
and its two partial derivatives `(·, ·, 1)` and `(cos θ / 2, sin θ / 2, 0)` are linearly
independent everywhere.

The explicit parametrisation is the library's own choice of a representative of the generator
(the twist, or curl, of a ribbon); the sources define the generator up to isotopy only.

Original citation: Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: Brochier, Virtual tangles and fiber functors, arXiv:1602.03080, Definition 1.2; Theorem 1.3
(after Reshetikhin and Turaev, 1990). -/
def stdTwistPoint (p : I × I) : ℝ × ℝ × ℝ :=
  (Real.cos (2 * Real.pi * Real.smoothTransition (3 * (p.1 : ℝ) - 1)) * (((p.2 : ℝ) - 1 / 2) / 2),
    Real.sin (2 * Real.pi * Real.smoothTransition (3 * (p.1 : ℝ) - 1)) * (((p.2 : ℝ) - 1 / 2) / 2),
    (p.1 : ℝ))

/-- `T` is the standard full twist `stdTwistPoint`: one band, no annulus, and the band is
parametrised exactly by `stdTwistPoint`. With the source and target `[(a, true)]` this is the
tangle that `RibbonTangleFunctor.map_twist` sends to the twist of `aᘁ`.

Conventions: as for `stdTwistPoint`: the band points upwards, from slot `0` of the bottom level to
slot `0` of the top level, its preferred side faces the front near both levels, and in between it
turns exactly once, anticlockwise seen from above as the height grows. The explicit
parametrisation is the library's own choice of a representative of the generator.

Original citation: Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: Brochier, Virtual tangles and fiber functors, arXiv:1602.03080, Definition 1.2; Theorem 1.3
(after Reshetikhin and Turaev, 1990). -/
def IsStdTwist {Lab : Type w} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = stdTwistPoint p

end RibbonTangle


structure RibbonTangleFunctor {D : Type w} [Category.{w₂} D] [MonoidalCategory D]
    [RightRigidCategory D] [BraidedCategory D] [RibbonCategory D] [Preadditive D]
    [HasBinaryBiproducts D] {C : Type w₁} [Category.{w₃} C] [MonoidalCategory C]
    (Tang : RibbonTangleCategory D C) extends TangleFunctor Tang where
  map_band_deletion : toTangleFunctor.MapBandDeletion
  map_cup : ∀ (T : RibbonTangle D) (a : D) (hx : T.source = [])
    (hy : T.target = [(a, false), (a, true)]), T.IsStdCup →
      toFunctor.map (Tang.toHom T) = eqToHom (congrArg (toFunctor.obj ∘ Tang.obj) hx) ≫
        (toTangleFunctor.objIso []).hom ≫ η_ a aᘁ ≫ a ◁ (ρ_ aᘁ).inv ≫
        (toTangleFunctor.objIso [(a, false), (a, true)]).inv ≫
        eqToHom (congrArg (toFunctor.obj ∘ Tang.obj) hy.symm)
  map_cap : ∀ (T : RibbonTangle D) (a : D) (hx : T.source = [(a, true), (a, false)])
    (hy : T.target = []), T.IsStdCap →
      toFunctor.map (Tang.toHom T) = eqToHom (congrArg (toFunctor.obj ∘ Tang.obj) hx) ≫
        (toTangleFunctor.objIso [(a, true), (a, false)]).hom ≫ aᘁ ◁ (ρ_ a).hom ≫ ε_ a aᘁ ≫
        (toTangleFunctor.objIso []).inv ≫ eqToHom (congrArg (toFunctor.obj ∘ Tang.obj) hy.symm)
  map_crossing : ∀ (T : RibbonTangle D) (ε d₀ d₁ : Bool) (a b : D)
    (hx : T.source = [(a, d₀), (b, d₁)]) (hy : T.target = [(b, d₁), (a, d₀)]),
    T.IsStdCrossing ε d₀ d₁ →
      toFunctor.map (Tang.toHom T) = eqToHom (congrArg (toFunctor.obj ∘ Tang.obj) hx) ≫
        (toTangleFunctor.objIso [(a, d₀), (b, d₁)]).hom ≫
        (α_ (if d₀ then aᘁ else a) (if d₁ then bᘁ else b) (𝟙_ D)).inv ≫
        (if ε then (β_ (if d₀ then aᘁ else a) (if d₁ then bᘁ else b)).hom
          else (β_ (if d₁ then bᘁ else b) (if d₀ then aᘁ else a)).inv) ▷ 𝟙_ D ≫
        (α_ (if d₁ then bᘁ else b) (if d₀ then aᘁ else a) (𝟙_ D)).hom ≫
        (toTangleFunctor.objIso [(b, d₁), (a, d₀)]).inv ≫
        eqToHom (congrArg (toFunctor.obj ∘ Tang.obj) hy.symm)
  map_twist : ∀ (T : RibbonTangle D) (a : D) (hx : T.source = [(a, true)])
    (hy : T.target = [(a, true)]), T.IsStdTwist →
      toFunctor.map (Tang.toHom T) = eqToHom (congrArg (toFunctor.obj ∘ Tang.obj) hx) ≫
        (toTangleFunctor.objIso [(a, true)]).hom ≫ (BalancedCategory.twist aᘁ).hom ▷ 𝟙_ D ≫
        (toTangleFunctor.objIso [(a, true)]).inv ≫
        eqToHom (congrArg (toFunctor.obj ∘ Tang.obj) hy.symm)
