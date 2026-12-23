import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface
import Canon.Topology.ThreeManifold.TuraevViro.Growth
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv


open Set Topology CategoryTheory MonoidalCategory Limits ModularFunctor ModularFunctor.LabelSet
open scoped TensorProduct unitInterval

noncomputable section

universe u v w w₁ w₂ w₃

variable {L : Type} [LabelSet L] [Finite L]

/-- The standard ribbon end number `k` of a boundary level `h`: the segment of width `1/2` about
`(k, 0, h)` in the plane `y = 0`, traversed towards increasing `x` when the ribbon points upwards
there (`up = true`) and towards decreasing `x` when it points downwards.

See more: standard textbooks
Convention: the front is the half-space `y > 0`; the preferred side of a ribbon `(t, s) ↦ p` is the one into which `∂p/∂t × ∂p/∂s` points, so at these ends it faces the front in both directions. -/
def ribbonEnd (k : ℕ) (up : Bool) (h : ℝ) (s : I) : ℝ × ℝ × ℝ :=
  (k + (if up then 1 else -1) * ((s : ℝ) - 1 / 2) / 2, 0, h)

/-- An oriented, homogeneous, directed ribbon tangle in `ℝ² × [0, 1]` with colours in `Lab`.

It consists of finitely many bands `I × I` and annuli `S¹ × I`, smoothly immersed and jointly
embedded. The first parameter of a component directs its core, and the two parameters together
choose its preferred side. `source` and `target` list the coloured, directed ends on the bottom
and on the top level; `slot` matches them with the two ends of the bands, and near either level a
band is the vertical strip over its standard end, so the preferred side faces the front there.
The rest of the tangle stays strictly between the levels.

See more: standard textbooks
Convention: slot `k` of a level sits at `x = k`, the list read from left to right in increasing `x`; ends are straight near the two levels; the preferred side of a component `(t, s) ↦ p` is the one into which `∂p/∂t × ∂p/∂s` points. -/
structure RibbonTangle (Lab : Type w) where
  source : List (Lab × Bool)
  target : List (Lab × Bool)
  bands : ℕ
  annuli : ℕ
  toFun : C((Fin bands × I × I) ⊕ (Fin annuli × Circle × I), ℝ × ℝ × ℝ)
  isEmbedding : IsEmbedding toFun
  smooth_band : ∀ b : Fin bands, ∃ g : ℝ × ℝ → ℝ × ℝ × ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
    (∀ t s : I, g ((t : ℝ), (s : ℝ)) = toFun (.inl (b, t, s))) ∧
    ∀ t s : I, Function.Injective (fderiv ℝ g ((t : ℝ), (s : ℝ)))
  smooth_annulus : ∀ j : Fin annuli, ∃ g : ℝ × ℝ → ℝ × ℝ × ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
    (∀ (θ : ℝ) (s : I), g (θ, (s : ℝ)) = toFun (.inr (j, Circle.exp θ, s))) ∧
    ∀ (θ : ℝ) (s : I), Function.Injective (fderiv ℝ g (θ, (s : ℝ)))
  label : Fin bands ⊕ Fin annuli → Lab
  slot : Fin bands × Bool ≃ Fin source.length ⊕ Fin target.length
  slot_spec : ∀ (b : Fin bands) (e : Bool), match slot (b, e) with
    | .inl k => source[k] = (label (.inl b), !e) ∧
        ∀ s, toFun (.inl (b, if e then 1 else 0, s)) = ribbonEnd k (!e) 0 s
    | .inr k => target[k] = (label (.inl b), e) ∧
        ∀ s, toFun (.inl (b, if e then 1 else 0, s)) = ribbonEnd k e 1 s
  mem_Icc : ∀ x, (toFun x).2.2 ∈ Icc 0 1
  mem_Ioo : ∀ x, (toFun x).2.2 ∈ Ioo 0 1 ∨
    ∃ (b : Fin bands) (e : Bool) (s : I), x = .inl (b, if e then 1 else 0, s)
  straight : ∃ ε : ℝ, 0 < ε ∧
    (∀ (b : Fin bands) (e : Bool) (t s : I), |(t : ℝ) - (if e then 1 else 0)| < ε →
      match slot (b, e) with
      | .inl k => toFun (.inl (b, t, s)) =
          ribbonEnd k (!e) |(t : ℝ) - (if e then 1 else 0)| s
      | .inr k => toFun (.inl (b, t, s)) =
          ribbonEnd k e (1 - |(t : ℝ) - (if e then 1 else 0)|) s) ∧
    ∀ x, ((toFun x).2.2 < ε ∨ 1 - ε < (toFun x).2.2) →
      ∃ (b : Fin bands) (e : Bool) (t s : I),
        |(t : ℝ) - (if e then 1 else 0)| < ε ∧ x = .inl (b, t, s)

namespace RibbonTangle

variable {Lab : Type w}

/-- The forward paths in one component of the parameter domain: paths along which neither the core
parameter (a real lift of it, on an annulus) nor the transverse parameter decreases. They record
the direction of the core, by the paths along it, and the preferred side, by the paths across it.

See more: standard textbooks -/
def forwardPaths {n m : ℕ} : Fin n ⊕ Fin m → Set (I → (Fin n × I × I) ⊕ (Fin m × Circle × I))
  | .inl b => {γ | ∃ t s : C(I, I), Monotone t ∧ Monotone s ∧ γ = fun u => .inl (b, t u, s u)}
  | .inr j => {γ | ∃ (θ : C(I, ℝ)) (s : C(I, I)), Monotone θ ∧ Monotone s ∧
      γ = fun u => .inr (j, Circle.exp (θ u), s u)}

/-- The coloured forward paths of the component `c` in space: the images in `ℝ³` of its forward
paths, each with the colour of `c`. They remember the points, direction, preferred side and colour
of the component; they are unchanged by a reparametrisation that increases each of the two
parameters separately.

See more: standard textbooks -/
def flagsOf (T : RibbonTangle Lab) (c : Fin T.bands ⊕ Fin T.annuli) :
    Set ((I → ℝ × ℝ × ℝ) × Lab) :=
  {q | ∃ γ ∈ forwardPaths c, q = (T.toFun ∘ γ, T.label c)}

/-- `T` is assembled from the coloured paths `F`: each of them is a coloured forward path of `T`,
and each coloured forward path of `T` can be cut, at finitely many increasing times, into pieces
that lie in `F`. So the pieces are glued into `T` with their colours, directions and sides.

See more: standard textbooks -/
def IsAssembledFrom (T : RibbonTangle Lab) (F : Set ((I → ℝ × ℝ × ℝ) × Lab)) : Prop :=
  F ⊆ ⋃ c, T.flagsOf c ∧ ∀ q ∈ ⋃ c, T.flagsOf c, ∃ (n : ℕ) (u : Fin (n + 2) → I), Monotone u ∧
    u 0 = 0 ∧ u (Fin.last _) = 1 ∧ ∀ i : Fin (n + 1),
      (fun v : I => q.1 (projIcc 0 1 zero_le_one ((1 - v) * u i.castSucc + v * u i.succ)), q.2) ∈ F

/-- Push a coloured path forward along a map `g` of space; the colour is kept.

See more: standard textbooks -/
def flagMap (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (q : (I → ℝ × ℝ × ℝ) × Lab) :
    (I → ℝ × ℝ × ℝ) × Lab := (g ∘ q.1, q.2)

/-- Isotopy of ribbon tangles: a smooth motion of space, fixing neighbourhoods of both levels and of
everything outside the slab, takes the components of `T` to those of `T'` with the same colours.
The parametrisations may differ by homeomorphisms of the components. On an annulus such a
homeomorphism keeps the edge `s = 0` and winds once in the positive sense; on a band it fixes the
ends, as these are fixed in space. So direction and preferred side are kept.

See more: standard textbooks -/
def Isotopic (T T' : RibbonTangle Lab) : Prop :=
  T.source = T'.source ∧ T.target = T'.target ∧
    ∃ (φ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) (eb : Fin T.bands ≃ Fin T'.bands)
      (ea : Fin T.annuli ≃ Fin T'.annuli) (ρb : Fin T.bands → (I × I ≃ₜ I × I))
      (ρa : Fin T.annuli → (Circle × I ≃ₜ Circle × I)),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
      (∀ t : ℝ, ∃ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
        (∀ p, ψ (φ (t, p)) = p) ∧ ∀ p, φ (t, ψ p) = p) ∧
      (∀ p, φ (0, p) = p) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ (t : ℝ) (p : ℝ × ℝ × ℝ), p.2.2 < ε ∨ 1 - ε < p.2.2 → φ (t, p) = p) ∧
      (∀ c, T'.label (Sum.map eb ea c) = T.label c) ∧
      (∀ b p, φ (1, T.toFun (.inl (b, p))) = T'.toFun (.inl (eb b, ρb b p))) ∧
      (∀ j p, φ (1, T.toFun (.inr (j, p))) = T'.toFun (.inr (ea j, ρa j p))) ∧
      ∀ j, (∀ z, (ρa j (z, 0)).2 = 0) ∧ ∃ Θ : C(ℝ × I, ℝ),
        (∀ θ s, (ρa j (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) ∧
        ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi

/-- `T` is the product `T₁ T₂`: it is assembled from `T₁` squeezed into the lower half of the slab
and `T₂` squeezed into the upper half.

See more: standard textbooks -/
def IsStacking (T₁ T₂ T : RibbonTangle Lab) : Prop :=
  T.IsAssembledFrom ((flagMap (fun p => (p.1, p.2.1, p.2.2 / 2)) '' ⋃ c, T₁.flagsOf c) ∪
    (flagMap (fun p => (p.1, p.2.1, (1 + p.2.2) / 2)) '' ⋃ c, T₂.flagsOf c))

/-- `T` is the tensor product `T₁ ⊗ T₂`: it is assembled from `T₁` and `T₂` moved horizontally,
orientation preservingly within each level and `y` kept, onto the two sides of a wall
`x = g z`, with `T₁` on the left.

See more: standard textbooks
Convention: the left is the side of smaller `x`, as for the slots of a level. -/
def IsJuxtaposition (T₁ T₂ T : RibbonTangle Lab) : Prop :=
  ∃ (f₁ f₂ : ℝ × ℝ → ℝ) (g : C(ℝ, ℝ)),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂ ∧
    (∀ p : ℝ × ℝ, 0 < fderiv ℝ f₁ p (1, 0)) ∧ (∀ p : ℝ × ℝ, 0 < fderiv ℝ f₂ p (1, 0)) ∧
    (∀ x, f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2) <
      g (T₁.toFun x).2.2) ∧ (∀ x, g (T₂.toFun x).2.2 < f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2)) ∧
    T.IsAssembledFrom ((flagMap (fun p => (f₁ (p.1, p.2.2), p.2.1, p.2.2)) '' ⋃ c, T₁.flagsOf c) ∪
      (flagMap (fun p => (f₂ (p.1, p.2.2), p.2.1, p.2.2)) '' ⋃ c, T₂.flagsOf c))

def relabel (T : RibbonTangle Lab) (j : Fin T.annuli) (a : Lab) : RibbonTangle Lab :=
  { T with
    label := Function.update T.label (.inr j) a
    slot_spec := fun b e => by
      have h : Function.update T.label (.inr j) a (.inl b) = T.label (.inl b) :=
        Function.update_of_ne Sum.inl_ne_inr _ _
      simpa only [h] using T.slot_spec b e }

def IsDeletion (T : RibbonTangle Lab) (j : Fin T.annuli) (T' : RibbonTangle Lab) : Prop :=
  T'.IsAssembledFrom (⋃ (c) (_ : c ≠ .inr j), T.flagsOf c)

def IsCabling (T : RibbonTangle Lab) (j : Fin T.annuli) (a b : Lab) (T' : RibbonTangle Lab) :
    Prop :=
  T'.IsAssembledFrom ((⋃ (c) (_ : c ≠ .inr j), T.flagsOf c) ∪ ⋃ (o : ℝ) (_ : o = 0 ∨ o = 2),
    {q | ∃ γ ∈ forwardPaths (n := T.bands) (.inr j), q = (fun u => T.toFun (Sum.map id
      (Prod.map id (Prod.map id fun s : I => projIcc 0 1 zero_le_one ((o + s) / 3))) (γ u)),
        if o = 0 then a else b)})

end RibbonTangle
