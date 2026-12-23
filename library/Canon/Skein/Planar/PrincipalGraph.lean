import Canon.Skein.Planar.VertexModel
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.SpecificGroups.Alternating

open Set Metric Filter Topology

noncomputable section

namespace PlanarAlgebra

namespace PlanarTangle

/-- The unnormalised Jones projection `E_{k-1} = δ e_{k-1} ∈ P_k` (`k ≥ 2`): no discs or closed
strings, strands `0, …, k-3` vertical, marks `k-2, k-1` (top) and `k, k+1` (bottom) joined.
See more: jones-planar-algebras-i, Definition 3.1.2.
Catalogue: qt-def-principal-graph. -/
def IsJonesTangle (k : ℕ) (T : PlanarTangle) : Prop :=
  2 ≤ k ∧ T.diagram.n = 0 ∧ T.diagram.colour 0 = k ∧ T.diagram.curves.l = 0 ∧
    (∀ a < k - 2, T.Joins 0 a 0 (2 * k - 1 - a)) ∧ T.Joins 0 (k - 2) 0 (k - 1) ∧
    T.Joins 0 k 0 (k + 1)

/-- `S = T̃`: a representative `T'` of `T` whose discs are those of `S`, every colour raised by
one, the marks of `T'` marks of `S` and each starred interval of `S` inside that of `T'` (mark `a`
of `T'` becoming mark `a + 1`); the strings of `T'` are strings of `S`, and the other strings of
`S` are, for each disc `Dᵢ`, one arc from mark `0` to mark `2kᵢ + 1` of `∂Dᵢ` (the vertical line at
`∂D₀`, the short curve at each internal box), disjoint from the strings of `T'` and inside a collar
of `∂Dᵢ` meeting no other disc and no closed string of `T'`, so that every disc, arc and closed
string of `T` keeps its place. The arc runs on the short side: the region of `S` next to its
starred interval of `∂Dᵢ` is the bigon the arc cuts off, inside the collar and with frontier in the
closed starred interval and the arc alone (also where `kᵢ = 0` and no starred interval of `T'`
places it). Orientation reversal is the shading: the black regions of `S` lie in the white regions
of `T'`.
See more: jones-planar-algebras-i, §3.2, unnumbered (before Proposition 3.2.2).
Catalogue: qt-con-the-tangle-t-dual-to-a-tangle-t. -/
def IsDual (T S : PlanarTangle) : Prop :=
  ∃ T' : PlanarTangle, T.Equiv T' ∧ S.diagram.n = T'.diagram.n ∧
    S.diagram.curves.l = T'.diagram.curves.l ∧
    T'.diagram.curves.support ⊆ S.diagram.curves.support ∧
    S.black ⊆ T'.diagram.complement \ T'.black ∧
    ∀ (i i' : Fin (T'.diagram.n + 1)) (j j' : Fin (S.diagram.n + 1)), (i : ℕ) = j →
      (i' : ℕ) = j' →
      S.diagram.disc j = T'.diagram.disc i ∧ S.diagram.colour j = T'.diagram.colour i + 1 ∧
      T'.diagram.marks i ⊆ S.diagram.marks j ∧ (T'.diagram.colour i ≠ 0 → S.star j ⊆ T'.star i) ∧
      (∀ a a', T'.Joins i a i' a' ↔ S.Joins j (a + 1) j' (a' + 1)) ∧
      ∃ (e : Fin S.diagram.curves.m) (r : ℝ), 1 < r ∧
        S.IsMark j 0 (S.diagram.curves.endpoint (e, false)) ∧
        S.IsMark j (2 * T'.diagram.colour i + 1) (S.diagram.curves.endpoint (e, true)) ∧
        Disjoint (S.strings (.inl e)) T'.diagram.curves.support ∧
        let A := S.diagram.chart j '' {z | r⁻¹ < ‖z‖ ∧ ‖z‖ < r}
        S.strings (.inl e) ⊆ A ∧
        (∃ x ∈ S.diagram.complement,
          S.star j ⊆ closure (connectedComponentIn S.diagram.complement x) ∧
          connectedComponentIn S.diagram.complement x ⊆ A ∧
          frontier (connectedComponentIn S.diagram.complement x) ⊆
            closure (S.star j) ∪ S.strings (.inl e)) ∧
        (∀ b : Fin T'.diagram.n, b.succ ≠ i → Disjoint A (T'.diagram.disc b.succ)) ∧
        ∀ c, Disjoint A (T'.strings (.inr c))

/-- Distinguished curves in `T`: curves (arcs and loops, oriented by their parametrisation, the
global orientation) whose arcs join points of `∂D₀` other than marks, missing the internal discs
and meeting the strings only transversally, in finitely many points.
See more: jones-planar-algebras-i, §2.11, unnumbered, prose.
Catalogue: qt-def-distinguished-curve-in-a-labelled-tangle. -/
structure DistinguishedCurves (T : PlanarTangle) where
  /-- The distinguished curves. -/ curves : CurveSystem
  ends : ∀ x, curves.endpoint x ∈ sphere (0 : ℂ) 1 \ ↑(T.diagram.marks 0)
  interior : curves.support \ range curves.endpoint ⊆
    ball 0 1 \ ⋃ i : Fin T.diagram.n, T.diagram.disc i.succ
  finite : (curves.support ∩ T.diagram.curves.support).Finite
  transversal : ∀ s s' (t t' : ℝ), t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
    curves.curve s t = T.diagram.curves.curve s' t' →
    (starRingEnd ℂ (deriv (curves.curve s) t) * deriv (T.diagram.curves.curve s') t').im ≠ 0

open Classical in
/-- `S` (inputs `y`) is the honest tangle of `T` (inputs `x`) with distinguished curves `D`: `D`
becomes strings (its ends new marks of `∂D₀`), the discs of `T` keep places and inputs, and each
crossing of `D` with a string lies in its own new `2`-disc, labelled `u` when the string, oriented
with black on its left, crosses `D` from right to left, `u'` otherwise. Nothing else is swallowed:
every string of `T` and every curve of `D` meeting a new disc passes through its crossing (so no
closed string of `T` or loop of `D` away from the crossing is deleted). The starred interval of
each new disc lies on the left of `D` (the side of `i · D'` at the crossing, so the white corner
there). The outer `*` of the tangle carrying `D` is the datum `w`: a point of `∂D₀` off the marks
of `T` and the ends of `D` (in `T`'s starred interval when `k₀ ≠ 0`), and the starred interval of
`∂D₀` in `S` is the piece of `∂D₀` minus the marks of `S` containing `w` (for `k₀ = 0` this places
the new outer star). The shading at `∂D₀` is that of `T` (`S.IsOuterBlack ↔ T.IsOuterBlack`): when
`D` has no arcs its support is compact in the open disc, so a thin outer annulus misses `D` and
keeps `T`'s shading. For `k₀ > 0` both sides are false; for `k₀ = 0` this rules out the swapped
shading.
See more: jones-planar-algebras-i, §2.11, unnumbered, prose (between Definition 2.11.1 and
Lemma 2.11.2).
Catalogue: qt-con-honest-tangle-associated-to-a-distinguished-curve-tangle-and. -/
def IsHonest {V : Colour → Type*} (T : PlanarTangle) (D : T.DistinguishedCurves) (w : ℂ)
    (x : ∀ i : Fin T.diagram.n, V (T.discColour i.succ)) (u u' : V (.pos 1)) (S : PlanarTangle)
    (y : ∀ i : Fin S.diagram.n, V (S.discColour i.succ)) : Prop :=
  let B := ⋃ (i : Fin S.diagram.n) (_ : T.diagram.n ≤ (i : ℕ)), S.diagram.disc i.succ
  let X := D.curves.support ∩ T.diagram.curves.support
  S.diagram.n = T.diagram.n + X.ncard ∧
    w ∈ sphere (0 : ℂ) 1 \ (↑(T.diagram.marks 0) ∪ range D.curves.endpoint) ∧
    (S.IsOuterBlack ↔ T.IsOuterBlack) ∧ (T.diagram.colour 0 ≠ 0 → w ∈ T.star 0) ∧
    (S.diagram.colour 0 ≠ 0 →
      S.star 0 = connectedComponentIn (sphere (0 : ℂ) 1 \ ↑(S.diagram.marks 0)) w) ∧
    (S.diagram.marks 0 : Set ℂ) = ↑(T.diagram.marks 0) ∪ range D.curves.endpoint ∧
    S.diagram.curves.support ∪ B = T.diagram.curves.support ∪ D.curves.support ∪ B ∧
    (∀ (i : Fin (T.diagram.n + 1)) (j : Fin (S.diagram.n + 1)), i ≠ 0 → (i : ℕ) = j →
      S.diagram.disc j = T.diagram.disc i ∧ S.diagram.colour j = T.diagram.colour i ∧
      S.diagram.marks j = T.diagram.marks i ∧ S.star j = T.star i) ∧
    (∀ (i : Fin S.diagram.n) (i' : Fin T.diagram.n), (i : ℕ) = i' → y i ≍ x i') ∧
    ∀ i : Fin S.diagram.n, T.diagram.n ≤ (i : ℕ) → S.diagram.colour i.succ = 2 ∧
      (X ∩ S.diagram.disc i.succ).ncard = 1 ∧
      (∀ s, (T.strings s ∩ S.diagram.disc i.succ).Nonempty →
        (T.strings s ∩ X ∩ S.diagram.disc i.succ).Nonempty) ∧
      (∀ d, (D.curves.curve d '' Icc 0 1 ∩ S.diagram.disc i.succ).Nonempty →
        (D.curves.curve d '' Icc 0 1 ∩ X ∩ S.diagram.disc i.succ).Nonempty) ∧
      ∀ s s' (t t' : ℝ), t ∈ Icc (0 : ℝ) 1 →
        t' ∈ Icc (0 : ℝ) 1 → D.curves.curve s t = T.diagram.curves.curve s' t' →
        D.curves.curve s t ∈ S.diagram.disc i.succ →
        (y i ≍ (if (0 < (starRingEnd ℂ (deriv (D.curves.curve s) t) *
            deriv (T.diagram.curves.curve s') t').im ↔ ∀ᶠ r : ℝ in 𝓝[>] 0, D.curves.curve s t +
              r * Complex.I * deriv (T.diagram.curves.curve s') t' ∈ T.black) then u else u') ∧
          ∀ᶠ r : ℝ in 𝓝[>] 0, S.star i.succ ⊆ connectedComponentIn
            (S.diagram.disc i.succ \ D.curves.support)
            (D.curves.curve s t + r * Complex.I * deriv (D.curves.curve s) t))

end PlanarTangle

/-- The labels `L̃` of `T̃`: `L̃_{k+1} = L_k`, `L̃_0 = ∅` (so `L̃_1 = L_0`, empty in Jones).
See more: jones-planar-algebras-i, §3.2, unnumbered (before Proposition 3.2.2).
Catalogue: qt-con-the-tangle-t-dual-to-a-tangle-t. -/
def dualLabels (L : ℕ → Type*) : ℕ → Type _
  | 0 => PEmpty
  | k + 1 => L k

/-- `S = T̃` as labelled tangles: `B̃` carries the label of `B`.
See more: jones-planar-algebras-i, §3.2, unnumbered (before Proposition 3.2.2).
Catalogue: qt-con-the-tangle-t-dual-to-a-tangle-t. -/
def LabelledPlanarTangle.IsDual {L : ℕ → Type*} (T : LabelledPlanarTangle L)
    (S : LabelledPlanarTangle (dualLabels L)) : Prop :=
  T.toPlanarTangle.IsDual S.toPlanarTangle ∧
    ∀ (i : Fin T.diagram.n) (j : Fin S.diagram.n), (i : ℕ) = j → S.label j ≍ T.label i

variable {K : Type*} [Field K] {V : Colour → Type*} [∀ c, AddCommGroup (V c)]
  [∀ c, Module K (V c)]

/-- `z = xy` in `P_k`: the value of every multiplication `k`-tangle (white outside) with `x` in
`D₁` and `y` in `D₂`.
See more: jones-planar-algebras-i, Definition 3.1.2.
Catalogue: qt-def-principal-graph. -/
def IsProduct (P : PlanarAlgebra K V) (k : ℕ) (x y z : V (Colour.ofNat k)) : Prop :=
  ∀ (T : PlanarTangle) (w : ∀ i : Fin T.diagram.n, V (T.discColour i.succ)),
    T.IsMultiplication k → ¬T.IsOuterBlack →
    (∀ i : Fin T.diagram.n, ((i : ℕ) = 0 → w i ≍ x) ∧ ((i : ℕ) = 1 → w i ≍ y)) → P.Z T w ≍ z

/-- `y ∈ P_{k+1}` is `x ∈ P_k` with a strand added on the right (an `IsShift 0 1` tangle).
See more: jones-planar-algebras-i, Definition 3.1.2.
Catalogue: qt-def-principal-graph. -/
def IsInclusion (P : PlanarAlgebra K V) (k : ℕ) (x : V (Colour.ofNat k))
    (y : V (Colour.ofNat (k + 1))) : Prop :=
  ∀ (E : PlanarTangle) (w : ∀ i : Fin E.diagram.n, V (E.discColour i.succ)),
    E.IsShift 0 1 → E.diagram.colour 1 = k → (∀ i, w i ≍ x) → P.Z E w ≍ y

/-- `E = E_{k-1} ∈ P_k`, the value of the Jones tangles. This is the unnormalised
`E_{k-1} = δ · e_{k-1} ∈ P_k`, not the printed idempotent (`E² = δE`): the page prints the
idempotent `e` (p. 67), indexed one off from Lemma 3.1.1's `e_{k-1} ∈ P_k`
(Lean `k` ↔ `e_{k-1} ∈ P_k`). For `δ ≠ 0`, `I_k` is unchanged by the scalar.
At `δ = 0` the page has no `e`: this is wider. For `k < 2` every `E` satisfies this; its user
`basicIdeal` guards `k ≥ j + 2`.
See more: jones-planar-algebras-i, p. 67.
Catalogue: qt-def-principal-graph. -/
def IsJonesValue (P : PlanarAlgebra K V) (k : ℕ) (E : V (Colour.ofNat k)) : Prop :=
  ∀ (T : PlanarTangle) (w : ∀ i : Fin T.diagram.n, V (T.discColour i.succ)),
    T.IsJonesTangle k → P.Z T w ≍ E

/-- `p` is a minimal idempotent of `P_{j,k}`: nonzero, `p² = p`, and the only idempotents `q` of
`P_{j,k}` with `pq = qp = q` are `0` and `p`.
See more: jones-planar-algebras-i, Definition 3.1.2.
Catalogue: qt-def-principal-graph. -/
def IsMinimalIdempotent (P : PlanarAlgebra K V) (j k : ℕ) (p : V (Colour.ofNat k)) : Prop :=
  p ∈ P.subspaceJK j k ∧ p ≠ 0 ∧ P.IsProduct k p p p ∧ ∀ q ∈ P.subspaceJK j k,
    P.IsProduct k q q q → P.IsProduct k p q q → P.IsProduct k q p q → q = 0 ∨ q = p

/-- `I_k = P_{j,k-1} E_{k-1} P_{j,k-1}` for `k ≥ j + 2`, and `0` below.
See more: jones-planar-algebras-i, Definition 3.1.2.
Catalogue: qt-def-principal-graph. -/
def basicIdeal (P : PlanarAlgebra K V) (j : ℕ) : (k : ℕ) → Submodule K (V (Colour.ofNat k))
  | 0 | 1 => ⊥
  | k + 2 => if j ≤ k then Submodule.span K {z | ∃ (x y : V (Colour.ofNat (k + 1)))
      (x' y' E w : V (Colour.ofNat (k + 2))), x ∈ P.subspaceJK j (k + 1) ∧
      y ∈ P.subspaceJK j (k + 1) ∧ P.IsInclusion (k + 1) x x' ∧ P.IsInclusion (k + 1) y y' ∧
      P.IsJonesValue (k + 2) E ∧ P.IsProduct (k + 2) x' E w ∧ P.IsProduct (k + 2) w y' z} else ⊥

/-- `p P_{j,k+1} q` for `p ∈ P_k`, `q ∈ P_{k+1}` (`0` when `k < j`).
See more: jones-planar-algebras-i, Definition 3.1.2.
Catalogue: qt-def-principal-graph. -/
def cornerSpace (P : PlanarAlgebra K V) (j k : ℕ) (p : V (Colour.ofNat k))
    (q : V (Colour.ofNat (k + 1))) : Submodule K (V (Colour.ofNat (k + 1))) :=
  if j ≤ k then Submodule.span K {z | ∃ p' x w, P.IsInclusion k p p' ∧
    x ∈ P.subspaceJK j (k + 1) ∧ P.IsProduct (k + 1) p' x w ∧ P.IsProduct (k + 1) w q z} else ⊥

/-- The principal graph of the tower `P_{j,k}` on `M`: vertices `Σ k, M k`, with
`dim(p P_{j,k+1} q)` edges between `p ∈ M k` and `q ∈ M (k+1)` and none otherwise.
See more: jones-planar-algebras-i, Definition 3.1.2.
Catalogue: qt-def-principal-graph. -/
def principalGraphOf (P : PlanarAlgebra K V) (j : ℕ) (M : ∀ k, Set (V (Colour.ofNat k))) :
    Matrix (Σ k, M k) (Σ k, M k) ℕ := fun a b =>
  if h : b.1 = a.1 + 1 then Module.finrank K
    (P.cornerSpace j a.1 a.2.1 (cast (congrArg (fun k => V (Colour.ofNat k)) h) b.2.1))
  else if h : a.1 = b.1 + 1 then Module.finrank K
    (P.cornerSpace j b.1 b.2.1 (cast (congrArg (fun k => V (Colour.ofNat k)) h) a.2.1))
  else 0

/-- `Γ'_P`: the principal graph of the tower `(P_{1,k})_{k ≥ 1}` on a family `M` of minimal
idempotents of the `P_{1,k}`.
See more: jones-planar-algebras-i, p. 70, Remark (1).
Catalogue: qt-def-dual-principal-graph. -/
abbrev dualPrincipalGraph (P : PlanarAlgebra K V) (M : ∀ k, Set (V (Colour.ofNat k))) :
    Matrix (Σ k, M k) (Σ k, M k) ℕ :=
  P.principalGraphOf 1 M

/-- `B_p ⊆ P_m` (`p ∈ P₁`): the span of the values of the disc-free `m`-tangles with a `1`-box
labelled `p` on every string, closed strings included.
See more: jones-planar-algebras-i, §3.1, unnumbered (proof of Theorem 3.1.6, ⸢the key observation⸣).
Catalogue: qt-con-the-subalgebra-b-p. -/
def fixedLabelTemperleyLieb (P : PlanarAlgebra K V) (p : V (.pos 0)) (m : ℕ) :
    Submodule K (V (Colour.ofNat m)) :=
  Submodule.span K {v | ∃ (T S : PlanarTangle) (x : ∀ i : Fin S.diagram.n,
    V (S.discColour i.succ)), T.diagram.n = 0 ∧ T.diagram.colour 0 = m ∧
    S.discColour 0 = Colour.ofNat m ∧ T.IsDecoration S ∧
    (∀ i, S.discColour i.succ = .pos 0 ∧ x i ≍ p) ∧ P.Z S x ≍ v}

/-- The `A₄`-orbit of `(1, 2, 3)` among ordered triples from `{1, …, 4}` (as `Fin 4`): the
triples `(a, b, c)` whose completion `1 ↦ a, 2 ↦ b, 3 ↦ c, 4 ↦ d` is even.
See more: jones-planar-algebras-i, p. 49-50, prose.
Catalogue: qt-con-the-a4-even-orbit-3-box-and-its-map-to-the-homfly-planar-alg. -/
def evenTriples : Set (Fin 3 → Fin 4) :=
  range fun σ : alternatingGroup (Fin 4) => fun i => (σ : Equiv.Perm (Fin 4)) (Fin.castSucc i)

open Classical in
variable (K) in
/-- The `3`-box `e` of `P^σ` (`Q = 4`) in spin coordinates: the indicator of `evenTriples`.
See more: jones-planar-algebras-i, p. 49-50, prose.
Catalogue: qt-con-the-a4-even-orbit-3-box-and-its-map-to-the-homfly-planar-alg. -/
def a4EvenOrbitBox (f : Fin 3 → Fin 4) : K := if f ∈ evenTriples then 1 else 0

/-- The labels of `P(H)`: one unoriented `3`-box `H`.
See more: jones-planar-algebras-i, p. 49-50, prose.
Catalogue: qt-con-the-a4-even-orbit-3-box-and-its-map-to-the-homfly-planar-alg. -/
def ThreeBoxLabels (k : ℕ) : Type := PLift (k = 3)

variable (K) in
/-- `H ↦ e - ½ · t` in spin coordinates, `t` the `3`-tangle whose strings join the three shaded
regions of the box into one: `[i₁, i₂, i₃ in the even orbit] - [i₁ = i₂ = i₃]`, a box whose three
spins are all the same contributing `-1` (not `-½`).
Not claimed: the normalisation of `Φ^σ` that gives this coefficient (`Φ^σ` is not stated here).
See more: jones-planar-algebras-i, p. 49-50, prose.
Catalogue: qt-con-the-a4-even-orbit-3-box-and-its-map-to-the-homfly-planar-alg. -/
def a4EvenOrbitLabel : (k : ℕ) → ThreeBoxLabels k → (Fin k → Fin 4) → K
  | _, ⟨rfl⟩ => fun f => a4EvenOrbitBox K f - if f 0 = f 1 ∧ f 1 = f 2 then 1 else 0

variable (K) in
/-- `P_k(H) → P_k(L^σ)`, relabelling `H` by `e - ½ · t` (`a4EvenOrbitLabel`), the label-level
lift of Jones's `P(H) → P^σ`. Not claimed: its composite with `Φ^σ`, nor its passage to `P^H`.
See more: jones-planar-algebras-i, p. 49-50, prose.
Catalogue: qt-con-the-a4-even-orbit-3-box-and-its-map-to-the-homfly-planar-alg. -/
def a4EvenOrbitMap (k : ℕ) : PlanarTangleAlgebra K ThreeBoxLabels k →ₗ[K]
    PlanarTangleAlgebra K (fun k => (Fin k → Fin 4) → K) k :=
  (MonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ Finsupp.lmapDomain K K
    (fun t : TangleClasses ThreeBoxLabels k =>
      Quot.mk _ ⟨t.out.1.map (a4EvenOrbitLabel K), t.out.2⟩) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

end PlanarAlgebra
