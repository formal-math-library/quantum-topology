import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity
import Canon.Skein.Teichmuller.FockGoncharov.Positive
import Canon.GroupTheory.Perm.TotalOrdering
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
open MulAction Matrix Matrix.SpecialLinearGroup unitInterval
open CombinatorialTriangulation (triangleEdge)

namespace Positive
variable (X : Type*)

/-- The constant functions, the subgroup `ℝ₊ ⊆ ℝ₊^X` of the group of positive functions `X → ℝ₊`
under pointwise multiplication (`ℝ₊ = {x : ℝ // 0 < x}`, Mathlib's multiplicative group).
See more: kashaev-quantization-teichmuller, §1.1, unnumbered.
Catalogue: qt-def-positive-reals-and-spaces-of-positive-functions. -/
def constantFunctions : Subgroup (X → {x : ℝ // 0 < x}) :=
  (Pi.constMonoidHom X {x : ℝ // 0 < x}).range

/-- `Pℝ₊^X = ℝ₊^X / ℝ₊`: positive functions on `X` modulo the constants, an abelian group.
See more: kashaev-quantization-teichmuller, §1.1, unnumbered.
Catalogue: qt-def-positive-reals-and-spaces-of-positive-functions. -/
abbrev ProjFunctions : Type _ := (X → {x : ℝ // 0 < x}) ⧸ constantFunctions X

variable {X} in
/-- The projective coordinates: `x ∈ X` is the coordinate `f ↦ f(x)` on `ℝ₊^X` (Mathlib's
`Pi.evalMonoidHom`) and a projective coordinate on `Pℝ₊^X`, defined there up to a common factor;
what descends is the ratio `x / y : [f] ↦ f(x) / f(y)`.
See more: kashaev-quantization-teichmuller, §1.1, unnumbered.
Catalogue: qt-not-coordinate-function-and-projective-coordinate-function. -/
def ProjFunctions.coordinateRatio (x y : X) :
    (X → {x : ℝ // 0 < x}) ⧸ constantFunctions X →* {r : ℝ // 0 < r} :=
  QuotientGroup.lift _ (Pi.evalMonoidHom (fun _ : X => {r : ℝ // 0 < r}) x /
    Pi.evalMonoidHom (fun _ : X => {r : ℝ // 0 < r}) y) (by
      rintro _ ⟨r, rfl⟩
      simp only [MonoidHom.mem_ker, MonoidHom.div_apply, Pi.evalMonoidHom_apply,
        Pi.constMonoidHom_apply, Function.const_apply, div_self'])

end Positive
/-- A gluing pattern: finitely many disjoint oriented triangles `Face`, side `(f, i)` running from
`v_i` to `v_{i+1}` counterclockwise, and a partial matching of their sides as an involution
`pair` (a side fixed by `pair` is unmatched, a boundary segment).
See more: fomin-shapiro-thurston-triangulated-surfaces, Remark 2.8.
Catalogue: qt-con-triangulated-surface-as-a-gluing-of-triangles. -/
structure TriangleGluing where
  /-- The triangles. -/ Face : Type
  [fintypeFace : Fintype Face]
  /-- The side matched with a side, or the side itself if unmatched. -/
  pair : Face × Fin 3 → Face × Fin 3
  pair_involutive : Function.Involutive pair

attribute [instance] TriangleGluing.fintypeFace
namespace TriangleGluing
variable (G : TriangleGluing)

/-- Two sides carry the same edge when they are equal or matched.
See more: fomin-shapiro-thurston-triangulated-surfaces, Remark 2.8.
Catalogue: qt-con-triangulated-surface-as-a-gluing-of-triangles. -/
def sideSetoid : Setoid (G.Face × Fin 3) where
  r p q := q = p ∨ q = G.pair p
  iseqv := ⟨fun _ => Or.inl rfl,
    fun {p q} h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr (by rw [h, G.pair_involutive]),
    fun {p q r} h₁ h₂ => by
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (G.pair_involutive _)]⟩

/-- The combinatorial triangulation of the gluing: the edges are the classes of sides, the side
`i` of the face `f` carries the class of `(f, i)`.
See more: fomin-shapiro-thurston-triangulated-surfaces, Remark 2.8.
Catalogue: qt-con-triangulated-surface-as-a-gluing-of-triangles. -/
def triangulation : CombinatorialTriangulation where
  Edge := Quotient G.sideSetoid
  Face := G.Face
  fintypeEdge := Fintype.ofFinite _
  decidableEqEdge := Classical.decEq _
  side f i := Quotient.mk G.sideSetoid (f, i)
  card_side e := by
    induction e using Quotient.inductionOn with | h q => ?_
    have hs : {p : G.Face × Fin 3 | Quotient.mk G.sideSetoid p = Quotient.mk _ q} =
        {q, G.pair q} := by
      ext p
      simp only [Set.mem_ofPred_eq, Quotient.eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      change q = p ∨ q = G.pair p ↔ _
      refine ⟨fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ?_,
        fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ?_⟩ <;>
        rw [h, G.pair_involutive]
    change Nat.card ↥{p : G.Face × Fin 3 | Quotient.mk G.sideSetoid p = Quotient.mk _ q} ∈ _
    rw [Nat.card_coe_set_eq, hs]
    by_cases h : q = G.pair q
    · rw [← h, Set.pair_eq_singleton, Set.ncard_singleton]; simp
    · rw [Set.ncard_pair h]; simp

/-- The gluing relation on `⊔_f (Δ² ∖ vertices)`: `(f, e_{i+1}(t)) ~ (g, e_{j+1}(1 - t))` for two
distinct matched sides, so that the orientations of the triangles agree across each glued pair.
See more: fomin-shapiro-thurston-triangulated-surfaces, Remark 2.8.
Catalogue: qt-con-triangulated-surface-as-a-gluing-of-triangles. -/
def gluingRel (x y : G.triangulation.CutSurface) : Prop :=
  ∃ f g i j t, (f, i) ≠ (g, j) ∧ G.triangulation.side f i = G.triangulation.side g j ∧
    x.1 = f ∧ x.2.1 = triangleEdge i t ∧ y.1 = g ∧ y.2.1 = triangleEdge j (σ t)

/-- The glued surface, its marked points (the images of the vertices) removed.
See more: fomin-shapiro-thurston-triangulated-surfaces, Remark 2.8.
Catalogue: qt-con-triangulated-surface-as-a-gluing-of-triangles. -/
def Space : Type := Quot G.gluingRel

/-- The quotient topology on the glued surface.
See more: fomin-shapiro-thurston-triangulated-surfaces, Remark 2.8.
Catalogue: qt-con-triangulated-surface-as-a-gluing-of-triangles. -/
instance : TopologicalSpace G.Space := inferInstanceAs (TopologicalSpace (Quot _))

/-- The ideal triangulation of the glued surface whose triangles are the given ones.
See more: fomin-shapiro-thurston-triangulated-surfaces, Remark 2.8.
Catalogue: qt-con-triangulated-surface-as-a-gluing-of-triangles. -/
def idealRealization : G.triangulation.IdealRealization G.Space where
  toFun := ⟨Quot.mk _, continuous_quot_mk⟩
  isQuotientMap := isQuotientMap_quot_mk
  apply_eq_iff _ _ := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

end TriangleGluing
/-- Bonahon–Liu's cases of a diagonal exchange: coincidences among the sides of its square.
See more: bonahon-liu-quantum-teichmuller-representations, §5, unnumbered.
Catalogue: qt-def-classification-of-diagonal-exchange-configurations-cases-1-5. -/
inductive DiagonalExchangeCase
  /-- 1: all distinct (embedded). -/ | one
  /-- 2: `λ_j = λ_l`, `λ_k ≠ λ_m`. -/ | two
  /-- 2': `λ_k = λ_m`, `λ_j ≠ λ_l`. -/ | two'
  /-- 3: `λ_j = λ_k`, `λ_l ≠ λ_m` (or `λ_l = λ_m`, `λ_j ≠ λ_k`). -/ | three
  /-- 3': `λ_j = λ_m`, `λ_k ≠ λ_l` (or `λ_k = λ_l`, `λ_j ≠ λ_m`). -/ | three'
  /-- 4: `λ_j = λ_l`, `λ_k = λ_m`. -/ | four
  /-- 5: `λ_j = λ_k`, `λ_l = λ_m`. -/ | five
  /-- 5': `λ_j = λ_m`, `λ_k = λ_l`. -/ | five'
  deriving DecidableEq

/-- The case of the square with sides `λ_j, λ_k, λ_l, λ_m` (counterclockwise, the diagonal from the
`λ_j λ_k` corner to the `λ_l λ_m` corner), up to the rotation by `π`. Tuples with an edge on
three sides (impossible in a triangulation) get the first case whose test they meet.
See more: bonahon-liu-quantum-teichmuller-representations, §5, unnumbered.
Catalogue: qt-def-classification-of-diagonal-exchange-configurations-cases-1-5. -/
def DiagonalExchangeCase.classify {α : Type*} [DecidableEq α] (j k l m : α) :
    DiagonalExchangeCase :=
  if j = l then (if k = m then four else two)
  else if k = m then two'
  else if j = k ∨ l = m then (if j = k ∧ l = m then five else three)
  else if j = m ∨ k = l then (if j = m ∧ k = l then five' else three')
  else one

/-- The case of the flip of `Δ` at the sides `(f, i)`, `(g, j)` carrying its diagonal:
`λ_j, λ_k, λ_l, λ_m = g(j+2), f(i+1), f(i+2), g(j+1)`.
See more: bonahon-liu-quantum-teichmuller-representations, §5, unnumbered.
Catalogue: qt-def-classification-of-diagonal-exchange-configurations-cases-1-5. -/
def CombinatorialTriangulation.diagonalExchangeCase (Δ : CombinatorialTriangulation)
    (f g : Δ.Face) (i j : Fin 3) : DiagonalExchangeCase :=
  .classify (Δ.side g (j + 2)) (Δ.side f (i + 1)) (Δ.side f (i + 2)) (Δ.side g (j + 1))

namespace Matrix.SpecialLinearGroup
variable (n : ℕ) (π C : Type*) [Group π] [MulAction π C]

/-- The positive elements of `X̃_{G,Ŝ}(ℝ)/G(ℝ)`, `G(ℝ) = PGL_{n+1}(ℝ)`, relative to `T`: classes of
pairs `(ρ, β)` whose restriction `[β ∘ q]` to every quadrilateral `q` of `T` (the Farey vertices of
a lift, `Fin 4 → C`) lies in `Conf⁺_4(B(ℝ))`, positive up to `PGL_{n+1}(ℝ)` (FG's `G(ℝ)`-orbits).
See more: fock-goncharov-moduli-local-systems, p. 86, unnumbered.
Catalogue: qt-def-positive-element-of-x-g-r-g-r-relative-to-a-triangulation. -/
def positiveFramedClasses {Q : Type*} (quad : Q → Fin 4 → C) :
    Set (orbitRel.Quotient (ProjGenLinGroup (Fin (n + 1)) ℝ)
      (EquivariantPair π (ProjGenLinGroup (Fin (n + 1)) ℝ) C (FlagVariety n ℝ))) :=
  {x | ∃ p, Quotient.mk'' p = x ∧ ∀ e, ∃ h : ProjGenLinGroup (Fin (n + 1)) ℝ,
    configurationSpace.mk (fun v => h • p.1.2 (quad e v)) ∈ positiveConfigurations n 4}

end Matrix.SpecialLinearGroup
