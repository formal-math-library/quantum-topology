/-
Tests for the State Sum Property and the Elementary Cases of a family of traces.
-/
import Canon.QuantumTrace.StateSumProperty
import Canon.QuantumTrace.Trace.Sanity
import Canon.Lemmas.QuantumTrace.TriangleValues
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the State Sum Property and the Elementary Cases

`Skein.HasStateSumAndElementaryCases` and its two halves are tested on the ideal triangle, on
the square cut along a diagonal into two triangles, and on the square obtained from the disjoint
union of two triangles.

* Over the complex numbers, the families with the two properties are the quantum traces in the
  sense of `Skein.IsQuantumTrace`: the values of the Elementary Cases, written here in the
  generators of the two sides of a corner, are the Weyl ordered monomials used there.
* The values of the Elementary Cases satisfy the relations that the skein relation imposes on
  two arcs around one corner, or around two corners, whose ends on a common side are exchanged;
  the first of them ties the values of the arcs around a corner to those of the returning arcs.
* The arcs of the Elementary Cases exist in the ideal triangle; a returning arc whose first end
  along the side is the lower one is not among them.
* The sums of the State Sum Property are finite sums: the pairs of stated tangles of the pieces
  that glue to a stated tangle are the members of a finite set, over which the sum runs.
* For the arc of the square that crosses the diagonal once, the sum has two terms, one for each
  state of the point on the diagonal; for an arc that stays in one triangle it has one term,
  whose second factor is the value `1` of the empty tangle; the same arc, when the square is
  glued from the disjoint union of the two triangles, is sent to the value of its one lift.
  With the Elementary Cases the value on the arc across the diagonal is computed.
* A family with the State Sum Property is determined on a glued tangle by its values on the two
  pieces, and on a tangle of a surface glued to itself by its values on the surface that was
  glued.
* The family that sends every stated tangle to `1`, which exists for suitable `w`, has neither
  property: the arc across the diagonal has two compatible states, not one, and an arc around a
  corner with states `-` and `+` must go to `0`.
-/

namespace Skein.StateSumPropertySanity

open scoped Manifold ContDiff TensorProduct
open MulOpposite Surface Surface.IdealTriangulation Surface.IdealRealization
open IsQuantumTrace QuantumTraceSanity HasStateSumAndElementaryCases

/-! ### The values of the Elementary Cases -/

section Values

variable {F E : Type*} [Fintype F] [Subsingleton F] (w : ℂˣ) (side : F → Fin 3 → E) (f : F)

/-- The value of a returning arc is the value `IsQuantumTrace.returnValue` of the quantum
trace. -/
theorem returnArcValue_eq_returnValue (ε₁ ε₂ : ℤˣ) :
    returnArcValue w ε₁ ε₂ = returnValue w ε₁ ε₂ := by
  rw [returnArcValue, returnValue]
  push_cast
  rfl

/-- **The value of an arc around a corner is a Weyl ordered monomial.**  In a triangle with
three different edges, the value `w ^ (-ε₁ ε₂) Z₁ ^ ε₁ Z₂ ^ ε₂` of an arc around a corner is
the value `IsQuantumTrace.cornerValue` of the quantum trace: the Weyl ordered monomial with the
exponent `ε₁` at the edge of the side `k + 1` and `ε₂` at the edge of the side `k`. -/
theorem cornerArcValue_eq_cornerValue (hside : Function.Injective (side f)) (k : Fin 3)
    (ε₁ ε₂ : ℤˣ) :
    cornerArcValue w side f k ε₁ ε₂ = cornerValue w side f k ε₁ ε₂ := by
  classical
  by_cases he : ε₁ = -1 ∧ ε₂ = 1
  · rw [cornerArcValue, if_pos he, cornerValue, if_pos he]
  · rw [cornerArcValue, if_neg he, cornerValue_eq_smul w side f hside k ε₁ ε₂ he]

/-- **The generators in the other order.**  In a triangle with three different edges, the value
of an arc around a corner with states other than `(-, +)` is also `w ^ (ε₁ ε₂) Z₂ ^ ε₂ Z₁ ^ ε₁`:
the Weyl ordering does not depend on the order of the two generators. -/
theorem cornerArcValue_eq_smul_swap (hside : Function.Injective (side f)) (k : Fin 3)
    (ε₁ ε₂ : ℤˣ) (he : ¬ (ε₁ = -1 ∧ ε₂ = 1)) :
    open Classical in
    cornerArcValue w side f k ε₁ ε₂ =
      ((w ^ ((ε₁ : ℤ) * (ε₂ : ℤ)) : ℂˣ) : ℂ) •
        (((ChekhovFock.gen w side (side f k) ^ (ε₂ : ℤ) : (ChekhovFock ℂ w side)ˣ) :
            ChekhovFock ℂ w side) *
          ((ChekhovFock.gen w side (side f (k + 1)) ^ (ε₁ : ℤ) : (ChekhovFock ℂ w side)ˣ) :
            ChekhovFock ℂ w side)) := by
  rw [cornerArcValue_eq_cornerValue w side f hside, cornerValue_eq_smul' w side f hside k ε₁ ε₂ he]

/-- The values of the arcs around a corner of a triangle with three different edges lie in the
balanced Chekhov–Fock algebra. -/
theorem cornerArcValue_mem_balanced (hside : Function.Injective (side f)) (k : Fin 3)
    (ε₁ ε₂ : ℤˣ) :
    cornerArcValue w side f k ε₁ ε₂ ∈ ChekhovFock.balanced w side := by
  rw [cornerArcValue_eq_cornerValue w side f hside]
  exact IsQuantumTrace.cornerValue_mem_balanced w side f hside k ε₁ ε₂

/-- **Two arcs around one corner.**  In a triangle with three different edges, let `α (μ, ν)` be
the value of the arc around the corner `k` with states `μ` and `ν`, and `c (μ, ν)` the value of
the returning arc.  Then
`α (+, ε') * α (-, ε) = w⁻⁴ • α (-, ε') * α (+, ε) + w * c (ε, ε')`.
This is the skein relation for the two arcs when their ends on the first side are exchanged:
it ties the values of the two Elementary Cases to each other. -/
theorem cornerArcValue_one_mul_cornerArcValue_neg_one (hside : Function.Injective (side f))
    (k : Fin 3) (ε ε' : ℤˣ) :
    cornerArcValue w side f k 1 ε' * cornerArcValue w side f k (-1) ε =
      ((w⁻¹ ^ 4 : ℂˣ) : ℂ) •
          (cornerArcValue w side f k (-1) ε' * cornerArcValue w side f k 1 ε) +
        algebraMap ℂ (ChekhovFock ℂ w side) ((w : ℂ) * returnArcValue w ε ε') := by
  simp only [cornerArcValue_eq_cornerValue w side f hside, returnArcValue_eq_returnValue]
  rw [cornerValue_one_mul_cornerValue_neg_one w side f hside k ε ε', cupValue_eq, sub_eq_add_neg,
    ← map_neg]
  congr 2
  have h : ((w⁻¹ ^ 5 : ℂˣ) : ℂ) * ((w ^ 6 : ℂˣ) : ℂ) = (w : ℂ) := by
    rw [← Units.val_mul]
    congr 1
    group
  rw [neg_mul, mul_neg, neg_neg, ← mul_assoc, h]

/-- **Arcs around two corners.**  In a triangle with three different edges, let `α k (μ, ν)` be
the value of the arc around the corner `k` with states `μ` and `ν`.  Then
`α (k + 1) (ε', +) * α k (-, ε) = w⁻⁴ • α (k + 1) (ε', -) * α k (+, ε) - w⁻⁵ • α (k + 2) (ε, ε')`.
This is the skein relation for two arcs that meet the side `k + 1`, when their ends on it are
exchanged: the arc around the third corner appears. -/
theorem cornerArcValue_succ_mul_cornerArcValue (hside : Function.Injective (side f))
    (k : Fin 3) (ε ε' : ℤˣ) :
    cornerArcValue w side f (k + 1) ε' 1 * cornerArcValue w side f k (-1) ε =
      ((w⁻¹ ^ 4 : ℂˣ) : ℂ) •
          (cornerArcValue w side f (k + 1) ε' (-1) * cornerArcValue w side f k 1 ε) -
        ((w⁻¹ ^ 5 : ℂˣ) : ℂ) • cornerArcValue w side f (k + 2) ε ε' := by
  simp only [cornerArcValue_eq_cornerValue w side f hside]
  exact cornerValue_succ_mul_cornerValue w side f hside k ε ε'

end Values

/-! ### The two properties and the quantum trace -/

section Elementary

variable {w : ℂˣ} {Tr : Family ℂ w} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type} [Fintype F] [Subsingleton F]
  {lam : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o) {f : F}
  {K : StatedSurfaceTangle (𝓡∂ 2) S} {p₁ p₂ : S × ℝ} {ε₁ ε₂ : ℤˣ} {k : Fin 3}

/-- **The arcs of the Elementary Cases and their values.**  In a triangle with three different
edges, a stated tangle is one of the arcs of the Elementary Cases with the value `x` exactly
when `IsQuantumTrace.IsElementaryValue` prescribes the value `x` for it. -/
theorem isElementaryCase_iff_isElementaryValue (w : ℂˣ) (lam : IdealTriangulation S F E) (f : F)
    (hside : Function.Injective (lam.side f)) (K : StatedSurfaceTangle (𝓡∂ 2) S)
    (x : ChekhovFock ℂ w lam.side) :
    IsElementaryCase w lam f K x ↔ IsElementaryValue w lam f K x := by
  simp only [IsElementaryCase, IsElementaryValue,
    cornerArcValue_eq_cornerValue w lam.side f hside, returnArcValue_eq_returnValue]

/-- **The two properties of a quantum trace.**  Over the complex numbers, a family of
homomorphisms is a quantum trace in the sense of `Skein.IsQuantumTrace` exactly when it has the
State Sum Property and the Elementary Cases. -/
theorem isQuantumTrace_iff (w : ℂˣ) (Tr : Family ℂ w) :
    IsQuantumTrace w Tr ↔ HasStateSumAndElementaryCases w Tr :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun S _ _ _ o F E _ _ lam hl f hside K x hx =>
      h.2.2 S o F E lam hl f hside K x
        ((isElementaryCase_iff_isElementaryValue w lam f hside K x).1 hx)⟩,
    fun h => ⟨h.1.1, h.1.2, fun S _ _ _ o F E _ _ lam hl f hside K x hx =>
      h.2 S o F E lam hl f hside K x
        ((isElementaryCase_iff_isElementaryValue w lam f hside K x).2 hx)⟩⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The labels of the two sides of a corner.**  Let `lam` be a triangle with three different
sides, and `Z₁`, `Z₂` the generators of its sides `k + 1` and `k`.  Then `Z₁ Z₂ = w² Z₂ Z₁`: an
arc from the side `k + 1` to the side `k` goes from the side `λ₁` to the side `λ₂` of the
Elementary Cases. -/
theorem gen_succ_mul_gen (w : ℂˣ) (lam : IdealTriangulation S F E) (f : F)
    (hside : Function.Injective (lam.side f)) (k : Fin 3) :
    open Classical in
    (ChekhovFock.gen w lam.side (lam.side f (k + 1)) : ChekhovFock ℂ w lam.side) *
        ChekhovFock.gen w lam.side (lam.side f k) =
      ((w ^ 2 : ℂˣ) : ℂ) • ((ChekhovFock.gen w lam.side (lam.side f k) :
        ChekhovFock ℂ w lam.side) * ChekhovFock.gen w lam.side (lam.side f (k + 1))) :=
  gen_mul_gen_corner w lam.side f hside k

/-- **An arc around a corner.**  Let `lam` be a triangle with three different sides, and `Z₁`,
`Z₂` the generators of its sides `k + 1` and `k`.  A family with the two properties sends a
vertical arc from the side `k + 1`, with state `ε₁`, to the side `k`, with state `ε₂`, to
`w ^ (-ε₁ ε₂) Z₁ ^ ε₁ Z₂ ^ ε₂`, unless `(ε₁, ε₂) = (-, +)`. -/
theorem tr_cornerArc (hTr : HasStateSumAndElementaryCases w Tr)
    (hside : Function.Injective (lam.side f)) (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (h₁ : p₁.1 ∈ lam.edgeSet (lam.side f (k + 1))) (h₂ : p₂.1 ∈ lam.edgeSet (lam.side f k))
    (he : ¬ (ε₁ = -1 ∧ ε₂ = 1)) :
    open Classical in
    (Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K)) : ChekhovFock ℂ w lam.side) =
      ((w ^ (-((ε₁ : ℤ) * (ε₂ : ℤ))) : ℂˣ) : ℂ) •
        (((ChekhovFock.gen w lam.side (lam.side f (k + 1)) ^ (ε₁ : ℤ) :
            (ChekhovFock ℂ w lam.side)ˣ) : ChekhovFock ℂ w lam.side) *
          ((ChekhovFock.gen w lam.side (lam.side f k) ^ (ε₂ : ℤ) :
            (ChekhovFock ℂ w lam.side)ˣ) : ChekhovFock ℂ w lam.side)) := by
  rw [hTr.2 S o F E lam h f hside K _ ⟨p₁, p₂, ε₁, ε₂, k, hK, Or.inl ⟨h₁, h₂, rfl⟩⟩,
    cornerArcValue, if_neg he]

/-- **An arc around a corner with states `-` and `+`.**  A family with the two properties sends
a vertical arc from the side `k + 1` of a triangle, with state `-`, to the side `k`, with state
`+`, to `0`. -/
theorem tr_cornerArc_neg_pos (hTr : HasStateSumAndElementaryCases w Tr)
    (hside : Function.Injective (lam.side f)) (hK : K.IsVerticalArc p₁ p₂ (-1) 1)
    (h₁ : p₁.1 ∈ lam.edgeSet (lam.side f (k + 1))) (h₂ : p₂.1 ∈ lam.edgeSet (lam.side f k)) :
    (Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K)) : ChekhovFock ℂ w lam.side) = 0 := by
  rw [hTr.2 S o F E lam h f hside K _ ⟨p₁, p₂, -1, 1, k, hK, Or.inl ⟨h₁, h₂, rfl⟩⟩,
    cornerArcValue, if_pos ⟨rfl, rfl⟩]

/-- **An arc that returns to its side.**  Let `lam` be a triangle with three different sides.
A family with the two properties sends a vertical arc with both ends on the side `k`, whose
first end, with state `ε₁`, is higher than the second, with state `ε₂`, and comes before it in
the direction of the side, to the complex number `0` if `ε₁ = ε₂`, `-w⁻⁵` if
`(ε₁, ε₂) = (+, -)` and `w⁻¹` if `(ε₁, ε₂) = (-, +)`. -/
theorem tr_returnArc (hTr : HasStateSumAndElementaryCases w Tr)
    (hside : Function.Injective (lam.side f)) {t₁ t₂ : ℝ} (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (h₁ : lam.IsSidePoint f k t₁ p₁.1) (h₂ : lam.IsSidePoint f k t₂ p₂.1) (ht : t₁ < t₂)
    (hh : p₂.2 < p₁.2) :
    (Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K)) : ChekhovFock ℂ w lam.side) =
      algebraMap ℂ (ChekhovFock ℂ w lam.side)
        (if ε₁ = ε₂ then 0 else if ε₁ = 1 then -(w : ℂ)⁻¹ ^ 5 else (w : ℂ)⁻¹) := by
  rw [hTr.2 S o F E lam h f hside K _
    ⟨p₁, p₂, ε₁, ε₂, k, hK, Or.inr ⟨hh, ⟨t₁, t₂, h₁, h₂, ht⟩, rfl⟩⟩, returnArcValue]

end Elementary

/-! ### The sums are finite -/

section General

variable {w : ℂˣ}

/-- The State Sum Property of `Tr` for two surfaces, with finite sums: whenever `(S, lam)` is
glued from `(S₁, lam₁)` and `(S₂, lam₂)` along a boundary edge of each by smooth maps that
preserve the orientations, and the stated tangle `K` of `S` is glued from stated tangles of the
two pieces, the pairs of stated tangles that glue to `K` are the members of a finite set `s`, and
the embedding of the gluing sends the value of `Tr` on `K` to the sum over `s` of the tensors of
the values of `Tr` on the two members of the pair. -/
def HasFiniteGluingSums (Tr : Family ℂ w) : Prop :=
  ∀ (S₁ S₂ S : Type) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
    [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
    [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
    (o₂ : Manifold.Orientation (𝓡∂ 2) S₂) (o : Manifold.Orientation (𝓡∂ 2) S)
    (F₁ F₂ F E₁ E₂ E : Type) [Fintype F₁] [Fintype F₂] [Fintype F]
    (lam₁ : IdealTriangulation S₁ F₁ E₁) (lam₂ : IdealTriangulation S₂ F₂ E₂)
    (lam : IdealTriangulation S F E) (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁)
    (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (h : lam.IsSmooth (𝓡∂ 2) o) (G : Gluing lam₁ lam₂ lam),
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁ → o₁.Preserves o G.map₁ →
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂ → o₂.Preserves o G.map₂ →
    ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁)
      (K₂ : StatedSurfaceTangle (𝓡∂ 2) S₂), StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂ →
      ∃ s : Finset (StatedSurfaceTangle (𝓡∂ 2) S₁ × StatedSurfaceTangle (𝓡∂ 2) S₂),
        (∀ L₁ L₂, StatedTangle.IsGluing G.map₁ G.map₂ K L₁ L₂ ↔ (L₁, L₂) ∈ s) ∧
        G.chekhovFockHom w
            (Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K)) : ChekhovFock ℂ w lam.side) =
          ∑ L ∈ s,
            (Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ ℂ _ L.1)) :
                ChekhovFock ℂ w lam₁.side) ⊗ₜ[ℂ]
              (Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ ℂ _ L.2)) :
                ChekhovFock ℂ w lam₂.side)

/-- The State Sum Property of `Tr` for one surface, with finite sums: whenever `(S, lam)` comes
from `(S₁, lam₁)` by gluing two of its boundary edges to each other by a smooth map that
preserves the orientations, and the stated tangle `K` of `S` is glued from a stated tangle of
`S₁`, the stated tangles that glue to `K` are the members of a finite set `s`, and the embedding
of the gluing sends the value of `Tr` on `K` to the sum of the values of `Tr` on the members of
`s`. -/
def HasFiniteSelfGluingSums (Tr : Family ℂ w) : Prop :=
  ∀ (S₁ S : Type) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
    [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
    (o : Manifold.Orientation (𝓡∂ 2) S) (F₁ F E₁ E : Type) [Fintype F₁] [Fintype F]
    (lam₁ : IdealTriangulation S₁ F₁ E₁) (lam : IdealTriangulation S F E)
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h : lam.IsSmooth (𝓡∂ 2) o) (G : SelfGluing lam₁ lam),
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map → o₁.Preserves o G.map →
    ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁),
      StatedTangle.IsSelfGluing G.map K K₁ →
      ∃ s : Finset (StatedSurfaceTangle (𝓡∂ 2) S₁),
        (∀ L, StatedTangle.IsSelfGluing G.map K L ↔ L ∈ s) ∧
        G.balancedHom w (Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K))) =
          ∑ L ∈ s, Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ ℂ _ L))

/-- **The sums are finite sums.**  A family has the State Sum Property exactly when it has it
with finite sums, over the finite sets of the stated tangles of the pieces that glue to the
given one: the value `0` that a `finsum` takes on an infinite family is never used. -/
theorem stateSumProperty_iff_finite (Tr : Family ℂ w) :
    StateSumProperty w Tr ↔ HasFiniteGluingSums Tr ∧ HasFiniteSelfGluingSums Tr := by
  refine ⟨fun hTr => ⟨?_, ?_⟩, fun hTr => ⟨?_, ?_⟩⟩
  · intro S₁ S₂ S _ _ _ _ _ _ _ _ _ o₁ o₂ o F₁ F₂ F E₁ E₂ E _ _ _ lam₁ lam₂ lam h₁ h₂ h G hG₁ ho₁
      hG₂ ho₂ K K₁ K₂ hK
    obtain ⟨s, hs, e⟩ := exists_finset_stateSum_eq_sum (R := ℂ)
      (fun L₁ => (Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ ℂ _ L₁)) :
        ChekhovFock ℂ w lam₁.side))
      (fun L₂ => (Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ ℂ _ L₂)) :
        ChekhovFock ℂ w lam₂.side)) (j₁ := G.map₁) (j₂ := G.map₂) (K := K)
    exact ⟨s, hs, (hTr.1 S₁ S₂ S o₁ o₂ o F₁ F₂ F E₁ E₂ E lam₁ lam₂ lam h₁ h₂ h G hG₁ ho₁ hG₂
      ho₂ K K₁ K₂ hK).trans e⟩
  · intro S₁ S _ _ _ _ _ _ o₁ o F₁ F E₁ E _ _ lam₁ lam h₁ h G hG ho K K₁ hK
    obtain ⟨s, hs, e⟩ := exists_finset_selfStateSum_eq_sum
      (fun L => Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ ℂ _ L))) (j := G.map) (K := K)
    exact ⟨s, hs, (hTr.2 S₁ S o₁ o F₁ F E₁ E lam₁ lam h₁ h G hG ho K K₁ hK).trans e⟩
  · intro S₁ S₂ S _ _ _ _ _ _ _ _ _ o₁ o₂ o F₁ F₂ F E₁ E₂ E _ _ _ lam₁ lam₂ lam h₁ h₂ h G hG₁ ho₁
      hG₂ ho₂ K K₁ K₂ hK
    obtain ⟨s, hs, e⟩ := hTr.1 S₁ S₂ S o₁ o₂ o F₁ F₂ F E₁ E₂ E lam₁ lam₂ lam h₁ h₂ h G hG₁ ho₁
      hG₂ ho₂ K K₁ K₂ hK
    exact e.trans (stateSum_eq_sum (R := ℂ)
      (fun L₁ => (Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ ℂ _ L₁)) :
        ChekhovFock ℂ w lam₁.side))
      (fun L₂ => (Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ ℂ _ L₂)) :
        ChekhovFock ℂ w lam₂.side)) s hs).symm
  · intro S₁ S _ _ _ _ _ _ o₁ o F₁ F E₁ E _ _ lam₁ lam h₁ h G hG ho K K₁ hK
    obtain ⟨s, hs, e⟩ := hTr.2 S₁ S o₁ o F₁ F E₁ E lam₁ lam h₁ h G hG ho K K₁ hK
    exact e.trans (selfStateSum_eq_sum
      (fun L => Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ ℂ _ L))) s hs).symm

/-! ### A family with the property is determined by its values on the pieces -/

/-- The families `Tr` and `Tr'` agree across gluings of two surfaces: whenever `(S, lam)` is
glued from `(S₁, lam₁)` and `(S₂, lam₂)` along a boundary edge of each by smooth maps that
preserve the orientations, and `Tr` and `Tr'` take the same value on every stated tangle of
`S₁` and on every stated tangle of `S₂`, they take the same value on every stated tangle of `S`
that is glued from stated tangles of the two pieces. -/
def AgreeAcrossGluings (Tr Tr' : Family ℂ w) : Prop :=
  ∀ (S₁ S₂ S : Type) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
    [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
    [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
    (o₂ : Manifold.Orientation (𝓡∂ 2) S₂) (o : Manifold.Orientation (𝓡∂ 2) S)
    (F₁ F₂ F E₁ E₂ E : Type) [Fintype F₁] [Fintype F₂] [Fintype F]
    (lam₁ : IdealTriangulation S₁ F₁ E₁) (lam₂ : IdealTriangulation S₂ F₂ E₂)
    (lam : IdealTriangulation S F E) (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁)
    (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (h : lam.IsSmooth (𝓡∂ 2) o) (G : Gluing lam₁ lam₂ lam),
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁ → o₁.Preserves o G.map₁ →
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂ → o₂.Preserves o G.map₂ →
    (∀ L, Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ ℂ _ L)) =
      Tr' S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ ℂ _ L))) →
    (∀ L, Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ ℂ _ L)) =
      Tr' S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ ℂ _ L))) →
    ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁)
      (K₂ : StatedSurfaceTangle (𝓡∂ 2) S₂), StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂ →
      Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K)) =
        Tr' S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K))

/-- The families `Tr` and `Tr'` agree across gluings of one surface: whenever `(S, lam)` comes
from `(S₁, lam₁)` by gluing two of its boundary edges to each other by a smooth map that
preserves the orientations, and `Tr` and `Tr'` take the same value on every stated tangle of
`S₁`, they take the same value on every stated tangle of `S` that is glued from a stated tangle
of `S₁`. -/
def AgreeAcrossSelfGluings (Tr Tr' : Family ℂ w) : Prop :=
  ∀ (S₁ S : Type) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
    [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
    (o : Manifold.Orientation (𝓡∂ 2) S) (F₁ F E₁ E : Type) [Fintype F₁] [Fintype F]
    (lam₁ : IdealTriangulation S₁ F₁ E₁) (lam : IdealTriangulation S F E)
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h : lam.IsSmooth (𝓡∂ 2) o) (G : SelfGluing lam₁ lam),
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map → o₁.Preserves o G.map →
    (∀ L, Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ ℂ _ L)) =
      Tr' S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ ℂ _ L))) →
    ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁),
      StatedTangle.IsSelfGluing G.map K K₁ →
      Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K)) =
        Tr' S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K))

/-- **The values on the pieces determine the values on the glued tangles.**  Two families with
the State Sum Property that agree on the pieces of a gluing, of two surfaces or of one surface
to itself, agree on every stated tangle that is glued from stated tangles of the pieces: the
embeddings of the Chekhov–Fock algebras are injective, and the two sums are equal term by
term. -/
theorem agree_of_stateSumProperty {Tr Tr' : Family ℂ w} (hTr : StateSumProperty w Tr)
    (hTr' : StateSumProperty w Tr') :
    AgreeAcrossGluings Tr Tr' ∧ AgreeAcrossSelfGluings Tr Tr' := by
  refine ⟨?_, ?_⟩
  · intro S₁ S₂ S _ _ _ _ _ _ _ _ _ o₁ o₂ o F₁ F₂ F E₁ E₂ E _ _ _ lam₁ lam₂ lam h₁ h₂ h G hG₁ ho₁
      hG₂ ho₂ e₁ e₂ K K₁ K₂ hK
    refine Subtype.ext (G.chekhovFockHom_injective w ?_)
    rw [hTr.1 S₁ S₂ S o₁ o₂ o F₁ F₂ F E₁ E₂ E lam₁ lam₂ lam h₁ h₂ h G hG₁ ho₁ hG₂ ho₂ K K₁ K₂
      hK, hTr'.1 S₁ S₂ S o₁ o₂ o F₁ F₂ F E₁ E₂ E lam₁ lam₂ lam h₁ h₂ h G hG₁ ho₁ hG₂ ho₂ K K₁
      K₂ hK]
    exact finsum_congr fun L => finsum_congr fun _ => by rw [e₁, e₂]
  · intro S₁ S _ _ _ _ _ _ o₁ o F₁ F E₁ E _ _ lam₁ lam h₁ h G hG ho e₁ K K₁ hK
    refine G.balancedHom_injective w ?_
    rw [hTr.2 S₁ S o₁ o F₁ F E₁ E lam₁ lam h₁ h G hG ho K K₁ hK,
      hTr'.2 S₁ S o₁ o F₁ F E₁ E lam₁ lam h₁ h G hG ho K K₁ hK]
    exact finsum_congr fun L => finsum_congr fun _ => by rw [e₁]

end General

/-! ### The square cut along a diagonal -/

section Square

variable {w : ℂˣ} {Tr : Family ℂ w}

/-- **Two compatible states.**  The square is cut along its diagonal into two triangles.  A
family with the State Sum Property sends the arc across the diagonal, with states `ε₁` and `ε₂`
at its ends, after the embedding in the tensor product of the algebras of the two triangles, to
the sum over the two states `μ` of the point on the diagonal of the tensors of its values on the
two pieces of the arc, each with the state `μ` at its new end. -/
theorem chekhovFockHom_squareArc_eq_sum (hTr : StateSumProperty w Tr) (ε₁ ε₂ : ℤˣ) :
    GluingSanity.squareGluing.chekhovFockHom w
        (Tr _ IdealRealization.orientation (Fin 2) (Fin 5) GluingSanity.square square_isSmooth
          (op (CoarseStatedSkein.mk _ ℂ _ (squareArc ε₁ ε₂))) :
          ChekhovFock ℂ w GluingSanity.square.side) =
      ∑ μ : ℤˣ,
        (Tr _ IdealRealization.orientation (Fin 1) (Fin 3) GluingSanity.triangle
            gluingTriangle_isSmooth (op (CoarseStatedSkein.mk _ ℂ _ (lowerArc ε₁ μ))) :
            ChekhovFock ℂ w GluingSanity.triangle.side) ⊗ₜ[ℂ]
          (Tr _ IdealRealization.orientation (Fin 1) (Fin 3) GluingSanity.triangle
            gluingTriangle_isSmooth (op (CoarseStatedSkein.mk _ ℂ _ (upperArc ε₂ μ))) :
            ChekhovFock ℂ w GluingSanity.triangle.side) := by
  have key := hTr.1 _ _ _ _ _ _ (Fin 1) (Fin 1) (Fin 2) (Fin 3) (Fin 3) (Fin 5)
    GluingSanity.triangle GluingSanity.triangle GluingSanity.square gluingTriangle_isSmooth
    gluingTriangle_isSmooth square_isSmooth GluingSanity.squareGluing
    (contMDiff_map (fun _ => 0) (by decide) ![0, 1, 2] (by decide) ∞)
    (preserves_map (fun _ => 0) (by decide) ![0, 1, 2] (by decide))
    (contMDiff_map (fun _ => 1) (by decide) ![0, 3, 4] (by decide) ∞)
    (preserves_map (fun _ => 1) (by decide) ![0, 3, 4] (by decide))
    (squareArc ε₁ ε₂) (lowerArc ε₁ 1) (upperArc ε₂ 1)
    ((isGluing_squareArc_iff ε₁ ε₂ _ _).2 ⟨1, rfl, rfl⟩)
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [key, hu, Finset.sum_pair (by decide)]
  exact stateSum_eq_add (R := ℂ)
    (fun L => (Tr _ IdealRealization.orientation (Fin 1) (Fin 3) GluingSanity.triangle
      gluingTriangle_isSmooth (op (CoarseStatedSkein.mk _ ℂ _ L)) :
      ChekhovFock ℂ w GluingSanity.triangle.side))
    (fun L => (Tr _ IdealRealization.orientation (Fin 1) (Fin 3) GluingSanity.triangle
      gluingTriangle_isSmooth (op (CoarseStatedSkein.mk _ ℂ _ L)) :
      ChekhovFock ℂ w GluingSanity.triangle.side)) (K₁ := lowerArc ε₁ 1) (K₂ := upperArc ε₂ 1)
    (K₁' := lowerArc ε₁ (-1)) (K₂' := upperArc ε₂ (-1))
    (fun e => lowerArc_ne ε₁ (Prod.mk.inj e).1) fun L₁ L₂ => by
      rw [isGluing_squareArc_iff]
      constructor
      · rintro ⟨μ, rfl, rfl⟩
        rcases Int.units_eq_one_or μ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (e | e)
        · exact ⟨1, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩
        · exact ⟨-1, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩

/-- **One compatible state.**  An arc of the square around a corner of its first triangle does
not meet the diagonal.  A family with the State Sum Property sends it, after the embedding in
the tensor product, to the tensor of its value on the same arc of the triangle and of `1`, the
value on the empty tangle of the other triangle. -/
theorem chekhovFockHom_squareCornerArc_eq_tmul (hTr : StateSumProperty w Tr) (ε₁ ε₂ : ℤˣ) :
    GluingSanity.squareGluing.chekhovFockHom w
        (Tr _ IdealRealization.orientation (Fin 2) (Fin 5) GluingSanity.square square_isSmooth
          (op (CoarseStatedSkein.mk _ ℂ _ (squareCornerArc ε₁ ε₂))) :
          ChekhovFock ℂ w GluingSanity.square.side) =
      (Tr _ IdealRealization.orientation (Fin 1) (Fin 3) GluingSanity.triangle
          gluingTriangle_isSmooth (op (CoarseStatedSkein.mk _ ℂ _ (triangleCornerArc ε₁ ε₂))) :
          ChekhovFock ℂ w GluingSanity.triangle.side) ⊗ₜ[ℂ] 1 := by
  rw [hTr.1 _ _ _ _ _ _ (Fin 1) (Fin 1) (Fin 2) (Fin 3) (Fin 3) (Fin 5)
    GluingSanity.triangle GluingSanity.triangle GluingSanity.square gluingTriangle_isSmooth
    gluingTriangle_isSmooth square_isSmooth GluingSanity.squareGluing
    (contMDiff_map (fun _ => 0) (by decide) ![0, 1, 2] (by decide) ∞)
    (preserves_map (fun _ => 0) (by decide) ![0, 1, 2] (by decide))
    (contMDiff_map (fun _ => 1) (by decide) ![0, 3, 4] (by decide) ∞)
    (preserves_map (fun _ => 1) (by decide) ![0, 3, 4] (by decide))
    (squareCornerArc ε₁ ε₂) (triangleCornerArc ε₁ ε₂) (StatedTangle.empty (𝓡∂ 2) _ ℤˣ)
    ((isGluing_squareCornerArc_iff ε₁ ε₂ _ _).2 ⟨rfl, rfl⟩)]
  refine (stateSum_eq_tmul (R := ℂ)
    (fun L => (Tr _ IdealRealization.orientation (Fin 1) (Fin 3) GluingSanity.triangle
      gluingTriangle_isSmooth (op (CoarseStatedSkein.mk _ ℂ _ L)) :
      ChekhovFock ℂ w GluingSanity.triangle.side))
    (fun L => (Tr _ IdealRealization.orientation (Fin 1) (Fin 3) GluingSanity.triangle
      gluingTriangle_isSmooth (op (CoarseStatedSkein.mk _ ℂ _ L)) :
      ChekhovFock ℂ w GluingSanity.triangle.side)) (K₁ := triangleCornerArc ε₁ ε₂)
    (K₂ := StatedTangle.empty (𝓡∂ 2) _ ℤˣ) fun L₁ L₂ => by
      rw [isGluing_squareCornerArc_iff, Prod.mk.injEq]).trans ?_
  refine congrArg₂ (· ⊗ₜ[ℂ] ·) rfl ?_
  unfold CoarseStatedSkein.mk
  rw [← TangleSkein.one_def, op_one, map_one, OneMemClass.coe_one]

/-- **A surface glued to itself.**  The square is also obtained from the disjoint union of two
triangles by gluing a side of the first to a side of the second.  A family with the State Sum
Property sends the arc of the square around a corner of its first triangle, after the embedding
of the balanced algebra of the square in that of the two triangles, to its value on the one
stated tangle that glues to it: the same arc in the first of the two triangles. -/
theorem balancedHom_squareCornerArc_eq (hTr : StateSumProperty w Tr) (ε₁ ε₂ : ℤˣ) :
    GluingSanity.twoTrianglesSelfGluing.balancedHom w
        (Tr _ IdealRealization.orientation (Fin 2) (Fin 5) GluingSanity.square square_isSmooth
          (op (CoarseStatedSkein.mk _ ℂ _ (squareCornerArc ε₁ ε₂)))) =
      Tr _ IdealRealization.orientation (Fin 2) (Fin 6) GluingSanity.twoTriangles
        twoTriangles_isSmooth (op (CoarseStatedSkein.mk _ ℂ _ (twoTrianglesCornerArc ε₁ ε₂))) := by
  classical
  rw [hTr.2 _ _ _ _ (Fin 2) (Fin 2) (Fin 6) (Fin 5) GluingSanity.twoTriangles
    GluingSanity.square twoTriangles_isSmooth square_isSmooth GluingSanity.twoTrianglesSelfGluing
    (contMDiff_map id (by decide) ![0, 1, 2, 0, 3, 4] (by decide) ∞)
    (preserves_map id (by decide) ![0, 1, 2, 0, 3, 4] (by decide))
    (squareCornerArc ε₁ ε₂) (twoTrianglesCornerArc ε₁ ε₂)
    ((isSelfGluing_squareCornerArc_iff ε₁ ε₂ _).2 rfl)]
  exact (selfStateSum_eq_sum _ {twoTrianglesCornerArc ε₁ ε₂}
    (fun K₁ => by rw [isSelfGluing_squareCornerArc_iff, Finset.mem_singleton])).trans
    (Finset.sum_singleton _ _)

/-- **The two properties together.**  Let `Z₀` be the generator of the diagonal of the square
and `Z₁`, `Z₃` those of the sides through which the arc across the diagonal enters and leaves.
A family with the State Sum Property and the Elementary Cases sends this arc, with states `ε₁`,
`ε₂`, to the Weyl ordered monomial `[Z₀⁻¹ Z₁ ^ ε₁ Z₃ ^ ε₂]`, plus `[Z₀ Z₁ Z₃]` when both states
are `+`: of the two terms of the sum, the one with the state `+` on the diagonal survives only
then. -/
theorem tr_squareArc_eq_monomial_add (hTr : HasStateSumAndElementaryCases w Tr) (ε₁ ε₂ : ℤˣ) :
    (Tr _ IdealRealization.orientation (Fin 2) (Fin 5) GluingSanity.square square_isSmooth
        (op (CoarseStatedSkein.mk _ ℂ _ (squareArc ε₁ ε₂))) :
      ChekhovFock ℂ w GluingSanity.square.side) =
      ChekhovFock.monomial w GluingSanity.square.side ![-1, (ε₁ : ℤ), 0, ε₂, 0] +
        if ε₁ = 1 ∧ ε₂ = 1 then ChekhovFock.monomial w GluingSanity.square.side ![1, 1, 0, 1, 0]
        else 0 :=
  tr_squareArc ((isQuantumTrace_iff w Tr).2 hTr) ε₁ ε₂

end Square

/-! ### The arcs of the Elementary Cases in the ideal triangle -/

section Triangle

variable (w : ℂˣ)

/-- **Real arcs around a corner.**  In the thickened ideal triangle, for every `k` and all states
`ε₁`, `ε₂` there is a stated tangle which is a vertical arc from the middle of the side `k + 1`,
with state `ε₁`, to the middle of the side `k`, with state `ε₂`; it is one of the arcs of the
Elementary Cases, with the value `cornerArcValue w _ () k ε₁ ε₂`. -/
theorem exists_isElementaryCase_corner (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization triangleSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ triangle.IsSidePoint () (k + 1) (1 / 2) p₁.1 ∧
        triangle.IsSidePoint () k (1 / 2) p₂.1 ∧
        IsElementaryCase w triangle () K (cornerArcValue w triangleSide () k ε₁ ε₂) := by
  obtain ⟨K, hK⟩ := exists_isVerticalArc_corner (side := triangleSide) (L := ℤˣ)
    (fun _ _ _ h => h) () k (zero_ne_one (α := ℝ)) ε₁ ε₂
  have s₁ := triangle.isSidePoint_faceMap_sideAt () (k + 1) (t := 1 / 2) (by norm_num)
    (by norm_num)
  have s₂ := triangle.isSidePoint_faceMap_sideAt () k (t := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨K, _, _, hK, s₁, s₂, _, _, ε₁, ε₂, k, hK, Or.inl ⟨s₁.mem_edgeSet, s₂.mem_edgeSet, rfl⟩⟩

/-- **Real arcs that return to their side.**  In the thickened ideal triangle, for every `k` and
all states `ε₁`, `ε₂` there is a stated tangle which is a vertical arc from the point of the
side `k` at the parameter `1 / 3`, with state `ε₁`, to the point of the same side at the
parameter `2 / 3`, with state `ε₂`, the first end being the higher one; it is one of the arcs of
the Elementary Cases, with the value `returnArcValue w ε₁ ε₂`. -/
theorem exists_isElementaryCase_return (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization triangleSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ triangle.IsSidePoint () k (1 / 3) p₁.1 ∧
        triangle.IsSidePoint () k (2 / 3) p₂.1 ∧ p₂.2 < p₁.2 ∧
        IsElementaryCase w triangle () K
          (algebraMap ℂ (ChekhovFock ℂ w triangleSide) (returnArcValue w ε₁ ε₂)) := by
  obtain ⟨K, hK⟩ := exists_isVerticalArc_return (side := triangleSide) (L := ℤˣ)
    (fun _ _ _ h => h) () k (one_ne_zero (α := ℝ)) ε₁ ε₂
  have s₁ := triangle.isSidePoint_faceMap_sideAt () k (t := 1 / 3) (by norm_num) (by norm_num)
  have s₂ := triangle.isSidePoint_faceMap_sideAt () k (t := 2 / 3) (by norm_num) (by norm_num)
  exact ⟨K, _, _, hK, s₁, s₂, zero_lt_one, _, _, ε₁, ε₂, k, hK,
    Or.inr ⟨zero_lt_one, ⟨1 / 3, 2 / 3, s₁, s₂, by norm_num⟩, rfl⟩⟩

/-- **An arc that is not among the Elementary Cases.**  In the thickened ideal triangle there is
a vertical arc with both ends on the side `k`, at the parameters `1 / 3` and `2 / 3`, whose
first end is the lower one: it is not one of the arcs of the Elementary Cases, whatever the
value. -/
theorem exists_not_isElementaryCase_return (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization triangleSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ triangle.IsSidePoint () k (1 / 3) p₁.1 ∧
        triangle.IsSidePoint () k (2 / 3) p₂.1 ∧ p₁.2 < p₂.2 ∧
        ∀ x : ChekhovFock ℂ w triangleSide, ¬ IsElementaryCase w triangle () K x := by
  obtain ⟨K, p₁, p₂, hK, s₁, s₂, hh, hno⟩ := exists_not_isElementaryValue_return w k ε₁ ε₂
  exact ⟨K, p₁, p₂, hK, s₁, s₂, hh, fun x hx => hno x
    ((isElementaryCase_iff_isElementaryValue w triangle () injective_triangle_side K x).1 hx)⟩

/-- **The traces of the arcs around a corner.**  In the thickened ideal triangle, for every `k`
and all states `ε₁`, `ε₂` there is a vertical arc from the middle of the side `k + 1`, with
state `ε₁`, to the middle of the side `k`, with state `ε₂`; a family with the two properties
sends it to `0` if and only if `(ε₁, ε₂) = (-, +)`. -/
theorem exists_tr_cornerArc_eq_zero_iff (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization triangleSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ triangle.IsSidePoint () (k + 1) (1 / 2) p₁.1 ∧
        triangle.IsSidePoint () k (1 / 2) p₂.1 ∧
        ∀ Tr : Family ℂ w, HasStateSumAndElementaryCases w Tr →
          ((Tr _ IdealRealization.orientation Unit (Fin 3) triangle triangle_isSmooth
              (op (CoarseStatedSkein.mk _ ℂ _ K)) : ChekhovFock ℂ w triangle.side) = 0 ↔
            ε₁ = -1 ∧ ε₂ = 1) := by
  obtain ⟨K, p₁, p₂, hK, s₁, s₂, hel⟩ := exists_isElementaryCase_corner w k ε₁ ε₂
  refine ⟨K, p₁, p₂, hK, s₁, s₂, fun Tr hTr => ?_⟩
  have hv := hTr.2 _ _ Unit (Fin 3) triangle triangle_isSmooth () injective_triangle_side K _ hel
  rw [cornerArcValue_eq_cornerValue w triangleSide () injective_triangle_side] at hv
  constructor
  · intro h0
    by_contra he
    exact cornerValue_ne_zero w triangleSide () k ε₁ ε₂ he (hv.symm.trans h0)
  · rintro ⟨rfl, rfl⟩
    exact hv.trans (cornerValue_neg_pos w triangleSide () k)

/-- **The traces of the arcs that return to their side.**  In the thickened ideal triangle, for
every `k` and all states `ε₁`, `ε₂` there is a vertical arc with both ends on the side `k`, from
the point at the parameter `1 / 3`, with state `ε₁`, to the point at the parameter `2 / 3`, with
state `ε₂`, the first end being the higher one; a family with the two properties sends it to `0`
if and only if `ε₁ = ε₂`. -/
theorem exists_tr_returnArc_eq_zero_iff (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization triangleSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ triangle.IsSidePoint () k (1 / 3) p₁.1 ∧
        triangle.IsSidePoint () k (2 / 3) p₂.1 ∧ p₂.2 < p₁.2 ∧
        ∀ Tr : Family ℂ w, HasStateSumAndElementaryCases w Tr →
          ((Tr _ IdealRealization.orientation Unit (Fin 3) triangle triangle_isSmooth
              (op (CoarseStatedSkein.mk _ ℂ _ K)) : ChekhovFock ℂ w triangle.side) = 0 ↔
            ε₁ = ε₂) := by
  obtain ⟨K, p₁, p₂, hK, s₁, s₂, hh, hel⟩ := exists_isElementaryCase_return w k ε₁ ε₂
  refine ⟨K, p₁, p₂, hK, s₁, s₂, hh, fun Tr hTr => ?_⟩
  have hv := hTr.2 _ _ Unit (Fin 3) triangle triangle_isSmooth () injective_triangle_side K _ hel
  rw [returnArcValue_eq_returnValue] at hv
  have hnt : Nontrivial (ChekhovFock ℂ w triangleSide) :=
    ⟨⟨1, 0, fun h1 => ChekhovFock.monomial_ne_zero w triangleSide 0
      (by rw [ChekhovFock.monomial_zero]; exact h1)⟩⟩
  constructor
  · intro h0
    by_contra he
    exact (isUnit_returnValue w he).ne_zero
      ((map_eq_zero_iff _ (algebraMap ℂ (ChekhovFock ℂ w triangleSide)).injective).1
        (hv.symm.trans h0))
  · rintro rfl
    exact hv.trans ((congrArg _ (returnValue_self w ε₁)).trans (map_zero _))

end Triangle

/-! ### A family without the property -/

section Constant

/-- **The constant family does not have the property.**  A family of homomorphisms that sends
the class of every stated tangle of every surface to `1` does not have the State Sum Property:
for the arc across the diagonal of the square the sum has two terms `1 ⊗ 1`, one for each state
of the point on the diagonal, and the embedding sends `1` to `1 ⊗ 1`. -/
theorem not_stateSumProperty_of_forall_eq_one {w : ℂˣ} {Tr : Family ℂ w}
    (h1 : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type) (E : Type) [Fintype F] (lam : Surface.IdealTriangulation S F E)
      (h : lam.IsSmooth (𝓡∂ 2) o) (K : StatedSurfaceTangle (𝓡∂ 2) S),
      Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K)) = 1) :
    ¬ StateSumProperty w Tr := by
  intro hTr
  have key := chekhovFockHom_squareArc_eq_sum hTr 1 1
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [hu, Finset.sum_pair (by decide)] at key
  simp only [h1, OneMemClass.coe_one, map_one] at key
  have h2 : (1 : ChekhovFock ℂ w GluingSanity.triangle.side ⊗[ℂ]
      ChekhovFock ℂ w GluingSanity.triangle.side) = 0 := by
    rw [Algebra.TensorProduct.one_def]
    exact left_eq_add.1 key
  have h3 : GluingSanity.squareGluing.chekhovFockHom w 1 =
      GluingSanity.squareGluing.chekhovFockHom w 0 := by
    rw [map_one, map_zero, h2]
  have h4 := GluingSanity.squareGluing.chekhovFockHom_injective w h3
  rw [← ChekhovFock.monomial_zero] at h4
  exact ChekhovFock.monomial_ne_zero w GluingSanity.square.side 0 h4

/-- A nonzero complex number `z` with `z ^ 2 + (z ^ 2)⁻¹ = 1`: a primitive twelfth root of
unity. -/
theorem exists_sq_add_inv_sq_eq_one : ∃ z : ℂ, z ≠ 0 ∧ z ^ 2 + (z ^ 2)⁻¹ = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ, 1 * (a * a) + (-1) * a + 1 = 0 :=
    exists_quadratic_eq_zero one_ne_zero (IsAlgClosed.exists_eq_mul_self _)
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_eq_mul_self a
  have hz : z ≠ 0 := by
    rintro rfl
    norm_num at ha
  refine ⟨z, hz, ?_⟩
  field_simp
  linear_combination ha

/-- **Such a family exists.**  For a suitable nonzero complex number `w`, one with
`A + A⁻¹ = 1` for `A = w⁻²`, there is a family of homomorphisms of algebras that sends the class
of every stated tangle of every surface to `1`; it does not have the State Sum Property. -/
theorem exists_family_not_stateSumProperty :
    ∃ (w : ℂˣ) (Tr : Family ℂ w),
      (∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type) (E : Type) [Fintype F] (lam : Surface.IdealTriangulation S F E)
        (h : lam.IsSmooth (𝓡∂ 2) o) (K : StatedSurfaceTangle (𝓡∂ 2) S),
        Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K)) = 1) ∧
      ¬ StateSumProperty w Tr := by
  obtain ⟨z, hz, hzz⟩ := exists_sq_add_inv_sq_eq_one
  obtain ⟨Tr, h1, -⟩ := exists_family_not_isQuantumTrace (R := ℂ) (Units.mk0 z hz)⁻¹ (by
    rw [inv_inv]
    simpa using hzz)
  exact ⟨_, Tr, h1, not_stateSumProperty_of_forall_eq_one h1⟩

/-- **The constant family does not take the values of the Elementary Cases.**  A family of
homomorphisms that sends the class of every stated tangle of every surface to `1` does not have
the Elementary Cases: an arc around a corner of the ideal triangle with states `-` and `+` must
go to `0`. -/
theorem not_elementaryCases_of_forall_eq_one {w : ℂˣ} {Tr : Family ℂ w}
    (h1 : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type) (E : Type) [Fintype F] (lam : Surface.IdealTriangulation S F E)
      (h : lam.IsSmooth (𝓡∂ 2) o) (K : StatedSurfaceTangle (𝓡∂ 2) S),
      Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K)) = 1) :
    ¬ ElementaryCases w Tr := by
  intro hTr
  obtain ⟨K, p₁, p₂, hK, s₁, s₂, hel⟩ := exists_isElementaryCase_corner w 0 (-1) 1
  have h0 := hTr _ _ Unit (Fin 3) triangle triangle_isSmooth () injective_triangle_side K _ hel
  rw [h1, cornerArcValue, if_pos ⟨rfl, rfl⟩, OneMemClass.coe_one,
    ← ChekhovFock.monomial_zero] at h0
  exact ChekhovFock.monomial_ne_zero w triangle.side 0 h0

/-- **Something that fails.**  There are a nonzero complex number `w` and a family of
homomorphisms of algebras at `w` that does not have the State Sum Property and the Elementary
Cases: the family that sends every stated tangle to `1` has neither of the two. -/
theorem exists_family_not_hasStateSumAndElementaryCases :
    ∃ (w : ℂˣ) (Tr : Family ℂ w),
      ¬ StateSumProperty w Tr ∧ ¬ ElementaryCases w Tr ∧
        ¬ HasStateSumAndElementaryCases w Tr := by
  obtain ⟨w, Tr, h1, hn⟩ := exists_family_not_stateSumProperty
  exact ⟨w, Tr, hn, not_elementaryCases_of_forall_eq_one h1, fun h => hn h.1⟩

end Constant

end Skein.StateSumPropertySanity
