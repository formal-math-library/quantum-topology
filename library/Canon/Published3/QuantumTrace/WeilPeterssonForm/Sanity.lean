/-
Tests for the Weil–Petersson form of an ideal triangulation.
-/
import Canon.Published3.QuantumTrace.WeilPeterssonForm
import Canon.Skein.BalancedChekhovFock.Sanity
import Canon.Skein.QuantumTrace.ChekhovFock
import Canon.Surface.IdealTriangulation.SpikeForm
import Canon.Surface.IdealTriangulation.Witnesses.Square

/-!
# Tests for `Published3.weilPeterssonForm`

* The value of the form is the sum over the pairs of edges of `k e * l e' * (a e e' - a e' e)`,
  where `a e e'` is the number of spikes with `e` on the left and `e'` on the right; it is the
  restriction to the balanced weights of the official spike-counting form of the triangulation.
* The form is skew-symmetric, does not depend on the names of the edges, and changes its sign when
  the surface is replaced by its mirror image.
* It is the form by which the monomials of the balanced Chekhov–Fock algebra multiply.
* Values on the ideal triangle, on the square cut along a diagonal and on the punctured torus.  On the
  punctured torus the weight of the ends of the edges at the puncture pairs to zero with every
  balanced weight, though the form is not zero.
-/

namespace Published3

namespace WeilPeterssonFormSanity

open Surface

section General

variable {S F E : Type*} [TopologicalSpace S] [Fintype F] (T : IdealTriangulation S F E)

/-- Value. The form as the sum over all pairs of edges `e`, `e'` of
`k e * l e' * (a e e' - a e' e)`, where `a e e'` is the number of spikes of the faces with `e` on
the left and `e'` on the right: the corners in which turning counterclockwise about the vertex leads
from `e` to `e'`. -/
theorem weilPeterssonForm_eq_sum [Fintype E] [DecidableEq E] (k l : balancedExponents T.side) :
    weilPeterssonForm T k l = ∑ e, ∑ e', (k : E → ℤ) e * (l : E → ℤ) e' *
      ((T.spikeCount e e' : ℤ) - T.spikeCount e' e) :=
  Skein.BalancedChekhovFockSanity.weilPeterssonForm_eq_sum_card T.side k l

/-- Link. The form is the restriction of the spike-counting form of the triangulation to the
balanced weights. -/
theorem weilPeterssonForm_eq_spikeForm [Fintype E] [DecidableEq E]
    (k l : balancedExponents T.side) :
    weilPeterssonForm T k l = T.spikeForm (k : E → ℤ) (l : E → ℤ) := by
  rw [weilPeterssonForm_eq_sum, IdealTriangulation.spikeForm, Matrix.toBilin'_apply]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  rw [IdealTriangulation.spikeMatrix, Matrix.of_apply]
  ring

/-- Link. The form of a combinatorial triangulation with the same faces and edges counts the corners
in the other direction, from `e` to `e'` along the boundary of the face, and is the negative. -/
theorem weilPeterssonForm_eq_neg_weilPetersson (Δ : CombinatorialTriangulation)
    (T : IdealTriangulation S Δ.Face Δ.Edge) (hT : T.side = Δ.side) (k l : balancedExponents T.side) :
    weilPeterssonForm T k l = -Δ.weilPetersson k l := by
  rw [CombinatorialTriangulation.weilPetersson, ← hT]
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, ← Finset.sum_neg_distrib, neg_sub]
  rfl

/-- Property. The form is skew-symmetric. -/
theorem weilPeterssonForm_skew (k l : balancedExponents T.side) :
    weilPeterssonForm T k l = -weilPeterssonForm T l k ∧ weilPeterssonForm T k k = 0 :=
  ⟨edgeForm_antisymm T.side k l, edgeForm_self T.side k⟩

/-- Property. Renaming the edges through a bijection `σ` of the labels changes nothing: a balanced
weight `k` of the renamed triangulation is the weight `k ∘ σ` of the given one. -/
theorem weilPeterssonForm_relabel {E' : Type*} (σ : E ≃ E')
    (k l : balancedExponents (T.relabel σ).side) :
    weilPeterssonForm (T.relabel σ) k l =
      weilPeterssonForm T ⟨(k : E' → ℤ) ∘ σ, k.2⟩ ⟨(l : E' → ℤ) ∘ σ, l.2⟩ :=
  rfl

/-- Property. The form changes its sign when the surface is replaced by its mirror image, in which
the sides of every face follow each other in the opposite order. -/
theorem weilPeterssonForm_mirrored (k l : balancedExponents T.side)
    (k' l' : balancedExponents T.mirrored.side) (hk : (k' : E → ℤ) = k) (hl : (l' : E → ℤ) = l) :
    weilPeterssonForm T.mirrored k' l' = -weilPeterssonForm T k l := by
  change edgeForm T.mirrored.side k' l' = -edgeForm T.side k l
  rw [edgeForm_apply, edgeForm_apply, hk, hl, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [IdealTriangulation.mirrored_side, Fin.sum_univ_three]
  have h1 : (-(0 + 1) : Fin 3) = 2 := rfl
  have h2 : (-(1 + 1) : Fin 3) = 1 := rfl
  have h3 : (-(2 + 1) : Fin 3) = 0 := rfl
  have h4 : (-0 : Fin 3) = 0 := rfl
  have h5 : (-1 : Fin 3) = 2 := rfl
  have h6 : (-2 : Fin 3) = 1 := rfl
  have h7 : (0 + 1 : Fin 3) = 1 := rfl
  have h8 : (1 + 1 : Fin 3) = 2 := rfl
  have h9 : (2 + 1 : Fin 3) = 0 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  ring

/-- Property. The form is the exponent form of the balanced Chekhov–Fock algebra: two monomials
multiply by `Z ^ k * Z ^ l = ω ^ (k, l) • Z ^ (k + l)`. -/
theorem monomial_mul_monomial {R : Type*} [CommRing R] (ω : Rˣ) (k l : balancedExponents T.side) :
    Skein.BalancedChekhovFockSanity.monomial (R := R) ω T.side k *
        Skein.BalancedChekhovFockSanity.monomial ω T.side l =
      ((ω ^ weilPeterssonForm T k l : Rˣ) : R) •
        Skein.BalancedChekhovFockSanity.monomial ω T.side (k + l) :=
  Skein.BalancedChekhovFockSanity.monomial_mul_monomial ω T.side k l

end General

section Polygon

/-- Value. On the ideal triangle the weight that is `0` on the side `0` and the one that is `0` on
the side `1`, both `1` on the other sides, pair to `-1`, and to `1` in the opposite order. -/
theorem weilPeterssonForm_triangle (h : ∀ e, ∃ f k, IdealTriangulation.triangleSide f k = e)
    (h' : SideLeTwo IdealTriangulation.triangleSide) :
    weilPeterssonForm (.ofSide IdealTriangulation.triangleSide h h')
        ⟨![0, 1, 1], fun _ => ⟨1, rfl⟩⟩ ⟨![1, 0, 1], fun _ => ⟨1, rfl⟩⟩ = -1 ∧
      weilPeterssonForm (.ofSide IdealTriangulation.triangleSide h h')
        ⟨![1, 0, 1], fun _ => ⟨1, rfl⟩⟩ ⟨![0, 1, 1], fun _ => ⟨1, rfl⟩⟩ = 1 :=
  ⟨rfl, rfl⟩

/-- Value. On the square cut along its diagonal, two weights that cross the diagonal once have the
value `2`: each of the two faces contributes `1`. -/
theorem weilPeterssonForm_square :
    weilPeterssonForm IdealTriangulation.square
      ⟨![1, 1, 0, 1, 0], fun f => by fin_cases f <;> exact ⟨1, rfl⟩⟩
      ⟨![1, 0, 1, 0, 1], fun f => by fin_cases f <;> exact ⟨1, rfl⟩⟩ = 2 :=
  rfl

end Polygon

section PuncturedTorus

/-- The sides of two triangles, in the same counterclockwise order, on the edges `0`, `1`, `2`. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The punctured torus, glued from two triangles along their three sides. -/
def puncturedTorus : IdealTriangulation (IdealRealization torusSide) (Fin 2) (Fin 3) :=
  IdealTriangulation.ofSide torusSide (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)

/-- The balanced weight of the punctured torus that is `0` on the edge `i` and `1` on the others. -/
def arcWeight (i : Fin 3) : balancedExponents puncturedTorus.side :=
  ⟨fun e => if e = i then 0 else 1, fun _ => by fin_cases i <;> exact ⟨1, rfl⟩⟩

/-- The weight of the puncture of the punctured torus: both ends of every edge are there. -/
def punctureWeight : balancedExponents puncturedTorus.side :=
  ⟨fun _ => 2, fun _ => ⟨3, rfl⟩⟩

/-- Value. On the punctured torus each of the two faces contributes `-1` to the pairing of two
consecutive arc weights. -/
theorem weilPeterssonForm_arcWeight (i : Fin 3) :
    weilPeterssonForm puncturedTorus (arcWeight i) (arcWeight (i + 1)) = -2 := by
  fin_cases i <;> rfl

/-- Value. The weight of the puncture pairs to zero with every balanced weight: its monomial is
central in the balanced Chekhov–Fock algebra. -/
theorem weilPeterssonForm_punctureWeight (l : balancedExponents puncturedTorus.side) :
    weilPeterssonForm puncturedTorus punctureWeight l = 0 := by
  change edgeForm puncturedTorus.side punctureWeight l = 0
  rw [edgeForm_apply]
  refine Finset.sum_eq_zero fun f _ => ?_
  change ∑ k : Fin 3, (2 * (l : Fin 3 → ℤ) k - 2 * (l : Fin 3 → ℤ) (k + 1)) = 0
  rw [Fin.sum_univ_three]
  have h7 : (0 + 1 : Fin 3) = 1 := rfl
  have h8 : (1 + 1 : Fin 3) = 2 := rfl
  have h9 : (2 + 1 : Fin 3) = 0 := rfl
  rw [h7, h8, h9]
  ring

end PuncturedTorus

end WeilPeterssonFormSanity

end Published3
