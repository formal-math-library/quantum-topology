/-
The total spaces of the holomorphic line bundles over the Riemann sphere.
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The line bundles over the Riemann sphere

The total space of the holomorphic line bundle `O(k)` over the Riemann sphere is made of two copies
of `ℂ²`, one over the part `z ≠ ∞` of the sphere and the other over the part `z ≠ 0`, with the
coordinate `1 / z`.  It is a complex surface.  The total space of `O(-2)` resolves the singularity
`A₁`, and its zero section is a sphere with self-intersection `-2`.

## Main definition

* `Published3.SphereLineBundle k`: the total space of `O(k)`.
-/

open scoped Manifold ContDiff
open Topology

noncomputable section

namespace Published3

namespace SphereLineBundle

/-- The change of coordinates `(z, w) ↦ (1 / z, w / z ^ k)` between the two copies of `ℂ²`. -/
def coordChange (k : ℤ) (p : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(p 0)⁻¹, p 1 / p 0 ^ k]

theorem coordChange_coordChange (k : ℤ) {p : EuclideanSpace ℂ (Fin 2)} (hp : p 0 ≠ 0) :
    coordChange k (coordChange k p) = p := by
  ext i
  fin_cases i
  · simp [coordChange]
  · simp [coordChange]
    field_simp

/-- The relation that glues the points `p` of one copy of `ℂ²` with `p 0 ≠ 0` to the other copy. -/
def setoid (k : ℤ) : Setoid (Bool × EuclideanSpace ℂ (Fin 2)) where
  r a b := a = b ∨ a.1 ≠ b.1 ∧ a.2 0 ≠ 0 ∧ b.2 = coordChange k a.2
  iseqv := by
    refine ⟨fun _ => .inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨h, h0, hb⟩)
      · exact .inl rfl
      · exact .inr ⟨h.symm, by simp [hb, coordChange, h0], by rw [hb, coordChange_coordChange k h0]⟩
    · rintro a b c (rfl | ⟨h, h0, hb⟩) (rfl | ⟨h', h0', hc⟩)
      · exact .inl rfl
      · exact .inr ⟨h', h0', hc⟩
      · exact .inr ⟨h, h0, hb⟩
      · refine .inl (Prod.ext ?_ ?_)
        · revert h h'
          cases a.1 <;> cases b.1 <;> cases c.1 <;> simp
        · rw [hc, hb, coordChange_coordChange k h0]

end SphereLineBundle

/-- The **total space of the holomorphic line bundle `O(k)`** of degree `k` over the Riemann sphere:
two copies of `ℂ²`, in which the point `(z, w)` of either copy with `z ≠ 0` is the point
`(1 / z, w / z ^ k)` of the other.  The first coordinate is that of the point of the sphere.

Original citation: Gompf, Stipsicz, 4-Manifolds and Kirby Calculus.
See more: standard notion (Gasparim, Holomorphic bundles on O(-k) are algebraic, arXiv:alg-geom/9608027,
Section 1; García Barroso–González Pérez–Popescu-Pampu, The combinatorics of plane curve
singularities, arXiv:1909.06974, Proposition 2.25)
Convention: `O(1)` is the bundle with the sections `a + b z`, so that `O(-1)` is the tautological one. -/
def SphereLineBundle (k : ℤ) : Type := Quotient (SphereLineBundle.setoid k)

namespace SphereLineBundle

variable (k : ℤ)

instance : TopologicalSpace (SphereLineBundle k) := inferInstanceAs (TopologicalSpace (Quotient _))

/-- The two copies of `ℂ²` in the total space. -/
def ofCoord (i : Bool) (p : EuclideanSpace ℂ (Fin 2)) : SphereLineBundle k := Quotient.mk _ (i, p)

theorem contDiffOn_coordChange : ContDiffOn ℂ ω (coordChange k) {p | p 0 ≠ 0} := by
  refine contDiffOn_euclidean.2 fun i p hp => ContDiffAt.contDiffWithinAt ?_
  have h (j : Fin 2) : AnalyticAt ℂ (fun q : EuclideanSpace ℂ (Fin 2) => q j) p :=
    (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).analyticAt p
  fin_cases i
  · exact ((h 0).inv hp).contDiffAt
  · exact ((h 1).div ((h 0).zpow hp) (zpow_ne_zero _ hp)).contDiffAt

theorem ofCoord_eq_iff {i j : Bool} {p q : EuclideanSpace ℂ (Fin 2)} :
    ofCoord k i p = ofCoord k j q ↔
      i = j ∧ p = q ∨ i ≠ j ∧ p 0 ≠ 0 ∧ q = coordChange k p :=
  (Quotient.eq (r := setoid k)).trans (or_congr Prod.ext_iff Iff.rfl)

theorem isOpen_ne_zero : IsOpen {p : EuclideanSpace ℂ (Fin 2) | p 0 ≠ 0} :=
  isOpen_ne_fun (by fun_prop) continuous_const

theorem isOpenEmbedding_ofCoord (i : Bool) : IsOpenEmbedding (ofCoord k i) := by
  refine .of_continuous_injective_isOpenMap (continuous_quotient_mk'.comp (by fun_prop))
    (fun p q h => by simpa using (ofCoord_eq_iff k).1 h) fun U hU => isOpen_coinduced.2 ?_
  refine continuous_Prop.1 (continuous_prod_of_discrete_left.2 fun j => continuous_Prop.2 ?_)
  have h : {q | ofCoord k j q ∈ ofCoord k i '' U} =
      if j = i then U else {q | q 0 ≠ 0} ∩ coordChange k ⁻¹' U := by
    ext q
    split_ifs with hij
    · subst hij
      simp [ofCoord_eq_iff]
    · constructor
      · rintro ⟨p, hp, h⟩
        obtain h | ⟨-, h0, rfl⟩ := (ofCoord_eq_iff k).1 h
        · exact absurd h.1.symm hij
        · exact ⟨by simpa [coordChange] using h0,
            by rwa [Set.mem_preimage, coordChange_coordChange k h0]⟩
      · exact fun h => ⟨_, h.2, ((ofCoord_eq_iff k).2 (.inr ⟨hij, h.1, rfl⟩)).symm⟩
  have h' := (contDiffOn_coordChange k).continuousOn.isOpen_inter_preimage
    (isOpen_ne_fun (by fun_prop) continuous_const) hU
  change IsOpen {q | ofCoord k j q ∈ ofCoord k i '' U}
  rw [h]
  split_ifs
  exacts [hU, h']

/-- The chart of the total space given by one of the two copies of `ℂ²`. -/
def coord (i : Bool) : OpenPartialHomeomorph (SphereLineBundle k) (EuclideanSpace ℂ (Fin 2)) :=
  ((isOpenEmbedding_ofCoord k i).toOpenPartialHomeomorph _).symm

theorem coord_source (i : Bool) : (coord k i).source = Set.range (ofCoord k i) :=
  (isOpenEmbedding_ofCoord k i).toOpenPartialHomeomorph_target _

instance : ChartedSpace (EuclideanSpace ℂ (Fin 2)) (SphereLineBundle k) where
  atlas := Set.range (coord k)
  chartAt x := coord k (Quotient.out (s := setoid k) x).1
  mem_chart_source x := by
    rw [coord_source]
    exact ⟨_, Quotient.out_eq (s := setoid k) x⟩
  chart_mem_atlas x := ⟨_, rfl⟩

theorem coord_ofCoord (i : Bool) (p : EuclideanSpace ℂ (Fin 2)) : coord k i (ofCoord k i p) = p :=
  (isOpenEmbedding_ofCoord k i).toOpenPartialHomeomorph_left_inv _

instance : IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω (SphereLineBundle k) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  by_cases hij : i = j
  · subst hij
    exact contDiffOn_id.congr fun p _ => coord_ofCoord k i p
  · have h : ∀ p, ofCoord k i p ∈ Set.range (ofCoord k j) → p 0 ≠ 0 ∧
        coord k j (ofCoord k i p) = coordChange k p := by
      rintro p ⟨q, h⟩
      obtain h' | ⟨-, h0, hq⟩ := (ofCoord_eq_iff k).1 h.symm
      · exact absurd h'.1 hij
      · exact ⟨h0, by rw [← h, coord_ofCoord, hq]⟩
    refine (contDiffOn_coordChange k).congr_mono (fun p hp => (h p ?_).2) fun p hp => (h p ?_).1
    all_goals
      rw [← coord_source]
      exact hp.1.2

end SphereLineBundle

end Published3

end
