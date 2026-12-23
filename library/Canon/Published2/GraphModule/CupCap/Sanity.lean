/-
Tests for the cup and the cap of a graph.
-/
import Canon.Lemmas.Links2.GraphModule
import Canon.Published2.GraphModule.CupCap
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the cup and the cap of a graph

* The cup followed by the cap, which is the value of a circle.
* The triangle identities.
* Example: the weights from a positive eigenvector of the adjacency matrix, for which a circle has
  the eigenvalue as its value at every vertex.
* Example: a graph with one vertex and two loops, for which a circle has the value `-q - q⁻¹`.
* Example: at a vertex with one loop and no other edge a circle always has the value `1`.
-/

namespace Published2.GraphModule.CupCapSanity

open CategoryTheory Limits
open scoped Graph

universe w v u

variable {I E : Type*} {G : Graph I E} [∀ i, Finite (Σ j, Edges G i j)]
  [∀ i j, Fintype (Edges G i j)] {k : Type w} [CommRing k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [HasFiniteBiproducts C]

/-- Value. The cup followed by the cap acts at the vertex `i` by the sum over the vertices `j` of
the products of the coefficients on the walks from `i` to `j` and back. -/
theorem cup_comp_cap (a b : ∀ i j, Matrix (Edges G i j) (Edges G j i) k) (x : Discrete V(G) ⥤ C)
    (i : V(G)) : ((cup G a ≫ cap G b).app x).app ⟨i⟩ =
      (∑ᶠ j, ∑ e, ∑ f, a i j e f * b i j e f) • 𝟙 (x.obj ⟨i⟩) :=
  cup_app_comp_cap_app a b x i

/-- Property. If the matrix `a i j` of the cup is inverse to the matrix `b j i` of the cap for all
vertices `i` and `j`, the cup and the cap satisfy the two triangle identities. -/
theorem triangle [∀ i j, DecidableEq (Edges G i j)]
    {a b : ∀ i j, Matrix (Edges G i j) (Edges G j i) k} (h : ∀ i j, a i j * b j i = 1)
    (x : Discrete V(G) ⥤ C) :
    (cup G a).app ((graphFunctor G).obj x) ≫ (graphFunctor G).map ((cap G b).app x) = 𝟙 _ ∧
      (graphFunctor G).map ((cup G a).app x) ≫ (cap G b).app ((graphFunctor G).obj x) = 𝟙 _ :=
  ⟨cup_app_comp_map_cap h x, map_cup_comp_cap_app h x⟩

/-- Example. Let `μ` be a positive eigenvector of the adjacency matrix with eigenvalue `d`. Take the
coefficient `√(μ j / μ i)` on the walks from `i` along an edge to `j` and back along the same edge,
and `0` on the walks that come back along another edge. Cup and cap with these coefficients satisfy
the condition of the triangle identities, and the cup followed by the cap is multiplication by
`d`. -/
theorem cup_comp_cap_eigenvector [DecidableEq E] [Linear ℝ C] {μ : V(G) → ℝ} (hμ : ∀ i, 0 < μ i)
    {d : ℝ} (h : ∀ i, ∑ᶠ j, Nat.card (Edges G i j) * μ j = d * μ i)
    {a : ∀ i j, Matrix (Edges G i j) (Edges G j i) ℝ}
    (ha : ∀ i j e f, a i j e f = if e.1 = f.1 then √(μ j / μ i) else 0) :
    (∀ i j, a i j * a j i = 1) ∧ cup G a ≫ cap G a = d • 𝟙 (𝟭 (Discrete V(G) ⥤ C)) := by
  have hs (i j : V(G)) (e : Edges G i j) (c : ℝ) :
      ∑ f : Edges G j i, (if e.1 = f.1 then c else 0) = c := by
    rw [Finset.sum_eq_single (edgesSymm i j e)
      (fun f _ hf => if_neg fun he => hf (Subtype.ext he.symm))
      fun h => absurd (Finset.mem_univ _) h]
    exact if_pos rfl
  refine ⟨fun i j => ?_, ?_⟩
  · ext e g
    have hc : √(μ j / μ i) * √(μ i / μ j) = 1 := by
      rw [← Real.sqrt_mul (div_pos (hμ j) (hμ i)).le, div_mul_div_comm, mul_comm (μ i),
        div_self (mul_pos (hμ j) (hμ i)).ne', Real.sqrt_one]
    rw [Matrix.mul_apply]
    refine (Finset.sum_congr rfl fun f _ => ?_).trans ((hs i j e (if e = g then 1 else 0)).trans
      Matrix.one_apply.symm)
    rw [ha, ha, ← hc]
    grind
  · ext x ⟨i⟩
    have hd : ∑ᶠ j, ∑ e, ∑ f, a i j e f * a i j e f = d := by
      have hj (j : V(G)) :
          ∑ e, ∑ f, a i j e f * a i j e f = Nat.card (Edges G i j) * μ j / μ i := by
        have he (e : Edges G i j) : ∑ f, a i j e f * a i j e f = μ j / μ i := by
          refine (Finset.sum_congr rfl fun f _ => ?_).trans (hs i j e (μ j / μ i))
          rw [ha, ← Real.mul_self_sqrt (div_pos (hμ j) (hμ i)).le]
          grind
        simp [he, mul_div_assoc]
      simp_rw [hj, div_eq_mul_inv]
      rw [← finsum_mul, h, mul_assoc, mul_inv_cancel₀ (hμ i).ne', mul_one]
    rw [cup_comp_cap, hd]
    rfl

section OneVertex

variable {K : Type} [Field K] [Linear K C]

/-- The sum over the loops of a graph with one vertex. -/
private theorem sum_loops {n : ℕ} {G : Graph Unit (Fin n)} (hG : ∀ e i j, G.IsLink e i j)
    {i j : V(G)} [Fintype (Edges G i j)] (f : Fin n → K) : ∑ e : Edges G i j, f e.1 = ∑ e, f e :=
  Equiv.sum_comp (Equiv.subtypeUnivEquiv fun e => hG e i j) f

/-- Example. Let a graph have one vertex and two loops, and take for the cap the bilinear form of
the plane with the matrix `(0, 1; -q, 0)` and for the cup the inverse matrix. Then the value of a
circle is `-q - q⁻¹`, as for the plane as a representation of quantum `SL(2)`. -/
theorem cup_comp_cap_two_loops {G : Graph Unit (Fin 2)} (hG : ∀ e i j, G.IsLink e i j)
    [∀ i, Finite (Σ j, Edges G i j)] [∀ i j, Fintype (Edges G i j)] {q : K} (hq : q ≠ 0)
    {a b : ∀ i j, Matrix (Edges G i j) (Edges G j i) K}
    (ha : ∀ i j e f, a i j e f = !![0, -q⁻¹; 1, 0] e.1 f.1)
    (hb : ∀ i j e f, b i j e f = !![0, 1; -q, 0] e.1 f.1) :
    (∀ i j, a i j * b j i = 1) ∧ cup G a ≫ cap G b = (-q - q⁻¹) • 𝟙 (𝟭 (Discrete V(G) ⥤ C)) := by
  refine ⟨fun i j => ?_, ?_⟩
  · ext ⟨e, he⟩ ⟨g, hg⟩
    simp_rw [Matrix.mul_apply, ha, hb]
    rw [sum_loops hG fun f => !![0, -q⁻¹; 1, 0] e f * !![0, 1; -q, 0] f g, Fin.sum_univ_two]
    fin_cases e <;> fin_cases g <;> simp [hq]
  · ext x ⟨i⟩
    have := Unique.mk ⟨i⟩ fun j : V(G) => Subtype.ext rfl
    rw [cup_comp_cap, finsum_unique]
    simp_rw [ha, hb]
    refine congrArg (· • 𝟙 (x.obj ⟨i⟩)) ((Finset.sum_congr rfl fun e _ => sum_loops hG fun f =>
      !![0, -q⁻¹; 1, 0] e.1 f * !![0, 1; -q, 0] e.1 f).trans ((sum_loops hG fun e => ∑ f,
      !![0, -q⁻¹; 1, 0] e f * !![0, 1; -q, 0] e f).trans ?_))
    simp [Fin.sum_univ_two]
    ring

/-- Example. At a vertex with one loop and no other edge a circle has the value `1` for every cup
and cap that satisfy the triangle identities. -/
theorem cup_comp_cap_loop {G : Graph Unit (Fin 1)} (hG : ∀ e i j, G.IsLink e i j)
    [∀ i, Finite (Σ j, Edges G i j)] [∀ i j, Fintype (Edges G i j)]
    {a b : ∀ i j, Matrix (Edges G i j) (Edges G j i) K} (h : ∀ i j, a i j * b j i = 1) :
    cup G a ≫ cap G b = 𝟙 (𝟭 (Discrete V(G) ⥤ C)) := by
  ext x ⟨i⟩
  let _ := Unique.mk ⟨i⟩ fun j : V(G) => Subtype.ext rfl
  let _ := Unique.mk ⟨⟨0, hG 0 i i⟩⟩ fun e : Edges G i i => Subtype.ext (Subsingleton.elim _ _)
  have h1 := congrFun (congrFun (h i i) default) default
  rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] at h1
  rw [cup_comp_cap, finsum_unique]
  refine (congrArg (· • 𝟙 (x.obj ⟨i⟩)) ((Fintype.sum_unique _).trans
    ((Fintype.sum_unique _).trans h1))).trans (one_smul _ _)

end OneVertex

end Published2.GraphModule.CupCapSanity
