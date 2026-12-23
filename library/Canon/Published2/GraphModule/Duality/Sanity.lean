/-
Tests for the self-duality of the endofunctor of a graph.
-/
import Canon.Published2.GraphModule.Duality
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Tests for the self-duality of the endofunctor of a graph

* The evaluation and the coevaluation are the cap and the cup.
* The condition on the matrices is necessary.
* Matrices with `c i j * c j i = -1`.
* Every family of non-degenerate forms gives a self-duality.
* Examples: the graph with two vertices and an edge.
-/

namespace Published2.GraphModule.DualitySanity

open CategoryTheory Limits MonoidalCategory
open scoped Graph

universe w v u

attribute [local instance] endofunctorMonoidalCategory

variable {I E : Type*} {G : Graph I E} [∀ i, Finite (Σ j, Edges G i j)]
  [∀ i j, Fintype (Edges G i j)] [∀ i j, DecidableEq (Edges G i j)]
  {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C]

/-- Link. The coevaluation of the duality is the cup and the evaluation is the cap. -/
theorem selfDual_hom {a b : ∀ i j, Matrix (Edges G i j) (Edges G j i) k}
    (h : ∀ i j, a i j * b j i = 1) :
    (selfDual (C := C) h).coevaluation'.hom = cup G a ∧
      (selfDual (C := C) h).evaluation'.hom = cap G b :=
  ⟨rfl, rfl⟩

/-- Non-example. Without the condition on the matrices the triangle identity fails: it holds for the
constant family of an object `S` on which only the scalar `0` acts as zero, exactly when the
matrices satisfy the condition. -/
theorem triangle_const_iff {a b : ∀ i j, Matrix (Edges G i j) (Edges G j i) k} {S : C}
    (hS : ∀ r : k, r • 𝟙 S = 0 → r = 0) :
    (cup G a).app ((graphFunctor G).obj ((Functor.const _).obj S)) ≫
        (graphFunctor G).map ((cap G b).app ((Functor.const _).obj S)) = 𝟙 _ ↔
      ∀ i j, a i j * b j i = 1 := by
  refine ⟨fun h i j => Matrix.ext fun e g => ?_, fun h => cup_app_comp_map_cap h _⟩
  have h1 := (cup_app_comp_map_cap_π a b ((Functor.const _).obj S) e).symm.trans
    (congrArg (fun f => f.app ⟨i⟩ ≫ proj ((Functor.const _).obj S) e) h)
  have h2 : ((a i j * b j i) e g - (1 : Matrix _ _ k) e g) • 𝟙 S = 0 := by
    rw [sub_smul, sub_eq_zero]
    refine Eq.trans ?_ ((congrArg (incl ((Functor.const _).obj S) g ≫ ·) h1).trans ?_)
    · simp_rw [Preadditive.comp_sum, Linear.comp_smul, incl_comp_proj k]
      refine ((Finset.sum_eq_single g (fun f _ hf => ?_) fun h =>
        absurd (Finset.mem_univ _) h).trans ?_).symm
      · rw [Matrix.one_apply_ne hf, zero_smul, smul_zero]
      · rw [Matrix.one_apply_eq, one_smul]
        rfl
    · exact (congrArg (incl ((Functor.const _).obj S) g ≫ ·) (Category.id_comp _)).trans
        (incl_comp_proj k _ e g)
  exact sub_eq_zero.1 (hS _ h2)

/-- Property. Matrices `c` with `c i j * c j i = -1` give a duality with the matrices `c` of the cup
and `-c` of the cap. -/
theorem nonempty_exactPairing_of_mul_eq_neg_one
    {c : ∀ i j, Matrix (Edges G i j) (Edges G j i) k} (hc : ∀ i j, c i j * c j i = -1) :
    Nonempty {E : ExactPairing (graphEndo G k C) (graphEndo G k C) //
      E.coevaluation'.hom = cup G c ∧ E.evaluation'.hom = cap G (-c)} :=
  ⟨selfDual fun i j => by rw [Pi.neg_apply, Pi.neg_apply, Matrix.mul_neg, hc, neg_neg], rfl, rfl⟩

/-- Property. If the cap belongs to non-degenerate bilinear forms, that is to matrices with
inverses, then it is the evaluation of a duality of the endofunctor with itself. -/
theorem exists_exactPairing {b : ∀ i j, Matrix (Edges G i j) (Edges G j i) k}
    (hb : ∀ i j, ∃ a : Matrix (Edges G i j) (Edges G j i) k, a * b j i = 1) :
    ∃ E : ExactPairing (graphEndo G k C) (graphEndo G k C), E.evaluation'.hom = cap G b := by
  choose a ha using hb
  exact ⟨selfDual ha, rfl⟩

section Edge

variable {G : Graph Bool Unit} [∀ i, Finite (Σ j, Edges G i j)] [∀ i j, Fintype (Edges G i j)]

/-- The cup followed by the cap on the graph with two vertices and an edge, where each vertex has
one walk to its neighbour and back. -/
private theorem cup_comp_cap_edge (hG : ∀ e i j, G.IsLink e i j ↔ j = !i)
    {a b : ∀ i j, Matrix (Edges G i j) (Edges G j i) ℚ} {r : ℚ}
    (h : ∀ i j e f, a i j e f * b i j e f = r) :
    cup (C := ModuleCat.{0} ℚ) G a ≫ cap G b = r • 𝟙 (𝟭 (Discrete V(G) ⥤ ModuleCat.{0} ℚ)) := by
  refine NatTrans.ext (funext fun x => NatTrans.ext (funext fun ⟨i⟩ => ?_))
  refine (cup_app_comp_cap_app a b x i).trans (congrArg (· • 𝟙 (x.obj ⟨i⟩)) ?_)
  let j : V(G) := ⟨!i.1, ((hG () i (!i.1)).2 rfl).right_mem⟩
  let _ := Unique.mk ⟨⟨(), (hG _ _ _).2 rfl⟩⟩ fun e : Edges G i j => Subtype.ext rfl
  let _ := Unique.mk ⟨⟨(), (hG _ _ _).2 (Bool.not_not _).symm⟩⟩
    fun e : Edges G j i => Subtype.ext rfl
  refine (finsum_eq_single _ j fun l hl => Finset.sum_eq_zero fun e _ =>
    absurd (Subtype.ext ((hG _ _ _).1 e.2)) hl).trans ?_
  exact (Fintype.sum_unique _).trans ((Fintype.sum_unique _).trans (h i j _ _))

/-- Example. The graph with two vertices and an edge, with the weights `1` and `-1` of its two
directions and rational vector spaces, has a self-dual endofunctor. The coevaluation followed by the
evaluation, which is the value of a circle, is multiplication by `-1`. -/
theorem exists_exactPairing_edge (hG : ∀ e i j, G.IsLink e i j ↔ j = !i) :
    ∃ E : ExactPairing (graphEndo G ℚ (ModuleCat.{0} ℚ)) (graphEndo G ℚ (ModuleCat.{0} ℚ)),
      E.coevaluation'.hom ≫ E.evaluation'.hom =
        (-1 : ℚ) • 𝟙 (𝟭 (Discrete V(G) ⥤ ModuleCat.{0} ℚ)) := by
  let s (i : Bool) : ℚ := bif i then 1 else -1
  let a : ∀ i j, Matrix (Edges G i j) (Edges G j i) ℚ := fun i _ => Matrix.of fun _ _ => s i
  let b : ∀ i j, Matrix (Edges G i j) (Edges G j i) ℚ := fun i _ => Matrix.of fun _ _ => -s i
  have h (i j : V(G)) : a i j * b j i = 1 := by
    ext e g
    obtain rfl : e = g := Subtype.ext rfl
    let _ := Unique.mk ⟨⟨(), e.2.symm⟩⟩ fun e : Edges G j i => Subtype.ext rfl
    rw [Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_unique]
    change s i * -s j = 1
    rw [(hG _ _ _).1 e.2]
    cases i.1 <;> norm_num [s]
  exact ⟨selfDual h, (cup_comp_cap_edge (a := a) (b := b) hG fun i j e f => by
    change s i * -s i = -1
    cases i.1 <;> norm_num [s] :)⟩

/-- Example. On the same graph take the weight `2` for the cup and `1 / 2` for the cap. The scalar
of the coevaluation is `2`: followed by the cap with the weight `1` it is multiplication by `2`. -/
theorem coevaluation_edge (hG : ∀ e i j, G.IsLink e i j ↔ j = !i)
    {a b c : ∀ i j, Matrix (Edges G i j) (Edges G j i) ℚ} (h : ∀ i j, a i j * b j i = 1)
    (ha : ∀ i j e f, a i j e f = 2) (hc : ∀ i j e f, c i j e f = 1) :
    (selfDual (C := ModuleCat.{0} ℚ) h).coevaluation'.hom ≫ cap G c =
      (2 : ℚ) • 𝟙 (𝟭 (Discrete V(G) ⥤ ModuleCat.{0} ℚ)) :=
  (cup_comp_cap_edge (a := a) (b := c) hG fun i j e f => by rw [ha, hc, mul_one] :)

end Edge

end Published2.GraphModule.DualitySanity
