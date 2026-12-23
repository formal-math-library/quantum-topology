/-
Tests for ribbon graphs coloured by formal linear combinations.
-/
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Published2.ColourExpansion
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Tests for ribbon graphs coloured by formal linear combinations

A single object as a colour gives the ordinary value of the graph, and the value is linear in each
colour; it is the only function of the colours with these two properties.  In an example the unknot
coloured by the combination of all simple objects, each with its dimension as coefficient, has the
sum of the squares of the dimensions as value.
-/

namespace Published2.ColourExpansion.Sanity

universe w v u

open CategoryTheory MonoidalCategory

/-- The product of the coefficients, with the colour `i` replaced by `x`. -/
theorem prod_update {k C : Type*} [CommRing k] {n : ℕ} (c : Fin n → C →₀ k) (i : Fin n)
    [DecidableEq (Fin n)] (x : C →₀ k) (V : Fin n → C) : ∏ j, Function.update c i x j (V j) =
      x (V i) * ∏ j ∈ Finset.univ.erase i, c j (V j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

section General

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) {n : ℕ}
  {X Y : FreeMonoidalCategory (C × Bool)} (D : (Fin n → C) → RibbonDiagramB C X Y)

/-- The sum may be taken over any finite sets of objects that contain those of the combinations. -/
theorem evalSum_eq_sum (c : Fin n → C →₀ k) (s : Fin n → Finset C) (hs : ∀ i, (c i).support ⊆ s i) :
    evalSum θ D c = ∑ V ∈ Fintype.piFinset s, (∏ i, c i (V i)) • RibbonDiagramB.eval θ (D V) := by
  refine Finset.sum_subset (Fintype.piFinset_subset _ _ hs) fun V _ hV => ?_
  obtain ⟨i, hi⟩ : ∃ i, V i ∉ (c i).support := by simpa using hV
  have h0 : ∏ i, c i (V i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (Finsupp.notMem_support_iff.1 hi)
  rw [h0, zero_smul]

/-- The colours `a i • V i` give the value of the graph coloured by the objects `V i`, times the
product of the coefficients. -/
theorem evalSum_single (V : Fin n → C) (a : Fin n → k) :
    evalSum θ D (fun i => Finsupp.single (V i) (a i)) =
      (∏ i, a i) • RibbonDiagramB.eval θ (D V) := by
  classical
  rw [evalSum_eq_sum θ D _ (fun i => {V i}) fun i => Finsupp.support_single_subset,
    Fintype.piFinset_singleton, Finset.sum_singleton]
  simp

/-- **The value is linear in each colour.** -/
def evalMultilinear : MultilinearMap k (fun _ : Fin n => C →₀ k)
    (RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) where
  toFun := evalSum θ D
  map_update_add' c i a b := by
    classical
    let s (j : Fin n) : Finset C := (Function.update c i (a + b) j).support ∪
      ((Function.update c i a j).support ∪ (Function.update c i b j).support)
    rw [evalSum_eq_sum θ D _ s fun j => Finset.subset_union_left,
      evalSum_eq_sum θ D _ s fun j => Finset.subset_union_left.trans Finset.subset_union_right,
      evalSum_eq_sum θ D _ s fun j => Finset.subset_union_right.trans Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [prod_update, prod_update, prod_update, ← add_smul, Finsupp.add_apply, add_mul]
  map_update_smul' c i r a := by
    classical
    let s (j : Fin n) : Finset C :=
      (Function.update c i (r • a) j).support ∪ (Function.update c i a j).support
    rw [evalSum_eq_sum θ D _ s fun j => Finset.subset_union_left,
      evalSum_eq_sum θ D _ s fun j => Finset.subset_union_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [prod_update, prod_update, smul_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]

/-- **Uniqueness.**  A function that is linear in each colour and has the values of the graph on
single objects is the value on all formal linear combinations. -/
theorem evalSum_unique (G : MultilinearMap k (fun _ : Fin n => C →₀ k)
    (RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y))
    (hG : ∀ V : Fin n → C, G (fun i => Finsupp.single (V i) 1) = RibbonDiagramB.eval θ (D V))
    (c : Fin n → C →₀ k) : G c = evalSum θ D c := by
  have h : G = evalMultilinear θ D :=
    Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne) fun V => by
      simp only [Finsupp.coe_basisSingleOne]
      rw [hG]
      exact ((evalSum_single θ D V fun _ => 1).trans (by simp)).symm
  rw [h]
  rfl

/-- Without open colours the value is that of the graph. -/
theorem evalSum_zero (D : (Fin 0 → C) → RibbonDiagramB C X Y) (c : Fin 0 → C →₀ k) :
    evalSum θ D c = RibbonDiagramB.eval θ (D Fin.elim0) := by
  have h := evalSum_single (k := k) θ D Fin.elim0 Fin.elim0
  rw [Fin.prod_univ_zero, one_smul] at h
  rw [← h]
  exact congrArg _ (funext fun i => i.elim0)

end General

section Example

open TensorCat TensorCat.Pointed ModifiedTrace.Example

/-- The unknot with one open colour. -/
def unknot (V : Fin 1 → Pointed b45) :
    RibbonDiagramB (Pointed b45) FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (RibbonDiagramB.id (FreeMonoidalCategory.of (V 0, true))).closure

/-- The combination of the four simple objects, of degrees `0`, `1`, `2` and `3`, with their
dimensions `1`, `-1`, `1` and `-1` as coefficients: the Kirby colour of the example. -/
noncomputable def kirby : Pointed b45 →₀ ZMod 5 :=
  Finsupp.single (ob 0) 1 + Finsupp.single (ob 1) (-1) + Finsupp.single (ob 2) 1 +
    Finsupp.single (ob 3) (-1)

/-- **The unknot coloured by the Kirby colour** has the sum of the squares of the dimensions as
value, which is `4` in the example. -/
theorem scalar_evalSum_unknot : scalar (evalSum signTwist unknot fun _ => kirby) = 4 := by
  have hadd (a b : Pointed b45 →₀ ZMod 5) : evalSum signTwist unknot (fun _ => a + b) =
      evalSum signTwist unknot (fun _ => a) + evalSum signTwist unknot (fun _ => b) := by
    have h (x : Pointed b45 →₀ ZMod 5) : Function.update (fun _ : Fin 1 => x) 0 x = fun _ => x :=
      Function.update_eq_self _ _
    have h' (x y : Pointed b45 →₀ ZMod 5) : Function.update (fun _ : Fin 1 => y) 0 x = fun _ => x :=
      funext fun i => by rw [Subsingleton.elim i 0, Function.update_self]
    have key := (evalMultilinear (k := ZMod 5) signTwist unknot).map_update_add (fun _ => a) 0 a b
    rwa [h', h', h'] at key
  have hone (x : ZMod 4) (r : ZMod 5) : evalSum signTwist unknot (fun _ => Finsupp.single (ob x) r) =
      r • RibbonDiagramB.eval signTwist (unknot fun _ => ob x) := by
    rw [evalSum_single, Fin.prod_univ_one]
  rw [kirby, hadd, hadd, hadd, hone, hone, hone, hone]
  decide

/-- **Two unlinked circles**, one with twice the object of degree `0` as colour and one with four
times the object of degree `1`: the value is the product of `2`, `4` and the dimensions `1` and
`-1`. -/
theorem scalar_evalSum_unlink : scalar (evalSum signTwist
    (fun V : Fin 2 → Pointed b45 => RibbonDiagramB.comp
      (RibbonDiagramB.id (FreeMonoidalCategory.of (V 0, true))).closure
      (RibbonDiagramB.id (FreeMonoidalCategory.of (V 1, true))).closure)
    fun i => Finsupp.single (ob (![0, 1] i)) (![2, 4] i : ZMod 5)) = -8 := by
  rw [evalSum_single]
  decide

end Example

end Published2.ColourExpansion.Sanity
