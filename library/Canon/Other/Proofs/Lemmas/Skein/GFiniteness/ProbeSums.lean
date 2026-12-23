import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Criterion

/-!
# Sums over the modes of probes

A relation that trades, at any one edge, a combination of loops for a cut trades, summed over the
loops at all edges with the products of their coefficients, all loops for cuts with the product of
the scalars; relations that remove one vertex at a time remove all of them.

## Main statements

* `Canon.Skein.sum_prod_smul_eq_of_step`, `Canon.Skein.eq_prod_smul_of_step`: the two eliminations.
* `Canon.Skein.sum_smul_classOver_eq_smul`: one relation in a cube solved for one term.
-/

noncomputable section

open Set Function TensorProduct
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.Skein

universe w v u

open RibbonSkeinModule (classOver)

section Elimination

variable {K X : Type*} [CommRing K] [AddCommGroup X] [Module K X]

/-- If at every index a combination of the options `some j` is a multiple of the option `none`,
whatever the other indices carry, then so is the combination of all choices. -/
theorem sum_prod_smul_eq_of_step {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (w : Fin m → K)
    (z : ι → K) (F : (ι → Option (Fin m)) → X)
    (step : ∀ i f, ∑ j, w j • F (Function.update f i (some j)) =
      z i • F (Function.update f i none)) :
    ∑ g : ι → Fin m, (∏ i, w (g i)) • F (fun i => some (g i)) =
      (∏ i, z i) • F fun _ => none := by
  suffices h : ∀ n (z : Fin n → K) (F : (Fin n → Option (Fin m)) → X),
      (∀ i f, ∑ j, w j • F (Function.update f i (some j)) =
        z i • F (Function.update f i none)) →
      ∑ g : Fin n → Fin m, (∏ i, w (g i)) • F (fun i => some (g i)) =
        (∏ i, z i) • F fun _ => none by
    let e := Fintype.equivFin ι
    have := h _ (z ∘ e.symm) (fun f => F (f ∘ e)) fun i f => by
      have hu : ∀ a, (Function.update f i a) ∘ e = Function.update (f ∘ e) (e.symm i) a :=
        fun a => Function.update_comp_equiv f e i a
      simp only [hu]
      exact step (e.symm i) (f ∘ e)
    rw [← (e.arrowCongr (Equiv.refl (Fin m))).symm.sum_comp, ← e.symm.prod_comp]
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) this
    rw [← e.prod_comp fun i => w (g i)]
    rfl
  intro n
  induction n with
  | zero =>
    intro z F _
    rw [Fintype.sum_unique, Fin.prod_univ_zero, Fin.prod_univ_zero]
    exact congrArg ((1 : K) • F ·) (funext fun i => i.elim0)
  | succ n ih =>
    intro z F step
    rw [← (Fin.consEquiv fun _ => Fin m).sum_comp, Fintype.sum_prod_type]
    have hin : ∀ j, ∑ g : Fin n → Fin m, (∏ i, w (g i)) •
          F (fun i => some (Fin.cons (α := fun _ => Fin m) j g i)) =
        (∏ i, z (Fin.succ i)) • F (Fin.cons (some j) fun _ => none) := fun j => by
      refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_)
        (ih (z ∘ Fin.succ) (fun f => F (Fin.cons (some j) f)) fun i f => ?_)
      · refine congrArg (fun f => (∏ i, w (g i)) • F f) (funext fun i => ?_)
        cases i using Fin.cases <;> simp
      · simp only [Fin.cons_update]
        exact step i.succ _
    have hcons : ∀ a : Option (Fin m),
        Function.update (fun _ : Fin (n + 1) => (none : Option (Fin m))) 0 a =
          Fin.cons a fun _ => none := fun a => by
      funext i
      cases i using Fin.cases <;> simp [Fin.succ_ne_zero]
    calc _ = ∑ j, w j • ∑ g : Fin n → Fin m, (∏ i, w (g i)) •
          F (fun i => some (Fin.cons (α := fun _ => Fin m) j g i)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [smul_smul, Fin.prod_univ_succ]
          simp [Fin.consEquiv]
      _ = ∑ j, (∏ i, z (Fin.succ i)) • w j • F (Fin.cons (some j) fun _ => none) := by
          simp only [hin, smul_comm (w _)]
      _ = _ := by
          simp only [← hcons]
          rw [← Finset.smul_sum, step 0 fun _ => none, smul_smul, Fin.prod_univ_succ, mul_comm]
          exact congrArg ((_ : K) • F ·) (Function.update_eq_self 0 _)

/-- If one index at a time can be removed at the cost of a scalar, so can all. -/
theorem eq_prod_smul_of_step {ι : Type*} [DecidableEq ι] (r : ι → K) (G : Finset ι → X)
    (step : ∀ i S, i ∉ S → G (insert i S) = r i • G S) (S : Finset ι) :
    G S = (∏ i ∈ S, r i) • G ∅ := by
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih => rw [step i S hi, ih, smul_smul, Finset.prod_insert hi]

end Elimination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}
  {R : Type w} [CommRing R] {K : Type*} [Field K] [Algebra R K]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]

/-- A combination of graphs in a cube whose values are a multiple of that of one more is the same
multiple of its class. -/
theorem sum_smul_classOver_eq_smul {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) {P₀ : RibbonPicture V (CouponColour V) I M} {n : ℕ}
    {s t : List (TangleEnd V)} {d : Fin n → SlicedTangle V (CouponColour V) s t}
    {d₀ : SlicedTangle V (CouponColour V) s t} {P : Fin n → SpacePicture V (CouponColour V)}
    {P' : SpacePicture V (CouponColour V)}
    {T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    {T₀ : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} {w : Fin n → R} {z : R}
    (hT : ∀ j, IsDrawing (P j) (d j) ∧ GraphAgreesWith φ P₀ (P j) (T j))
    (hT₀ : IsDrawing P' d₀ ∧ GraphAgreesWith φ P₀ P' T₀)
    (h : ∑ j, w j • (d j).eval id (fun _ _ f => f) = z • d₀.eval id (fun _ _ f => f)) :
    ∑ j, algebraMap R K (w j) • classOver o R K (T j) =
      algebraMap R K z • classOver o R K T₀ := by
  have hsum := RibbonSkeinModule.sum_smul_classOver_eq_zero (K := K) (R := R) hφ (n := n + 1)
    (d := Fin.cons d₀ d) (P := Fin.cons P' P) (T := Fin.cons T₀ T) (c := Fin.cons (-z) w)
    (Fin.cases hT₀ hT)
    (by simp [Fin.sum_univ_succ, h])
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_neg] at hsum
  have key : ∀ (k : K) (x : K ⊗[R] RibbonSkeinModule o R V), -(k • x) = (-k) • x :=
    fun k x => (neg_smul k x).symm
  refine eq_of_sub_eq_zero ?_
  rw [sub_eq_neg_add, key]
  exact hsum

end Canon.Skein

end
