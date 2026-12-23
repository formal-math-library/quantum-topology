/-
Tests for braids on a surface.
-/
import Canon.Published3.Braid.SurfaceBraid
import Canon.Topology.Knot.Braid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for `SurfaceBraid`

Braids on the plane are the library's `GeometricBraid`s, with the same product.  Two points can
change places in the plane, but not on the line.
-/

namespace Published3.SurfaceBraid

open unitInterval

/-! ### Braids of the plane -/

section Plane

variable {n : ℕ}

/-- The end points `(0, 0), …, (n - 1, 0)` of the geometric braids. -/
def planePoints (n : ℕ) : Fin n ↪ ℝ × ℝ :=
  ⟨GeometricBraid.basePoint, fun _ _ h =>
    Fin.ext (Nat.cast_injective (R := ℝ) (congrArg Prod.fst h))⟩

/-- A geometric braid is a braid of the plane based at the points `(0, 0), …, (n - 1, 0)`. -/
def equivGeometricBraid (n : ℕ) : GeometricBraid n ≃ SurfaceBraid (planePoints n) where
  toFun β := ⟨β.perm, β.strand, β.injective⟩
  invFun β := ⟨β.perm, β.strand, β.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The product is the product of geometric braids. -/
theorem equivGeometricBraid_trans (α β : GeometricBraid n) :
    equivGeometricBraid n (α.trans β) =
      (equivGeometricBraid n α).trans (equivGeometricBraid n β) := rfl

end Plane

/-! ### The product and the inverse -/

/-- The product runs through `α` in the first half of the time. -/
theorem trans_strand_of_le : ∀ (α β : SurfaceBraid (⟨fun _ : Unit => (0 : ℝ),
    Function.injective_of_subsingleton _⟩ : Unit ↪ ℝ)),
    (α.trans β).strand () ⟨1 / 4, by norm_num, by norm_num⟩ =
      α.strand () ⟨1 / 2, by norm_num, by norm_num⟩ := by
  intro α β
  refine (Path.trans_apply (α.strand ()) (β.strand _) _).trans ?_
  rw [dif_pos (by norm_num)]
  congr 2
  norm_num

/-- The inverse is the braid run backwards: its strand that starts where the strand `i` of `β` ends
is, at the time `t`, where the strand `i` of `β` is at the time `1 - t`. -/
theorem reverse_strand : ∀ (X : Type) [TopologicalSpace X] (ι : Type) (P : ι ↪ X)
    (β : SurfaceBraid P) (i : ι) (t : I),
    β.reverse.strand (β.perm i) t = β.strand i (σ t) := by
  intro X _ ι P β i t
  show β.strand (β.perm.symm (β.perm i)) (σ t) = β.strand i (σ t)
  rw [Equiv.symm_apply_apply]

/-- A braid followed by the braid run backwards deforms to the braid without motion: turn back at
an ever earlier time. -/
theorem homotopic_trans_reverse : ∀ (X : Type) [TopologicalSpace X] (ι : Type) (P : ι ↪ X)
    (β : SurfaceBraid P), Homotopic (β.trans β.reverse) (refl P) := by
  intro X _ ι P β
  have hf : ∀ s t : I, 0 ≤ (1 - (s : ℝ)) * min (2 * (t : ℝ)) (2 - 2 * t) ∧
      (1 - (s : ℝ)) * min (2 * (t : ℝ)) (2 - 2 * t) ≤ 1 := by
    intro s t
    have h0 : 0 ≤ min (2 * (t : ℝ)) (2 - 2 * t) :=
      le_min (by linarith [t.2.1]) (by linarith [t.2.2])
    have h1 : min (2 * (t : ℝ)) (2 - 2 * t) ≤ 1 := by
      rcases le_total (2 * (t : ℝ)) 1 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    exact ⟨mul_nonneg (by linarith [s.2.2]) h0, mul_le_one₀ (by linarith [s.2.1]) h0 h1⟩
  let f : I → I → I := fun s t => ⟨_, hf s t⟩
  have hc : Continuous fun p : I × I => f p.1 p.2 := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  refine ⟨fun s => ⟨1, fun i => ⟨⟨fun t => β.strand i (f s t), ?_⟩, ?_, ?_⟩,
    fun t => β.injective _⟩, fun i => (β.strand i).continuous.comp hc, ?_, ?_⟩
  · exact (β.strand i).continuous.comp (hc.comp (by fun_prop : Continuous fun t : I => (s, t)))
  · have : f s 0 = 0 := Subtype.ext (by simp [f])
    simp [this]
  · have : f s 1 = 0 := Subtype.ext (by simp [f])
    simp [this]
  · refine ext fun i t => ?_
    show β.strand i (f 0 t) = (β.strand i).trans (β.reverse.strand (β.perm i)) t
    rw [Path.trans_apply]
    split_ifs with h
    · congr 1
      exact Subtype.ext (by simp [f]; linarith)
    · rw [reverse_strand X ι P β i]
      congr 1
      exact Subtype.ext (by simp [f]; rw [min_eq_right (by linarith)]; ring)
  · refine ext fun i t => ?_
    show β.strand i (f 1 t) = P i
    have : f 1 t = 0 := Subtype.ext (by simp [f])
    rw [this]; simp

/-! ### Two points on the line and in the plane -/

/-- Two points of the line cannot change places: they would meet on the way. -/
theorem perm_eq_one_of_line :
    ∀ β : SurfaceBraid (Fin.valEmbedding.trans Nat.castEmbedding : Fin 2 ↪ ℝ), β.perm = 1 := by
  intro β
  by_contra hp
  have h0 : β.perm 0 = 1 := by
    revert hp; generalize β.perm = p; revert p; decide
  have h1 : β.perm 1 = 0 := by
    revert hp; generalize β.perm = p; revert p; decide
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ))
    (f := fun t : I => β.strand 1 t - β.strand 0 t)
    ((β.strand 1).continuous.sub (β.strand 0).continuous)
    ⟨1, by simp [h0, h1]⟩ ⟨0, by simp⟩
  exact zero_ne_one (β.injective t (sub_eq_zero.1 ht).symm)

/-- In the plane two points can change places: the point `0` moves to `1` through the upper half
plane and the point `1` to `0` through the lower one. -/
theorem exists_exchange :
    ∃ β : SurfaceBraid (Fin.valEmbedding.trans Nat.castEmbedding : Fin 2 ↪ ℂ),
      β.perm = Equiv.swap 0 1 := by
  refine ⟨⟨Equiv.swap 0 1, fun i => ⟨⟨fun t => if i = 0 then (t : ℂ) + t * (1 - t) * Complex.I
    else 1 - (t : ℂ) - t * (1 - t) * Complex.I, ?_⟩, ?_, ?_⟩, fun t i j h => ?_⟩, rfl⟩
  · split_ifs <;> fun_prop
  · fin_cases i <;> simp
  · fin_cases i <;> simp
  · by_contra hij
    have key : ((t : ℝ) : ℂ) + t * (1 - t) * Complex.I = 1 - (t : ℂ) - t * (1 - t) * Complex.I := by
      fin_cases i <;> fin_cases j <;> simp_all
    have hre := congrArg Complex.re key
    have him := congrArg Complex.im key
    simp at hre him
    nlinarith

/-! ### Homotopy -/

/-- Homotopic braids of two points of the plane have the same permutation; so the exchange of the
two points is not homotopic to the braid without motion. -/
theorem perm_eq_of_homotopic :
    ∀ α β : SurfaceBraid (Fin.valEmbedding.trans Nat.castEmbedding : Fin 2 ↪ ℂ),
      Homotopic α β → α.perm = β.perm := by
  rintro α β ⟨γ, hγ, rfl, rfl⟩
  refine Equiv.ext fun i => (Fin.valEmbedding.trans Nat.castEmbedding : Fin 2 ↪ ℂ).injective ?_
  rw [← ((γ 0).strand i).target, ← ((γ 1).strand i).target]
  refine (isPreconnected_univ (α := I)).constant_of_mapsTo (f := fun s => (γ s).strand i 1)
    (T := Set.range (Fin.valEmbedding.trans Nat.castEmbedding : Fin 2 ↪ ℂ))
    (Set.finite_range _).isDiscrete
    ((hγ i).comp (by fun_prop : Continuous fun s : I => (s, (1 : I)))).continuousOn
    (fun s _ => ?_) (Set.mem_univ _) (Set.mem_univ _)
  exact ⟨_, ((γ s).strand i).target.symm⟩

/-- All braids of one point of the line are homotopic. -/
theorem homotopic_of_one_point : ∀ α β : SurfaceBraid (⟨fun _ : Unit => (0 : ℝ),
    Function.injective_of_subsingleton _⟩ : Unit ↪ ℝ), Homotopic α β := by
  intro α β
  refine ⟨fun s => ⟨1, fun i => ⟨⟨fun t => (1 - (s : ℝ)) * α.strand i t + s * β.strand i t, ?_⟩,
    ?_, ?_⟩, fun _ => Function.injective_of_subsingleton _⟩, fun i => ?_, ?_, ?_⟩
  · exact (continuous_const.mul (α.strand i).continuous).add
      (continuous_const.mul (β.strand i).continuous)
  · simp
  · simp
  · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((α.strand i).continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          ((β.strand i).continuous.comp continuous_snd))
  · exact ext fun i t => by simp
  · exact ext fun i t => by simp

end Published3.SurfaceBraid
