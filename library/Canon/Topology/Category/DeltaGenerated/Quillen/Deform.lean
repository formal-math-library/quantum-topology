import Canon.Topology.Category.DeltaGenerated.Quillen.Cube
import Canon.Topology.Category.DeltaGenerated.Quillen.Pi

universe u v

open Topology Topology.Homotopy unitInterval

namespace DeltaGeneratedQuillen

section EndPaths

variable {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]

/-- The pairs `(a, γ)` of a point `a` of `A` and a path `γ : I → B` ending at `f a`. -/
abbrev EndPaths (f : C(A, B)) : Type (max u v) := {p : A × C(I, B) // p.2 1 = f p.1}

/-- The start `γ 0` of the path of a point of `EndPaths f`. -/
def endPathsStart (f : C(A, B)) : C(EndPaths f, B) :=
  ⟨fun p => p.1.2 0, (continuous_eval_const 0).comp (continuous_snd.comp continuous_subtype_val)⟩

/-- The lifted path of `c` at time `s`, at the parameter `t`: run the new start `H (c, ·)`
backwards from `s` to `0`, then the old path `γ c`; the parameter is cut at `s / (1 + s)`. -/
noncomputable def liftPathFun {n : ℕ} (γ : (I^(Fin n)) → C(I, B)) (H : C((I^(Fin n)) × I, B)) :
    ((I^(Fin n)) × I) × I → B := fun x =>
  if (x.2 : ℝ) * (1 + x.1.2) ≤ x.1.2 then H (x.1.1, clamp (x.1.2 - x.2 * (1 + x.1.2)))
  else γ x.1.1 (clamp (x.2 * (1 + x.1.2) - x.1.2))

/-- The glued map is continuous: its two pieces agree where the cut is met. -/
theorem continuous_liftPathFun {n : ℕ} (γ : C(I^(Fin n), C(I, B))) (H : C((I^(Fin n)) × I, B))
    (hH : ∀ c, H (c, 0) = γ c 0) : Continuous (liftPathFun γ H) := by
  refine Continuous.if_le ?_ ?_ (by fun_prop) (by fun_prop) ?_
  · exact H.continuous.comp (continuous_fst.fst.prodMk (clamp.continuous.comp (by fun_prop)))
  · exact continuous_eval.comp ((γ.continuous.comp continuous_fst.fst).prodMk
      (clamp.continuous.comp (by fun_prop)))
  · intro x hx
    simp only [hx, sub_self]
    have h0 : clamp 0 = 0 := Set.projIcc_left zero_le_one
    rw [h0, hH]

/-- The start of `EndPaths f` is a Serre fibration. -/
theorem isSerreFibration_endPathsStart (f : C(A, B)) :
    IsSerreFibration (endPathsStart f) := by
  intro n g H hH
  let γ : C(I^(Fin n), C(I, B)) :=
    ⟨fun c => (g c).1.2, continuous_snd.comp (continuous_subtype_val.comp g.continuous)⟩
  have hH' : ∀ c, H (c, 0) = γ c 0 := hH
  let Φ : C(((I^(Fin n)) × I) × I, B) := ⟨liftPathFun γ H, continuous_liftPathFun γ H hH'⟩
  have h1 : ∀ x : (I^(Fin n)) × I, Φ (x, 1) = f (g x.1).1.1 := by
    intro x
    have hn : ¬ ((1 : I) : ℝ) * (1 + x.2) ≤ x.2 := by simp
    change (if ((1 : I) : ℝ) * (1 + x.2) ≤ x.2 then _ else _) = _
    rw [if_neg hn]
    have hc : clamp (((1 : I) : ℝ) * (1 + x.2) - x.2) = 1 := by
      rw [Set.Icc.coe_one, one_mul, add_sub_cancel_right]
      exact Set.projIcc_right zero_le_one
    rw [hc]
    exact (g x.1).2
  refine ⟨⟨fun x => ⟨((g x.1).1.1, Φ.curry x), h1 x⟩, ?_⟩, fun c => ?_, ?_⟩
  · exact Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp
      (g.continuous.comp continuous_fst))).prodMk (Φ.curry.continuous)) _
  · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
    change (if (t : ℝ) * (1 + ((0 : I) : ℝ)) ≤ ((0 : I) : ℝ) then _ else _) = _
    split_ifs with ht
    · have ht0 : t = 0 := by
        apply Subtype.ext
        simp only [Set.Icc.coe_zero, add_zero, mul_one] at ht
        exact le_antisymm ht t.2.1
      subst ht0
      have h0 : clamp (((0 : I) : ℝ) - ((0 : I) : ℝ) * (1 + ((0 : I) : ℝ))) = 0 := by
        simp only [Set.Icc.coe_zero, zero_mul, sub_zero]
        exact Set.projIcc_left zero_le_one
      rw [h0]
      exact hH' c
    · have hc : clamp ((t : ℝ) * (1 + ((0 : I) : ℝ)) - ((0 : I) : ℝ)) = t := by
        simp only [Set.Icc.coe_zero, add_zero, mul_one, sub_zero]
        exact clamp_val t
      rw [hc]
      rfl
  · ext x
    change (if ((0 : I) : ℝ) * (1 + x.2) ≤ x.2 then _ else _) = H x
    have hz : ((0 : I) : ℝ) * (1 + x.2) ≤ x.2 := by simp [x.2.2.1]
    rw [if_pos hz]
    have hc : clamp ((x.2 : ℝ) - ((0 : I) : ℝ) * (1 + x.2)) = x.2 := by
      simp only [Set.Icc.coe_zero, zero_mul, sub_zero]
      exact clamp_val x.2
    rw [hc]

end EndPaths

/-- A Serre fibration stays one when its source is given the Delta-generated topology. -/
theorem isSerreFibration_equiv {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (p : C(X, Y)) (hp : IsSerreFibration p) :
    IsSerreFibration (p.comp ⟨_, WithGeneratedByTopology.continuous_equiv
      (X := fun n ↦ Fin n → ℝ) (Y := X)⟩) := by
  intro n g H hH
  obtain ⟨G, hG0, hG⟩ := hp n ⟨_, WithGeneratedByTopology.continuous_equiv.comp g.continuous⟩
    H hH
  refine ⟨⟨WithGeneratedByTopology.equiv.symm ∘ G,
    (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := fun n ↦ Fin n → ℝ) _).mpr
      G.continuous⟩, hG0, hG⟩

section Deformation

variable {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]

/-- The homotopy from the identity of `B` to `f ∘ r`, read off `F : B × I → B`. -/
def deformHomotopy (f : C(A, B)) (r : C(B, A)) (F : C(B × I, B)) (h0 : ∀ b, F (b, 0) = b)
    (h1 : ∀ b, F (b, 1) = f (r b)) : (ContinuousMap.id B).Homotopy (f.comp r) where
  toFun x := F (x.2, x.1)
  continuous_toFun := F.continuous.comp (continuous_snd.prodMk continuous_fst)
  map_zero_left b := h0 b
  map_one_left b := h1 b

/-- The same homotopy, fixed at a point `f x` of the image of `f`. -/
def deformHomotopyRel (f : C(A, B)) (r : C(B, A)) (F : C(B × I, B)) (h0 : ∀ b, F (b, 0) = b)
    (h1 : ∀ b, F (b, 1) = f (r b)) (hfix : ∀ a t, F (f a, t) = f a) (x : A) :
    (ContinuousMap.id B).HomotopyRel (f.comp r) {f x} where
  toHomotopy := deformHomotopy f r F h0 h1
  prop' t b hb := by
    rw [Set.mem_singleton_iff.mp hb]
    exact hfix x t

/-- A map with a retraction `r` and a homotopy from the identity to `f ∘ r` fixing the image of
`f` pointwise is bijective on `π₀` and on `πₙ` at every basepoint. -/
theorem bijective_of_deformation (f : C(A, B)) (r : C(B, A)) (hr : ∀ a, r (f a) = a)
    (F : C(B × I, B)) (h0 : ∀ b, F (b, 0) = b) (h1 : ∀ b, F (b, 1) = f (r b))
    (hfix : ∀ a t, F (f a, t) = f a) :
    Function.Bijective (pi0Map f) ∧
      ∀ (n : ℕ) (x : A), Function.Bijective (piMap f (x := x) rfl n) := by
  have hrf : r.comp f = ContinuousMap.id A := ContinuousMap.ext hr
  refine ⟨⟨Function.LeftInverse.injective (g := pi0Map r) fun a => ?_,
    Function.RightInverse.surjective (g := pi0Map r) fun b => ?_⟩, fun n x => ?_⟩
  · rw [← Function.comp_apply (f := pi0Map r), pi0Map_comp, hrf, pi0Map_id, id]
  · rw [← Function.comp_apply (f := pi0Map f), pi0Map_comp,
      ← pi0Map_eq_of_homotopy (deformHomotopy f r F h0 h1), pi0Map_id, id]
  · have hx : r (f x) = x := hr x
    have hfx : f.comp r (f x) = f x := congrArg f hx
    have hl : piMap r hx n ∘ piMap f rfl n = id := by
      rw [piMap_comp f r rfl hx hx n, piMap_congr hrf hx rfl n, piMap_id x rfl n]
    have hrt : piMap f rfl n ∘ piMap r hx n = id :=
      (piMap_comp r f hx rfl hfx n).trans
        ((piMap_eq_of_homotopyRel (deformHomotopyRel f r F h0 h1 hfix x) (y := f x) rfl hfx
          n).symm.trans (piMap_id (f x) rfl n))
    exact ⟨Function.LeftInverse.injective (g := piMap r hx n) (congrFun hl),
      Function.RightInverse.surjective (g := piMap r hx n) (congrFun hrt)⟩

end Deformation

end DeltaGeneratedQuillen
