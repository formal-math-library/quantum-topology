/-
Classes of based loops carried into a surface.
-/
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.Transvection
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Classes of based loops

A continuous map into a surface sends based loops to classes in its lattice: a homomorphism of
the fundamental group to a commutative group, compatible with maps of both spaces, which agrees
on a loop joined to the base point with the class of the loop.

## Main definitions

* `StableMappingClass.markedClass i x₀`: the homomorphism to the lattice.

## Main results

* `StableMappingClass.pushClass_markedClass`: naturality;
* `StableMappingClass.markedClass_conj`: loops joined to the base point.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient (mk)

namespace StableMappingClass

variable {X : Type*} [TopologicalSpace X] {x y z : X} (h : C(X, AddCircle (1 : ℝ)))

/-- The change of a lift along a path. -/
def turnAlong (p : Path x y) : ℝ := Canon.pathTurn (h ∘ p.extend)

/-- The change along a concatenation is the sum of the changes. -/
theorem turnAlong_trans (p : Path x y) (q : Path y z) :
    turnAlong h (p.trans q) = turnAlong h p + turnAlong h q := by
  have hp : Continuous (h ∘ p.extend) := h.continuous.comp p.continuous_extend
  have hq : Continuous (h ∘ q.extend) := h.continuous.comp q.continuous_extend
  obtain ⟨θ, hθ, hl⟩ := Canon.exists_addCircle_lift hp
  obtain ⟨η, hη, hl'⟩ := Canon.exists_addCircle_lift hq
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
    (show ((θ 1 - η 0 : ℝ) : AddCircle (1 : ℝ)) = 0 by
      rw [AddCircle.coe_sub, hl, hl', comp_apply, comp_apply, Path.extend_one, Path.extend_zero,
        sub_self])
  rw [zsmul_eq_mul, mul_one] at hm
  let Θ : ℝ → ℝ := fun t => if t ≤ 1 / 2 then θ (2 * t) else η (2 * t - 1) + (θ 1 - η 0)
  have hΘ : Continuous Θ := Continuous.if_le (by fun_prop) (by fun_prop) continuous_id
    continuous_const fun t ht => by
      subst ht
      norm_num
  have e := Canon.pathTurn_eq (g := h ∘ (p.trans q).extend)
    (h.continuous.comp (p.trans q).continuous_extend) hΘ.continuousOn fun t _ => ?_
  · rw [turnAlong, e, turnAlong, turnAlong, Canon.pathTurn_eq hp hθ.continuousOn fun t _ => hl t,
      Canon.pathTurn_eq hq hη.continuousOn fun t _ => hl' t]
    simp only [Θ]
    norm_num
    ring
  · by_cases ht : t ≤ 1 / 2
    · simp only [Θ, if_pos ht, hl, comp_apply, Path.extend_trans_of_le_half _ _ ht]
    · simp only [Θ, if_neg ht, comp_apply, Path.extend_trans_of_half_le _ _ (not_le.1 ht).le,
        ← hm, AddCircle.coe_add, hl']
      rw [(AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simp⟩, add_zero]

/-- Backwards the change is the opposite. -/
theorem turnAlong_symm (p : Path x y) : turnAlong h p.symm = -turnAlong h p := by
  have hp : Continuous (h ∘ p.extend) := h.continuous.comp p.continuous_extend
  obtain ⟨θ, hθ, hl⟩ := Canon.exists_addCircle_lift hp
  rw [turnAlong, Canon.pathTurn_eq (g := h ∘ p.symm.extend)
    (h.continuous.comp p.symm.continuous_extend) (θ := fun t => θ (1 - t))
    (hθ.comp (continuous_const.sub continuous_id)).continuousOn
    (fun t _ => by rw [hl]; simp), turnAlong,
    Canon.pathTurn_eq hp hθ.continuousOn fun t _ => hl t]
  norm_num

/-- A loop cut out of a path. -/
def pathLoop (p : Path x x) : ℝ → X := p.extend ∘ Int.fract

/-- A loop cut out of a path is a loop. -/
theorem isLoop_pathLoop (p : Path x x) : IsLoop (pathLoop p) :=
  ⟨ContinuousOn.comp_fract'' p.continuous_extend.continuousOn (by simp),
    fun t => congrArg p.extend (Int.fract_add_one t)⟩

/-- The turns along the loop of a path are the change along the path. -/
theorem cast_winding_pathLoop (p : Path x x) :
    (winding h (pathLoop p) : ℝ) = turnAlong h p := by
  have hc : Continuous (h ∘ pathLoop p) := h.continuous.comp (isLoop_pathLoop p).continuous
  obtain ⟨θ, hθ, hl⟩ := Canon.exists_addCircle_lift hc
  rw [cast_winding_eq_of_lift (isLoop_pathLoop p) hθ hl, ← Canon.pathTurn_eq hc hθ.continuousOn
    fun t _ => hl t, turnAlong]
  refine Canon.pathTurn_congr hc (h.continuous.comp p.continuous_extend) fun t ht => ?_
  rcases ht.2.eq_or_lt with rfl | h1
  · simp [pathLoop]
  · simp [pathLoop, Int.fract_eq_self.2 ⟨ht.1, h1⟩]

/-- Homotopic loops give the same turns. -/
theorem turnAlong_eq_of_homotopic {p q : Path x x} (hpq : p.Homotopic q) :
    turnAlong h p = turnAlong h q := by
  obtain ⟨H⟩ := hpq
  have hc : Continuous fun z : ℝ × ℝ =>
      H (projIcc 0 1 zero_le_one z.1, projIcc 0 1 zero_le_one z.2) :=
    H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))
  have hp : Continuous (h ∘ p.extend) := h.continuous.comp p.continuous_extend
  have hq : Continuous (h ∘ q.extend) := h.continuous.comp q.continuous_extend
  obtain ⟨θ, hθ, hl⟩ := Canon.exists_addCircle_lift hp
  obtain ⟨η, hη, hl'⟩ := Canon.exists_addCircle_lift hq
  have e := Canon.lift_sub_eq_of_homotopy
    (G := fun u t => h (H (projIcc 0 1 zero_le_one u, projIcc 0 1 zero_le_one t)))
    (h.continuous.comp hc)
    (fun u => by
      simp only [projIcc_left, projIcc_right]
      exact congrArg h ((H.target _).trans (H.source _).symm))
    hθ hη (fun t => by rw [hl, projIcc_left]; exact congrArg h (H.apply_zero _).symm)
    fun t => by rw [hl', projIcc_right]; exact congrArg h (H.apply_one _).symm
  rwa [← Canon.pathTurn_eq hp hθ.continuousOn fun t _ => hl t,
    ← Canon.pathTurn_eq hq hη.continuousOn fun t _ => hl' t] at e

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The class of a based loop carried into the surface. -/
def pathLatticeClass (i : C(X, F)) (p : Path x x) : loopLattice F :=
  ((isLoop_pathLoop p).map i.continuous).latticeClass

/-- Classes are equal when the turns are. -/
theorem pathLatticeClass_ext {i : C(X, F)} {p : Path x x} {a : loopLattice F}
    (h : ∀ k : C(F, AddCircle (1 : ℝ)), (a.1 k : ℝ) = turnAlong (k.comp i) p) :
    pathLatticeClass i p = a := by
  refine Subtype.ext (DFunLike.ext _ _ fun k => ?_)
  have e : (winding (k.comp i) (pathLoop p) : ℝ) = (a.1 k : ℝ) := by
    rw [cast_winding_pathLoop, h]
  exact_mod_cast e

/-- The class of a based loop determines its turns. -/
theorem cast_pathLatticeClass (i : C(X, F)) (p : Path x x) (k : C(F, AddCircle (1 : ℝ))) :
    ((pathLatticeClass i p).1 k : ℝ) = turnAlong (k.comp i) p :=
  cast_winding_pathLoop (k.comp i) p

/-- The homomorphism of the fundamental group to the classes in the surface. -/
def markedClass (i : C(X, F)) (x₀ : X) :
    FundamentalGroup X x₀ →* Multiplicative (loopLattice F) :=
  MonoidHom.mk' (fun a => Quotient.liftOn (show Path.Homotopic.Quotient x₀ x₀ from a)
    (fun p => Multiplicative.ofAdd (pathLatticeClass i p)) fun p q hpq =>
      congrArg Multiplicative.ofAdd (pathLatticeClass_ext fun k => by
        rw [cast_pathLatticeClass, turnAlong_eq_of_homotopic _ hpq])) fun a b => by
    induction a using Quotient.inductionOn with | _ p =>
    induction b using Quotient.inductionOn with | _ q =>
    show Multiplicative.ofAdd (pathLatticeClass i (q.trans p)) = _
    refine congrArg Multiplicative.ofAdd (pathLatticeClass_ext fun k => ?_)
    show ((((pathLatticeClass i p).1 + (pathLatticeClass i q).1) k : ℤ) : ℝ) = _
    rw [AddMonoidHom.add_apply, Int.cast_add, cast_pathLatticeClass, cast_pathLatticeClass,
      turnAlong_trans]
    ring

/-- The value at the class of a path. -/
theorem markedClass_mk (i : C(X, F)) {x₀ : X} (p : Path x₀ x₀) :
    markedClass i x₀ (FundamentalGroup.fromPath (mk p)) =
      Multiplicative.ofAdd (pathLatticeClass i p) := rfl

/-- A loop joined to the base point has the class of the loop. -/
theorem markedClass_conj (i : C(X, F)) {x₀ : X} {γ : ℝ → X} (hγ : IsLoop γ) (p : Path x₀ (γ 0))
    (l : Path (γ 0) (γ 0)) (hl : ∀ t : I, l t = γ t) :
    markedClass i x₀ (FundamentalGroup.fromPath (mk ((p.trans l).trans p.symm))) =
      Multiplicative.ofAdd (hγ.map i.continuous).latticeClass := by
  refine congrArg Multiplicative.ofAdd (pathLatticeClass_ext fun k => ?_)
  rw [turnAlong_trans, turnAlong_trans, turnAlong_symm]
  have hc : Continuous (k.comp i ∘ γ) := (k.comp i).continuous.comp hγ.continuous
  obtain ⟨θ, hθ, hθl⟩ := Canon.exists_addCircle_lift hc
  show (winding (k.comp i) γ : ℝ) = _
  rw [cast_winding_eq_of_lift hγ hθ hθl]
  unfold turnAlong
  rw [
    Canon.pathTurn_congr (g := (k.comp i) ∘ l.extend)
      ((k.comp i).continuous.comp l.continuous_extend) hc
      fun t ht => by simp [Path.extend_apply _ ht, hl],
    Canon.pathTurn_eq hc hθ.continuousOn fun t _ => hθl t]
  ring

/-- Maps of the two spaces which commute push classes alike. -/
theorem pushClass_markedClass {i : C(X, F)} {x₀ : X} (f : C(X, X)) (hf : f x₀ = x₀) (Φ : C(F, F))
    (hΦ : ∀ s, Φ (i s) = i (f s)) (a : FundamentalGroup X x₀) :
    pushClass Φ (Multiplicative.toAdd (markedClass i x₀ a)) =
      Multiplicative.toAdd (markedClass i x₀ (FundamentalGroup.mapOfEq f hf a)) := by
  induction a using Quotient.inductionOn with | _ p =>
  refine (?_ : _ = _).trans (congrArg (fun a => Multiplicative.toAdd (markedClass i x₀ a))
    (FundamentalGroup.mapOfEq_apply f hf _).symm)
  show pushClass Φ (pathLatticeClass i p) =
    pathLatticeClass i ((p.map f.continuous).cast hf.symm hf.symm)
  refine Subtype.ext (DFunLike.ext _ _ fun k => ?_)
  show winding k (Φ ∘ i ∘ pathLoop p) =
    winding k (i ∘ pathLoop ((p.map f.continuous).cast hf.symm hf.symm))
  refine congrArg (winding k) (funext fun t => ?_)
  simp only [comp_apply, pathLoop, hΦ]
  rfl

end StableMappingClass
