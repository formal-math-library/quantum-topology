import Canon.Other.Proofs.Lemmas.Topology.ContinuousLog
import Canon.Other.Proofs.Lemmas.Topology.FibreDescent
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Loops of a convex plane set with at most one point removed

An open convex subset of the plane without one of its points is the image of a contractible set of
logarithms. So it is path connected, and a functor on its fundamental groupoid sends all loops to
identities as soon as it sends one small circle round the missing point to an identity.

## Main results

* `Canon.PointedConvex.isPathConnected_diff`: a non-empty open convex set without at most one point
  is path connected.
* `Canon.PointedConvex.pathImage_eq_id`: the criterion for killing all loops.
-/

open CategoryTheory Topology Set Metric
open Complex (exp)
open scoped unitInterval Real

noncomputable section

namespace Canon.PointedConvex

universe v u

open FibreDescent

section Casts

variable {Y : Type*} [TopologicalSpace Y] {C : Type u} [Category.{v} C]
  (K : FundamentalGroupoid Y ⥤ C)

theorem pathImage_cast {a b a' b' : Y} (δ : Path a b) (ha : a' = a) (hb : b' = b) :
    pathImage K (δ.cast ha hb) = eqToHom (congrArg (fun y => K.obj ⟨y⟩) ha) ≫ pathImage K δ ≫
      eqToHom (congrArg (fun y => K.obj ⟨y⟩) hb.symm) := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg (pathImage K) (Path.ext rfl)

theorem pathImage_eq_of_coe {a b a' b' : Y} (δ : Path a b) (δ' : Path a' b')
    (h : ∀ t, δ' t = δ t) :
    pathImage K δ' = eqToHom (congrArg (fun y => K.obj ⟨y⟩)
        (δ'.source.symm.trans ((h 0).trans δ.source))) ≫ pathImage K δ ≫
      eqToHom (congrArg (fun y => K.obj ⟨y⟩)
        (δ.target.symm.trans ((h 1).symm.trans δ'.target))) := by
  rw [← pathImage_cast K δ (δ'.source.symm.trans ((h 0).trans δ.source))
    (δ'.target.symm.trans ((h 1).trans δ.target))]
  exact congrArg (pathImage K) (Path.ext (funext h))

end Casts

/-- The logarithms of the differences from `z` of the points of `G`. -/
def logSet (G : Set ℂ) (z : ℂ) : Set ℂ := {w | z + exp w ∈ G}

variable {G : Set ℂ} (hG : Convex ℝ G) (hGo : IsOpen G) {z : ℂ} (hz : z ∈ G)

/-- Back from logarithms to the set without `z`. -/
def expMap (G : Set ℂ) (z : ℂ) : C(logSet G z, (G \ {z} : Set ℂ)) :=
  ⟨fun w => ⟨z + exp w, w.2, by simp⟩, by fun_prop⟩

include hG hz in
theorem mem_logSet_of_re_le {w w' : ℂ} (hw : w ∈ logSet G z) (him : w'.im = w.im)
    (hre : w'.re ≤ w.re) : w' ∈ logSet G z := by
  have h : exp w' = Real.exp (w'.re - w.re) • exp w := by
    rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [him]
  show z + exp w' ∈ G
  rw [h]
  exact hG.add_smul_mem hz hw ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩

include hGo hz in
theorem exists_halfPlane_subset : ∃ m : ℝ, ∀ w : ℂ, w.re ≤ m → w ∈ logSet G z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hGo z hz
  refine ⟨Real.log (ε / 2), fun w hw => hball ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
  calc Real.exp w.re ≤ Real.exp (Real.log (ε / 2)) := Real.exp_le_exp.2 hw
    _ = ε / 2 := Real.exp_log (by linarith)
    _ < ε := by linarith

include hG hGo hz in
theorem contractibleSpace_logSet : ContractibleSpace (logSet G z) := by
  obtain ⟨m, hm⟩ := exists_halfPlane_subset hGo hz
  rw [contractible_iff_id_nullhomotopic]
  let low : C(logSet G z, logSet G z) :=
    ⟨fun w => ⟨⟨min (w : ℂ).re m, (w : ℂ).im⟩, hm _ (min_le_right _ _)⟩, by
      refine Continuous.subtype_mk ?_ _
      exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
        Continuous fun w : logSet G z => (min (w : ℂ).re m, (w : ℂ).im))⟩
  let a : logSet G z := ⟨m, hm _ (by simp)⟩
  refine ⟨a, ?_⟩
  have h1 : (ContinuousMap.id (logSet G z)).Homotopic low := by
    refine ⟨⟨⟨fun p => ⟨⟨(1 - (p.1 : ℝ)) * (p.2 : ℂ).re + p.1 * min (p.2 : ℂ).re m, (p.2 : ℂ).im⟩,
      mem_logSet_of_re_le hG hz p.2.2 rfl ?_⟩, ?_⟩, fun w => ?_, fun w => ?_⟩⟩
    · have := min_le_left (p.2 : ℂ).re m
      nlinarith [p.1.2.1]
    · refine Continuous.subtype_mk ?_ _
      exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
        Continuous fun p : I × logSet G z =>
          ((1 - (p.1 : ℝ)) * (p.2 : ℂ).re + p.1 * min (p.2 : ℂ).re m, (p.2 : ℂ).im))
    · exact Subtype.ext (Complex.ext (by simp) rfl)
    · exact Subtype.ext (Complex.ext (by simp [low]) rfl)
  have h2 : low.Homotopic (ContinuousMap.const _ a) := by
    refine ⟨⟨⟨fun p => ⟨(1 - (p.1 : ℝ) : ℂ) * (low p.2 : ℂ) + (p.1 : ℝ) * (m : ℂ), hm _ ?_⟩, ?_⟩,
      fun w => ?_, fun w => ?_⟩⟩
    · have h0 : (low p.2 : ℂ).re ≤ m := min_le_right _ _
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.sub_im, Complex.one_im, Complex.ofReal_im]
      nlinarith [p.1.2.2]
    · fun_prop
    · exact Subtype.ext (by simp)
    · exact Subtype.ext (by simp [a])
  exact h1.trans h2

include hG hGo hz in
theorem isPathConnected_diff_singleton : IsPathConnected (G \ {z}) := by
  have := contractibleSpace_logSet hG hGo hz
  have h : range (fun w : logSet G z => ((expMap G z w : (G \ {z} : Set ℂ)) : ℂ)) = G \ {z} := by
    refine Subset.antisymm (range_subset_iff.2 fun w => (expMap G z w).2) fun p hp => ?_
    have hne : p - z ≠ 0 := sub_ne_zero.2 hp.2
    refine ⟨⟨Complex.log (p - z), ?_⟩, ?_⟩
    · show z + exp (Complex.log (p - z)) ∈ G
      rw [Complex.exp_log hne, add_sub_cancel]
      exact hp.1
    · show z + exp (Complex.log (p - z)) = p
      rw [Complex.exp_log hne, add_sub_cancel]
  rw [← h]
  exact isPathConnected_range (by fun_prop)

include hG hGo in
/-- A non-empty open convex set without at most one point is path connected. -/
theorem isPathConnected_diff {E : Set ℂ} (hE : E.Subsingleton) (hEG : E ⊆ G)
    (hne : (G \ E).Nonempty) : IsPathConnected (G \ E) := by
  rcases hE.eq_empty_or_singleton with rfl | ⟨z, rfl⟩
  · rw [sdiff_empty] at hne ⊢
    exact hG.isPathConnected hne
  · exact isPathConnected_diff_singleton hG hGo (hEG rfl)

variable {C : Type u} [Category.{v} C]

section Pointed

variable (K : FundamentalGroupoid (G \ {z} : Set ℂ) ⥤ C)

/-- The image of a path between logarithms, which is independent of the path. -/
def between [ContractibleSpace (logSet G z)] (w w' : logSet G z) :
    K.obj ⟨expMap G z w⟩ ⟶ K.obj ⟨expMap G z w'⟩ :=
  pathImage K ((PathConnectedSpace.somePath w w').map (expMap G z).continuous)

variable [ContractibleSpace (logSet G z)]

theorem pathImage_eq_between {w w' : logSet G z} (δ : Path w w') :
    pathImage K (δ.map (expMap G z).continuous) = between K w w' :=
  pathImage_congr K ((SimplyConnectedSpace.paths_homotopic δ _).map (expMap G z))

theorem between_self (w : logSet G z) : between K w w = 𝟙 _ := by
  rw [← pathImage_eq_between K (Path.refl w)]
  exact (congrArg (pathImage K) (Path.ext rfl)).trans (pathImage_refl K)

theorem between_trans (w w' w'' : logSet G z) :
    between K w w' ≫ between K w' w'' = between K w w'' := by
  rw [between, between, ← pathImage_trans, ← Path.map_trans, pathImage_eq_between]

/-- The image of the paths between two logarithms of one point is trivial. -/
def Trivial (w w' : logSet G z) : Prop :=
  ∃ h : expMap G z w = expMap G z w', between K w w' = eqToHom (congrArg (fun y => K.obj ⟨y⟩) h)

theorem trivial_refl (w : logSet G z) : Trivial K w w :=
  ⟨rfl, between_self K w⟩

theorem Trivial.trans {K : FundamentalGroupoid (G \ {z} : Set ℂ) ⥤ C} {w w' w'' : logSet G z}
    (h : Trivial K w w') (h' : Trivial K w' w'') : Trivial K w w'' :=
  ⟨h.1.trans h'.1, by rw [← between_trans K w w' w'', h.2, h'.2, eqToHom_trans]⟩

theorem Trivial.symm {K : FundamentalGroupoid (G \ {z} : Set ℂ) ⥤ C} {w w' : logSet G z}
    (h : Trivial K w w') : Trivial K w' w := by
  refine ⟨h.1.symm, ?_⟩
  have e := between_trans K w w' w
  rw [between_self, h.2] at e
  have e' := congrArg (eqToHom (congrArg (fun y => K.obj ⟨y⟩) h.1.symm) ≫ ·) e
  simpa using e'

/-- Adding a period. -/
def shift (k : ℤ) : C(logSet G z, logSet G z) :=
  ⟨fun w => ⟨w + k * (2 * π * Complex.I), by
    show z + exp (_ + _) ∈ G
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact w.2⟩, by fun_prop⟩

omit [ContractibleSpace (logSet G z)] in
theorem expMap_shift (k : ℤ) (w : logSet G z) : expMap G z (shift k w) = expMap G z w :=
  Subtype.ext (by
    show z + exp (_ + _) = z + exp _
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])

theorem between_shift (k : ℤ) (w w' : logSet G z) :
    between K (shift k w) (shift k w') =
      eqToHom (congrArg (fun y => K.obj ⟨y⟩) (expMap_shift k w)) ≫ between K w w' ≫
        eqToHom (congrArg (fun y => K.obj ⟨y⟩) (expMap_shift k w').symm) := by
  rw [← pathImage_eq_between K ((PathConnectedSpace.somePath w w').map (shift k).continuous)]
  exact pathImage_eq_of_coe K _ _ fun t => expMap_shift k _

theorem trivial_shift {a : logSet G z} (h1 : Trivial K a (shift 1 a)) (w : logSet G z) (k : ℤ) :
    Trivial K w (shift k w) := by
  have step : ∀ j : ℤ, Trivial K (shift j a) (shift (j + 1) a) := fun j => by
    have e : shift j (shift 1 a) = shift (j + 1) a := Subtype.ext (by
      simp only [shift, ContinuousMap.coe_mk]; push_cast; ring)
    rw [← e]
    refine ⟨((expMap_shift j a).trans h1.1).trans (expMap_shift j _).symm, ?_⟩
    rw [between_shift, h1.2]
    simp
  have hk : Trivial K a (shift k a) := by
    induction k using Int.induction_on with
    | zero =>
      rw [show shift 0 a = a from Subtype.ext (by simp [shift])]
      exact trivial_refl K a
    | succ i hi => exact hi.trans (step i)
    | pred i hi =>
      refine hi.trans (Trivial.symm ?_)
      have := step (-(i : ℤ) - 1)
      rwa [sub_add_cancel] at this
  refine ⟨(expMap_shift k w).symm, ?_⟩
  rw [← between_trans K w a (shift k w), ← between_trans K a (shift k a) (shift k w), hk.2,
    between_shift]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, between_trans, between_self, Category.id_comp]

end Pointed

include hG hGo hz in
/-- A functor which kills a small circle round the missing point kills all loops. -/
theorem pathImage_eq_id_singleton (K : FundamentalGroupoid (G \ {z} : Set ℂ) ⥤ C) {δ : ℝ}
    (hδ : 0 < δ) (hball : closedBall z δ ⊆ G)
    (hcircle : ∀ {b : (G \ {z} : Set ℂ)} (l : Path b b),
      (∀ t : I, (l t : ℂ) = z + δ * exp ((2 * π * (t : ℝ) : ℝ) * Complex.I)) →
        pathImage K l = 𝟙 _)
    {b : (G \ {z} : Set ℂ)} (L : Path b b) : pathImage K L = 𝟙 _ := by
  have := contractibleSpace_logSet hG hGo hz
  have hmem : ∀ t : ℝ, (Real.log δ : ℂ) + (2 * π * t : ℝ) * Complex.I ∈ logSet G z := fun t => by
    refine hball ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    simp [Real.exp_log hδ]
  let a : logSet G z := ⟨_, hmem 0⟩
  have h1 : Trivial K a (shift 1 a) := by
    have hexp : expMap G z a = expMap G z (shift 1 a) := (expMap_shift 1 a).symm
    let seg : Path a (shift 1 a) :=
      { toFun := fun t => ⟨_, hmem t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [a])
        target' := Subtype.ext (by simp [a, shift]) }
    refine ⟨hexp, ?_⟩
    have hl := hcircle ((seg.map (expMap G z).continuous).cast rfl hexp) fun t => by
      show z + exp ((Real.log δ : ℂ) + (2 * π * (t : ℝ) : ℝ) * Complex.I) = _
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hδ]
    rw [pathImage_cast, pathImage_eq_between] at hl
    have e := congrArg (· ≫ eqToHom (congrArg (fun y => K.obj ⟨y⟩) hexp)) hl
    simpa using e
  obtain ⟨θ, hθ, hθ'⟩ := exists_continuous_log (X := ℝ)
    (f := fun t => (L.extend t : ℂ) - z) (by fun_prop) fun t => sub_ne_zero.2 (L.extend t).2.2
  have hθmem : ∀ t, θ t ∈ logSet G z := fun t => by
    show z + exp (θ t) ∈ G
    rw [hθ', add_sub_cancel]
    exact (L.extend t).2.1
  let w₀ : logSet G z := ⟨θ 0, hθmem 0⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show exp (θ 1) = exp (θ 0) by rw [hθ', hθ', L.extend_one, L.extend_zero])
  let lifted : Path w₀ (shift k w₀) :=
    { toFun := fun t => ⟨θ t, hθmem t⟩
      continuous_toFun := by fun_prop
      source' := rfl
      target' := Subtype.ext hk }
  obtain ⟨h, hh⟩ := trivial_shift K h1 w₀ k
  have e : ∀ t : I, L t = (lifted.map (expMap G z).continuous) t := fun t => Subtype.ext (by
    show (L t : ℂ) = z + exp (θ t)
    rw [hθ', add_sub_cancel, L.extend_apply])
  rw [pathImage_eq_of_coe K _ L e, pathImage_eq_between, hh, eqToHom_trans, eqToHom_trans,
    eqToHom_refl]

include hG hGo in
/-- A functor which kills small circles round the missing point, if there is one, kills all loops
of an open convex set without at most one point. -/
theorem pathImage_eq_id {E : Set ℂ} (hE : E.Subsingleton) (hEG : E ⊆ G)
    (K : FundamentalGroupoid (G \ E : Set ℂ) ⥤ C)
    (hcircle : ∀ z ∈ E, ∃ δ : ℝ, 0 < δ ∧ closedBall z δ ⊆ G ∧
      ∀ {b : (G \ E : Set ℂ)} (l : Path b b),
        (∀ t : I, (l t : ℂ) = z + δ * exp ((2 * π * (t : ℝ) : ℝ) * Complex.I)) →
          pathImage K l = 𝟙 _)
    {b : (G \ E : Set ℂ)} (L : Path b b) : pathImage K L = 𝟙 _ := by
  rcases hE.eq_empty_or_singleton with rfl | ⟨z, rfl⟩
  · have hc : Convex ℝ (G \ (∅ : Set ℂ)) := by rwa [sdiff_empty]
    have := hc.contractibleSpace ⟨b, b.2⟩
    exact (pathImage_congr K (SimplyConnectedSpace.paths_homotopic L _)).trans (pathImage_refl K)
  · obtain ⟨δ, hδ, hball, h⟩ := hcircle z rfl
    exact pathImage_eq_id_singleton hG hGo (hEG rfl) K hδ hball h L

end Canon.PointedConvex

end
