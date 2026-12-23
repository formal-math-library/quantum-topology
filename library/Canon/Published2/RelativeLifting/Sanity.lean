import Canon.Published2.Cofibration
import Canon.Published2.RelativeLifting
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Homotopy.Contractible

/-!
# Tests for the homotopy extension and lifting property
-/

namespace Published2.RelativeLifting.Sanity

open unitInterval Cofibration

section General

variable {A K Y Z : Type*} [TopologicalSpace A] [TopologicalSpace K] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- HELP gives the relative lifting property up to homotopy: take the constant homotopy on `A`. -/
theorem HasHELP.liftsUpToHomotopy {i : C(A, K)} {e : C(Y, Z)} (h : HasHELP i e) :
    LiftsUpToHomotopy i e := by
  intro f g hfg
  obtain ⟨g', h', hg, hh⟩ := h f g ((ContinuousMap.Homotopy.refl (f.comp i)).cast rfl hfg)
  refine ⟨g', hg, ⟨h', ?_⟩⟩
  rintro t _ ⟨a, rfl⟩
  exact hh t a

/-- The identity has the relative lifting property up to homotopy. -/
theorem liftsUpToHomotopy_id (i : C(A, K)) : LiftsUpToHomotopy i (ContinuousMap.id Z) :=
  fun f _ h => ⟨f, h, .refl f⟩

/-- For the inclusion of the empty space in a point, HELP says that every point of `Z` is joined by
a path to a point in the image of `e`. -/
theorem hasHELP_point_iff (i : C(Empty, Unit)) (e : C(Y, Z)) :
    HasHELP i e ↔ ∀ z, ∃ y, Joined z (e y) := by
  constructor
  · intro h z
    obtain ⟨g', h', -, -⟩ := h (.const _ z) ⟨Empty.elim, continuous_of_discreteTopology⟩
      ⟨⟨fun p => p.2.elim, continuous_iff_continuousAt.2 fun p => p.2.elim⟩, fun a => a.elim, fun a => a.elim⟩
    exact ⟨g' (), ⟨h'.evalAt ()⟩⟩
  · intro h f g _
    obtain ⟨y, ⟨p⟩⟩ := h (f ())
    refine ⟨.const _ y, ⟨⟨fun q => p q.1, by fun_prop⟩, fun _ => p.source, fun _ => p.target⟩, ?_,
      fun _ a => a.elim⟩
    ext a
    exact a.elim

/-- If `e` has the relative lifting property up to homotopy for the end points of the interval, it
is injective on path components. -/
theorem joined_of_liftsUpToHomotopy {i : C(Bool, I)} (h0 : i false = 0) (h1 : i true = 1) {e : C(Y, Z)}
    (h : LiftsUpToHomotopy i e) {y₀ y₁ : Y} (hy : Joined (e y₀) (e y₁)) : Joined y₀ y₁ := by
  obtain ⟨p⟩ := hy
  let g : C(Bool, Y) := ⟨fun b => cond b y₁ y₀, continuous_of_discreteTopology⟩
  obtain ⟨g', hg, -⟩ := h p.toContinuousMap g (by
    ext (_ | _)
    · exact (congrArg p h0).trans p.source
    · exact (congrArg p h1).trans p.target)
  exact ⟨⟨g', (congrArg g' h0).symm.trans (DFunLike.congr_fun hg false),
    (congrArg g' h1).symm.trans (DFunLike.congr_fun hg true)⟩⟩

/-- If the map from a point to `z` has the relative lifting property up to homotopy for the end
points of the interval, every loop at `z` is null-homotopic. -/
theorem homotopic_refl_of_liftsUpToHomotopy {i : C(Bool, I)} (h0 : i false = 0) (h1 : i true = 1) {z : Z}
    (h : LiftsUpToHomotopy i (ContinuousMap.const Unit z)) (p : Path z z) :
    p.Homotopic (.refl z) := by
  obtain ⟨g', -, H⟩ := h p.toContinuousMap (.const Bool ()) (by
    ext (_ | _)
    · exact (congrArg p h0).trans p.source
    · exact (congrArg p h1).trans p.target)
  rwa [Bool.range_eq, h0, h1] at H

/-- The map from two points to one does not have the relative lifting property for the end points of
the interval. -/
theorem not_liftsUpToHomotopy {i : C(Bool, I)} (h0 : i false = 0) (h1 : i true = 1) :
    ¬ LiftsUpToHomotopy i (ContinuousMap.const Bool ()) := by
  intro h
  obtain ⟨p⟩ := joined_of_liftsUpToHomotopy h0 h1 h (y₀ := false) (y₁ := true) (.refl ())
  have := (isPreconnected_univ.image p p.continuous.continuousOn).subsingleton ⟨0, trivial, p.source⟩
    ⟨1, trivial, p.target⟩
  exact Bool.false_ne_true this

end General

section Cofibration

universe u

variable {A K : Type u} [TopologicalSpace A] [TopologicalSpace K]

/-- HELP for all identity maps is the homotopy extension property. -/
theorem forall_hasHELP_id_iff_isCofibration (i : C(A, K)) :
    (∀ (Z : Type u) [TopologicalSpace Z], HasHELP i (ContinuousMap.id Z)) ↔ IsCofibration i := by
  constructor
  · intro h Y _ f H hH
    obtain ⟨_, h', -, hh⟩ := h Y f ⟨fun a => H (a, 1), by fun_prop⟩
      ⟨H.comp .prodSwap, hH, fun _ => rfl⟩
    exact ⟨h'.toContinuousMap.comp .prodSwap, h'.apply_zero, fun a t => hh t a⟩
  · intro hi Z _ f g h
    obtain ⟨H, hH, hh⟩ := hi Z f (h.toContinuousMap.comp .prodSwap) h.apply_zero
    exact ⟨⟨fun x => H (x, 1), by fun_prop⟩, ⟨H.comp .prodSwap, hH, fun _ => rfl⟩,
      ContinuousMap.ext fun a => (hh a 1).trans (h.apply_one a), fun t a => hh a t⟩

/-- The projection of a product with contractible second factor has HELP for every cofibration. -/
theorem hasHELP_fst {i : C(A, K)} (hi : IsCofibration i) (Z C : Type u) [TopologicalSpace Z]
    [TopologicalSpace C] [ContractibleSpace C] :
    HasHELP i (ContinuousMap.fst : C(Z × C, Z)) := by
  intro f g h
  obtain ⟨g₁, h', hg₁, hh⟩ := (forall_hasHELP_id_iff_isCofibration i).2 hi Z f
    (ContinuousMap.fst.comp g) h
  obtain ⟨c, ⟨G⟩⟩ := id_nullhomotopic C
  obtain ⟨g₂, -, hg₂, -⟩ := (forall_hasHELP_id_iff_isCofibration i).2 hi C (.const K c)
    (ContinuousMap.snd.comp g) (G.symm.comp (.refl (ContinuousMap.snd.comp g)))
  refine ⟨g₁.prodMk g₂, h', ?_, hh⟩
  exact ContinuousMap.ext fun a => Prod.ext (DFunLike.congr_fun hg₁ a) (DFunLike.congr_fun hg₂ a)

end Cofibration

section Box

/-- With the top face the open box is the whole boundary of the cube. -/
theorem mem_openBox_or_eq_one_iff {n : ℕ} (p : I × (Fin n → I)) :
    p ∈ openBox (Fin n) ∨ p.1 = 1 ↔ (Fin.cons p.1 p.2 : Fin (n + 1) → I) ∈ Cube.boundary _ := by
  refine Iff.trans or_right_comm (Iff.trans ?_ Fin.exists_fin_succ.symm)
  rfl

/-- Over a point the open box is the bottom point of the interval. -/
theorem openBox_empty : openBox Empty = {p | p.1 = 0} :=
  Set.ext fun _ => or_iff_left fun ⟨i, _⟩ => i.elim

/-- The centre of the top face is not in the open box. -/
theorem top_centre_notMem_openBox (N : Type*) :
    ((1, fun _ => ⟨1 / 2, by norm_num, by norm_num⟩) : I × (N → I)) ∉ openBox N := by
  rintro (h | ⟨i, h | h⟩)
  · exact one_ne_zero h
  · have := congrArg Subtype.val h
    norm_num at this
  · have := congrArg Subtype.val h
    norm_num at this

/-- The open box is a retract of the cube: project from a point above the centre of the top face. -/
theorem exists_retraction_openBox (N : Type*) [Fintype N] :
    ∃ r : C(I × (N → I), I × (N → I)), (∀ p, r p ∈ openBox N) ∧ ∀ p ∈ openBox N, r p = p := by
  let pr : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hpr : Continuous pr := continuous_projIcc
  let v (p : I × (N → I)) : N → ℝ := fun i => (p.2 i : ℝ) - 1 / 2
  let m (p : I × (N → I)) : ℝ := max ((2 - p.1) / 2) (2 * ‖v p‖)
  have hm (p) : 0 < m p := lt_max_of_lt_left (by linarith [p.1.2.2])
  have hv : Continuous v := by fun_prop
  have hmc : Continuous m :=
    (show Continuous fun p : I × (N → I) => (2 - (p.1 : ℝ)) / 2 by fun_prop).max
      (continuous_const.mul hv.norm)
  have hve (p i) : v p i = (p.2 i : ℝ) - 1 / 2 := rfl
  have hle (p) : ‖v p‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
    rw [Real.norm_eq_abs, abs_le, hve]
    constructor <;> linarith [(p.2 i).2.1, (p.2 i).2.2]
  refine ⟨⟨fun p => (pr (2 - (2 - p.1) / m p), fun i => pr (1 / 2 + v p i / m p)), ?_⟩, ?_, ?_⟩
  · have hd (f : I × (N → I) → ℝ) (hf : Continuous f) : Continuous fun p => f p / m p :=
      hf.div hmc fun p => (hm p).ne'
    exact (hpr.comp (continuous_const.sub (hd _ (by fun_prop)))).prodMk (continuous_pi fun i =>
      hpr.comp (continuous_const.add (hd _ ((continuous_apply i).comp hv))))
  · intro p
    obtain ⟨h, -⟩ | ⟨h, -⟩ := max_cases ((2 - (p.1 : ℝ)) / 2) (2 * ‖v p‖)
    · have h2 : (2 - (p.1 : ℝ)) / m p = 2 := by
        rw [div_eq_iff (hm p).ne', show m p = (2 - (p.1 : ℝ)) / 2 from h]
        ring
      exact Or.inl ((congrArg pr (by rw [h2, sub_self])).trans (Set.projIcc_left zero_le_one))
    · have hm' : m p = 2 * ‖v p‖ := h
      obtain ⟨i, hi⟩ : ∃ i, ‖v p‖ ≤ ‖v p i‖ := by
        by_contra! hlt
        exact lt_irrefl _ ((pi_norm_lt_iff (by linarith [hm p])).2 hlt)
      have hi' : ‖v p i‖ = ‖v p‖ := (norm_le_pi_norm _ _).antisymm hi
      rw [Real.norm_eq_abs] at hi'
      refine Or.inr ⟨i, ?_⟩
      obtain ⟨hs, -⟩ | ⟨hs, -⟩ := abs_cases (v p i)
      · have h2 : v p i / m p = 1 / 2 := by
          rw [div_eq_iff (hm p).ne']
          linarith
        exact Or.inr ((congrArg pr (by rw [h2]; norm_num)).trans (Set.projIcc_right zero_le_one))
      · have h2 : v p i / m p = -(1 / 2) := by
          rw [div_eq_iff (hm p).ne']
          linarith
        exact Or.inl ((congrArg pr (by rw [h2]; norm_num)).trans (Set.projIcc_left zero_le_one))
  · intro p hp
    have h1 : m p = 1 := by
      refine le_antisymm (max_le (by linarith [p.1.2.1]) (by linarith [hle p])) ?_
      obtain h | ⟨i, hi⟩ := hp
      · exact le_max_of_le_left (by rw [h]; norm_num)
      · have hi' : ‖v p i‖ = 1 / 2 := by
          rw [hve]
          obtain h | h := hi <;> rw [h] <;> norm_num
        exact le_max_of_le_right (by linarith [norm_le_pi_norm (v p) i])
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [h1, pr, v]
    · simp [h1, pr, v]

end Box

end Published2.RelativeLifting.Sanity
