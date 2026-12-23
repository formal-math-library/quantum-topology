import Canon.Topology.Homotopy.Quasifibration
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

open Topology Topology.Homotopy unitInterval

noncomputable section

namespace QuasifibrationSanity

section RelZerothHomotopy

variable {X : Type*} [TopologicalSpace X]

/-- If `A` is path-connected, then `π₀(X) → π₀(X, A, x₀)` is a bijection, i.e.
`π₀(X, A, x₀) = π₀(X, x₀)`.
Catalogue: ht-def-relative-0-x-a-x0. -/
theorem relZerothHomotopy_mk_bijective_of_isPathConnected {A : Set X} (hA : IsPathConnected A) :
    Function.Bijective (RelZerothHomotopy.mk : ZerothHomotopy X → RelZerothHomotopy X A) := by
  refine ⟨fun c d h ↦ ?_, fun q ↦ ?_⟩
  · rcases Quotient.exact h with h | ⟨⟨a, ha, rfl⟩, ⟨a', ha', rfl⟩⟩
    · exact h
    · obtain ⟨γ⟩ := (hA.joinedIn a ha a' ha').joined
      exact ZerothHomotopy.sound γ
  · obtain ⟨c, rfl⟩ := Quotient.mk_surjective q
    exact ⟨c, rfl⟩

/-- Degenerate case `A = X`: every path component meets `A`, so `π₀(X, X, x₀)` is a point.
Catalogue: ht-def-relative-0-x-a-x0. -/
theorem relZerothHomotopy_univ_subsingleton : Subsingleton (RelZerothHomotopy X Set.univ) := by
  refine ⟨fun q q' ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Quotient.mk_surjective q
  obtain ⟨d, rfl⟩ := Quotient.mk_surjective q'
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective d
  exact Quotient.sound (Or.inr ⟨⟨x, trivial, rfl⟩, ⟨y, trivial, rfl⟩⟩)

/-- Degenerate case `A = ∅`: no component is collapsed, `π₀(X) → π₀(X, ∅)` is injective.
Catalogue: ht-def-relative-0-x-a-x0. -/
theorem relZerothHomotopy_empty_mk_injective :
    Function.Injective (RelZerothHomotopy.mk : ZerothHomotopy X → RelZerothHomotopy X ∅) := by
  intro c d h
  rcases Quotient.exact h with h | ⟨⟨a, ha, -⟩, -⟩
  · exact h
  · simp at ha

/-- Non-instance: in the discrete space `{false, true}` with `A = {true}`, the component
`{false}` misses `A` and is not the basepoint of `π₀(Bool, {true}, true)`.
Catalogue: ht-def-relative-0-x-a-x0. -/
theorem relZerothHomotopy_bool_false_ne_basepoint :
    (RelZerothHomotopy.mk (ZerothHomotopy.mk false) : RelZerothHomotopy Bool {true}) ≠
      RelZerothHomotopy.basepoint (Set.mem_singleton true) := by
  have hj : ∀ a b : Bool, Joined a b → a = b := fun a b h ↦ by
    obtain ⟨γ⟩ := h
    simpa using PreconnectedSpace.constant (f := γ) inferInstance γ.continuous (x := 0) (y := 1)
  intro h
  rcases Quotient.exact h with h | ⟨⟨a, ha, h'⟩, -⟩
  · exact Bool.false_ne_true (hj _ _ (Quotient.exact h))
  · rw [Set.mem_singleton_iff] at ha
    subst ha
    exact Bool.false_ne_true (hj _ _ (Quotient.exact h')).symm

end RelZerothHomotopy

section Quasifibration

variable {E : Type*} {B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- Agreement: over a path-connected base, Hatcher's quasifibrations are exactly May's
quasi-fibrations (`ContinuousMap.IsQuasiFibration`); Hatcher's relative-`π₀` clause is May's
`π₀`-exactness clause.
Catalogue: ht-def-quasifibration. -/
theorem isQuasifibrationOverPathConnected_iff (p : C(E, B)) :
    p.IsQuasifibrationOverPathConnected ↔ PathConnectedSpace B ∧ p.IsQuasiFibration := by
  constructor
  · rintro ⟨hB, hs, h0, hn⟩
    refine ⟨hB, hs, fun e b _ ↦ ?_, hn⟩
    obtain ⟨e₀, rfl⟩ := hs b
    have key : (RelZerothHomotopy.mk (ZerothHomotopy.mk e) : RelZerothHomotopy E (p ⁻¹' {p e₀})) =
        RelZerothHomotopy.mk (ZerothHomotopy.mk e₀) := by
      refine (h0 e₀).1 ?_
      rw [RelZerothHomotopy.map_mk, RelZerothHomotopy.map_mk]
      exact congrArg RelZerothHomotopy.mk (Subsingleton.elim _ _)
    rcases Quotient.exact key with h | ⟨⟨a, ha, ha'⟩, -⟩
    · exact ⟨e₀, rfl, Quotient.exact h⟩
    · exact ⟨a, ha, Joined.symm (Quotient.exact ha')⟩
  · rintro ⟨hB, hs, h0, hn⟩
    refine ⟨hB, hs, fun e₀ ↦ ⟨?_, fun q ↦ ?_⟩, hn⟩
    · have hall : ∀ q : RelZerothHomotopy E (p ⁻¹' {p e₀}),
          q = RelZerothHomotopy.mk (ZerothHomotopy.mk e₀) := by
        intro q
        obtain ⟨c, rfl⟩ := Quotient.mk_surjective q
        obtain ⟨e, rfl⟩ := ZerothHomotopy.mk_surjective c
        obtain ⟨e', he', hj⟩ := h0 e (p e₀) (PathConnectedSpace.joined _ _)
        exact Quotient.sound
          (Or.inr ⟨⟨e', he', (ZerothHomotopy.sound hj.somePath).symm⟩, ⟨e₀, rfl, rfl⟩⟩)
      exact fun q q' _ ↦ (hall q).trans (hall q').symm
    · obtain ⟨c, rfl⟩ := Quotient.mk_surjective q
      refine ⟨RelZerothHomotopy.mk (ZerothHomotopy.mk e₀), ?_⟩
      rw [RelZerothHomotopy.map_mk]
      exact congrArg (Quotient.mk _) (Subsingleton.elim _ _)

/-- The projection `B × F → B` of a trivial bundle over a path-connected base, here with a
non-empty discrete fibre `F`, is a quasifibration. With two or more fibre points `B × F` has
several path components, all meeting every fibre: relative `π₀` must collapse them.
Catalogue: ht-def-quasifibration. -/
theorem isQuasifibrationOverPathConnected_fst {F : Type*} [TopologicalSpace F]
    [DiscreteTopology F] [Nonempty F] [PathConnectedSpace B] :
    (ContinuousMap.fst : C(B × F, B)).IsQuasifibrationOverPathConnected := by
  have hJ : ∀ {n : ℕ} {y : Fin (n + 1) → I}, y ∈ Cube.jBoundary n → y ∈ Cube.boundary _ := by
    rintro n y (h | ⟨i, -, h⟩)
    exacts [⟨0, Or.inr h⟩, ⟨i, h⟩]
  refine ⟨inferInstance, fun b ↦ ⟨(b, Classical.arbitrary F), rfl⟩,
    fun e₀ ↦ ⟨?_, fun q ↦ ?_⟩, fun e₀ n ↦ ⟨fun γ ↦ ?_, fun f g hfg ↦ ?_⟩⟩
  · have hall : ∀ q : RelZerothHomotopy (B × F) (ContinuousMap.fst ⁻¹' {ContinuousMap.fst e₀}),
        q = RelZerothHomotopy.mk (ZerothHomotopy.mk e₀) := by
      intro q
      obtain ⟨c, rfl⟩ := Quotient.mk_surjective q
      obtain ⟨⟨b, x⟩, rfl⟩ := ZerothHomotopy.mk_surjective c
      obtain ⟨γ⟩ := (PathConnectedSpace.joined b e₀.1).map (f := fun b' ↦ (b', x)) (by fun_prop)
      exact Quotient.sound
        (Or.inr ⟨⟨(e₀.1, x), rfl, (ZerothHomotopy.sound γ).symm⟩, ⟨e₀, rfl, rfl⟩⟩)
    exact fun q q' _ ↦ (hall q).trans (hall q').symm
  · obtain ⟨c, rfl⟩ := Quotient.mk_surjective q
    refine ⟨RelZerothHomotopy.mk (ZerothHomotopy.mk e₀), ?_⟩
    rw [RelZerothHomotopy.map_mk]
    exact congrArg (Quotient.mk _) (Subsingleton.elim _ _)
  · refine ⟨⟨(γ : C(Fin (n + 1) → I, B)).prodMk (ContinuousMap.const _ e₀.2),
      fun y hy ↦ γ.2 y hy, fun y hy ↦ Prod.ext (γ.2 y (hJ hy)) rfl⟩, ?_⟩
    have h : RelGenLoop.map ContinuousMap.fst
        ⟨(γ : C(Fin (n + 1) → I, B)).prodMk (ContinuousMap.const _ e₀.2),
          fun y hy ↦ γ.2 y hy, fun y hy ↦ Prod.ext (γ.2 y (hJ hy)) rfl⟩ = γ :=
      GenLoop.ext _ _ fun _ ↦ rfl
    exact h ▸ GenLoop.Homotopic.refl γ
  · obtain ⟨H⟩ := hfg
    have h2 : ∀ (k : RelGenLoop n (B × F) (ContinuousMap.fst ⁻¹' {ContinuousMap.fst e₀}) e₀)
        (y : Fin (n + 1) → I), (k.1 y).2 = e₀.2 := fun k y ↦ by
      have hy1 : (fun _ ↦ (1 : I)) ∈ Cube.jBoundary n := Or.inl rfl
      exact (PreconnectedSpace.constant (f := fun z ↦ (k.1 z).2) inferInstance
        (continuous_snd.comp k.1.continuous) (x := y) (y := fun _ ↦ 1)).trans
        (congrArg Prod.snd (Set.mem_singleton_iff.mp (k.2.2 hy1)))
    have hb : ∀ (t : I) (y : Fin (n + 1) → I), y ∈ Cube.boundary (Fin (n + 1)) →
        H (t, y) = e₀.1 := fun t y hy ↦
      (H.eq_fst t hy).trans (f.2.1 hy)
    exact ⟨{
      toFun := fun z ↦ (H z, e₀.2),
      continuous_toFun := (map_continuous H).prodMk continuous_const,
      map_zero_left := fun y ↦ Prod.ext (H.apply_zero y) (h2 f y).symm,
      map_one_left := fun y ↦ Prod.ext (H.apply_one y) (h2 g y).symm,
      prop' := fun t ↦ ⟨fun y hy ↦ hb t y hy, fun y hy ↦ Prod.ext (hb t y (hJ hy)) rfl⟩ }⟩

/-- Degenerate cases: over the empty base (not path-connected) the identity of `∅` is not a
quasifibration, and the map `∅ → pt` (not onto) is not one, although every clause quantified over
points of the total space holds vacuously for both.
Catalogue: ht-def-quasifibration. -/
theorem not_isQuasifibrationOverPathConnected_empty :
    ¬ (ContinuousMap.id Empty).IsQuasifibrationOverPathConnected ∧
      ¬ (ContinuousMap.const Empty ()).IsQuasifibrationOverPathConnected :=
  ⟨fun h ↦ h.1.nonempty.elim fun e ↦ e.elim, fun h ↦ (h.2.1 ()).elim fun e _ ↦ e.elim⟩

/-- The fold `ℝ → [0, 1]`, `x ↦ min |x| 1`. -/
def fold : C(ℝ, I) :=
  ⟨fun x ↦ Set.projIcc 0 1 zero_le_one |x|, continuous_projIcc.comp continuous_abs⟩

/-- The path `s ↦ 2s - 1` from `-1` to `1`, as a `1`-cube. -/
def cubeId : C(Fin 1 → I, ℝ) :=
  ⟨fun y ↦ 2 * (y 0 : ℝ) - 1,
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0))).sub continuous_const⟩

/-- The path `s ↦ |2s - 1|` from `1` to `1`, as a `1`-cube. -/
def cubeAbs : C(Fin 1 → I, ℝ) :=
  ⟨fun y ↦ |2 * (y 0 : ℝ) - 1|, continuous_abs.comp cubeId.continuous⟩

/-- Non-instance: the fold `ℝ → [0, 1]` is not a quasifibration. The paths `s ↦ 2s - 1` and
`s ↦ |2s - 1|` in `(ℝ, fold⁻¹(1), 1)` have the same image under the fold, but start in the two
different components `(-∞, -1]` and `[1, ∞)` of the fibre `fold⁻¹(1)`, so they are not homotopic
as maps of triples: `p_*` is not injective on `π₁(ℝ, fold⁻¹(1), 1)`.
Catalogue: ht-def-quasifibration. -/
theorem not_isQuasifibrationOverPathConnected_fold : ¬ fold.IsQuasifibrationOverPathConnected := by
  rintro ⟨-, -, -, hn⟩
  have key : ∀ x : ℝ, fold x = 1 ↔ 1 ≤ |x| := fun x ↦ by
    rw [Subtype.ext_iff]
    change max 0 (min 1 |x|) = 1 ↔ _
    rw [max_eq_right (le_min zero_le_one (abs_nonneg x)), min_eq_left_iff]
  have h1 : fold 1 = 1 := (key 1).2 (by norm_num)
  have hmem : ∀ z : ℝ, 1 ≤ |z| → z ∈ fold ⁻¹' {fold 1} := fun z hz ↦ by
    change fold z = fold 1
    rw [(key z).2 hz, h1]
  have hbd : ∀ y : Fin 1 → I, y ∈ Cube.boundary (Fin 1) → y 0 = 0 ∨ y 0 = 1 := by
    rintro y ⟨i, hi⟩
    rwa [Subsingleton.elim i 0] at hi
  have hjb : ∀ y : Fin 1 → I, y ∈ Cube.jBoundary 0 → y 0 = 1 := by
    rintro y (h | ⟨i, hi, -⟩)
    exacts [h, absurd (Subsingleton.elim (α := Fin 1) i 0) hi]
  have hf : cubeId ∈ RelGenLoop 0 ℝ (fold ⁻¹' {fold 1}) 1 := by
    refine ⟨fun y hy ↦ hmem _ ?_, fun y hy ↦ ?_⟩
    · rcases hbd y hy with h | h <;> norm_num [cubeId, h]
    · norm_num [cubeId, hjb y hy]
  have hg : cubeAbs ∈ RelGenLoop 0 ℝ (fold ⁻¹' {fold 1}) 1 := by
    refine ⟨fun y hy ↦ hmem _ ?_, fun y hy ↦ ?_⟩
    · rcases hbd y hy with h | h <;> norm_num [cubeAbs, cubeId, h]
    · norm_num [cubeAbs, cubeId, hjb y hy]
  have heq : RelGenLoop.map fold ⟨cubeId, hf⟩ = RelGenLoop.map fold ⟨cubeAbs, hg⟩ :=
    GenLoop.ext _ _ fun y ↦ by
      change Set.projIcc 0 1 zero_le_one |cubeId y| = Set.projIcc 0 1 zero_le_one |(|cubeId y|)|
      rw [abs_abs]
  obtain ⟨H⟩ := (hn 1 0).2 ⟨cubeId, hf⟩ ⟨cubeAbs, hg⟩ (heq ▸ GenLoop.Homotopic.refl _)
  have hc : Continuous fun t : I ↦ H (t, fun _ ↦ 0) :=
    (map_continuous H).comp (continuous_id.prodMk continuous_const)
  have h0 : (0 : ℝ) ∈ Set.Icc (H (0, fun _ ↦ 0)) (H (1, fun _ ↦ 0)) := by
    rw [H.apply_zero, H.apply_one]
    norm_num [cubeAbs, cubeId]
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hc h0
  have ht' : H (t, fun _ ↦ 0) = 0 := ht
  have hy0 : (fun _ ↦ (0 : I)) ∈ Cube.boundary (Fin (0 + 1)) := ⟨0, Or.inl rfl⟩
  have hfib : fold (H (t, fun _ ↦ 0)) = fold 1 := (H.prop' t).1 hy0
  have := (key _).1 (hfib.trans h1)
  rw [ht', abs_zero] at this
  norm_num at this

end Quasifibration

end QuasifibrationSanity
