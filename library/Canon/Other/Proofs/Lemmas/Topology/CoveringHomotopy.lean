import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Lifting

/-!
# The higher homotopy groups of a covering space

A covering map leaves the triviality of the homotopy groups in dimensions at least two unchanged,
and the homotopy groups of a real topological vector space are trivial.
-/

noncomputable section

open Topology Set unitInterval
open scoped Topology.Homotopy

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- A loop of dimension at least two in the base of a covering lifts to one at any point over the
base point. -/
theorem IsCoveringMap.exists_genLoop_lift (cov : IsCoveringMap p) {n : ℕ} (hn : 2 ≤ n) (e : E)
    (a : Ω^ (Fin n) X (p e)) : ∃ b : Ω^ (Fin n) E e, ∀ y, p (b y) = a y := by
  let proj : C(Fin n → ℝ, Fin n → I) :=
    ⟨fun v i => projIcc 0 1 zero_le_one (v i), by fun_prop⟩
  let ι : C(Fin n → I, Fin n → ℝ) := ⟨fun y i => (y i : ℝ), by fun_prop⟩
  have hι : ∀ y, proj (ι y) = y := fun y => by
    funext i
    exact projIcc_val zero_le_one _
  let y₀ : Fin n → I := fun _ => 0
  have hy₀ : y₀ ∈ Cube.boundary (Fin n) := ⟨⟨0, by omega⟩, Or.inl rfl⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    ((a : C(Fin n → I, X)).comp proj) (ι y₀) e (by
      simp only [ContinuousMap.comp_apply, hι]
      exact (a.2 y₀ hy₀).symm)
  let G : C(Fin n → I, E) := F.comp ι
  have hG : ∀ y, p (G y) = a y := fun y => by
    have := congrFun hF (ι y)
    simp only [Function.comp_apply, ContinuousMap.comp_apply, hι] at this
    exact this
  -- a continuous lift of a constant is constant
  have hconst : ∀ c : C(I, Fin n → I), (∀ t, c t ∈ Cube.boundary (Fin n)) →
      G (c 0) = G (c 1) := fun c hc =>
    cov.const_of_comp (G.comp c).continuous (fun t t' => by
      simp only [ContinuousMap.comp_apply, hG]
      exact (a.2 _ (hc t)).trans (a.2 _ (hc t')).symm) 0 1
  let line (y z : Fin n → I) : C(I, Fin n → I) :=
    ⟨fun t i => projIcc 0 1 zero_le_one ((1 - (t : ℝ)) * y i + t * z i), by fun_prop⟩
  have hline0 : ∀ y z, line y z 0 = y := fun y z => by
    funext i
    simp [line, projIcc_val]
  have hline1 : ∀ y z, line y z 1 = z := fun y z => by
    funext i
    simp [line, projIcc_val]
  have hline : ∀ y z i, y i = z i → ∀ t, line y z t i = y i := fun y z i h t => by
    simp only [line, ContinuousMap.coe_mk, h]
    rw [show (1 - (t : ℝ)) * (z i : ℝ) + t * z i = z i by ring, projIcc_val]
  refine ⟨⟨G, ?_⟩, hG⟩
  rintro y ⟨i, hi⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne i
  let z := Function.update y j 0
  have s1 := hconst (line y z) fun t =>
    ⟨i, by rw [hline y z i (by simp [z, hj.symm]) t]; exact hi⟩
  have s2 := hconst (line z y₀) fun t =>
    ⟨j, Or.inl (by rw [hline z y₀ j (by simp [z, y₀]) t]; simp [z])⟩
  rw [hline0, hline1] at s1 s2
  rw [s1, s2]
  exact hF0

/-- If the total space of a covering has trivial homotopy group in a dimension at least two at
a point, so has the base at its image. -/
theorem IsCoveringMap.subsingleton_homotopyGroup (cov : IsCoveringMap p) {n : ℕ} (hn : 2 ≤ n)
    (e : E) [Subsingleton (π_ n E e)] : Subsingleton (π_ n X (p e)) := by
  suffices h : ∀ a : Ω^ (Fin n) X (p e), GenLoop.Homotopic a GenLoop.const from
    ⟨fun a b => Quotient.inductionOn₂ a b fun a b => Quotient.sound ((h a).trans (h b).symm)⟩
  intro a
  obtain ⟨b, hb⟩ := cov.exists_genLoop_lift hn e a
  obtain ⟨H⟩ : GenLoop.Homotopic b GenLoop.const :=
    Quotient.exact (Subsingleton.elim (α := π_ n E e) _ _)
  have h1 : ((⟨p, cov.continuous⟩ : C(E, X)).comp b.1) = a.1 := ContinuousMap.ext hb
  have h2 : ((⟨p, cov.continuous⟩ : C(E, X)).comp b.1).HomotopicRel
      ((⟨p, cov.continuous⟩ : C(E, X)).comp (GenLoop.const : Ω^ (Fin n) E e).1)
      (Cube.boundary (Fin n)) := ⟨H.compContinuousMap _⟩
  rw [h1] at h2
  exact h2

/-- If the base of a covering has trivial homotopy group in a dimension at least one, so has
the total space. -/
theorem IsCoveringMap.subsingleton_homotopyGroup_total (cov : IsCoveringMap p) {n : ℕ}
    (hn : 1 ≤ n) (e : E) [Subsingleton (π_ n X (p e))] : Subsingleton (π_ n E e) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun a b => Quotient.sound ?_⟩
  have hy₀ : (fun _ => 0 : Fin n → I) ∈ Cube.boundary (Fin n) := ⟨⟨0, by omega⟩, Or.inl rfl⟩
  let a' : Ω^ (Fin n) X (p e) :=
    ⟨(⟨p, cov.continuous⟩ : C(E, X)).comp a.1, fun y hy => congrArg p (a.2 y hy)⟩
  let b' : Ω^ (Fin n) X (p e) :=
    ⟨(⟨p, cov.continuous⟩ : C(E, X)).comp b.1, fun y hy => congrArg p (b.2 y hy)⟩
  exact (cov.homotopicRel_iff_comp ⟨_, hy₀, (a.2 _ hy₀).trans (b.2 _ hy₀).symm⟩).2
    (Quotient.exact (Subsingleton.elim (α := π_ n X (p e)) ⟦a'⟧ ⟦b'⟧))

/-- The homotopy groups of a real topological vector space are trivial. -/
theorem subsingleton_homotopyGroup_of_module {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] {N : Type*} (v : V) :
    Subsingleton (HomotopyGroup N V v) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun a b => Quotient.sound ?_⟩
  refine ⟨{ toFun := fun z => (1 - (z.1 : ℝ)) • a z.2 + (z.1 : ℝ) • b z.2
            continuous_toFun := by fun_prop
            map_zero_left := fun z => by simp
            map_one_left := fun z => by simp
            prop' := fun t z hz => ?_ }⟩
  show (1 - (t : ℝ)) • a z + (t : ℝ) • b z = a z
  rw [GenLoop.boundary a z hz, GenLoop.boundary b z hz, ← add_smul, sub_add_cancel, one_smul]
