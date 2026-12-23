import Canon.Skein.Diagram.Taut
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

namespace HolonomyOffSurface

/-- The point `1` of `ℂ \ {0}`.
See more: Thurston, Positive basis for surface skein algebras, §2 (holonomy), pdf p. 2.

Catalogue: qt-def-holonomy-2. -/
def basePt : {z : ℂ // z ≠ 0} := ⟨1, one_ne_zero⟩

/-- The loop `s ↦ exp (2πis)` once round `0` in `ℂ \ {0}`, based at `1`.
See more: Thurston, Positive basis for surface skein algebras, §2 (holonomy), pdf p. 2.

Catalogue: qt-def-holonomy-2. -/
noncomputable def unitLoop : Path basePt basePt where
  toFun s := ⟨Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)), Complex.exp_ne_zero _⟩
  continuous_toFun :=
    (show Continuous fun s : unitInterval ↦ Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) by
      fun_prop).subtype_mk _
  source' := Subtype.ext (by simp [basePt])
  target' := Subtype.ext (by simp [basePt, Complex.exp_two_pi_mul_I])

/-- The loop once round `0` is not null-homotopic in `ℂ \ {0}`: lifted through the covering
`exp : ℂ → ℂ \ {0}`, a null-homotopy would give the lift `s ↦ 2πis` of the loop equal ends.
See more: Thurston, Positive basis for surface skein algebras, §2 (holonomy), pdf p. 2.

Catalogue: qt-def-holonomy-2. -/
theorem not_homotopic_unitLoop_refl : ¬ unitLoop.Homotopic (Path.refl basePt) := by
  rintro ⟨F⟩
  let H : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) := ⟨fun p ↦ F p, F.continuous⟩
  let f : C(unitInterval, ℂ) := ⟨fun s ↦ 2 * Real.pi * Complex.I * (s : ℝ), by fun_prop⟩
  have H_0 : ∀ s, H (0, s) = ⟨_, (f s).exp_ne_zero⟩ := fun s ↦ by
    change F (0, s) = _
    rw [F.apply_zero]
    rfl
  set cov := Complex.isCoveringMap_exp
  set G := cov.liftHomotopy H f H_0
  have hG : ∀ p, Complex.exp (G p) = F p := fun p ↦
    congrArg Subtype.val (congr_fun (cov.liftHomotopy_lifts H f H_0) p)
  have hG0 : ∀ s, G (0, s) = f s := fun s ↦ cov.liftHomotopy_zero H f H_0 s
  have e0 : G (1, 0) = G (0, 0) := cov.const_of_comp (g := fun t ↦ G (t, 0)) (by fun_prop)
    (fun t t' ↦ Subtype.ext (by
      change Complex.exp (G (t, 0)) = Complex.exp (G (t', 0))
      rw [hG, hG, F.source, F.source])) 1 0
  have e1 : G (1, 1) = G (0, 1) := cov.const_of_comp (g := fun t ↦ G (t, 1)) (by fun_prop)
    (fun t t' ↦ Subtype.ext (by
      change Complex.exp (G (t, 1)) = Complex.exp (G (t', 1))
      rw [hG, hG, F.target, F.target])) 1 0
  have hc : G (1, 1) = G (1, 0) := cov.const_of_comp (g := fun s ↦ G (1, s)) (by fun_prop)
    (fun s s' ↦ Subtype.ext (by
      change Complex.exp (G (1, s)) = Complex.exp (G (1, s'))
      rw [hG, hG, F.apply_one, F.apply_one]
      rfl)) 1 0
  have h2 : f 1 = f 0 := by rw [← hG0, ← hG0, ← e0, ← e1, hc]
  simp [f] at h2

/-- The loop once round `0`, conjugated by the constant path, is not null-homotopic.
See more: Thurston, Positive basis for surface skein algebras, §2 (holonomy), pdf p. 2.

Catalogue: qt-def-holonomy-2. -/
theorem not_homotopic_conj_unitLoop_refl :
    ¬ ((Path.refl basePt).trans (unitLoop.trans (Path.refl basePt).symm)).Homotopic
      (Path.refl basePt) := fun h ↦
  not_homotopic_unitLoop_refl
    (((Path.Homotopic.trans_refl unitLoop).symm.trans (Path.Homotopic.refl_trans _).symm).trans h)

/-- The case `S \ P` given back: on the plane less the puncture `0` (`S = ℂ`, `P = {0}`), the
holonomy of the loop once round the puncture, with the trivial connecting path, is not trivial.
See more: Thurston, Positive basis for surface skein algebras, §2 (holonomy), pdf p. 2.
Catalogue: qt-def-holonomy-2. -/
theorem holonomy_unitLoop_ne_one : FundamentalGroup.holonomy (Path.refl basePt) unitLoop ≠ 1 :=
  fun h ↦ not_homotopic_conj_unitLoop_refl (Path.Homotopic.Quotient.eq.1 h)

/-- The path in the Sierpiński space `Prop` from `False` to `True`: `t ↦ (0 < t)`.
See more: Thurston, Positive basis for surface skein algebras, §2 (holonomy), pdf p. 2.

Catalogue: qt-def-holonomy-2. -/
def jump : Path False True where
  toFun t := 0 < (t : ℝ)
  continuous_toFun := continuous_Prop.2 (isOpen_lt continuous_const continuous_subtype_val)
  source' := by simp
  target' := by simp

/-- The connecting path in `(ℂ \ {0}) × Prop` from the basepoint `(1, False)` to `(1, True)`:
it stays at `1` and passes from `False` to `True`.
See more: Thurston, Positive basis for surface skein algebras, §2 (holonomy), pdf p. 2.

Catalogue: qt-def-holonomy-2. -/
noncomputable def connect : Path (basePt, False) (basePt, True) := (Path.refl basePt).prod jump

/-- The loop in `(ℂ \ {0}) × Prop` at `(1, True)`: once round `0` at the level `True`.
See more: Thurston, Positive basis for surface skein algebras, §2 (holonomy), pdf p. 2.

Catalogue: qt-def-holonomy-2. -/
noncomputable def loop : Path (basePt, True) (basePt, True) := unitLoop.prod (Path.refl True)

/-- Fact (1) of the witness: the declaration at the named instance. The holonomy in
`π₁((ℂ \ {0}) × Prop, (1, False))` of `loop`, joined to the basepoint by `connect`, is not
trivial: its image under the first projection is the class of the loop once round `0`.
See more: Thurston, Positive basis for surface skein algebras, §2 (holonomy), pdf p. 2.
Catalogue: qt-def-holonomy-2. -/
theorem holonomy_loop_ne_one : FundamentalGroup.holonomy connect loop ≠ 1 := by
  intro h
  obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1 h
  have hm := Path.Homotopic.Quotient.eq.1 (Path.Homotopic.Quotient.eq.2
    ⟨F.map (ContinuousMap.fst : C({z : ℂ // z ≠ 0} × Prop, {z : ℂ // z ≠ 0}))⟩)
  have eδ : connect.map (ContinuousMap.fst :
      C({z : ℂ // z ≠ 0} × Prop, {z : ℂ // z ≠ 0})).continuous = Path.refl basePt :=
    Path.ext (funext fun _ ↦ rfl)
  have eL : loop.map (ContinuousMap.fst :
      C({z : ℂ // z ≠ 0} × Prop, {z : ℂ // z ≠ 0})).continuous = unitLoop :=
    Path.ext (funext fun _ ↦ rfl)
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, eδ, eL] at hm
  exact not_homotopic_conj_unitLoop_refl hm

/-- The space `(ℂ \ {0}) × Prop` is not `T₁`: `(1, True)` specializes to `(1, False)`, since the
one neighbourhood of `False` in the Sierpiński space is the whole space.
See more: Thurston, Positive basis for surface skein algebras, §2 (holonomy), pdf p. 2.

Catalogue: qt-def-holonomy-2. -/
theorem not_t1Space : ¬ T1Space ({z : ℂ // z ≠ 0} × Prop) := by
  intro _
  have hs : (basePt, True) ⤳ (basePt, False) :=
    specializes_rfl.prod (show True ⤳ False by
      rw [specializes_iff_nhds, nhds_false]
      exact le_top)
  exact cast (congrArg Prod.snd hs.eq) trivial

/-- Fact (2) of the witness: the print's assumption fails at the instance. For no space `S`
charted on a model with corners over a real plane `E`, and no finite set `P` of marks, is
`(ℂ \ {0}) × Prop` homeomorphic to the punctured surface `S \ P`: every such `S \ P` is `T₁`.
See more: Thurston, Positive basis for surface skein algebras, §2 (holonomy; Definition 2.1, a
marked surface as the space `S \ M`), pdf p. 2.
Catalogue: qt-def-holonomy-2. -/
theorem isEmpty_homeomorph_punctured {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (S : Type*) [TopologicalSpace S] [ChartedSpace H S] (P : Finset S) :
    IsEmpty (({z : ℂ // z ≠ 0} × Prop) ≃ₜ {z : S // z ∉ P}) := by
  refine ⟨fun e ↦ not_t1Space ?_⟩
  have : T1Space S := I.t1Space S
  exact e.isEmbedding.t1Space

end HolonomyOffSurface
