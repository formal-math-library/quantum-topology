import Canon.Skein.Surface.EulerIncompressible

noncomputable section

open Set unitInterval Real LinearMap.BilinForm

namespace EulerIncompressibleSanity

/-- The segment `[0, 1] ⊂ ℂ`, an edge from `0` to `1`. -/
def segment : C(I, ℂ) := ⟨fun t => ((t : ℝ) : ℂ), by fun_prop⟩

/-- A second arc from `0` to `1`, `t ↦ t + i t (1 - t)`. -/
def bow : C(I, ℂ) := ⟨fun t => ((t : ℝ) : ℂ) + Complex.I * (((t : ℝ) : ℂ) * (1 - ((t : ℝ) : ℂ))),
  by fun_prop⟩

/-- The unit circle as a loop edge at `-1`, `t ↦ e^{i(2πt - π)}`. -/
def circleLoop : C(I, ℂ) := ⟨fun t => (Circle.exp (2 * π * t - π) : ℂ), by fun_prop⟩

/-- The loop `circleLoop` closes up. -/
theorem circleLoop_one : circleLoop 1 = circleLoop 0 := by
  change (Circle.exp (2 * π * ((1 : I) : ℝ) - π) : ℂ) = Circle.exp (2 * π * ((0 : I) : ℝ) - π)
  rw [Set.Icc.coe_one, Set.Icc.coe_zero,
    show 2 * π * 1 - π = 2 * π * 0 - π + 2 * π by ring, Circle.exp_add_two_pi]

/-- The loop `circleLoop` runs over the whole unit circle. -/
theorem range_circleLoop : range circleLoop = Metric.sphere 0 1 := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨t, rfl⟩
    exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  · obtain ⟨θ, hθ, hθz⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ (⟨z, hz⟩ : Circle))
    refine ⟨⟨(θ + π) / (2 * π), div_nonneg (by linarith [hθ.1]) (by positivity),
      (div_le_one (by positivity)).2 (by linarith [hθ.2])⟩, ?_⟩
    change (Circle.exp (2 * π * ((θ + π) / (2 * π)) - π) : ℂ) = z
    rw [show 2 * π * ((θ + π) / (2 * π)) - π = θ by field_simp; ring, hθz]

/-- Two arcs from `0` to `1`, the second run backwards, form an Eulerian cycle. -/
theorem isEulerianCycle_segment_bow :
    IsEulerianCycle (fun b : Bool => bif b then bow else segment)
      [(false, false), (true, true)] := by
  refine ⟨List.cons_ne_nil _ _, by decide, ?_⟩
  change List.IsChain _ [(false, false), (true, true), (false, false)]
  simp only [bow, segment, List.isChain_cons_cons, cond_false, ContinuousMap.coe_mk, Icc.coe_one,
    Complex.ofReal_one, cond_true, sub_self, mul_zero, add_zero, Icc.coe_zero, Complex.ofReal_zero,
    sub_zero, mul_one, List.IsChain.singleton, and_self]

/-- Running an edge out and back is a closed walk but not an Eulerian cycle. -/
theorem not_isEulerianCycle_backtrack :
    ¬IsEulerianCycle (fun _ : Unit => segment) [((), false), ((), true)] :=
  fun h => absurd h.2.1 (by decide)

/-- A single arc with distinct ends is not a cycle. -/
theorem not_isEulerianCycle_segment : ¬IsEulerianCycle (fun _ : Unit => segment) [((), false)] :=
  fun h => by
    have h3 := List.isChain_pair.1 (show List.IsChain _ [((), false), ((), false)] from h.2.2)
    simp only [segment, cond_false, ContinuousMap.coe_mk, Icc.coe_one, Complex.ofReal_one,
      Icc.coe_zero, Complex.ofReal_zero, one_ne_zero] at h3

/-- The empty word is not a cycle. -/
theorem not_isEulerianCycle_nil {X E : Type*} [TopologicalSpace X] (edge : E → C(I, X)) :
    ¬IsEulerianCycle edge [] :=
  fun h => h.1 rfl

/-- A single loop edge bounding a disc (the unit circle in `ℂ`) is not
Euler-incompressible. -/
theorem not_isEulerIncompressible_circleLoop :
    ¬IsEulerIncompressible (fun _ : Unit => circleLoop) := by
  have key : ∀ (h : IsEulerianCycle (fun _ : Unit => circleLoop) [((), false)]) (w : Circle),
      h.toLoop w = ((Circle.exp (-π) * w : Circle) : ℂ) := by
    intro h w
    have h1 : h.toLoop w = AddCircle.liftIco (1 : ℝ) 0
        (fun s => circleLoop (Set.projIcc 0 1 zero_le_one s))
        ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm w) := rfl
    rw [h1]
    obtain ⟨x, rfl⟩ : ∃ x, AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) x = w :=
      ⟨_, Homeomorph.apply_symm_apply _ w⟩
    rw [Homeomorph.symm_apply_apply]
    obtain ⟨y, rfl⟩ : ∃ y : Ico (0 : ℝ) (0 + 1), ((y : ℝ) : AddCircle (1 : ℝ)) = x :=
      ⟨_, (AddCircle.equivIco 1 0).symm_apply_apply x⟩
    have hy0 : (y : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨y.2.1, by linarith [y.2.2]⟩
    rw [AddCircle.liftIco_coe_apply y.2, Set.projIcc_of_mem _ hy0,
      AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    change (Circle.exp (2 * π * (y : ℝ) - π) : ℂ) = _
    rw [sub_eq_neg_add, Circle.exp_add, div_one]
  have hc : IsEulerianCycle (fun _ : Unit => circleLoop) [((), false)] :=
    ⟨List.cons_ne_nil _ _, by decide, List.isChain_pair.2 circleLoop_one⟩
  refine fun h => h [((), false)] hc ⟨⟨Subtype.val, continuous_subtype_val⟩,
    Subtype.val_injective.injOn, ?_, Homeomorph.mulLeft (Circle.exp π), fun θ => ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    have hzw' : (w : ℂ) = z := hzw
    simp only [Set.mem_ofPred_eq] at hz hw
    rw [hzw'] at hw
    linarith
  · rw [key]
    simp only [Homeomorph.coe_mulLeft, ContinuousMap.coe_mk, ← mul_assoc, ← Circle.exp_add,
      neg_add_cancel, Circle.exp_zero, one_mul]

/-- The empty graph is Euler-incompressible. -/
theorem isEulerIncompressible_of_isEmpty {X E : Type*} [TopologicalSpace X] [IsEmpty E]
    (edge : E → C(I, X)) : IsEulerIncompressible edge := by
  rintro (_ | ⟨a, c⟩) h
  · exact absurd rfl h.1
  · exact isEmptyElim a.1

/-- A single arc with distinct ends has no Eulerian cycle, so is Euler-incompressible. -/
theorem isEulerIncompressible_segment : IsEulerIncompressible (fun _ : Unit => segment) := by
  rintro (_ | ⟨⟨u, b⟩, _ | ⟨⟨u', b'⟩, c⟩⟩) h
  · exact absurd rfl h.1
  · have h3 := List.isChain_pair.1 (show List.IsChain _ [(u, b), (u, b)] from h.2.2)
    cases b
    · simp only [segment, cond_false, ContinuousMap.coe_mk, Icc.coe_one, Complex.ofReal_one,
        Icc.coe_zero, Complex.ofReal_zero, one_ne_zero] at h3
    · simp only [segment, cond_true, ContinuousMap.coe_mk, Icc.coe_zero, Complex.ofReal_zero,
        Icc.coe_one, Complex.ofReal_one, zero_ne_one] at h3
  · exact absurd h.2.1 (by
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, and_true,
        Prod.exists, Bool.exists_bool, true_or, not_true_eq_false, not_exists, not_or, false_and,
        not_false_eq_true])

/-- The coordinates of the monomial `Z_a` in the preferred base are `δ_a`. -/
theorem basis_repr_monomial {R E : Type*} [CommRing R] [AddCommGroup E] (ω : Rˣ)
    (B : LinearMap.BilinForm ℤ E) (a : E) :
    (QuantumTorus.basis ω B).repr (QuantumTorus.monomial R ω B a) = Finsupp.single a 1 := by
  have h : QuantumTorus.basis ω B a = QuantumTorus.monomial R ω B a := by
    simp only [QuantumTorus.basis, Module.Basis.mk_apply]
  rw [← h, Module.Basis.repr_self]

/-- The coordinates of `Z_a Z_b = ω^{(a,b)} Z_{a+b}` are `ω^{(a,b)} δ_{a+b}`. -/
theorem basis_repr_monomial_mul_monomial {R E : Type*} [CommRing R] [AddCommGroup E] (ω : Rˣ)
    (B : LinearMap.BilinForm ℤ E) (a b : E) :
    (QuantumTorus.basis ω B).repr (QuantumTorus.monomial R ω B a * QuantumTorus.monomial R ω B b) =
      ((ω ^ B a b : Rˣ) : R) • Finsupp.single (a + b) 1 := by
  have h : QuantumTorus.monomial R ω B a * QuantumTorus.monomial R ω B b =
      algebraMap R _ ((ω ^ B a b : Rˣ) : R) * QuantumTorus.monomial R ω B (a + b) := by
    simp only [QuantumTorus.monomial, ← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _)]
    exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)
  rw [h, ← Algebra.smul_def, map_smul, basis_repr_monomial]

variable {Δ : CombinatorialTriangulation} {R : Type*} [CommRing R] {ω : Rˣ} (e : Δ.Edge)

/-- The source's convention `m_e(0) = ∞`. -/
theorem minimalHeight_zero : Δ.minimalHeight R ω e 0 = ⊤ := by
  simp only [CombinatorialTriangulation.minimalHeight, map_zero, Finsupp.support_zero,
    Finset.inf_empty]

/-- The minimal height of a balanced monomial `Z^k` is `k(e)`. -/
theorem minimalHeight_balancedMonomial [Nontrivial R] (k : Δ.balancedMaps) :
    Δ.minimalHeight R ω e (Δ.balancedMonomial R ω k) = ((k : Δ.Edge → ℤ) e : WithTop ℤ) := by
  simp only [CombinatorialTriangulation.minimalHeight, CombinatorialTriangulation.balancedMonomial,
    basis_repr_monomial, ne_eq, one_ne_zero, not_false_eq_true, Finsupp.support_single,
    Finset.inf_singleton]

/-- The minimal height of `Z^k + Z^l`, `k ≠ l`, is the smaller of `k(e)` and `l(e)`. -/
theorem minimalHeight_add_balancedMonomial [Nontrivial R] {k l : Δ.balancedMaps} (hkl : k ≠ l) :
    Δ.minimalHeight R ω e (Δ.balancedMonomial R ω k + Δ.balancedMonomial R ω l) =
      min ((k : Δ.Edge → ℤ) e : WithTop ℤ) ((l : Δ.Edge → ℤ) e) := by
  classical
  simp only [CombinatorialTriangulation.minimalHeight, CombinatorialTriangulation.balancedMonomial,
    map_add, basis_repr_monomial]
  rw [Finsupp.support_add_eq (by
      simp only [ne_eq, one_ne_zero, not_false_eq_true, Finsupp.support_single,
        Finset.disjoint_singleton_left, Finset.mem_singleton, hkl]),
    Finsupp.support_single _ one_ne_zero,
    Finsupp.support_single _ one_ne_zero, Finset.inf_union, Finset.inf_singleton,
    Finset.inf_singleton]

/-- The closed walk of the unit circle, run once as a single loop edge, is `w ↦ e^{-iπ} w`. -/
theorem toLoop_circleLoop (h : IsEulerianCycle (fun _ : Unit => circleLoop) [((), false)])
    (w : Circle) : h.toLoop w = ((Circle.exp (-π) * w : Circle) : ℂ) := by
  have h1 : h.toLoop w = AddCircle.liftIco (1 : ℝ) 0
      (fun s => circleLoop (Set.projIcc 0 1 zero_le_one s))
      ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm w) := rfl
  rw [h1]
  obtain ⟨x, rfl⟩ : ∃ x, AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) x = w :=
    ⟨_, Homeomorph.apply_symm_apply _ w⟩
  rw [Homeomorph.symm_apply_apply]
  obtain ⟨y, rfl⟩ : ∃ y : Ico (0 : ℝ) (0 + 1), ((y : ℝ) : AddCircle (1 : ℝ)) = x :=
    ⟨_, (AddCircle.equivIco 1 0).symm_apply_apply x⟩
  have hy0 : (y : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨y.2.1, by linarith [y.2.2]⟩
  rw [AddCircle.liftIco_coe_apply y.2, Set.projIcc_of_mem _ hy0,
    AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  change (Circle.exp (2 * π * (y : ℝ) - π) : ℂ) = _
  rw [sub_eq_neg_add, Circle.exp_add, div_one]

/-- The unit circle, run once as a loop edge, bounds the unit disc: the inclusion of the closed
disc, with its boundary matched to the walk by a rotation of the circle by `π`. -/
theorem boundsDisc_circleLoop (h : IsEulerianCycle (fun _ : Unit => circleLoop) [((), false)]) :
    BoundsDisc (fun _ : Unit => circleLoop) [((), false)] h := by
  refine ⟨⟨Subtype.val, continuous_subtype_val⟩, Subtype.val_injective.injOn, ?_,
    Homeomorph.mulLeft (Circle.exp π), fun θ => ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    have hzw' : (w : ℂ) = z := hzw
    simp only [Set.mem_ofPred_eq] at hz hw
    rw [hzw'] at hw
    linarith
  · rw [toLoop_circleLoop]
    simp only [Homeomorph.coe_mulLeft, ContinuousMap.coe_mk, ← mul_assoc, ← Circle.exp_add,
      neg_add_cancel, Circle.exp_zero, one_mul]

/-- Degenerate example (separates by topology, not by a vertex passed twice): in a space `X` whose
only open sets are `∅` and `X` (such as `ℂ` with the
indiscrete topology), holding a copy `ι` of `ℂ`, a constant loop edge at `ι 2` is not
Euler-incompressible, for its one-edge cycle bounds a disc (the open disc carried by `ι`, its
boundary sent to `ι 2`). The reading by embedded discs counts it Euler-incompressible: no closed
disc embeds in such a space. (Not proved here.)
Catalogue: qt-def-euler-incompressible-graph-embedded-in-a-surface. -/
theorem not_isEulerIncompressible_constLoop_of_indiscrete {X : Type*} [TopologicalSpace X]
    (hX : ∀ u : Set X, IsOpen u → u = ∅ ∨ u = univ) (ι : ℂ → X) (hι : Function.Injective ι) :
    ¬IsEulerIncompressible (fun _ : Unit => ContinuousMap.const I (ι 2)) := by
  have hc : IsEulerianCycle (fun _ : Unit => ContinuousMap.const I (ι 2)) [((), false)] :=
    ⟨List.cons_ne_nil _ _, by decide, List.isChain_pair.2 rfl⟩
  have hcont : Continuous fun z : Metric.closedBall (0 : ℂ) 1 =>
      if ‖(z : ℂ)‖ < 1 then ι z else ι 2 := by
    refine continuous_def.2 fun u hu => ?_
    rcases hX u hu with rfl | rfl
    · exact isOpen_empty
    · exact isOpen_univ
  refine fun h => h [((), false)] hc ⟨⟨_, hcont⟩, fun z hz w hw hzw => ?_, ?_,
    Homeomorph.refl _, fun θ => ?_⟩
  · change (if ‖(z : ℂ)‖ < 1 then ι z else ι 2) = (if ‖(w : ℂ)‖ < 1 then ι w else ι 2) at hzw
    rw [if_pos (show ‖(z : ℂ)‖ < 1 from hz), if_pos (show ‖(w : ℂ)‖ < 1 from hw)] at hzw
    exact Subtype.ext (hι hzw)
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    change (if ‖(w : ℂ)‖ < 1 then ι w else ι 2) = (if ‖(z : ℂ)‖ < 1 then ι z else ι 2) at hzw
    have hw' : ¬‖(w : ℂ)‖ < 1 := by
      change ‖(w : ℂ)‖ = 1 at hw
      rw [hw]
      exact lt_irrefl 1
    have hz' : ‖(z : ℂ)‖ < 1 := hz
    rw [if_neg hw', if_pos hz'] at hzw
    rw [← hι hzw] at hz'
    norm_num at hz'
  · change (if ‖(θ : ℂ)‖ < 1 then ι θ else ι 2) = ι 2
    rw [if_neg (by rw [Circle.norm_coe]; exact lt_irrefl 1)]

end EulerIncompressibleSanity
