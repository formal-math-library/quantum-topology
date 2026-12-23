import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Relabel
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowSphere

/-!
# The grading sphere of degree zero as the sphere of a row

`Ŝ₀` is the sphere of the row of a downward and an upward end coloured by `V₀` at the places
`-1/2` and `1/2`. The two classes wind by positively related functions, and their homs agree on
whole turns.

## Main definitions

* `Canon.SphereRow.pair r`, with `Canon.SphereRow.pairRelabelling r`.

## Main results

* `Canon.CircleWinding.logClass_congr_hom`
* `Canon.SphereRow.pairFunction_div_gradingFunction_mem_slitPlane`
-/

noncomputable section

open Set
open scoped Manifold ContDiff Real

namespace Canon

namespace CircleWinding

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]
  (a : C(X, {z : ℂ // z ≠ 0})) {s : Set X} (hs : s.Subsingleton)

/-- The class of a logarithm sees the hom only on whole turns. -/
theorem logClass_congr_hom {χ χ' : ℂ →+ A}
    (h : χ (2 * π * Complex.I) = χ' (2 * π * Complex.I)) :
    logClass a hs χ = logClass a hs χ' := by
  set δ := χ - χ'
  have hturn : ∀ z w : ℂ, Complex.exp z = Complex.exp w → δ z = δ w := fun z w he ↦ by
    obtain ⟨k, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    rw [map_add, add_eq_left, show (k : ℂ) * (2 * π * Complex.I) = k • (2 * π * Complex.I) from
      (zsmul_eq_mul _ _).symm, map_zsmul, AddMonoidHom.sub_apply, h, sub_self, zsmul_zero]
  set q : X → A := fun x ↦ δ (Complex.log (a x))
  obtain ⟨c, hc⟩ : ∃ c, ∀ x ∈ s, q x = c := by
    rcases s.eq_empty_or_nonempty with hs' | ⟨x, hx⟩
    · exact ⟨0, fun x hx ↦ by simp [hs'] at hx⟩
    · exact ⟨q x, fun y hy ↦ by rw [hs hy hx]⟩
  rw [← sub_eq_zero, logClass, logClass, ← map_sub, RelativeCohomologyOne.mk_eq_zero]
  refine ⟨fun τ ↦ q (τ (simplexVertex 0)) - c, mem_relativeCochains.2 fun τ hτ ↦ ?_,
    funext fun τ ↦ ?_⟩
  · show q _ - c = 0
    rw [hc _ (hτ ⟨_, rfl⟩), sub_self]
  · have hq : ∀ p, q (τ p) = δ (simplexLog a τ p) := fun p ↦
      hturn _ _ (by rw [Complex.exp_log (a (τ p)).2, exp_simplexLog])
    show ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (q (τ.face i (simplexVertex 0)) - c) =
      χ (logIncrement a τ 0 1) - χ' (logIncrement a τ 0 1)
    simp [SingularSimplex.face, Fin.sum_univ_two, stdSimplex.map_vertex, simplexVertex,
      logIncrement]
    rw [hq, hq]
    simp only [δ, AddMonoidHom.sub_apply]
    abel

end CircleWinding

namespace SphereRow

open SpherePlane DecoratedSurface

variable (r : ℕ) [r.AtLeastTwo]

/-- The function of the places `-1/2` and `1/2` is positively related to that of the grading
spheres. -/
theorem pairFunction_div_gradingFunction_mem_slitPlane {Y : UnitSphere 2}
    (hy : gradingFunction Y ≠ 0) :
    pairFunction (-1 / 2) (1 / 2) (Subtype.val (p := _) Y) / gradingFunction Y ∈
      Complex.slitPlane := by
  refine Or.inl ?_
  set X := Subtype.val (p := _) Y
  have hX : gradingFunction Y = ⟨X 2 - 3 / 5, X 1⟩ := by
    apply Complex.ext <;> simp [gradingFunction, X]
  have hp : pairFunction (-1 / 2) (1 / 2) X = ⟨5 / 4 * (X 2 - 3 / 5), X 1⟩ := by
    apply Complex.ext <;> simp [pairFunction]
    ring
  rw [hX] at hy ⊢
  rw [hp, Complex.div_re, ← add_div]
  refine div_pos ?_ (Complex.normSq_pos.2 hy)
  rcases eq_or_ne (X 2 - 3 / 5) 0 with e | e
  · have h1 : X 1 ≠ 0 := fun h1 ↦ hy (Complex.ext (by simpa using e) (by simpa using h1))
    show 0 < 5 / 4 * (X 2 - 3 / 5) * (X 2 - 3 / 5) + X 1 * X 1
    nlinarith [mul_self_pos.2 h1]
  · show 0 < 5 / 4 * (X 2 - 3 / 5) * (X 2 - 3 / 5) + X 1 * X 1
    nlinarith [mul_self_pos.2 e, mul_self_nonneg (X 1)]

/-- The row of a downward and an upward end coloured by `V₀`. -/
@[reducible]
def pair : SphereRow r where
  ends := [(UnrolledWeightModule.highestWeightModule r 0, false),
    (UnrolledWeightModule.highestWeightModule r 0, true)]
  place := ![-1 / 2, 1 / 2]
  strictMono_place := by
    intro i j h
    fin_cases i <;> fin_cases j <;> (try simp at h ⊢)
    norm_num
  degree := ![-turnDegree r (2 * π * Complex.I), -turnDegree r (2 * π * Complex.I)]
  weightDegree_degree j := by
    have h : UnrolledWeightModule.weightDegree (-turnDegree r (2 * π * Complex.I))
        (UnrolledWeightModule.highestWeightModule r 0) := by
      have h1 := turnDegree_mul r 1
      rw [Int.cast_one, one_mul, one_mul] at h1
      rw [h1]
      refine UnrolledWeightModule.weightDegree_highestWeightModule ?_
      refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨1 - (r : ℤ), ?_⟩)
      simp [UnrolledQuantumGroup.hwWeight]
      ring
    fin_cases j <;> exact h
  sum_signedDegree := by simp [Fin.sum_univ_two]

/-- The sphere of the pair is `Ŝ₀`. -/
def pairRelabelling : Relabelling (pair r).sphere (gradingSphere r 0) where
  toDiffeomorph := Diffeomorph.refl _ _ _
  preserves := isOrientationPreserving_id _
  pointEquiv := finCongr (show (pair r).ends.length = (gradingSlots 0).length from rfl)
  range_basePoint := image_id _
  point_eq p := by
    refine Eq.trans ?_ (congrFun (tangentMap_id (I := 𝓡 2) (M := UnitSphere 2)) _).symm
    match p with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  sign_eq p := by
    match p with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  colour_eq p := by
    match p with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  omega_eq g h hg := by
    have hne : (0 : Fin (pair r).ends.length) ≠ (pair r).lastEnd 0 := by
      intro e
      simpa [lastEnd, pair] using congrArg Fin.val e
    have hω : (pair r).omega = CircleWinding.logClass ((pair r).pairUnit _ hne)
        (pair r).subsingleton_base (turn ((pair r).signedDegree 0)) := by
      refine (Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun j _ hj ↦ dif_pos ?_).trans
        (dif_neg hne)
      fin_cases j
      · exact absurd rfl hj
      · rfl
    show RelativeCohomologyOne.map g h (pair r).omega = gradingOmega r 0
    refine (congrArg _ hω).trans
      ((CircleWinding.map_logClass _ _ _ g h (subsingleton_southPole 0)).trans ?_)
    refine (CircleWinding.logClass_congr_hom _ _ (χ' := turnDegree r) ?_).trans
      (CircleWinding.logClass_eq_of_div_mem_slitPlane _ _ _ fun y ↦ ?_)
    · rw [turn_two_pi]
      simp [signedDegree]
    · show pairFunction (-1 / 2) (1 / 2) (Subtype.val (p := _) ((g y).1 : UnitSphere 2)) /
        gradingFunction y.1 ∈ Complex.slitPlane
      rw [show ((g y).1 : UnitSphere 2) = y.1 from hg y]
      exact pairFunction_div_gradingFunction_mem_slitPlane (gradingUnit 0 y).2
  lagrangian_eq := by
    show (gradingSphere r 0).lagrangian = _
    exact Submodule.ext fun u ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

end SphereRow

end Canon

end
