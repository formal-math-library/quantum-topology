import Canon.Skein.Cluster.FockGoncharov.TwistedLocalSystem
import Canon.Lemmas.FundamentalGroup.TurnLoop
import Canon.Lemmas.Manifold.PuncturedTangentExtension

/-!
# Tests for the fibre generator of the punctured tangent bundle

`PuncturedTangentBundle.fibreGenerator x w hw` is the class, in the fundamental group of the
bundle of nonzero tangent vectors at `x = (y, v)`, of the loop `t ↦ (y, cos (2πt) v + sin (2πt) w)`.

* For every manifold: replacing `w` by `-w` inverts the class, replacing `w` by `a v + b w` with
  `b > 0` does not change it, and in dimension at least three the class is trivial.
* For a surface with a global chart in the complex plane, such as the plane `ℂ` and the punctured
  plane `ℂˣ`: the class is that of the circle `t ↦ (y, e^{2πit} v)` when `w` lies to the left of
  `v` and its inverse when `w` lies to the right; it has infinite order, is central, generates the
  kernel of the map induced by the projection to the surface, and this kernel is the image of the
  fundamental group of the punctured tangent plane at `y`.  Its square is not a generator.
* On the plane the class generates the whole fundamental group; on the punctured plane it does
  not.
-/

noncomputable section

namespace PuncturedTangentBundle

open scoped Manifold

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The class does not depend on the proof of linear independence, and equal vectors `w` give
the same class. -/
theorem fibreGenerator_congr (x : PuncturedTangentBundle I M) {w w' : TangentSpace I x.1.proj}
    (hw : LinearIndependent ℝ ![x.1.2, w]) (hw' : LinearIndependent ℝ ![x.1.2, w'])
    (h : w = w') : fibreGenerator x w hw = fibreGenerator x w' hw' := by
  subst h
  rfl

/-- The two admissible choices: replacing `w` by `-w` turns the vector the other way round and
gives the inverse class. -/
theorem fibreGenerator_neg (x : PuncturedTangentBundle I M) (w : TangentSpace I x.1.proj)
    (hw : LinearIndependent ℝ ![x.1.2, w]) (hw' : LinearIndependent ℝ ![x.1.2, -w]) :
    fibreGenerator x (-w) hw' = (fibreGenerator x w hw)⁻¹ := by
  have h1 : (Path.turn (E := E) x.1.2 w hw).symm =
      Path.turn (E := E) x.1.2 (-w) (Path.linearIndependent_pair_neg hw) :=
    Path.turn_symm (E := E) x.1.2 w hw
  have h : (fibreLoop x w hw).symm = fibreLoop x (-w) hw' :=
    congrArg (fun p => p.map (fibreInclusion (I := I) x.1.proj).continuous) h1
  rw [fibreGenerator, fibreGenerator, FundamentalGroup.Concat.inv_mk, h]

/-- The class depends only on the side of `w`: the vectors `w` and `a v + b w` with `b > 0`,
where `v` is the vector of `x`, give the same class. -/
theorem fibreGenerator_add_smul (x : PuncturedTangentBundle I M) (w : TangentSpace I x.1.proj)
    (hw : LinearIndependent ℝ ![x.1.2, w]) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (hw' : LinearIndependent ℝ ![x.1.2, a • x.1.2 + b • w]) :
    fibreGenerator x (a • x.1.2 + b • w) hw' = fibreGenerator x w hw := by
  have h := (Path.turn_homotopic_of_pos (E := E) hw a hb).map (fibreInclusion (I := I) x.1.proj)
  exact congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.eq.2 h.symm))

/-- The other side: the vectors `w` and `a v + b w` with `b < 0` give inverse classes. -/
theorem fibreGenerator_add_smul_of_neg (x : PuncturedTangentBundle I M)
    (w : TangentSpace I x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w]) (a : ℝ) {b : ℝ}
    (hb : b < 0) (hw' : LinearIndependent ℝ ![x.1.2, a • x.1.2 + b • w]) :
    fibreGenerator x (a • x.1.2 + b • w) hw' = (fibreGenerator x w hw)⁻¹ := by
  have hneg : LinearIndependent ℝ ![x.1.2, -w] := Path.linearIndependent_pair_neg (E := E) hw
  have hb' : 0 < -b := by linarith
  have hw'' : LinearIndependent ℝ ![x.1.2, a • x.1.2 + (-b) • (-w)] :=
    Path.linearIndependent_pair_add_smul (E := E) hneg a hb'.ne'
  rw [← fibreGenerator_neg x w hw hneg, ← fibreGenerator_add_smul x (-w) hneg a hb' hw'']
  exact fibreGenerator_congr x hw' hw'' (by rw [smul_neg, neg_smul, neg_neg])

/-- The class is trivial when a third tangent vector is independent of the vector of `x` and
of `w`: the loop is pushed off its plane and contracted. -/
theorem fibreGenerator_eq_one_of_linearIndependent (x : PuncturedTangentBundle I M)
    (w u : TangentSpace I x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w])
    (hu : LinearIndependent ℝ ![x.1.2, w, u]) : fibreGenerator x w hw = 1 := by
  have h := (Path.turn_homotopic_refl (E := E) hw hu).map (fibreInclusion (I := I) x.1.proj)
  exact congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.eq.2 h))

/-- Outside the surfaces: on a manifold of dimension at least three the class is trivial, so
it generates an infinite cyclic group only for surfaces. -/
theorem fibreGenerator_eq_one_of_two_lt_finrank (hE : 2 < Module.finrank ℝ E)
    (x : PuncturedTangentBundle I M) (w : TangentSpace I x.1.proj)
    (hw : LinearIndependent ℝ ![x.1.2, w]) : fibreGenerator x w hw = 1 := by
  obtain ⟨u, hu⟩ := exists_linearIndependent_snoc_of_lt_finrank (R := ℝ) (M := E)
    (v := ![x.1.2, w]) hw hE
  have h : (Fin.snoc ![x.1.2, w] u : Fin 3 → E) = ![x.1.2, w, u] := by
    funext i
    fin_cases i <;> rfl
  rw [h] at hu
  exact fibreGenerator_eq_one_of_linearIndependent x w u hw hu

/-- The map induced on concatenation-ordered fundamental groups, on the class `γ`. -/
theorem concat_map_op {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y))
    (x : X) (γ : FundamentalGroup X x) :
    FundamentalGroup.Concat.map φ (rfl : φ x = φ x) (MulOpposite.op γ) =
      MulOpposite.op (FundamentalGroup.map φ x γ) := by
  show MulOpposite.op (FundamentalGroup.mapOfEq φ rfl γ) = _
  congr 1
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- The class lies in the image of the fundamental group of the punctured tangent space at
the foot point of `x`, for every manifold. -/
theorem unop_fibreGenerator_mem_fibreLoops (x : PuncturedTangentBundle I M)
    (w : TangentSpace I x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w]) :
    (fibreGenerator x w hw).unop ∈ fibreLoops x :=
  ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.turn (E := E) x.1.2 w hw)), rfl⟩

/-- The classes of `fibreLoops x` have trivial image in the fundamental group of the
manifold. -/
theorem map_proj_eq_one_of_mem_fibreLoops (x : PuncturedTangentBundle I M)
    {γ : FundamentalGroup (PuncturedTangentBundle I M) x} (hγ : γ ∈ fibreLoops x) :
    FundamentalGroup.map (proj (I := I) (M := M)) x γ = 1 := by
  obtain ⟨p, rfl⟩ := hγ
  induction p using Quotient.inductionOn with
  | _ q =>
    show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((q.map (fibreInclusion (I := I) x.1.proj).continuous).map
          (proj (I := I) (M := M)).continuous)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x.1.proj))
    congr 2

end General

section GlobalChart

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ ℂ H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [Manifold.HasGlobalChart H M]

/-- A nonzero complex number and its product with `i` are linearly independent over the
reals. -/
theorem linearIndependent_I_mul {v : ℂ} (hv : v ≠ 0) :
    LinearIndependent ℝ ![v, Complex.I * v] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 : ((s : ℂ) + t * Complex.I) * v = 0 := by
    rw [← h, Complex.real_smul, Complex.real_smul]
    ring
  have h2 : (s : ℂ) + t * Complex.I = 0 := (mul_eq_zero.1 h1).resolve_right hv
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp at h3 h4
  exact ⟨h3, h4⟩

/-- The class of the loop `t ↦ (y, e^{2πit} v)` at `x = (y, v)`: the vector `v` turned once
counterclockwise in the plane. -/
def turnClass (x : PuncturedTangentBundle I M) :
    FundamentalGroup.Concat (PuncturedTangentBundle I M) x :=
  MulOpposite.op (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (Manifold.PuncturedTangentBundle.fibreLoop x)))

/-- For `w = i v` the loop of the fibre generator is the circle `t ↦ (y, e^{2πit} v)`. -/
theorem fibreGenerator_I_mul (x : PuncturedTangentBundle I M) (w : TangentSpace I x.1.proj)
    (hw : LinearIndependent ℝ ![x.1.2, w])
    (h : Complex.I * Manifold.PuncturedTangentBundle.vector x = w) :
    fibreGenerator x w hw = turnClass x := by
  subst h
  have h1 : fibreLoop x (Complex.I * Manifold.PuncturedTangentBundle.vector x) hw =
      Manifold.PuncturedTangentBundle.fibreLoop x := by
    refine Path.ext (funext fun t => Subtype.ext ?_)
    have h2 : Complex.exp (2 * Real.pi * t * Complex.I) =
        (Real.cos (2 * Real.pi * t) : ℂ) + (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I]
      push_cast
      rfl
    have h3 : Real.cos (2 * Real.pi * t) • Manifold.PuncturedTangentBundle.vector x +
        Real.sin (2 * Real.pi * t) • (Complex.I * Manifold.PuncturedTangentBundle.vector x) =
        Complex.exp (2 * Real.pi * t * Complex.I) * Manifold.PuncturedTangentBundle.vector x := by
      rw [h2, Complex.real_smul, Complex.real_smul]
      ring
    exact congrArg (Bundle.TotalSpace.mk x.1.proj) h3
  exact congrArg FundamentalGroup.Concat.mk h1

/-- Orientation: if `w = z v` with `z` in the upper half plane, so that `w` lies to the left of
the vector `v` of `x`, the fibre generator is the class of the counterclockwise circle. -/
theorem fibreGenerator_eq_turnClass_of_pos (x : PuncturedTangentBundle I M)
    (w : TangentSpace I x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w]) (z : ℂ)
    (h : z * Manifold.PuncturedTangentBundle.vector x = w) (hz : 0 < z.im) :
    fibreGenerator x w hw = turnClass x := by
  subst h
  have hI : LinearIndependent ℝ ![Manifold.PuncturedTangentBundle.vector x,
      Complex.I * Manifold.PuncturedTangentBundle.vector x] :=
    linearIndependent_I_mul (Manifold.PuncturedTangentBundle.vector_ne_zero x)
  have e : z * Manifold.PuncturedTangentBundle.vector x =
      z.re • Manifold.PuncturedTangentBundle.vector x +
        z.im • (Complex.I * Manifold.PuncturedTangentBundle.vector x) := by
    rw [Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im z]
    ring
  have hw' := Path.linearIndependent_pair_add_smul hI z.re hz.ne'
  rw [fibreGenerator_congr x hw hw' e]
  exact (fibreGenerator_add_smul x _ hI z.re hz hw').trans (fibreGenerator_I_mul x _ hI rfl)

/-- Orientation: if `w = z v` with `z` in the lower half plane, so that `w` lies to the right
of the vector `v` of `x`, the fibre generator is the inverse of the class of the counterclockwise
circle. -/
theorem fibreGenerator_eq_inv_turnClass_of_neg (x : PuncturedTangentBundle I M)
    (w : TangentSpace I x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w]) (z : ℂ)
    (h : z * Manifold.PuncturedTangentBundle.vector x = w) (hz : z.im < 0) :
    fibreGenerator x w hw = (turnClass x)⁻¹ := by
  subst h
  have hI : LinearIndependent ℝ ![Manifold.PuncturedTangentBundle.vector x,
      Complex.I * Manifold.PuncturedTangentBundle.vector x] :=
    linearIndependent_I_mul (Manifold.PuncturedTangentBundle.vector_ne_zero x)
  have e : z * Manifold.PuncturedTangentBundle.vector x =
      z.re • Manifold.PuncturedTangentBundle.vector x +
        z.im • (Complex.I * Manifold.PuncturedTangentBundle.vector x) := by
    rw [Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im z]
    ring
  have hw' := Path.linearIndependent_pair_add_smul hI z.re hz.ne
  rw [fibreGenerator_congr x hw hw' e]
  exact (fibreGenerator_add_smul_of_neg x _ hI z.re hz hw').trans
    (congrArg Inv.inv (fibreGenerator_I_mul x _ hI rfl))

/-- A complex number independent of `v` over the reals is `z v` with `z` off the real axis. -/
theorem exists_mul_eq_of_linearIndependent {v w : ℂ} (hw : LinearIndependent ℝ ![v, w]) :
    ∃ z : ℂ, z.im ≠ 0 ∧ z * v = w := by
  have hv : v ≠ 0 := Path.ne_zero_of_linearIndependent_pair hw
  refine ⟨w / v, fun h0 => ?_, div_mul_cancel₀ w hv⟩
  have h1 : (w / v).re • v = w := by
    rw [Complex.real_smul]
    have h2 : ((w / v).re : ℂ) = w / v := by
      apply Complex.ext <;> simp [h0]
    rw [h2, div_mul_cancel₀ w hv]
  obtain ⟨-, h3⟩ := LinearIndependent.pair_iff.1 hw (w / v).re (-1) (by
    rw [h1, neg_one_smul, add_neg_cancel])
  norm_num at h3

omit [IsManifold I 1 M] [Manifold.HasGlobalChart H M] in
/-- Every admissible `w` is `z v` with `z` off the real axis, `v` the vector of `x`. -/
theorem exists_mul_vector_eq (x : PuncturedTangentBundle I M) (w : TangentSpace I x.1.proj)
    (hw : LinearIndependent ℝ ![x.1.2, w]) :
    ∃ z : ℂ, z.im ≠ 0 ∧ z * Manifold.PuncturedTangentBundle.vector x = w :=
  exists_mul_eq_of_linearIndependent hw

/-- On a surface with a global chart in the plane the fibre generator is the class of the
counterclockwise circle or its inverse: the two generators that the page allows. -/
theorem fibreGenerator_eq_turnClass_or_inv (x : PuncturedTangentBundle I M)
    (w : TangentSpace I x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w]) :
    fibreGenerator x w hw = turnClass x ∨ fibreGenerator x w hw = (turnClass x)⁻¹ := by
  obtain ⟨z, hz, h⟩ := exists_mul_vector_eq x w hw
  rcases lt_or_gt_of_ne hz with h1 | h1
  · exact Or.inr (fibreGenerator_eq_inv_turnClass_of_neg x w hw z h h1)
  · exact Or.inl (fibreGenerator_eq_turnClass_of_pos x w hw z h h1)

/-- The turning number: along the fibre generator of a vector `w = z v` to the left of `v`, the
direction of the tangent vector winds once counterclockwise around the circle. -/
theorem fundamentalGroupEquiv_map_direction_fibreGenerator (x : PuncturedTangentBundle I M)
    (w : TangentSpace I x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w]) (z : ℂ)
    (h : z * Manifold.PuncturedTangentBundle.vector x = w) (hz : 0 < z.im) :
    Circle.fundamentalGroupEquiv (Manifold.PuncturedTangentBundle.direction I M x)
        (FundamentalGroup.map (Manifold.PuncturedTangentBundle.direction I M) x
          (fibreGenerator x w hw).unop) = Multiplicative.ofAdd 1 := by
  rw [fibreGenerator_eq_turnClass_of_pos x w hw z h hz]
  have h1 := congrArg Prod.snd (Manifold.PuncturedTangentBundle.projDirectionMulEquiv_fibreLoop x)
  rw [Manifold.PuncturedTangentBundle.projDirectionMulEquiv_apply] at h1
  show Circle.fundamentalGroupEquiv _ (FundamentalGroup.map _ x (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (Manifold.PuncturedTangentBundle.fibreLoop x)))) = _
  rw [show FundamentalGroup.map (Manifold.PuncturedTangentBundle.direction I M) x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (Manifold.PuncturedTangentBundle.fibreLoop x))) = _ from h1,
    MulEquiv.apply_symm_apply]

/-- The class of the counterclockwise circle has infinite order. -/
theorem turnClass_zpow_eq_one (x : PuncturedTangentBundle I M) {n : ℤ}
    (h : turnClass x ^ n = 1) : n = 0 := by
  rw [turnClass, ← MulOpposite.op_zpow, MulOpposite.op_eq_one_iff] at h
  exact Manifold.PuncturedTangentBundle.fibreLoop_zpow_eq_one x h

/-- The fibre generator has infinite order in the fundamental group of the bundle of nonzero
tangent vectors of a surface with a global chart in the plane: the central subgroup is `ℤ`. -/
theorem fibreGenerator_zpow_eq_one (x : PuncturedTangentBundle I M)
    (w : TangentSpace I x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w]) {n : ℤ}
    (h : fibreGenerator x w hw ^ n = 1) : n = 0 := by
  rcases fibreGenerator_eq_turnClass_or_inv x w hw with h1 | h1
  · rw [h1] at h
    exact turnClass_zpow_eq_one x h
  · rw [h1, inv_zpow, inv_eq_one] at h
    exact turnClass_zpow_eq_one x h

/-- In particular the fibre generator of a surface with a global chart is not trivial. -/
theorem fibreGenerator_ne_one (x : PuncturedTangentBundle I M)
    (w : TangentSpace I x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w]) :
    fibreGenerator x w hw ≠ 1 := fun h =>
  one_ne_zero (fibreGenerator_zpow_eq_one x w hw (n := 1) (by rw [zpow_one, h]))

/-- The fibre generator is central. -/
theorem mul_fibreGenerator_comm (x : PuncturedTangentBundle I M)
    (w : TangentSpace I x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w])
    (g : FundamentalGroup.Concat (PuncturedTangentBundle I M) x) :
    g * fibreGenerator x w hw = fibreGenerator x w hw * g := by
  have h0 : Commute g (turnClass x) :=
    congrArg MulOpposite.op
      (Manifold.PuncturedTangentBundle.mul_fibreLoop_comm x g.unop).symm
  rcases fibreGenerator_eq_turnClass_or_inv x w hw with h1 | h1
  · rw [h1]
    exact h0
  · rw [h1]
    exact h0.inv_right

/-- The classes with trivial foot point class are the powers of the class of the
counterclockwise circle. -/
theorem map_proj_eq_one_iff_mem_zpowers_turnClass (x : PuncturedTangentBundle I M)
    (g : FundamentalGroup.Concat (PuncturedTangentBundle I M) x) :
    FundamentalGroup.Concat.map (proj (I := I) (M := M)) (rfl : proj x = proj x) g = 1 ↔
      g ∈ Subgroup.zpowers (turnClass x) := by
  obtain ⟨γ, rfl⟩ := MulOpposite.op_surjective g
  rw [concat_map_op, MulOpposite.op_eq_one_iff, Subgroup.mem_zpowers_iff]
  refine (Manifold.PuncturedTangentBundle.map_proj_eq_one_iff x γ).trans ?_
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, by rw [turnClass, ← MulOpposite.op_zpow]⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, MulOpposite.op_injective ?_⟩
    rw [← hn, turnClass, ← MulOpposite.op_zpow]

/-- Exactness of `0 → ℤ → π₁(T'S, x) → π₁(S, y) → 0` in the middle: the classes whose foot
point class is trivial are the powers of the fibre generator. -/
theorem map_proj_eq_one_iff_mem_zpowers_fibreGenerator (x : PuncturedTangentBundle I M)
    (w : TangentSpace I x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w])
    (g : FundamentalGroup.Concat (PuncturedTangentBundle I M) x) :
    FundamentalGroup.Concat.map (proj (I := I) (M := M)) (rfl : proj x = proj x) g = 1 ↔
      g ∈ Subgroup.zpowers (fibreGenerator x w hw) := by
  rw [map_proj_eq_one_iff_mem_zpowers_turnClass]
  rcases fibreGenerator_eq_turnClass_or_inv x w hw with h1 | h1
  · rw [h1]
  · rw [h1, Subgroup.zpowers_inv]

/-- Exactness on the right: the projection is onto on fundamental groups. -/
theorem map_proj_surjective (x : PuncturedTangentBundle I M) :
    Function.Surjective
      (FundamentalGroup.Concat.map (proj (I := I) (M := M)) (rfl : proj x = proj x)) := by
  intro c
  obtain ⟨γ, hγ⟩ := Manifold.PuncturedTangentBundle.map_proj_surjective x c.unop
  refine ⟨MulOpposite.op γ, ?_⟩
  rw [concat_map_op]
  exact congrArg MulOpposite.op hγ

/-- The central subgroup of the page: the image of the fundamental group of the punctured
tangent plane at the foot point of `x` is the group of powers of the fibre generator. -/
theorem mem_fibreLoops_iff (x : PuncturedTangentBundle I M)
    (w : TangentSpace I x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w])
    (γ : FundamentalGroup (PuncturedTangentBundle I M) x) :
    γ ∈ fibreLoops x ↔ MulOpposite.op γ ∈ Subgroup.zpowers (fibreGenerator x w hw) := by
  constructor
  · intro hγ
    rw [← map_proj_eq_one_iff_mem_zpowers_fibreGenerator, concat_map_op,
      map_proj_eq_one_of_mem_fibreLoops x hγ]
    rfl
  · rintro ⟨n, hn⟩
    have h1 : γ = (fibreGenerator x w hw).unop ^ n := by
      rw [← MulOpposite.unop_zpow]
      exact congrArg MulOpposite.unop hn.symm
    rw [h1]
    exact zpow_mem (unop_fibreGenerator_mem_fibreLoops x w hw) n

/-- The central extension `0 → ℤ → π₁(T'S, x) → π₁(S, y) → 0` of the page, with the fibre
generator as the image of `1`: the integers embed, their image is the kernel of the map induced
by the projection, and it is central. -/
theorem exists_monoidHom_fibreGenerator (x : PuncturedTangentBundle I M)
    (w : TangentSpace I x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w]) :
    ∃ f : Multiplicative ℤ →* FundamentalGroup.Concat (PuncturedTangentBundle I M) x,
      Function.Injective f ∧
      f.range = (FundamentalGroup.Concat.map (proj (I := I) (M := M))
        (rfl : proj x = proj x)).ker ∧
      f.range ≤ Subgroup.center (FundamentalGroup.Concat (PuncturedTangentBundle I M) x) ∧
      f (Multiplicative.ofAdd 1) = fibreGenerator x w hw := by
  refine ⟨zpowersHom _ (fibreGenerator x w hw), ?_, ?_, ?_, ?_⟩
  · refine (injective_iff_map_eq_one _).2 fun m hm => ?_
    rw [zpowersHom_apply] at hm
    exact Multiplicative.toAdd.injective (fibreGenerator_zpow_eq_one x w hw hm)
  · ext g
    rw [MonoidHom.mem_ker, map_proj_eq_one_iff_mem_zpowers_fibreGenerator x w hw g,
      Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨Multiplicative.toAdd m, (zpowersHom_apply _ _ m).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨Multiplicative.ofAdd n, zpowersHom_apply _ _ _⟩
  · rintro g ⟨m, rfl⟩
    rw [Subgroup.mem_center_iff, zpowersHom_apply]
    intro h
    exact ((show Commute h (fibreGenerator x w hw) from
      mul_fibreGenerator_comm x w hw h).zpow_right _)
  · rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- A class that fails: the square of the fibre generator, the class of the loop run twice, is
not a generator of the central subgroup. -/
theorem fibreGenerator_notMem_zpowers_sq (x : PuncturedTangentBundle I M)
    (w : TangentSpace I x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w]) :
    fibreGenerator x w hw ∉ Subgroup.zpowers (fibreGenerator x w hw ^ 2) := by
  rintro ⟨n, hn⟩
  have h1 : fibreGenerator x w hw ^ (2 * n - 1) = 1 := by
    have h2 : (fibreGenerator x w hw ^ 2) ^ n = fibreGenerator x w hw ^ (2 * n) := by
      rw [← zpow_natCast, ← zpow_mul]
      norm_num
    rw [zpow_sub, zpow_one, ← h2]
    exact mul_inv_eq_one.2 hn
  have h3 := fibreGenerator_zpow_eq_one x w hw h1
  omega

end GlobalChart

section Examples

/-- The plane: the fundamental group of the bundle of nonzero tangent vectors of `ℂ` is
generated by the fibre generator. -/
theorem zpowers_fibreGenerator_plane (x : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ)
    (w : TangentSpace 𝓘(ℝ, ℂ) x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w]) :
    Subgroup.zpowers (fibreGenerator x w hw) = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  rw [← map_proj_eq_one_iff_mem_zpowers_fibreGenerator]
  obtain ⟨γ, rfl⟩ := MulOpposite.op_surjective g
  rw [concat_map_op]
  exact congrArg MulOpposite.op (Subsingleton.elim _ _)

/-- The punctured plane: the fibre generator does not generate the fundamental group of the
bundle of nonzero tangent vectors of `ℂˣ`, since a loop whose foot point winds once around the
origin is no power of it. -/
theorem exists_notMem_zpowers_fibreGenerator_units (x : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ)
    (w : TangentSpace 𝓘(ℝ, ℂ) x.1.proj) (hw : LinearIndependent ℝ ![x.1.2, w]) :
    ∃ g : FundamentalGroup.Concat (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) x,
      g ∉ Subgroup.zpowers (fibreGenerator x w hw) := by
  obtain ⟨c, hc⟩ :=
    Manifold.PuncturedTangentBundle.exists_fundamentalGroupEquiv_map_unitsDirection x.1.proj
  obtain ⟨g, hg⟩ := map_proj_surjective x (MulOpposite.op c)
  refine ⟨g, fun h => ?_⟩
  rw [← map_proj_eq_one_iff_mem_zpowers_fibreGenerator, hg] at h
  have h1 : c = 1 := MulOpposite.op_injective h
  rw [h1, map_one, map_one] at hc
  exact absurd (congrArg Multiplicative.toAdd hc) (by simp)

end Examples

end PuncturedTangentBundle

end
