import Canon.Other.Proofs.Lemmas.Topology.ContinuousLog
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Potentials of additive values of paths in a punctured tube

Values of paths that add up along concatenations and only depend on homotopy classes have a
potential on a contractible space mapped in. When that space covers a tube off its core the
potential is linear along the tube and around it, up to a periodic function, so the value of a
path in the tube is the change of that function plus multiples of the turns along and around.

## Main results

* `Canon.exists_potential_of_contractible`
* `Canon.exists_puncturedTubePotential`
-/

noncomputable section

open Set Real Topology
open scoped unitInterval

namespace Canon

variable {Y : Type*} [TopologicalSpace Y] {R : Type*} [AddCommGroup R]

omit [AddCommGroup R] in
/-- A value of paths does not see a cast of their ends. -/
theorem apply_path_cast (val : ∀ ⦃x y : Y⦄, Path x y → R) {x y x' y' : Y} (p : Path x y)
    (hx : x' = x) (hy : y' = y) : val (p.cast hx hy) = val p := by
  subst hx hy
  rfl

/-- On a real vector space mapped in, additive homotopy invariant values of paths are the changes
of a potential. -/
theorem exists_potential_of_contractible {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (val : ∀ ⦃x y : Y⦄, Path x y → R)
    (htrans : ∀ ⦃x y z : Y⦄ (p : Path x y) (q : Path y z), val (p.trans q) = val p + val q)
    (hhom : ∀ ⦃x y : Y⦄ (p q : Path x y), p.Homotopic q → val p = val q) (X : C(E, Y)) :
    ∃ G : E → R, ∀ x y (γ : Path x y), val (γ.map X.continuous) = G y - G x := by
  have : ContractibleSpace E := RealTopologicalVectorSpace.contractibleSpace
  refine ⟨fun x => val ((Path.segment 0 x).map X.continuous), fun x y γ => ?_⟩
  rw [eq_sub_iff_add_eq']
  rw [← htrans, ← Path.map_trans]
  exact hhom _ _ ((SimplyConnectedSpace.paths_homotopic _ _).map X)

/-- A potential changes by a constant over a period of the map. -/
theorem potential_add_period {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {val : ∀ ⦃x y : Y⦄, Path x y → R} {X : C(E, Y)} {G : E → R}
    (hG : ∀ x y (γ : Path x y), val (γ.map X.continuous) = G y - G x) {v : E}
    (hv : ∀ x, X (x + v) = X x) (x : E) :
    G (x + v) - G x = G v - G 0 := by
  have h := hG _ _ ((Path.segment 0 x).map (continuous_add_const v))
  rw [show ((Path.segment 0 x).map (continuous_add_const v)).map X.continuous =
      ((Path.segment 0 x).map X.continuous).cast (hv 0) (hv x) from
    Path.ext (funext fun t => hv _), apply_path_cast val, hG, zero_add] at h
  rw [sub_eq_sub_iff_add_eq_add] at h ⊢
  rw [← h, add_comm]

/-- Off the core of a periodic tube, additive homotopy invariant real values of paths are the
change of a function periodic along the tube plus `c` times the turns along it and `m` times the
turns around it, `c` and `m` the values of the longitude and of the meridian. -/
theorem exists_puncturedTubePotential (val : ∀ ⦃x y : Y⦄, Path x y → ℝ)
    (htrans : ∀ ⦃x y z : Y⦄ (p : Path x y) (q : Path y z), val (p.trans q) = val p + val q)
    (hhom : ∀ ⦃x y : Y⦄ (p q : Path x y), p.Homotopic q → val p = val q)
    (X : C({p : ℝ × ℂ // p.2 ≠ 0}, Y))
    (hper : ∀ p q : {p : ℝ × ℂ // p.2 ≠ 0}, q.1 = (p.1.1 + 1, p.1.2) → X q = X p) (c m : ℝ)
    (hc : ∀ (a b : {p : ℝ × ℂ // p.2 ≠ 0}) (γ : Path a b),
      (∀ t : I, (γ t).1 = ((t : ℝ), 1)) → val (γ.map X.continuous) = c)
    (hm : ∀ (a b : {p : ℝ × ℂ // p.2 ≠ 0}) (γ : Path a b),
      (∀ t : I, (γ t).1 = (0, Complex.exp (2 * π * t * Complex.I))) →
        val (γ.map X.continuous) = m) :
    ∃ F : {p : ℝ × ℂ // p.2 ≠ 0} → ℝ,
      (∀ p q : {p : ℝ × ℂ // p.2 ≠ 0}, ∀ k : ℤ, q.1 = (p.1.1 + k, p.1.2) → F q = F p) ∧
      ∀ (a b : {p : ℝ × ℂ // p.2 ≠ 0}) (γ : Path a b) (θ : I → ℂ), Continuous θ →
        (∀ t, Complex.exp (θ t) = (γ t).1.2) →
        val (γ.map X.continuous) = c * (b.1.1 - a.1.1) +
          m * (((θ 1).im - (θ 0).im) / (2 * π)) + (F b - F a) := by
  let E : C(ℝ × ℂ, {p : ℝ × ℂ // p.2 ≠ 0}) :=
    ⟨fun w => ⟨(w.1, Complex.exp w.2), Complex.exp_ne_zero _⟩,
      (continuous_fst.prodMk (Complex.continuous_exp.comp continuous_snd)).subtype_mk _⟩
  obtain ⟨G, hG⟩ := exists_potential_of_contractible val htrans hhom (X.comp E)
  let u : ℝ × ℂ := (1, 0)
  let v : ℝ × ℂ := (0, 2 * π * Complex.I)
  have hu : ∀ w, X.comp E (w + u) = X.comp E w := fun w => hper _ _ (by simp [E, u])
  have hv : ∀ w, X.comp E (w + v) = X.comp E w := fun w =>
    congrArg X (Subtype.ext (by simp [E, v, Complex.exp_periodic w.2]))
  have hGu : G u - G 0 = c := by
    rw [← hG 0 u (Path.segment 0 u), ← hc _ _ ((Path.segment 0 u).map E.continuous) fun t => ?_]
    · rfl
    · simp [E, u, AffineMap.lineMap_apply_module]
  have hGv : G v - G 0 = m := by
    rw [← hG 0 v (Path.segment 0 v), ← hm _ _ ((Path.segment 0 v).map E.continuous) fun t => ?_]
    · rfl
    · simp [E, v, AffineMap.lineMap_apply_module, Complex.real_smul]
      ring_nf
  let H : ℝ × ℂ → ℝ := fun w => G w - c * w.1 - m * (w.2.im / (2 * π))
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hHu : Function.Periodic H u := fun w => by
    have h := potential_add_period hG hu w
    rw [hGu] at h
    simp only [H, u, Prod.fst_add, Prod.snd_add, add_zero] at h ⊢
    linarith
  have hHv : Function.Periodic H v := fun w => by
    have h := potential_add_period hG hv w
    rw [hGv] at h
    have e : (w + v).2.im / (2 * π) = w.2.im / (2 * π) + 1 := by
      rw [show (w + v).2.im = w.2.im + 2 * π by simp [v], add_div, div_self hpi]
    show G (w + v) - c * (w + v).1 - m * ((w + v).2.im / (2 * π)) = _
    rw [e, show (w + v).1 = w.1 by simp [v]]
    simp only [H]
    linarith
  have hsame : ∀ (x : ℝ) (z z' : ℂ), Complex.exp z = Complex.exp z' → H (x, z) = H (x, z') := by
    intro x z z' h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    rw [show ((x, z) : ℝ × ℂ) = (x, z') + n • v by simp [v, hn]]
    exact hHv.zsmul n _
  refine ⟨fun p => H (p.1.1, Complex.log p.1.2), fun p q k hq => ?_, fun a b γ θ hθ hexp => ?_⟩
  · simp only [hq]
    rw [show ((p.1.1 + k, Complex.log p.1.2) : ℝ × ℂ) = (p.1.1, Complex.log p.1.2) + k • u by
      simp [u]]
    exact hHu.zsmul k _
  · have ha : E (a.1.1, θ 0) = a := Subtype.ext (Prod.ext rfl ((hexp 0).trans (by rw [γ.source])))
    have hb : E (b.1.1, θ 1) = b := Subtype.ext (Prod.ext rfl ((hexp 1).trans (by rw [γ.target])))
    let γ' : Path ((a.1.1, θ 0) : ℝ × ℂ) (b.1.1, θ 1) :=
      { toFun := fun t => ((γ t).1.1, θ t)
        continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp
          γ.continuous)).prodMk hθ
        source' := by simp
        target' := by simp }
    have h := hG _ _ γ'
    rw [show γ'.map (X.comp E).continuous =
        (γ.map X.continuous).cast (congrArg X ha) (congrArg X hb) from
      Path.ext (funext fun t => congrArg X (Subtype.ext (Prod.ext rfl (hexp t)))),
        apply_path_cast val] at h
    have e₀ := hsame a.1.1 (Complex.log a.1.2) (θ 0) (by rw [Complex.exp_log a.2, hexp, γ.source])
    have e₁ := hsame b.1.1 (Complex.log b.1.2) (θ 1) (by rw [Complex.exp_log b.2, hexp, γ.target])
    simp only [H] at e₀ e₁ ⊢
    rw [h, e₀, e₁]
    ring

end Canon

end
