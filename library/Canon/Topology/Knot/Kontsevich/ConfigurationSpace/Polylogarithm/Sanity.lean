import Canon.Topology.Knot.Kontsevich.ConfigurationSpace.Polylogarithm
import Mathlib.NumberTheory.LSeries.RiemannZeta

open MeasureTheory
open JacobiDiagram (HalfEdge)

noncomputable section

namespace JacobiDiagram.PolylogarithmSanity

variable {X : TangleSkeleton} {Y : Type*}

/-- The diagram with a single edge between the univalent half-edges `a ≠ b` (a strut or a chord). -/
def edge [DecidableEq Y] (a b : HalfEdge X Y) (hab : a ≠ b) (ha : a.isInner = false)
    (hb : b.isInner = false) : JacobiDiagram X Y where
  ends := {a, b}
  pair := Equiv.swap a b
  pair_pair e := Equiv.swap_apply_self a b e
  pair_eq_self e := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    rcases eq_or_ne e a with rfl | h1
    · simp [Equiv.swap_apply_left, hab.symm]
    · rcases eq_or_ne e b with rfl | h2
      · simp [Equiv.swap_apply_right, hab]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp [HalfEdge.isInner] at *

theorem edge_degree [DecidableEq Y] (a b : HalfEdge X Y) (hab : a ≠ b) (ha : a.isInner = false)
    (hb : b.isInner = false) : (edge a b hab ha hb).degree = 1 := by
  simp [degree, edge, Finset.filter_insert, Finset.filter_singleton, ha, hb,
    Finset.card_pair_eq_two_iff.mpr hab]

/-- The `x`–`z` strut: one leg labelled `x = none`, one foot on the wire `z`. -/
def xzStrut : JacobiDiagram (.twist 1) (Option Empty) :=
  edge (.leg none 0) (.foot (.inr (0 : Fin 1)) 0) (by simp) rfl rfl

/-- The `x`–`x` strut: both ends legs labelled `x`. -/
def xxStrut : JacobiDiagram (.twist 1) (Option Empty) :=
  edge (.leg none 0) (.leg none 1) (by simp) rfl rfl

/-- The isolated chord on the wire `z`. -/
def zChord : JacobiDiagram (.twist 1) (Option Empty) :=
  edge (.foot (.inr (0 : Fin 1)) 0) (.foot (.inr (0 : Fin 1)) 1) (by simp) rfl rfl

/-- The `x`–`z` strut has degree 1 and one `x`-leg, so mapping degree `0`. -/
theorem mappingDegree_xzStrut : xzStrut.mappingDegree none = 0 := by
  have h : xzStrut.legIndices none = {0} := by ext n; simp [legIndices, xzStrut, edge]
  have hd : xzStrut.degree = 1 := edge_degree _ _ _ _ _
  rw [mappingDegree, h, hd]; simp

/-- The `x`–`x` strut has degree 1 and two `x`-legs: mapping degree `-1` (negative). -/
theorem mappingDegree_xxStrut : xxStrut.mappingDegree none = -1 := by
  have h : xxStrut.legIndices none = {0, 1} := by ext n; simp [legIndices, xxStrut, edge]
  have hd : xxStrut.degree = 1 := edge_degree _ _ _ _ _
  rw [mappingDegree, h, hd]; simp

/-- A chord on the wire has no `x`-legs: mapping degree `1`, its degree (feet are not legs). -/
theorem mappingDegree_zChord : zChord.mappingDegree none = 1 := by
  have h : zChord.legIndices none = ∅ := by ext n; simp [legIndices, zChord, edge]
  have hd : zChord.degree = 1 := edge_degree _ _ _ _ _
  rw [mappingDegree, h, hd]; simp

theorem mappingDegreePart_apply (R : Type*) [CommRing R] (x : Y) (m : ℤ)
    (f : JacobiDiagram X Y →₀ R) (D : JacobiDiagram X Y) :
    mappingDegreePart R x m f D = if D.mappingDegree x = m then f D else 0 := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg]; split_ifs <;> simp
  | single E c =>
    simp only [mappingDegreePart, Finsupp.linearCombination_single]
    split_ifs with h1 h2 h2 <;> simp_all [Finsupp.single_apply] <;> aesop

/-- The mapping-degree-`0` part keeps the `x`–`z` strut and drops the `x`–`x` strut (mapping
degree `-1`) and the chord (mapping degree `1`). -/
theorem mappingDegreePart_struts :
    mappingDegreePart ℂ none 0 (.single xzStrut 1 + .single xxStrut 1 + .single zChord 1) =
      .single xzStrut 1 := by
  ext D
  simp only [mappingDegreePart_apply, Finsupp.add_apply]
  by_cases h : D.mappingDegree none = 0
  · have h1 : D ≠ xxStrut := by rintro rfl; simp [mappingDegree_xxStrut] at h
    have h2 : D ≠ zChord := by rintro rfl; simp [mappingDegree_zChord] at h
    simp [h, Ne.symm h1, Ne.symm h2]
  · have h0 : D ≠ xzStrut := by rintro rfl; exact h mappingDegree_xzStrut
    simp [h, Ne.symm h0]

/-- A diagram with no half-edges is the empty diagram. -/
theorem eq_empty_of_ends (F : JacobiDiagram X Y) (h : F.ends = ∅) :
    F = JacobiDiagram.empty X Y := by
  ext1
  · simpa [JacobiDiagram.empty] using h
  · funext e; exact (F.pair_eq_self e).mpr (by simp [h])

theorem legIndices_empty (y : Y) : (JacobiDiagram.empty X Y).legIndices y = ∅ := by
  ext n; simp [legIndices, JacobiDiagram.empty]

theorem mappingDegree_empty (y : Y) : (JacobiDiagram.empty X Y).mappingDegree y = 0 := by
  rw [mappingDegree, legIndices_empty]; simp [degree, JacobiDiagram.empty]

theorem mappingDegreePart_single_of_ne (R : Type*) [CommRing R] (x : Y) (m : ℤ)
    (D : JacobiDiagram X Y) (c : R) (h : D.mappingDegree x ≠ m) :
    mappingDegreePart R x m (.single D c) = 0 := by
  simp [mappingDegreePart, Finsupp.linearCombination_single, h]

theorem mappingDegreePart_single_of_eq (R : Type*) [CommRing R] (x : Y) (m : ℤ)
    (D : JacobiDiagram X Y) (h : D.mappingDegree x = m) :
    mappingDegreePart R x m (.single D 1) = .single D 1 := by
  simp [mappingDegreePart, Finsupp.linearCombination_single, h]

/-- The empty diagram on `↑z` has no legs and is read in `A(↑z)` as the empty diagram. -/
theorem legFreePart_empty :
    legFreePart (.single (JacobiDiagram.empty (.twist 1) (Option Empty)) 1) =
      .single (JacobiDiagram.empty (.twist 1) Empty) 1 := by
  classical
  have hends : (JacobiDiagram.empty (.twist 1) (Option Empty)).ends = ∅ := rfl
  simp only [legFreePart, Finsupp.linearCombination_single, one_smul, legIndices_empty,
    if_true, transport, ofPairing, hends, Finset.image_empty]
  split_ifs with h
  · rw [eq_empty_of_ends _ h.choose_spec.1]
  · exact absurd ⟨JacobiDiagram.empty _ _, rfl, by simp⟩ h

end JacobiDiagram.PolylogarithmSanity

namespace InstantonFloer.PolylogarithmSanity

/-- `diag(i, -i)`. -/
def dI : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, -Complex.I]

/-- The constant connection `A(u) = Re(u₁) E₁₂ + Im(u₁) E₂₁`. -/
def constConn : ℂ × ℂ → ℂ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun _ =>
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight !![0, 1; 0, 0] +
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight !![0, 0; 1, 0]

/-- The abelian connection `A = (x₁ dx₂ + x₃ dx₄) ⊗ diag(i, -i)`, `q = (x₁ + i x₂, x₃ + i x₄)`. -/
def abelConn : ℂ × ℂ → ℂ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun p =>
  (p.1.re • Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    p.2.re • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight dI

/-- A constant non-abelian connection has curvature `[A(u), A(v)]`: `F(∂₁, ∂₂) = [E₁₂, E₂₁]`. -/
theorem curvature_constConn (q : ℂ × ℂ) :
    curvature constConn q (1, 0) (Complex.I, 0) = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [curvature, constConn]

theorem curvature_abelConn (q u v : ℂ × ℂ) : curvature abelConn q u v =
    ((u.1.re * v.1.im + u.2.re * v.2.im - (v.1.re * u.1.im + v.2.re * u.2.im) : ℝ) : ℂ) • dI := by
  have hd (w : ℂ × ℂ) (i j : Fin 2) : fderiv ℝ (fun p => abelConn p w i j) q =
      ((w.1.im • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
        w.2.im • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).smulRight (dI i j)) := by
    have : (fun p => abelConn p w i j) = ⇑((w.1.im • (Complex.reCLM.comp
        (ContinuousLinearMap.fst ℝ ℂ ℂ)) + w.2.im • (Complex.reCLM.comp
          (ContinuousLinearMap.snd ℝ ℂ ℂ))).smulRight (dI i j)) := by
      funext p
      simp only [abelConn, ContinuousLinearMap.smulRight_apply, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
        Complex.imCLM_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast; ring
    rw [this, ContinuousLinearMap.fderiv]
  have hc : abelConn q u * abelConn q v - abelConn q v * abelConn q u = 0 := by
    change ((_ : ℝ) • dI) * ((_ : ℝ) • dI) - ((_ : ℝ) • dI) * ((_ : ℝ) • dI) = 0
    simp only [smul_mul_smul_comm, mul_comm, sub_self]
  ext i j
  simp only [curvature, Matrix.add_apply, Matrix.of_apply, hd, hc, Matrix.zero_apply, add_zero,
    ContinuousLinearMap.smulRight_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.reCLM_apply, Matrix.smul_apply, Complex.real_smul,
    smul_eq_mul]
  push_cast
  ring

theorem dI_mul_dI : dI * dI = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dI]

/-- `κ` of the abelian connection `(x₁ dx₂ + x₃ dx₄) ⊗ diag(i, -i)`: `F = (dx₁dx₂ + dx₃dx₄) ⊗ dI`,
`tr(F ∧ F) = 2 tr(dI²) = -4`, so `κ_U(A) = -vol(U ∖ Σ)/(2π²)`. -/
theorem chernWeilIntegral_abelConn (U : Set (ℂ × ℂ)) : chernWeilIntegral U abelConn =
    ((-(volume.real (U ∩ {q | q.2 ≠ 0})) / (2 * Real.pi ^ 2) : ℝ) : ℂ) := by
  simp only [chernWeilIntegral, curvature_abelConn]
  simp [dI_mul_dI]
  field_simp
  ring

end InstantonFloer.PolylogarithmSanity

namespace Complex.PolylogarithmSanity

/-- Depth-1 indices `0 < k₀` are the naturals shifted by one. -/
def depthOneEquiv : {k : Fin 1 → ℕ // StrictMono k ∧ ∀ i, 0 < k i} ≃ ℕ where
  toFun k := k.1 0 - 1
  invFun m := ⟨fun _ => m + 1, fun i j h => by
    rw [Subsingleton.elim i j] at h; exact absurd h (lt_irrefl _), fun _ => Nat.succ_pos m⟩
  left_inv k := Subtype.ext (funext fun i => by
    fin_cases i; have := k.2.2 0; simp only [Fin.zero_eta, Fin.isValue]; omega)
  right_inv m := by simp

/-- Degenerate depth `0`: `Li_∅ = 1` (the empty product over the single empty index). -/
theorem multivariatePolylog_nil (z : Fin 0 → ℂ) : multivariatePolylog ![] z = 1 := by
  unfold multivariatePolylog
  rw [tsum_eq_single ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    (fun b hb => absurd (Subsingleton.elim _ _) hb)]
  simp

/-- `Li_0(1/2) = ∑_{k ≥ 1} 2^{-k} = 1`: the sum starts at `k = 1`. -/
theorem multivariatePolylog_zero_half : multivariatePolylog ![0] ![1 / 2] = 1 := by
  unfold multivariatePolylog
  rw [← depthOneEquiv.symm.tsum_eq]
  simp only [depthOneEquiv, Equiv.coe_fn_symm_mk, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton, Matrix.cons_val_fin_one, pow_zero, div_one]
  have h : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_norm_lt_one h]
  norm_num

/-- `Li_a(1) = ζ(a)` for `a ≥ 2`. -/
theorem multiplePolylog_one_eq_riemannZeta (a : ℕ) (ha : 2 ≤ a) :
    multiplePolylog ![a] 1 = riemannZeta a := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; norm_cast), multiplePolylog,
    ← depthOneEquiv.symm.tsum_eq]
  simp [depthOneEquiv]

/-- The univariate polylogarithm is the multivariate one at `(1, …, 1, z)`. -/
theorem multiplePolylog_eq_multivariatePolylog {n : ℕ} (a : Fin n → ℕ) (z : ℂ) :
    multiplePolylog a z = multivariatePolylog a (fun i => if (i : ℕ) + 1 = n then z else 1) := by
  unfold multiplePolylog multivariatePolylog
  refine tsum_congr fun k => ?_
  rw [Finset.prod_div_distrib]
  congr 1
  cases n with
  | zero => simp
  | succ m =>
    have hsup : Finset.univ.sup k.1 = k.1 (Fin.last m) := le_antisymm
      (Finset.sup_le fun i _ => k.2.1.monotone (Fin.le_last i)) (Finset.le_sup (Finset.mem_univ _))
    rw [hsup, Finset.prod_eq_single (Fin.last m)]
    · simp
    · intro i _ hi
      have : (i : ℕ) ≠ m := fun h => hi (Fin.ext (by simp; omega))
      simp [this]
    · simp

end Complex.PolylogarithmSanity
