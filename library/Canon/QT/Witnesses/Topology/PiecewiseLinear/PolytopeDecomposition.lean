import Canon.Topology.PiecewiseLinear.PolytopeDecomposition
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Geometry.Manifold.Instances.Sphere

open Geometry Set Metric

noncomputable section

namespace QT.Witnesses.Topology.PiecewiseLinear.PolytopeDecomposition

open scoped Classical

/-- `ℝ⁴`, the ambient space of the square complex. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- `ℝ²`, the ambient space of the circle. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The `i`-th standard basis vector of `ℝ⁴`, the `i`-th vertex of the square. -/
def e (i : Fin 4) : E4 := EuclideanSpace.single i 1

theorem e_apply (i j : Fin 4) : e i j = if j = i then 1 else 0 := by
  simp [e]

theorem e_injective : Function.Injective e := by
  intro i j h
  by_contra hij
  have := congrArg (fun v : E4 => v i) h
  simp [e_apply, hij] at this

/-- The faces of the square: the four edges `{eᵢ, eᵢ₊₁}` (indices mod 4) and their vertices. -/
def squareFaces : PreAbstractSimplicialComplex E4 where
  faces := {t | t.Nonempty ∧ ∃ i : Fin 4, t ⊆ {e i, e (i + 1)}}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp fun _ hi => hts.trans hi⟩⟩

/-- The square complex in `ℝ⁴`: a triangulation of the circle by four edges. -/
def squareComplex : SimplicialComplex ℝ E4 :=
  SimplicialComplex.ofAffineIndependent squareFaces (by
    have hb : (⇑(EuclideanSpace.basisFun (Fin 4) ℝ)) = e :=
      funext fun i => EuclideanSpace.basisFun_apply (Fin 4) ℝ i
    have hli : LinearIndependent ℝ e :=
      hb ▸ (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.linearIndependent
    refine hli.affineIndependent.range.mono fun x hx => ?_
    simp only [Set.mem_iUnion, Finset.mem_coe] at hx
    obtain ⟨t, ⟨-, i, hi⟩, hxt⟩ := hx
    rcases Finset.mem_insert.1 (hi hxt) with rfl | h
    · exact ⟨i, rfl⟩
    · exact ⟨i + 1, (Finset.mem_singleton.1 h).symm⟩)

theorem mem_squareComplex_faces {t : Finset E4} :
    t ∈ squareComplex.faces ↔ t.Nonempty ∧ ∃ i : Fin 4, t ⊆ {e i, e (i + 1)} := Iff.rfl

theorem squareComplex_faces_finite : squareComplex.faces.Finite := by
  refine (Set.finite_iUnion fun i : Fin 4 =>
    (Finset.powerset ({e i, e (i + 1)} : Finset E4)).finite_toSet).subset fun t ht => ?_
  obtain ⟨-, i, hi⟩ := ht
  exact Set.mem_iUnion.2 ⟨i, Finset.mem_coe.2 (Finset.mem_powerset.2 hi)⟩

/-- The points of the square: nonnegative coordinates summing to `1`, supported on an edge. -/
def squareSet : Set E4 :=
  {p | (∀ j, 0 ≤ p j) ∧ p 0 + p 1 + p 2 + p 3 = 1 ∧ p 0 * p 2 = 0 ∧ p 1 * p 3 = 0}

theorem segment_subset_squareSet (i : Fin 4) : segment ℝ (e i) (e (i + 1)) ⊆ squareSet := by
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨fun j => ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (by rw [e_apply]; split_ifs <;> norm_num))
      (mul_nonneg hb (by rw [e_apply]; split_ifs <;> norm_num))
  · fin_cases i <;> simp [e_apply] <;> linarith

theorem squareSet_subset_space : squareSet ⊆ squareComplex.space := by
  rintro p ⟨hp, hsum, h02, h13⟩
  have key : ∀ i : Fin 4, p = p i • e i + p (i + 1) • e (i + 1) →
      p ∈ squareComplex.space := by
    intro i hpi
    refine Set.mem_iUnion₂.2 ⟨{e i, e (i + 1)}, ⟨⟨e i, Finset.mem_insert_self _ _⟩, i,
      subset_rfl⟩, ?_⟩
    rw [Finset.coe_pair, convexHull_pair]
    refine ⟨p i, p (i + 1), hp _, hp _, ?_, hpi.symm⟩
    have := congrArg (fun v : E4 => v 0 + v 1 + v 2 + v 3) hpi
    fin_cases i <;> simp [e_apply] at this ⊢ <;> linarith
  rcases mul_eq_zero.1 h02 with h0 | h2 <;> rcases mul_eq_zero.1 h13 with h1 | h3
  · refine key 2 ?_
    ext j; fin_cases j <;> simp [e_apply, h0, h1]
  · refine key 1 ?_
    ext j; fin_cases j <;> simp [e_apply, h0, h3]
  · refine key 3 ?_
    ext j; fin_cases j <;> simp [e_apply, h2, h1]
  · refine key 0 ?_
    ext j; fin_cases j <;> simp [e_apply, h2, h3]

theorem squareComplex_space : squareComplex.space = squareSet := by
  refine subset_antisymm ?_ squareSet_subset_space
  refine Set.iUnion₂_subset fun t ht => ?_
  obtain ⟨-, i, hi⟩ := ht
  refine (convexHull_mono (s := (t : Set E4)) (t := {e i, e (i + 1)}) ?_).trans ?_
  · intro x hx
    simpa using hi (Finset.mem_coe.1 hx)
  · rw [convexHull_pair]
    exact segment_subset_squareSet i

/-- The projection `p ↦ (p₀ - p₂, p₁ - p₃)`, mapping the square onto the diamond. -/
def proj (p : E4) : E2 := !₂[p 0 - p 2, p 1 - p 3]

/-- The lift `q ↦ (q₀⁺, q₁⁺, q₀⁻, q₁⁻)` of `ℝ²` to the cone on the square. -/
def lift (q : E2) : E4 := !₂[max (q 0) 0, max (q 1) 0, max (-q 0) 0, max (-q 1) 0]

/-- The `ℓ¹` norm on `ℝ²`. -/
def l1 (q : E2) : ℝ := |q 0| + |q 1|

theorem continuous_proj : Continuous proj := by
  unfold proj
  fun_prop

theorem continuous_lift : Continuous lift := by
  unfold lift
  fun_prop

theorem continuous_l1 : Continuous l1 := by
  unfold l1
  fun_prop

theorem proj_smul (c : ℝ) (p : E4) : proj (c • p) = c • proj p := by
  ext j; fin_cases j <;> simp [proj] <;> ring

theorem lift_smul {c : ℝ} (hc : 0 ≤ c) (q : E2) : lift (c • q) = c • lift q := by
  ext j; fin_cases j <;>
    simp [lift, ← mul_neg, mul_max_of_nonneg _ _ hc]

theorem l1_smul {c : ℝ} (hc : 0 ≤ c) (q : E2) : l1 (c • q) = c * l1 q := by
  simp [l1, abs_mul, abs_of_nonneg hc, mul_add]

theorem proj_lift (q : E2) : proj (lift q) = q := by
  ext j; fin_cases j <;> simp [proj, lift, max_zero_sub_max_neg_zero_eq_self]

theorem max_sub_of_mul_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b = 0) :
    max (a - b) 0 = a := by
  rcases mul_eq_zero.1 h with rfl | rfl
  · simpa using hb
  · simpa using ha

theorem lift_proj {p : E4} (hp : p ∈ squareSet) : lift (proj p) = p := by
  obtain ⟨hp, -, h02, h13⟩ := hp
  have h20 : p 2 * p 0 = 0 := by rw [mul_comm, h02]
  have h31 : p 3 * p 1 = 0 := by rw [mul_comm, h13]
  ext j; fin_cases j <;> simp [proj, lift]
  · exact max_sub_of_mul_eq_zero (hp 0) (hp 2) h02
  · exact max_sub_of_mul_eq_zero (hp 1) (hp 3) h13
  · exact max_sub_of_mul_eq_zero (hp 2) (hp 0) h20
  · exact max_sub_of_mul_eq_zero (hp 3) (hp 1) h31

theorem abs_sub_of_mul_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b = 0) :
    |a - b| = a + b := by
  rcases mul_eq_zero.1 h with rfl | rfl
  · simp [abs_of_nonneg hb]
  · simp [abs_of_nonneg ha]

theorem l1_proj {p : E4} (hp : p ∈ squareSet) : l1 (proj p) = 1 := by
  obtain ⟨hp, hsum, h02, h13⟩ := hp
  simp only [l1, proj, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [abs_sub_of_mul_eq_zero (hp 0) (hp 2) h02, abs_sub_of_mul_eq_zero (hp 1) (hp 3) h13]
  linarith

theorem l1_pos {q : E2} (hq : q ≠ 0) : 0 < l1 q := by
  by_contra h
  have h0 : |q 0| = 0 := le_antisymm (by unfold l1 at h; linarith [abs_nonneg (q 1)])
    (abs_nonneg _)
  have h1 : |q 1| = 0 := le_antisymm (by unfold l1 at h; linarith [abs_nonneg (q 0)])
    (abs_nonneg _)
  refine hq ?_
  ext j; fin_cases j <;> simp_all

theorem proj_ne_zero {p : E4} (hp : p ∈ squareSet) : proj p ≠ 0 := by
  intro h
  have := l1_proj hp
  simp [h, l1] at this

theorem lift_mem_squareSet {q : E2} (hq : q ≠ 0) : (l1 q)⁻¹ • lift q ∈ squareSet := by
  have hl := l1_pos hq
  refine ⟨fun j => ?_, ?_, ?_, ?_⟩
  · fin_cases j <;> simp [lift] <;> positivity
  · simp only [lift, PiLp.smul_apply, smul_eq_mul]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    have h0 := max_zero_add_max_neg_zero_eq_abs_self (q 0)
    have h1 := max_zero_add_max_neg_zero_eq_abs_self (q 1)
    rw [← mul_add, ← mul_add, ← mul_add]
    rw [show max (q 0) 0 + max (q 1) 0 + max (-q 0) 0 + max (-q 1) 0 = l1 q by
      unfold l1; linarith]
    exact inv_mul_cancel₀ hl.ne'
  · simp only [lift, PiLp.smul_apply, smul_eq_mul]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rcases le_total (q 0) 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_right (neg_nonpos.2 h)]
  · simp only [lift, PiLp.smul_apply, smul_eq_mul]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_three,
      Matrix.tail_cons]
    rcases le_total (q 1) 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_right (neg_nonpos.2 h)]

/-- The homeomorphism from the square to the unit circle: project to the diamond, then
normalise. -/
def squareHomeo : squareSet ≃ₜ sphere (0 : E2) 1 where
  toFun p := ⟨‖proj p‖⁻¹ • proj p, by
    have := norm_ne_zero_iff.2 (proj_ne_zero p.2)
    simp [norm_smul, this]⟩
  invFun q := ⟨(l1 q)⁻¹ • lift q,
    lift_mem_squareSet (ne_zero_of_mem_unit_sphere q)⟩
  left_inv p := by
    have hn := norm_pos_iff.2 (proj_ne_zero p.2)
    apply Subtype.ext
    simp only
    rw [lift_smul (inv_nonneg.2 hn.le), l1_smul (inv_nonneg.2 hn.le), lift_proj p.2,
      l1_proj p.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  right_inv q := by
    have hl := l1_pos (ne_zero_of_mem_unit_sphere q)
    apply Subtype.ext
    simp only
    rw [proj_smul, proj_lift, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl),
      mem_sphere_zero_iff_norm.1 q.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hl.ne',
      one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun p : squareSet => proj p := continuous_proj.comp continuous_subtype_val
    exact (hc.norm.inv₀ fun p => norm_ne_zero_iff.2 (proj_ne_zero p.2)).smul hc
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun q : sphere (0 : E2) 1 => (q : E2) := continuous_subtype_val
    exact ((continuous_l1.comp hc).inv₀ fun q => (l1_pos (ne_zero_of_mem_unit_sphere q)).ne').smul
      (continuous_lift.comp hc)

/-- The triangulating homeomorphism `|square| ≃ₜ S¹`. -/
def circleHomeo : squareComplex.space ≃ₜ sphere (0 : E2) 1 :=
  (Homeomorph.setCongr squareComplex_space).trans squareHomeo

/-- The cross product `u₀ v₁ - u₁ v₀` of two vectors of `ℝ²`. -/
def cross (u v : E2) : ℝ := u 0 * v 1 - u 1 * v 0

/-- The first coordinate of the vertex `proj eᵢ` of the diamond. -/
def c0 : Fin 4 → ℤ := ![1, 0, -1, 0]

/-- The second coordinate of the vertex `proj eᵢ` of the diamond. -/
def c1 : Fin 4 → ℤ := ![0, 1, 0, -1]

/-- The cross product of the diamond vertices `proj eₐ` and `proj e_b`, an integer. -/
def icross (a b : Fin 4) : ℤ := c0 a * c1 b - c1 a * c0 b

theorem cross_proj_e (a b : Fin 4) :
    cross (proj (e a)) (proj (e b)) = (icross a b : ℝ) := by
  have h0 : ∀ a, proj (e a) 0 = (c0 a : ℝ) := by
    intro a; fin_cases a <;> simp [proj, e_apply, c0]
  have h1 : ∀ a, proj (e a) 1 = (c1 a : ℝ) := by
    intro a; fin_cases a <;> simp [proj, e_apply, c1]
  simp [cross, icross, h0, h1]

/-- The counterclockwise orientation: the sign of the cross product of the projected vertices. -/
def circleOrientation (_ : Finset E4) (f : Fin 2 → E4) : ℤˣ :=
  if 0 < cross (proj (f 0)) (proj (f 1)) then 1 else -1

/-- The orientation of an enumeration `(eₐ, e_b)`, read off the integer cross product. -/
def ori (a b : Fin 4) : ℤˣ := if 0 < icross a b then 1 else -1

theorem circleOrientation_e (s : Finset E4) (a b : Fin 4) :
    circleOrientation s ![e a, e b] = ori a b := by
  simp [circleOrientation, ori, cross_proj_e]

/-- Adjacency on the 4-cycle. -/
def Adj (a b : Fin 4) : Prop := b = a + 1 ∨ a = b + 1

theorem ori_swap : ∀ a b : Fin 4, Adj a b → ori b a = -ori a b := by
  unfold Adj ori icross c0 c1; decide

theorem ori_coherent : ∀ a b c : Fin 4, Adj a b → Adj c b → a ≠ c → ori a b = -ori c b := by
  unfold Adj ori icross c0 c1; decide

theorem eq_vecCons (f : Fin 2 → E4) : f = ![f 0, f 1] := by
  ext i : 1; fin_cases i <;> rfl

/-- An injective enumeration of a face with two vertices enumerates an edge `{eₐ, e_b}`. -/
theorem exists_edge {s : Finset E4} (hs : s ∈ squareComplex.faces) {f : Fin 2 → E4}
    (hf : Function.Injective f) (hfs : range f = ↑s) :
    ∃ a b, Adj a b ∧ f = ![e a, e b] := by
  obtain ⟨-, i, hi⟩ := hs
  have hm : ∀ k, f k = e i ∨ f k = e (i + 1) := fun k => by
    have : f k ∈ s := by rw [← Finset.mem_coe, ← hfs]; exact ⟨k, rfl⟩
    simpa using hi this
  have hne : f 0 ≠ f 1 := hf.ne (by decide)
  rw [eq_vecCons f]
  rcases hm 0 with h0 | h0 <;> rcases hm 1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact ⟨i, i + 1, Or.inl rfl, by rw [h0, h1]⟩
  · exact ⟨i + 1, i, Or.inr rfl, by rw [h0, h1]⟩
  · exact absurd (h0.trans h1.symm) hne

/-- The circle `S¹`, triangulated by the square (four edges), oriented counterclockwise. -/
def circleTriangulation : _root_.Topology.OrientedTriangulation 1 (sphere (0 : E2) 1) where
  N := 4
  complex := squareComplex
  finite_faces := squareComplex_faces_finite
  homeo := circleHomeo
  orientation := circleOrientation
  orientation_perm := by
    intro s hs f hf hfs π
    obtain ⟨a, b, hab, rfl⟩ := exists_edge hs hf hfs
    have hπ : π = 1 ∨ π = Equiv.swap 0 1 := by
      revert π; decide
    rcases hπ with rfl | rfl
    · simp
    · have : (![e a, e b] ∘ Equiv.swap 0 1 : Fin 2 → E4) = ![e b, e a] := by
        ext i : 1; fin_cases i <;> rfl
      rw [this, circleOrientation_e, circleOrientation_e, ori_swap a b hab,
        Equiv.Perm.sign_swap (by decide)]
      simp
  orientation_coherent := by
    intro s hs t ht f g hf hfs hg hgt hst _ hfg
    obtain ⟨a, b, hab, rfl⟩ := exists_edge hs hf hfs
    obtain ⟨c, d, hcd, rfl⟩ := exists_edge ht hg hgt
    have hbd : b = d := e_injective (hfg 1 (by decide))
    subst hbd
    have hac : a ≠ c := by
      rintro rfl
      exact hst (by rw [← Finset.coe_inj, ← hfs, ← hgt])
    rw [circleOrientation_e, circleOrientation_e]
    exact ori_coherent a b c hab hcd hac

instance fact_finrank_two : Fact (Module.finrank ℝ E2 = 1 + 1) := ⟨by simp⟩

/-- The circle `S¹ ⊆ ℝ²`, with Mathlib's stereographic charts, as a closed PL `1`-manifold,
triangulated by the square and oriented counterclockwise. -/
def circleClosedPLManifold : _root_.Topology.ClosedPLManifold 1 (sphere (0 : E2) 1) where
  toOrientedTriangulation := circleTriangulation
  chartedSpace := inferInstance
  dim_le := by norm_num

end QT.Witnesses.Topology.PiecewiseLinear.PolytopeDecomposition

