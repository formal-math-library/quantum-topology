/-
Tests of the principal graph.
-/
import Canon.Lemmas.SharedLemmasB.JonesProjections
import Canon.Lemmas.Checks.PrincipalGraph.RandomWalks
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphVertices
import Canon.Lemmas.PlanarAlgebra.Embedding.PrincipalGraphShape
import Canon.Lemmas.FurtherNotions.FiniteDepth
import Canon.Lemmas.FurtherNotions.PrincipalGraph.Idempotents
import Canon.Lemmas.FurtherNotions.PrincipalGraph.SimpleObjects
import Canon.Lemmas.FurtherNotions.PrincipalGraphWalks
import Canon.PlanarAlgebra.PrincipalGraph.Sanity
import Canon.PlanarAlgebra.Shaded.PrincipalGraph
import Canon.PlanarAlgebra.Shaded.Witnesses.Charge
import Canon.PlanarAlgebra.Shaded.Witnesses.Pair
import Canon.PlanarAlgebra.Shaded.Witnesses.Segment
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests of the principal graph

The scalar planar algebra has one vertex of depth zero and one of depth one joined by one edge.
The planar algebra of two vertices joined by two edges has loop value two and a double edge.
The Jones projections of a planar algebra are, up to the loop value, those of a Jones tower with
that planar algebra. The vertices are also the minimal idempotents, without the involution, of
Jones's definition of the principal graph, so the graph does not depend on the involution.
-/

namespace ShadedPlanar.Sanity

open Operations PlanarEmbedding BipartiteMultigraph BipartiteMultigraph.Sanity
open scoped ComplexConjugate

theorem scalar_loopParameter : scalarOperations.loopParameter = 1 :=
  (loopParameter_of_isSubfactor _ scalarOperations_isSubfactor).trans Complex.ofReal_one

theorem scalar_jonesProjection (m : ℕ) : scalarOperations.jonesProjection m = 1 := by
  show scalarOperations.loopParameter⁻¹ *
    ((discs (mins 0 m ++ [Slice.min m, Slice.min (m + 2)])).map _).prod = 1
  rw [scalar_loopParameter]
  simp [discs_append, discs_mins, discs_cons, discs_nil, Slice.name?]

/-- The loop parameter read off from the closed loop alone. -/
theorem loopParameter_of_act {P : Colour → Type*} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] (O : Operations P) {c : ℂ}
    (hl : O.act Picture.loop nofun = c • O.empty false) (hne : O.empty false ≠ 0) :
    O.loopParameter = c := by
  have hu : ∃! a : ℂ, a • O.empty false = c • O.empty false :=
    ⟨c, rfl, fun a ha => smul_left_injective ℂ hne ha⟩
  have e : O.loopParameter = O.scalar false (c • O.empty false) := by
    rw [← hl]
    exact congrArg (fun z => O.scalar false (O.act Picture.loop z)) (funext nofun)
  rw [e, scalar, dif_pos hu]
  exact smul_left_injective ℂ hne hu.exists.choose_spec

theorem segment_loopParameter : segmentOperations.loopParameter = 2 :=
  (loopParameter_of_isSubfactor _ segmentOperations_isSubfactor).trans (Complex.ofReal_ofNat 2)

/-- The loop parameter of a subfactor planar algebra is its only loop value. -/
theorem loopParameter_eq_iff {P : Colour → Type} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) (c : ℂ) :
    O.loopParameter = c ↔ HasLoopValue O c := by
  refine ⟨fun e => ?_, fun hc => O.loopParameter_eq hc (h.empty_ne_zero false)⟩
  rw [← e, O.loopParameter_of_isSubfactor h]
  exact h.loop

theorem scalar_incl (s : Bool) (n : ℕ) (z : ℂ) :
    scalarOperations.incl (s := s) (n := n) z = z := by
  show ((discs [Slice.disc 0 (), Slice.min n]).map fun _ => z).prod = z
  simp [discs_cons, discs_nil, Slice.name?]

theorem basicIdeal_zero : scalarOperations.basicIdeal 0 = ⊥ := rfl

theorem basicIdeal_one : scalarOperations.basicIdeal 1 = ⊥ := rfl

theorem scalar_basicIdeal_top (m : ℕ) : scalarOperations.basicIdeal (m + 2) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun (z : ℂ) => ?_
  refine Submodule.subset_span ⟨z, (1 : ℂ), ?_⟩
  rw [scalar_jonesProjection, scalar_incl, scalar_incl, scalarOperations_mul,
    scalarOperations_mul, mul_one, mul_one]

theorem scalar_hasFiniteDepth : scalarOperations.HasFiniteDepth :=
  ⟨1, scalar_basicIdeal_top 0⟩

/-- With zero products no ideal is a whole non-zero level, although the level zero is zero. -/
theorem not_hasFiniteDepth_zeroProduct :
    ¬ Operations.HasFiniteDepth
      (⟨fun _ _ => 0, fun x => x⟩ : Operations fun c : Colour => Fin c.2 → ℂ) := by
  rintro ⟨k, hk⟩
  have h1 : (fun _ => 1 : Fin (k + 1) → ℂ) ∈ Operations.basicIdeal
      (⟨fun _ _ => 0, fun x => x⟩ : Operations fun c : Colour => Fin c.2 → ℂ) (k + 1) :=
    hk ▸ Submodule.mem_top
  have h0 : (fun _ => 1 : Fin (k + 1) → ℂ) = 0 := by
    cases k with
    | zero => exact (Submodule.mem_bot ℂ).1 h1
    | succ m =>
      refine (Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ h1)
      rintro z ⟨x, y, rfl⟩
      exact rfl
  exact one_ne_zero (congrFun h0 0)

theorem scalar_isMinimalProjection_one (s : Bool) (n : ℕ) :
    scalarOperations.IsMinimalProjection (s := s) (n := n) (1 : ℂ) := by
  refine ⟨⟨map_one (starRingEnd ℂ), by rw [scalarOperations_mul, mul_one]⟩, one_ne_zero,
    fun q hq _ => ?_⟩
  obtain ⟨-, h⟩ := hq
  rw [scalarOperations_mul] at h
  exact (mul_right_eq_self₀.1 h).symm

theorem scalar_not_isProjection_two :
    ¬ scalarOperations.IsProjection (s := false) (n := 1) (2 : ℂ) := fun h => by
  have := h.2
  rw [scalarOperations_mul] at this
  norm_num at this

theorem not_isMinimalProjection_zero :
    ¬ scalarOperations.IsMinimalProjection (s := false) (n := 1) (0 : ℂ) := fun h => h.2.1 rfl

theorem pair_not_isMinimalProjection_one :
    ¬ Operations.IsMinimalProjection
      (⟨fun T x j => ((discs T.word).map fun i => x i j).prod, fun f j => (starRingEnd ℂ) (f j)⟩ :
      Operations fun _ : Colour => Fin 2 → ℂ) (s := false) (n := 1) ![1, 1] := by
  change ¬ pairOperations.IsMinimalProjection (s := false) (n := 1) ![1, 1]
  rintro ⟨-, -, h⟩
  have hq : pairOperations.IsProjection (s := false) (n := 1) ![1, 0] := by
    refine ⟨funext fun j => ?_, ?_⟩
    · fin_cases j <;> simp [pairOperations, scalarOperations]
    · rw [pairOperations_mul]
      funext j
      fin_cases j <;> simp
  rcases h _ hq (by rw [pairOperations_mul]; funext j; fin_cases j <;> simp) with h0 | h1
  · simpa using congrFun h0 0
  · simpa using congrFun h1 1

theorem pair_mvnEquiv_refl :
    pairOperations.MvNEquiv (s := false) (n := 1) ![1, 0] ![1, 0] := by
  refine ⟨![Complex.I, 0], ?_, ?_⟩ <;>
  · rw [pairOperations_mul]
    funext j
    fin_cases j <;> simp [pairOperations, scalarOperations]

theorem pair_not_mvnEquiv :
    ¬ pairOperations.MvNEquiv (s := false) (n := 1) ![1, 0] ![0, 1] := by
  rintro ⟨u, h₁, h₂⟩
  rw [pairOperations_mul] at h₁ h₂
  have e₁ := congrFun h₁ 0
  have e₂ := congrFun h₂ 0
  simp only [Pi.mul_apply, Matrix.cons_val_zero] at e₁ e₂
  rw [mul_comm, e₂] at e₁
  exact zero_ne_one e₁

theorem edgeDim_scalar_one :
    scalarOperations.edgeDim (m := 0) (1 : ℂ) (1 : ℂ) = 1 := by
  have h : {z : ℂ | ∃ x : ℂ, scalarOperations.mul (s := false) (n := 1)
      (scalarOperations.mul (s := false) (n := 1) (1 : ℂ) x)
      (scalarOperations.incl (s := false) (n := 0) (1 : ℂ)) = z} = Set.univ :=
    Set.eq_univ_of_forall fun z => ⟨z, by
      rw [scalar_incl, scalarOperations_mul, scalarOperations_mul, one_mul, mul_one]⟩
  show Module.finrank ℂ (Submodule.span ℂ _) = 1
  rw [h, Submodule.span_univ, finrank_top, Module.finrank_self]

theorem edgeDim_pair_orthogonal :
    pairOperations.edgeDim (m := 1) ![1, 0] ![0, 1] = 0 := by
  refine Submodule.finrank_eq_zero.2 (Submodule.span_eq_bot.2 ?_)
  rintro z ⟨x, rfl⟩
  rw [pairOperations_mul, pairOperations_mul, pairOperations_incl]
  funext j
  fin_cases j <;> simp

theorem edgeDim_pair_unit :
    Operations.edgeDim (⟨fun T x j => ((discs T.word).map fun i => x i j).prod,
      fun f j => (starRingEnd ℂ) (f j)⟩ :
      Operations fun _ : Colour => Fin 2 → ℂ) (m := 1) ![1, 1] ![1, 1] = 2 := by
  change pairOperations.edgeDim (m := 1) ![1, 1] ![1, 1] = 2
  have h : {z : Fin 2 → ℂ | ∃ x : Fin 2 → ℂ, pairOperations.mul (s := false) (n := 2)
      (pairOperations.mul (s := false) (n := 2) ![1, 1] x)
      (pairOperations.incl (s := false) (n := 1) ![1, 1]) = z} = Set.univ :=
    Set.eq_univ_of_forall fun z => ⟨z, by
      rw [pairOperations_mul, pairOperations_mul, pairOperations_incl]
      funext j
      fin_cases j <;> simp⟩
  show Module.finrank ℂ (Submodule.span ℂ _) = 2
  rw [h, Submodule.span_univ, finrank_top, Module.finrank_fin_fun]

/-- The vertex of depth zero. -/
noncomputable def root : scalarOperations.GraphVertex :=
  scalarOperations.vertexMk (1 : ℂ)
    ⟨scalar_isMinimalProjection_one false 0,
      fun h => one_ne_zero ((Submodule.mem_bot ℂ).1 h)⟩

/-- The vertex of depth one. -/
noncomputable def depthOne : scalarOperations.GraphVertex :=
  scalarOperations.vertexMk (n := 1) (1 : ℂ)
    ⟨scalar_isMinimalProjection_one false 1,
      fun h => one_ne_zero ((Submodule.mem_bot ℂ).1 h)⟩

theorem isEmpty_vertex (m : ℕ) : IsEmpty (scalarOperations.Vertex (m + 2)) :=
  ⟨fun v => Quot.inductionOn v fun p =>
    p.2.2 ((SetLike.ext_iff.1 (scalar_basicIdeal_top m) _).2 Submodule.mem_top)⟩

theorem rep_eq_one (v : scalarOperations.GraphVertex) : GraphVertex.rep v = (1 : ℂ) := by
  have h := v.2.out.2.1
  have h2 := h.1.2
  rw [scalarOperations_mul] at h2
  exact (mul_eq_left₀ h.2.1).1 h2

theorem adj_root_depthOne :
    (scalarOperations.principalGraph scalarOperations_isSubfactor).1.adj root depthOne = 1 := by
  show scalarOperations.upEdges root depthOne + scalarOperations.upEdges depthOne root = 1
  rw [upEdges, upEdges, dif_pos (show depthOne.1 = root.1 + 1 from rfl),
    dif_neg (show ¬ root.1 = depthOne.1 + 1 by show ¬ 0 = 1 + 1; omega), add_zero]
  show scalarOperations.edgeDim (m := 0) (GraphVertex.rep root) (GraphVertex.rep depthOne) = 1
  rw [rep_eq_one, rep_eq_one]
  exact edgeDim_scalar_one

theorem adj_root_root : (scalarOperations.principalGraph scalarOperations_isSubfactor).1.adj root
    root = 0 := by
  show scalarOperations.upEdges root root + scalarOperations.upEdges root root = 0
  rw [upEdges, dif_neg (show ¬ root.1 = root.1 + 1 by omega)]

theorem side_root : (scalarOperations.principalGraph scalarOperations_isSubfactor).1.side root =
    false := rfl

theorem side_depthOne : (scalarOperations.principalGraph scalarOperations_isSubfactor).1.side
    depthOne = true := rfl

theorem vertexDim_eq_one (v : scalarOperations.GraphVertex) :
    scalarOperations.vertexDim v = 1 := by
  rw [vertexDim, rep_eq_one, scalarOperations_rightTrace, Complex.one_re]

theorem root_ne_depthOne : root ≠ depthOne := fun h =>
  absurd (congrArg Sigma.fst h) (show (0 : ℕ) ≠ 1 by omega)

theorem vertexDim_sum : scalarOperations.vertexDim root = scalarOperations.vertexDim depthOne :=
  (vertexDim_eq_one root).trans (vertexDim_eq_one depthOne).symm

/-- Equivalent projections of the pair algebra are equal, so inequivalent ones give two
vertices. -/
theorem pair_vertexMk_ne :
    let O : Operations fun _ : Colour => Fin 2 → ℂ :=
      ⟨fun T x j => ((discs T.word).map fun i => x i j).prod, fun f j => (starRingEnd ℂ) (f j)⟩
    ∀ (h₁ : O.IsMinimalProjection (s := false) (n := 0) ![1, 0] ∧ ![1, 0] ∉ O.basicIdeal 0)
      (h₂ : O.IsMinimalProjection (s := false) (n := 0) ![0, 1] ∧ ![0, 1] ∉ O.basicIdeal 0),
      O.vertexMk ![1, 0] h₁ ≠ O.vertexMk ![0, 1] h₂ := by
  intro O h₁ h₂ h
  have hq := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have key := congrArg (Quot.lift (fun p => p.1) fun p q hpq => ?_) hq
  · exact absurd (congrFun key 0) (by simp)
  · obtain ⟨u, hp, hq'⟩ := hpq
    rw [← hp, ← hq']
    show pairOperations.mul (pairOperations.star u) u = pairOperations.mul u (pairOperations.star u)
    rw [pairOperations_mul, pairOperations_mul, mul_comm]

/-- Every vertex is the class of some minimal projection, so that no class of another projection
is a vertex; here in the pair algebra, whose unit is not minimal. -/
theorem pair_vertexMk_surjective :
    let O : Operations fun _ : Colour => Fin 2 → ℂ :=
      ⟨fun T x j => ((discs T.word).map fun i => x i j).prod, fun f j => (starRingEnd ℂ) (f j)⟩
    ∀ v : O.GraphVertex, ∃ (p : Fin 2 → ℂ)
      (h : O.IsMinimalProjection (s := false) (n := v.1) p ∧ p ∉ O.basicIdeal v.1),
      O.vertexMk p h = v := by
  rintro O ⟨n, a⟩
  induction a using Quot.ind with
  | _ p => exact ⟨p.1, p.2, rfl⟩

theorem pair_isMinimalProjection :
    pairOperations.IsMinimalProjection (s := false) (n := 0) ![1, 0] := by
  refine ⟨⟨funext fun j => ?_, ?_⟩, fun h => by simpa using congrFun h 0, fun q hq hpq => ?_⟩
  · fin_cases j <;> simp [pairOperations, scalarOperations]
  · rw [pairOperations_mul]; funext j; fin_cases j <;> simp
  · rw [pairOperations_mul] at hpq
    have h1 : q 1 = 0 := by simpa using (congrFun hpq 1).symm
    have h0 := congrFun hq.2 0
    rw [pairOperations_mul] at h0
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (h0 : q 0 * q 0 = q 0) with h | h
    · exact Or.inl (funext fun j => by fin_cases j <;> simp [h, h1])
    · exact Or.inr (funext fun j => by fin_cases j <;> simp [h, h1])

section General

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ}

/-- The Jones projection of a subfactor planar algebra is a projection. -/
theorem jonesProjection_isProjection (h : IsSubfactor O δ) (m : ℕ) :
    O.IsProjection (O.jonesProjection m) := by
  set K := subfactorCalculus h
  have hI := K.idn_mem (s := false) m
  have hc : K.cup m (K.idn false m) ∈ K.gr false (m + m + 2) := K.cup_mem hI (by omega)
  have hc' : K.cup m (K.idn false m) ∈ K.gr false (m + (m + 2)) := by
    convert hc using 2
    omega
  have hD := K.doubleCup_mem m
  have hD' : K.cup m (K.cup m (K.idn false m)) ∈ K.gr false (m + 1 + (m + 3)) := by
    rw [show m + 1 + (m + 3) = m + 2 + (m + 2) by omega]
    exact hD
  have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast h.pos_delta.ne'
  constructor
  · apply towerSingle_injective (c := (false, m + 2))
    rw [towerSingle_star h (c := (false, m + 2)), towerSingle_jonesProjection h, map_smulₛₗ,
      map_inv₀, Complex.conj_ofReal]
    congr 1
    show K.adj (K.cup m (K.cup m (K.idn false m))) = K.cup m (K.cup m (K.idn false m))
    rw [K.adj_cup hc (by omega), K.adj_cup hI (by omega), K.adj_idn, Nat.add_sub_cancel,
      show m + m + 2 - m = m + 2 by omega]
    have hu : ∀ t, K.cup 0 (K.unit t) ∈ K.gr t 2 := fun t => K.cup_mem (K.unit_mem t) le_rfl
    rw [K.cup_eq_ins hc (p := m) (by omega), K.cup_eq_ins hI (p := m) (by omega),
      K.ins_comm rfl rfl (shade_add_two false m).symm (hu _) (hu _) hI le_rfl (by omega),
      ← K.cup_eq_ins hI (by omega), K.cup_eq_ins hc (p := m + 2) (by omega), shade_add_two]
  · apply towerSingle_injective (c := (false, m + 2))
    rw [towerSingle_mul' h, towerSingle_jonesProjection h, map_smul, map_smul,
      LinearMap.smul_apply]
    congr 1
    show (δ : ℂ)⁻¹ • K.act (m + 2) (m + 2) (K.cup m (K.cup m (K.idn false m)))
      (K.cup m (K.cup m (K.idn false m))) = K.cup m (K.cup m (K.idn false m))
    rw [K.cup_act_left hc' (r := m + 2) (y := K.cup m (K.cup m (K.idn false m))) hD le_rfl,
      SliceCalculus.act_succ,
      show K.act (m + 1) (m + 1) (K.cup m (K.idn false m)) (K.cup m (K.cup m (K.idn false m))) =
        K.cup m (K.cup m (K.idn false m)) from K.idn_act hD',
      K.cap_cup_self hc (by omega), map_smul, smul_smul]
    show ((δ : ℂ)⁻¹ * (δ : ℂ)) • _ = _
    rw [inv_mul_cancel₀ hδ, one_smul]

/-- The normalisation: the first Jones projection has trace one. -/
theorem rightTrace_jonesProjection_zero (h : IsSubfactor O δ) :
    O.rightTrace (O.jonesProjection 0) = 1 := by
  set K := subfactorCalculus h
  have hc : K.cup 0 (K.unit false) ∈ K.gr false 2 := K.cup_mem (K.unit_mem _) le_rfl
  rw [trace_eq h, towerSingle_jonesProjection h, map_smul, map_smul]
  show (δ : ℂ)⁻¹ • K.coeff (K.cap 0 (K.cap 1 (K.cup 0 (K.cup 0 (K.unit false))))) = 1
  rw [K.cap_succ_cup (p := 0) hc (by omega), K.cap_cup_self (K.unit_mem _) le_rfl, map_smul,
    K.coeff_unit, smul_eq_mul, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast h.pos_delta.ne')

/-- The trace of a minimal projection does not depend on the projection within its vertex. -/
theorem rightTrace_vertex (h : IsSubfactor O δ) {n : ℕ} (p : P (false, n))
    (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n) :
    O.rightTrace p = (O.vertexDim (O.vertexMk p hp) : ℂ) :=
  rightTrace_eq_vertexDim h p hp

/-- The number of edges does not depend on the projections within their vertices. -/
theorem adj_eq_edgeDim (h : IsSubfactor O δ) {n : ℕ} (p : P (false, n))
    (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n) (q : P (false, n + 1))
    (hq : O.IsMinimalProjection q ∧ q ∉ O.basicIdeal (n + 1)) :
    (O.principalGraph h).1.adj (O.vertexMk p hp) (O.vertexMk q hq) = O.edgeDim p q :=
  adj_vertexMk (graphVertexSystem h) (fun _ => rfl) p hp q hq

/-- Murray–von Neumann equivalence is an equivalence on the projections which give vertices. -/
theorem mvnEquiv_equivalence (h : IsSubfactor O δ) (n : ℕ) :
    Equivalence fun p q : {p : P (false, n) //
      O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n} => O.MvNEquiv p.1 q.1 :=
  equivalence_mvNEquiv h n

/-- The ideal is two-sided. -/
theorem basicIdeal_mul (h : IsSubfactor O δ) {n : ℕ} (x y : P (false, n))
    (hx : x ∈ O.basicIdeal n) :
    O.mul y x ∈ O.basicIdeal n ∧ O.mul x y ∈ O.basicIdeal n :=
  mul_mem_basicIdeal h hx

/-- A minimal projection is one whose compression of the algebra is scalar, as minimal projections
are defined for λ-lattices. -/
theorem isMinimalProjection_iff_compression (h : IsSubfactor O δ) {n : ℕ} (p : P (false, n)) :
    O.IsMinimalProjection p ↔
      O.IsProjection p ∧ p ≠ 0 ∧ ∀ x, ∃ c : ℂ, O.mul (O.mul p x) p = c • p := by
  rw [PlanarEmbedding.isMinimalProjection_iff h, PlanarEmbedding.isProjection_iff h]
  refine and_congr Iff.rfl (and_congr (boxEquiv h n).map_ne_zero_iff ⟨fun H x => ?_, fun H X => ?_⟩)
  · obtain ⟨c, hc⟩ := H (boxEquiv h n x)
    exact ⟨c, (boxEquiv h n).injective (by rw [boxEquiv_mul, boxEquiv_mul, map_smul, hc])⟩
  · obtain ⟨x, rfl⟩ := (boxEquiv h n).surjective X
    obtain ⟨c, hc⟩ := H x
    exact ⟨c, by rw [← boxEquiv_mul, ← boxEquiv_mul, hc, map_smul]⟩

/-- **Minimal projections are equivalent exactly when there is something between them**: `p P q` is
zero for inequivalent ones. -/
theorem mvNEquiv_iff_exists_mul_ne_zero (h : IsSubfactor O δ) {n : ℕ} (p q : P (false, n))
    (hp : O.IsMinimalProjection p) (hq : O.IsMinimalProjection q) :
    O.MvNEquiv p q ↔ ∃ x, O.mul (O.mul p x) q ≠ 0 := by
  rw [isMinimalProjection_iff h] at hp hq
  have hτ := SubfactorCalculus.EndBox.isPosTrace (K := subfactorCalculus h) n
  have he : ∀ x, boxEquiv h n (O.mul (O.mul p x) q) =
      boxEquiv h n p * boxEquiv h n x * boxEquiv h n q := fun x => by
    rw [boxEquiv_mul, boxEquiv_mul]
  rw [mvNEquiv_iff h]
  constructor
  · rintro ⟨u, hu, hu'⟩
    obtain ⟨x, hx⟩ := (boxEquiv h n).surjective (star u)
    refine ⟨x, fun h0 => hp.2.1 ?_⟩
    have h1 : star u * boxEquiv h n q = star u := by
      rw [← hq.1.isSelfAdjoint.star_eq, ← star_mul, hτ.mul_eq_self_left hq.1 hu']
    have h2 : star u = 0 := by
      rw [← (boxEquiv h n).map_zero, ← h0, he, hx, ← hp.1.isSelfAdjoint.star_eq, ← star_mul,
        hτ.mul_eq_self hp.1 hu, h1]
    rw [← hu, h2, zero_mul]
  · rintro ⟨x, hx⟩
    by_contra hn
    exact hx ((boxEquiv h n).injective (by
      rw [he, map_zero, hτ.mul_mul_eq_zero_of_not_projEquiv hp hq hn]))

/-- The Markov property: the Jones projection multiplies the trace from below by `δ⁻¹`. -/
theorem rightTrace_incl_mul_jonesProjection (h : IsSubfactor O δ) (m : ℕ)
    (x : P (false, m + 1)) :
    O.rightTrace (O.mul (O.incl x) (O.jonesProjection m)) = (δ : ℂ)⁻¹ * O.rightTrace x := by
  set K := subfactorCalculus h
  have hx : towerSingle (c := (false, m + 1)) x ∈ K.gr false (m + 1 + (m + 1)) := by
    rw [← two_mul]
    exact towerSingle_mem (c := (false, m + 1)) x
  have hY : K.cup (m + 1) (towerSingle (c := (false, m + 1)) x) ∈
      K.gr false (m + 1 + (m + 3)) := by
    convert K.cup_mem hx (p := m + 1) (by omega) using 2; omega
  have hI : K.cup m (K.idn false m) ∈ K.gr false (m + (m + 2)) := by
    convert K.cup_mem (K.idn_mem m) (p := m) (by omega) using 2; omega
  have hX : K.cup (m + 1) (towerSingle (c := (false, m + 1)) x) ∈
      K.gr false (m + 2 + (m + 2)) := by
    convert K.cup_mem hx (p := m + 1) (by omega) using 2; omega
  rw [trace_eq h, towerSingle_mul' h, towerSingle_incl h, towerSingle_jonesProjection h,
    map_smul, map_smul, map_smul, smul_eq_mul,
    K.contract_act_comm ⟨m + 2, rfl⟩ hX (K.doubleCup_mem m), trace_eq h]
  congr 2
  rw [SliceCalculus.doubleCup, K.cup_act_left hI (r := m + 2) (by convert hY using 2; omega) le_rfl,
    SliceCalculus.act_succ, ← SliceCalculus.idn_succ, K.idn_act hY,
    K.cap_cup_succ hx (by omega)]
  rw [K.contract_add m 2 0, K.contract_add m 1 0]
  simp only [zero_add, SliceCalculus.contract_succ, SliceCalculus.contract_zero]
  rw [K.cap_succ_cup hx (p := m) (by omega)]

/-- The relation of the Temperley–Lieb algebra: successive Jones projections satisfy
`e m * e (m + 1) * e m = δ⁻² • e m`. -/
theorem jonesProjection_relation (h : IsSubfactor O δ) (m : ℕ) :
    O.mul (O.mul (O.incl (O.jonesProjection m)) (O.jonesProjection (m + 1)))
        (O.incl (O.jonesProjection m)) =
      (δ : ℂ)⁻¹ ^ 2 • O.incl (O.jonesProjection m) := by
  set K := subfactorCalculus h
  have hI := K.idn_mem (s := false) m
  have hf : K.cup m (K.idn false m) ∈ K.gr false (m + 1 + (m + 1)) := by
    convert K.cup_mem hI (p := m) (by omega) using 2; omega
  have hD := K.doubleCup_mem m
  have hc : K.cup (m + 2) (K.doubleCup m) ∈ K.gr false (m + 2 + (m + 2) + 2) :=
    K.cup_mem hD (by omega)
  have hc' : K.cup (m + 2) (K.doubleCup m) ∈ K.gr false (m + 3 + (m + 3)) := by
    convert hc using 2; omega
  have hu : ∀ t, K.cup 0 (K.unit t) ∈ K.gr t 2 := fun t => K.cup_mem (K.unit_mem t) le_rfl
  apply towerSingle_injective (c := (false, m + 3))
  simp only [towerSingle_mul' h, towerSingle_jonesProjection h, towerSingle_incl h, map_smul,
    LinearMap.smul_apply, smul_smul]
  congr 1
  · ring
  rw [K.act_assoc (r := m + 3) hc' (K.doubleCup_mem (m + 1)) hc', K.act_doubleCup hD hD]
  show K.act (m + 3) (m + 1) (K.cup m (K.cup m (K.idn false m))) (K.doubleCup m) = _
  rw [K.cup_act_left hf (r := m + 3) (by convert hD using 2; omega) (by omega),
    ← SliceCalculus.idn_succ, K.idn_act (r := m + 3) (by convert hD using 2; omega)]
  show K.cup m (K.cup m (K.cup m (K.idn false m))) =
      K.cup (m + 2) (K.cup m (K.cup m (K.idn false m)))
  have hg := K.cup_mem hI (p := m) (by omega)
  have hh := K.cup_mem hg (p := m) (by omega)
  symm
  rw [K.cup_eq_ins hh (p := m + 2) (by omega), K.cup_eq_ins hg (p := m) (by omega),
    shade_add_two, ← K.ins_comm rfl rfl (shade_add_two false m).symm (hu _) (hu _) hg le_rfl
      (by omega), ← K.cup_eq_ins hg (by omega), K.cup_eq_ins hh (p := m) (by omega)]

/-- The parameter of the Jones projections is determined by the planar algebra: it is its only
loop value. -/
theorem loopValue_unique (h : IsSubfactor O δ) {d : ℂ} (hd : HasLoopValue O d) : d = δ := by
  let T : Picture (Empty.elim : Empty → Colour) (false, 0) :=
    ⟨[Slice.min 0, Slice.max 0], by decide, List.nodup_nil, nofun⟩
  have h₁ := h.loop (Picture.empty false) T [] [] 0 rfl rfl nofun
  have h₂ := hd (Picture.empty false) T [] [] 0 rfl rfl nofun
  exact smul_left_injective ℂ (h.empty_ne_zero false) (h₂.symm.trans h₁)

/-- A projection which gives a vertex annihilates the ideal of the last Jones projection. -/
theorem mul_basicIdeal_eq_zero (h : IsSubfactor O δ) {n : ℕ} (p z : P (false, n))
    (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n) (hz : z ∈ O.basicIdeal n) :
    O.mul p z = 0 := by
  apply towerSingle_injective (c := (false, n))
  rw [towerSingle_mul' h, map_zero]
  exact SubfactorCalculus.act_through_eq_zero _ ((isMinimalProjection_iff h p).1 hp.1)
    (fun hm => hp.2 ((mem_basicIdeal_iff h p).2 hm)) ((mem_basicIdeal_iff h z).1 hz)

/-- A subfactor planar algebra of finite depth has a finite principal graph. -/
theorem finite_graphVertex (h : IsSubfactor O δ) (hd : O.HasFiniteDepth) :
    Finite (O.GraphVertex) :=
  (FurtherNotions.FiniteDepth.hasFiniteDepth_iff_finite_vertices h).1 hd

/-- The depth is finite exactly when the principal graph is finite. -/
theorem hasFiniteDepth_iff_finite_graphVertex (h : IsSubfactor O δ) :
    O.HasFiniteDepth ↔ Finite (O.GraphVertex) :=
  FurtherNotions.FiniteDepth.hasFiniteDepth_iff_finite_vertices h

/-- **The vertices are the simple objects**: the minimal projections of all the algebras `P (+, n)`,
also those in the ideals, are up to isomorphism the vertices of the principal graph. Isomorphisms
are generated by equivalence and by those between `p` and `p e`, for the Jones projection `e` two
levels higher. -/
theorem exists_equiv_simpleObjects (h : IsSubfactor O δ) :
    ∃ Φ : O.GraphVertex ≃ FurtherNotions.SimpleObjects.Class O,
      ∀ (n : ℕ) (p : P (false, n)) (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n),
        Φ (O.vertexMk p hp) = FurtherNotions.SimpleObjects.Class.mk p hp.1 :=
  ⟨FurtherNotions.SimpleObjects.graphVertexEquiv h, fun _ _ _ => rfl⟩

/-- The depth of a vertex is its distance from the distinguished vertex. -/
theorem principalGraph_dist (h : IsSubfactor O δ) (v : O.GraphVertex) :
    (O.principalGraph h).1.simpleGraph.dist (O.principalGraph h).2 v = v.1 :=
  FurtherNotions.FiniteDepth.dist_eq_depth h v

/-- The principal graph is connected, so every vertex is reached from the distinguished one. -/
theorem principalGraph_connected (h : IsSubfactor O δ) :
    (O.principalGraph h).1.simpleGraph.Connected :=
  connected_principalGraph (graphVertexSystem h) (graphVertexSystem_rep h)

/-- On a finite principal graph the traces are a positive eigenvector with eigenvalue `δ`. -/
theorem principalGraph_isPerronFrobenius (h : IsSubfactor O δ) [Fintype (O.GraphVertex)] :
    (O.principalGraph h).1.IsPerronFrobenius δ (O.vertexDim) :=
  isPerronFrobenius_vertexDim (graphVertexSystem h) (graphVertexSystem_rep h)

/-- On every principal graph, also an infinite one, the traces are an eigenvector with eigenvalue
`δ`. -/
theorem finsum_adj_mul_vertexDim (h : IsSubfactor O δ) (v : O.GraphVertex) :
    ∑ᶠ w, ((O.principalGraph h).1.adj v w : ℝ) * O.vertexDim w = δ * O.vertexDim v :=
  Checks.PrincipalGraph.finsum_adj_mul_vertexDim h v

/-- **The algebras from the graph**: `P (+, n)` has as basis the pairs of walks of length `n` from
the distinguished vertex to a common end. They multiply like matrix units, and the adjoint
exchanges the two walks. -/
theorem exists_basis_walks (h : IsSubfactor O δ) (n : ℕ) :
    let Γ := O.principalGraph h
    let W := {w : List Γ.1.Dart × List Γ.1.Dart // w.1.length = n ∧ w.2.length = n ∧
      ∃ v, IsPath Γ.2 w.1 v ∧ IsPath Γ.2 w.2 v}
    ∃ E : Module.Basis W ℂ (P (false, n)),
      (∀ w w' w'' : W, w.1.2 = w'.1.1 → w''.1 = (w.1.1, w'.1.2) →
        O.mul (E w) (E w') = E w'') ∧
      (∀ w w' : W, w.1.2 ≠ w'.1.1 → O.mul (E w) (E w') = 0) ∧
      ∀ w w' : W, w'.1 = w.1.swap → O.star (E w) = E w' :=
  Checks.PrincipalGraph.exists_walkBasis h n

/-- **Walks on the principal graph**: the dimension of `P (+, n)` is the number of walks of length
`2 n` on the graph from the distinguished vertex to itself. -/
theorem finrank_eq_walks (h : IsSubfactor O δ) [Fintype O.GraphVertex] [DecidableEq O.GraphVertex]
    (n : ℕ) : Module.finrank ℂ (P (false, n)) =
      (Matrix.of (O.principalGraph h).1.adj ^ (2 * n)) (O.principalGraph h).2
        (O.principalGraph h).2 :=
  FurtherNotions.PrincipalGraphWalks.finrank_eq h n

end General

/-! ### Two vertices joined by two edges -/

/-- The indicator of a round trip. -/
noncomputable def unitMatrix (i j : Fin 2) : SegmentSpace (false, 1) :=
  open Classical in fun l => if l = roundTrip i j then 1 else 0

theorem unitMatrix_apply (i j k l : Fin 2) :
    unitMatrix i j (roundTrip k l) = if k = i ∧ l = j then 1 else 0 := by
  by_cases h : k = i ∧ l = j
  · simp [unitMatrix, h.1, h.2]
  · rw [unitMatrix, if_neg fun e => h (roundTrip_injective e), if_neg h]

theorem loop_eq_roundTrip (l : (segment 2).Loop (false, 1)) : ∃ i j, l = roundTrip i j := by
  obtain ⟨⟨v, l⟩, hv, hlen, hp⟩ := l
  obtain rfl : v = false := hv
  match l, hlen, hp with
  | [⟨a, b, i⟩, ⟨a', b', j⟩], _, hp =>
    change a = false ∧ a' = b ∧ b' = false at hp
    obtain ⟨rfl, rfl, hb⟩ := hp
    obtain rfl : b' = false := hb
    cases a'
    · exact i.elim0
    · exact ⟨i, j, rfl⟩

theorem ext_roundTrip {x y : SegmentSpace (false, 1)}
    (h : ∀ i j, x (roundTrip i j) = y (roundTrip i j)) : x = y :=
  funext fun l => by
    obtain ⟨i, j, rfl⟩ := loop_eq_roundTrip l
    exact h i j

theorem segment_mul_roundTrip (x y : SegmentSpace (false, 1)) (i j : Fin 2) :
    segmentOperations.mul x y (roundTrip i j) =
      x (roundTrip i 0) * y (roundTrip 0 j) + x (roundTrip i 1) * y (roundTrip 1 j) :=
  BipartiteMultigraph.Sanity.mul_apply x y i j

theorem segment_unitMatrix_isMinimalProjection :
    segmentOperations.IsMinimalProjection (unitMatrix 0 0) := by
  refine ⟨⟨ext_roundTrip fun i j => ?_, ext_roundTrip fun i j => ?_⟩, fun h => ?_, fun q hq e => ?_⟩
  · refine (star_apply (unitMatrix 0 0) i j).trans ?_
    rw [unitMatrix_apply, unitMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp
  · rw [segment_mul_roundTrip]
    simp only [unitMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp
  · simpa [unitMatrix_apply] using congrFun h (roundTrip 0 0)
  · have h1 : ∀ j, q (roundTrip 1 j) = 0 := fun j => by
      have := congrFun e (roundTrip 1 j)
      rw [segment_mul_roundTrip] at this
      simpa [unitMatrix_apply] using this.symm
    have h2 : q (roundTrip 0 1) = 0 := by
      have := congrFun hq.1 (roundTrip 0 1)
      rw [show segmentOperations.star q (roundTrip 0 1) = conj (q (roundTrip 1 0)) from
        star_apply q 0 1, h1, map_zero] at this
      exact this.symm
    have h3 := congrFun hq.2 (roundTrip 0 0)
    rw [segment_mul_roundTrip, h2, zero_mul, add_zero] at h3
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (h3 : q (roundTrip 0 0) * q (roundTrip 0 0) = _)
      with h | h
    · refine Or.inl (ext_roundTrip fun i j => ?_)
      fin_cases i <;> fin_cases j <;> simp [h, h1, h2]
    · refine Or.inr (ext_roundTrip fun i j => ?_)
      fin_cases i <;> fin_cases j <;> simp [h, h1, h2, unitMatrix_apply]

theorem segment_unit_isMinimalProjection :
    segmentOperations.IsMinimalProjection (segmentOperations.unit false 0) := by
  have h1 : ∀ x : SegmentSpace (false, 0),
      segmentOperations.mul (segmentOperations.unit false 0) x = x := fun x =>
    (boxEquiv segmentOperations_isSubfactor 0).injective
      (by rw [boxEquiv_mul, boxEquiv_unit, one_mul])
  refine ⟨⟨funext fun l => ?_, h1 _⟩, fun h => ?_, fun q hq _ => ?_⟩
  · rw [segment_point false l]
    exact map_one (starRingEnd ℂ)
  · exact one_ne_zero ((segment_empty false).symm.trans (congrFun h (point 2 false)))
  · have hsq : segmentOperations.mul q q (point 2 false) =
        q (point 2 false) * q (point 2 false) := by
      have hx := segment_smul_empty false q
      conv_lhs => rw [← hx]
      have hb : ∀ a : ℂ, segmentOperations.mul (a • segmentOperations.empty false)
          (a • segmentOperations.empty false) = (a * a) • segmentOperations.empty false := fun a =>
        (boxEquiv segmentOperations_isSubfactor 0).injective (by
          rw [boxEquiv_mul, map_smul, map_smul,
            show segmentOperations.empty false = segmentOperations.unit false 0 from rfl,
            boxEquiv_unit, smul_mul_smul_comm, one_mul])
      rw [hb, Pi.smul_apply, segment_empty, smul_eq_mul, mul_one]
    rw [hq.2] at hsq
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (hsq.symm : _ * _ = q (point 2 false)) with h | h
    · exact Or.inl (by rw [← segment_smul_empty false q, h, zero_smul])
    · refine Or.inr ?_
      rw [← segment_smul_empty false q, h, one_smul]
      rfl

theorem segment_edgeDim : segmentOperations.edgeDim (segmentOperations.unit false 0)
    (unitMatrix 0 0) = 2 := by
  have hincl : segmentOperations.incl (segmentOperations.unit false 0) =
      segmentOperations.unit false 1 :=
    towerSingle_injective (by
      rw [towerSingle_incl segmentOperations_isSubfactor,
        towerSingle_unit segmentOperations_isSubfactor,
        towerSingle_unit segmentOperations_isSubfactor, SliceCalculus.idn_succ])
  have hr : ∀ z : SegmentSpace (false, 1),
      segmentOperations.mul z (segmentOperations.unit false 1) = z := fun z =>
    (boxEquiv segmentOperations_isSubfactor 1).injective
      (by rw [boxEquiv_mul, boxEquiv_unit, mul_one])
  let row : (Fin 2 → ℂ) →ₗ[ℂ] SegmentSpace (false, 1) :=
    { toFun := fun f => f 0 • unitMatrix 0 0 + f 1 • unitMatrix 0 1
      map_add' := fun f g => by simp [add_smul, add_add_add_comm]
      map_smul' := fun a f => by simp [mul_smul] }
  have hset : {z | ∃ x, segmentOperations.mul (segmentOperations.mul (unitMatrix 0 0) x)
      (segmentOperations.incl (segmentOperations.unit false 0)) = z} =
      (LinearMap.range row : Set (SegmentSpace (false, 1))) := by
    ext z
    simp only [hincl, hr, Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨fun j => x (roundTrip 0 j), ext_roundTrip fun i j => ?_⟩
      rw [segment_mul_roundTrip]
      fin_cases i <;> fin_cases j <;> simp [row, unitMatrix_apply]
    · rintro ⟨f, rfl⟩
      refine ⟨row f, ext_roundTrip fun i j => ?_⟩
      rw [segment_mul_roundTrip]
      fin_cases i <;> fin_cases j <;> simp [row, unitMatrix_apply]
  rw [edgeDim, hset, Submodule.span_eq, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  intro f g e
  funext j
  have := congrFun e (roundTrip 0 j)
  fin_cases j <;> simpa [row, unitMatrix_apply] using this

theorem segment_adj_eq_two :
    (segmentOperations.principalGraph segmentOperations_isSubfactor).1.adj
      (segmentOperations.vertexMk (segmentOperations.unit false 0)
        ⟨segment_unit_isMinimalProjection, fun h => segment_unit_isMinimalProjection.2.1
          ((Submodule.mem_bot ℂ).1 h)⟩)
      (segmentOperations.vertexMk (unitMatrix 0 0)
        ⟨segment_unitMatrix_isMinimalProjection, fun h =>
          segment_unitMatrix_isMinimalProjection.2.1 ((Submodule.mem_bot ℂ).1 h)⟩) = 2 :=
  (adj_eq_edgeDim segmentOperations_isSubfactor _ _ _ _).trans segment_edgeDim

/-- The weight of the vertex is the unnormalised trace of one rank one projection. -/
theorem segment_rightTrace_unitMatrix :
    segmentOperations.rightTrace (unitMatrix 0 0) = 1 := by
  rw [Operations.rightTrace, segment_scalar]
  show stateSum (X := fun _ : Unit => ((false, 1) : Colour)) 1 (fun _ => unitMatrix 0 0)
    [Slice.disc 0 (), Slice.max 0] (false, []) = 1
  simp only [stateSum, List.foldl_cons, List.foldl_nil, sliceStep]
  rw [show vertexAt (G := segment 2) (false, []) 0 = false from rfl, sum_segment]
  have h : ∀ k, extend (unitMatrix 0 0) (false, [edge k, (edge k).rev]) =
      if k = 0 then 1 else 0 := fun k => by
    rw [extend_roundTrip, unitMatrix_apply]
    simp
  simp [vertexAt, edge] at h ⊢
  simp [h]

/-- A box on two vertices joined by two edges has as trace the sum of its diagonal. -/
theorem segment_rightTrace_eq (x : SegmentSpace (false, 1)) :
    segmentOperations.rightTrace x = x (roundTrip 0 0) + x (roundTrip 1 1) := by
  rw [Operations.rightTrace, segment_scalar, ← extend_roundTrip x 0 0, ← extend_roundTrip x 1 1]
  show stateSum (X := fun _ : Unit => ((false, 1) : Colour)) 1 (fun _ => x)
    [Slice.disc 0 (), Slice.max 0] (false, []) = _
  simp only [stateSum, List.foldl_cons, List.foldl_nil, sliceStep]
  rw [show vertexAt (G := segment 2) (false, []) 0 = false from rfl, sum_segment]
  simp [vertexAt, edge, Fin.sum_univ_two, Dart.rev]

/-- A minimal projection of one-boxes on two vertices joined by two edges has rank one. -/
theorem segment_minimal_rightTrace {p : SegmentSpace (false, 1)}
    (hp : segmentOperations.IsMinimalProjection p) : (segmentOperations.rightTrace p).re = 1 := by
  obtain ⟨⟨hstar, hsq⟩, hne, hmin⟩ := hp
  have hc : conj (p (roundTrip 0 1)) = p (roundTrip 1 0) := congrFun hstar (roundTrip 1 0)
  have s : ∀ i j, p (roundTrip i 0) * p (roundTrip 0 j) + p (roundTrip i 1) * p (roundTrip 1 j) =
      p (roundTrip i j) := fun i j => (segment_mul_roundTrip p p i j).symm.trans (congrFun hsq _)
  rw [segment_rightTrace_eq]
  by_cases hb : p (roundTrip 0 1) = 0
  · have hc0 : p (roundTrip 1 0) = 0 := by rw [← hc, hb, map_zero]
    have ha : p (roundTrip 0 0) * p (roundTrip 0 0) = p (roundTrip 0 0) := by simpa [hb] using s 0 0
    have hd : p (roundTrip 1 1) * p (roundTrip 1 1) = p (roundTrip 1 1) := by
      simpa [hc0] using s 1 1
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 ha with a0 | a1 <;>
      rcases IsIdempotentElem.iff_eq_zero_or_one.1 hd with d0 | d1
    · exact absurd (ext_roundTrip fun i j => by fin_cases i <;> fin_cases j <;> assumption) hne
    · simp [a0, d1]
    · simp [a1, d0]
    · have hpq : segmentOperations.mul p (unitMatrix 0 0) = unitMatrix 0 0 :=
        ext_roundTrip fun i j => by
          rw [segment_mul_roundTrip]
          fin_cases i <;> fin_cases j <;> simp [unitMatrix_apply, hb, hc0, a1, d1]
      rcases hmin _ segment_unitMatrix_isMinimalProjection.1 hpq with h | h
      · exact absurd h segment_unitMatrix_isMinimalProjection.2.1
      · simpa [unitMatrix_apply, d1] using congrFun h (roundTrip 1 1)
  · have h1 : p (roundTrip 0 0) + p (roundTrip 1 1) = 1 :=
      mul_right_cancel₀ hb (by linear_combination s 0 1)
    rw [h1, Complex.one_re]

/-- In the planar algebra of two vertices joined by two edges the vertices of depth one weigh one,
the unnormalised trace of a projection of rank one, whatever the loop parameter, which is two. -/
theorem segment_vertexDim_depth_one :
    ∀ v :
      Operations.GraphVertex
        ((⟨fun a b => if a = b then 0 else 2, fun _ _ => if_congr eq_comm rfl rfl, id,
        fun _ _ h e => h (if_pos e)⟩ : BipartiteMultigraph Bool).planarAlgebra 1 fun _ => one_pos),
      v.1 = 1 → Operations.vertexDim
        ((⟨fun a b => if a = b then 0 else 2, fun _ _ => if_congr eq_comm rfl rfl, id,
        fun _ _ h e => h (if_pos e)⟩ : BipartiteMultigraph Bool).planarAlgebra 1 fun _ => one_pos)
          v = 1 := by
  rintro ⟨n, a⟩ hn
  obtain rfl : n = 1 := hn
  exact segment_minimal_rightTrace a.out.2.1

/-- In the planar algebra of two vertices joined by two edges the Jones projection of three boxes
has the coefficient one half where the cap and the cup are on the last two strands. -/
theorem segment_jonesProjection :
    Operations.jonesProjection
      ((⟨fun a b => if a = b then 0 else 2, fun _ _ => if_congr eq_comm rfl rfl, id,
        fun _ _ h e => h (if_pos e)⟩ : BipartiteMultigraph Bool).planarAlgebra 1 fun _ => one_pos) 1
      ⟨(false, [⟨false, true, (0 : Fin 2)⟩, ⟨true, false, (1 : Fin 2)⟩, ⟨false, true, (1 : Fin 2)⟩,
        ⟨true, false, (0 : Fin 2)⟩, ⟨false, true, (0 : Fin 2)⟩, ⟨true, false, (0 : Fin 2)⟩]),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ = (1 / 2 : ℂ) := by
  refine (Pi.smul_apply _ _ _).trans ?_
  show segmentOperations.loopParameter⁻¹ *
      stateSum (G := (⟨fun a b => if a = b then 0 else 2, fun _ _ => if_congr eq_comm rfl rfl, id,
        fun _ _ h e => h (if_pos e)⟩ : BipartiteMultigraph Bool))
    (X := (Empty.elim : Empty → Colour)) 1 _
    [Slice.min 0, Slice.min 1, Slice.min 3]
    (false, [⟨false, true, (0 : Fin 2)⟩, ⟨true, false, (1 : Fin 2)⟩, ⟨false, true, (1 : Fin 2)⟩,
      ⟨true, false, (0 : Fin 2)⟩, ⟨false, true, (0 : Fin 2)⟩, ⟨true, false, (0 : Fin 2)⟩]) = 1 / 2
  rw [segment_loopParameter]
  simp [stateSum, sliceStep, Dart.rev]

theorem dart_mk_eq_iff {a b : Bool} (x y : Fin ((segment 2).adj a b)) :
    (⟨a, b, x⟩ : (segment 2).Dart) = ⟨a, b, y⟩ ↔ (x : ℕ) = y :=
  ⟨fun h => by cases h; rfl, fun h => by rw [Fin.ext h]⟩

/-- Finite depth with a loop value other than one. -/
theorem segment_hasFiniteDepth : segmentOperations.HasFiniteDepth := by
  classical
  have h := segmentOperations_isSubfactor
  refine ⟨1, Submodule.eq_top_iff'.2 fun z => ?_⟩
  suffices hu : segmentOperations.unit false 2 ∈ segmentOperations.basicIdeal 2 by
    have := (mul_mem_basicIdeal h (y := z) hu).1
    rwa [show segmentOperations.mul z (segmentOperations.unit false 2) = z from
      (boxEquiv h 2).injective (by rw [boxEquiv_mul, boxEquiv_unit, mul_one])] at this
  let side : Picture (pairColour (false, 1) (false, 1)) (false, 2) :=
    insPicture (p := 0) (j := 1) (k := 1) (Nat.zero_le _) rfl rfl
  have hside : ∀ a b : SegmentSpace (false, 1),
      segmentOperations.act side (pairFamily a b) ∈ segmentOperations.basicIdeal 2 := by
    intro a b
    rw [PlanarEmbedding.mem_basicIdeal_iff h]
    show towerSingle (c := (false, 1 + 1)) _ ∈ _
    rw [show towerSingle (c := (false, 1 + 1)) (segmentOperations.act side (pairFamily a b)) = _
      from (towerIns_single (s := false) (t := false) (j := 1) (k := 1) h.toIsPlanarAlgebra
        (Nat.zero_le _) rfl a b).symm]
    exact (subfactorCalculus h).act_mem_through (n := 0)
      (towerSingle_mem (c := (false, 1)) a) (towerSingle_mem (c := (false, 1)) b)
  have hsum : segmentOperations.unit false 2 = ∑ i : Fin 2, ∑ j : Fin 2,
      segmentOperations.act side (pairFamily (unitMatrix i j) (unitMatrix j i)) := by
    funext l
    obtain ⟨⟨v, l⟩, hv, hlen, hp⟩ := l
    obtain rfl : v = false := hv
    match l, hlen, hp with
    | [⟨a, b, i⟩, ⟨a', b', j⟩, ⟨a'', b'', k⟩, ⟨a₃, b₃, m⟩], _, hp =>
      change a = false ∧ a' = b ∧ a'' = b' ∧ a₃ = b'' ∧ b₃ = false at hp
      obtain ⟨rfl, rfl, rfl, rfl, hb⟩ := hp
      obtain rfl : b₃ = false := hb
      cases a'
      · exact i.elim0
      cases a''
      swap
      · exact j.elim0
      cases a₃
      · exact k.elim0
      have key : ∀ i j k m : Fin 2, segmentOperations.unit false 2
          ⟨(false, [(⟨false, true, i⟩ : (segment 2).Dart), ⟨true, false, j⟩, ⟨false, true, k⟩,
            ⟨true, false, m⟩]), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ =
        (∑ i' : Fin 2, ∑ j' : Fin 2, segmentOperations.act side
          (pairFamily (unitMatrix i' j') (unitMatrix j' i')))
          ⟨(false, [(⟨false, true, i⟩ : (segment 2).Dart), ⟨true, false, j⟩, ⟨false, true, k⟩,
            ⟨true, false, m⟩]), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := by
        intro i j k m
        have hu : segmentOperations.unit false 2
            ⟨(false, [(⟨false, true, i⟩ : (segment 2).Dart), ⟨true, false, j⟩, ⟨false, true, k⟩,
            ⟨true, false, m⟩]), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ = if k = j ∧
            m = i then 1 else 0 := by
          simp [Operations.unit, segmentOperations, BipartiteMultigraph.planarAlgebra, stateSum,
            Picture.unit, mins, List.range_succ, sliceStep, Dart.rev]
          refine (if_congr (dart_mk_eq_iff _ _) (if_congr (dart_mk_eq_iff _ _) rfl rfl) rfl).trans
            ?_
          show (if (k : ℕ) = j then if (m : ℕ) = i then (1 : ℂ) else 0 else 0) = _
          fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp
        have hv : ∀ a b : SegmentSpace (false, 1), segmentOperations.act side (pairFamily a b)
            ⟨(false, [(⟨false, true, i⟩ : (segment 2).Dart), ⟨true, false, j⟩, ⟨false, true, k⟩,
            ⟨true, false, m⟩]), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ =
              a (roundTrip i j) * b (roundTrip k m) := fun a b => by
          rw [← extend_roundTrip a i j, ← extend_roundTrip b k m]
          simp [side, insPicture, segmentOperations, BipartiteMultigraph.planarAlgebra, stateSum,
            sliceStep, vertexAt, pairFamily, pairColour]
          rfl
        rw [hu]
        refine Eq.trans ?_ ((Finset.sum_apply _ _ _).trans
          (Finset.sum_congr rfl fun i' _ => Finset.sum_apply _ _ _)).symm
        simp only [hv, unitMatrix_apply]
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp [Fin.sum_univ_two]
      exact key i j k m
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => hside _ _

/-- The Jones projection is divided by the loop value. -/
theorem jonesProjection_normalised :
    Operations.jonesProjection (⟨fun T _ => match T.word.getLast? with
      | some (Slice.max _) => 2
      | _ => 1, fun z => z⟩ : Operations fun _ : Colour => ℂ) 0 = (1 / 2 : ℂ) := by
  rw [Operations.jonesProjection, loopParameter_of_act _ (c := 2)]
  · simp [Picture.capCup, mins, Slice.min]
    rfl
  · simp [Operations.empty, Picture.loop, Picture.empty, Slice.max]
    rfl
  · simp [Operations.empty, Picture.empty]

/-- Two different projections of rank one are equivalent. -/
theorem segment_mvNEquiv_unitMatrix :
    segmentOperations.MvNEquiv (unitMatrix 0 0) (unitMatrix 1 1) := by
  have hs : segmentOperations.star (unitMatrix 1 0) = unitMatrix 0 1 := ext_roundTrip fun i j => by
    refine (star_apply (unitMatrix 1 0) i j).trans ?_
    rw [unitMatrix_apply, unitMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨unitMatrix 1 0, ext_roundTrip fun i j => ?_, ext_roundTrip fun i j => ?_⟩ <;>
  · rw [hs, segment_mul_roundTrip]
    simp only [unitMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp

/-- They are different, and both give the one vertex of depth one. -/
theorem segment_vertexMk_eq :
    unitMatrix 0 0 ≠ unitMatrix 1 1 ∧ ∀ h₁ h₂,
      segmentOperations.vertexMk (unitMatrix 0 0) h₁ =
        segmentOperations.vertexMk (unitMatrix 1 1) h₂ :=
  ⟨fun h => by simpa [unitMatrix_apply] using congrFun h (roundTrip 0 0),
    fun h₁ h₂ => congrArg (Sigma.mk 1) (Quot.sound segment_mvNEquiv_unitMatrix)⟩

/-- Projections give the same vertex exactly when they are equivalent. -/
theorem vertexMk_eq_iff {P : Colour → Type} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) {n : ℕ} (p q : P (false, n))
    (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n)
    (hq : O.IsMinimalProjection q ∧ q ∉ O.basicIdeal n) :
    O.vertexMk p hp = O.vertexMk q hq ↔ O.MvNEquiv p q := by
  refine ⟨fun e => ?_, fun e => congrArg (Sigma.mk n) (Quot.sound e)⟩
  have e' := Quot.eqvGen_exact (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  exact (mvnEquiv_equivalence h n).eqvGen_iff.1 e'

/-- The starred vertex: the only one of depth zero. -/
theorem subsingleton_vertex_zero {P : Colour → Type} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) :
    Subsingleton (O.Vertex 0) :=
  ⟨fun a b => (graphVertexSystem h).root_eq a b⟩

/-- The cap and the cup of the second Jones projection are on the last two strands. -/
theorem segment_jonesProjection_apply :
    segmentOperations.jonesProjection 1
      ⟨(false, [(⟨false, true, (0 : Fin 2)⟩ : (segment 2).Dart), ⟨true, false, (1 : Fin 2)⟩,
        ⟨false, true, (1 : Fin 2)⟩,
        ⟨true, false, (0 : Fin 2)⟩, ⟨false, true, (0 : Fin 2)⟩, ⟨true, false, (0 : Fin 2)⟩]),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ = 1 / 2 := by
  rw [Operations.jonesProjection, segment_loopParameter]
  simp [segmentOperations, BipartiteMultigraph.planarAlgebra,
    stateSum, Picture.capCup, mins, List.range_succ, sliceStep, Dart.rev, Pi.smul_def]
  exact (if_pos rfl).trans ((if_pos rfl).trans (if_pos rfl))

/-- A zero projection below is joined to nothing. -/
theorem edgeDim_zero_lower :
    Operations.edgeDim
    (⟨fun T x => ((discs T.word).map x).prod, fun z => (starRingEnd ℂ) z⟩ :
      Operations fun _ : Colour => ℂ) (m := 0) (0 : ℂ) (1 : ℂ) = 0 := by
  refine Submodule.finrank_eq_zero.2 (Submodule.span_eq_bot.2 ?_)
  rintro z ⟨x, rfl⟩
  simp [Operations.mul, Operations.incl, Picture.mul, Picture.incl, discs_cons, discs_maxes,
    discs_nil, Slice.name?]

/-- Zero is no minimal projection of the products. -/
theorem not_isMinimalProjection_zero_product :
    ¬ Operations.IsMinimalProjection
    (⟨fun T x => ((discs T.word).map x).prod, fun z => (starRingEnd ℂ) z⟩ :
      Operations fun _ : Colour => ℂ) (s := false) (n := 1) (0 : ℂ) :=
  fun h => h.2.1 rfl

/-- Depth zero is on the side `+`. -/
theorem side_depth_zero :
    ∀ v : Operations.GraphVertex
    (⟨fun T x => ((discs T.word).map x).prod, fun z => (starRingEnd ℂ) z⟩ :
      Operations fun _ : Colour => ℂ),
      v.1 = 0 →
        (Operations.depthGraph
          (⟨fun T x => ((discs T.word).map x).prod, fun z => (starRingEnd ℂ) z⟩ :
      Operations fun _ : Colour => ℂ)).side v = false :=
  fun v h => by
  show v.1.bodd = false
  rw [h]
  rfl

/-- The distinguished vertex is the class of the empty diagram, the only vertex of depth zero. -/
theorem principalGraph_root {P : Colour → Type} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) :
    (O.principalGraph h).2.1 = 0 ∧ (O.principalGraph h).1.side (O.principalGraph h).2 = false ∧
      ∀ v : O.GraphVertex, v.1 = 0 → v = (O.principalGraph h).2 := by
  refine ⟨rfl, ?_, ?_⟩
  · show ((O.principalGraph h).2.1).bodd = false
    simp [principalGraph, vertexMk]
  rintro ⟨n, a⟩ hn
  obtain rfl : n = 0 := hn
  exact congrArg (Sigma.mk 0) ((subsingleton_vertex_zero h).elim _ _)

/-- For the algebra of index one the distinguished vertex is `root`. -/
theorem scalar_principalGraph_root :
    (scalarOperations.principalGraph scalarOperations_isSubfactor).2 = root :=
  (principalGraph_root scalarOperations_isSubfactor).2.2 root rfl |>.symm

/-- Two diagonal matrix units are equivalent. -/
theorem mvNEquiv_matrix_units :
    Operations.MvNEquiv
    (⟨fun T x => ((discs T.word).map x).prod, fun z => z.conjTranspose⟩ :
      Operations fun _ : Colour => Matrix (Fin 2) (Fin 2) ℂ) (s := false) (n := 1)
      (Matrix.single 0 0 1) (Matrix.single 1 1 1) := by
  refine ⟨Matrix.single 1 0 1, ?_, ?_⟩ <;>
    simp [Operations.mul, Picture.mul, discs_cons, discs_maxes, Slice.name?]

/-- The last arc of the second Jones diagram is at the last position. -/
theorem jonesProjection_position :
    Operations.jonesProjection
    (⟨fun T _ => ((T.word.getLast?.map Slice.pos).getD 0 + 1 : ℕ), fun z => z⟩ :
      Operations fun _ : Colour => ℂ) 1 = (4 : ℂ) := by
  rw [Operations.jonesProjection, loopParameter_of_act _ (c := 1)]
  · simp [Picture.capCup, mins, List.range_succ, Slice.pos]
  · simp [Operations.empty, Picture.loop, Picture.empty, Slice.pos]
  · simp [Operations.empty, Picture.empty]

/-- The products have finite depth. -/
theorem hasFiniteDepth_product :
    Operations.HasFiniteDepth
    (⟨fun T x => ((discs T.word).map x).prod, fun z => (starRingEnd ℂ) z⟩ :
      Operations fun _ : Colour => ℂ) :=
  scalar_hasFiniteDepth

/-- There is no Jones projection in depth one. -/
theorem basicIdeal_one_product :
    Operations.basicIdeal
    (⟨fun T x => ((discs T.word).map x).prod, fun z => (starRingEnd ℂ) z⟩ :
      Operations fun _ : Colour => ℂ) 1 = ⊥ :=
  rfl

/-- The ideal holds the matrix units on both sides of the projection. -/
theorem basicIdeal_two_sided :
    Matrix.single 1 1 1 ∈ Operations.basicIdeal
      (⟨fun T x => if (discs T.word).length = 0 then Matrix.single 0 0 1
      else ((discs T.word).map x).prod, fun x => x.conjTranspose⟩ :
      Operations fun _ : Colour => Matrix (Fin 2) (Fin 2) ℂ) 2 := by
  refine Submodule.subset_span ⟨Matrix.single 1 0 1, Matrix.single 0 1 1, ?_⟩
  rw [Operations.jonesProjection, loopParameter_of_act _ (c := 1)
    (by simp [Operations.empty, Picture.loop, Picture.empty, discs, Slice.name?])
    (by
      intro h
      simpa [Operations.empty, Picture.empty, discs] using congrFun (congrFun h 0) 0)]
  simp [Operations.mul, Operations.incl, Picture.mul, Picture.incl,
    Picture.capCup, mins, maxes, discs, Slice.name?, List.range_succ, List.filterMap_cons]

/-- Distinct equivalent projections give one vertex. -/
theorem matrix_vertexMk_eq :
    let O : Operations fun _ : Colour => Matrix (Fin 2) (Fin 2) ℂ :=
      ⟨fun T x => ((discs T.word).map x).prod, fun x => x.conjTranspose⟩
    let e (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single i i 1
    ∀ (h₁ : O.IsMinimalProjection (s := false) (n := 1) (e 0) ∧ e 0 ∉ O.basicIdeal 1)
      (h₂ : O.IsMinimalProjection (s := false) (n := 1) (e 1) ∧ e 1 ∉ O.basicIdeal 1),
      O.vertexMk (e 0) h₁ = O.vertexMk (e 1) h₂ :=
  fun _ _ => congrArg (Sigma.mk 1) (Quot.sound mvNEquiv_matrix_units)

/-- With the factors of a pair exchanged by the involution one is the only non-zero projection,
and its corner is two-dimensional. -/
theorem principalGraph_double_edge :
    ∀ v w : Operations.GraphVertex (⟨fun T x j => ((discs T.word).map fun i => x i j).prod,
      fun f j => (starRingEnd ℂ) (f (j + 1))⟩ : Operations fun _ : Colour => Fin 2 → ℂ), v.1 =
        0 → w.1 = 1 →
      (Operations.depthGraph (⟨fun T x j => ((discs T.word).map fun i => x i j).prod,
      fun f j => (starRingEnd ℂ) (f (j + 1))⟩ : Operations fun _ : Colour => Fin 2 → ℂ)).adj
        v w = 2 := by
  intro v w hv hw
  have hone : ∀ {n : ℕ} (p : Fin 2 → ℂ),
      Operations.IsMinimalProjection (⟨fun T x j => ((discs T.word).map fun i => x i j).prod,
      fun f j => (starRingEnd ℂ) (f (j + 1))⟩ : Operations fun _ : Colour => Fin 2 → ℂ) (s := false)
        (n := n) p → p = 1 := by
    rintro n p ⟨⟨hs, hm⟩, h0, -⟩
    have hm' : ∀ j, p j * p j = p j := fun j => by
      simpa [Operations.mul, Picture.mul, discs_cons, discs_maxes, Slice.name?] using congrFun hm j
    have hs' : (starRingEnd ℂ) (p 1) = p 0 := congrFun hs 0
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (hm' 1) with h | h
    · refine absurd (funext fun j => ?_) h0
      fin_cases j
      · simpa [h] using hs'.symm
      · exact h
    · funext j
      fin_cases j
      · simpa [h] using hs'.symm
      · exact h
  obtain ⟨n, a⟩ := v
  obtain ⟨k, b⟩ := w
  obtain rfl : n = 0 := hv
  obtain rfl : k = 1 := hw
  show Operations.upEdges _ _ _ + Operations.upEdges _ _ _ = 2
  unfold Operations.upEdges
  rw [dif_pos rfl, dif_neg (show ¬ 0 = 1 + 1 by omega), add_zero]
  show Operations.edgeDim (P := fun _ : Colour => Fin 2 → ℂ) _ (m := 0) (Quot.out a).1
    (Quot.out b).1 = 2
  rw [hone _ (Quot.out a).2.1, hone _ (Quot.out b).2.1]
  have h : {z : Fin 2 → ℂ | ∃ x : Fin 2 → ℂ, pairOperations.mul (s := false) (n := 1)
      (pairOperations.mul (s := false) (n := 1) (1 : Fin 2 → ℂ) x)
      (pairOperations.incl (s := false) (n := 0) (1 : Fin 2 → ℂ)) = z} = Set.univ :=
    Set.eq_univ_of_forall fun z => ⟨z, by
      rw [pairOperations_mul, pairOperations_mul, pairOperations_incl, one_mul, mul_one]⟩
  show Module.finrank ℂ (Submodule.span ℂ _) = 2
  exact (congrArg (fun S : Set (Fin 2 → ℂ) => Module.finrank ℂ (Submodule.span ℂ S)) h).trans
    (by rw [Submodule.span_univ, finrank_top, Module.finrank_fin_fun])

/-- Nothing is outside the ideal at depth two. -/
theorem isEmpty_vertex_product :
    IsEmpty (Operations.Vertex
      (⟨fun T x => ((discs T.word).map x).prod, fun z => (starRingEnd ℂ) z⟩ :
      Operations fun _ : Colour => ℂ) 2) :=
  isEmpty_vertex 0

/-- The graph of the products has depth one. -/
theorem graphVertex_depth_le_one :
    ∀ v : Operations.GraphVertex
      (⟨fun T x => ((discs T.word).map x).prod, fun z => (starRingEnd ℂ) z⟩ :
      Operations fun _ : Colour => ℂ), v.1 ≤ 1 := fun ⟨n, a⟩ =>
  match n, a with
  | 0, _ => Nat.zero_le 1
  | 1, _ => Nat.le_refl 1
  | m + 2, a => (isEmpty_vertex m).false a |>.elim

/-- The weight is not normalised: of the constant one it is one at depth one. -/
theorem vertexDim_constant :
    ∀ v : Operations.GraphVertex (⟨fun _ _ => 1, fun z => z⟩ : Operations fun _ : Colour => ℂ),
      v.1 = 1 → Operations.vertexDim
        (⟨fun _ _ => 1, fun z => z⟩ : Operations fun _ : Colour => ℂ) v = 1 := by
  intro v _
  have hu :
      ∃! c : ℂ, c • Operations.empty (⟨fun _ _ => 1, fun z => z⟩ : Operations fun _ : Colour => ℂ)
        false = (1 : ℂ) := ⟨1, one_smul ℂ (1 : ℂ), fun c hc => (mul_one c).symm.trans hc⟩
  have hc : Operations.scalar (⟨fun _ _ => 1, fun z => z⟩ : Operations fun _ : Colour => ℂ) false
      (1 : ℂ) = 1 := by
    rw [Operations.scalar, dif_pos hu]
    exact hu.unique hu.exists.choose_spec (one_smul ℂ (1 : ℂ))
  show (Operations.scalar (⟨fun _ _ => 1, fun z => z⟩ : Operations fun _ : Colour => ℂ) false
      (1 : ℂ)).re = 1
  rw [hc, Complex.one_re]

/-! ### Agreement with the principal graph of a presentation -/

/-- The graph of the scalar operations has the two vertices `root` and `depthOne`. -/
theorem eq_root_or_depthOne :
    ∀ v : scalarOperations.GraphVertex, v = root ∨ v = depthOne := by
  rintro ⟨n, a⟩
  match n, a with
  | 0, a =>
    refine Or.inl ?_
    induction a using Quot.inductionOn with
    | _ p =>
      obtain ⟨p, hp⟩ := p
      have hp1 : p = (1 : ℂ) := by
        have h2 := hp.1.1.2
        rw [scalarOperations_mul] at h2
        exact (mul_eq_left₀ hp.1.2.1).1 h2
      subst hp1
      rfl
  | 1, a =>
    refine Or.inr ?_
    induction a using Quot.inductionOn with
    | _ p =>
      obtain ⟨p, hp⟩ := p
      have hp1 : p = (1 : ℂ) := by
        have h2 := hp.1.1.2
        rw [scalarOperations_mul] at h2
        exact (mul_eq_left₀ hp.1.2.1).1 h2
      subst hp1
      rfl
  | m + 2, a => exact (isEmpty_vertex m).false a |>.elim

theorem adj_depthOne_depthOne :
    (scalarOperations.principalGraph scalarOperations_isSubfactor).1.adj depthOne depthOne = 0 := by
  show scalarOperations.upEdges depthOne depthOne + scalarOperations.upEdges depthOne depthOne
    = 0
  rw [upEdges, dif_neg (show ¬ depthOne.1 = depthOne.1 + 1 by omega)]

/-- The algebra of index one has the same principal graph whether it is given by the operations
of tangles or by a presentation: the planar algebra of charges with charge one. -/
theorem principalGraph_isomorphic_presentation (L : ℕ → Type) {N : ℕ → Set ℂ}
    (hN : PlanarAlgebraB.Presentation.principalGraph.IsPrincipalFamily
      (PlanarAlgebraB.BasicSanity.charged L (1 : ℂˣ)) N) :
    (PointedGraph.mk (scalarOperations.principalGraph scalarOperations_isSubfactor).1.adj
      (scalarOperations.principalGraph scalarOperations_isSubfactor).1.adj_comm
      (scalarOperations.principalGraph scalarOperations_isSubfactor).2).Isomorphic
      (PlanarAlgebraB.Presentation.principalGraph
        (PlanarAlgebraB.BasicSanity.charged_isPlanar L (1 : ℂˣ)) hN) := by
  rw [scalar_principalGraph_root]
  refine PointedGraph.isomorphic_trans (PointedGraph.isomorphic_symm ?_)
    (PointedGraph.isomorphic_symm
      (PlanarAlgebraB.PrincipalGraphSanity.charged_principalGraph_isomorphic L 1 hN))
  refine ⟨Equiv.ofBijective (fun b => bif b then depthOne else root) ⟨?_, ?_⟩, rfl, ?_⟩
  · intro a b h
    cases a <;> cases b
    · rfl
    · exact absurd h root_ne_depthOne
    · exact absurd h.symm root_ne_depthOne
    · rfl
  · intro v
    rcases eq_root_or_depthOne v with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · intro v w
    cases v <;> cases w
    · exact adj_root_root
    · exact adj_root_depthOne
    · exact ((scalarOperations.principalGraph scalarOperations_isSubfactor).1.adj_comm _ _).trans
        adj_root_depthOne
    · exact adj_depthOne_depthOne

/-- The ideal of the last Jones projection is the whole level in both readings. -/
theorem basicIdeal_agree (L : ℕ → Type) (m : ℕ) :
    scalarOperations.basicIdeal (m + 2) = ⊤ ∧
      PlanarAlgebraB.Presentation.principalGraph.basicIdeal
        (PlanarAlgebraB.BasicSanity.charged L (1 : ℂˣ)) (m + 2) = ⊤ :=
  ⟨scalar_basicIdeal_top m, PlanarAlgebraB.PrincipalGraphSanity.charged_basicIdeal L 1 m⟩

/-- The right traces of the units agree in both readings. -/
theorem rightTrace_agree (L : ℕ → Type) :
    scalarOperations.rightTrace (s := false) (n := 1) (scalarOperations.unit false 1) =
      (PlanarAlgebraB.BasicSanity.charged L (1 : ℂˣ)).rightTrace 1 1 := by
  rw [(PlanarAlgebraB.RightTraceSanity.charged_rightTrace_one_one L (1 : ℂˣ)).1,
    scalarOperations_rightTrace]
  rfl

/-! ### Subfactor planar algebras of depth two and of infinite depth

The functions of even charge on the loops of two vertices joined by two edges and those of winding
number zero are subfactor planar algebras with loop parameter two. -/

/-- In a subfactor planar algebra an ideal which is everything is followed by such ideals. -/
theorem basicIdeal_succ_eq_top {P : Colour → Type*} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) {k : ℕ}
    (hk : O.basicIdeal k = ⊤) : O.basicIdeal (k + 1) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  have hu : O.unit false (k + 1) ∈ O.basicIdeal (k + 1) := by
    rw [PlanarEmbedding.mem_basicIdeal_iff h, towerSingle_unit h, SliceCalculus.idn_succ]
    refine (subfactorCalculus h).cup_mem_through ?_
    rw [← towerSingle_unit h, ← PlanarEmbedding.mem_basicIdeal_iff h, hk]
    exact Submodule.mem_top
  have := (mul_mem_basicIdeal h (y := z) hu).1
  rwa [show O.mul z (O.unit false (k + 1)) = z from
    (boxEquiv h (k + 1)).injective (by rw [boxEquiv_mul, boxEquiv_unit, mul_one])] at this

/-- Functions of even charge: a genuine subfactor planar algebra of depth two. Its ideal is proper
in depth two and everything in depth three. -/
theorem parity_depth_two :
    IsSubfactor parityOperations 2 ∧ parityOperations.basicIdeal 2 ≠ ⊤ ∧
      parityOperations.basicIdeal 3 = ⊤ ∧ parityOperations.HasFiniteDepth := by
  have h := chargeOperations_isSubfactor parity parity_rev
  have h3 : parityOperations.basicIdeal 3 = ⊤ := Submodule.eq_top_iff'.2 fun z => by
    have := (mul_mem_basicIdeal h (y := z) unit_mem_basicIdeal_parity_three).1
    rwa [show parityOperations.mul z (parityOperations.unit false 3) = z from
      (boxEquiv h 3).injective (by rw [boxEquiv_mul, boxEquiv_unit, mul_one])] at this
  exact ⟨h, basicIdeal_parity_two_ne_top, h3, 2, h3⟩

/-- The proper ideal of depth two is not zero: it holds the Jones projection. -/
theorem parity_basicIdeal_two_ne_bot : parityOperations.basicIdeal 2 ≠ ⊥ := by
  have h := chargeOperations_isSubfactor parity parity_rev
  have he : parityOperations.jonesProjection 0 ∈ parityOperations.basicIdeal 2 := by
    refine Submodule.subset_span ⟨parityOperations.unit false 1, parityOperations.unit false 1, ?_⟩
    have hi : parityOperations.incl (parityOperations.unit false 1) =
        parityOperations.unit false 2 := by
      refine (boxEquiv h 2).injective (SubfactorCalculus.EndBox.ext ?_)
      rw [val_boxEquiv, val_boxEquiv]
      simp only [towerSingle_incl h, towerSingle_unit h, SliceCalculus.idn_succ]
    rw [hi]
    refine (boxEquiv h 2).injective ?_
    rw [boxEquiv_mul, boxEquiv_mul, boxEquiv_unit, one_mul, mul_one]
  intro h0
  rw [h0, Submodule.mem_bot] at he
  have ht := rightTrace_incl_mul_jonesProjection h 0 (parityOperations.unit false 1)
  have hz : parityOperations.mul (parityOperations.incl (parityOperations.unit false 1))
      (parityOperations.jonesProjection 0) = 0 :=
    (boxEquiv h 2).injective (by rw [boxEquiv_mul, he, map_zero, mul_zero])
  have hu : parityOperations.rightTrace (parityOperations.unit false 1) = 2 := by
    rw [trace_eq h, towerSingle_unit h, SliceCalculus.idn_succ]
    simp only [SliceCalculus.contract_succ, SliceCalculus.contract_zero]
    rw [SliceCalculus.cap_cup_self _ ((subfactorCalculus h).idn_mem 0) (by omega), map_smul,
      smul_eq_mul]
    erw [(subfactorCalculus h).coeff_unit false]
    rw [mul_one]
    show (((2 : ℝ) : ℂ)) = 2
    norm_num
  rw [hz, hu, trace_eq h, map_zero, map_zero, map_zero] at ht
  norm_num at ht

/-- Functions of winding number zero: a genuine subfactor planar algebra of infinite depth. -/
theorem winding_infinite_depth :
    IsSubfactor windingOperations 2 ∧ ¬ windingOperations.HasFiniteDepth :=
  ⟨chargeOperations_isSubfactor winding winding_rev,
    fun ⟨_, hk⟩ => basicIdeal_winding_ne_top _ hk⟩

/-- Equivalent elements are products `u* u`, so a negative number is not equivalent to itself,
although it is a product `u v = v u`. -/
theorem scalar_not_mvNEquiv_neg_one :
    ¬ Operations.MvNEquiv (⟨fun T x => ((discs T.word).map x).prod, fun z => (starRingEnd ℂ) z⟩ :
      Operations fun _ : Colour => ℂ) (s := false) (n := 1) (-1 : ℂ) (-1 : ℂ) := by
  change ¬ scalarOperations.MvNEquiv (s := false) (n := 1) (-1 : ℂ) (-1 : ℂ)
  rintro ⟨u, hu, -⟩
  rw [scalarOperations_mul] at hu
  have h : ((starRingEnd ℂ) u * u).re = (-1 : ℂ).re := congrArg Complex.re hu
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h
  linarith [Complex.normSq_nonneg u]

open PlanarAlgebraB Subfactor in
/-- A homomorphism from a subfactor planar algebra to that of a Jones tower takes the Jones
projection, times the loop parameter, to the renormalised Jones projection of the tower. -/
theorem map_jonesProjection {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} {δ δ' : ℝ} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
    {tr : B →ₗ[ℂ] ℂ}
    {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
    {Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl}
    {P : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {O : Operations P}
    (h : IsSubfactor O δ') (hJ : IsJonesTower N M T e tr) (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ)
    {Γ : ∀ k, (subfactorCalculus h).EndBox k →ₗ[ℂ] relativeCommutant (T 0) (T k)}
    (hΓ : (subfactorCalculus h).presentation.IsPlanarHom Φ Γ) (m : ℕ) :
    (δ : ℂ) • (Γ (m + 2) (boxEquiv h (m + 2) (O.jonesProjection m)) : B) =
      renormalizedProjection hJ (m + 1) :=
  SharedLemmasB.JonesProjections.map_jonesProjection h hJ hΦ hΓ m

section Idempotents

variable {P : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ}

/-- **The vertices by minimal idempotents, without the involution.** In a subfactor planar algebra
let `N n` be any sets of minimal idempotents of `P (+, n)`, such that there is nothing between them
and the last Jones projection and nothing between two of them, they see every element outside the
ideal, and their traces are not zero. They are the vertices of the principal graph: the number of
edges is the dimension of the space between two idempotents, and the weight is the trace. -/
theorem exists_equiv_graphVertex (h : IsSubfactor O δ) {N : ∀ n, Set (P (false, n))}
    (minimal : ∀ n, ∀ p ∈ N n, O.mul p p = p ∧ p ≠ 0 ∧
      ∀ q, O.mul q q = q → O.mul p q = q → O.mul q p = q → q = 0 ∨ q = p)
    (jones : ∀ m, ∀ p ∈ N (m + 2), ∀ x, O.mul (O.mul p x) (O.jonesProjection m) = 0)
    (disjoint : ∀ n, ∀ p ∈ N n, ∀ q ∈ N n, p ≠ q → ∀ x, O.mul (O.mul p x) q = 0)
    (full : ∀ n, ∀ x ∉ O.basicIdeal n, ∃ p ∈ N n, ∃ y, O.mul (O.mul x y) p ≠ 0)
    (ne_zero : ∀ n, ∀ p ∈ N n, O.rightTrace p ≠ 0) :
    ∃ Φ : (Σ n, N n) ≃ O.GraphVertex, (∀ v, (Φ v).1 = v.1) ∧
      (∀ v, v.1 = 0 → Φ v = (O.principalGraph h).2) ∧
      (∀ n (p : N n) (q : N (n + 1)), (O.principalGraph h).1.adj (Φ ⟨n, p⟩) (Φ ⟨n + 1, q⟩) =
        Module.finrank ℂ (Submodule.span ℂ {z | ∃ x, O.mul (O.mul (O.incl p.1) x) q.1 = z})) ∧
      (∀ v, (O.vertexDim (Φ v) : ℂ) = O.rightTrace v.2.1) ∧
      ∀ n (p : N n) (hp : O.IsMinimalProjection p.1 ∧ p.1 ∉ O.basicIdeal n),
        Φ ⟨n, p⟩ = O.vertexMk p.1 hp := by
  obtain ⟨Φ, h1, h2, h3, -, h4, h5⟩ := FurtherNotions.PrincipalGraph.exists_equiv_graphVertex
    ⟨@minimal, @jones, @disjoint, @full, @ne_zero⟩ h
  exact ⟨Φ, h1, h2, h3, h4, h5⟩

/-- **The graph does not depend on the involution**: if the tangles of a subfactor planar algebra
act in the same way on another one, with an involution of its own, the two have the same vertices,
with the same depths, numbers of edges, weights and distinguished vertex. -/
theorem exists_equiv_graphVertex_of_star {s : ∀ {c : Colour}, P c → P c} {δ' : ℝ}
    (h : IsSubfactor O δ) (h' : IsSubfactor (⟨O.act, s⟩ : Operations P) δ') :
    ∃ Φ : O.GraphVertex ≃ (⟨O.act, s⟩ : Operations P).GraphVertex,
      (∀ v, (Φ v).1 = v.1) ∧ Φ (O.principalGraph h).2 = (principalGraph h').2 ∧
      (∀ v w, (principalGraph h').1.adj (Φ v) (Φ w) = (O.principalGraph h).1.adj v w) ∧
      ∀ v, vertexDim _ (Φ v) = O.vertexDim v := by
  obtain ⟨Φ, h1, h2, h3, h4, h5, -⟩ := FurtherNotions.PrincipalGraph.exists_equiv_graphVertex
    (FurtherNotions.PrincipalGraph.isVertexSystem_rep h) h
  obtain ⟨Ψ, k1, k2, k3, k4, k5, -⟩ := FurtherNotions.PrincipalGraph.exists_equiv_graphVertex
    (O := (⟨O.act, s⟩ : Operations P))
    (N := fun n => Set.range (SharedLemmas.Subfactor.Level.rep h : O.Vertex n → _))
    (by
      obtain ⟨a, b, c, d, e⟩ := FurtherNotions.PrincipalGraph.isVertexSystem_rep h
      exact ⟨a, b, c, d, e⟩) h'
  refine ⟨Φ.symm.trans Ψ, fun v => ?_, ?_, fun v w => ?_, fun v => ?_⟩
  · obtain ⟨v, rfl⟩ := Φ.surjective v
    simp [h1, k1]
  · obtain ⟨v, hv⟩ := Φ.surjective (O.principalGraph h).2
    rw [← hv, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact k2 v ((h1 v).symm.trans (congrArg Sigma.fst hv))
  · obtain ⟨⟨n, p⟩, rfl⟩ := Φ.surjective v
    obtain ⟨⟨m, q⟩, rfl⟩ := Φ.surjective w
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    by_cases hm : m = n + 1
    · subst hm
      exact (k3 n p q).trans (h3 n p q).symm
    by_cases hn : n = m + 1
    · subst hn
      rw [BipartiteMultigraph.adj_comm, BipartiteMultigraph.adj_comm _ (Φ _)]
      exact (k3 m q p).trans (h3 m q p).symm
    rw [h4 _ _ hn hm, k4 _ _ hn hm]
  · obtain ⟨v, rfl⟩ := Φ.surjective v
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact Complex.ofReal_injective ((k5 v).trans (h5 v).symm)

end Idempotents

end ShadedPlanar.Sanity
