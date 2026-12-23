/-
Tests for the grading of the connected Jacobi diagrams and of Vogel's algebra.
-/
import Canon.Published3.Jacobi.VogelGrading
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.TensorColours.Gaussian
import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.Jacobi.VogelDegree
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Tests for `Published3.Jacobi.connDegreePart` and `Published3.Jacobi.lambdaDegreePart`

The parts of given degree are independent and their sum is the span of all connected diagrams; the
tripod has degree two, the theta graph degree one, and there is no connected diagram without
vertices.  The parts of Vogel's algebra make it a graded algebra, with the multiples of the unit in
degree zero, the triangle `t` in degree one and the ladder `x_k` in degree `k`.
-/

noncomputable section

namespace Published3.Jacobi

open _root_.Jacobi

section Connected

variable (R : Type*) [CommRing R] (L : Type*) [DecidableEq L]

/-- A connected graph with `m` trivalent vertices, on any set of vertices, has degree
`(m + #L) / 2`. -/
theorem cls_mem_connDegreePart {V : Type*} [Fintype V] {D : Diagram V L} (hD : D.Connected)
    {n : ℕ} (h : Fintype.card V + Nat.card L = 2 * n) : D.cls R ∈ connDegreePart R L n :=
  Submodule.subset_span ⟨_, _, hD.relabel _, h, rfl⟩

/-- The number of trivalent vertices of the diagrams of degree `n` is `2 n` minus the number of
legs. -/
theorem connDegreePart_le_trivalentPart (n : ℕ) :
    connDegreePart R L n ≤ Space.trivalentPart R L (2 * n - Nat.card L) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, D, -, h, rfl⟩
  have hm : m = 2 * n - Nat.card L := by omega
  subst hm
  exact Space.of_mem_trivalentPart R _ D

/-- There are no diagrams of degree `n` when there are more than `2 n` legs. -/
theorem connDegreePart_eq_bot {n : ℕ} (h : 2 * n < Nat.card L) : connDegreePart R L n = ⊥ := by
  refine le_bot_iff.mp (Submodule.span_le.mpr ?_)
  rintro _ ⟨m, D, -, hm, rfl⟩
  omega

/-- The parts of different degrees are independent. -/
theorem iSupIndep_connDegreePart : iSupIndep (connDegreePart R L) := by
  intro n
  rw [Submodule.disjoint_def]
  intro x hx hx'
  rcases lt_or_ge (2 * n) (Nat.card L) with hn | hn
  · rwa [connDegreePart_eq_bot R L hn, Submodule.mem_bot] at hx
  rw [← Space.vertexProj_of_mem R _ (connDegreePart_le_trivalentPart R L n hx)]
  have key : ⨆ j, ⨆ (_ : j ≠ n), connDegreePart R L j ≤
      LinearMap.ker (Space.vertexProj R L (2 * n - Nat.card L)) := by
    refine iSup₂_le fun j hj y hy => ?_
    rcases lt_or_ge (2 * j) (Nat.card L) with h | h
    · rw [connDegreePart_eq_bot R L h, Submodule.mem_bot] at hy
      rw [hy]
      exact Submodule.zero_mem _
    · exact Space.vertexProj_of_mem_ne R (by omega) (connDegreePart_le_trivalentPart R L j hy)
  exact key hx'

/-- The sum of the parts is the span of all connected diagrams: the number of vertices of a graph
is even. -/
theorem iSup_connDegreePart (k : ℕ) :
    ⨆ n, connDegreePart R (Fin k) n = connSubmodule R (Fin k) := by
  refine le_antisymm (iSup_le fun n => Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨m, D, hD, -, rfl⟩
    exact Submodule.subset_span ⟨m, D, hD, rfl⟩
  · rintro _ ⟨m, D, hD, rfl⟩
    obtain ⟨n, hn⟩ := even_card_vertices_add_legs D
    rw [Fintype.card_fin, Fintype.card_fin] at hn
    refine Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨m, D, hD, ?_, rfl⟩)
    rw [Nat.card_fin]
    omega

/-- The theta graph, two vertices joined by three edges, has degree one, and its class is not
zero over a field of characteristic zero. -/
theorem theta_mem_connDegreePart (k : Type*) [Field k] [CharZero k] :
    Diagram.theta.cls k ∈ connDegreePart k Empty 1 ∧ Diagram.theta.cls k ≠ 0 :=
  ⟨cls_mem_connDegreePart k Empty Diagram.theta_connected (by simp), cls_theta_ne_zero k⟩

/-- There is no connected trivalent graph without vertices: the empty graph is not connected. -/
theorem connDegreePart_empty_zero : connDegreePart R Empty 0 = ⊥ := by
  refine le_bot_iff.mp (Submodule.span_le.mpr ?_)
  rintro _ ⟨m, D, hD, hm, rfl⟩
  obtain rfl : m = 0 := by omega
  exact isEmptyElim hD.1.some

/-- The tripod, one trivalent vertex with three legs, has degree two and no other degree. -/
theorem tripod_mem_connDegreePart_iff (n : ℕ) :
    Diagram.tripod.cls ℚ ∈ connDegreePart ℚ (Fin 3) n ↔ n = 2 := by
  have h2 : Diagram.tripod.cls ℚ ∈ connDegreePart ℚ (Fin 3) 2 :=
    cls_mem_connDegreePart ℚ (Fin 3) Diagram.tripod_connected (by simp)
  refine ⟨fun h => ?_, fun h => h ▸ h2⟩
  by_contra hn
  exact cls_tripod_ne_zero ℚ
    (Submodule.disjoint_def.mp ((iSupIndep_connDegreePart ℚ (Fin 3)).pairwiseDisjoint hn) _ h h2)

end Connected

/-! ### Vogel's algebra -/

/-- The degree `d` of an element of Vogel's algebra is counted by its trivalent vertices, which are
`2 d + 1` in number. -/
theorem lambdaDegreePart_eq_degreePart (d : ℕ) : lambdaDegreePart d = Lambda.degreePart d := by
  have h : connDegreePart ℚ (Fin 3) (d + 2) = Space.connTrivalentPart ℚ (Fin 3) (2 * d + 1) := by
    refine congrArg (Submodule.span ℚ) (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨m, D, hD, hm, rfl⟩
      obtain rfl : m = 2 * d + 1 := by
        rw [Nat.card_fin] at hm
        omega
      exact ⟨D, hD, rfl⟩
    · rintro ⟨D, hD, rfl⟩
      exact ⟨_, D, hD, by rw [Nat.card_fin]; omega, rfl⟩
  rw [lambdaDegreePart, h, Lambda.degreePart]

/-- Vogel's algebra is graded: the unit has degree zero, and the degree is additive under the
product. -/
theorem gradedMonoid_lambdaDegreePart : SetLike.GradedMonoid lambdaDegreePart where
  one_mem := by
    rw [lambdaDegreePart_eq_degreePart]
    exact Lambda.one_mem_degreePart
  mul_mem i j x y hx hy := by
    rw [lambdaDegreePart_eq_degreePart] at hx hy ⊢
    exact Lambda.mul_mem_degreePart hx hy

/-- The part of degree zero consists of the multiples of the unit: a connected graph with one
trivalent vertex and three legs is the tripod or its mirror image. -/
theorem lambdaDegreePart_zero : lambdaDegreePart 0 = Submodule.span ℚ {1} := by
  refine le_antisymm (fun u hu => ?_) ?_
  · have h : Lambda.val u ∈ (Submodule.span ℚ {(1 : Lambda)}).map Lambda.val := by
      refine Submodule.span_le.mpr ?_ hu
      rintro _ ⟨m, D, hD, hm, rfl⟩
      obtain rfl : m = 1 := by
        rw [Nat.card_fin] at hm
        omega
      choose q hq using hD.legsOnVertices
      have hinj : Function.Injective fun l => (q l).2 := fun a b hab =>
        Sum.inr_injective (D.pair.injective (by
          rw [hq, hq, show q a = q b from Prod.ext (Subsingleton.elim _ _) hab]))
      let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
      have hσ : ∀ l, D.pair (Sum.inr l) = Sum.inl (0, σ l) := fun l => by
        rw [hq]
        exact congrArg Sum.inl (Prod.ext (Subsingleton.elim _ _) rfl)
      have hσ' : ∀ i, D.pair (Sum.inl (0, i)) = Sum.inr (σ.symm i) := fun i => by
        rw [D.pair_eq_iff, hσ, Equiv.apply_symm_apply]
      have e : D = Diagram.tripod.relabelLegs σ.symm := by
        ext x
        rcases x with ⟨v, i⟩ | l
        · rw [Subsingleton.elim v 0, hσ', Diagram.relabelLegs_pair_inl]
          rfl
        · rw [hσ]
          nth_rewrite 2 [← σ.symm_apply_apply l]
          rw [Diagram.relabelLegs_pair_inr]
          rfl
      rw [e, ← Space.relabelLegs_of, ← Diagram.cls_fin]
      refine ⟨Equiv.Perm.sign σ.symm • 1, ?_, ?_⟩
      · rw [Units.smul_def]
        exact zsmul_mem (Submodule.mem_span_singleton_self _) _
      · rw [Units.smul_def, map_zsmul, ← Units.smul_def]
        exact (Lambda.relabelLegs_val 1 _).symm
    obtain ⟨w, hw, hwu⟩ := h
    exact Lambda.val_injective hwu ▸ hw
  · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    exact gradedMonoid_lambdaDegreePart.one_mem

/-- The element `t` has degree one. -/
theorem vogelT_mem_lambdaDegreePart (t : Lambda) (ht : Lambda.val t = vogelT) :
    t ∈ lambdaDegreePart 1 := by
  rw [lambdaDegreePart_eq_degreePart, show t = Lambda.T from Lambda.val_injective ht]
  exact Lambda.T_mem_degreePart

/-- The element `x_k` has degree `k`. -/
theorem vogelX_mem_lambdaDegreePart (k : ℕ) (x : Lambda) (hx : Lambda.val x = vogelX k) :
    x ∈ lambdaDegreePart k := by
  rw [lambdaDegreePart_eq_degreePart, show x = Lambda.X k from Lambda.val_injective hx]
  exact Lambda.X_mem_degreePart k

/-- The projection of the space of diagrams with three legs onto the diagrams with `2 d + 1`
trivalent vertices carries the elements of Vogel's algebra to elements of degree `d`. -/
theorem exists_mem_lambdaDegreePart (u : Lambda) (d : ℕ) :
    ∃ w ∈ lambdaDegreePart d, Lambda.val w =
      Space.vertexProj ℚ (Fin 3) (2 * d + 1) (Lambda.val u) := by
  have h1 : Space.vertexProj ℚ (Fin 3) (2 * d + 1) (Lambda.val u) ∈
      connDegreePart ℚ (Fin 3) (d + 2) := by
    refine Submodule.span_induction
      (p := fun z _ => Space.vertexProj ℚ (Fin 3) (2 * d + 1) z ∈
        connDegreePart ℚ (Fin 3) (d + 2)) ?_ ?_ ?_ ?_ (Lambda.val_mem_conn u)
    · rintro _ ⟨m, D, hD, rfl⟩
      rw [Space.vertexProj_of]
      split_ifs with h
      · exact Submodule.subset_span ⟨m, D, hD, by rw [Nat.card_fin]; omega, rfl⟩
      · exact Submodule.zero_mem _
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ r ha
  have h2 : ∀ σ : Equiv.Perm (Fin 3), (Space.relabelLegs ℚ σ).comp
      (Space.vertexProj ℚ (Fin 3) (2 * d + 1)) =
        (Space.vertexProj ℚ (Fin 3) (2 * d + 1)).comp (Space.relabelLegs ℚ σ) := fun σ =>
    Space.hom_ext fun n D => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Space.relabelLegs_of, Space.vertexProj_of,
        Space.vertexProj_of]
      split_ifs
      · rw [Space.relabelLegs_of]
      · rw [map_zero]
  refine ⟨⟨_, (iSup_connDegreePart ℚ 3).le (Submodule.mem_iSup_of_mem _ h1), fun σ => ?_⟩, h1, rfl⟩
  have h3 := LinearMap.congr_fun (h2 σ) (Lambda.val u)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Lambda.relabelLegs_val, Units.smul_def,
    map_zsmul] at h3
  exact h3

/-- An element of the space of diagrams with three legs is the sum of its parts with `2 d + 1`
trivalent vertices. -/
theorem exists_eq_sum_vertexProj (x : Space ℚ (Fin 3)) : ∃ N : ℕ, ∀ M, N ≤ M →
    x = ∑ d ∈ Finset.range M, Space.vertexProj ℚ (Fin 3) (2 * d + 1) x := by
  induction x using Space.induction_on with
  | h0 => exact ⟨0, fun M _ => by simp⟩
  | hof n D =>
    obtain ⟨r, hr⟩ := even_card_vertices_add_legs D
    rw [Fintype.card_fin, Fintype.card_fin] at hr
    refine ⟨n, fun M hM => ?_⟩
    rw [Finset.sum_eq_single (r - 2)]
    · rw [Space.vertexProj_of, if_pos (by omega)]
    · intro j _ hj
      rw [Space.vertexProj_of, if_neg (by omega)]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  | hadd x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    refine ⟨max N N', fun M hM => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [← hN M (le_of_max_le_left hM), ← hN' M (le_of_max_le_right hM)]
  | hsmul r x hx =>
    obtain ⟨N, hN⟩ := hx
    refine ⟨N, fun M hM => ?_⟩
    simp only [map_smul, ← Finset.smul_sum]
    rw [← hN M hM]

/-- Every element of Vogel's algebra is in exactly one way a finite sum of elements of the
parts. -/
theorem isInternal_lambdaDegreePart : DirectSum.IsInternal lambdaDegreePart := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun d => ?_, Submodule.eq_top_iff'.mpr fun u => ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    refine Lambda.val_injective ?_
    rw [map_zero]
    have key : ⨆ j, ⨆ (_ : j ≠ d), lambdaDegreePart j ≤
        (⨆ n, ⨆ (_ : n ≠ d + 2), connDegreePart ℚ (Fin 3) n).comap Lambda.val :=
      iSup₂_le fun j hj y hy => Submodule.mem_iSup_of_mem (j + 2)
        (Submodule.mem_iSup_of_mem (by omega) hy)
    exact Submodule.disjoint_def.mp (iSupIndep_connDegreePart ℚ (Fin 3) (d + 2)) _ hx (key hx')
  · choose w hw hval using exists_mem_lambdaDegreePart u
    obtain ⟨N, hN⟩ := exists_eq_sum_vertexProj (Lambda.val u)
    have h : u = ∑ d ∈ Finset.range N, w d := Lambda.val_injective (by
      rw [map_sum]
      exact (hN N le_rfl).trans (Finset.sum_congr rfl fun d _ => (hval d).symm))
    rw [h]
    exact Submodule.sum_mem _ fun d _ => Submodule.mem_iSup_of_mem d (hw d)

end Published3.Jacobi

end
