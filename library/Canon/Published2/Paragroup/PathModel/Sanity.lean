import Canon.Lemmas.Links2.Paragroup.PathModel
import Canon.Lemmas.Links2.Paragroup.TensorStrings
import Canon.Published2.Paragroup.PathModel
import Canon.Published2.PrincipalPart

/-!
# Tests of the path models of a tower

The strings of a path model are matrix units for all algebras of the tower at once. A path of length
`n` gives a minimal projection of `M n`, whose class is the end of the path, and the edges of the
graph count how often the simple summands of an algebra occur in those of the next one.

The string algebra of a graph is a tower with a path model on that graph. The tensor powers of a
matrix algebra are a tower with a path model on the graph with two vertices that are joined by as
many edges as the matrices have rows, and on no graph with another number of edges.
-/

namespace Published2.Paragroup.PathModelSanity

open StringGraph LambdaLattice Module

variable {V : Type} {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {Γ : StringGraph V} {M : ℕ → StarSubalgebra ℂ 𝔄} {τ : 𝔄 →ₗ[ℂ] ℂ} {e : ℕ → 𝔄}

/-! ### The tower -/

/-- The algebras of a tower with a path model increase. -/
theorem le_succ (P : PathModel Γ M τ e) (n : ℕ) : M n ≤ M (n + 1) := by
  intro x hx
  obtain ⟨y, hy⟩ := EquivLike.surjective (P.equiv n) ⟨x, hx⟩
  have h : (P.equiv (n + 1) (Γ.incl n y) : 𝔄) = x := by rw [P.equiv_incl, hy]
  exact h ▸ (P.equiv (n + 1) (Γ.incl n y)).2

theorem trace_one (P : PathModel Γ M τ e) : τ 1 = 1 := by
  have h := P.trace_equiv 0 1
  rwa [map_one, Γ.levelTrace_one] at h

/-- The Jones projections of the tower are projections. -/
theorem isStarProjection_jones (P : PathModel Γ M τ e) (n : ℕ) : IsStarProjection (e (n + 1)) := by
  rw [← P.equiv_jonesProj]
  change IsStarProjection (P.hom (n + 2) (Γ.jonesProj n))
  exact ⟨by rw [IsIdempotentElem, ← map_mul, Γ.jonesProj_mul_self],
    by rw [IsSelfAdjoint, ← map_star, Γ.star_jonesProj]⟩

/-- The relation of neighbouring Jones projections, with the eigenvalue of the graph. -/
theorem jones_mul_jones_mul_jones (P : PathModel Γ M τ e) (n : ℕ) :
    e (n + 1) * e (n + 2) * e (n + 1) = ((Γ.eigenvalue : ℂ) ^ 2)⁻¹ • e (n + 1) := by
  have h := congrArg (P.hom (n + 3)) (Γ.jonesProj_mul_succ_mul n)
  have h1 : P.hom (n + 3) (Γ.incl (n + 2) (Γ.jonesProj n)) = e (n + 1) :=
    (P.equiv_incl _ _).trans (P.equiv_jonesProj n)
  have h2 : P.hom (n + 3) (Γ.jonesProj (n + 1)) = e (n + 2) := P.equiv_jonesProj (n + 1)
  rwa [map_mul, map_mul, map_smul, h1, h2] at h

/-- The trace of a Jones projection of the tower. -/
theorem trace_jones (P : PathModel Γ M τ e) (n : ℕ) :
    τ (e (n + 1)) = ((Γ.eigenvalue : ℂ) ^ 2)⁻¹ := by
  have h := Γ.levelTrace_incl_mul_jonesProj n 1
  rwa [map_one, one_mul, Γ.levelTrace_one, ← P.trace_equiv, P.equiv_jonesProj, one_div] at h

/-! ### The matrix units -/

/-- A matrix unit of one algebra is the sum of the matrix units of the next one whose paths are
prolonged by an edge. -/
theorem equiv_string_eq_sum (P : PathModel Γ M τ e) {n : ℕ} {v : V} (p q : Γ.Path n v) :
    (P.equiv n (string p q) : 𝔄) = ∑ e : EdgeTo Γ.graph v,
      (P.equiv (n + 1) (string (.snoc e.rev p : Γ.Path (n + 1) _) (.snoc e.rev q)) : 𝔄) := by
  rw [← P.equiv_incl, incl_string]
  exact map_sum (P.hom (n + 1)) _ _

/-- A path gives a minimal projection. -/
theorem isMinimalProjection_string (P : PathModel Γ M τ e) {n : ℕ} {v : V} (p : Γ.Path n v) :
    IsMinimalProjection (M n) (P.equiv n (string p p) : 𝔄) := by
  refine ⟨(P.equiv n _).2, ?_, ?_, ?_⟩
  · change IsStarProjection (P.hom n (string p p))
    exact ⟨by rw [IsIdempotentElem, ← map_mul, string_mul_string, if_pos rfl],
      by rw [IsSelfAdjoint, ← map_star, star_string]⟩
  · exact fun h => string_self_ne_zero p (P.injective_hom n (h.trans (map_zero _).symm))
  · intro x hx
    obtain ⟨y, hy⟩ := EquivLike.surjective (P.equiv n) ⟨x, hx⟩
    obtain rfl : P.hom n y = x := congrArg Subtype.val hy
    have h : P.hom n (string p p) * P.hom n y * P.hom n (string p p) =
        y v p p • P.hom n (string p p) := by
      rw [← map_mul, ← map_mul, string_mul_mul_string, map_smul]
    exact ⟨_, h⟩

/-- The minimal projections of two paths are equivalent exactly when the paths have the same end. -/
theorem projectionEquiv_string_iff (P : PathModel Γ M τ e) {n : ℕ} {v w : V} (p : Γ.Path n v)
    (q : Γ.Path n w) :
    ProjectionEquiv (M n) (P.equiv n (string p p) : 𝔄) (P.equiv n (string q q)) ↔ v = w := by
  change ProjectionEquiv (M n) (P.hom n (string p p)) (P.hom n (string q q)) ↔ v = w
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    by_contra hvw
    obtain ⟨y, hy⟩ := EquivLike.surjective (P.equiv n) ⟨x, hx⟩
    obtain rfl : P.hom n y = x := congrArg Subtype.val hy
    have h3 : P.hom n (string q q) * P.hom n y * P.hom n (string p p) = 0 := by
      rw [← map_mul, ← map_mul, string_mul_mul_string_of_ne (Ne.symm hvw), map_zero]
    have h4 : P.hom n (string p p) = 0 := by
      have h5 : P.hom n (string p p) * P.hom n (string p p) = P.hom n (string p p) := by
        rw [← map_mul, string_mul_string, if_pos rfl]
      calc P.hom n (string p p)
          = star (P.hom n y) * (P.hom n (string q q) * P.hom n y * P.hom n (string p p)) := by
            rw [← h2, ← mul_assoc, ← mul_assoc, ← mul_assoc, h1, mul_assoc (P.hom n _), h1, h5, h5]
        _ = 0 := by rw [h3, mul_zero]
    exact string_self_ne_zero p (P.injective_hom n (h4.trans (map_zero _).symm))
  · rintro rfl
    refine ⟨P.hom n (string q p), (P.equiv n (string q p)).2, ?_, ?_⟩
    · rw [← map_star, ← map_mul, star_string, string_mul_string, if_pos rfl]
    · rw [← map_star, ← map_mul, star_string, string_mul_string, if_pos rfl]

/-- The graph is the Bratteli diagram of the tower: the number of edges between two vertices is the
number of times that one simple summand occurs in the other. -/
theorem multiplicity_string (P : PathModel Γ M τ e) {n : ℕ} {v w : V} (p : Γ.Path n v)
    (q : Γ.Path (n + 1) w) : PrincipalPart.multiplicity (M (n + 1)) (P.equiv n (string p p) : 𝔄)
      (P.equiv (n + 1) (string q q)) = Γ.graph.adj v w := by
  classical
  let a (k : Fin (Γ.graph.adj w v)) : Γ.Path (n + 1) w :=
    .snoc (EdgeTo.rev (⟨w, k⟩ : EdgeTo Γ.graph v)) p
  have ha : Function.Injective a := fun k l h =>
    Fin.cast_injective _ (eq_of_heq (EdgeTo.mk.inj (Path.snoc.inj h).1).2)
  have key (y : Γ.Level (n + 1)) : Γ.incl n (string p p) * (y * string q q) =
      ∑ k, y w (a k) q • string (a k) q := by
    rw [incl_string, Finset.sum_mul]
    refine (Fintype.sum_of_injective (fun k => (⟨w, k⟩ : EdgeTo Γ.graph v)) ?_ _ _ ?_ ?_).symm
    · exact fun k l h => eq_of_heq (EdgeTo.mk.inj h).2
    · intro e he
      have hw : e.source ≠ w := fun h => he (by subst h; exact ⟨e.index, rfl⟩)
      rw [← mul_assoc, string_mul_mul_string_of_ne hw]
    · intro k
      rw [← mul_assoc]
      exact (string_mul_mul_string y (a k) (a k) q q).symm
  let T : (Fin (Γ.graph.adj w v) → ℂ) →ₗ[ℂ] Γ.Level (n + 1) :=
    Fintype.linearCombination ℂ fun k => string (a k) q
  have hT (c : Fin (Γ.graph.adj w v) → ℂ) (k : Fin (Γ.graph.adj w v)) : T c w (a k) q = c k := by
    simp [T, Fintype.linearCombination_apply, Finset.sum_apply, Matrix.sum_apply, string_apply_self,
      Matrix.single_apply, ha.eq_iff]
  have hr : (M (n + 1)).toSubalgebra.toSubmodule.map
      ((LinearMap.mulLeft ℂ (P.hom n (string p p))).comp
        (LinearMap.mulRight ℂ (P.hom (n + 1) (string q q)))) =
      LinearMap.range ((P.hom (n + 1)).toAlgHom.toLinearMap.comp T) := by
    have h (y : Γ.Level (n + 1)) : P.hom n (string p p) * (P.hom (n + 1) y *
        P.hom (n + 1) (string q q)) = P.hom (n + 1) (T fun k => y w (a k) q) := by
      have h1 : P.hom n (string p p) = P.hom (n + 1) (Γ.incl n (string p p)) :=
        (P.equiv_incl n _).symm
      rw [h1, ← map_mul, ← map_mul, key]
      rfl
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := EquivLike.surjective (P.equiv (n + 1)) ⟨x, hx⟩
      obtain rfl : P.hom (n + 1) y = x := congrArg Subtype.val hy
      exact ⟨_, (h y).symm⟩
    · rintro ⟨c, rfl⟩
      refine ⟨P.hom (n + 1) (T c), (P.equiv (n + 1) (T c)).2, (h (T c)).trans ?_⟩
      rw [funext (hT c)]
      rfl
  refine (congrArg (fun S : Submodule ℂ 𝔄 => finrank ℂ S) hr).trans ?_
  rw [LinearMap.finrank_range_of_inj, finrank_fintype_fun_eq_card, Fintype.card_fin,
    Γ.graph.adj_comm]
  refine (P.injective_hom (n + 1)).comp fun c c' h => funext fun k => ?_
  rw [← hT c k, h, hT]

/-! ### Towers with a path model -/

/-- The string algebra of a graph is a tower with a path model on that graph. -/
theorem nonempty_stringAlgebra (Γ : StringGraph V) :
    Nonempty (PathModel Γ (fun n => (Γ.ofLevel n).range) Γ.tr
      fun n => Γ.ofLevel (n + 1) (n.casesOn 0 Γ.jonesProj)) :=
  ⟨.ofHom Γ.ofLevel (fun _ => rfl) Γ.ofLevel_incl (fun _ _ => rfl) fun _ => rfl⟩

/-- The rows of the λ-lattice of the tensor powers of the algebra of `d × d` matrices have path
models on the graph with two vertices and `d` edges. -/
theorem nonempty_tensorLattice (d : ℕ) [NeZero d] (i : ℕ) :
    Nonempty (PathModel (multiEdgeStrings d) (fun n => (tensorLattice d).alg i (i + n))
      (tensorLattice d).tr fun n => (tensorLattice d).e (i + n)) :=
  ⟨.ofHom (MultiEdge.hom d i) (MultiEdge.range_hom i) (MultiEdge.hom_incl i)
    (MultiEdge.tr_hom i) (MultiEdge.hom_jonesProj i)⟩

/-- They have no path model on a graph with two vertices and another number of edges. -/
theorem isEmpty_tensorLattice {d m : ℕ} [NeZero d] [NeZero m] (h : m ≠ d) (i : ℕ) :
    IsEmpty (PathModel (multiEdgeStrings m) (fun n => (tensorLattice d).alg i (i + n))
      (tensorLattice d).tr fun n => (tensorLattice d).e (i + n)) := by
  refine ⟨fun P => h ?_⟩
  have h1 := (trace_jones P 0).symm.trans ((tensorLattice d).tr_e (j := i + 1) (by omega))
  have h2 : ((m : ℝ) : ℂ) ^ 2 = ((d : ℝ) : ℂ) ^ 2 := by
    rw [inv_pow] at h1
    exact inv_injective h1
  exact Nat.pow_left_injective two_ne_zero (by exact_mod_cast h2)

/-- For a row of a λ-lattice the law on the trace follows from the other laws. -/
theorem nonempty_iff (L : LambdaLattice 𝔄) (i : ℕ) :
    Nonempty (PathModel Γ (fun n => L.alg i (i + n)) L.tr fun n => L.e (i + n)) ↔
      ∃ f : ∀ n, Γ.Level n ≃⋆ₐ[ℂ] L.alg i (i + n),
        (∀ n x, (f (n + 1) (Γ.incl n x) : 𝔄) = f n x) ∧
          ∀ n, (f (n + 2) (Γ.jonesProj n) : 𝔄) = L.e (i + (n + 1)) := by
  constructor
  · exact fun ⟨P⟩ => ⟨P.equiv, P.equiv_incl, P.equiv_jonesProj⟩
  · rintro ⟨f, h1, h2⟩
    let g (n : ℕ) : Γ.Level n →⋆ₐ[ℂ] 𝔄 := (L.alg i (i + n)).subtype.comp (f n : _ →⋆ₐ[ℂ] _)
    have h0 : Function.Injective (g 0) := Subtype.val_injective.comp (EquivLike.injective (f 0))
    have hg (n : ℕ) : (g n).range ≤ L.alg i (i + n) := by
      rintro _ ⟨x, rfl⟩
      exact (f n x).2
    exact ⟨⟨f, h1, StringGraph.tr_eq_levelTrace g h0 hg h1 h2, h2⟩⟩

end Published2.Paragroup.PathModelSanity
