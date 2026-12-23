import Canon.Lemmas.Links5.Connection.StringFactor
import Canon.Lemmas.Published5.ParallelGraph
import Canon.Lemmas.Published5.StringAlgebra
import Canon.Published5.OpenStrings.Sanity
import Canon.Published5.StringAlgebra

/-!
# Tests for string algebras

* The strings lie in the algebra, and it is the smallest von Neumann algebra that contains them.
* Every pair of paths with the same length and the same end is a string.
* Values: products, adjoints and traces of strings.
* The vacuum gives a faithful trace.
* The algebra is a hyperfinite factor, and of type II₁ if the norm of the graph is larger than `1`.
* Examples: two vertices with two edges, and with one edge, where the algebra consists of the
  scalars.
-/

namespace Published5.StringAlgebraSanity

open Filter OpenStringsSanity PathSystem VonNeumannAlgebra
open scoped InnerProductSpace Matrix

variable {L : PointedGraph} {n : ℕ} {w : L.Vertex}

/-- The strings lie in the string algebra. -/
theorem toCLM_mem (a : L.Strings) : toCLM a ∈ L.stringAlgebra :=
  PointedGraph.toCLM_mem a

/-- A combination of strings as an element of the string algebra. -/
noncomputable def string (a : L.Strings) : L.stringAlgebra.toStarSubalgebra :=
  ⟨toCLM a, toCLM_mem a⟩

/-- Every combination `a` of strings has an element of the string algebra that takes the vector of
each `b` to that of the product `a b`. -/
theorem exists_apply_vector_eq (a : L.Strings) :
    ∃ x ∈ L.stringAlgebra, ∀ b : L.Strings, x (vector b) = vector (comp a b) :=
  ⟨toCLM a, toCLM_mem a, toCLM_vector a⟩

/-- The string algebra is the smallest von Neumann algebra that contains the strings. -/
theorem stringAlgebra_le {M : VonNeumannAlgebra L.paths.Space} (h : ∀ a : L.Strings, toCLM a ∈ M) :
    L.stringAlgebra ≤ M :=
  VonNeumannAlgebra.generated_le (Set.range_subset_iff.2 h)

/-- The vacuum is separating: no element of the string algebra but `0` maps it to `0`. So the trace
below is faithful. -/
theorem eq_of_apply_vacuum {x y : L.stringAlgebra.toStarSubalgebra}
    (h : x.1 L.vacuum = y.1 L.vacuum) : x = y :=
  Subtype.ext (L.isCyclicSeparating.ext x.2 y.2 h)

/-- Existence. Every pair of paths with the same length and the same end is a string, and it is not
zero in the string algebra. -/
theorem exists_string (ξ η : L.Path n w) :
    ∃ x : L.Strings, IsOpenString (R := L.paths) x ξ η ∧ string x ≠ 0 := by
  obtain ⟨x, hx, h⟩ := exists_openString_ne_zero (R := L.paths) ξ η
  exact ⟨x, hx, fun h0 => h ((PointedGraph.toCLM_vacuum x).symm.trans
    (congrArg (fun y => y.1 L.vacuum) h0))⟩

/-- Value. The product of the strings `(ξ, η)` and `(ξ', η')` of the same length and with the same
end is `(ξ, η')` if `η = ξ'`, and otherwise `0`. -/
theorem string_mul {x y z : L.Strings} {ξ η ξ' η' : L.Path n w}
    (hx : IsOpenString (R := L.paths) x ξ η)
    (hy : IsOpenString (R := L.paths) y ξ' η') (hz : IsOpenString (R := L.paths) z ξ η') :
    string x * string y = if η = ξ' then string z else 0 := by
  have h : Links5.StartsAt n (comp x y) := hx.startsAt.comp hy.startsAt
  refine eq_of_apply_vacuum ((congrArg (toCLM x) (PointedGraph.toCLM_vacuum y)).trans ?_)
  rw [toCLM_vector, ← Links5.ofLevel_eq_vector h]
  have h1 : (comp x y).1 n = Pi.single w (Matrix.single ξ η 1 * Matrix.single ξ' η' 1) :=
    funext fun v => by
      refine (congrArg₂ (fun A B => A v * B v) hx.1 hy.1).trans ?_
      obtain rfl | hv := eq_or_ne v w
      · rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hv, Matrix.zero_mul]
  rw [h1]
  split_ifs with h2
  · subst h2
    rw [Matrix.single_mul_single_same, one_mul, ← hz.vector_eq]
    exact (PointedGraph.toCLM_vacuum z).symm
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h2, Pi.single_zero, map_zero]
    rfl

/-- Value. The adjoint of the string `(ξ, η)` is `(η, ξ)`. -/
theorem star_string {x y : L.Strings} {ξ η : L.Path n w} (hx : IsOpenString (R := L.paths) x ξ η)
    (hy : IsOpenString (R := L.paths) y η ξ) : star (string x) = string y := by
  rw [string, PointedGraph.star_toCLM]
  refine eq_of_apply_vacuum ((PointedGraph.toCLM_vacuum _).trans
    (Eq.trans ?_ (PointedGraph.toCLM_vacuum y).symm))
  have h : Links5.StartsAt n (dagger x) := fun m hm v =>
    (Matrix.mul_one _).trans <| (congrArg Matrix.conjTranspose ((hx.2 m hm v).trans
      (Matrix.one_mul _))).trans <| (amplify_conjTranspose (x.1 m) v).trans (Matrix.one_mul _).symm
  rw [← Links5.ofLevel_eq_vector h, hy.vector_eq]
  refine congrArg _ (funext fun v => ?_)
  show (x.1 n v)ᴴ = _
  rw [hx.1]
  obtain rfl | hv := eq_or_ne v w
  · rw [Pi.single_eq_same, Pi.single_eq_same, Matrix.conjTranspose_single, star_one]
  · rw [Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hv, Matrix.conjTranspose_zero]

/-- Value. The trace of the string `(ξ, ξ)` is the weight of its end, divided by a power of the norm
of the graph, and that of `(ξ, η)` with `ξ ≠ η` is `0`. -/
theorem inner_vacuum_string {x : L.Strings} {ξ η : L.Path n w}
    (hx : IsOpenString (R := L.paths) x ξ η) :
    ⟪L.vacuum, (string x).1 L.vacuum⟫_ℂ = if ξ = η then L.weight w / L.norm ^ n else 0 := by
  have h : Links5.StartsAt n (PathSystem.id L.paths) := fun m _ v =>
    congrArg (1 * ·) (amplify_one (P := L.Path m) (E := L.Edge) v).symm
  refine (congrArg (⟪L.vacuum, ·⟫_ℂ) (PointedGraph.toCLM_vacuum x)).trans ?_
  refine (inner_vector_of_le h hx.startsAt).trans ?_
  rw [hx.1, PointedGraph.stringTrace_apply, Finset.sum_eq_single_of_mem w (Finset.mem_univ w)
    fun v _ hv => by rw [Pi.single_eq_of_ne hv, Matrix.mul_zero, Matrix.trace_zero, mul_zero],
    Pi.single_eq_same]
  have h1 : ((PathSystem.id L.paths).1 n w)ᴴ * Matrix.single ξ η 1 = Matrix.single ξ η 1 :=
    (congrArg (· * Matrix.single ξ η 1) Matrix.conjTranspose_one).trans (Matrix.one_mul _)
  rw [h1]
  split_ifs with h2
  · rw [h2, Matrix.trace_single_eq_same, mul_one, inv_pow, div_eq_inv_mul]
    push_cast
    rfl
  · rw [Matrix.trace_single_eq_of_ne _ _ _ h2, mul_zero, mul_zero, Complex.ofReal_zero]

/-- The state of the vacuum is a trace on the string algebra. -/
theorem inner_vacuum_mul_comm (x y : L.stringAlgebra.toStarSubalgebra) :
    ⟪L.vacuum, (x * y).1 L.vacuum⟫_ℂ = ⟪L.vacuum, (y * x).1 L.vacuum⟫_ℂ :=
  PointedGraph.inner_vacuum_apply_comm x.1 x.2 y.1 y.2

/-- The string algebra is a factor. -/
theorem isFactor_stringAlgebra (L : PointedGraph) : L.stringAlgebra.IsFactor :=
  Links5.isFactor_stringAlgebra L

/-- The string algebra is hyperfinite. -/
theorem isHyperfiniteB_stringAlgebra (L : PointedGraph) : L.stringAlgebra.IsHyperfiniteB :=
  Links5.isHyperfiniteB_stringAlgebra L

/-- If the norm of the graph is larger than `1`, the string algebra has type II₁. -/
theorem isTypeIIOne_stringAlgebra (h : 1 < L.norm) : L.stringAlgebra.IsTypeIIOne :=
  Links5.isTypeIIOne_stringAlgebra L h

/-- Example. The string algebra of two vertices that are joined by two edges is the hyperfinite
factor of type II₁. -/
theorem isTypeIIOne_parallelGraph : (parallelGraph 2).stringAlgebra.IsFactor ∧
    (parallelGraph 2).stringAlgebra.IsHyperfiniteB ∧ (parallelGraph 2).stringAlgebra.IsTypeIIOne :=
  ⟨isFactor_stringAlgebra _, isHyperfiniteB_stringAlgebra _,
    isTypeIIOne_stringAlgebra (show (1 : ℝ) < (2 : ℕ) by norm_num)⟩

/-- A single edge has at most one path of every length. -/
theorem subsingleton_path : ∀ n, Subsingleton (Σ w, (parallelGraph 1).Path n w)
  | 0 => ⟨fun ⟨_, ⟨rfl⟩⟩ ⟨_, ⟨rfl⟩⟩ => rfl⟩
  | n + 1 => ⟨fun ⟨w, v, p, e⟩ ⟨w', v', p', e'⟩ => by
      obtain ⟨rfl, h⟩ := Sigma.mk.inj ((subsingleton_path n).elim ⟨v, p⟩ ⟨v', p'⟩)
      obtain rfl := eq_of_heq h
      obtain rfl : w = w' := (Bool.eq_not.2 e.2.symm).trans (Bool.eq_not.2 e'.2.symm).symm
      obtain rfl : e = e' := Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)
      rfl⟩

/-- Example. The string algebra of a single edge consists of the scalars. -/
theorem exists_eq_smul_parallelGraph (x : (parallelGraph 1).stringAlgebra.toStarSubalgebra) :
    ∃ c : ℂ, x = c • 1 := by
  have h1 (a b : (parallelGraph 1).Strings) : toCLM a * toCLM b = toCLM b * toCLM a := by
    refine (toCLM_comp a b).symm.trans (Eq.trans (congrArg _ (Subtype.ext ?_)) (toCLM_comp b a))
    funext n w
    ext p q
    have h (r : (parallelGraph 1).Path n w) : r = p :=
      eq_of_heq (Sigma.mk.inj ((subsingleton_path n).elim ⟨w, r⟩ ⟨w, p⟩)).2
    obtain rfl := h q
    exact Finset.sum_congr rfl fun r _ => by rw [h r, mul_comm]
  have h2 := stringAlgebra_le (M := (parallelGraph 1).stringAlgebra.commutant) fun a =>
    mem_commutant_generated_iff.2 (by
      rintro _ ⟨b, rfl⟩
      exact ⟨h1 b a, by rw [ContinuousLinearMap.star_eq_adjoint, adjoint_toCLM, h1]⟩)
  obtain ⟨c, hc⟩ := (isFactor_stringAlgebra (parallelGraph 1)).inter_commutant.le ⟨x.2, h2 x.2⟩
  exact ⟨c, Subtype.ext (hc.symm.trans (Algebra.algebraMap_eq_smul_one c))⟩

end Published5.StringAlgebraSanity
