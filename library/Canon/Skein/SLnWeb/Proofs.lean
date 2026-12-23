import Canon.Skein.SLnWeb.Statements
import Canon.Lemmas.Skein.SLnWeb.WebTrace
import Canon.Lemmas.InvariantTheory.InvariantFunctions
import Canon.Lemmas.InvariantTheory.TraceKernel
import Canon.Lemmas.Skein.GraphResolution.LoopRelations
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The trace map of webs and the coordinate ring of the character variety

The traces of webs do not depend on the paths to the base point and span the invariant regular
functions on `Hom(π₁(X), SL_n)`; they define a surjective homomorphism on the skein algebra of
graphs, whose kernel is the nilradical.

## Main results

* `Skein.SLnWeb.span_webTrace_eq_characterRing_proved`: traces of webs span.
* `Skein.SLnWeb.exists_traceHom_surjective_proved`: the trace homomorphism is onto.
* `Skein.SLnWeb.exists_equiv_characterRing_proved`: the `χ_g` generate, and the skein algebra
  modulo nilpotents.
-/

universe u v

open scoped MatrixGroups

noncomputable section

namespace Skein.SLnWeb

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X}

/-- A path from the base point to each point of the space. -/
def basePathChoice : ∀ x : X, Path.Homotopic.Quotient x₀ x :=
  fun x => Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)

variable {n : ℕ} in
/-- The trace homomorphism is surjective: the trace functions generate the invariants. -/
theorem traceHom_surjective (K : Type v) [Field K] [IsAlgClosed K] [CharZero K] (hn : 1 ≤ n)
    [Group.FG (FundamentalGroup.Concat X x₀)] :
    Function.Surjective (traceHom K n (basePathChoice (X := X) (x₀ := x₀))) := by
  intro f
  have : NeZero n := ⟨by omega⟩
  have hf := InvariantTheory.mem_adjoin_trace_of_invariant_function f.2.1 f.2.2
  have hle : Algebra.adjoin K (Set.range fun (g : FundamentalGroup.Concat X x₀)
      (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) =>
        (ρ g : Matrix (Fin n) (Fin n) K).trace) ≤
      (graphHom (K := K) (n := n) (basePathChoice (X := X) (x₀ := x₀))).range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨GraphSkeinAlgebra.loop X K n g,
      congrArg Subtype.val (traceHom_loop basePathChoice g)⟩
  obtain ⟨a, ha⟩ := hle hf
  exact ⟨a, Subtype.ext ha⟩

variable {n : ℕ} in
/-- The kernel of the trace homomorphism is the nilradical. -/
theorem ker_traceHom (K : Type v) [Field K] [IsAlgClosed K] [CharZero K] (hn : 1 ≤ n)
    [Group.FG (FundamentalGroup.Concat X x₀)] :
    RingHom.ker (traceHom K n (basePathChoice (X := X) (x₀ := x₀))) =
      nilradical (GraphSkeinAlgebra X K n) := by
  refine le_antisymm (fun a ha => ?_) fun a ha => ?_
  · have htop := GraphSkeinAlgebra.adjoin_range_loopGraph_eq_top (X := X) (n := n) (x₀ := x₀) K hn
    have htop := AlgHom.range_eq_top _ |>.1 ((Algebra.adjoin_range_eq_range_aeval K
      (GraphSkeinAlgebra.loop X K n (x₀ := x₀))).symm.trans htop)
    obtain ⟨P, rfl⟩ := htop a
    have : NeZero n := ⟨by omega⟩
    refine mem_nilradical.2 (InvariantTheory.isNilpotent_aeval_of_forall_trace
      (GraphSkeinAlgebra.loop X K n) (GraphSkeinAlgebra.loopGraph_mul_comm K)
      (GraphSkeinAlgebra.of_loopGraph_one K x₀) (fun w => ?_) (fun g => ?_) fun ρ => ?_)
    · simp only [zsmul_eq_mul]
      exact GraphSkeinAlgebra.sum_sign_permTrace_loop_eq_zero K hn w
    · simp only [zsmul_eq_mul]
      exact GraphSkeinAlgebra.altTrace_loop_const K g
    have h0 : ((Pi.evalAlgHom K (fun _ => K) ρ).comp
        (graphHom (basePathChoice (X := X) (x₀ := x₀))))
          (MvPolynomial.aeval (GraphSkeinAlgebra.loop X K n) P) = 0 :=
      congrFun (congrArg Subtype.val (RingHom.mem_ker.1 ha)) ρ
    refine Eq.trans ?_ ((MvPolynomial.comp_aeval_apply (GraphSkeinAlgebra.loop X K n)
      ((Pi.evalAlgHom K (fun _ => K) ρ).comp (graphHom (basePathChoice (X := X) (x₀ := x₀))))
      P).symm.trans h0)
    refine congrArg (fun t => MvPolynomial.aeval (R := K) t P) (funext fun g => ?_)
    exact (congrFun (congrArg Subtype.val
      (traceHom_loop (K := K) (basePathChoice (X := X) (x₀ := x₀)) g)) ρ).symm
  · obtain ⟨m, hm⟩ := mem_nilradical.1 ha
    refine RingHom.mem_ker.2 (Subtype.ext (funext fun ρ => ?_))
    have h : (traceHom K n (basePathChoice (X := X) (x₀ := x₀)) a).1 ρ ^ m = 0 := by
      rw [← Pi.pow_apply, ← SubmonoidClass.coe_pow, ← map_pow, hm, map_zero]
      rfl
    exact eq_zero_of_pow_eq_zero h

variable [Group.FG (FundamentalGroup.Concat X x₀)] {n : ℕ}

set_option linter.unusedSectionVars false in
/-- The traces of webs do not depend on the paths and span the coordinate ring.

Route: as in the source, a web evaluates by contracting its source and sink tensors with the images
of the loops through the base point (`webTrace_eq_evalMap`, which also gives independence of the
paths), its value is an invariant regular function (Theorem 3.6, `traceHom`), and loops give the
trace functions (`traceHom_loop`).  The source reads the spanning off the isomorphism of Theorem
3.7, of which only the surjectivity is needed (`traceHom_surjective`), by Procesi's first
fundamental theorem (`InvariantTheory.mem_adjoin_trace_of_invariant_function`).  Complete
reducibility (`InvariantTheory.exists_perm_lift`) takes the place of the Reynolds operators.
Departure: that loops generate the skein algebra, Proposition 3.5(3), is not used, as loops are
webs. -/
theorem span_webTrace_eq_characterRing_proved (hn : 2 ≤ n) :
    (∀ (D : GraphRep X n) (α β : D.BasePaths x₀),
        (D.webTrace α : (FundamentalGroup.Concat X x₀ →* SL(n, ℂ)) → ℂ) = D.webTrace β) ∧
      Submodule.span ℂ (Set.range fun p : Σ D : GraphRep X n, D.BasePaths x₀ =>
          (p.1.webTrace p.2 : (FundamentalGroup.Concat X x₀ →* SL(n, ℂ)) → ℂ)) =
        Subalgebra.toSubmodule (characterRing ℂ n (FundamentalGroup.Concat X x₀)) := by
  refine ⟨fun D α β => funext fun ρ => (webTrace_eq_evalMap basePathChoice D α ρ).trans
    (webTrace_eq_evalMap basePathChoice D β ρ).symm, ?_⟩
  rw [← range_graphHom (basePathChoice (X := X) (x₀ := x₀))]
  refine congrArg _ (le_antisymm ?_ fun f hf => ?_)
  · rintro _ ⟨a, rfl⟩
    exact (traceHom ℂ n (basePathChoice (X := X) (x₀ := x₀)) a).2
  · obtain ⟨a, ha⟩ := traceHom_surjective ℂ (X := X) (x₀ := x₀) (by omega : 1 ≤ n) ⟨f, hf⟩
    exact ⟨a, congrArg Subtype.val ha⟩

set_option linter.unusedSectionVars false in
/-- The trace map is a surjective homomorphism of algebras taking `L_g` to `χ_g`.

Route: Theorem 3.6 is `traceHom`, by its own lemmas: a source and a sink cancel into the sum over
permutations (`evalMap_skeinFamily`), a loop has its trace as value (`graphValue_loopGraph`), and
the paths to the vertices do not matter (`evalClasses_gauge`); the value is invariant under
conjugation (`graphHom_conj`). Surjectivity, for which the source cites its Theorem 3.7 and
Proposition 3.5(3), is Procesi's first fundamental theorem,
`InvariantTheory.mem_adjoin_trace_of_invariant_function`, applied directly to the fundamental group:
no algebra of based graphs and no Reynolds operator is needed. -/
theorem exists_traceHom_surjective_proved (hn : 2 ≤ n) :
    ∃ Λ : GraphSkeinAlgebra X ℂ n →ₐ[ℂ] characterRing ℂ n (FundamentalGroup.Concat X x₀),
      (∀ (D : GraphRep X n) (α : D.BasePaths x₀) (ρ : FundamentalGroup.Concat X x₀ →* SL(n, ℂ)),
          (Λ (GraphSkeinAlgebra.of X ℂ n (Quot.mk _ D))).1 ρ = D.webTrace α ρ) ∧
        (∀ g : FundamentalGroup.Concat X x₀,
          Λ (GraphSkeinAlgebra.loop X ℂ n g) = traceFun ℂ n g) ∧
        Function.Surjective Λ :=
  ⟨traceHom ℂ n basePathChoice, fun D α ρ => traceHom_of _ D α ρ, fun g => traceHom_loop _ g,
    traceHom_surjective ℂ (by omega)⟩

/-- The skein algebra modulo nilpotents is the coordinate ring.

Route: Proposition 3.5(3), that loops generate the skein algebra, is
`GraphSkeinAlgebra.adjoin_range_loopGraph_eq_top`; the loops satisfy the trace identity of degree
`n + 1` and Formanek's determinant identity (`GraphSkeinAlgebra.sum_sign_permTrace_loop_eq_zero`,
`GraphSkeinAlgebra.altTrace_loop_const`), proved by resolving a union of two theta graphs in two
ways. Procesi's second fundamental theorem and the Nullstellensatz then make every relation
between traces a nilpotent (`InvariantTheory.isNilpotent_aeval_of_forall_trace`), so the kernel
is the nilradical (`ker_traceHom`); surjectivity is the first fundamental theorem
(`traceHom_surjective`). Departure: Theorem 3.7, which identifies the skein algebras of free and of
based graphs with invariant and equivariant functions, is not used; these two lemmas take its
place, and no algebra of based graphs is needed. -/
theorem exists_equiv_characterRing_proved (K : Type v) [Field K] [IsAlgClosed K] [CharZero K]
    (hn : 2 ≤ n) :
    Algebra.adjoin K (Set.range (traceFun K n :
        FundamentalGroup.Concat X x₀ → characterRing K n (FundamentalGroup.Concat X x₀))) = ⊤ ∧
    ∃ Λ : (GraphSkeinAlgebra X K n ⧸ nilradical (GraphSkeinAlgebra X K n)) ≃ₐ[K]
        characterRing K n (FundamentalGroup.Concat X x₀),
      ∀ g : FundamentalGroup.Concat X x₀,
        Λ (Ideal.Quotient.mk _ (GraphSkeinAlgebra.loop X K n g)) = traceFun K n g := by
  refine ⟨eq_top_iff.2 fun f _ => ?_,
    (Ideal.quotientEquivAlgOfEq K (ker_traceHom K (X := X) (x₀ := x₀)
      (by omega : 1 ≤ n)).symm).trans (Ideal.quotientKerAlgEquivOfSurjective
        (traceHom_surjective K (by omega))), fun g => traceHom_loop basePathChoice g⟩
  have : NeZero n := ⟨by omega⟩
  have hf := InvariantTheory.mem_adjoin_trace_of_invariant_function f.2.1 f.2.2
  have key : Algebra.adjoin K (Set.range fun (g : FundamentalGroup.Concat X x₀)
      (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) =>
        (ρ g : Matrix (Fin n) (Fin n) K).trace) ≤
      (Algebra.adjoin K (Set.range (traceFun K n))).map
        (characterRing K n (FundamentalGroup.Concat X x₀)).val := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨traceFun K n g, Algebra.subset_adjoin ⟨g, rfl⟩, rfl⟩
  obtain ⟨a, ha, hfa⟩ := key hf
  exact (Subtype.ext hfa : a = f) ▸ ha

end Skein.SLnWeb
