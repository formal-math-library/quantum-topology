import Canon.Published2.Paragroup.StringAlgebra

/-!
# The trace and the Jones projections of a string algebra

The Perron–Frobenius weights of a graph give its string algebra a trace: a string is worth nothing
unless its two paths agree, and then the weight of their end, divided by the power of the eigenvalue
with their length.  The Jones projections act on paths that go along an edge and straight back.

## Main definitions

* `Published2.Paragroup.StringGraph.levelTrace`: the trace on the strings of one length.
* `Published2.Paragroup.StringGraph.tr`: the trace of the string algebra.
* `Published2.Paragroup.StringGraph.jonesProj`: the Jones projections.
-/

open Matrix

namespace Published2.Paragroup

/-- The same edge run backwards, as an edge that ends where the first one starts. -/
abbrev EdgeTo.rev {V : Type} {G : BipartiteMultigraph V} {w : V} (e : EdgeTo G w) :
    EdgeTo G e.source :=
  ⟨w, e.index.cast (G.adj_comm _ _)⟩

namespace StringGraph

variable {V : Type} (Γ : StringGraph V)

/-- A path with a last edge, as a shorter path with an edge that ends where this path ends. -/
def pathEdgeEquiv (n : ℕ) :
    (Σ w, Γ.Path (n + 1) w) ≃ Σ q : (Σ v, Γ.Path n v), EdgeTo Γ.graph q.1 where
  toFun | ⟨_, .snoc e p⟩ => ⟨⟨e.source, p⟩, e.rev⟩
  invFun q := ⟨q.2.source, .snoc q.2.rev q.1.2⟩
  left_inv | ⟨_, .snoc _ _⟩ => rfl
  right_inv _ := rfl

instance finite_sigma_path : ∀ n, Finite (Σ v, Γ.Path n v)
  | 0 =>
    have := Γ.finite_start
    .of_surjective (fun s : Σ v, Γ.Start v => (⟨s.1, .start s.2⟩ : Σ v, Γ.Path 0 v)) fun
      | ⟨v, .start s⟩ => ⟨⟨v, s⟩, rfl⟩
  | n + 1 =>
    have := finite_sigma_path n
    have (v : V) : Finite (EdgeTo Γ.graph v) := Γ.finite_edge v
    .of_equiv _ (Γ.pathEdgeEquiv n).symm

/-- The trace on the strings of length `n`: the sum over all paths of length `n` of the weights of
their ends times the diagonal entries, divided by the `n`-th power of the eigenvalue and by the sum
of the weights of the ends of the edges from `⋆`.

See more: jones-penneys-embedding-theorem-finite p.15
Convention: the weights are any positive eigenvector, so the trace is divided by the value which it would take at one. -/
noncomputable def levelTrace (n : ℕ) : Γ.Level n →ₗ[ℂ] ℂ where
  toFun x := (∑ᶠ p : Σ v, Γ.Path n v, Γ.weight p.1 * x p.1 p.2 p.2) /
    (Γ.eigenvalue ^ n * ∑ᶠ s : Σ v, Γ.Start v, Γ.weight s.1 : ℝ)
  map_add' x y := by
    rw [← add_div, ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
    simp [mul_add]
  map_smul' r x := by
    rw [RingHom.id_apply, smul_eq_mul, ← mul_div_assoc]
    refine congrArg (· / _) ?_
    rw [mul_finsum]
    exact finsum_congr fun p => mul_left_comm _ _ _

theorem incl_apply (n : ℕ) (x : Γ.Level n) {w : V} (e : EdgeTo Γ.graph w) (p q : Γ.Path n e.source) :
    Γ.incl n x w (.snoc e p) (.snoc e q) = x e.source p q :=
  blockDiagonal'_apply_eq (fun e : EdgeTo Γ.graph w => x e.source) e p q

theorem levelTrace_incl (n : ℕ) (x : Γ.Level n) :
    Γ.levelTrace (n + 1) (Γ.incl n x) = Γ.levelTrace n x := by
  have := Fintype.ofFinite (Σ v, Γ.Path n v)
  have key : ∑ᶠ p : Σ v, Γ.Path (n + 1) v, (Γ.weight p.1 * Γ.incl n x p.1 p.2 p.2 : ℂ) =
      Γ.eigenvalue * ∑ᶠ p : Σ v, Γ.Path n v, Γ.weight p.1 * x p.1 p.2 p.2 := by
    rw [← finsum_comp_equiv (Γ.pathEdgeEquiv n).symm, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Γ.sum_weight q.1, finsum_eq_sum_of_fintype,
      Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => congrArg (_ * ·) (Γ.incl_apply n x e.rev q.2 q.2)
  have h0 : (Γ.eigenvalue : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Γ.eigenvalue_pos.ne'
  simp only [levelTrace, LinearMap.coe_mk, AddHom.coe_mk]
  rw [key, pow_succ', mul_assoc, Complex.ofReal_mul, mul_div_mul_left _ _ h0]

theorem levelTrace_inclOfLE {m n : ℕ} (h : m ≤ n) (x : Γ.Level m) :
    Γ.levelTrace n (Γ.inclOfLE h x) = Γ.levelTrace m x := by
  induction h with
  | refl => rw [Γ.inclOfLE_self]; rfl
  | step h ih => rw [Γ.inclOfLE_succ h, StarAlgHom.comp_apply, Γ.levelTrace_incl, ih]

/-- The trace of the string algebra, which agrees with the trace of every level.

See more: jones-penneys-embedding-theorem-finite p.16
See more: asaeda-haagerup-exotic-subfactors p.14 -/
noncomputable def tr : Γ.Alg →ₗ[ℂ] ℂ :=
  DirectLimit.Module.lift ℂ ℕ Γ.Level _ Γ.levelTrace fun _ _ h => Γ.levelTrace_inclOfLE h

variable {Γ}

/-- A path prolonged by an edge and the same edge backwards. Of the two, the last one is given. -/
def Path.detour {n : ℕ} {v : V} (p : Γ.Path n v) (e : EdgeTo Γ.graph v) : Γ.Path (n + 2) v :=
  .snoc e (.snoc e.rev p)

variable (Γ)

/-- The Jones projections of a string algebra. The one of index `n` lies in level `n + 2`. It is the
sum, over all paths of length `n` and over all pairs of edges from the end `v` of the path, of the
pairs of paths that go along one of the two edges and straight back; the coefficient is the square
root of the product of the weights of the far ends of the edges, divided by the weight of `v` and by
the eigenvalue.

See more: jones-penneys-embedding-theorem-finite p.16
See more: jones-penneys-embedding-theorem-finite p.18
Convention: these are the idempotents; the element that the source writes `F` is the eigenvalue times its idempotent. -/
noncomputable def jonesProj (n : ℕ) : Γ.Level (n + 2) := fun v =>
  ∑ p : Γ.Path n v, ∑ e : EdgeTo Γ.graph v, ∑ f : EdgeTo Γ.graph v,
    Matrix.single (p.detour e) (p.detour f)
      (√(Γ.weight e.source * Γ.weight f.source) / (Γ.eigenvalue * Γ.weight v) : ℝ)

end StringGraph

end Published2.Paragroup
