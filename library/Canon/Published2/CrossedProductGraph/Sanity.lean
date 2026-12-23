import Canon.PrincipalGraph.Norm.Sanity
import Canon.Published2.CrossedProductGraph
import Canon.Subfactor.PrincipalGraph.Sanity

/-!
# Tests of the dual principal graph of a crossed product
-/

namespace Published2.CrossedProductGraph

open Subfactor

/-- The numbers of edges, in one formula. -/
theorem dual_eq {ι : Type*} (d : ι → ℕ) (i₀ : ι) :
    dual d i₀ = ⟨fun v w => if v.isSome = w.isSome then 0 else v.elim 0 d + w.elim 0 d,
      fun v w => by cases v <;> cases w <;> simp, some i₀⟩ := by
  have h : (dual d i₀).adj =
      fun v w => if v.isSome = w.isSome then 0 else v.elim 0 d + w.elim 0 d := by
    funext v w
    cases v <;> cases w <;> simp [dual]
  simp only [← h]
  rfl

/-- Property. Let `N` be a simple ring with trivial centraliser in `M`, let the units `u g`, for the
elements `g` of a finite group `G`, normalise `N`, with `M = ⊕ N u g` and `u g u k` in `N u (g k)`,
and let the spaces `W i` of functions on `G` be the irreducible representations of `G`, one of each
class. Then the graph for their dimensions is the dual principal graph of `N` in `M`. -/
theorem isDualPrincipalGraph_dual {M : Type*} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] (hN : IsSimpleRing N) (u : G → Mˣ)
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hu' : ∀ g, ∀ n ∈ N, (↑(u g)⁻¹ : M) * n * ↑(u g) ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hind : ∀ a : G → M, (∀ g, a g ∈ N) → ∑ g, a g * ↑(u g) = 0 → ∀ g, a g = 0)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M))
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) {I : Type*}
    (W : I → Submodule ℂ (G → ℂ)) (i₀ : I)
    (hinv : ∀ i, ∀ c ∈ W i, ∀ k : G, (fun g => c (g * k)) ∈ W i) (hne : ∀ i, W i ≠ ⊥)
    (hirr : ∀ i, ∀ W' : Submodule ℂ (G → ℂ), W' ≤ W i →
      (∀ c ∈ W', ∀ k : G, (fun g => c (g * k)) ∈ W') → W' = ⊥ ∨ W' = W i)
    (hiso : ∀ i j, ∀ φ : (G → ℂ) →ₗ[ℂ] (G → ℂ), (∀ c ∈ W i, φ c ∈ W j) →
      (∀ c ∈ W i, ∀ k : G, φ (fun g => c (g * k)) = fun g => φ c (g * k)) →
      (∀ c ∈ W i, φ c = 0 → c = 0) → (∀ c' ∈ W j, ∃ c ∈ W i, φ c = c') → i = j)
    (hsup : (fun g : G => if g = 1 then (1 : ℂ) else 0) ∈
      ⨆ i, ⨆ k : G, (W i).map (LinearMap.funLeft ℂ ℂ fun g => k * g))
    (h₀ : W i₀ = Submodule.span ℂ {fun _ => 1}) :
    IsDualPrincipalGraph N (dual (fun i => Module.finrank ℂ (W i)) i₀) := by
  rw [dual_eq]
  exact isDualPrincipalGraph_of_unitFamily hN u hu hu' hdec hind hcent hmul W _ i₀ hinv hne hirr
    hiso hsup (fun _ => rfl) h₀

/-- Example. Some subfactor of index `6`, a crossed product by the symmetric group on three letters,
has the dual principal graph with the numbers `1`, `1` and `2`. -/
theorem exists_isDualPrincipalGraph_perm_three :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = 6 ∧
        IsDualPrincipalGraph (asSubalgebra N M) (dual ![1, 1, 2] 0) := by
  obtain ⟨H, i₁, i₂, i₃, N, M, h₁, h₂, h₃, h₄, -, h₅, -⟩ :=
    exists_isIIOneFactor_isPrincipalGraph_not_isDualPrincipalGraph
  exact ⟨H, i₁, i₂, i₃, N, M, h₁, h₂, h₃, h₄, by rw [dual_eq]; exact h₅⟩

/-- Property. The square of the norm of the graph is the sum of the squares of the dimensions, which
is the order of the group and the index of the subfactor. -/
theorem graphNorm_dual {ι : Type*} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i) (i₀ : ι) :
    (dual d i₀).graphNorm = ENNReal.ofReal (√(∑ i, (d i : ℝ) ^ 2)) := by
  have hpos : 0 < ∑ i, (d i : ℝ) ^ 2 :=
    Finset.sum_pos (fun i _ => by have := hd i; positivity) ⟨i₀, Finset.mem_univ _⟩
  refine PointedGraph.graphNorm_eq_of_pos_eigenvector _
    (fun v => v.elim (√(∑ i, (d i : ℝ) ^ 2)) fun i => d i) (fun v => ?_) fun v => ?_
  · cases v with
    | none => exact Real.sqrt_pos.2 hpos
    | some i => exact Nat.cast_pos.2 (hd i)
  · cases v with
    | none =>
      rw [Fintype.sum_option, show (dual d i₀).adj none none = 0 from rfl, Nat.cast_zero, zero_mul,
        zero_add, Option.elim_none, Real.mul_self_sqrt hpos.le]
      exact Finset.sum_congr rfl fun i _ => (sq (d i : ℝ)).symm
    | some i =>
      have h0 (f : ι → ℝ) : ∑ j, ((dual d i₀).adj (some i) (some j) : ℝ) * f j = 0 :=
        Finset.sum_eq_zero fun j _ => (congrArg (· * f j) Nat.cast_zero).trans (zero_mul _)
      exact (Fintype.sum_option _).trans ((congrArg _ (h0 fun j => d j)).trans
        ((add_zero _).trans (mul_comm _ _)))

/-- Example. For the symmetric group on three letters: four edges, one of them at the base vertex, a
double edge at the last vertex, and no other edges. -/
theorem adj_dual_perm_three :
    ∑ v, (dual ![1, 1, 2] 0).adj none v = 4 ∧
      ∑ v, (dual ![1, 1, 2] 0).adj (dual ![1, 1, 2] 0).base v = 1 ∧
      (dual ![1, 1, 2] 0).adj none (some 2) = 2 ∧
      (dual ![1, 1, 2] 0).adj (some 1) (some 2) = 0 := by
  decide

end Published2.CrossedProductGraph
