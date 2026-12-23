import Canon.Lemmas.Links2.Paragroup.EssentialJones
import Canon.Lemmas.Links2.Paragroup.PathThree
import Canon.Published2.Paragroup.EssentialPath

/-!
# Tests for essential paths

The essential paths are the combinations of paths that the Jones projections of a string algebra
send to zero. The dimensions of the spaces of essential paths of a Dynkin diagram are the
multiplicities of the `M_b` in the `V_k ⊗ M_a`, and they are zero from `V_k = 0` on. On the path
with three vertices a difference of two detours is essential, and a single detour is not.
-/

namespace Published2.Paragroup.EssentialPathSanity

open BipartiteMultigraph PathThree Polynomial Polynomial.Chebyshev

/-- Property. The combinations of paths from a vertex that is joined to `⋆` are representations of
the Temperley–Lieb algebras, in which the generators act by the Jones projections of the string
algebra. A combination of paths is essential exactly when all of them send it to zero. -/
theorem mem_essentialPaths_iff {V : Type} [Fintype V] {Γ : StringGraph V} {a b : V} (s : Γ.Start a)
    {k : ℕ} {ξ : List Γ.graph.Dart → ℂ} (hξ : ∀ l, ξ l ≠ 0 → l.length = k ∧ IsPath a l b) :
    ξ ∈ essentialPaths Γ.graph Γ.weight k a b ↔ ∀ (i : ℕ) (hi : i + 2 ≤ k),
      (Γ.inclOfLE hi (Γ.jonesProj i) b).mulVec (fun p => ξ (EssentialPath.steps p)) = 0 :=
  EssentialPath.mem_iff_jonesProj s hξ

section Dimensions

variable {V : Type} [Fintype V] {G : BipartiteMultigraph V} {μ : V → ℝ} {n k : ℕ}

/-- Value. For a Dynkin diagram with the Coxeter number `n + 1` the dimension of the space of
essential paths of length `k` from `a` to `b` is the multiplicity of `M_b` in `V_k ⊗ M_a`: it is an
entry of the matrix `S_k(A)`, where `A` is the matrix of the tensor product with `V_1`. -/
theorem finrank_essentialPaths [DecidableEq V] (hμ : ∀ v, 0 < μ v)
    (hβ : ∀ v, ∑ w, (G.adj v w : ℝ) * μ w = 2 * Real.cos (Real.pi / (n + 1)) * μ v) (hk : k ≤ n)
    (a b : V) : (Module.finrank ℂ (essentialPaths G μ k a b) : ℤ) =
      aeval (Matrix.of fun v w => (G.adj v w : ℤ)) (S ℤ k) a b :=
  EssentialPath.finrank_eq_aeval hμ hβ (fun _ hj => (EssentialPath.eval_two_mul_cos_pos hj).ne') hk

/-- Value. There are no essential paths of length `n` or more, as `V_k = 0` for `k ≥ n`. -/
theorem essentialPaths_eq_bot (hμ : ∀ v, 0 < μ v)
    (hβ : ∀ v, ∑ w, (G.adj v w : ℝ) * μ w = 2 * Real.cos (Real.pi / (n + 1)) * μ v) (hn : 0 < n)
    (hk : n ≤ k) (a b : V) : essentialPaths G μ k a b = ⊥ :=
  EssentialPath.essentialPaths_eq_bot hμ hβ
    (fun _ hj => (EssentialPath.eval_two_mul_cos_pos hj).ne')
    (EssentialPath.eval_two_mul_cos_self hn) hk

end Dimensions

/-! ### The path with three vertices -/

/-- Example. The difference of two detours is essential, with coefficients that depend on the
weights of the other ends. -/
theorem detours_mem {μ : Fin 3 → ℝ} (hμ : ∀ v, 0 < μ v) :
    detours μ ∈ essentialPaths path μ 2 1 1 := by
  have h0 (m : List path.Dart) (hm : m.length ≠ 2) : detours μ m = 0 := by
    match m with
    | [] => rfl
    | [_] => rfl
    | [_, _] => exact absurd rfl hm
    | _ :: _ :: _ :: _ => rfl
  refine ⟨fun l hl => ?_, fun l l' v => ?_⟩
  · match l with
    | [] => exact absurd rfl hl
    | [_] => exact absurd rfl hl
    | [d, e] =>
      have h := by_contra fun h => hl (if_neg h)
      exact ⟨rfl, h.1, h.2.1, h.2.2⟩
    | _ :: _ :: _ :: _ => exact absurd rfl hl
  · by_cases hl : l.length = 0 ∧ l'.length = 0
    · obtain rfl := List.length_eq_zero_iff.1 hl.1
      obtain rfl := List.length_eq_zero_iff.1 hl.2
      have h1 (w : Fin 3) (i : Fin (path.adj v w)) : detours μ [⟨v, w, i⟩, Dart.rev ⟨v, w, i⟩] =
          if v = 1 then if w = 0 then (√(μ 2) : ℂ) else -√(μ 0) else 0 :=
        if_congr ⟨fun h => h.1, fun h => ⟨h, rfl, h⟩⟩ rfl rfl
      refine (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ =>
        congrArg (_ * ·) (h1 w i)).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Fin.sum_univ_three]
      by_cases hv : v = 1
      · subst hv
        have h2 : (√(μ 0 / μ 1) : ℂ) * √(μ 2) + √(μ 2 / μ 1) * -√(μ 0) = 0 := by
          rw [Real.sqrt_div (hμ 0).le, Real.sqrt_div (hμ 2).le]
          push_cast
          ring
        have e0 : path.adj 1 0 = 1 := rfl
        have e1 : path.adj 1 1 = 0 := rfl
        have e2 : path.adj 1 2 = 1 := rfl
        simpa only [e0, e1, e2, if_true, if_neg (by decide : (2 : Fin 3) ≠ 0), Nat.cast_one,
          Nat.cast_zero, one_mul, zero_mul, add_zero] using h2
      · simp [hv]
    · refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun i _ => ?_
      rw [h0 _ (by simp; omega), mul_zero]

/-- Contracting the first step and its reverse. -/
theorem eq_zero_of_step {μ : Fin 3 → ℝ} (hμ : ∀ v, 0 < μ v) {k : ℕ} {b : Fin 3}
    {ξ : List path.Dart → ℂ} (hξ : ξ ∈ essentialPaths path μ k 0 b) (l : List path.Dart) :
    ξ (step :: step.rev :: l) = 0 := by
  have h := hξ.2 [] l 0
  have h0 : √(μ 1 / μ 0) ≠ 0 := (Real.sqrt_pos.2 (div_pos (hμ 1) (hμ 0))).ne'
  simp only [Fin.sum_univ_three, sum_edge] at h
  rw [dif_neg (by decide), dif_pos (by decide), dif_neg (by decide), zero_add, add_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 h0)

/-- Something that fails it. The only path of length two from an end to itself is a detour, and it
is not essential. -/
theorem essentialPaths_two_eq_bot {μ : Fin 3 → ℝ} (hμ : ∀ v, 0 < μ v) :
    essentialPaths path μ 2 0 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun ξ hξ => funext fun l => by_contra fun hl => ?_
  obtain ⟨h1, h2⟩ := hξ.1 l hl
  match l, h1, h2 with
  | [d, e], _, ⟨h3, h4, h5⟩ =>
    have h6 : d.dst = 1 := dst_eq_one (by rw [h3]; decide)
    rw [dart_eq (e := step) h3 h6, dart_eq (e := step.rev) (h4.trans h6) h5] at hl
    exact hl (eq_zero_of_step hμ hξ [])

/-- Something that fails it. The path `0 → 1 → 2 → 1` is not essential, as its last two steps are a
detour. -/
theorem essentialPaths_three_eq_bot {μ : Fin 3 → ℝ} (hμ : ∀ v, 0 < μ v) :
    essentialPaths path μ 3 0 1 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun ξ hξ => funext fun l => by_contra fun hl => ?_
  obtain ⟨h1, h2⟩ := hξ.1 l hl
  match l, h1, h2 with
  | [d, e, f], _, ⟨h3, h4, h5, h6⟩ =>
    have h7 : d.dst = 1 := dst_eq_one (by rw [h3]; decide)
    obtain rfl : d = step := dart_eq h3 h7
    have h := hξ.2 [step] [] 1
    have h0 : √(μ 2 / μ 1) ≠ 0 := (Real.sqrt_pos.2 (div_pos (hμ 2) (hμ 1))).ne'
    simp only [Fin.sum_univ_three, sum_edge] at h
    rw [dif_pos (by decide), dif_neg (by decide), dif_pos (by decide), add_zero] at h
    have h8 : e.dst = 0 ∨ e.dst = 2 := by
      have := e.index.pos
      rw [h4] at this
      revert this
      exact (by decide : ∀ w, 0 < path.adj 1 w → w = 0 ∨ w = 2) e.dst
    rcases h8 with h8 | h8
    · rw [dart_eq (e := step.rev) h4 h8] at hl
      exact hl (eq_zero_of_step hμ hξ [f])
    · have h9 := eq_zero_of_step hμ hξ [Dart.rev ⟨1, 0, ⟨0, by decide⟩⟩]
      have h10 := (add_eq_zero_iff_eq_neg'.1 h).trans (neg_eq_zero.2 (mul_eq_zero_of_right _ h9))
      refine hl (Eq.trans ?_ ((mul_eq_zero.1 h10).resolve_left (Complex.ofReal_ne_zero.2 h0)))
      rw [dart_eq (e := ⟨1, 2, ⟨0, by decide⟩⟩) h4 h8,
        dart_eq (e := Dart.rev ⟨1, 2, ⟨0, by decide⟩⟩) (h5.trans h8) h6]
      rfl

end Published2.Paragroup.EssentialPathSanity
