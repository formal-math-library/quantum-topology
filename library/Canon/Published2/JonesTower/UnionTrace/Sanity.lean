import Canon.Lemmas.Subfactor.MarkovConstant
import Canon.Published2.JonesTower.UnionTrace
import Canon.Subfactor.JonesTower.Sanity

/-!
# Tests for the trace on the union of a Jones tower

* It is a faithful tracial state.
* On the algebra `M` of the subfactor it is the trace of `M`.
* At each Jones projection it takes the value `[M : N]⁻¹`.
* For every `n` there is a tower on which this value is `1 / n²`.
-/

namespace Published2.JonesTower.UnionTraceSanity

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- It is a tracial state. -/
theorem exists_tracialState (h : Subfactor.IsJonesTower N M T e tr) :
    ∃ τ : TracialState ↥(⨆ k, T k), τ.toAdmissibleFunctional = unionTrace h := by
  refine ⟨⟨unionTrace h, tr_one (tr := tr) h, fun x y => ?_⟩, rfl⟩
  have hT : Monotone T := monotone_nat_of_le_succ h.2.2.2.2.1
  obtain ⟨k, hk⟩ := (mem_iSup_iff h).1 x.2
  obtain ⟨l, hl⟩ := (mem_iSup_iff h).1 y.2
  exact h.2.2.2.2.2.1 (max (k + 1) (l + 1)) x (hT (le_max_left _ _) hk) y (hT (le_max_right _ _) hl)

/-- It is faithful. -/
theorem eq_zero (h : Subfactor.IsJonesTower N M T e tr) {x : ↥(⨆ k, T k)}
    (hx : unionTrace h (star x * x) = 0) : x = 0 := by
  obtain ⟨k, hk⟩ := (mem_iSup_iff h).1 x.2
  exact Subtype.ext (h.isAlgebraic.eq_zero_of_tr_star_mul_self hk hx)

/-- On the algebra of the subfactor it is its trace. -/
theorem exists_starAlgEquiv (h : Subfactor.IsJonesTower N M T e tr) :
    ∃ ι : M.toStarSubalgebra →⋆ₐ[ℂ] ↥(⨆ k, T k), ∀ τ, M.IsTrace τ →
      ∀ x : M.toStarSubalgebra, unionTrace h (ι x) = τ x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, ι, -, hι⟩ := id h
  refine ⟨(StarSubalgebra.inclusion (le_iSup T 1)).comp ι.toStarAlgHom, hι⟩

/-- At a Jones projection its value is the inverse of the index. -/
theorem unionTrace_jonesProjection (h : Subfactor.IsJonesTower N M T e tr) (k : ℕ)
    (p : ↥(⨆ k, T k)) (hp : (p : B) = e (k + 1)) :
    unionTrace h p = (((VonNeumannAlgebra.jonesIndex N M).toReal)⁻¹ : ℝ) := by
  rw [← h.tr_e_eq_inv k, ← hp]
  rfl

/-- Example. For every `n ≥ 1` there are a subfactor and a Jones tower of it such that the trace takes
the value `1 / n²` at every Jones projection. -/
theorem exists_unionTrace_eq (n : ℕ) (hn : n ≠ 0) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (h : Subfactor.IsJonesTower N M T e tr),
      ∀ (k : ℕ) (p : ↥(⨆ k, T k)), (p : B) = e (k + 1) → unionTrace h p = ((n : ℂ) ^ 2)⁻¹ := by
  obtain ⟨N, M, B, _, _, _, _, T, e, tr, h, hidx⟩ :=
    Subfactor.JonesTowerSanity.exists_isJonesTower_jonesIndex_eq_sq n hn
  refine ⟨_, _, _, inferInstance, N, M, B, _, _, _, inferInstance, T, e, tr, h, fun k p hp => ?_⟩
  rw [unionTrace_jonesProjection h k p hp, hidx]
  simp

end Published2.JonesTower.UnionTraceSanity
