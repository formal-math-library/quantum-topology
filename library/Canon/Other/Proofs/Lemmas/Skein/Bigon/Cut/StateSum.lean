import Canon.Other.Proofs.Lemmas.Skein.Bigon.CanonicalBasis
import Canon.Other.Proofs.Lemmas.Skein.Bigon.HalfTurn

/-!
# Sums over the signs at the right edge

For a list of heights from the top, with a sign at each height, and a function of sign assignments
we take the sum over all assignments on the list of the value times the word of arcs from the new
to the old signs. The relations of the four arcs turn local rules for the function at two
consecutive heights into the same rules for the sum.
-/

noncomputable section

open Function

namespace Canon.Skein.BigonSkeinAlgebra

open CoordinateSL2 (Rel)

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- The sum over sign assignments on the heights `L`, listed from the top, of the values of `f`
times the words of arcs with those signs on the left and the signs `σ` on the right. -/
def stateSum (u : Rˣ) : List ℝ → (ℝ → ℤˣ) → ((ℝ → ℤˣ) → R) → BigonSkeinAlgebra u
  | [], σ, f => f σ • 1
  | h :: L, σ, f => ∑ ν : ℤˣ, arc u ν (σ h) * stateSum u L σ fun g => f (update g h ν)

/-- The sum is unchanged by moving the heights along a map injective on them. -/
lemma stateSum_map : ∀ {L : List ℝ} {φ : ℝ → ℝ}, (L.map φ).Nodup → ∀ {σ σ' : ℝ → ℤˣ},
    (∀ h ∈ L, σ' (φ h) = σ h) → ∀ {f f' : (ℝ → ℤˣ) → R},
    (∀ g g', (∀ h ∈ L, g' (φ h) = g h) → f g = f' g') →
    stateSum u L σ f = stateSum u (L.map φ) σ' f'
  | [], φ, _, σ, σ', _, f, f', hf => by simp [stateSum, hf σ σ' (by simp)]
  | h :: L, φ, hn, σ, σ', hσ, f, f', hf => by
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, stateSum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hσ h List.mem_cons_self]
    refine congrArg _ (stateSum_map hn.2 (fun k hk => hσ k (List.mem_cons_of_mem _ hk))
      fun g g' hg => hf _ _ fun k hk => ?_)
    rcases List.mem_cons.1 hk with rfl | hk
    · simp
    · have h1 : φ k ≠ φ h := fun e => hn.1 (e ▸ List.mem_map_of_mem hk)
      have h2 : k ≠ h := fun e => h1 (congrArg φ e)
      rw [update_of_ne h1, update_of_ne h2, hg k hk]

/-- The sum only depends on the signs at the listed heights and on the values of `f`. -/
lemma stateSum_congr {L : List ℝ} (hL : L.Nodup) {σ σ' : ℝ → ℤˣ} (hσ : ∀ h ∈ L, σ' h = σ h)
    {f f' : (ℝ → ℤˣ) → R} (hf : ∀ g g', (∀ h ∈ L, g' h = g h) → f g = f' g') :
    stateSum u L σ f = stateSum u L σ' f' := by
  simpa using stateSum_map (φ := id) (u := u) (by simpa using hL) hσ hf

/-- The sum is linear in the function. -/
lemma stateSum_add_smul : ∀ (L : List ℝ) (σ : ℝ → ℤˣ) (a b : R) (f f' : (ℝ → ℤˣ) → R),
    stateSum u L σ (fun g => a * f g + b * f' g) =
      a • stateSum u L σ f + b • stateSum u L σ f'
  | [], σ, a, b, f, f' => by simp [stateSum, add_smul, smul_smul]
  | h :: L, σ, a, b, f, f' => by
    simp only [stateSum, stateSum_add_smul L σ a b, mul_add, Finset.sum_add_distrib,
      Finset.smul_sum, mul_smul_comm]

lemma stateSum_smul (L : List ℝ) (σ : ℝ → ℤˣ) (a : R) (f : (ℝ → ℤˣ) → R) :
    stateSum u L σ (fun g => a * f g) = a • stateSum u L σ f := by
  simpa using stateSum_add_smul (u := u) L σ a 0 f f

/-- The scalar of a small arc at the right edge with the given higher and lower sign. -/
def capValue (u : Rˣ) (a b : ℤˣ) : R :=
  if a = b then 0 else if a = 1 then (↑u⁻¹ : R) else -(↑u⁻¹ : R) ^ 5

/-- Summing two arcs against the values of a small arc gives the value of the small arc. -/
lemma sum_capValue (a b : ℤˣ) :
    ∑ ν : ℤˣ, ∑ ν' : ℤˣ, capValue u ν ν' • (arc u ν a * arc u ν' b) =
      capValue u a b • (1 : BigonSkeinAlgebra u) := by
  have hu : (u : R) * (↑u⁻¹ : R) = 1 := u.mul_inv
  have e4 : ((u ^ 4 : Rˣ) : R) = (u : R) ^ 4 := Units.val_pow_eq_pow_val u 4
  have e4' : (((u ^ 4)⁻¹ : Rˣ) : R) = (↑u⁻¹ : R) ^ 4 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have ca := arc_rel (u := u) Rel.c_a
  have db := arc_rel (u := u) Rel.d_b
  have cb := arc_rel (u := u) Rel.c_b
  have ad := arc_rel (u := u) Rel.a_d
  have da := arc_rel (u := u) Rel.d_a
  rw [e4] at ca db da
  rw [e4'] at ad
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  simp only [huniv, Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide), capValue]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp only [reduceIte, show (-1 : ℤˣ) ≠ 1 by decide, show (1 : ℤˣ) ≠ -1 by decide, zero_smul,
      zero_add, add_zero, ca, db, cb, ad, da, smul_smul, smul_add] <;>
    match_scalars <;> first
      | ring1
      | linear_combination ((↑u⁻¹ : R) * ((u : R) ^ 3 * (↑u⁻¹ : R) ^ 3 +
      (u : R) ^ 2 * (↑u⁻¹ : R) ^ 2 + (u : R) * (↑u⁻¹ : R) + 1)) * hu
      | linear_combination -((↑u⁻¹ : R) * ((u : R) ^ 3 * (↑u⁻¹ : R) ^ 3 +
      (u : R) ^ 2 * (↑u⁻¹ : R) ^ 2 + (u : R) * (↑u⁻¹ : R) + 1)) * hu

/-- A small arc at two consecutive heights comes out of the sum as a scalar. -/
lemma stateSum_cap {x y : ℝ} (hxy : x ≠ y) {l₂ : List ℝ} (hl₂ : l₂.Nodup) (hx₂ : x ∉ l₂)
    (hy₂ : y ∉ l₂) {σ σ' : ℝ → ℤˣ}
    (hσ₂ : ∀ h ∈ l₂, σ' h = σ h) : ∀ {l₁ : List ℝ}, x ∉ l₁ → y ∉ l₁ →
    (∀ h ∈ l₁, σ' h = σ h) → ∀ {f f' : (ℝ → ℤˣ) → R},
    (∀ g, f g = capValue u (g x) (g y) * f' g) →
    (∀ g g', (∀ h ∈ l₁ ++ l₂, g' h = g h) → f' g = f' g') →
    stateSum u (l₁ ++ x :: y :: l₂) σ f =
      capValue u (σ x) (σ y) • stateSum u (l₁ ++ l₂) σ' f'
  | [], _, _, _, f, f', hf, hf' => by
    have hS : ∀ ν ν' : ℤˣ, stateSum u l₂ σ (fun g => f (update (update g y ν') x ν)) =
        capValue u ν ν' • stateSum u l₂ σ' f' := fun ν ν' => by
      rw [← stateSum_smul]
      refine stateSum_congr hl₂ hσ₂ fun g g' hg => ?_
      rw [hf, update_self, update_of_ne hxy.symm, update_self]
      exact congrArg _ (hf' _ _ fun h hh => by
        have := hg h (by simpa using hh)
        by_cases hx : h = x <;> by_cases hy : h = y <;> simp_all)
    simp only [List.nil_append, stateSum, hS, mul_smul_comm, Finset.mul_sum, ← mul_assoc]
    simp only [← smul_mul_assoc, ← Finset.sum_mul]
    simp only [smul_mul_assoc]
    rw [sum_capValue]
    simp
  | h :: l₁, hx, hy, hσ₁, f, f', hf, hf' => by
    rw [List.mem_cons, not_or] at hx hy
    simp only [List.cons_append, stateSum, Finset.smul_sum, ← mul_smul_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hσ₁ h List.mem_cons_self]
    refine congrArg _ (stateSum_cap hxy hl₂ hx₂ hy₂ hσ₂ hx.2 hy.2
      (fun k hk => hσ₁ k (List.mem_cons_of_mem _ hk)) (fun g => ?_) fun g g' hg => hf' _ _ ?_)
    · rw [hf, update_of_ne hx.1, update_of_ne hy.1]
    · intro k hk
      rcases eq_or_ne k h with rfl | hk'
      · simp
      · rw [update_of_ne hk', update_of_ne hk']
        exact hg k ((List.mem_cons.1 hk).resolve_left hk')

/-- The exchange of the signs at two consecutive heights passes to the sum. -/
lemma stateSum_exchange {x y : ℝ} (hxy : x ≠ y) {l₂ : List ℝ} (hl₂ : l₂.Nodup) (hx₂ : x ∉ l₂)
    (hy₂ : y ∉ l₂)
    {σ σ' τ : ℝ → ℤˣ} (hσx : σ x = -1) (hσy : σ y = 1) (hσ'x : σ' x = 1) (hσ'y : σ' y = -1)
    (hσ₂ : ∀ h ∈ l₂, σ' h = σ h) (hτ₂ : ∀ h ∈ l₂, τ h = σ h) : ∀ {l₁ : List ℝ}, x ∉ l₁ → y ∉ l₁ →
    (∀ h ∈ l₁, σ' h = σ h) → (∀ h ∈ l₁, τ h = σ h) → ∀ {f f₀ : (ℝ → ℤˣ) → R},
    (∀ g g', (∀ h ∈ l₁ ++ x :: y :: l₂, g' h = g h) → f g = f g') →
    (∀ g g', (∀ h ∈ l₁ ++ l₂, g' h = g h) → f₀ g = f₀ g') →
    (∀ g, f (update (update g y 1) x (-1)) =
      (u : R) ^ 4 * f (update (update g y (-1)) x 1) + (↑u⁻¹ : R) * f₀ g) →
    stateSum u (l₁ ++ x :: y :: l₂) σ f = (u : R) ^ 4 • stateSum u (l₁ ++ x :: y :: l₂) σ' f +
      (↑u⁻¹ : R) • stateSum u (l₁ ++ l₂) τ f₀
  | [], _, _, _, _, f, f₀, hfd, hf₀, hrel => by
    set S : ℤˣ → ℤˣ → BigonSkeinAlgebra u := fun ν ν' =>
      stateSum u l₂ σ (fun g => f (update (update g y ν') x ν)) with hS
    have hS' : ∀ ν ν' : ℤˣ, stateSum u l₂ σ' (fun g => f (update (update g y ν') x ν)) = S ν ν' :=
      fun ν ν' => (stateSum_congr hl₂ hσ₂ fun g g' hg => hfd _ _ fun h hh => by
        have := hg h
        by_cases hx : h = x <;> by_cases hy : h = y <;> simp_all).symm
    have hSσ : ∀ ν ν' : ℤˣ, stateSum u l₂ σ (fun g => f (update (update g y ν') x ν)) = S ν ν' :=
      fun _ _ => rfl
    have hτ : stateSum u l₂ τ f₀ = stateSum u l₂ σ f₀ :=
      (stateSum_congr hl₂ hτ₂ fun g g' hg => hf₀ _ _ (by simpa using hg)).symm
    have key : S (-1) 1 = (u : R) ^ 4 • S 1 (-1) + (↑u⁻¹ : R) • stateSum u l₂ σ f₀ := by
      rw [hS, ← stateSum_add_smul]
      exact congrArg (stateSum u l₂ σ) (funext hrel)
    have e4 : ((u ^ 4 : Rˣ) : R) = (u : R) ^ 4 := Units.val_pow_eq_pow_val u 4
    have e4' : (((u ^ 4)⁻¹ : Rˣ) : R) = (↑u⁻¹ : R) ^ 4 := by
      rw [← inv_pow, Units.val_pow_eq_pow_val]
    have ba := arc_rel (u := u) Rel.b_a
    have dc := arc_rel (u := u) Rel.d_c
    have cb := arc_rel (u := u) Rel.c_b
    have ad := arc_rel (u := u) Rel.a_d
    have da := arc_rel (u := u) Rel.d_a
    rw [e4] at ba dc da
    rw [e4'] at ad
    have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
    simp only [List.nil_append, stateSum, hS', hSσ, hτ, hσx, hσy, hσ'x, hσ'y, huniv,
      Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide), key, mul_add, ← mul_assoc, mul_smul_comm,
      smul_add, smul_smul]
    simp only [ba, dc, cb, ad, da, add_mul, smul_mul_assoc, one_mul, smul_smul, smul_add]
    have hu : (u : R) * (↑u⁻¹ : R) = 1 := u.mul_inv
    match_scalars <;> first
      | ring1
      | linear_combination (-((u : R) ^ 3 * (↑u⁻¹ : R) ^ 3 + (u : R) ^ 2 * (↑u⁻¹ : R) ^ 2 +
          (u : R) * (↑u⁻¹ : R) + 1)) * hu
  | h :: l₁, hx, hy, hσ₁, hτ₁, f, f₀, hfd, hf₀, hrel => by
    rw [List.mem_cons, not_or] at hx hy
    simp only [List.cons_append, stateSum, Finset.smul_sum, ← Finset.sum_add_distrib,
      ← mul_smul_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hσ₁ h List.mem_cons_self, hτ₁ h List.mem_cons_self, ← mul_add]
    refine congrArg _ (stateSum_exchange hxy hl₂ hx₂ hy₂ hσx hσy hσ'x hσ'y hσ₂ hτ₂ hx.2 hy.2
      (fun k hk => hσ₁ k (List.mem_cons_of_mem _ hk))
      (fun k hk => hτ₁ k (List.mem_cons_of_mem _ hk))
      (fun g g' hg => hfd _ _ ?_) (fun g g' hg => hf₀ _ _ ?_) fun g => ?_)
    · intro k hk
      rcases eq_or_ne k h with rfl | hk'
      · simp
      · rw [update_of_ne hk', update_of_ne hk']
        exact hg k ((List.mem_cons.1 hk).resolve_left hk')
    · intro k hk
      rcases eq_or_ne k h with rfl | hk'
      · simp
      · rw [update_of_ne hk', update_of_ne hk']
        exact hg k ((List.mem_cons.1 hk).resolve_left hk')
    · have := hrel (update g h ν)
      rwa [update_comm (Ne.symm hy.1), update_comm (Ne.symm hx.1), update_comm (Ne.symm hy.1),
        update_comm (Ne.symm hx.1)] at this

/-- The sum in terms of parallel arcs, for an increasing enumeration of the heights. -/
lemma stateSum_ofFn : ∀ {n : ℕ} (h : Fin n → ℝ), Injective h → ∀ (σ : ℝ → ℤˣ)
    (f : (ℝ → ℤˣ) → R), stateSum u (List.ofFn h).reverse σ f =
      ∑ ν : Fin n → ℤˣ, f (extend h ν σ) • parallelArcs u ν (σ ∘ h)
  | 0, h, _, σ, f => by
    have he : ∀ ν : Fin 0 → ℤˣ, extend h ν σ = σ := fun ν =>
      funext fun x => extend_apply' _ _ _ fun ⟨i, _⟩ => i.elim0
    simp [stateSum, he, parallelArcs_zero]
  | n + 1, h, hh, σ, f => by
    have hh' : Injective (Fin.init h) := hh.comp (Fin.castSucc_injective n)
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, stateSum]
    rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => ℤˣ).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [show (fun i : Fin n => h i.castSucc) = Fin.init h from rfl, stateSum_ofFn _ hh',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν' _ => ?_
    have he : update (extend (Fin.init h) ν' σ) (h (Fin.last n)) ν =
        extend h (Fin.snoc ν' ν) σ := funext fun x => by
      by_cases hx : ∃ i, h i = x
      · obtain ⟨i, rfl⟩ := hx
        rw [hh.extend_apply]
        induction i using Fin.lastCases with
        | last => simp
        | cast i =>
          rw [update_of_ne (hh.ne (Fin.castSucc_lt_last i).ne), Fin.snoc_castSucc]
          exact hh'.extend_apply _ _ i
      · rw [extend_apply' _ _ _ hx, update_of_ne fun e => hx ⟨_, e.symm⟩,
          extend_apply' _ _ _ fun ⟨i, hi⟩ => hx ⟨_, hi⟩]
    rw [mul_smul_comm, ← parallelArcs_snoc, he]
    congr 2
    exact (Fin.snoc_init_self (σ ∘ h))

end Canon.Skein.BigonSkeinAlgebra

end
