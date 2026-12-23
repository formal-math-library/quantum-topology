import Canon.Subfactor.Witnesses.GroupVonNeumann
import Canon.Lemmas.Subfactor.BridgeFactor
import Canon.Lemmas.Subfactor.PimsnerPopaBessel
import Canon.Subfactor.Index

/-!
# A subfactor of infinite index

For a group `G` and a subgroup `Λ`, the Hilbert space `ℓ²(G)` with the basis vector of the
identity is the standard form of `L(G)`, so a finite dual basis of `L(G)` over `L(Λ)` would give a
finite Pimsner–Popa basis for the trace-preserving conditional expectation
(`TracialVector.exists_isQuasiBasis`). The left translations by elements in distinct left
cosets of `Λ` are orthonormal for this expectation, and a Pimsner–Popa basis bounds the length of
such a family (`Subfactor.IsQuasiBasis.natCast_le_sum_trace`). Hence the Jones index of
`L(Λ) ≤ L(G)` is infinite as soon as `L(G)` is a factor and `Λ` has infinitely many cosets
(`GroupVonNeumann.jonesIndex_groupVN_eq_top`).

For the stabiliser of a point in the group of all permutations of an infinite set both algebras
are factors of type II₁ (`GroupVonNeumann.jonesIndex_groupVN_stabilizer`), which gives an
inclusion of factors of type II₁ of infinite index in every universe
(`GroupVonNeumann.exists_isIIOneFactor_jonesIndex_eq_top`).

The file only provides examples and lemmas; it defines no notion of the library.
-/

open scoped ENNReal ComplexConjugate InnerProductSpace ComplexOrder

namespace GroupVonNeumann

universe u

section Standard

variable {G : Type*} [Group G]

/-- The basis vector of the identity is cyclic for `L(G)`. -/
theorem isCyclic_groupVN_top :
    TracialVector.IsCyclic (groupVN (⊤ : Subgroup G)) (delta 1 : GroupL2 G) := by
  set W : Submodule ℂ (GroupL2 G) :=
    Bicommutant.orbit (groupVN (⊤ : Subgroup G)).toStarSubalgebra (delta 1) with hW
  have h1 : Wᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
    ext g
    have hmem : (delta g : GroupL2 G) ∈ W :=
      ⟨leftRegular G g, leftRegular_mem_groupVN (Subgroup.mem_top g), by
        show leftRegular G g (delta 1) = delta g
        rw [leftRegular_delta, mul_one]⟩
    have := hv (delta g) hmem
    rw [inner_delta_left] at this
    exact this
  have h2 : Dense (W : Set (GroupL2 G)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (Submodule.topologicalClosure_eq_top_iff.mpr h1)
  refine h2.mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, rfl⟩

/-- The basis vector of the identity is a tracial vector for `L(G)`. -/
theorem isTracial_groupVN_top :
    TracialVector.IsTracial (groupVN (⊤ : Subgroup G)) (delta 1 : GroupL2 G) :=
  fun _ hx _ hy => groupTrace_mul_comm (mul_rightRegular_of_mem_groupVN hx)
    (mul_rightRegular_of_mem_groupVN hy)

/-- The trace-preserving conditional expectation of `L(G)` onto `L(Λ)` kills the left
translations by elements outside `Λ`. -/
theorem traceExpectation_leftRegular_of_notMem (Λ : Subgroup G) {g : G} (hg : g ∉ Λ) :
    VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace (leftRegular G g) = 0 := by
  refine (isTrace_groupVN (⊤ : Subgroup G)).traceExpectation_eq (groupVN_mono le_top)
    (leftRegular_mem_groupVN (Subgroup.mem_top g)) (zero_mem _) fun a ha => ?_
  have hg' : g⁻¹ ∉ Λ := fun h => hg (by simpa using Λ.inv_mem h)
  rw [zero_mul, groupTrace_eq, groupTrace_eq, zero_apply, mul_apply_eq_comp, leftRegular_apply,
    mul_one, apply_delta_one_eq_zero_of_notMem ha hg']
  rfl

/-- If `L(G)` is a factor and `G` contains arbitrarily many elements in distinct left cosets of
`Λ`, then `L(G)` has no finite dual basis as a left module over `L(Λ)`. -/
theorem not_isDualBasis_groupVN (Λ : Subgroup G)
    (hG : (groupVN (⊤ : Subgroup G)).IsFactorB)
    (hcos : ∀ m : ℕ, ∃ g : Fin m → G, ∀ k l, k ≠ l → (g k)⁻¹ * g l ∉ Λ) {n : ℕ}
    (b : Fin n → GroupL2 G →L[ℂ] GroupL2 G)
    (f : Fin n → (GroupL2 G →L[ℂ] GroupL2 G) → GroupL2 G →L[ℂ] GroupL2 G) :
    ¬ VonNeumannAlgebra.IsDualBasis (groupVN Λ) (groupVN (⊤ : Subgroup G)) b f := by
  rintro ⟨hb, hf, -, -, hexp⟩
  have hNM : groupVN Λ ≤ groupVN (⊤ : Subgroup G) := groupVN_mono le_top
  have hτ := isTrace_groupVN (⊤ : Subgroup G)
  obtain ⟨u, hu⟩ := TracialVector.exists_isQuasiBasis hNM hG (norm_delta (1 : G))
    isCyclic_groupVN_top isTracial_groupVN_top b hb
    (fun x hx => ⟨fun i => f i x, fun i => hf i x hx, hexp x hx⟩)
  have hu' : Subfactor.IsQuasiBasis (groupVN (⊤ : Subgroup G))
      (VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace) u := hu
  have hE := hτ.isExpectation_traceExpectation hNM
  obtain ⟨m, hm⟩ := exists_nat_gt (∑ i, groupTrace (star (u i) * u i)).re
  obtain ⟨g, hg⟩ := hcos m
  have hx : ∀ k, leftRegular G (g k) ∈ groupVN (⊤ : Subgroup G) := fun k =>
    leftRegular_mem_groupVN (Subgroup.mem_top _)
  have horth : ∀ k l, VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace
      (star (leftRegular G (g k)) * leftRegular G (g l)) = if k = l then 1 else 0 := by
    intro k l
    rw [star_leftRegular, ← leftRegular_mul]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl, inv_mul_cancel, leftRegular_one]
      exact hE.map_one
    · rw [if_neg hkl]
      exact traceExpectation_leftRegular_of_notMem Λ (hg k l hkl)
  have key := hu'.natCast_le_sum_trace hτ hE (fun y hy => hτ.traceExpectation_trace hNM hy)
    (fun k => leftRegular G (g k)) hx horth
  have key' := (Complex.le_def.mp key).1
  simp only [Complex.natCast_re] at key'
  exact absurd key' (not_le.mpr hm)

/-- Under the hypotheses of `not_isDualBasis_groupVN` the index of `L(Λ)` in `L(G)` is
infinite. -/
theorem jonesIndex_groupVN_eq_top (Λ : Subgroup G)
    (hG : (groupVN (⊤ : Subgroup G)).IsFactorB)
    (hcos : ∀ m : ℕ, ∃ g : Fin m → G, ∀ k l, k ≠ l → (g k)⁻¹ * g l ∉ Λ) :
    VonNeumannAlgebra.jonesIndex (groupVN Λ) (groupVN (⊤ : Subgroup G)) = ⊤ := by
  unfold VonNeumannAlgebra.jonesIndex
  simp only [iInf_eq_top]
  intro n b f τ h
  exact absurd h (not_isDualBasis_groupVN Λ hG hcos b f)

end Standard

section PermStabilizer

variable {α : Type*} [Infinite α]

/-- In the stabiliser of a point in the group of all permutations of an infinite set, every
nontrivial element has infinitely many conjugates under the stabiliser. -/
theorem stabilizer_conjClass_infinite (a : α) (σ : Equiv.Perm α)
    (hσ : σ ∈ MulAction.stabilizer (Equiv.Perm α) a) (hσ1 : σ ≠ 1) :
    {τ : Equiv.Perm α | ∃ ρ ∈ MulAction.stabilizer (Equiv.Perm α) a,
      τ = ρ * σ * ρ⁻¹}.Infinite := by
  classical
  have hσa : σ a = a := by simpa [MulAction.mem_stabilizer_iff] using hσ
  obtain ⟨b, hb⟩ : ∃ b, σ b ≠ b := by
    by_contra h
    refine hσ1 (Equiv.ext fun x => ?_)
    by_contra hx
    exact h ⟨x, hx⟩
  have hba : b ≠ a := fun h => hb (by rw [h, hσa])
  have hσba : σ b ≠ a := fun h => hba (σ.injective (by rw [h, hσa]))
  have hfin : ({a, b, σ b} : Set α).Finite := Set.toFinite _
  have hinf : Infinite ↥(({a, b, σ b} : Set α)ᶜ) :=
    Set.infinite_coe_iff.mpr hfin.infinite_compl
  have hc : ∀ c : ↥(({a, b, σ b} : Set α)ᶜ), (c : α) ≠ a ∧ (c : α) ≠ b ∧ (c : α) ≠ σ b := by
    intro c
    have := c.2
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
    exact this
  refine Set.infinite_of_injective_forall_mem
    (f := fun c : ↥(({a, b, σ b} : Set α)ᶜ) =>
      Equiv.swap (σ b) (c : α) * σ * (Equiv.swap (σ b) (c : α))⁻¹) ?_ ?_
  · intro c d hcd
    have key : ∀ e : α, e ≠ b → e ≠ σ b →
        (Equiv.swap (σ b) e * σ * (Equiv.swap (σ b) e)⁻¹) b = e := by
      intro e he1 _
      rw [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm he1), Equiv.swap_apply_left]
    have h1 := congrArg (fun τ : Equiv.Perm α => τ b) hcd
    simp only at h1
    rw [key _ (hc c).2.1 (hc c).2.2, key _ (hc d).2.1 (hc d).2.2] at h1
    exact Subtype.ext h1
  · intro c
    refine ⟨Equiv.swap (σ b) (c : α), ?_, rfl⟩
    rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hσba) (Ne.symm (hc c).1)]

/-- The stabiliser of a point in the group of all permutations of an infinite set is not
trivial. -/
theorem exists_mem_stabilizer_ne_one (a : α) :
    ∃ g ∈ MulAction.stabilizer (Equiv.Perm α) a, g ≠ 1 := by
  classical
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({a, b} : Finset α)
  have hca : c ≠ a := fun h => hc (by simp [h])
  have hcb : c ≠ b := fun h => hc (by simp [h])
  refine ⟨Equiv.swap b c, ?_, ?_⟩
  · rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm hca)]
  · intro h
    have := congrArg (fun τ : Equiv.Perm α => τ b) h
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at this
    exact hcb this

/-- The stabiliser of a point in the group of all permutations of an infinite set has
arbitrarily many distinct left cosets. -/
theorem exists_cosets_stabilizer (a : α) (m : ℕ) :
    ∃ g : Fin m → Equiv.Perm α, ∀ k l, k ≠ l →
      (g k)⁻¹ * g l ∉ MulAction.stabilizer (Equiv.Perm α) a := by
  classical
  have hinf : Infinite ↥(({a} : Set α)ᶜ) :=
    Set.infinite_coe_iff.mpr (Set.finite_singleton a).infinite_compl
  let c : Fin m → ↥(({a} : Set α)ᶜ) := fun k => Infinite.natEmbedding _ k
  have hcinj : Function.Injective c := fun k l h =>
    Fin.ext ((Infinite.natEmbedding _).injective h)
  have hca : ∀ k, (c k : α) ≠ a := fun k h => (c k).2 (Set.mem_singleton_iff.mpr h)
  refine ⟨fun k => Equiv.swap a (c k : α), fun k l hkl => ?_⟩
  rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, Equiv.swap_inv, Equiv.Perm.mul_apply,
    Equiv.swap_apply_left]
  have hne : (c l : α) ≠ (c k : α) := fun h => hkl (hcinj (Subtype.ext h)).symm
  rw [Equiv.swap_apply_of_ne_of_ne (hca l) hne]
  exact hca l

/-- **A subfactor of infinite index.** For an infinite set `α` and a point `a`, the group von
Neumann algebras of the stabiliser of `a` and of the full permutation group of `α` form an
inclusion of factors of type II₁ whose Jones index is `∞`. -/
theorem jonesIndex_groupVN_stabilizer (a : α) :
    (groupVN (MulAction.stabilizer (Equiv.Perm α) a)).IsIIOneFactor ∧
      (groupVN (⊤ : Subgroup (Equiv.Perm α))).IsIIOneFactor ∧
      groupVN (MulAction.stabilizer (Equiv.Perm α) a) ≤ groupVN (⊤ : Subgroup (Equiv.Perm α)) ∧
      VonNeumannAlgebra.jonesIndex (groupVN (MulAction.stabilizer (Equiv.Perm α) a))
        (groupVN (⊤ : Subgroup (Equiv.Perm α))) = ⊤ := by
  obtain ⟨g, hg, hg1⟩ := exists_mem_stabilizer_ne_one a
  have hM : (groupVN (⊤ : Subgroup (Equiv.Perm α))).IsIIOneFactor :=
    isIIOneFactor_groupVN ⊤ ⟨g, Subgroup.mem_top _, hg1⟩
      (fun σ _ hσ => perm_conjClass_infinite σ hσ)
  exact ⟨isIIOneFactor_groupVN _ ⟨g, hg, hg1⟩ (stabilizer_conjClass_infinite a), hM,
    groupVN_mono le_top, jonesIndex_groupVN_eq_top _ hM.1 (exists_cosets_stabilizer a)⟩

end PermStabilizer

/-- In every universe there is an inclusion of factors of type II₁ of infinite Jones index. -/
theorem exists_isIIOneFactor_jonesIndex_eq_top :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = ⊤ :=
  ⟨GroupL2 (Equiv.Perm (ULift.{u} ℕ)), inferInstance, inferInstance, inferInstance,
    groupVN (MulAction.stabilizer (Equiv.Perm (ULift.{u} ℕ)) ⟨0⟩), groupVN ⊤,
    jonesIndex_groupVN_stabilizer _⟩

end GroupVonNeumann
