import Canon.Subfactor.Witnesses.GroupVonNeumann
import Canon.Lemmas.VonNeumann.Bicommutant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The group von Neumann algebra of the finitary permutations

The group `S_∞` of finitary permutations of `ℕ` is the union of the finite groups
`permBelow n` of permutations fixing every `x ≥ n`, and all its nontrivial conjugacy classes are
infinite. Hence its group von Neumann algebra `L(S_∞)`, realised on `ℓ²` of the group of all
permutations of `ℕ`, is a factor of type II₁ that is the weak operator closure of an increasing
sequence of finite-dimensional `*`-algebras, the spans of the translations by `permBelow n`.

The file only provides examples and lemmas; it defines no notion of the library.

## Main results

* `GroupVonNeumann.image_ofCLM_groupVN`: `L(Λ)` is the weak operator closure of the span of
  the translations by `Λ`;
* `GroupVonNeumann.isIIOneFactor_groupVN_finitaryPerm`: `L(S_∞)` is a factor of type II₁;
* `GroupVonNeumann.image_ofCLM_groupVN_finitaryPerm`: `L(S_∞)` is the weak operator closure of
  the union of the finite-dimensional algebras `groupSpan (permBelow n)`.
-/

namespace GroupVonNeumann

section GroupSpan

variable {G : Type*} [Group G]

/-- The linear span of the left translations by the elements of a subgroup `Λ`, a unital
`*`-algebra of operators on `ℓ²(G)`: the image of the group algebra of `Λ` under the left
regular representation. -/
noncomputable def groupSpan (Λ : Subgroup G) :
    StarSubalgebra ℂ (GroupL2 G →L[ℂ] GroupL2 G) where
  carrier := Submodule.span ℂ (leftRegular G '' (Λ : Set G))
  mul_mem' := by
    intro a b ha hb
    have h := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨g * h, Λ.mul_mem hg hh, leftRegular_mul g h⟩
  one_mem' := Submodule.subset_span ⟨1, Λ.one_mem, leftRegular_one⟩
  add_mem' := fun ha hb => Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, Λ.one_mem, leftRegular_one⟩)
  star_mem' := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [star_leftRegular]
      exact Submodule.subset_span ⟨g⁻¹, Λ.inv_mem hg, rfl⟩
    | zero =>
      rw [star_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [star_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [star_smul]
      exact Submodule.smul_mem _ _ hx

/-- Membership in `groupSpan Λ` is membership in the span of the translations by `Λ`. -/
theorem mem_groupSpan {Λ : Subgroup G} {x : GroupL2 G →L[ℂ] GroupL2 G} :
    x ∈ groupSpan Λ ↔ x ∈ Submodule.span ℂ (leftRegular G '' (Λ : Set G)) := Iff.rfl

/-- The translations by elements of `Λ` lie in `groupSpan Λ`. -/
theorem leftRegular_mem_groupSpan {Λ : Subgroup G} {g : G} (hg : g ∈ Λ) :
    leftRegular G g ∈ groupSpan Λ :=
  Submodule.subset_span ⟨g, hg, rfl⟩

/-- `groupSpan Λ` grows with `Λ`. -/
theorem groupSpan_mono {Λ₁ Λ₂ : Subgroup G} (h : Λ₁ ≤ Λ₂) : groupSpan Λ₁ ≤ groupSpan Λ₂ :=
  fun _ hx => Submodule.span_mono (Set.image_mono h) hx

/-- For a finite subgroup `Λ` the algebra `groupSpan Λ` is finite-dimensional. -/
theorem finiteDimensional_groupSpan (Λ : Subgroup G) [Finite Λ] :
    FiniteDimensional ℂ (groupSpan Λ) := by
  have hfin : (leftRegular G '' (Λ : Set G)).Finite := (Set.toFinite (Λ : Set G)).image _
  exact FiniteDimensional.span_of_finite ℂ hfin

/-- An operator commutes with `groupSpan Λ` as soon as it commutes with the translations by
`Λ`. -/
theorem centralizer_groupSpan (Λ : Subgroup G) :
    Set.centralizer (groupSpan Λ : Set (GroupL2 G →L[ℂ] GroupL2 G)) =
      Set.centralizer (leftRegular G '' (Λ : Set G)) := by
  apply Set.Subset.antisymm
  · exact Set.centralizer_subset fun _ hx => Submodule.subset_span hx
  · intro y hy a ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact hy x hx
    | zero => rw [zero_mul, mul_zero]
    | add x z _ _ hx hz => rw [add_mul, mul_add, hx, hz]
    | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

/-- `L(Λ)` is the bicommutant of `groupSpan Λ`. -/
theorem coe_groupVN (Λ : Subgroup G) :
    (groupVN Λ : Set (GroupL2 G →L[ℂ] GroupL2 G)) =
      Set.centralizer (Set.centralizer (groupSpan Λ : Set (GroupL2 G →L[ℂ] GroupL2 G))) := by
  rw [centralizer_groupSpan]
  ext x
  rw [SetLike.mem_coe, mem_groupVN_iff, Set.mem_centralizer_iff]
  constructor
  · intro h y hy
    exact h y fun k hk => hy _ ⟨k, hk, rfl⟩
  · intro h y hy
    refine h y ?_
    rintro _ ⟨k, hk, rfl⟩
    exact hy k hk

/-- `L(Λ)` is the closure of `groupSpan Λ` in the weak operator topology. -/
theorem image_ofCLM_groupVN (Λ : Subgroup G) :
    (ContinuousLinearMapWOT.ofCLM '' (groupVN Λ : Set (GroupL2 G →L[ℂ] GroupL2 G)) :
      Set (GroupL2 G →WOT[ℂ] GroupL2 G)) =
      closure (ContinuousLinearMapWOT.ofCLM ''
        (groupSpan Λ : Set (GroupL2 G →L[ℂ] GroupL2 G))) := by
  rw [coe_groupVN, Bicommutant.image_ofCLM_centralizer_centralizer]

/-- If `Λ` is the union of an increasing sequence of subgroups, then `groupSpan Λ` is the union
of their spans. -/
theorem coe_groupSpan_eq_iUnion (Λ : Subgroup G) (Λs : ℕ → Subgroup G) (hmono : Monotone Λs)
    (hΛ : (Λ : Set G) = ⋃ n, (Λs n : Set G)) :
    (groupSpan Λ : Set (GroupL2 G →L[ℂ] GroupL2 G)) =
      ⋃ n, (groupSpan (Λs n) : Set (GroupL2 G →L[ℂ] GroupL2 G)) := by
  apply Set.Subset.antisymm
  · intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [hΛ] at hg
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hg
      exact Set.mem_iUnion.mpr ⟨n, leftRegular_mem_groupSpan hn⟩
    | zero => exact Set.mem_iUnion.mpr ⟨0, zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨max m n,
        add_mem (groupSpan_mono (hmono (le_max_left m n)) hm)
          (groupSpan_mono (hmono (le_max_right m n)) hn)⟩
    | smul c x _ hx =>
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨m, (groupSpan (Λs m)).smul_mem hm c⟩
  · refine Set.iUnion_subset fun n => ?_
    have hle : Λs n ≤ Λ := fun g hg => by
      have : g ∈ (Λ : Set G) := hΛ ▸ Set.mem_iUnion.mpr ⟨n, hg⟩
      exact this
    exact groupSpan_mono hle

end GroupSpan

section FinitaryPerm

/-- The group of permutations of `ℕ` that fix every number `x ≥ n`: a copy of the symmetric
group on `n` letters. -/
def permBelow (n : ℕ) : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ | ∀ x, n ≤ x → σ x = x}
  mul_mem' := by
    intro a b ha hb x hx
    rw [Equiv.Perm.mul_apply, hb x hx, ha x hx]
  one_mem' := fun _ _ => rfl
  inv_mem' := by
    intro a ha x hx
    rw [Equiv.Perm.inv_eq_iff_eq, ha x hx]

/-- The group `S_∞` of finitary permutations of `ℕ`: those that fix all numbers from some point
on, equivalently those that move only finitely many numbers. -/
def finitaryPerm : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ | ∃ n, ∀ x, n ≤ x → σ x = x}
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n, fun x hx => ?_⟩
    rw [Equiv.Perm.mul_apply, hn x (le_trans (le_max_right m n) hx),
      hm x (le_trans (le_max_left m n) hx)]
  one_mem' := ⟨0, fun _ _ => rfl⟩
  inv_mem' := by
    rintro a ⟨m, hm⟩
    refine ⟨m, fun x hx => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hm x hx]

/-- A permutation lies in `permBelow n` exactly when it fixes every number from `n` on. -/
theorem mem_permBelow {n : ℕ} {σ : Equiv.Perm ℕ} :
    σ ∈ permBelow n ↔ ∀ x, n ≤ x → σ x = x := Iff.rfl

/-- A permutation is finitary exactly when it fixes every number from some point on. -/
theorem mem_finitaryPerm {σ : Equiv.Perm ℕ} :
    σ ∈ finitaryPerm ↔ ∃ n, ∀ x, n ≤ x → σ x = x := Iff.rfl

/-- A permutation is finitary exactly when it moves only finitely many numbers. -/
theorem mem_finitaryPerm_iff_finite {σ : Equiv.Perm ℕ} :
    σ ∈ finitaryPerm ↔ {x | σ x ≠ x}.Finite := by
  constructor
  · rintro ⟨n, hn⟩
    refine (Set.finite_lt_nat n).subset fun x hx => ?_
    by_contra hlt
    exact hx (hn x (not_lt.mp hlt))
  · intro hfin
    obtain ⟨n, hn⟩ := hfin.bddAbove
    refine ⟨n + 1, fun x hx => ?_⟩
    by_contra hne
    have := hn hne
    omega

/-- The groups `permBelow n` increase with `n`. -/
theorem permBelow_mono : Monotone permBelow :=
  fun _ _ hmn _ hσ x hx => hσ x (le_trans hmn hx)

/-- The finitary permutations are the union of the groups `permBelow n`. -/
theorem coe_finitaryPerm :
    (finitaryPerm : Set (Equiv.Perm ℕ)) = ⋃ n, (permBelow n : Set (Equiv.Perm ℕ)) := by
  ext σ
  simp only [Set.mem_iUnion, SetLike.mem_coe]
  rfl

/-- A permutation fixing every `x ≥ n` maps the numbers below `n` to numbers below `n`. -/
theorem apply_lt_of_mem_permBelow {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : σ ∈ permBelow n) {x : ℕ}
    (hx : x < n) : σ x < n := by
  by_contra hge
  have h1 : σ (σ x) = σ x := hσ (σ x) (not_lt.mp hge)
  have h2 : σ x = x := σ.injective h1
  omega

/-- Each group `permBelow n` is finite. -/
theorem finite_permBelow (n : ℕ) : Finite (permBelow n) := by
  let f : permBelow n → (Fin n → Fin n) :=
    fun σ i => ⟨(σ : Equiv.Perm ℕ) i, apply_lt_of_mem_permBelow σ.2 i.2⟩
  refine Finite.of_injective f ?_
  intro σ τ hστ
  refine Subtype.ext (Equiv.ext fun x => ?_)
  by_cases hx : x < n
  · have h := congrFun hστ ⟨x, hx⟩
    exact congrArg Fin.val h
  · rw [σ.2 x (not_lt.mp hx), τ.2 x (not_lt.mp hx)]

/-- Transpositions are finitary. -/
theorem swap_mem_finitaryPerm (a b : ℕ) : Equiv.swap a b ∈ finitaryPerm := by
  refine ⟨max a b + 1, fun x hx => ?_⟩
  have ha : a ≤ max a b := le_max_left a b
  have hb : b ≤ max a b := le_max_right a b
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-- In the group of finitary permutations of `ℕ` every nontrivial conjugacy class is
infinite. -/
theorem finitaryPerm_conjClass_infinite (σ : Equiv.Perm ℕ) (hσ : σ ≠ 1) :
    {τ : Equiv.Perm ℕ | ∃ ρ ∈ finitaryPerm, τ = ρ * σ * ρ⁻¹}.Infinite := by
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
    by_contra h
    refine hσ (Equiv.ext fun x => ?_)
    by_contra hx
    exact h ⟨x, hx⟩
  have hfin : ({a, σ a} : Set ℕ).Finite := Set.toFinite _
  have hinf : Infinite ↥(({a, σ a} : Set ℕ)ᶜ) := Set.infinite_coe_iff.mpr hfin.infinite_compl
  refine Set.infinite_of_injective_forall_mem
    (f := fun c : ↥(({a, σ a} : Set ℕ)ᶜ) =>
      Equiv.swap (σ a) (c : ℕ) * σ * (Equiv.swap (σ a) (c : ℕ))⁻¹) ?_ ?_
  · intro c d hcd
    have hc : (c : ℕ) ≠ a ∧ (c : ℕ) ≠ σ a := by
      have := c.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
      exact this
    have hd : (d : ℕ) ≠ a ∧ (d : ℕ) ≠ σ a := by
      have := d.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
      exact this
    have key : ∀ e : ℕ, e ≠ a → e ≠ σ a →
        (Equiv.swap (σ a) e * σ * (Equiv.swap (σ a) e)⁻¹) a = e := by
      intro e he1 he2
      rw [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm he1), Equiv.swap_apply_left]
    have h1 := congrArg (fun τ : Equiv.Perm ℕ => τ a) hcd
    simp only at h1
    rw [key _ hc.1 hc.2, key _ hd.1 hd.2] at h1
    exact Subtype.ext h1
  · intro c
    exact ⟨Equiv.swap (σ a) (c : ℕ), swap_mem_finitaryPerm _ _, rfl⟩

/-- The group von Neumann algebra of the finitary permutations of `ℕ` is a factor of type
II₁. -/
theorem isIIOneFactor_groupVN_finitaryPerm : (groupVN finitaryPerm).IsIIOneFactor := by
  refine isIIOneFactor_groupVN finitaryPerm ⟨Equiv.swap 0 1, swap_mem_finitaryPerm 0 1, ?_⟩
    (fun g _ hg => finitaryPerm_conjClass_infinite g hg)
  intro h
  have := congrArg (fun τ : Equiv.Perm ℕ => τ 0) h
  simp at this


/-- The algebras `groupSpan (permBelow n)` increase with `n`. -/
theorem groupSpan_permBelow_mono : Monotone fun n => groupSpan (permBelow n) :=
  fun _ _ hmn => groupSpan_mono (permBelow_mono hmn)

/-- Each algebra `groupSpan (permBelow n)` is finite-dimensional. -/
theorem finiteDimensional_groupSpan_permBelow (n : ℕ) :
    FiniteDimensional ℂ (groupSpan (permBelow n)) := by
  have := finite_permBelow n
  exact finiteDimensional_groupSpan (permBelow n)

/-- `L(S_∞)` is the weak operator closure of the union of the finite-dimensional algebras
`groupSpan (permBelow n)`. -/
theorem image_ofCLM_groupVN_finitaryPerm :
    (ContinuousLinearMapWOT.ofCLM '' (groupVN finitaryPerm :
        Set (GroupL2 (Equiv.Perm ℕ) →L[ℂ] GroupL2 (Equiv.Perm ℕ))) :
      Set (GroupL2 (Equiv.Perm ℕ) →WOT[ℂ] GroupL2 (Equiv.Perm ℕ))) =
      closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, (groupSpan (permBelow n) :
        Set (GroupL2 (Equiv.Perm ℕ) →L[ℂ] GroupL2 (Equiv.Perm ℕ)))) := by
  rw [image_ofCLM_groupVN, coe_groupSpan_eq_iUnion finitaryPerm permBelow permBelow_mono
    coe_finitaryPerm]

end FinitaryPerm

end GroupVonNeumann
