import Canon.Subfactor.Witnesses.IndexTwoSubgroup
import Canon.VonNeumann.Witnesses.FinitaryPermutations
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# The even finitary permutations: a hyperfinite subfactor of index two

The group `S_∞` of finitary permutations of `ℕ` carries the sign homomorphism
(`GroupVonNeumann.finitarySign`), whose kernel `A_∞` (`GroupVonNeumann.evenFinitaryPerm`) is a
subgroup of index two: transpositions are odd and the product of two odd permutations is even.
Every nontrivial finitary permutation has infinitely many conjugates under `A_∞`, so the
construction of `Canon.Subfactor.Witnesses.IndexTwoSubgroup` applies: the von Neumann algebra
`L(S_∞)`, realised on `ℓ²(S_∞)`, and the fixed points of its sign automorphism are factors of
type II₁, the second of index two in the first.

Moreover `L(S_∞)` is the weak operator closure of the increasing union of the group algebras of
the finite symmetric groups, which are finite-dimensional: it is hyperfinite. This gives an
example of a subfactor of index two of the hyperfinite factor of type II₁.

The file only provides examples and lemmas; it defines no notion of the library.

## Main results

* `GroupVonNeumann.finitarySign`, `GroupVonNeumann.finitarySign_swap`: the sign of a finitary
  permutation, with value `-1` on transpositions;
* `GroupVonNeumann.infinite_conj_evenFinitaryPerm`: conjugacy classes under `A_∞`;
* `GroupVonNeumann.isIIOneFactor_fixedVN_evenFinitaryPerm`,
  `GroupVonNeumann.isIIOneFactor_groupVN_top_finitaryPerm`: the two factors of type II₁;
* `GroupVonNeumann.image_ofCLM_groupVN_top_finitaryPerm`: `L(S_∞)` on `ℓ²(S_∞)` is the weak
  operator closure of an increasing union of finite-dimensional `*`-algebras.
-/

namespace GroupVonNeumann

/-- A permutation that fixes every number `x ≥ n` keeps the set of the numbers below `n`. -/
theorem apply_mem_range_iff {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : σ ∈ permBelow n) (x : ℕ) :
    σ x ∈ Finset.range n ↔ x ∈ Finset.range n := by
  rw [Finset.mem_range, Finset.mem_range]
  constructor
  · intro h
    by_contra hx
    rw [hσ x (not_lt.mp hx)] at h
    exact hx h
  · exact apply_lt_of_mem_permBelow hσ

/-- The sign of a permutation of `ℕ` that fixes every number `x ≥ n`: the sign of the
permutation that it induces on the numbers below `n`. -/
def signBelow (n : ℕ) (σ : Equiv.Perm ℕ) (hσ : σ ∈ permBelow n) : ℤˣ :=
  Equiv.Perm.sign (σ.subtypePerm (p := (· ∈ Finset.range n)) (apply_mem_range_iff hσ))

/-- The sign does not depend on the bound. -/
theorem signBelow_eq_of_le {n m : ℕ} (hnm : n ≤ m) {σ : Equiv.Perm ℕ} (hσ : σ ∈ permBelow n) :
    signBelow m σ (permBelow_mono hnm hσ) = signBelow n σ hσ := by
  unfold signBelow
  let f : ↥(Finset.range n) ↪ ↥(Finset.range m) :=
    ⟨fun x => ⟨x.1, Finset.range_subset_range.2 hnm x.2⟩,
      fun x y h => Subtype.ext (congrArg (fun t : ↥(Finset.range m) => t.1) h)⟩
  have e : σ.subtypePerm (p := (· ∈ Finset.range m))
      (apply_mem_range_iff (permBelow_mono hnm hσ)) =
      (σ.subtypePerm (p := (· ∈ Finset.range n))
        (apply_mem_range_iff hσ)).viaFintypeEmbedding f := by
    refine Equiv.ext fun x => ?_
    by_cases hx : x.1 < n
    · have hx' : x = f ⟨x.1, Finset.mem_range.2 hx⟩ := rfl
      rw [hx', Equiv.Perm.viaFintypeEmbedding_apply_image]
      rfl
    · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range]
      · exact Subtype.ext (hσ x.1 (not_lt.mp hx))
      · rintro ⟨y, rfl⟩
        exact hx (Finset.mem_range.1 y.2)
  rw [e, Equiv.Perm.viaFintypeEmbedding_sign]

/-- The sign does not depend on the bound. -/
theorem signBelow_eq {n m : ℕ} {σ : Equiv.Perm ℕ} (hn : σ ∈ permBelow n) (hm : σ ∈ permBelow m) :
    signBelow n σ hn = signBelow m σ hm := by
  rw [← signBelow_eq_of_le (le_max_left n m) hn, ← signBelow_eq_of_le (le_max_right n m) hm]

/-- The sign is multiplicative. -/
theorem signBelow_mul (n : ℕ) {σ τ : Equiv.Perm ℕ} (hσ : σ ∈ permBelow n)
    (hτ : τ ∈ permBelow n) :
    signBelow n (σ * τ) ((permBelow n).mul_mem hσ hτ) = signBelow n σ hσ * signBelow n τ hτ := by
  unfold signBelow
  rw [← map_mul, Equiv.Perm.subtypePerm_mul]

/-- The sign of a transposition is `-1`. -/
theorem signBelow_swap {n a b : ℕ} (hab : a ≠ b) (h : Equiv.swap a b ∈ permBelow n) :
    signBelow n (Equiv.swap a b) h = -1 := by
  have ha : a < n := by
    by_contra ha
    have h1 := h a (not_lt.mp ha)
    rw [Equiv.swap_apply_left] at h1
    exact hab h1.symm
  have hb : b < n := by
    by_contra hb
    have h1 := h b (not_lt.mp hb)
    rw [Equiv.swap_apply_right] at h1
    exact hab h1
  unfold signBelow
  have e : (Equiv.swap a b).subtypePerm (p := (· ∈ Finset.range n)) (apply_mem_range_iff h) =
      Equiv.swap (⟨a, Finset.mem_range.2 ha⟩ : ↥(Finset.range n)) ⟨b, Finset.mem_range.2 hb⟩ := by
    refine Equiv.ext fun x => Subtype.ext ?_
    show Equiv.swap a b x.1 = ((Equiv.swap (⟨a, Finset.mem_range.2 ha⟩ : ↥(Finset.range n))
      ⟨b, Finset.mem_range.2 hb⟩ x : ↥(Finset.range n)) : ℕ)
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    by_cases h1 : x.1 = a
    · have h1' : x = ⟨a, Finset.mem_range.2 ha⟩ := Subtype.ext h1
      rw [if_pos h1, if_pos h1']
    · have h1' : x ≠ ⟨a, Finset.mem_range.2 ha⟩ := fun h' => h1 (congrArg Subtype.val h')
      rw [if_neg h1, if_neg h1']
      by_cases h2 : x.1 = b
      · have h2' : x = ⟨b, Finset.mem_range.2 hb⟩ := Subtype.ext h2
        rw [if_pos h2, if_pos h2']
      · have h2' : x ≠ ⟨b, Finset.mem_range.2 hb⟩ := fun h' => h2 (congrArg Subtype.val h')
        rw [if_neg h2, if_neg h2']
  rw [e]
  exact Equiv.Perm.sign_swap (fun h' => hab (congrArg Subtype.val h'))

/-- The sign of equal permutations is the same, whatever the bounds. -/
theorem signBelow_congr {n m : ℕ} {σ τ : Equiv.Perm ℕ} (h : σ = τ) (hn : σ ∈ permBelow n)
    (hm : τ ∈ permBelow m) : signBelow n σ hn = signBelow m τ hm := by
  subst h
  exact signBelow_eq hn hm

/-- A finitary permutation fixes every number from some point on. -/
theorem exists_mem_permBelow (σ : ↥finitaryPerm) : ∃ n, (σ : Equiv.Perm ℕ) ∈ permBelow n :=
  σ.2

/-- The sign of a finitary permutation of `ℕ`, as a homomorphism to the group `{1, -1}`. -/
noncomputable def finitarySign : ↥finitaryPerm →* ℤˣ :=
  MonoidHom.mk' (fun σ => signBelow (Classical.choose (exists_mem_permBelow σ)) σ.1
    (Classical.choose_spec (exists_mem_permBelow σ))) (by
    intro σ τ
    have hσ := Classical.choose_spec (exists_mem_permBelow σ)
    have hτ := Classical.choose_spec (exists_mem_permBelow τ)
    have hσ' := permBelow_mono (le_max_left (Classical.choose (exists_mem_permBelow σ))
      (Classical.choose (exists_mem_permBelow τ))) hσ
    have hτ' := permBelow_mono (le_max_right (Classical.choose (exists_mem_permBelow σ))
      (Classical.choose (exists_mem_permBelow τ))) hτ
    calc signBelow _ (σ * τ : ↥finitaryPerm).1
          (Classical.choose_spec (exists_mem_permBelow (σ * τ)))
        = signBelow _ (σ.1 * τ.1) ((permBelow _).mul_mem hσ' hτ') := signBelow_congr rfl _ _
      _ = signBelow _ σ.1 hσ' * signBelow _ τ.1 hτ' := signBelow_mul _ hσ' hτ'
      _ = signBelow _ σ.1 hσ * signBelow _ τ.1 hτ := by
        rw [signBelow_eq hσ hσ', signBelow_eq hτ hτ'])

/-- The sign of a finitary permutation is computed below any bound of its support. -/
theorem finitarySign_apply (σ : ↥finitaryPerm) {n : ℕ} (h : (σ : Equiv.Perm ℕ) ∈ permBelow n) :
    finitarySign σ = signBelow n σ h :=
  signBelow_eq (Classical.choose_spec (exists_mem_permBelow σ)) h

/-- The sign of a transposition is `-1`. -/
theorem finitarySign_swap {a b : ℕ} (hab : a ≠ b) :
    finitarySign ⟨Equiv.swap a b, swap_mem_finitaryPerm a b⟩ = -1 := by
  obtain ⟨n, hn⟩ := exists_mem_permBelow ⟨Equiv.swap a b, swap_mem_finitaryPerm a b⟩
  rw [finitarySign_apply _ hn]
  exact signBelow_swap hab hn

/-- The even finitary permutations of `ℕ`: the kernel of the sign. -/
noncomputable def evenFinitaryPerm : Subgroup ↥finitaryPerm :=
  finitarySign.ker

/-- A finitary permutation is even exactly when its sign is `1`. -/
theorem mem_evenFinitaryPerm_iff {σ : ↥finitaryPerm} :
    σ ∈ evenFinitaryPerm ↔ finitarySign σ = 1 :=
  MonoidHom.mem_ker

/-- The product of two odd permutations is even. -/
theorem mul_mem_evenFinitaryPerm_of_notMem {σ τ : ↥finitaryPerm} (hσ : σ ∉ evenFinitaryPerm)
    (hτ : τ ∉ evenFinitaryPerm) : σ * τ ∈ evenFinitaryPerm := by
  rw [mem_evenFinitaryPerm_iff] at hσ hτ ⊢
  rw [map_mul, (Int.units_eq_one_or _).resolve_left hσ, (Int.units_eq_one_or _).resolve_left hτ]
  rfl

/-- Transpositions are odd. -/
theorem swap_notMem_evenFinitaryPerm {a b : ℕ} (hab : a ≠ b) :
    (⟨Equiv.swap a b, swap_mem_finitaryPerm a b⟩ : ↥finitaryPerm) ∉ evenFinitaryPerm := by
  rw [mem_evenFinitaryPerm_iff, finitarySign_swap hab]
  decide

/-- The product of two transpositions is even. -/
theorem swap_mul_swap_mem_evenFinitaryPerm {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d) :
    (⟨Equiv.swap a b, swap_mem_finitaryPerm a b⟩ : ↥finitaryPerm) *
      ⟨Equiv.swap c d, swap_mem_finitaryPerm c d⟩ ∈ evenFinitaryPerm :=
  mul_mem_evenFinitaryPerm_of_notMem (swap_notMem_evenFinitaryPerm hab)
    (swap_notMem_evenFinitaryPerm hcd)

/-- Some even finitary permutation is not the identity. -/
theorem exists_mem_evenFinitaryPerm_ne_one : ∃ g ∈ evenFinitaryPerm, g ≠ 1 := by
  refine ⟨_, swap_mul_swap_mem_evenFinitaryPerm (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide), ?_⟩
  intro h
  have h1 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm ℕ) 0 = (1 : Equiv.Perm ℕ) 0 :=
    congrArg (fun τ : ↥finitaryPerm => (τ : Equiv.Perm ℕ) 0) h
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (a := 2) (b := 3) (x := 0) (by decide)
    (by decide), Equiv.swap_apply_left, Equiv.Perm.one_apply] at h1
  exact absurd h1 (by decide)

/-- Every nontrivial finitary permutation of `ℕ` has infinitely many conjugates under the even
finitary permutations. -/
theorem infinite_conj_evenFinitaryPerm (g : ↥finitaryPerm) (hg : g ≠ 1) :
    {k : ↥finitaryPerm | ∃ h ∈ evenFinitaryPerm, k = h * g * h⁻¹}.Infinite := by
  obtain ⟨a, ha⟩ : ∃ a, (g : Equiv.Perm ℕ) a ≠ a := by
    by_contra h
    refine hg (Subtype.ext (Equiv.ext fun x => ?_))
    by_contra hx
    exact h ⟨x, hx⟩
  have hfin : ({a, (g : Equiv.Perm ℕ) a} : Set ℕ).Finite := Set.toFinite _
  have hinf : Infinite ↥(({a, (g : Equiv.Perm ℕ) a} : Set ℕ)ᶜ) :=
    Set.infinite_coe_iff.mpr hfin.infinite_compl
  have key : ∀ e : ℕ, e ≠ a → e ≠ (g : Equiv.Perm ℕ) a →
      (Equiv.swap ((g : Equiv.Perm ℕ) a) e *
          Equiv.swap (a + (g : Equiv.Perm ℕ) a + e + 1) (a + (g : Equiv.Perm ℕ) a + e + 2) *
        (g : Equiv.Perm ℕ) *
        (Equiv.swap ((g : Equiv.Perm ℕ) a) e *
          Equiv.swap (a + (g : Equiv.Perm ℕ) a + e + 1)
            (a + (g : Equiv.Perm ℕ) a + e + 2))⁻¹) a = e := by
    intro e he1 he2
    rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm he1),
      Equiv.swap_apply_of_ne_of_ne (a := a + (g : Equiv.Perm ℕ) a + e + 1)
        (b := a + (g : Equiv.Perm ℕ) a + e + 2) (x := a) (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (a := a + (g : Equiv.Perm ℕ) a + e + 1)
        (b := a + (g : Equiv.Perm ℕ) a + e + 2) (x := (g : Equiv.Perm ℕ) a) (by omega) (by omega),
      Equiv.swap_apply_left]
  refine Set.infinite_of_injective_forall_mem
    (f := fun c : ↥(({a, (g : Equiv.Perm ℕ) a} : Set ℕ)ᶜ) =>
      ((⟨Equiv.swap ((g : Equiv.Perm ℕ) a) (c : ℕ), swap_mem_finitaryPerm _ _⟩ : ↥finitaryPerm) *
          ⟨Equiv.swap (a + (g : Equiv.Perm ℕ) a + (c : ℕ) + 1)
            (a + (g : Equiv.Perm ℕ) a + (c : ℕ) + 2), swap_mem_finitaryPerm _ _⟩) * g *
        ((⟨Equiv.swap ((g : Equiv.Perm ℕ) a) (c : ℕ), swap_mem_finitaryPerm _ _⟩ :
            ↥finitaryPerm) *
          ⟨Equiv.swap (a + (g : Equiv.Perm ℕ) a + (c : ℕ) + 1)
            (a + (g : Equiv.Perm ℕ) a + (c : ℕ) + 2), swap_mem_finitaryPerm _ _⟩)⁻¹) ?_ ?_
  · intro c d hcd
    have hc : (c : ℕ) ≠ a ∧ (c : ℕ) ≠ (g : Equiv.Perm ℕ) a := by
      have := c.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
      exact this
    have hd : (d : ℕ) ≠ a ∧ (d : ℕ) ≠ (g : Equiv.Perm ℕ) a := by
      have := d.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
      exact this
    have h1 := congrArg (fun τ : ↥finitaryPerm => (τ : Equiv.Perm ℕ) a) hcd
    have h2 := (key _ hc.1 hc.2).symm.trans (h1.trans (key _ hd.1 hd.2))
    exact Subtype.ext h2
  · intro c
    have hc : (c : ℕ) ≠ (g : Equiv.Perm ℕ) a := by
      have := c.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
      exact this.2
    exact ⟨_, swap_mul_swap_mem_evenFinitaryPerm (Ne.symm hc) (by omega), rfl⟩

/-- Inside the group of finitary permutations, those that fix every number `x ≥ n` form a
finite group. -/
theorem finite_subgroupOf_permBelow (n : ℕ) :
    Finite ↥((permBelow n).subgroupOf finitaryPerm) := by
  have := finite_permBelow n
  exact Finite.of_injective
    (fun σ : ↥((permBelow n).subgroupOf finitaryPerm) =>
      (⟨σ.1.1, Subgroup.mem_subgroupOf.1 σ.2⟩ : ↥(permBelow n)))
    (fun σ τ h => Subtype.ext (Subtype.ext (congrArg (fun t : ↥(permBelow n) => t.1) h)))

/-- These groups increase with `n`. -/
theorem subgroupOf_permBelow_mono : Monotone fun n => (permBelow n).subgroupOf finitaryPerm :=
  fun _ _ hmn _ hσ => Subgroup.mem_subgroupOf.2 (permBelow_mono hmn (Subgroup.mem_subgroupOf.1 hσ))

/-- The group of finitary permutations is the union of these groups. -/
theorem coe_top_finitaryPerm :
    ((⊤ : Subgroup ↥finitaryPerm) : Set ↥finitaryPerm) =
      ⋃ n, (((permBelow n).subgroupOf finitaryPerm : Subgroup ↥finitaryPerm) :
        Set ↥finitaryPerm) := by
  ext σ
  simp only [Subgroup.coe_top, Set.mem_univ, Set.mem_iUnion, SetLike.mem_coe, true_iff]
  obtain ⟨n, hn⟩ := exists_mem_permBelow σ
  exact ⟨n, Subgroup.mem_subgroupOf.2 hn⟩

/-- The group algebras of the finite symmetric groups inside the finitary permutations
increase. -/
theorem groupSpan_subgroupOf_permBelow_mono :
    Monotone fun n => groupSpan ((permBelow n).subgroupOf finitaryPerm) :=
  fun _ _ hmn => groupSpan_mono (subgroupOf_permBelow_mono hmn)

/-- Each of these group algebras is finite-dimensional. -/
theorem finiteDimensional_groupSpan_subgroupOf_permBelow (n : ℕ) :
    FiniteDimensional ℂ (groupSpan ((permBelow n).subgroupOf finitaryPerm)) := by
  have := finite_subgroupOf_permBelow n
  exact finiteDimensional_groupSpan ((permBelow n).subgroupOf finitaryPerm)

/-- The von Neumann algebra of the group of finitary permutations, acting on the square
summable functions on that group, is the weak operator closure of the union of the group
algebras of the finite symmetric groups. -/
theorem image_ofCLM_groupVN_top_finitaryPerm :
    (ContinuousLinearMapWOT.ofCLM '' (groupVN (⊤ : Subgroup ↥finitaryPerm) :
        Set (GroupL2 ↥finitaryPerm →L[ℂ] GroupL2 ↥finitaryPerm)) :
      Set (GroupL2 ↥finitaryPerm →WOT[ℂ] GroupL2 ↥finitaryPerm)) =
      closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n,
        (groupSpan ((permBelow n).subgroupOf finitaryPerm) :
          Set (GroupL2 ↥finitaryPerm →L[ℂ] GroupL2 ↥finitaryPerm))) := by
  rw [image_ofCLM_groupVN, coe_groupSpan_eq_iUnion ⊤
    (fun n => (permBelow n).subgroupOf finitaryPerm) subgroupOf_permBelow_mono
    coe_top_finitaryPerm]

/-- The fixed points of the sign automorphism of the von Neumann algebra of the finitary
permutations form a factor of type II₁. -/
theorem isIIOneFactor_fixedVN_evenFinitaryPerm : (fixedVN evenFinitaryPerm).IsIIOneFactor :=
  isIIOneFactor_fixedVN evenFinitaryPerm exists_mem_evenFinitaryPerm_ne_one
    infinite_conj_evenFinitaryPerm

/-- The von Neumann algebra of the group of finitary permutations, acting on the square
summable functions on that group, is a factor of type II₁. -/
theorem isIIOneFactor_groupVN_top_finitaryPerm :
    (groupVN (⊤ : Subgroup ↥finitaryPerm)).IsIIOneFactor :=
  isIIOneFactor_groupVN_top_of_subgroup evenFinitaryPerm exists_mem_evenFinitaryPerm_ne_one
    infinite_conj_evenFinitaryPerm

end GroupVonNeumann
