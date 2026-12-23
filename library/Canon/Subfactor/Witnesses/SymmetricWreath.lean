import Canon.Subfactor.Witnesses.CyclicQuotient
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Group von Neumann algebras of an extension by a finite group

Let `π` be a homomorphism from a group `G` onto a finite group `Q`, with kernel `K`, and suppose
that every nontrivial element of `G` has infinitely many conjugates under `K`. Then `L(G)` is
the crossed product of the factor `L(K)` of type II₁ by an outer action of `Q`, and the
subgroups `H` of `Q` give the intermediate subfactors `L(π⁻¹ H)`, the crossed products by `H`.
This file provides the algebraic description of these inclusions: the left translations
normalise `L(K)`, the coset decomposition of `L(G)` and of `L(π⁻¹ H)` over `L(K)`, and the
conditional expectation as a linear map of the algebra `L(G)`.

The example is the wreath product of the group of the permutations of `ℕ` by the symmetric
group on three letters, with `H` the stabiliser of a letter: a subfactor of index three of the
kind `N ⋊ S₂ ⊆ N ⋊ S₃`.

## Main results

* `GroupVonNeumann.leftRegularUnit_mul_mul_inv_mem`: the left translations normalise the von
  Neumann algebra of a normal subgroup.
* `GroupVonNeumann.exists_eq_sum_mul_leftRegularUnit`,
  `GroupVonNeumann.eq_zero_of_sum_mul_leftRegularUnit_eq_zero`: the coset decomposition and its
  uniqueness.
* `GroupVonNeumann.exists_linearMap_expectation`: the conditional expectation onto the von
  Neumann algebra of a subgroup, as a linear map.
* `GroupVonNeumann.infinite_conj_ker_rightHom`: in a wreath product, the conjugates of a
  nontrivial element under the base group.
* `GroupVonNeumann.jonesIndex_groupVN_comap_stabilizer`,
  `GroupVonNeumann.jonesIndex_groupVN_ker_rightHom_perm`: the index three of the stabiliser of a
  letter and the index six of the base group.
-/

open scoped ENNReal ComplexConjugate InnerProductSpace

namespace GroupVonNeumann

section Normal

variable {G : Type*} [Group G]

/-- Conjugation by a left translation preserves the von Neumann algebra of a normal subgroup. -/
theorem leftRegular_mul_mul_leftRegular_inv_mem (K : Subgroup G) [K.Normal] (g : G)
    {x : GroupL2 G →L[ℂ] GroupL2 G} (hx : x ∈ groupVN K) :
    leftRegular G g * x * leftRegular G g⁻¹ ∈ groupVN K := by
  have hxG : x ∈ groupVN (⊤ : Subgroup G) := groupVN_mono le_top hx
  have hL : ∀ k : G, leftRegular G k ∈ groupVN (⊤ : Subgroup G) := fun k =>
    leftRegular_mem_groupVN (Subgroup.mem_top k)
  have hmem : leftRegular G g * x * leftRegular G g⁻¹ ∈ groupVN (⊤ : Subgroup G) :=
    mul_mem (mul_mem (hL g) hxG) (hL g⁻¹)
  refine (mem_groupVN_iff_of_mem_top hmem).2 fun k hk => ?_
  show leftRegular G g (x (leftRegular G g⁻¹ (delta 1))) k = 0
  rw [leftRegular_delta, mul_one, leftRegular_apply,
    apply_delta_of_comm (mul_rightRegular_of_mem_groupVN hx), inv_inv]
  refine apply_delta_one_eq_zero_of_notMem hx fun h => hk ?_
  have h1 := ‹K.Normal›.conj_mem _ h g
  simpa [mul_assoc] using h1

/-- The left translations normalise the von Neumann algebra of a normal subgroup `K`, inside the
algebra `L(G)`. -/
theorem leftRegularUnit_mul_mul_inv_mem (K : Subgroup G) [K.Normal] (g : G)
    {x : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra}
    (hx : x ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
      (groupVN K).toSubalgebra) :
    ↑(leftRegularUnit g) * x * ↑(leftRegularUnit g)⁻¹ ∈
        Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val (groupVN K).toSubalgebra ∧
      ↑(leftRegularUnit g)⁻¹ * x * ↑(leftRegularUnit g) ∈
        Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val (groupVN K).toSubalgebra := by
  refine ⟨leftRegular_mul_mul_leftRegular_inv_mem K g hx, ?_⟩
  have h := leftRegular_mul_mul_leftRegular_inv_mem K g⁻¹ hx
  rw [inv_inv] at h
  exact h

/-- The trace-preserving conditional expectation onto the von Neumann algebra of a subgroup `Λ`,
as a linear map of the algebra `L(G)`: it takes its values in `L(Λ)`, is a bimodule map over
`L(Λ)`, fixes `L(Λ)` and kills the left translations by the elements outside `Λ`. -/
theorem exists_linearMap_expectation (Λ : Subgroup G) :
    ∃ E : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra →ₗ[ℂ] ↥(groupVN (⊤ : Subgroup G)).toSubalgebra,
      (∀ m, E m ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
        (groupVN Λ).toSubalgebra) ∧
      (∀ n ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
        (groupVN Λ).toSubalgebra, ∀ m, E (n * m) = n * E m) ∧
      (∀ n ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
        (groupVN Λ).toSubalgebra, ∀ m, E (m * n) = E m * n) ∧
      (∀ n ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
        (groupVN Λ).toSubalgebra, E n = n) ∧
      ∀ g : G, g ∉ Λ → E ↑(leftRegularUnit g) = 0 := by
  have hτ := isTrace_groupVN (⊤ : Subgroup G)
  have hNM : groupVN Λ ≤ groupVN (⊤ : Subgroup G) := groupVN_mono le_top
  obtain ⟨-, h1, h2, h3, -, h5, h6⟩ := hτ.isExpectation_traceExpectation hNM
  refine ⟨
    { toFun := fun x => ⟨VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace x,
        hNM (h1 x x.2)⟩
      map_add' := fun x y => Subtype.ext (h2 x x.2 y y.2)
      map_smul' := fun c x => Subtype.ext (h3 c x x.2) },
    fun m => h1 m m.2, fun n hn m => Subtype.ext ?_, fun n hn m => Subtype.ext ?_,
    fun n hn => Subtype.ext (h6 n hn), fun g hg => Subtype.ext ?_⟩
  · have h := h5 n hn m m.2 1 (one_mem _)
    rw [mul_one, mul_one] at h
    exact h
  · have h := h5 1 (one_mem _) m m.2 n hn
    rw [one_mul, one_mul] at h
    exact h
  · exact traceExpectation_leftRegular_of_notMem Λ hg

/-- Coset decomposition over a subgroup `K` with finitely many right cosets `K r i`: every
element of `L(G)` is a sum of elements of `L(K)` times the left translations by the `r i`, and
for an element of the von Neumann algebra of an intermediate subgroup `Λ` only the cosets inside
`Λ` occur. -/
theorem exists_eq_sum_mul_leftRegularUnit (K : Subgroup G) {ι : Type*} [Fintype ι] (r : ι → G)
    (hr : ∀ k : G, ∃! i, k * (r i)⁻¹ ∈ K) {Λ : Subgroup G} (hKΛ : K ≤ Λ)
    {m : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra}
    (hm : m ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
      (groupVN Λ).toSubalgebra) :
    ∃ a : ι → ↥(groupVN (⊤ : Subgroup G)).toSubalgebra,
      (∀ i, a i ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
        (groupVN K).toSubalgebra) ∧
      (∀ i, r i ∉ Λ → a i = 0) ∧ m = ∑ i, a i * ↑(leftRegularUnit (r i)) := by
  have hτ := isTrace_groupVN (⊤ : Subgroup G)
  have hNM : groupVN K ≤ groupVN (⊤ : Subgroup G) := groupVN_mono le_top
  have hL : ∀ k : G, leftRegular G k ∈ groupVN (⊤ : Subgroup G) := fun k =>
    leftRegular_mem_groupVN (Subgroup.mem_top k)
  have hdb := isDualBasis_groupVN K (fun j => r ((Fintype.equivFin ι).symm j)) (fun k => by
    obtain ⟨i, hi, hu⟩ := hr k
    refine ⟨Fintype.equivFin ι i, by simpa using hi, fun j hj => ?_⟩
    rw [← hu _ hj, Equiv.apply_symm_apply])
  have hmem : ∀ i, VonNeumannAlgebra.traceExpectation (groupVN K) groupTrace
      (m.1 * leftRegular G (r i)⁻¹) ∈ groupVN K := fun i =>
    hτ.traceExpectation_mem hNM (mul_mem m.2 (hL _))
  refine ⟨fun i => ⟨VonNeumannAlgebra.traceExpectation (groupVN K) groupTrace
    (m.1 * leftRegular G (r i)⁻¹), hNM (hmem i)⟩, fun i => hmem i,
    fun i hi => Subtype.ext ?_, Subtype.ext ?_⟩
  · show VonNeumannAlgebra.traceExpectation (groupVN K) groupTrace
      (m.1 * leftRegular G (r i)⁻¹) = 0
    refine eq_zero_of_comm_of_apply_delta_one (mul_rightRegular_of_mem_groupVN (hmem i)) ?_
    rw [traceExpectation_apply_delta_one K (mul_mem m.2 (hL _))]
    ext k
    by_cases hk : k ∈ (K : Set G)
    · rw [restrictProj_apply_of_mem _ hk]
      show m.1 (leftRegular G (r i)⁻¹ (delta 1)) k = 0
      rw [leftRegular_delta, mul_one, apply_delta_of_comm (mul_rightRegular_of_mem_groupVN m.2),
        inv_inv]
      refine apply_delta_one_eq_zero_of_notMem hm fun h => hi ?_
      have h1 := Λ.mul_mem (Λ.inv_mem (hKΛ hk)) h
      simpa using h1
    · rw [restrictProj_apply_of_notMem _ hk]
      rfl
  · have h := hdb.2.2.2.2 m.1 m.2
    rw [AddSubmonoidClass.coe_finsetSum, ← Equiv.sum_comp (Fintype.equivFin ι).symm]
    exact h.symm

/-- The left translations, as units of `L(G)`, multiply as the group elements do. -/
theorem leftRegularUnit_mul (g h : G) :
    leftRegularUnit (g * h) = leftRegularUnit g * leftRegularUnit h :=
  Units.ext (Subtype.ext (leftRegular_mul g h))

/-- The left translation by the unit of the group is the unit of `L(G)`. -/
theorem leftRegularUnit_one : leftRegularUnit (1 : G) = 1 :=
  Units.ext (Subtype.ext leftRegular_one)

/-- The inverse of a left translation is the left translation by the inverse. -/
theorem leftRegularUnit_inv (g : G) : (leftRegularUnit g)⁻¹ = leftRegularUnit g⁻¹ :=
  Units.ext rfl

/-- The coset decomposition over a subgroup `K` is unique: if a sum of elements of `L(K)` times
the left translations by representatives `r i` of the right cosets of `K` vanishes, then all the
coefficients vanish. -/
theorem eq_zero_of_sum_mul_leftRegularUnit_eq_zero (K : Subgroup G) {ι : Type*} [Fintype ι]
    (r : ι → G) (hr : ∀ k : G, ∃! i, k * (r i)⁻¹ ∈ K)
    (a : ι → ↥(groupVN (⊤ : Subgroup G)).toSubalgebra)
    (ha : ∀ i, a i ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
      (groupVN K).toSubalgebra)
    (h : ∑ i, a i * ↑(leftRegularUnit (r i)) = 0) (i : ι) : a i = 0 := by
  classical
  obtain ⟨E, -, hE, -, hE1, hE0⟩ := exists_linearMap_expectation K
  have h1 := congrArg (fun x => E (x * ↑(leftRegularUnit (r i))⁻¹)) h
  simp only [Finset.sum_mul, map_sum, zero_mul, map_zero] at h1
  rw [Finset.sum_eq_single i] at h1
  · rw [mul_assoc, Units.mul_inv, mul_one, hE1 _ (ha i)] at h1
    exact h1
  · intro j _ hji
    rw [mul_assoc, hE _ (ha j), ← Units.val_mul, leftRegularUnit_inv, ← leftRegularUnit_mul,
      hE0, mul_zero]
    intro hmem
    obtain ⟨i', -, huniq⟩ := hr (r j)
    have h1 : r j * (r j)⁻¹ ∈ K := by
      rw [mul_inv_cancel]
      exact K.one_mem
    exact hji ((huniq j h1).trans (huniq i hmem).symm)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end Normal

section Section

variable {G : Type*} [Group G] {Q : Type*} [Group Q]

/-- The values of a section `r` of a group homomorphism `π` represent the right cosets of its
kernel. -/
theorem existsUnique_mul_inv_mem_ker_of_section (π : G →* Q) (r : Q → G)
    (hr : ∀ q, π (r q) = q) (k : G) : ∃! q, k * (r q)⁻¹ ∈ π.ker := by
  have key : ∀ q, k * (r q)⁻¹ ∈ π.ker ↔ π k = q := fun q => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hr, mul_inv_eq_one]
  exact ⟨π k, (key _).2 rfl, fun q hq => ((key q).1 hq).symm⟩

/-- Let `π` be a homomorphism from `G` onto a finite group `Q`, with a section `r`, and `H` a
subgroup of `Q`. Every element of the von Neumann algebra of the preimage of `H` is a sum, over
the elements `q` of `H`, of elements of the von Neumann algebra of the kernel of `π` times the
left translations by the `r q`. -/
theorem exists_eq_sum_mul_leftRegularUnit_of_section [Fintype Q] (π : G →* Q) (r : Q → G)
    (hr : ∀ q, π (r q) = q) (H : Subgroup Q) {m : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra}
    (hm : m ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
      (groupVN (H.comap π)).toSubalgebra) :
    ∃ a : Q → ↥(groupVN (⊤ : Subgroup G)).toSubalgebra,
      (∀ q, a q ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
        (groupVN π.ker).toSubalgebra) ∧
      (∀ q, q ∉ H → a q = 0) ∧ m = ∑ q, a q * ↑(leftRegularUnit (r q)) := by
  obtain ⟨a, ha, h0, hsum⟩ := exists_eq_sum_mul_leftRegularUnit π.ker r
    (existsUnique_mul_inv_mem_ker_of_section π r hr) (Λ := H.comap π)
    (fun k hk => by
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hk]
      exact H.one_mem) hm
  refine ⟨a, ha, fun q hq => h0 q fun h => hq ?_, hsum⟩
  rw [Subgroup.mem_comap, hr] at h
  exact h

/-- Let `π` be a homomorphism from `G` onto a finite group `Q`, with a section `r` that sends
`1` to `1`, and `H = {1, s}` a subgroup of order two of `Q`. Every element of the von Neumann
algebra of the preimage of `H` is `a + b λ(r s)` with `a` and `b` in the von Neumann algebra of
the kernel of `π`. -/
theorem exists_eq_add_mul_leftRegularUnit_of_section [Fintype Q] (π : G →* Q) (r : Q → G)
    (hr : ∀ q, π (r q) = q) (hr1 : r 1 = 1) (H : Subgroup Q) {s : Q} (hs : s ≠ 1)
    (hH : ∀ q ∈ H, q = 1 ∨ q = s) {m : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra}
    (hm : m ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
      (groupVN (H.comap π)).toSubalgebra) :
    ∃ a ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
        (groupVN π.ker).toSubalgebra,
      ∃ b ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
        (groupVN π.ker).toSubalgebra, m = a + b * ↑(leftRegularUnit (r s)) := by
  obtain ⟨a, ha, h0, hsum⟩ := exists_eq_sum_mul_leftRegularUnit_of_section π r hr H hm
  refine ⟨a 1, ha 1, a s, ha s, ?_⟩
  rw [hsum, Finset.sum_eq_add (1 : Q) s (Ne.symm hs)
    (fun q _ hq => by
      rw [h0 q fun h => (hH q h).elim hq.1 hq.2, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), hr1,
    leftRegularUnit_one, Units.val_one, mul_one]

/-- The von Neumann algebra of a subgroup `Λ` is a factor of type II₁ when every nontrivial
element of the group has infinitely many conjugates under a nontrivial subgroup `K` of `Λ`. -/
theorem isIIOneFactor_groupVN_of_le {K Λ : Subgroup G} (hKΛ : K ≤ Λ) (hne : ∃ g ∈ K, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ K, k = h * g * h⁻¹}.Infinite) :
    (groupVN Λ).IsIIOneFactor := by
  obtain ⟨g, hg, hg1⟩ := hne
  exact isIIOneFactor_groupVN Λ ⟨g, hKΛ hg, hg1⟩ fun g _ hg =>
    (hICC g hg).mono fun k hk => by
      obtain ⟨h, hh, e⟩ := hk
      exact ⟨h, hKΛ hh, e⟩

end Section

section Wreath

variable {A : Type*} [DecidableEq A] {P : Type*} [Group P]

/-- In the wreath product of a group `P`, infinite with infinite conjugacy classes, by the
permutations of a set `A`, every nontrivial element has infinitely many conjugates under the
base group, the kernel of the projection onto the permutations. -/
theorem infinite_conj_ker_rightHom [Infinite P]
    (hP : ∀ p : P, p ≠ 1 → {q : P | ∃ ρ : P, q = ρ * p * ρ⁻¹}.Infinite)
    (x : (A → P) ⋊[mulAutArrow] Equiv.Perm A) (hx : x ≠ 1) :
    {k : (A → P) ⋊[mulAutArrow] Equiv.Perm A | ∃ h ∈ (SemidirectProduct.rightHom :
      (A → P) ⋊[mulAutArrow] Equiv.Perm A →* Equiv.Perm A).ker, k = h * x * h⁻¹}.Infinite := by
  have key : ∀ (h : A → P) (i : A),
      (SemidirectProduct.inl h * x * (SemidirectProduct.inl h)⁻¹).left i
        = h i * x.left i * (h (x.right⁻¹ i))⁻¹ := by
    intro h i
    rw [← map_inv, SemidirectProduct.mul_left, SemidirectProduct.mul_left,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one,
      SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul,
      SemidirectProduct.left_inl]
    rfl
  have hmem : ∀ h : A → P, SemidirectProduct.inl h * x * (SemidirectProduct.inl h)⁻¹ ∈
      {k : (A → P) ⋊[mulAutArrow] Equiv.Perm A | ∃ h ∈ (SemidirectProduct.rightHom :
        (A → P) ⋊[mulAutArrow] Equiv.Perm A →* Equiv.Perm A).ker, k = h * x * h⁻¹} :=
    fun h => ⟨SemidirectProduct.inl h, MonoidHom.mem_ker.2 (SemidirectProduct.rightHom_inl h), rfl⟩
  by_cases hσ : x.right = 1
  · have hf : x.left ≠ 1 := fun hf => hx (SemidirectProduct.ext hf hσ)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    refine Set.Infinite.of_image (fun k => k.left i) ((hP _ hi).mono ?_)
    rintro q ⟨ρ, rfl⟩
    refine ⟨_, hmem (Pi.mulSingle i ρ), ?_⟩
    show (SemidirectProduct.inl (Pi.mulSingle i ρ) * x *
      (SemidirectProduct.inl (Pi.mulSingle i ρ))⁻¹).left i = _
    rw [key, hσ, inv_one, Equiv.Perm.coe_one, id, Pi.mulSingle_eq_same]
  · obtain ⟨i, hi⟩ : ∃ i, x.right⁻¹ i ≠ i := by
      by_contra hcon
      exact hσ (inv_eq_one.1 (Equiv.ext fun i => not_not.1 fun hi => hcon ⟨i, hi⟩))
    refine Set.infinite_of_injective_forall_mem
      (f := fun p : P => SemidirectProduct.inl (Pi.mulSingle i p) * x *
        (SemidirectProduct.inl (Pi.mulSingle i p))⁻¹) (fun p q hpq => ?_) (fun p => hmem _)
    have h1 := congrArg (fun k : (A → P) ⋊[mulAutArrow] Equiv.Perm A => k.left i) hpq
    simp only [key, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hi, inv_one, mul_one] at h1
    exact mul_right_cancel h1

end Wreath

section SymmetricWreath

/-- Every nontrivial element of the wreath product of the group of the permutations of `ℕ` by
the symmetric group on three letters has infinitely many conjugates under the base group. -/
theorem infinite_conj_ker_rightHom_perm
    (x : (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3)) (hx : x ≠ 1) :
    {k : (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) |
      ∃ h ∈ (SemidirectProduct.rightHom :
        (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)).ker,
        k = h * x * h⁻¹}.Infinite :=
  infinite_conj_ker_rightHom (fun p hp => (perm_conjClass_infinite p hp).mono fun τ hτ => by
    obtain ⟨ρ, -, e⟩ := hτ
    exact ⟨ρ, e⟩) x hx

/-- The base group of the wreath product is not trivial. -/
theorem exists_mem_ker_rightHom_perm_ne_one :
    ∃ g ∈ (SemidirectProduct.rightHom :
      (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)).ker,
      g ≠ 1 := by
  refine ⟨SemidirectProduct.inl fun _ => Equiv.swap 0 1,
    MonoidHom.mem_ker.2 (SemidirectProduct.rightHom_inl _), fun h => ?_⟩
  have h1 := congrArg
    (fun k : (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) => k.left 0 0) h
  simp at h1

/-- The three permutations `swap 2 i` represent the right cosets of the preimage, in the wreath
product, of the stabiliser of the letter `2`. -/
theorem existsUnique_mul_inv_mem_comap_stabilizer
    (k : (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3)) :
    ∃! i : Fin 3, k * (SemidirectProduct.inr (Equiv.swap 2 i))⁻¹ ∈
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)).comap
        (SemidirectProduct.rightHom :
          (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) := by
  have key : ∀ i : Fin 3, k * (SemidirectProduct.inr (Equiv.swap 2 i))⁻¹ ∈
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)).comap
        (SemidirectProduct.rightHom :
          (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) ↔
        k.right i = 2 := by
    intro i
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, map_mul, map_inv,
      SemidirectProduct.rightHom_inr, Equiv.swap_inv, Equiv.Perm.smul_def, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left]
    rfl
  refine ⟨k.right⁻¹ 2, (key _).2 (by simp), fun i hi => ?_⟩
  rw [← (key i).1 hi]
  simp

/-- The von Neumann algebra of the preimage of the stabiliser of a letter has index three in the
von Neumann algebra of the wreath product. -/
theorem jonesIndex_groupVN_comap_stabilizer :
    VonNeumannAlgebra.jonesIndex
      (groupVN ((MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)).comap
        (SemidirectProduct.rightHom :
          (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3))))
      (groupVN (⊤ : Subgroup ((Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3)))) = 3 := by
  rw [jonesIndex_groupVN_of_cosets _ (fun i : Fin 3 => SemidirectProduct.inr (Equiv.swap 2 i))
    existsUnique_mul_inv_mem_comap_stabilizer]
  rfl

/-- The stabiliser of the letter `2` in the symmetric group on three letters consists of the
identity and the transposition of the two other letters. -/
theorem eq_one_or_eq_swap_of_mem_stabilizer {q : Equiv.Perm (Fin 3)}
    (hq : q ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) :
    q = 1 ∨ q = Equiv.swap 0 1 := by
  rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def] at hq
  revert q
  decide

/-- The transposition of `0` and `1` fixes the letter `2`. -/
theorem swap_mem_stabilizer :
    (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ∈ MulAction.stabilizer (Equiv.Perm (Fin 3))
      (2 : Fin 3) := by
  rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
  decide

/-- The stabiliser of the letter `2` is not normal: a conjugate of the transposition of `0` and
`1` moves `2`. -/
theorem swap_mul_swap_mul_swap_notMem_stabilizer :
    (Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ * (Equiv.swap 0 1)⁻¹ * Equiv.swap 1 2 ∉
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by
  rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
  decide

/-- The base group has index six in the wreath product of the group of the permutations of `ℕ`
by the symmetric group on three letters. -/
theorem index_ker_rightHom_perm :
    (SemidirectProduct.rightHom :
      (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)).ker.index
      = 6 := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 SemidirectProduct.rightHom_surjective,
    Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- The von Neumann algebra of the base group has index six in the von Neumann algebra of the
wreath product. -/
theorem jonesIndex_groupVN_ker_rightHom_perm :
    VonNeumannAlgebra.jonesIndex
      (groupVN (SemidirectProduct.rightHom :
        (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)).ker)
      (groupVN (⊤ : Subgroup ((Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3)))) = 6 := by
  have h := index_ker_rightHom_perm
  have : (SemidirectProduct.rightHom :
      (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →*
        Equiv.Perm (Fin 3)).ker.FiniteIndex := ⟨by rw [h]; norm_num⟩
  rw [jonesIndex_groupVN_eq_index, h]
  rfl

end SymmetricWreath

end GroupVonNeumann
