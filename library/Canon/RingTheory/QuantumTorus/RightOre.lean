import Canon.RingTheory.OreLocalization.Domain
import Canon.RingTheory.QuantumTorus.Domain

noncomputable section

open scoped Pointwise

namespace LinearMap.BilinForm.QuantumTorus

universe u v

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] (ω : Rˣ)
  (β : LinearMap.BilinForm ℤ L)

/-- The doubling step on the left: if the left translates `a V_P` and `s V_P` meet only in `0`,
then `2 #P ≤ #Q` for any `Q` containing `supp a + P` and `supp s + P`. -/
theorem two_mul_card_le_left [Nontrivial R] [NoZeroDivisors (QuantumTorus R ω β)]
    (a s : QuantumTorus R ω β) (ha : a ≠ 0) (hs : s ≠ 0) (P Q : Finset L)
    (hQa : ↑((basis ω β).repr a).support + (P : Set L) ⊆ Q)
    (hQs : ↑((basis ω β).repr s).support + (P : Set L) ⊆ Q)
    (hdis : Disjoint ((monomialSpan ω β (P : Set L)).map (LinearMap.mulLeft R a))
      ((monomialSpan ω β (P : Set L)).map (LinearMap.mulLeft R s))) :
    2 * P.card ≤ Q.card := by
  classical
  have hmono : LinearIndependent R (fun u : P => monomial R ω β (u : L)) := by
    have h := (basis ω β).linearIndependent.comp (Subtype.val : P → L) Subtype.val_injective
    rwa [basis, Module.Basis.coe_mk] at h
  have hker : ∀ c : QuantumTorus R ω β, c ≠ 0 → LinearMap.ker (LinearMap.mulLeft R c) = ⊥ :=
    fun c hc => LinearMap.ker_eq_bot.2 fun x y h => mul_left_cancel₀ hc h
  have hspan : ∀ c : QuantumTorus R ω β,
      Submodule.span R (Set.range fun u : P => c * monomial R ω β (u : L)) =
        (monomialSpan ω β (P : Set L)).map (LinearMap.mulLeft R c) := fun c => by
    rw [monomialSpan, Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, LinearMap.mulLeft_apply, Subtype.exists,
      Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
  have e : ∀ c : QuantumTorus R ω β, (⇑(LinearMap.mulLeft R c) ∘
      fun u : P => monomial R ω β (u : L)) = fun u : P => c * monomial R ω β (u : L) :=
    fun c => rfl
  have hind := (hmono.map' _ (hker a ha)).sum_type (hmono.map' _ (hker s hs))
    (by rw [e, e, hspan, hspan]; exact hdis)
  rw [e, e] at hind
  let w : Finset (QuantumTorus R ω β) := Q.image (monomial R ω β)
  have hin : ∀ c : QuantumTorus R ω β,
      ↑((basis ω β).repr c).support + (P : Set L) ⊆ Q →
      ∀ u : P, c * monomial R ω β (u : L) ∈ Submodule.span R (w : Set _) := by
    intro c hc u
    have h := mul_mem_monomialSpan ω β (S := (P : Set L)) (mem_monomialSpan_support ω β c)
      (Submodule.subset_span ⟨u, u.2, rfl⟩)
    refine Submodule.span_mono ?_ h
    rintro _ ⟨x, hx, rfl⟩
    simp only [w, Finset.coe_image]
    exact ⟨x, hc hx, rfl⟩
  have hle : Set.range (Sum.elim (fun u : P => a * monomial R ω β (u : L))
      (fun u : P => s * monomial R ω β (u : L))) ⊆
      (Submodule.span R (w : Set (QuantumTorus R ω β)) : Set (QuantumTorus R ω β)) := by
    rintro _ ⟨u | u, rfl⟩
    · exact hin a hQa u
    · exact hin s hQs u
  have hcard := linearIndependent_le_span_aux' (R := R) (M := QuantumTorus R ω β) (ι := P ⊕ P)
    (Sum.elim (fun u : P => a * monomial R ω β (u : L))
      (fun u : P => s * monomial R ω β (u : L))) hind
    (w : Set (QuantumTorus R ω β)) hle
  simp only [Fintype.card_sum, Fintype.card_coe, Finset.coe_sort_coe] at hcard
  have hw : w.card ≤ Q.card := Finset.card_image_le
  omega

/-- For nonzero `a`, `s` of a quantum torus without zero divisors, some nonzero `x` and some `y`
have `a x = s y`. -/
theorem exists_ne_zero_mul_eq_mul_left [Nontrivial R] [NoZeroDivisors (QuantumTorus R ω β)]
    {a s : QuantumTorus R ω β} (ha : a ≠ 0) (hs : s ≠ 0) :
    ∃ x y : QuantumTorus R ω β, x ≠ 0 ∧ a * x = s * y := by
  classical
  let G : Finset L := insert 0 (((basis ω β).repr a).support ∪ ((basis ω β).repr s).support)
  by_contra hno
  push Not at hno
  have hdis : ∀ N,
      Disjoint ((monomialSpan ω β (growthBox G N : Set L)).map (LinearMap.mulLeft R a))
        ((monomialSpan ω β (growthBox G N : Set L)).map (LinearMap.mulLeft R s)) := by
    intro N
    rw [Submodule.disjoint_def]
    rintro z ⟨x, -, rfl⟩ ⟨y, -, hy⟩
    by_contra hz
    have hx : x ≠ 0 := by rintro rfl; exact hz (map_zero _)
    exact hno x y hx (by simpa only [LinearMap.mulLeft_apply] using hy.symm)
  have hsub : ∀ (c : QuantumTorus R ω β) (N : ℕ), ((basis ω β).repr c).support ⊆ G →
      ↑((basis ω β).repr c).support + (growthBox G N : Set L) ⊆ ↑(growthBox G (N + 1)) :=
    fun c N hc => by
      rw [add_comm]
      exact (Set.add_subset_add subset_rfl (Finset.coe_subset.2 hc)).trans
        (add_subset_growthBox G N)
  have hgrow : ∀ N, 2 ^ N ≤ (growthBox G N).card := by
    intro N
    induction N with
    | zero => rw [pow_zero]; exact Finset.card_pos.2 ⟨0, zero_mem_growthBox G 0⟩
    | succ N ih =>
      have h2 := two_mul_card_le_left ω β a s ha hs (growthBox G N) (growthBox G (N + 1))
        (hsub a N fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
        (hsub s N fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)) (hdis N)
      rw [pow_succ]
      omega
  obtain ⟨N, hN⟩ := exists_pow_lt_two_pow G.card
  exact absurd ((hgrow N).trans (card_growthBox_le G N)) (not_le.2 hN)

/-- A quantum torus that is a domain is a right Ore domain in the library's sense:
`a T ∩ s T ≠ 0` for nonzero `a`, `s`. -/
theorem isRightOreDomain [IsDomain (QuantumTorus R ω β)] :
    IsRightOreDomain (QuantumTorus R ω β) where
  exists_mul_eq_mul_ne_zero a s ha hs := by
    have : Nontrivial R := (algebraMap R (QuantumTorus R ω β)).domain_nontrivial
    obtain ⟨x, y, hx, h⟩ := exists_ne_zero_mul_eq_mul_left ω β ha hs
    exact ⟨x, y, h, mul_ne_zero ha hx⟩

/-- The opposite ring of a quantum torus that is a domain is a right Ore domain: the left Ore
condition `T a ∩ T s ≠ 0` of the torus, read in `Tᵐᵒᵖ`. -/
theorem isRightOreDomain_mulOpposite [IsDomain (QuantumTorus R ω β)] :
    IsRightOreDomain (QuantumTorus R ω β)ᵐᵒᵖ where
  exists_mul_eq_mul_ne_zero a s ha hs := by
    have : Nontrivial R := (algebraMap R (QuantumTorus R ω β)).domain_nontrivial
    obtain ⟨x, y, hx, h⟩ := exists_ne_zero_mul_eq_mul ω β
      ((MulOpposite.unop_ne_zero_iff a).2 ha) ((MulOpposite.unop_ne_zero_iff s).2 hs)
    refine ⟨MulOpposite.op x, MulOpposite.op y, MulOpposite.unop_injective h, ?_⟩
    exact mul_ne_zero ha ((MulOpposite.op_ne_zero_iff x).2 hx)

/-- A quantum torus over a domain is a domain when it has no zero divisors. -/
theorem isDomain_of_noZeroDivisors [IsDomain R] [NoZeroDivisors (QuantumTorus R ω β)] :
    IsDomain (QuantumTorus R ω β) :=
  have : Nontrivial (QuantumTorus R ω β) := nontrivial_of_nontrivial
  NoZeroDivisors.to_isDomain _

/-- Over a domain, on a free abelian group, the quantum torus is a right Ore domain. -/
theorem isRightOreDomain_of_free [IsDomain R] [Module.Free ℤ L] [Module.Finite ℤ L] :
    IsRightOreDomain (QuantumTorus R ω β) :=
  have := noZeroDivisorsOfFree R L ω β ‹_› ‹_› ‹_›
  have := isDomain_of_noZeroDivisors (R := R) ω β
  isRightOreDomain ω β

/-- Over a domain, on a free abelian group, the opposite ring of the quantum torus is a right Ore
domain (the torus is a left Ore domain). -/
theorem isRightOreDomain_mulOpposite_of_free [IsDomain R] [Module.Free ℤ L]
    [Module.Finite ℤ L] : IsRightOreDomain (QuantumTorus R ω β)ᵐᵒᵖ :=
  have := noZeroDivisorsOfFree R L ω β ‹_› ‹_› ‹_›
  have := isDomain_of_noZeroDivisors (R := R) ω β
  isRightOreDomain_mulOpposite ω β

end LinearMap.BilinForm.QuantumTorus
