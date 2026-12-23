/-
The connecting homomorphism of two families of supports.
-/
import Canon.Published2.CohomologyWithSupports

/-!
# The connecting homomorphism of two families of supports

Let `Φ` and `Ψ` be families of supports on a space `X` such that every closed subset of `X` is the
union of a member of `Φ` and a member of `Ψ`.  Then every singular cochain of `X` is the sum of a
cochain with supports in `Φ` and one with supports in `Ψ`, and the cochains that have both supports
are those with supports in `Φ ⊓ Ψ`, the closed sets that lie in both families.  So there is a long
exact sequence

`… → H_Φ^n(X) ⊕ H_Ψ^n(X) → H^n(X) → H_{Φ ⊓ Ψ}^{n + 1}(X) → H_Φ^{n + 1}(X) ⊕ H_Ψ^{n + 1}(X) → …`.

For a space with two ends, such as an infinite cyclic covering of a compact connected space, `Φ` and
`Ψ` may consist of the closed subsets that stay away from one end, and of those that stay away from
the other; then `Φ ⊓ Ψ` consists of the compact subsets.

## Main definitions

* `Published2.CohomologyWithSupports.connecting R A h n`: the connecting homomorphism
  `H^n(X; A) → H_{Φ ⊓ Ψ}^{n + 1}(X; A)`.
-/

universe u v w

open AlgebraicTopology TopologicalSpace

noncomputable section

namespace Published2.CohomologyWithSupports

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A] {Φ Ψ : Order.Ideal (Closeds X)}

/-- If `Φ` and `Ψ` together give all closed subsets, then a cochain with supports in `Φ` and in `Ψ`
has supports in `Φ ⊓ Ψ`. -/
theorem mem_cochains_inf (h : Φ ⊔ Ψ = ⊤) {n : ℕ} {φ : singularCochain X A n}
    (hΦ : φ ∈ cochains R A Φ n) (hΨ : φ ∈ cochains R A Ψ n) : φ ∈ cochains R A (Φ ⊓ Ψ) n := by
  obtain ⟨K, hK, hφK⟩ := hΦ
  obtain ⟨L, hL, hφL⟩ := hΨ
  obtain ⟨K₀, hK₀, L₀, hL₀, hc⟩ : (⊤ : Closeds X) ∈ Φ ⊔ Ψ := h ▸ trivial
  refine ⟨(K ⊔ K₀) ⊓ (L ⊔ L₀), ⟨Φ.lower inf_le_left (Φ.sup_mem hK hK₀),
    Ψ.lower inf_le_right (Ψ.sup_mem hL hL₀)⟩, ?_⟩
  rw [mem_relativeCochains_iff_forall] at hφK hφL ⊢
  intro σ hσ
  have hsub : Set.range (SingularSimplex.toMap σ) ⊆
      ((K ⊔ K₀ : Closeds X) : Set X)ᶜ ∪ ((L ⊔ L₀ : Closeds X) : Set X)ᶜ := by
    rintro _ ⟨s, rfl⟩
    rw [← Set.compl_inter]
    exact hσ s
  have hdis : Disjoint ((K ⊔ K₀ : Closeds X) : Set X)ᶜ ((L ⊔ L₀ : Closeds X) : Set X)ᶜ :=
    Set.disjoint_left.2 fun x hx hx' => (hc (Set.mem_univ x)).elim
      (fun hx₀ => hx (Or.inr hx₀)) fun hx₀ => hx' (Or.inr hx₀)
  rcases IsPreconnected.subset_or_subset (K ⊔ K₀).isClosed.isOpen_compl
    (L ⊔ L₀).isClosed.isOpen_compl hdis hsub
    (isPreconnected_range (SingularSimplex.toMap σ).continuous) with h1 | h1
  · exact hφK σ fun s hs => h1 ⟨s, rfl⟩ (Or.inl hs)
  · exact hφL σ fun s hs => h1 ⟨s, rfl⟩ (Or.inl hs)

/-- If `Φ` and `Ψ` together give all closed subsets, then every cochain is the sum of a cochain with
supports in `Φ` and a cochain with supports in `Ψ`. -/
theorem exists_add_eq (h : Φ ⊔ Ψ = ⊤) {n : ℕ} (β : singularCochain X A n) :
    ∃ φ ∈ cochains R A Φ n, ∃ ψ ∈ cochains R A Ψ n, φ + ψ = β := by
  classical
  obtain ⟨K, hK, L, hL, hc⟩ : (⊤ : Closeds X) ∈ Φ ⊔ Ψ := h ▸ trivial
  let φ : singularCochain X A n := fun σ => if ∀ s, SingularSimplex.toMap σ s ∉ K then 0 else β σ
  refine ⟨φ, ⟨K, hK, mem_relativeCochains_iff_forall.2 fun σ hσ => if_pos hσ⟩, β - φ,
    ⟨L, hL, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_⟩, add_sub_cancel φ β⟩
  have h1 : ¬ ∀ s, SingularSimplex.toMap σ s ∉ K := fun h1 =>
    (hc (Set.mem_univ (SingularSimplex.toMap σ (stdSimplex.vertex 0)))).elim (h1 _) (hσ _)
  exact sub_eq_zero.2 (if_neg h1).symm

/-- The coboundary of a cochain with supports in `Φ` has supports in `Φ`. -/
theorem singularCoboundary_mem_cochains {n : ℕ} {φ : singularCochain X A n}
    (hφ : φ ∈ cochains R A Φ n) : singularCoboundary R X A n φ ∈ cochains R A Φ (n + 1) :=
  hφ.imp fun _ hK => ⟨hK.1, singularCoboundary_mem_relativeCochains_of_mem hK.2⟩

/-- If `Φ` and `Ψ` together give all closed subsets, then the difference of two cocycles of the same
class is the sum of a cocycle with supports in `Φ` and a cochain with supports in `Ψ`. -/
theorem exists_add_eq_sub (h : Φ ⊔ Ψ = ⊤) {n : ℕ} {β β' : singularCocyclesB R X A n}
    (hc : (Submodule.Quotient.mk β : singularCohomologyB R X A n) = Submodule.Quotient.mk β') :
    ∃ γ ∈ cochains R A Φ n, ∃ η ∈ cochains R A Ψ n,
      γ + η = (β : singularCochain X A n) - β' ∧ singularCoboundary R X A n γ = 0 := by
  have hb := (Submodule.Quotient.eq _).1 hc
  cases n with
  | zero =>
    have hb0 : (β : singularCochain X A 0) - β' = 0 := hb
    exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by rw [hb0, add_zero], map_zero _⟩
  | succ m =>
    obtain ⟨ξ, hξ⟩ : ∃ ξ, singularCoboundary R X A m ξ =
      (β : singularCochain X A (m + 1)) - β' := hb
    obtain ⟨γ, hγ, η, hη, rfl⟩ := exists_add_eq (R := R) h ξ
    exact ⟨_, singularCoboundary_mem_cochains hγ, _, singularCoboundary_mem_cochains hη,
      by rw [← map_add, hξ], singularCoboundary_sq_apply R X A m γ⟩

/-- The class `c` of `H^n(X; A)` is that of a cocycle `φ + ψ`, where the cochain `φ` has supports in
`Φ` and the cochain `ψ` has supports in `Ψ`, and `z` is the class of the coboundary `δ φ`. -/
def connecting.Rel {n : ℕ} (c : singularCohomologyB R X A n)
    (z : cohomology R A (Φ ⊓ Ψ) (n + 1)) : Prop :=
  ∃ φ ∈ cochains R A Φ n, ∃ ψ ∈ cochains R A Ψ n,
    ∃ (hc : φ + ψ ∈ singularCocyclesB R X A n)
      (hz : singularCoboundary R X A n φ ∈ cocycles R A (Φ ⊓ Ψ) (n + 1)),
      c = Submodule.Quotient.mk ⟨φ + ψ, hc⟩ ∧
        z = Submodule.Quotient.mk ⟨singularCoboundary R X A n φ, hz⟩

/-- For every class `c` of `H^n(X; A)` there is exactly one class `z` as in
`connecting.Rel`. -/
theorem existsUnique_connecting (h : Φ ⊔ Ψ = ⊤) {n : ℕ} (c : singularCohomologyB R X A n) :
    ∃! z : cohomology R A (Φ ⊓ Ψ) (n + 1), connecting.Rel c z := by
  obtain ⟨⟨β, hβ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨φ, hφ, ψ, hψ, rfl⟩ := exists_add_eq (R := R) h β
  have hz : singularCoboundary R X A n φ ∈ cocycles R A (Φ ⊓ Ψ) (n + 1) := by
    refine ⟨mem_cochains_inf h (singularCoboundary_mem_cochains hφ) ?_,
      singularCoboundary_sq_apply R X A n φ⟩
    have h0 : singularCoboundary R X A n φ + singularCoboundary R X A n ψ = 0 := by
      rw [← map_add]
      exact hβ
    rw [eq_neg_of_add_eq_zero_left h0]
    exact Submodule.neg_mem _ (singularCoboundary_mem_cochains hψ)
  refine ⟨Submodule.Quotient.mk ⟨_, hz⟩, ⟨φ, hφ, ψ, hψ, hβ, hz, rfl, rfl⟩, ?_⟩
  rintro _ ⟨φ', hφ', ψ', hψ', hβ', hz', hc, rfl⟩
  obtain ⟨γ, hγ, η, hη, hγη, hγ0⟩ := exists_add_eq_sub h hc
  refine (Submodule.Quotient.eq _).2 ⟨φ' - φ + γ, mem_cochains_inf h
    (Submodule.add_mem _ (Submodule.sub_mem _ hφ' hφ) hγ) ?_, ?_⟩
  · have h0 : γ + η = φ + ψ - (φ' + ψ') := hγη
    have h1 : φ' - φ + γ = ψ - ψ' - η := by
      rw [eq_sub_of_add_eq h0]
      abel
    rw [h1]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hψ hψ') hη
  · rw [map_add, map_sub, hγ0, add_zero]
    rfl

variable (R A)

/-- The **connecting homomorphism** `H^n(X; A) → H_{Φ ⊓ Ψ}^{n + 1}(X; A)` of two families of
supports `Φ` and `Ψ` such that every closed subset of `X` is the union of a member of `Φ` and a
member of `Ψ`.  A class of `H^n(X; A)` is the class of a cocycle `φ + ψ`, where `φ` has supports in
`Φ` and `ψ` has supports in `Ψ`; it goes to the class of the coboundary `δ φ = - δ ψ`, which has
supports in both families.

See more: standard textbooks
Convention: the sign is that of `δ φ`, where `φ` has supports in the first family. -/
def connecting (h : Φ ⊔ Ψ = ⊤) (n : ℕ) :
    singularCohomologyB R X A n →ₗ[R] cohomology R A (Φ ⊓ Ψ) (n + 1) where
  toFun c := (existsUnique_connecting h c).choose
  map_add' c d := by
    obtain ⟨φ, hφ, ψ, hψ, hc, hz, h1, h2⟩ := (existsUnique_connecting h c).choose_spec.1
    obtain ⟨φ', hφ', ψ', hψ', hd, hz', h1', h2'⟩ := (existsUnique_connecting h d).choose_spec.1
    refine ((existsUnique_connecting h (c + d)).choose_spec.2 _
      ⟨φ + φ', Submodule.add_mem _ hφ hφ', ψ + ψ', Submodule.add_mem _ hψ hψ',
        add_add_add_comm φ ψ φ' ψ' ▸ Submodule.add_mem _ hc hd,
        (map_add (singularCoboundary R X A n) φ φ').symm ▸ Submodule.add_mem _ hz hz', ?_, ?_⟩).symm
    · exact (congrArg₂ (· + ·) h1 h1').trans
        (congrArg Submodule.Quotient.mk (Subtype.ext (add_add_add_comm φ ψ φ' ψ')))
    · exact (congrArg₂ (· + ·) h2 h2').trans
        (congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ φ φ').symm))
  map_smul' r c := by
    obtain ⟨φ, hφ, ψ, hψ, hc, hz, h1, h2⟩ := (existsUnique_connecting h c).choose_spec.1
    refine ((existsUnique_connecting h (r • c)).choose_spec.2 _
      ⟨r • φ, Submodule.smul_mem _ r hφ, r • ψ, Submodule.smul_mem _ r hψ,
        smul_add r φ ψ ▸ Submodule.smul_mem _ r hc,
        (map_smul (singularCoboundary R X A n) r φ).symm ▸ Submodule.smul_mem _ r hz, ?_, ?_⟩).symm
    · exact (congrArg (r • ·) h1).trans
        (congrArg Submodule.Quotient.mk (Subtype.ext (smul_add r φ ψ)))
    · exact (congrArg (r • ·) h2).trans
        (congrArg Submodule.Quotient.mk (Subtype.ext (map_smul _ r φ).symm))

end Published2.CohomologyWithSupports
