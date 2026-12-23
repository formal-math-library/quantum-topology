import Canon.Published3.Topology.RelativeCohomologyLimit
import Canon.Published3.Topology.RelativeCohomologyMap.Sanity
import Canon.AlgebraicTopology.CompactSupportCohomology
import Canon.Lemmas.StatementNotions.CompactSupport.LimitExact

/-!
# Tests for direct limits of relative cohomology

The limit over the complements of the compact subsets is the cohomology with compact supports, and
a family with a smallest member has the cohomology of this member as its limit.  The limit sequence
is exact.  For the complements of the compact subsets of the line it sends functions on the two ends
onto the first cohomology with compact supports, which is not zero.
-/

namespace Published3.RelativeCohomology.Sanity

universe u v w x

open AlgebraicTopology TopologicalSpace

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A] {ι : Type x} [Preorder ι] {S T : ι → Set X}

/-- The groups `H^n(X, S p)` form a directed system. -/
theorem directedSystem_space (hS : Antitone S) (n : ℕ) :
    DirectedSystem (fun p => relativeCohomology R X A (S p) n)
      fun _ _ h => restrictSubset R A n (hS h) where
  map_self _ := LinearMap.congr_fun (restrictSubset_refl R A _ n)
  map_map _ _ _ h h' := LinearMap.congr_fun (restrictSubset_comp R A n (hS h') (hS h))

/-- The groups `H^n(S p, T p)` form a directed system. -/
theorem directedSystem_pair (hS : Antitone S) (hT : Antitone T) (n : ℕ) :
    DirectedSystem (fun p => relativeCohomology R ↥(S p) A (Subtype.val ⁻¹' T p) n)
      fun _ _ h => restrict R A n (hS h) (hT h) where
  map_self _ := LinearMap.congr_fun (restrict_refl R A _ _ n)
  map_map _ _ _ h h' := LinearMap.congr_fun
    (restrict_restrict R A n (hS h) (hT h) (hS h') (hT h'))

/-- If the index `t` is above all others, the limit of the groups `H^n(X, S p)` is `H^n(X, S t)`. -/
theorem nonempty_spaceLimit_equiv [IsDirectedOrder ι] (hS : Antitone S) {t : ι} (ht : IsTop t)
    (n : ℕ) : Nonempty (relativeCohomology R X A (S t) n ≃ₗ[R] spaceLimit R A hS n) := by
  classical
  have := directedSystem_space R A hS n
  exact ⟨LinearEquiv.ofBijective (Module.DirectLimit.of R ι
    (fun p => relativeCohomology R X A (S p) n) (fun _ _ h => restrictSubset R A n (hS h)) t)
    (Module.DirectLimit.bijective_of_of_isTop ht)⟩

/-- If the index `t` is above all others, the limit of the groups `H^n(S p, T p)` is
`H^n(S t, T t)`. -/
theorem nonempty_pairLimit_equiv [IsDirectedOrder ι] (hS : Antitone S) (hT : Antitone T) {t : ι}
    (ht : IsTop t) (n : ℕ) :
    Nonempty (relativeCohomology R ↥(S t) A (Subtype.val ⁻¹' T t) n ≃ₗ[R]
      pairLimit R A hS hT n) := by
  classical
  have := directedSystem_pair R A hS hT n
  exact ⟨LinearEquiv.ofBijective (Module.DirectLimit.of R ι
    (fun p => relativeCohomology R ↥(S p) A (Subtype.val ⁻¹' T p) n)
    (fun _ _ h => restrict R A n (hS h) (hT h)) t) (Module.DirectLimit.bijective_of_of_isTop ht)⟩

/-- The complements of the compact subsets form a decreasing family. -/
theorem antitone_compl_compacts : Antitone fun K : Compacts X => (K : Set X)ᶜ :=
  fun _ _ h => Set.compl_subset_compl.2 h

/-- The limit over the complements of the compact subsets is the cohomology with compact
supports. -/
theorem spaceLimit_compacts (n : ℕ) :
    spaceLimit R A (antitone_compl_compacts (X := X)) n = compactSupportCohomology R X A n :=
  rfl

/-! ### The exact sequence -/

/-- For equal families the first map is the identity. -/
theorem limitInclusion_self (hS : Antitone S) (n : ℕ) :
    limitInclusion (R := R) (A := A) hS hS (fun _ => subset_rfl) n = LinearMap.id := by
  classical
  refine Module.DirectLimit.hom_ext fun p => LinearMap.ext fun c => ?_
  rw [limitInclusion, LinearMap.comp_apply, Module.DirectLimit.map_apply_of, restrictSubset_refl]
  rfl

variable [IsDirectedOrder ι] [Nonempty ι]

open Classical in
/-- The sequence `lim H^n(X, S p) → lim H^n(X, T p) → lim H^n(S p, T p)` is exact. -/
theorem exact_limitInclusion_limitRestriction (hS : Antitone S) (hT : Antitone T)
    (hTS : ∀ p, T p ⊆ S p) (n : ℕ) :
    Function.Exact (limitInclusion (R := R) (A := A) hS hT hTS n) (limitRestriction hS hT n) :=
  have := directedSystem_pair R A hS hT n
  StatementNotions.exact_directLimitMap _ _ _ _ fun p =>
    exact_restrictSubset_restrictSpace R A (hTS p) n

open Classical in
/-- The sequence `lim H^n(X, T p) → lim H^n(S p, T p) → lim H^(n + 1)(X, S p)` is exact. -/
theorem exact_limitRestriction_limitConnecting (hS : Antitone S) (hT : Antitone T)
    (hTS : ∀ p, T p ⊆ S p) (n : ℕ) :
    Function.Exact (limitRestriction (R := R) (A := A) hS hT n) (limitConnecting hS hT n) :=
  have := directedSystem_space R A hS (n + 1)
  StatementNotions.exact_directLimitMap _ _ _ _ fun p =>
    exact_restrictSpace_connecting R A (hTS p) n

open Classical in
/-- The sequence `lim H^n(S p, T p) → lim H^(n + 1)(X, S p) → lim H^(n + 1)(X, T p)` is exact. -/
theorem exact_limitConnecting_limitInclusion (hS : Antitone S) (hT : Antitone T)
    (hTS : ∀ p, T p ⊆ S p) (n : ℕ) : Function.Exact (limitConnecting (R := R) (A := A) hS hT n)
      (limitInclusion hS hT hTS (n + 1)) :=
  have := directedSystem_space R A hT (n + 1)
  StatementNotions.exact_directLimitMap _ _ _ _ fun p =>
    exact_connecting_restrictSubset R A (hTS p) n

/-! ### The ends of the line -/

/-- Let `K` run through the compact subsets of the line.  The connecting homomorphism
`lim H^0(ℝ - K) → lim H^1(ℝ, ℝ - K)` is onto the first cohomology of the line with compact
supports, and it is not zero. -/
theorem limitConnecting_line :
    Function.Surjective (limitConnecting (R := ℤ) (A := ℤ) (antitone_compl_compacts (X := ℝ))
      (antitone_const (c := ∅)) 0) ∧
    limitConnecting (R := ℤ) (A := ℤ) (antitone_compl_compacts (X := ℝ))
      (antitone_const (c := ∅)) 0 ≠ 0 := by
  classical
  have hsub := Module.DirectLimit.subsingleton_of_forall_subsingleton
    (f := fun (K L : Compacts ℝ) _ => restrictSubset ℤ ℤ 1 (Set.Subset.refl (∅ : Set ℝ)))
    fun _ => relativeCohomology.subsingleton_of_continuousSMul ℤ ℤ ℝ one_ne_zero
  have hsurj : Function.Surjective (limitConnecting (R := ℤ) (A := ℤ)
      (antitone_compl_compacts (X := ℝ)) (antitone_const (c := ∅)) 0) := fun c =>
    (exact_limitConnecting_limitInclusion ℤ ℤ (antitone_compl_compacts (X := ℝ))
      (antitone_const (c := ∅)) (fun _ => Set.empty_subset _) 0 c).1 (hsub.elim _ _)
  refine ⟨hsurj, fun h => relativeCohomology.not_subsingleton_directLimit_complRestrict_one_real
    ℤ ℤ (subsingleton_of_forall_eq 0 fun c => ?_)⟩
  obtain ⟨d, rfl⟩ := hsurj c
  rw [h]
  rfl

end Published3.RelativeCohomology.Sanity
