/-
The Ore set of the group algebra of an amenable group.
-/
import Canon.Lemmas.Links2.InvariantMean.Measure
import Canon.Published2.InvariantMean
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.OreLocalization.OreSet
import Mathlib.RingTheory.OreLocalization.Ring

/-!
# The Ore set of the group algebra of an amenable group

Let `G` be an amenable group whose group algebra `R[G]` has no zero divisors. Then any two nonzero
elements of `R[G]` have a nonzero common left multiple: if `R[G] r` and `R[G] s` met only in zero,
the elements `g r` and `g s` would be linearly independent, so that by Hall's theorem `G` would hold
two disjoint copies of itself, each cut into finitely many pieces that are moved by left
translations, against the invariant mean. Hence the nonzero elements can be inverted, and `R[G]`
lies in a skew field of fractions `s⁻¹ r`.

## Main definitions

* `Published.GroupRing.oreSet hG`: the nonzero elements of `R[G]` as an Ore set.
* `Published.GroupRing.OreField R hG`: the Ore localization, the skew field of fractions of `R[G]`.
-/

open scoped ENNReal Pointwise MonoidAlgebra nonZeroDivisors

namespace Published.GroupRing

open Published2

variable {G : Type*} [Group G]

/-- An injective map that moves every element by one of finitely many left translations keeps the
mean of the whole group. -/
theorem mean_range_eq_one {m : Set G → ℝ≥0∞} (h1 : m Set.univ = 1)
    (h2 : ∀ S T, Disjoint S T → m (S ∪ T) = m S + m T) (h3 : ∀ (g : G) (S : Set G), m (g • S) = m S)
    {φ : G → G} (hφ : Function.Injective φ) {L : Finset G} (hL : ∀ x, φ x * x⁻¹ ∈ L) :
    m (Set.range φ) = 1 := by
  classical
  have key (K : Finset G) : m (φ '' {x | φ x * x⁻¹ ∈ K}) = m {x | φ x * x⁻¹ ∈ K} := by
    induction K using Finset.induction_on with
    | empty => simp
    | insert l K hl ih =>
      have hu : {x | φ x * x⁻¹ ∈ insert l K} = {x | φ x * x⁻¹ = l} ∪ {x | φ x * x⁻¹ ∈ K} := by
        ext x
        simp
      have hd : Disjoint {x | φ x * x⁻¹ = l} {x | φ x * x⁻¹ ∈ K} :=
        Set.disjoint_left.2 fun x hx hx' => hl (hx ▸ hx')
      have hi : φ '' {x | φ x * x⁻¹ = l} = l • {x | φ x * x⁻¹ = l} :=
        Set.image_congr fun x hx => mul_inv_eq_iff_eq_mul.1 hx
      rw [hu, Set.image_union, h2 _ _ ((Set.disjoint_image_iff hφ).2 hd), h2 _ _ hd, ih, hi, h3]
  have hx : {x | φ x * x⁻¹ ∈ L} = Set.univ := Set.eq_univ_of_forall hL
  rw [← Set.image_univ, ← hx, key, hx, h1]

/-- In an amenable group two injective maps that move every element by one of finitely many left
translations cannot have disjoint images. -/
theorem not_disjoint_range (hG : IsAmenable G) {φ ψ : G → G} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) {L : Finset G} (hφL : ∀ x, φ x * x⁻¹ ∈ L)
    (hψL : ∀ x, ψ x * x⁻¹ ∈ L) : ¬ Disjoint (Set.range φ) (Set.range ψ) := by
  obtain ⟨m, h1, h2, h3⟩ := hG.exists_measure
  intro h
  have h' := h2 (Set.range φ ∪ Set.range ψ) _ disjoint_compl_right
  rw [Set.union_compl_self, h1, h2 _ _ h, mean_range_eq_one h1 h2 h3 hφ hφL,
    mean_range_eq_one h1 h2 h3 hψ hψL] at h'
  have h'' : (1 : ℝ≥0∞) + 1 ≤ 1 := le_self_add.trans_eq h'.symm
  norm_num at h''

variable {R : Type*} [CommRing R]

/-- Independent elements of a group algebra have a system of different representatives in their
supports. -/
theorem exists_injective_mem_support [Nontrivial R] {ι : Type*} {x : ι → R[G]}
    (hx : LinearIndependent R x) :
    ∃ f : ι → G, Function.Injective f ∧ ∀ i, f i ∈ (x i).coeff.support := by
  classical
  refine (Finset.all_card_le_biUnion_card_iff_exists_injective fun i => (x i).coeff.support).1
    fun A => ?_
  let w : Finset R[G] := (A.biUnion fun i => (x i).coeff.support).image (MonoidAlgebra.of R G)
  have h := linearIndependent_le_span_aux' (fun i : A => x i) (hx.comp _ Subtype.val_injective)
    (w : Set R[G]) ?_
  · simpa using h.trans ((Fintype.card_coe w).trans_le Finset.card_image_le)
  · rintro _ ⟨i, rfl⟩
    refine Submodule.span_mono ?_ (MonoidAlgebra.mem_span_support_coeff (x i))
    rintro _ ⟨g, hg, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨i, i.2, hg⟩)

/-- In the group algebra of an amenable group without zero divisors, any two elements have a common
left multiple that is not trivial. -/
theorem exists_mul_eq_mul (hG : IsAmenable G) [NoZeroDivisors R[G]] (r : R[G]) {s : R[G]}
    (hs : s ≠ 0) : ∃ u v : R[G], u ≠ 0 ∧ u * r = v * s := by
  classical
  have : Nontrivial R := by
    by_contra hR
    have := not_nontrivial_iff_subsingleton.1 hR
    exact hs (Subsingleton.elim s 0)
  by_contra! h
  let T : R[G] × R[G] →ₗ[R] R[G] :=
    (LinearMap.mulRight R r).coprod (LinearMap.mulRight R s)
  have hT : LinearMap.ker T = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun ⟨u, v⟩ huv => ?_
    replace huv : u * r + v * s = 0 := huv
    have hu : u = 0 := by
      by_contra hu
      exact h u (-v) hu (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left huv)
    subst hu
    simpa [hs] using huv
  let b := (MonoidAlgebra.basis G R).prod (MonoidAlgebra.basis G R)
  obtain ⟨f, hf, hfx⟩ := exists_injective_mem_support (b.linearIndependent.map' T hT)
  have hr (g : G) : ∃ k ∈ r.coeff.support, g * k = f (.inl g) := by
    have hg : T (b (.inl g)) = .single g 1 * r := by simp [T, b]
    exact Finset.mem_image.1
      (MonoidAlgebra.support_coeff_single_mul_subset r 1 g (hg ▸ hfx (.inl g)))
  have hs' (g : G) : ∃ k ∈ s.coeff.support, g * k = f (.inr g) := by
    have hg : T (b (.inr g)) = .single g 1 * s := by simp [T, b]
    exact Finset.mem_image.1
      (MonoidAlgebra.support_coeff_single_mul_subset s 1 g (hg ▸ hfx (.inr g)))
  refine not_disjoint_range hG (φ := fun x => (f (.inl x⁻¹))⁻¹) (ψ := fun x => (f (.inr x⁻¹))⁻¹)
    (L := (r.coeff.support ∪ s.coeff.support)⁻¹) ?_ ?_ ?_ ?_ ?_
  · exact fun x y hxy => inv_injective (Sum.inl_injective (hf (inv_injective hxy)))
  · exact fun x y hxy => inv_injective (Sum.inr_injective (hf (inv_injective hxy)))
  · intro x
    obtain ⟨k, hk, e⟩ := hr x⁻¹
    simp [← e, hk]
  · intro x
    obtain ⟨k, hk, e⟩ := hs' x⁻¹
    simp [← e, hk]
  · rw [Set.disjoint_iff_forall_ne]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
    exact Sum.inl_ne_inr (hf (inv_injective e))

/-- The nonzero elements of the group algebra `R[G]` of an amenable group `G`, when it has no zero
divisors, as an Ore set: for every element `r` and every nonzero `s` there are `r'` and a nonzero
`s'` with `s' r = r' s`.

See more: afw-3-manifold-groups p.100
Convention: the group algebra has no zero divisors, the source's second case: for other amenable groups (the lamplighter group) the non-zero-divisors need not be an Ore set; any such commutative ring `R`; left multiples and fractions, as in Mathlib; `r'`, `s'` are chosen, which the localization does not see. -/
@[instance_reducible]
noncomputable def oreSet (hG : IsAmenable G) [NoZeroDivisors R[G]] [Nontrivial R] :
    OreLocalization.OreSet R[G]⁰ :=
  have h (r : R[G]) (s : R[G]⁰) : ∃ (r' : R[G]) (s' : R[G]⁰), s' * r = r' * s := by
    obtain ⟨u, v, hu, huv⟩ := exists_mul_eq_mul hG r (nonZeroDivisors.coe_ne_zero s)
    exact ⟨v, ⟨u, mem_nonZeroDivisors_of_ne_zero hu⟩, huv⟩
  OreLocalization.oreSetOfNoZeroDivisors (fun r s => (h r s).choose)
    (fun r s => (h r s).choose_spec.choose) fun r s => (h r s).choose_spec.choose_spec

variable (R) in
/-- The Ore localization `K(G)` of the group algebra `R[G]` of an amenable group `G`, when it has no
zero divisors: the skew field of the fractions `s⁻¹ r` with `r` and `s ≠ 0` in `R[G]`.

See more: afw-3-manifold-groups p.100
See more: friedl-vidussi-survey-twisted-alexander p.32
Convention: the fractions are left fractions, which are also the right ones; the group algebra has no zero divisors, the source's second case, over any commutative ring `R` of coefficients. -/
abbrev OreField (hG : IsAmenable G) [NoZeroDivisors R[G]] [Nontrivial R] : Type _ :=
  letI := oreSet (R := R) hG
  OreLocalization R[G]⁰ R[G]

/-- The inclusion of the group algebra into its Ore localization. -/
noncomputable def toOreField (hG : IsAmenable G) [NoZeroDivisors R[G]] [Nontrivial R] :
    R[G] →+* OreField R hG :=
  letI := oreSet (R := R) hG
  OreLocalization.numeratorRingHom

end Published.GroupRing
