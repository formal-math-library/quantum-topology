/-
Tests for Galois extensions by commutative algebras.
-/
import Canon.Published.TensorCategory.GaloisExtension
import Canon.FieldTheory.Galois.EtaleAlgebra.Sanity
import Canon.Lemmas.Links.TensorCategory.GaloisActions
import Canon.Lemmas.Links.TensorCategory.ModuleGalois

/-!
# Tests for `Published.TensorCategory.IsGaloisExtension`

* The source's notion: in the category of modules over a commutative ring `R`, a commutative algebra
  `S` with an action of a finite group is a Galois extension exactly when the group acts by
  homomorphisms of rings, the ring of invariants is `R`, and the map `S ⊗ S → ∏ S`,
  `s ⊗ t ↦ (s σ(t))_σ`, is an isomorphism.
* The characterisation by elements `x i` and `y i` with `∑ i, x i * σ (y i)` equal to `1` for the
  unit and to `0` for all other elements of the group; the group of a Galois extension acts
  faithfully, and the dimension over a field is the order of the group.
* Examples: a finite Galois extension of fields with its Galois group, the trivial extension, and
  the functions on the group.
* Non-examples, each of which satisfies all conditions but one: the Gaussian integers over the
  integers, with the conjugation; the rational numbers and the zero ring over the integers, with the
  trivial group; and the complex numbers over the real numbers, with a linear reflection that is no
  homomorphism of rings.
-/

namespace Published.TensorCategory.GaloisExtensionSanity

open CategoryTheory MonoidalCategory ModuleGalois GaloisActions
open scoped MonObj TensorProduct

universe u

attribute [local instance] moduleMonObj isCommMonObj

section General

variable {R S G : Type u} [CommRing R] [CommRing S] [Algebra R S] [Group G] [Finite G]
  {ρ : G →* Module.End R S}

/-- The source's notion: the group acts by homomorphisms of rings, the ring of invariants is `R`,
and the map `s ⊗ t ↦ (s σ(t))_σ` is an isomorphism. -/
theorem isGaloisExtension_iff : IsGaloisExtension (ModuleCat.of R S) (action ρ) ↔
    (∀ g, ρ g 1 = 1 ∧ ∀ s t, ρ g (s * t) = ρ g s * ρ g t) ∧
      (∀ s, (∀ g, ρ g s = s) → ∃! r, algebraMap R S r = s) ∧
        Function.Bijective (canonicalMap ρ) :=
  ⟨fun h => ⟨fun g => (isMonHom_iff ρ g).1 (h.isMonHom g),
    (invariants_iff ρ).1 h.existsUnique_invariant, (nonempty_isLimit_iff ρ).1 h.nonempty_isLimit⟩,
    fun h => ⟨fun g => (isMonHom_iff ρ g).2 (h.1 g), (invariants_iff ρ).2 h.2.1,
      (nonempty_isLimit_iff ρ).2 h.2.2⟩⟩

/-- A group that acts by homomorphisms of rings with ring of invariants `R` makes `S` a Galois
extension exactly when there are elements `x i` and `y i` of `S` such that `∑ i, x i * σ (y i)` is
`1` for the unit of the group and `0` for all other elements. -/
theorem isGaloisExtension_iff_elements
    (h : ∀ g, ρ g 1 = 1 ∧ ∀ s t, ρ g (s * t) = ρ g s * ρ g t)
    (hi : ∀ s, (∀ g, ρ g s = s) → ∃! r, algebraMap R S r = s) :
    IsGaloisExtension (ModuleCat.of R S) (action ρ) ↔
      ∃ (n : ℕ) (x y : Fin n → S),
        ∑ i, x i * y i = 1 ∧ ∀ g ≠ 1, ∑ i, x i * ρ g (y i) = 0 := by
  rw [isGaloisExtension_iff]
  refine ⟨fun h1 => exists_elements h1.2.2.surjective, ?_⟩
  rintro ⟨n, x, y, hxy, h0⟩
  exact ⟨h, hi, bijective_of_elements (fun g => (h g).1) (fun g => (h g).2)
    (fun s hs => (hi s hs).exists) hxy h0⟩

/-- The group of a Galois extension acts faithfully. -/
theorem injective [Nontrivial S] (h : IsGaloisExtension (ModuleCat.of R S) (action ρ)) :
    Function.Injective ρ := by
  refine (injective_iff_map_eq_one ρ).2 fun g hg => by_contra fun hg1 => ?_
  obtain ⟨n, x, y, hxy, h0⟩ := exists_elements (isGaloisExtension_iff.1 h).2.2.surjective
  have h1 := h0 g hg1
  rw [hg] at h1
  exact one_ne_zero (hxy.symm.trans h1)

/-- The rank of a Galois extension is the order of its group. -/
theorem finrank_eq_card [Nontrivial S] [Module.Free R S]
    (h : IsGaloisExtension (ModuleCat.of R S) (action ρ)) : Module.finrank R S = Nat.card G := by
  cases nonempty_fintype G
  have := Module.nontrivial R S
  let f : S ⊗[R] S →ₗ[S] (G → S) :=
    { canonicalMap ρ with
      map_smul' := fun s z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z w hz hw => simp_all [smul_add]
        | tmul t u => exact funext fun g => mul_assoc s t _ }
  have hf := (LinearEquiv.ofBijective f (isGaloisExtension_iff.1 h).2.2).finrank_eq
  rwa [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
    at hf

/-- Example: a commutative ring is a Galois extension of itself, with the trivial group. -/
theorem isGaloisExtension_self :
    IsGaloisExtension (ModuleCat.of R R) (action (1 : PUnit →* Module.End R R)) :=
  (isGaloisExtension_iff_elements (fun _ => ⟨rfl, fun _ _ => rfl⟩)
    fun s _ => ⟨s, rfl, fun _ h => h⟩).2
    ⟨1, 1, 1, by simp, fun g hg => (hg (Subsingleton.elim g 1)).elim⟩

end General

/-- Example: a finite Galois extension of fields, with its Galois group. -/
theorem isGaloisExtension_of_isGalois (k L : Type u) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] :
    IsGaloisExtension (ModuleCat.of k L) (action (AlgEquiv.toLinearMapHom k L)) := by
  refine isGaloisExtension_iff.2 ⟨fun g => ⟨map_one g, map_mul g⟩, fun s hs => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed s).2 hs
    exact ⟨r, hr, fun r' hr' => (algebraMap k L).injective (hr'.trans hr.symm)⟩
  · have h : canonicalMap (AlgEquiv.toLinearMapHom k L) =
        (Algebra.Sanity.galoisSplitting k L).toLinearMap.restrictScalars k :=
      TensorProduct.ext' fun s t => funext fun g =>
        (Algebra.Sanity.galoisSplitting_tmul k L s t g).symm
    rw [h]
    exact Algebra.Sanity.galoisSplitting_bijective k L

/-- Example: the functions on a finite group `G` with values in `R`, with the translations. -/
theorem isGaloisExtension_functions (R G : Type u) [CommRing R] [Group G] [Finite G] :
    IsGaloisExtension (ModuleCat.of R (G → R)) (action (translation R G)) := by
  classical
  cases nonempty_fintype G
  have h : ∀ f : G → R, (∀ g, translation R G g f = f) → ∃! r, algebraMap R (G → R) r = f := by
    refine fun f hf => ⟨f 1, funext fun x => ?_, fun r hr => congrFun hr 1⟩
    exact (congrFun (hf x) 1).symm.trans (congrArg f (one_mul x))
  refine isGaloisExtension_iff.2 ⟨fun g => ⟨rfl, fun _ _ => rfl⟩, h, bijective_of_elements
    (fun _ => rfl) (fun _ _ _ => rfl) (fun f hf => (h f hf).exists) (x := fun h => Pi.single h 1)
    (y := fun h => Pi.single h 1) (funext fun x => ?_) fun g hg => funext fun x => ?_⟩
  · simp [Pi.single_apply]
  · simp [Pi.single_apply, translation, LinearMap.funLeft_apply, hg]

/-- Non-example: the Gaussian integers are no Galois extension of the integers with the conjugation,
since the prime number `2` ramifies. -/
theorem not_isGaloisExtension_gaussianInt :
    ¬ IsGaloisExtension (ModuleCat.of ℤ GaussianInt) (action conjugation) := by
  intro h1
  obtain ⟨n, x, y, hxy, h0⟩ := exists_elements (isGaloisExtension_iff.1 h1).2.2.surjective
  have h2 := h0 (-1) (by decide)
  have h3 : ∀ i, x i * y i = x i * conjugation (-1) (y i) + 2 * (x i * ⟨0, (y i).im⟩) := fun i => by
    rw [mul_left_comm, ← mul_add]
    congr 1
    ext <;> simp [conjugation]
    ring
  have h4 := congrArg Zsqrtd.re hxy
  simp only [h3, Finset.sum_add_distrib, h2, ← Finset.mul_sum] at h4
  simp at h4
  omega

/-- Non-example: the rational numbers are no Galois extension of the integers with the trivial
group, since they are all invariant. -/
theorem not_isGaloisExtension_rat :
    ¬ IsGaloisExtension (ModuleCat.of ℤ ℚ) (action (1 : Unit →* Module.End ℤ ℚ)) := by
  intro h
  obtain ⟨r, hr, -⟩ := (isGaloisExtension_iff.1 h).2.1 (1 / 2) fun _ => rfl
  have h1 : ((2 * r : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    have h2 : (r : ℚ) = 1 / 2 := hr
    push_cast
    rw [h2]
    norm_num
  have h3 := Int.cast_injective h1
  omega

/-- Non-example: the zero ring is no Galois extension of the integers. -/
theorem not_isGaloisExtension_punit :
    ¬ IsGaloisExtension (ModuleCat.of ℤ Unit) (action (1 : Unit →* Module.End ℤ Unit)) := fun h =>
  zero_ne_one (((isGaloisExtension_iff.1 h).2.1 0 fun _ => rfl).unique rfl rfl)

/-- Non-example: the complex numbers are no Galois extension of the real numbers with a linear
reflection that fixes `1` but is no homomorphism of rings. -/
theorem not_isGaloisExtension_reflection :
    ¬ IsGaloisExtension (ModuleCat.of ℝ ℂ) (action reflection) := by
  intro h
  have h1 := ((isGaloisExtension_iff.1 h).1 (-1)).2 Complex.I Complex.I
  have h2 := congrArg Complex.im h1
  norm_num [reflection] at h2

end Published.TensorCategory.GaloisExtensionSanity
