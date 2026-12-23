import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.RingTheory.OreLocalization.OreSet
import Mathlib.RingTheory.OreLocalization.Ring

noncomputable section

open OreLocalization
open scoped nonZeroDivisors

namespace OreExtension

universe u v w

section Lift

variable {A : Type v} [Ring A] [Nontrivial A] [NoZeroDivisors A] [OreSet A⁰]
  {D : Type w} [DivisionRing D]

/-- The images of the nonzero elements of `A` under an injective `φ : A → D`, as units of `D`. -/
def unitsOf (φ : A →+* D) (hφ : Function.Injective φ) : A⁰ →* Dˣ where
  toFun s := Units.mk0 (φ s) fun h => nonZeroDivisors.ne_zero s.2 (hφ (by rw [h, map_zero]))
  map_one' := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp)

/-- The extension of an injective `φ : A → D` into a division ring to the fractions
`A[(A⁰)⁻¹]`: `s⁻¹ r ↦ φ(s)⁻¹ φ(r)`. -/
def liftFrac (φ : A →+* D) (hφ : Function.Injective φ) : OreLocalization A⁰ A →+* D :=
  universalHom φ (unitsOf φ hφ) fun _ => rfl

omit [NoZeroDivisors A] in
/-- `liftFrac φ` agrees with `φ` on numerators. -/
theorem liftFrac_num (φ : A →+* D) (hφ : Function.Injective φ) (r : A) :
    liftFrac φ hφ (numeratorHom r) = φ r :=
  universalHom_commutes _ _ _

omit [Nontrivial A] [NoZeroDivisors A] in
/-- The numerator map `A → A[(A⁰)⁻¹]` is injective. -/
theorem numerator_injective :
    Function.Injective (numeratorRingHom : A →+* OreLocalization A⁰ A) :=
  numeratorHom_inj inf_le_left

omit [Nontrivial A] [NoZeroDivisors A] in
/-- The numerator map `r ↦ r / 1` is injective (as a function). -/
theorem numeratorHom_injective :
    Function.Injective (numeratorHom : A → OreLocalization A⁰ A) :=
  numeratorHom_inj inf_le_left

/-- A ring endomorphism of `A[(A⁰)⁻¹]` that fixes every numerator is the identity. -/
theorem ringHom_eq_id (h : OreLocalization A⁰ A →+* OreLocalization A⁰ A)
    (hh : ∀ r, h (numeratorHom r) = numeratorHom r) : h = RingHom.id _ := by
  have hu := fun (φ : OreLocalization A⁰ A →+* OreLocalization A⁰ A)
      (hφ : ∀ r, φ (numeratorHom r) = numeratorHom r) =>
    universalHom_unique (S := A⁰) numeratorRingHom
      (unitsOf numeratorRingHom numerator_injective) (fun _ => rfl) φ hφ
  exact (hu h hh).trans (hu (RingHom.id _) fun _ => rfl).symm

/-- A left fraction is `s⁻¹ r`: `r /ₒ s = (s / 1)⁻¹ (r / 1)`. -/
theorem oreDiv_eq_inv_mul (r : A) (s : A⁰) :
    r /ₒ s = (numeratorHom (s : A))⁻¹ * numeratorHom r := by
  rw [eq_inv_mul_iff_mul_eq₀ (by
    rw [Ne, ← map_zero (numeratorRingHom : A →+* OreLocalization A⁰ A)]
    exact numerator_injective.ne (nonZeroDivisors.ne_zero s.2))]
  change (s : A) /ₒ 1 * (r /ₒ s) = r /ₒ 1
  rw [OreLocalization.mul_cancel]

/-- The numerators generate `A[(A⁰)⁻¹]` as a skew field. -/
theorem closure_range_numerator :
    Subfield.closure (Set.range (numeratorRingHom : A →+* OreLocalization A⁰ A)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using OreLocalization.ind with
  | _ r s =>
    rw [oreDiv_eq_inv_mul]
    exact Subfield.mul_mem _ (Subfield.inv_mem _ (Subfield.subset_closure ⟨(s : A), rfl⟩))
      (Subfield.subset_closure ⟨r, rfl⟩)

end Lift

/-- The numerator map `r ↦ r / 1` as an `R`-algebra map `A → A[(A⁰)⁻¹]`. -/
def numeratorAlgHom (R : Type u) [CommRing R] {A : Type v} [Ring A] [Algebra R A] [OreSet A⁰] :
    A →ₐ[R] OreLocalization A⁰ A where
  __ := (numeratorRingHom : A →+* OreLocalization A⁰ A)
  commutes' _ := rfl

section Map

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A] [Nontrivial A]
  [NoZeroDivisors A] [OreSet A⁰]

/-- The ring endomorphism `s⁻¹ r ↦ σ(s)⁻¹ σ(r)` of `A[(A⁰)⁻¹]` induced by an automorphism `σ`. -/
def fracMap (σ : A ≃ₐ[R] A) : OreLocalization A⁰ A →+* OreLocalization A⁰ A :=
  liftFrac (numeratorRingHom.comp (σ : A →+* A)) (numerator_injective.comp σ.injective)

/-- `fracMap σ` sends the numerator `r` to the numerator `σ r`. -/
theorem fracMap_num (σ : A ≃ₐ[R] A) (r : A) :
    fracMap σ (numeratorHom r) = numeratorHom (σ r) :=
  liftFrac_num _ _ r

/-- `fracMap σ.symm` undoes `fracMap σ`. -/
theorem fracMap_symm_comp (σ : A ≃ₐ[R] A) :
    (fracMap σ.symm).comp (fracMap σ) = RingHom.id _ :=
  ringHom_eq_id _ fun r => by
    rw [RingHom.comp_apply, fracMap_num, fracMap_num, AlgEquiv.symm_apply_apply]

/-- The extension of an `R`-algebra automorphism `σ` of `A` to the skew field of fractions
`A[(A⁰)⁻¹]`: `s⁻¹ r ↦ σ(s)⁻¹ σ(r)`, built directly from the universal property. -/
def oreMap (σ : A ≃ₐ[R] A) : OreLocalization A⁰ A ≃ₐ[R] OreLocalization A⁰ A :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (fracMap σ) (fracMap σ.symm)
    (by simpa only [AlgEquiv.symm_symm] using fracMap_symm_comp σ.symm)
    (fracMap_symm_comp σ)) fun r => by
      change fracMap σ (numeratorHom (algebraMap R A r)) = numeratorHom (algebraMap R A r)
      rw [fracMap_num, AlgEquiv.commutes]

/-- `oreMap σ` sends the numerator `r` to the numerator `σ r`. -/
theorem oreMap_num (σ : A ≃ₐ[R] A) (r : A) :
    oreMap σ (numeratorHom r) = numeratorHom (σ r) :=
  fracMap_num σ r

/-- `oreMap σ` on a left fraction: `s⁻¹ r ↦ σ(s)⁻¹ σ(r)`. -/
theorem oreMap_frac (σ : A ≃ₐ[R] A) (r : A) (s : A⁰) :
    oreMap σ (r /ₒ s) = (numeratorHom (σ s))⁻¹ * numeratorHom (σ r) := by
  rw [oreDiv_eq_inv_mul, map_mul, map_inv₀, oreMap_num, oreMap_num]

end Map

/-- Uniqueness: two `R`-algebra automorphisms of `K` that agree on `range ι` are equal, when
`range ι` generates `K` as a skew field. No Ore condition is needed. -/
def ExtensionUnique (R : Type u) (A : Type v) (K : Type w) [CommRing R] [Ring A] [Algebra R A]
    [DivisionRing K] [Algebra R K] (ι : A →ₐ[R] K) : Prop :=
  Subfield.closure (Set.range ι) = ⊤ → ∀ τ τ' : K ≃ₐ[R] K, (∀ x, τ (ι x) = τ' (ι x)) → τ = τ'

/-- Existence: over a ring `A` whose nonzero elements form a left Ore set, every `R`-algebra
automorphism `σ` of `A` extends to any division ring `K` generated by an injective image of `A`. -/
def ExtensionExists (R : Type u) (A : Type v) (K : Type w) [CommRing R] [Ring A] [Algebra R A]
    [DivisionRing K] [Algebra R K] (ι : A →ₐ[R] K) : Prop :=
  Nonempty (OreSet A⁰) → Function.Injective ι → Subfield.closure (Set.range ι) = ⊤ →
    ∀ σ : A ≃ₐ[R] A, ∃ τ : K ≃ₐ[R] K, ∀ x, τ (ι x) = ι (σ x)

/-- An injective map into a division ring leaves its source without zero divisors. -/
theorem noZeroDivisors_of_injective {R : Type u} {A : Type v} {K : Type w} [CommRing R] [Ring A]
    [Algebra R A] [DivisionRing K] [Algebra R K] (ι : A →ₐ[R] K) (hι : Function.Injective ι) :
    NoZeroDivisors A :=
  hι.noZeroDivisors ι (map_zero ι) (map_mul ι)

/-- Automorphisms of `K` are determined on a generating image (`ExtensionUnique`). -/
theorem extensionUnique (R : Type u) (A : Type v) (K : Type w) [CommRing R] [Ring A]
    [Algebra R A] [DivisionRing K] [Algebra R K] (ι : A →ₐ[R] K) : ExtensionUnique R A K ι := by
  intro hgen τ τ' h
  have hon : Set.EqOn (τ : K →+* K) (τ' : K →+* K) (Subfield.closure (Set.range ι)) :=
    RingHom.eqOn_field_closure (by rintro _ ⟨x, rfl⟩; exact h x)
  rw [hgen] at hon
  exact AlgEquiv.ext fun k => hon (Subfield.mem_top k)

/-- Automorphisms of a left Ore domain extend to a generated division ring (`ExtensionExists`):
`τ = E ∘ oreMap σ ∘ E⁻¹` with `E : A[(A⁰)⁻¹] ≃ K` the extension of `ι`. -/
theorem extensionExists (R : Type u) (A : Type v) (K : Type w) [CommRing R] [Ring A]
    [Algebra R A] [DivisionRing K] [Algebra R K] (ι : A →ₐ[R] K) : ExtensionExists R A K ι := by
  rintro ⟨inst⟩ hι hgen σ
  have : NoZeroDivisors A := noZeroDivisors_of_injective ι hι
  have : Nontrivial A := ⟨⟨0, 1, fun h => zero_ne_one (α := K) (by simpa using congrArg ι h)⟩⟩
  let e := liftFrac (ι : A →+* K) hι
  have he : Function.Bijective e := by
    refine ⟨e.injective, fun k => ?_⟩
    have hle : Subfield.closure (Set.range ι) ≤ e.fieldRange :=
      Subfield.closure_le.2 (by rintro _ ⟨x, rfl⟩; exact ⟨numeratorHom x, liftFrac_num _ hι x⟩)
    rw [hgen] at hle
    exact hle (Subfield.mem_top k)
  let E := RingEquiv.ofBijective e he
  let τ₀ : K ≃+* K := E.symm.trans ((oreMap σ).toRingEquiv.trans E)
  have hτ₀ : ∀ x, τ₀ (ι x) = ι (σ x) := fun x => by
    have h1 : E.symm (ι x) = numeratorHom x :=
      E.symm_apply_eq.2 (liftFrac_num (ι : A →+* K) hι x).symm
    change E (oreMap σ (E.symm (ι x))) = ι (σ x)
    rw [h1, oreMap_num]
    exact liftFrac_num (ι : A →+* K) hι (σ x)
  refine ⟨AlgEquiv.ofRingEquiv (f := τ₀) fun r => ?_, fun x => ?_⟩
  · rw [← ι.commutes, hτ₀, AlgEquiv.commutes]
  · exact hτ₀ x

end OreExtension
