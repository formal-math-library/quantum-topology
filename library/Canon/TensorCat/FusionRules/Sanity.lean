/-
Tests for the fusion rules of a fusion category.
-/
import Canon.TensorCat.FusionRules
import Canon.FusionRules.SmallRank
import Canon.Lemmas.TensorCat.HasFusionRules
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.FusionRules
import Canon.Lemmas.FusionMat.Dagger
import Canon.Lemmas.FusionMat.FibonacciRules

namespace TensorCat

namespace HasFusionRulesSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u t t'

section Vec

variable (k : Type u) [Field k] [IsAlgClosed k]

attribute [local instance] fgModuleCat_isFusion

/-- Finite-dimensional vector spaces have the fusion rules with a single label: the unit
object is the only simple object and it occurs once in its tensor square. -/
theorem hasFusionRules_fgModuleCat :
    HasFusionRules k (fun _ _ _ : Fin 1 => 1) (fun _ => 𝟙_ (FGModuleCat.{u} k)) :=
  ⟨⟨Iso.refl _⟩, fun _ => fgModuleCat_simple_unit k, fun _ _ _ => Subsingleton.elim _ _,
    fun X _ => ⟨0, fgModuleCat_simple_iso_unit k X⟩, fun _ _ _ => fusionCoeff_fgModuleCat_unit k⟩

/-- A wrong multiplicity is rejected: the unit object of vector spaces does not occur twice in
its tensor square. -/
theorem not_hasFusionRules_fgModuleCat_two :
    ¬ HasFusionRules k (fun _ _ _ : Fin 1 => 2) (fun _ => 𝟙_ (FGModuleCat.{u} k)) := by
  intro h
  have h1 := h.fusionCoeff_eq 0 0 0
  rw [fusionCoeff_fgModuleCat_unit] at h1
  exact absurd h1 (by decide)

/-- Vector spaces have no fusion rules with two labels, whatever the multiplicities and the
labelled objects: the two labelled objects would be isomorphic simple objects. -/
theorem not_hasFusionRules_fgModuleCat_fin_two (N : Fin 2 → Fin 2 → Fin 2 → ℕ)
    (L : Fin 2 → FGModuleCat.{u} k) : ¬ HasFusionRules k N L := by
  intro h
  have := h.simple 0
  have := h.simple 1
  obtain ⟨e0⟩ := fgModuleCat_simple_iso_unit k (L 0)
  obtain ⟨e1⟩ := fgModuleCat_simple_iso_unit k (L 1)
  exact absurd (h.eq_of_iso (e0 ≪≫ e1.symm)) (by decide)

/-- In particular vector spaces do not have the Fibonacci fusion rules. -/
theorem not_hasFusionRules_fgModuleCat_fibonacci (L : Fin 2 → FGModuleCat.{u} k) :
    ¬ HasFusionRules k FusionRules.fibonacci L :=
  not_hasFusionRules_fgModuleCat_fin_two k FusionRules.fibonacci L

end Vec

section VecG

open groupCohomology

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The category `Vec_G^ω` of vector spaces graded by a finite group `G`, with associativity
twisted by any 3-cocycle `ω`, has the fusion rules of the group: the labels are the elements of
`G`, written additively, the label `z` occurs in the product of `x` and `y` exactly when
`x + y = z`, and then once. -/
theorem hasFusionRules_vecG {G : Type v} [Group G] [Finite G] [DecidableEq G]
    (ω : mulCocycles₃ G kˣ) :
    HasFusionRules k (fun x y z : Additive G => if x + y = z then 1 else 0)
      (fun g : Additive G => VecG.single k ω g.toMul) :=
  VecG.hasFusionRules_single Additive.toMul rfl

/-- The categories `Vec_G^ω` of the group with two elements, among them super vector spaces
without their braiding, have the fusion rules of that group: `1 ⊗ 1 = 0`. -/
theorem hasFusionRules_vecG_two (ω : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ) :
    HasFusionRules k (fun x y z : ZMod 2 => if x + y = z then 1 else 0)
      (fun g : ZMod 2 => VecG.single k ω (Multiplicative.ofAdd g)) :=
  VecG.hasFusionRules_single Multiplicative.ofAdd rfl

/-- The label `0` must carry the unit object: the labelling of `Vec_G`, for the group with two
elements, that exchanges the two simple objects gives no fusion rules. -/
theorem not_hasFusionRules_vecG_swap (ω : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)
    (N : ZMod 2 → ZMod 2 → ZMod 2 → ℕ) :
    ¬ HasFusionRules k N (fun g : ZMod 2 => VecG.single k ω (Multiplicative.ofAdd (g + 1))) := by
  intro h
  obtain ⟨e⟩ := h.unit_iso
  have hd : Multiplicative.ofAdd ((0 : ZMod 2) + 1) = 1 :=
    VecG.single_iso_iff.1 ⟨e ≪≫ VecG.nonempty_unit_iso_single.some⟩
  revert hd
  decide

/-- Every simple object must carry a label: the unit object alone gives no fusion rules in
`Vec_G`, for the group with two elements. -/
theorem not_hasFusionRules_vecG_unit (ω : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)
    (N : Fin 1 → Fin 1 → Fin 1 → ℕ) :
    ¬ HasFusionRules k N (fun _ : Fin 1 => VecG.single k ω (1 : Multiplicative (ZMod 2))) := by
  intro h
  obtain ⟨i, ⟨e⟩⟩ := h.exists_iso (VecG.single k ω (Multiplicative.ofAdd (1 : ZMod 2)))
  have hd : Multiplicative.ofAdd (1 : ZMod 2) = 1 := VecG.single_iso_iff.1 ⟨e⟩
  revert hd
  decide

/-- The multiplicity `N i j l` is that of the label `l` in the product of `i` and `j`, in this
order of the indices: in `Vec_G`, for the group with three elements, the rules `y + z = x`,
which are the group rules with the three indices rotated, are not those of the standard
labelling. -/
theorem not_hasFusionRules_vecG_rotated (ω : mulCocycles₃ (Multiplicative (ZMod 3)) kˣ) :
    ¬ HasFusionRules k (fun x y z : ZMod 3 => if y + z = x then 1 else 0)
      (fun g : ZMod 3 => VecG.single k ω (Multiplicative.ofAdd g)) := by
  intro h
  have h1 := h.fusionCoeff_eq 1 1 2
  rw [VecG.fusionCoeff_single] at h1
  revert h1
  decide

/-- No category `Vec_G^ω` has the Fibonacci fusion rules, whatever the labelling: the relation
`1 ⊗ 1 = 0 + 1` would force the two labelled objects to have the same degree. -/
theorem not_hasFusionRules_vecG_fibonacci {G : Type v} [Group G] [Finite G]
    (ω : mulCocycles₃ G kˣ) (L : Fin 2 → VecG k ω) :
    ¬ HasFusionRules k FusionRules.fibonacci L := by
  classical
  intro h
  have hs := h.simple
  choose a ha using fun i => VecG.exists_iso_single_of_simple (L i)
  have h' : RealisesFusionRules k FusionRules.fibonacci
      (fun i => VecG.single k ω ((L i).deg (a i))) :=
    h.of_iso fun i => ⟨@asIso _ _ _ _ _ (ha i)⟩
  have h0 := h'.fusionCoeff_eq 1 1 0
  have h1 := h'.fusionCoeff_eq 1 1 1
  rw [VecG.fusionCoeff_single] at h0 h1
  have e0 : (L 1).deg (a 1) * (L 1).deg (a 1) = (L 0).deg (a 0) := by
    by_contra hne
    rw [if_neg hne] at h0
    revert h0
    decide
  have e1 : (L 1).deg (a 1) * (L 1).deg (a 1) = (L 1).deg (a 1) := by
    by_contra hne
    rw [if_neg hne] at h1
    revert h1
    decide
  have e : Nonempty (VecG.single k ω ((L 0).deg (a 0)) ≅ VecG.single k ω ((L 1).deg (a 1))) :=
    VecG.single_iso_iff.2 (e0.symm.trans e1)
  exact absurd (h'.eq_of_iso e.some) (by decide)

end VecG

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion

/-- The Fibonacci category over the complex numbers, built on the F-symbols with
`F^{τττ}_τ = [[φ⁻¹, φ^{-1/2}], [φ^{-1/2}, -φ⁻¹]]` for the golden ratio `φ`, is a fusion
category. -/
theorem isFusion_fib : IsFusion ℂ (Fib complexDatum) :=
  Fib.isFusion complexDatum

/-- The Fibonacci category over the complex numbers has the Fibonacci fusion rules: its
simple objects are the unit object and `τ`, with the labels `0` and `1`. -/
theorem hasFusionRules_fib :
    HasFusionRules ℂ FusionRules.fibonacci (Fib.obj complexDatum) :=
  Fib.hasFusionRules complexDatum

/-- The same for the Fibonacci category of any parameters over any algebraically closed
field. -/
theorem hasFusionRules_fib_datum {k : Type v} [Field k] [IsAlgClosed k] (d : Datum k) :
    HasFusionRules k FusionRules.fibonacci (Fib.obj d) :=
  Fib.hasFusionRules d

/-- In a Fibonacci category the square of `τ` is the direct sum of the unit object and `τ`:
the relation that the table of the Fibonacci rules encodes. -/
theorem fib_tau_sq {k : Type v} [Field k] (d : Datum k) :
    ∃ b : BinaryBicone (Fib.obj d 0) (Fib.obj d 1),
      Nonempty b.IsBilimit ∧ Nonempty (Fib.obj d 1 ⊗ Fib.obj d 1 ≅ b.pt) := by
  let R := Fib.realization d
  have h0 : fusion 1 1 0 := by decide
  have h1 : fusion 1 1 1 := by decide
  let b : BinaryBicone (Fib.obj d 0) (Fib.obj d 1) :=
    { pt := Fib.obj d 1 ⊗ Fib.obj d 1
      fst := R.w 1 1 0
      snd := R.w 1 1 1
      inl := R.v 1 1 0
      inr := R.v 1 1 1
      inl_fst := R.v_w 1 1 0 h0
      inl_snd := R.v_w_of_ne (by decide)
      inr_fst := R.v_w_of_ne (by decide)
      inr_snd := R.v_w 1 1 1 h1 }
  refine ⟨b, ⟨isBinaryBilimitOfTotal b ?_⟩, ⟨Iso.refl _⟩⟩
  have := R.sum_w_v 1 1
  rwa [Fin.sum_univ_two] at this

/-- The rules of the group with two elements are not those of a Fibonacci category, whatever
the labelling: the non-trivial label would have to carry `τ`, whose square contains `τ`. -/
theorem not_hasFusionRules_fib_group {k : Type v} [Field k] [IsAlgClosed k] (d : Datum k)
    (L : ZMod 2 → Fib d) :
    ¬ HasFusionRules k (fun x y z : ZMod 2 => if x + y = z then 1 else 0) L := by
  intro h
  obtain ⟨σ, h0, -, hN⟩ := h.exists_equiv (Fib.hasFusionRules d)
  have h1 : σ 1 = 1 := by
    have hne : σ 1 ≠ 0 := fun h1 => absurd (σ.injective (h1.trans h0.symm)) (by decide)
    omega
  have := hN 1 1 1
  rw [h1] at this
  revert this
  decide

end Fibonacci

section Properties

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {ι : Type t} [Zero ι] {N : ι → ι → ι → ℕ}
  {L : ι → C}

/-- The number of labels is the rank of the category. -/
theorem card_eq_rank (h : HasFusionRules k N L) : Nat.card ι = rank C :=
  h.card_eq_rank

/-- The unit object of a category that has fusion rules is simple. -/
theorem simple_unit (h : HasFusionRules k N L) : Simple (𝟙_ C) :=
  h.simple_unit

/-- The multiplicities are determined by the labelled objects. -/
theorem eq_of_eq (h : HasFusionRules k N L) {N' : ι → ι → ι → ℕ} (h' : HasFusionRules k N' L) :
    N = N' :=
  h.eq_of_eq h'

/-- The property only depends on the isomorphism classes of the labelled objects. -/
theorem of_iso (h : HasFusionRules k N L) {L' : ι → C} (e : ∀ i, Nonempty (L' i ≅ L i)) :
    HasFusionRules k N L' :=
  h.of_iso e

/-- The labels can be renamed by a bijection that preserves the label `0`. -/
theorem relabel (h : HasFusionRules k N L) {ι' : Type t'} [Zero ι'] (σ : ι' ≃ ι)
    (h0 : σ 0 = 0) : HasFusionRules k (fun i j l => N (σ i) (σ j) (σ l)) (L ∘ σ) :=
  h.relabel σ h0

/-- The labelling is unique up to renaming: two labellings of the simple objects of the same
category differ by a bijection of the labels that preserves `0`, matches the labelled objects
up to isomorphism and carries one family of multiplicities to the other. -/
theorem exists_equiv (h : HasFusionRules k N L) {ι' : Type t'} [Zero ι']
    {N' : ι' → ι' → ι' → ℕ} {L' : ι' → C} (h' : HasFusionRules k N' L') :
    ∃ σ : ι ≃ ι', σ 0 = 0 ∧ (∀ i, Nonempty (L i ≅ L' (σ i))) ∧
      ∀ i j l, N i j l = N' (σ i) (σ j) (σ l) :=
  h.exists_equiv h'

/-- In a braided category the fusion rules are commutative. -/
theorem comm [BraidedCategory C] (h : HasFusionRules k N L) (i j l : ι) :
    N i j l = N j i l :=
  h.comm i j l

open scoped Classical in
/-- The label `0` is a left unit of the fusion rules. -/
theorem unit_left (h : HasFusionRules k N L) (j l : ι) :
    N 0 j l = if j = l then 1 else 0 := by
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  exact h.unit_left j l

open scoped Classical in
/-- The label `0` is a right unit of the fusion rules. -/
theorem unit_right (h : HasFusionRules k N L) (i l : ι) :
    N i 0 l = if i = l then 1 else 0 := by
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  exact h.unit_right i l

/-- Having the fusion rules `N` is the statement of the source on direct sum decompositions:
the labelled objects are pairwise non-isomorphic simple objects, one in each isomorphism class,
the label `0` carries the unit object, and every product `L i ⊗ L j` is a direct sum of
labelled objects in which the label `l` occurs `N i j l` times. -/
theorem hasFusionRules_iff_decomposition :
    HasFusionRules k N L ↔
      Nonempty (L 0 ≅ 𝟙_ C) ∧ (∀ i, Simple (L i)) ∧ (∀ i j, Nonempty (L i ≅ L j) → i = j) ∧
        (∀ X : C, Simple X → ∃ i, Nonempty (X ≅ L i)) ∧
        ∀ i j, ∃ (n : ℕ) (c : Fin n → ι) (b : Bicone fun a => L (c a)),
          Nonempty b.IsBilimit ∧ Nonempty (L i ⊗ L j ≅ b.pt) ∧
            ∀ l, Nat.card {a // c a = l} = N i j l := by
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  constructor
  · intro h
    exact ⟨h.unit_iso, h.simple, fun i j ⟨e⟩ => h.eq_of_iso e, fun X hX => h.exists_iso X,
      h.exists_bicone⟩
  · rintro ⟨h0, hs, hinj, hsurj, hdec⟩
    exact RealisesFusionRules.of_bicone h0 hs hinj hsurj hdec

end Properties

section Existence

open FSymbol.Fibonacci

/-- The Fibonacci fusion rules are the fusion rules of a unitary modular category: there are a
fusion category over `ℂ` with a braiding and a dagger for which it is a unitary modular
category, and a labelling of its two simple objects with the Fibonacci fusion rules. -/
theorem exists_unitaryModular_hasFusionRules_fibonacci :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : IsFusion ℂ C) (_ : DaggerCategory C)
      (_ : IsUnitaryModular C) (L : Fin 2 → C), HasFusionRules ℂ FusionRules.fibonacci L :=
  ⟨Fib complexDatum, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Fib.isFusion complexDatum, inferInstance, Fib.isUnitaryModular, Fib.obj complexDatum,
    Fib.hasFusionRules complexDatum⟩

end Existence

end HasFusionRulesSanity

end TensorCat
