/-
Tests for the object of spin one half of the Verlinde category of quantum `sl₂`.
-/
import Canon.QuantumSl2.SpinHalf
import Canon.Lemmas.QuantumSl2.TiltingAssociator
import Canon.Lemmas.QuantumSl2.TiltingBraidingUniversal
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.QuantumSl2.TiltingRibbon

/-!
# Tests for the anyon of spin one half

The object `spinHalf s` is the fundamental object of the lemma files; it is its own dual with
loop value `-s² - s⁻²`, its braiding with itself has the form of the Kauffman bracket, and it
receives no morphism from the unit object. When `s ^ 4` is a primitive root of unity
of order `ℓ ≥ 3` it is the simple object `W_1`: it is simple, it obeys the fusion rule
`V ⊗ W_{n+1} ≅ W_{n+2} ⊕ W_n`, truncated at the last simple object, and its Frobenius–Perron
dimension is `2 cos(π/ℓ)`. For `s ^ 4 = -1` it is a zero object; for `ℓ = 3`, the level `1`, it is
invertible, its tensor square being the unit object, and at `s = e^{πi/6}` the associativity
constraint of the group of order two that it generates is the non-trivial 3-cocycle; for `ℓ = 4`,
the level `2`, it is the Ising anyon of dimension `√2`, whose tensor square is `W_2 ⊕ 1`. At the
root of unity of the path model its braid group representations are the sectors of the path
model, the Jones representations.
-/

namespace QuantumSl2.SpinHalf.Sanity

open CategoryTheory MonoidalCategory Limits VerlindeCat

universe u

variable {k : Type u} [Field k]

/-- Link. The object of spin `1/2` is the fundamental object of the lemma files. -/
theorem spinHalf_eq_fundamental (s : kˣ) : spinHalf s = fundamental s :=
  rfl

/-- Property. The object of spin `1/2` is its own dual, and its braiding with itself has the form
of the Kauffman bracket: there is an exact pairing of the object with itself, with cup `η` and
cap `ε`, whose loop value `η ≫ ε` is `-s² - s⁻²` and for which the braiding is `s + s⁻¹ U`,
where `U` is the cap followed by the cup. -/
theorem exists_cup_cap (s : kˣ) :
    ∃ p : ExactPairing (spinHalf s) (spinHalf s),
      p.coevaluation' ≫ p.evaluation' =
          (-((s : k) ^ 2) - (s : k)⁻¹ ^ 2) • 𝟙 (𝟙_ (VerlindeCat s)) ∧
        (β_ (spinHalf s) (spinHalf s)).hom =
          (s : k) • 𝟙 (spinHalf s ⊗ spinHalf s) +
            (s : k)⁻¹ • (p.evaluation' ≫ p.coevaluation') :=
  ⟨exactPairing s, cup_comp_cap s, braiding_fundamental s⟩

/-- Property. The object of spin `1/2` is not zero when `s ^ 4 ≠ -1`. -/
theorem id_spinHalf_ne_zero (s : kˣ) (hs : (s : k) ^ 4 ≠ -1) : 𝟙 (spinHalf s) ≠ 0 :=
  id_fundamental_ne_zero s hs

/-- Non-example. The object of spin `1/2` is not the unit object: every morphism from the unit
object to it is zero, because the weights `1` and `-1` of the fundamental module are not the
weight `0` of the unit. -/
theorem hom_unit_spinHalf_eq_zero (s : kˣ) (f : 𝟙_ (VerlindeCat s) ⟶ spinHalf s) : f = 0 :=
  hom_unit_fundamental_eq_zero s f

/-- Junk value. When `s ^ 4 = -1`, the level is `0` and the object of spin `1/2` is a zero
object. -/
theorem isZero_spinHalf (s : kˣ) (hs : (s : k) ^ 4 = -1) : IsZero (spinHalf s) :=
  isZero_fundamental s hs

/-- Value. The twist of the object of spin `1/2` is the scalar `s ^ 3 = q ^ (3 / 2)`, the topological
spin `q ^ (m (m + 2) / 2)` of the highest weight `m = 1`. -/
theorem twist_spinHalf (s : kˣ) :
    (VerlindeCat.twist s).hom.app (spinHalf s) = (s : k) ^ 3 • 𝟙 (spinHalf s) :=
  twist_hom_app_fundamental s

/-- Value. At the inverse square root `s⁻¹` the twist of the object of spin `1/2` is
`q ^ (-3/2) = s⁻³`: this is `θ₁ = q ^ (-m (m + 2) / 2)`, `m = 1`, for the other orientation of
the braiding. -/
theorem twist_spinHalf_inv (s : kˣ) :
    (VerlindeCat.twist s⁻¹).hom.app (spinHalf s⁻¹) = ((s : k) ^ 3)⁻¹ • 𝟙 (spinHalf s⁻¹) := by
  rw [twist_spinHalf]
  congr 1
  simp

/-- Value. The braiding of the object of spin `1/2` with itself, followed by the cap, is `-s⁻³`
times the cap: on the summand of spin `0` of the tensor square it is the inverse of the twist, up
to the sign. -/
theorem exists_braiding_comp_cap (s : kˣ) :
    ∃ p : ExactPairing (spinHalf s) (spinHalf s),
      (β_ (spinHalf s) (spinHalf s)).hom ≫ p.evaluation' =
        (-((s : k)⁻¹ ^ 3)) • p.evaluation' := by
  refine ⟨exactPairing s, ?_⟩
  change (β_ (fundamental s) (fundamental s)).hom ≫ cap s = (-((s : k)⁻¹ ^ 3)) • cap s
  rw [braiding_fundamental, Preadditive.add_comp, Linear.smul_comp, Category.id_comp,
    Linear.smul_comp, Category.assoc, cup_comp_cap, Linear.comp_smul]
  erw [Category.comp_id]
  rw [smul_smul, ← add_smul]
  congr 1
  have := s.ne_zero
  field_simp
  ring

section RootOfUnity

variable {s : kˣ} {ℓ : ℕ}

/-- Value. When `s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the object of spin `1/2`
is the member `W_1` of the sequence of the images of the Weyl modules. -/
theorem nonempty_spinHalf_iso_weylSeq_one (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) :
    Nonempty (spinHalf s ≅ weylSeq hℓ hs 1) :=
  nonempty_fundamental_iso_weylSeq_one hℓ hs

/-- Property. When `s ^ 4` is a primitive root of unity of order `ℓ ≥ 3`, that is, at a level
`k = ℓ - 2 ≥ 1`, the object of spin `1/2` is simple. -/
theorem simple_spinHalf (hℓ : 3 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) :
    Simple (spinHalf s) := by
  obtain ⟨e⟩ := nonempty_spinHalf_iso_weylSeq_one (by omega : 2 ≤ ℓ) hs
  have := simple_weylSeq (by omega : 2 ≤ ℓ) hs 1 (by omega)
  exact Simple.of_iso e

/-- Value. The fusion rule: for `n + 2 < ℓ` the tensor product of the object of spin `1/2` with
`W_{n+1}` is the direct sum of `W_{n+2}` and `W_n`. -/
theorem nonempty_spinHalf_tensor_weylSeq_iso (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)
    {n : ℕ} (hn : n + 2 < ℓ) :
    Nonempty (spinHalf s ⊗ weylSeq hℓ hs (n + 1) ≅ weylSeq hℓ hs (n + 2) ⊞ weylSeq hℓ hs n) :=
  nonempty_fundamental_tensor_weylSeq_iso hℓ hs hn

/-- Value. The truncation of the fusion rule at the last simple object: when `s ^ 4` is a
primitive root of unity of order `m + 3`, that is, at the level `k = m + 1`, the tensor product
of the object of spin `1/2` with `W_k` is `W_{k-1}`. -/
theorem nonempty_spinHalf_tensor_weylSeq_last_iso {m : ℕ} (hℓ : 2 ≤ m + 3)
    (hs : IsPrimitiveRoot ((s : k) ^ 4) (m + 3)) :
    Nonempty (spinHalf s ⊗ weylSeq hℓ hs (m + 1) ≅ weylSeq hℓ hs m) := by
  obtain ⟨e⟩ := nonempty_fundamental_tensor_weylSeq_iso hℓ hs (n := m) (by omega)
  have hz : IsZero (weylSeq hℓ hs (m + 2)) := isZero_weylSeq hℓ hs
  exact ⟨e ≪≫ (isoZeroBiprod hz).symm⟩

/-- Value. When `s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the Frobenius–Perron
dimension of the object of spin `1/2` is `2 cos(π/ℓ)`. -/
theorem FPdim_spinHalf (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) :
    TensorCat.FPdim (spinHalf s) = 2 * Real.cos (Real.pi / ℓ) :=
  FPdim_fundamental hℓ hs

/-- Value. When `s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the quantum dimension of
the object of spin `1/2`, taken with the twist, is `[2]_q`, with `q = s ^ 2`. -/
theorem ribbonDim_spinHalf [RightRigidCategory (VerlindeCat s)] (hℓ : 2 ≤ ℓ)
    (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) :
    TensorCat.ribbonDim (VerlindeCat.twist s) (spinHalf s) =
      QuantumGroup.qInt (s ^ 2) 2 • 𝟙 (𝟙_ (VerlindeCat s)) := by
  obtain ⟨e⟩ := nonempty_spinHalf_iso_weylSeq_one hℓ hs
  rw [TensorCat.ribbonDim_eq_of_iso _ e, weylSeq_eq hℓ hs (by omega)
    (isTilting_weyl hℓ hs (by omega)), ribbonDim_twist_functor_obj_weyl hℓ hs]
  rfl

/-- Value. At the level `k = 1`, where `s ^ 4` is a primitive cube root of unity, the object of
spin `1/2` is invertible: its tensor square is the unit object. -/
theorem nonempty_spinHalf_tensor_self_iso_unit (hs : IsPrimitiveRoot ((s : k) ^ 4) 3) :
    Nonempty (spinHalf s ⊗ spinHalf s ≅ 𝟙_ (VerlindeCat s)) := by
  obtain ⟨e⟩ := nonempty_spinHalf_tensor_weylSeq_last_iso (m := 0) (by omega) hs
  obtain ⟨e1⟩ := nonempty_spinHalf_iso_weylSeq_one (by omega : 2 ≤ 3) hs
  obtain ⟨e0⟩ := nonempty_weylSeq_zero_iso (by omega : 2 ≤ 3) hs
  exact ⟨whiskerLeftIso (spinHalf s) e1 ≪≫ e ≪≫ e0⟩

/-- Value. At the level `k = 2`, where `s ^ 4` is a primitive fourth root of unity, the
Frobenius–Perron dimension of the object of spin `1/2` is `√2`. -/
theorem FPdim_spinHalf_of_four (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    TensorCat.FPdim (spinHalf s) = Real.sqrt 2 := by
  rw [FPdim_spinHalf (by omega) hs]
  have h : Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 := by norm_num
  rw [h, Real.cos_pi_div_four]
  ring

/-- Value. At the level `k = 2` the tensor square of the object of spin `1/2` is the direct sum
of `W_2` and the unit object. -/
theorem nonempty_spinHalf_tensor_self_iso_of_four (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    Nonempty (spinHalf s ⊗ spinHalf s ≅
      weylSeq (by omega : 2 ≤ 4) hs 2 ⊞ 𝟙_ (VerlindeCat s)) := by
  obtain ⟨e⟩ := nonempty_spinHalf_tensor_weylSeq_iso (by omega : 2 ≤ 4) hs (n := 0) (by omega)
  obtain ⟨e1⟩ := nonempty_spinHalf_iso_weylSeq_one (by omega : 2 ≤ 4) hs
  obtain ⟨e0⟩ := nonempty_weylSeq_zero_iso (by omega : 2 ≤ 4) hs
  exact ⟨whiskerLeftIso (spinHalf s) e1 ≪≫ e ≪≫ biprod.mapIso (Iso.refl _) e0⟩

/-- Property. When `s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the object of spin
`1/2` generates: every simple object is a retract of one of its tensor powers, so finite braid
group images on its tensor powers alone decide property F. -/
theorem exists_retract_tensorPow (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)
    (S : VerlindeCat s) (hS : Simple S) :
    ∃ a : ℕ, Nonempty (Retract S (BraidRep.tensorPow (spinHalf s) a)) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := exists_weylSeq_iso_of_simple hℓ hs S hS
  suffices h : ∀ m, m < ℓ → Nonempty (Retract (weylSeq hℓ hs m)
      (BraidRep.tensorPow (spinHalf s) m)) by
    obtain ⟨r⟩ := h n (by omega)
    exact ⟨n, ⟨(Retract.ofIso e).trans r⟩⟩
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨e0⟩ := nonempty_weylSeq_zero_iso hℓ hs
    exact ⟨Retract.ofIso e0⟩
  | succ m ih =>
    intro hm
    obtain ⟨r⟩ := ih (by omega)
    have rr : Retract (spinHalf s ⊗ weylSeq hℓ hs m) (BraidRep.tensorPow (spinHalf s) (m + 1)) :=
      r.map (tensorLeft (spinHalf s))
    cases m with
    | zero =>
      obtain ⟨e1⟩ := nonempty_spinHalf_iso_weylSeq_one hℓ hs
      obtain ⟨e0⟩ := nonempty_weylSeq_zero_iso hℓ hs
      exact ⟨(Retract.ofIso (e1.symm ≪≫ (ρ_ _).symm ≪≫
        whiskerLeftIso (spinHalf s) e0.symm)).trans rr⟩
    | succ m =>
      obtain ⟨e2⟩ := nonempty_spinHalf_tensor_weylSeq_iso hℓ hs (n := m) hm
      exact ⟨((⟨biprod.inl, biprod.fst, biprod.inl_fst⟩ : Retract (weylSeq hℓ hs (m + 2))
        (weylSeq hℓ hs (m + 2) ⊞ weylSeq hℓ hs m)).trans (Retract.ofIso e2.symm)).trans rr⟩

end RootOfUnity

/-- Value. At the level `k = 1` with `s = e^{πi/6}`, so that `q = e^{πi/3}`, the associativity
constraint of the group `{𝟙, V_1}` of order two is the non-trivial 3-cocycle: for every morphism
`f` from the tensor square of the object of spin `1/2` to the unit object, in particular for
every isomorphism, the contraction of the first two factors of the tensor cube along `f` is
minus the contraction of the last two factors after the associator. -/
theorem whiskerRight_spinHalf_of_eq_exp (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 12))
    (f : spinHalf s ⊗ spinHalf s ⟶ 𝟙_ (VerlindeCat s)) :
    f ▷ spinHalf s ≫ (λ_ (spinHalf s)).hom =
      -((α_ (spinHalf s) (spinHalf s) (spinHalf s)).hom ≫
        spinHalf s ◁ f ≫ (ρ_ (spinHalf s)).hom) :=
  whiskerRight_of_eq_exp s hs f

section PathModel

open JonesRep BraidRep

/-- Value. At `s = A⁻¹`, for the number `A` of the path model with `r ≥ 2`, the representation
of the braid group on `n + 1` strands on the morphisms from the image `W_m`, `m + 1 < r`, of a
Weyl module with its divided powers to the tensor power of the object of spin `1/2` is
equivalent to the sector `m + 1` of the path model: the braid group representations of the
anyon of spin `1/2` are the Jones representations. -/
theorem nonempty_homRep_spinHalf_equiv_sectorRep (s : ℂˣ) {r : ℕ} (hr : 2 ≤ r)
    (hs : (s : ℂ) = (kauffmanA r)⁻¹) (n : ℕ) {m : ℕ} (hm : m + 1 < r)
    (h : IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) m)) :
    Nonempty ((homRep ℂ ((VerlindeCat.functor s).obj ⟨LusztigModule.weyl (s ^ 2) m, h⟩)
      (spinHalf s) (n + 1)).Equiv (sectorRep r (n + 1) (m + 1))) :=
  nonempty_homRep_weyl_equiv_sectorRep s hr hs n hm h

/-- Value. For `r ≥ 5` other than `6` and each of the four numbers `s` with `s⁴ = e^{2πi/r}`,
the closure of the image of the braid group on the morphisms from a simple object to a tensor
power of the object of spin `1/2` contains the special unitary group, for at least five
strands. -/
theorem closureContainsSU_homRep_spinHalf (s : ℂˣ) {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6)
    (hs : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r)) {n : ℕ} (hn : 5 ≤ n)
    (Y : VerlindeCat s) (hY : Simple Y) : ClosureContainsSU (homRep ℂ Y (spinHalf s) n) :=
  closureContainsSU_homRep_fundamental_of_pow_four s h5 h6 hs (by omega) (fun _ => hn) Y hY

/-- Property. For `r ≥ 5` other than `6` and each of the four numbers `s` with
`s⁴ = e^{2πi/r}`, the object of spin `1/2` is braiding universal. -/
theorem isBraidingUniversal_spinHalf (s : ℂˣ) {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6)
    (hs : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r)) :
    IsBraidingUniversal (spinHalf s) :=
  isBraidingUniversal_fundamental_of_pow_four s h5 h6 hs

end PathModel

end QuantumSl2.SpinHalf.Sanity
