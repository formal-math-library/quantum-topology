import Canon.TensorCat.SuperVec
import Canon.TensorCat.SVec
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecG.SVecBridge

/-!
# Tests for super vector spaces over a field

`TensorCat.SuperVec k` is the symmetric category `sVec` of super vector spaces over the field
`k`: the `ℤ/2`-graded vector spaces, in the matrix model, with the Koszul sign braiding.

Tests over any field `k`:

* the sign rule: the braiding sends the tensor of two basis vectors to the tensor in the other
  order, with the sign `-1` exactly when both are odd; the braiding of `k^{1|1}` with itself;
* in characteristic `2`, outside the source's domain, the braiding is the plain exchange;
* `sVec` is a fusion category with two classes of simple objects, the even line, which is the
  unit object, and the odd line; the tensor square of the odd line is the even line;
* the braiding of the odd line with itself is `-1`;
* every object is transparent, so `sVec` is not non-degenerate.

Tests when `2 ≠ 0` in `k`, the setting of the source:

* the braiding of the odd line with itself is not the identity, and the only objects whose
  braiding with themselves is the identity are zero and the even line;
* `sVec` is not braided equivalent to the `ℤ/2`-graded vector spaces with the exchange of the
  factors without sign.

Link with `TensorCat.SVec`, the complex super vector spaces as representations of `ℤ/2`: over
the complex numbers the two are braided equivalent, the odd line going to the fermion.
-/

namespace TensorCat

namespace SuperVecSanity

open CategoryTheory MonoidalCategory groupCohomology

universe u

variable (k : Type u) [Field k]

/-- The odd line: the super vector space with one basis vector, of odd degree. -/
abbrev oddLine : (SuperVec k).1 :=
  VecG.single k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) (Multiplicative.ofAdd 1)

/-- The Koszul sign rule: the braiding `X ⊗ Y ⟶ Y ⊗ X` sends the tensor of the basis vectors
`x` and `y` to the tensor of `y` and `x`, with the sign `-1` when `x` and `y` are both odd and
`1` otherwise. -/
theorem mat_braiding (X Y : (SuperVec k).1) (x : X.ι) (y : Y.ι) (q : Y.ι × X.ι) :
    VecG.mat (β_ X Y).hom (x, y) q =
      if (y, x) = q then
        if (X.deg x).toAdd = 1 ∧ (Y.deg y).toAdd = 1 then -1 else 1
      else 0 := by
  have h : VecG.mat (β_ X Y).hom (x, y) q =
      if (y, x) = q then ((VecG.sVecCocycle k).1.2 (X.deg x) (Y.deg y) : k) else 0 := rfl
  rw [h, VecG.sVecCocycle_braid]
  have h2 : ∀ a b : ZMod 2, ((VecG.zsign k (a * b) : kˣ) : k) =
      if a = 1 ∧ b = 1 then -1 else 1 := by
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    intro a b
    rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
      simp [VecG.zsign_zero, VecG.zsign_one]
  exact congrArg (fun t => if (y, x) = q then t else 0) (h2 _ _)

/-- The braiding on a concrete super vector space: on `k^{1|1} ⊗ k^{1|1}`, where `k^{1|1}` has
the even basis vector `e₀` and the odd basis vector `e₁`, the braiding sends `e₁ ⊗ e₁` to
`-e₁ ⊗ e₁`, sends `e₀ ⊗ e₁` to `e₁ ⊗ e₀` and fixes `e₀ ⊗ e₀`. -/
theorem mat_braiding_oneOne :
    let V : (SuperVec k).1 := VecG.Obj.of k _ (ZMod 2) Multiplicative.ofAdd
    VecG.mat (β_ V V).hom ((1 : ZMod 2), (1 : ZMod 2)) (1, 1) = -1 ∧
      VecG.mat (β_ V V).hom ((0 : ZMod 2), (1 : ZMod 2)) (1, 0) = 1 ∧
      VecG.mat (β_ V V).hom ((0 : ZMod 2), (0 : ZMod 2)) (0, 0) = 1 ∧
      VecG.mat (β_ V V).hom ((0 : ZMod 2), (1 : ZMod 2)) (0, 1) = 0 := by
  intro V
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mat_braiding, if_pos rfl, if_pos ⟨rfl, rfl⟩]
  · rw [mat_braiding, if_pos rfl, if_neg]
    rintro ⟨h, -⟩
    exact h01 h
  · rw [mat_braiding, if_pos rfl, if_neg]
    rintro ⟨h, -⟩
    exact h01 h
  · rw [mat_braiding, if_neg]
    intro h
    exact h01 (congrArg Prod.snd h)

/-- In characteristic `2` the braiding is the exchange of the two factors, without sign. -/
theorem mat_braiding_of_two_eq_zero (h2 : (2 : k) = 0) (X Y : (SuperVec k).1) (x : X.ι)
    (y : Y.ι) (q : Y.ι × X.ι) :
    VecG.mat (β_ X Y).hom (x, y) q = if (y, x) = q then 1 else 0 := by
  rw [mat_braiding]
  have h : (-1 : k) = 1 := by linear_combination -h2
  rw [h, ite_self]

/-- `sVec` is a fusion category over `k`. -/
theorem isFusion : IsFusion k (SuperVec k).1 :=
  VecG.isFusion

/-- `sVec` has exactly two isomorphism classes of simple objects. -/
theorem rank_eq_two : rank (SuperVec k).1 = 2 := by
  have h : rank (SuperVec k).1 = Nat.card (Multiplicative (ZMod 2)) := VecG.rank_eq k _
  rw [h, Nat.card_eq_fintype_card]
  rfl

/-- The odd line is a simple object. -/
theorem simple_oddLine : Simple (oddLine k) :=
  VecG.single_simple _

/-- The odd line is not isomorphic to the unit object, the even line. -/
theorem isEmpty_oddLine_iso_unit : IsEmpty (oddLine k ≅ 𝟙_ (SuperVec k).1) := by
  refine ⟨fun e => ?_⟩
  have h : Nonempty (VecG.single k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))
      (Multiplicative.ofAdd (1 : ZMod 2)) ≅ VecG.single k _ 1) := ⟨e⟩
  exact absurd (congrArg Multiplicative.toAdd (VecG.single_iso_iff.1 h)) (by decide)

/-- The tensor square of the odd line is the unit object. -/
theorem nonempty_oddLine_tensor_oddLine_iso_unit :
    Nonempty (oddLine k ⊗ oddLine k ≅ 𝟙_ (SuperVec k).1) :=
  VecG.nonempty_single_tensor_single_iso (k := k)
    (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 1)

/-- Every simple super vector space is isomorphic to the even line, the unit object, or to the
odd line. -/
theorem nonempty_iso_unit_or_oddLine (X : (SuperVec k).1) [hX : Simple X] :
    Nonempty (X ≅ 𝟙_ (SuperVec k).1) ∨ Nonempty (X ≅ oddLine k) := by
  have hX' : Simple (C := VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))) X := hX
  obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple (k := k)
    (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) X
  have h01 : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide
  have e : Nonempty (VecG.single k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))
      (X.deg i) ≅ X) := ⟨asIso (VecG.incl X i)⟩
  rcases h01 (X.deg i) with h | h
  · rw [h] at e
    exact Or.inl ⟨e.some.symm⟩
  · rw [h] at e
    exact Or.inr ⟨e.some.symm⟩

/-- The braiding of the odd line with itself is `-1`. -/
theorem braiding_oddLine :
    (β_ (oddLine k) (oddLine k)).hom = -𝟙 (oddLine k ⊗ oddLine k) := by
  refine VecG.hom_ext (k := k) (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))
    fun p q => ?_
  obtain ⟨⟨⟩, ⟨⟩⟩ := p
  obtain ⟨⟨⟩, ⟨⟩⟩ := q
  refine (mat_braiding k (oddLine k) (oddLine k) PUnit.unit PUnit.unit _).trans ?_
  rw [if_pos rfl, if_pos ⟨rfl, rfl⟩]
  exact (congrArg Neg.neg (VecG.mat_id_apply_self (k := k)
    (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) _ _)).symm

/-- When `2 ≠ 0` in `k`, the braiding of the odd line with itself is not the identity. -/
theorem braiding_oddLine_ne_id (h2 : (2 : k) ≠ 0) :
    (β_ (oddLine k) (oddLine k)).hom ≠ 𝟙 (oddLine k ⊗ oddLine k) := by
  intro h
  have h1 := mat_braiding k (oddLine k) (oddLine k) PUnit.unit PUnit.unit
    (PUnit.unit, PUnit.unit)
  rw [h, if_pos rfl, if_pos ⟨rfl, rfl⟩] at h1
  have h3 : VecG.mat (𝟙 (oddLine k ⊗ oddLine k)) (PUnit.unit, PUnit.unit)
      (PUnit.unit, PUnit.unit) = 1 :=
    VecG.mat_id_apply_self (k := k) (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))
      _ _
  rw [h3] at h1
  exact h2 (by linear_combination h1)

/-- Every super vector space is transparent: the Müger centre of `sVec` is everything. -/
theorem mugerCenter_eq_top : mugerCenter (SuperVec k).1 = ⊤ :=
  VecG.mugerCenter_sVec k

/-- `sVec` is not non-degenerate: its Müger centre is not trivial. -/
theorem not_hasTrivialMugerCenter : ¬ HasTrivialMugerCenter (SuperVec k).1 :=
  VecG.not_hasTrivialMugerCenter_sVec k

/-- When `2 ≠ 0` in `k`, a super vector space whose braiding with itself is the identity is
the even line or zero: an odd vector anticommutes with itself, and two different basis vectors
are exchanged. -/
theorem nonempty_iso_unit_or_id_eq_zero (h2 : (2 : k) ≠ 0) (X : (SuperVec k).1)
    (hX : (β_ X X).hom = 𝟙 (X ⊗ X)) : Nonempty (X ≅ 𝟙_ (SuperVec k).1) ∨ 𝟙 X = 0 := by
  have hsub : Subsingleton X.ι :=
    VecG.subsingleton_of_braiding_self_eq_id (k := k) (ζ := VecG.sVecCocycle k) X hX
  have hdeg : ∀ i : X.ι, X.deg i = 1 := by
    intro i
    have h1 := VecG.braid_self_eq_one_of_braiding_self_eq_id (k := k)
      (ζ := VecG.sVecCocycle k) X hX i
    rw [VecG.sVecCocycle_braid, VecG.zsign_eq_one_iff k h2] at h1
    have h01 : ∀ a : ZMod 2, a * a = 0 → a = 0 := by decide
    exact congrArg Multiplicative.ofAdd (h01 _ h1)
  by_cases hemp : Nonempty X.ι
  · obtain ⟨i⟩ := hemp
    have hu : Unique X.ι := uniqueOfSubsingleton i
    exact Or.inl ⟨VecG.monoIso (k := k)
      (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) (X := X)
      (Y := VecG.single k _ 1) (Equiv.equivPUnit X.ι) (fun j => (hdeg j).symm) fun _ => 1⟩
  · exact Or.inr (VecG.hom_ext (k := k)
      (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) fun i _ => absurd ⟨i⟩ hemp)

/-- When `2 ≠ 0` in `k`, `sVec` is not braided equivalent to the category of `ℤ/2`-graded
vector spaces with the exchange of the factors without sign as braiding: there the odd line has
trivial braiding with itself. -/
theorem not_isBraidedEquivalent_exchange (h2 : (2 : k) ≠ 0) :
    ¬ IsBraidedEquivalent k
      (VecG k (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ))) (SuperVec k).1 := by
  rintro ⟨F, hF, -, hE⟩
  have hg : (β_ (VecG.single k (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)) (Multiplicative.ofAdd 1))
      (VecG.single k _ (Multiplicative.ofAdd 1))).hom = 𝟙 _ := by
    rw [VecG.braiding_hom_eq, VecG.id_eq_mono]
    exact VecG.mono_congr (fun _ => rfl) fun _ => rfl
  rcases nonempty_iso_unit_or_id_eq_zero k h2 _ (braiding_self_eq_id_of_braided F _ hg) with
    ⟨⟨e⟩⟩ | h0
  · have h : Nonempty (VecG.single k (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)) (Multiplicative.ofAdd 1) ≅
        VecG.single k _ 1) := ⟨F.preimageIso (e ≪≫ Functor.Monoidal.εIso F)⟩
    exact absurd (congrArg Multiplicative.toAdd (VecG.single_iso_iff.1 h)) (by decide)
  · rw [← F.map_id] at h0
    exact VecG.id_single_ne_zero _ (F.map_injective (h0.trans (F.map_zero _ _).symm))

/-- Link with the category `TensorCat.SVec` of complex super vector spaces, the
representations of `ℤ/2` with the Koszul sign: over the complex numbers there is a braided
tensor equivalence from `SuperVec ℂ` to `SVec` that sends the odd line to the fermion. -/
theorem exists_braided_equivalence_sVec :
    ∃ (F : (SuperVec ℂ).1 ⥤ SVec.1) (_ : F.Braided),
      IsTensorFunctor ℂ F ∧ F.IsEquivalence ∧ Nonempty (F.obj (oddLine ℂ) ≅ SVec.fermion) := by
  have h : ∃ (F : VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)) ⥤ SVec.1)
      (_ : F.Braided), IsTensorFunctor ℂ F ∧ F.IsEquivalence ∧
        Nonempty (F.obj (VecG.single ℂ _ (Multiplicative.ofAdd 1)) ≅ SVec.fermion) :=
    ⟨VecG.toSVec _, VecG.toSVecBraidedSVecCocycle, IsTensorFunctor.of_isEquivalence _,
      inferInstance, VecG.nonempty_toSVec_single_iso_fermion⟩
  exact h

/-- Over the complex numbers `SuperVec ℂ` is braided equivalent to `TensorCat.SVec`. -/
theorem isBraidedEquivalent_sVec : IsBraidedEquivalent ℂ (SuperVec ℂ).1 SVec.1 :=
  VecG.isBraidedEquivalent_sVec

end SuperVecSanity

end TensorCat
