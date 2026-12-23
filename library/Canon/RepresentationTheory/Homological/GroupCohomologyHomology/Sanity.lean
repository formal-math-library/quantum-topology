import Canon.RepresentationTheory.Homological.GroupCohomologyHomology
import Mathlib.Data.ZMod.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

namespace groupCohomologyHomology

open CategoryTheory

section General

universe u

variable {k π : Type u} [CommRing k] [Group π]

/-- The cohomology group is `Extⁿ(k, B)` in the category of representations of `π` over `k`,
with `k` the trivial representation; for `k = ℤ` this is `Extⁿ_{ℤ[π]}(ℤ, B)`. -/
theorem nonempty_fst_iso_ext (B : Rep k π) (n : ℕ) :
    Nonempty ((groupCohomologyHomology B n).1 ≅
      ((Ext k (Rep k π) n).obj (Opposite.op (Rep.trivial k π k))).obj B) :=
  ⟨groupCohomologyIsoExt B n⟩

/-- The homology group is `Torₙ(B, k)` over `π`, with `k` the trivial representation; for
`k = ℤ` this is `Torₙ^{ℤ[π]}(ℤ, B)`. -/
theorem nonempty_snd_iso_tor [DecidableEq π] (B : Rep k π) (n : ℕ) :
    Nonempty ((groupCohomologyHomology B n).2 ≅
      ((Rep.Tor k π n).obj B).obj (Rep.trivial k π k)) :=
  ⟨groupHomologyIsoTor B n⟩

/-- `H⁰(π; B)` is the module of invariants of `B`. -/
theorem nonempty_fst_zero_iso_invariants (B : Rep k π) :
    Nonempty ((groupCohomologyHomology B 0).1 ≅ ModuleCat.of k B.ρ.invariants) :=
  ⟨groupCohomology.H0Iso B⟩

/-- `H₀(π; B)` is the module of coinvariants of `B`. -/
theorem nonempty_snd_zero_iso_coinvariants (B : Rep k π) :
    Nonempty ((groupCohomologyHomology B 0).2 ≅ (Rep.coinvariantsFunctor k π).obj B) :=
  ⟨groupHomology.H0Iso B⟩

/-- For a trivial action, `H¹(π; B)` is the group of homomorphisms from `π` to `B`. -/
theorem nonempty_fst_one_iso_of_isTrivial (B : Rep k π) [B.IsTrivial] :
    Nonempty ((groupCohomologyHomology B 1).1 ≅ ModuleCat.of k (Additive π →+ B)) :=
  ⟨groupCohomology.H1IsoOfIsTrivial B⟩

/-- For a trivial action, `H₁(π; B)` is the tensor product of the abelianisation of `π` with
`B`. -/
theorem nonempty_snd_one_addEquiv_of_isTrivial (B : Rep k π) [B.IsTrivial] :
    Nonempty ((groupCohomologyHomology B 1).2 ≃+
      TensorProduct ℤ (Additive (Abelianization π)) B) :=
  ⟨groupHomology.H1AddEquivOfIsTrivial B⟩

/-- The trivial group has no cohomology in positive degrees. -/
theorem isZero_fst_succ_of_subsingleton [Subsingleton π] (B : Rep k π) (n : ℕ) :
    Limits.IsZero (groupCohomologyHomology B (n + 1)).1 :=
  isZero_groupCohomology_succ_of_subsingleton B n

/-- The trivial group has no homology in positive degrees. -/
theorem isZero_snd_succ_of_subsingleton [Subsingleton π] (B : Rep k π) (n : ℕ) :
    Limits.IsZero (groupCohomologyHomology B (n + 1)).2 :=
  isZero_groupHomology_succ_of_subsingleton B n

end General

section Values

/-- For the group of order two acting trivially on `ℤ`, `H¹` vanishes: there is no non-zero
homomorphism from a finite group to `ℤ`. -/
theorem subsingleton_fst_one_zmod_two :
    Subsingleton (groupCohomologyHomology (Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ) 1).1 := by
  obtain ⟨e⟩ := nonempty_fst_one_iso_of_isTrivial (Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ)
  have h : Subsingleton (Additive (Multiplicative (ZMod 2)) →+ ℤ) := by
    have key : ∀ (φ : Additive (Multiplicative (ZMod 2)) →+ ℤ)
        (x : Additive (Multiplicative (ZMod 2))), φ x = 0 := by
      intro φ x
      have hx : x + x = 0 := by
        revert x
        decide
      have h2 : φ x + φ x = 0 := by rw [← map_add, hx, map_zero]
      omega
    exact ⟨fun f g => AddMonoidHom.ext fun x => by rw [key f x, key g x]⟩
  exact e.toLinearEquiv.toEquiv.subsingleton

/-- For the group of order two acting trivially on `ℤ`, `H₁` has two elements. -/
theorem card_snd_one_zmod_two :
    Nat.card (groupCohomologyHomology (Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ) 1).2 = 2 := by
  obtain ⟨e⟩ := nonempty_snd_one_addEquiv_of_isTrivial
    (Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ)
  rw [Nat.card_congr e.toEquiv,
    Nat.card_congr (TensorProduct.rid ℤ (Additive (Abelianization (Multiplicative (ZMod 2))))).toEquiv]
  change Nat.card (Abelianization (Multiplicative (ZMod 2))) = 2
  rw [Nat.card_congr (Abelianization.equivOfComm (H := Multiplicative (ZMod 2))).symm.toEquiv]
  simp

/-- For the trivial group, `H₀` with coefficients `ℤ` is `ℤ`, which is not zero. -/
theorem nontrivial_snd_zero_punit :
    Nontrivial (groupCohomologyHomology (Rep.trivial ℤ PUnit.{1} ℤ) 0).2 := by
  have e := groupHomology.H0IsoOfIsTrivial (Rep.trivial ℤ PUnit.{1} ℤ)
  haveI : Nontrivial (ModuleCat.of ℤ (Rep.trivial ℤ PUnit.{1} ℤ).V) :=
    inferInstanceAs (Nontrivial ℤ)
  exact e.toLinearEquiv.toEquiv.nontrivial

/-- For the trivial group, `H⁰` with coefficients `ℤ` is `ℤ`, which is not zero. -/
theorem nontrivial_fst_zero_punit :
    Nontrivial (groupCohomologyHomology (Rep.trivial ℤ PUnit.{1} ℤ) 0).1 := by
  have e := groupCohomology.H0IsoOfIsTrivial (Rep.trivial ℤ PUnit.{1} ℤ)
  haveI : Nontrivial (ModuleCat.of ℤ (Rep.trivial ℤ PUnit.{1} ℤ).V) :=
    inferInstanceAs (Nontrivial ℤ)
  exact e.toLinearEquiv.toEquiv.nontrivial

end Values

end groupCohomologyHomology
