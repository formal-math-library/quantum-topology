import Canon.RingTheory.HopfAlgebra.RestrictedStructure
import Canon.RingTheory.HopfAlgebra.HopfSubalgebra.Sanity
import Canon.Lemmas.RingTheory.HopfSubalgebraRestrict
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.Hopf.SubalgebraHopf
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for restricted Hopf algebra structures

A restricted structure has the scalars, comultiplication, counit and antipode of the ambient
algebra and is the only one; every Hopf subalgebra has one, in particular the group algebra of a
subgroup, as the proper `ℚ[2ℤ] ⊂ ℚ[ℤ]`, and a twisted structure on `ℚ[ℤ]` is not restricted.
-/

noncomputable section

open TensorProduct Coalgebra

namespace HopfAlgebra.RestrictedStructureSanity

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

section Laws

variable {K : Subalgebra k H} {i : HopfAlgebra k K}

/-- The scalars of a restricted structure are those of the subalgebra. -/
theorem toAlgebra_eq (h : IsRestrictedStructure K i) : i.toAlgebra = K.algebra := by
  obtain ⟨f, hf⟩ := h
  refine Algebra.algebra_ext _ _ fun r => Subtype.ext ?_
  let _ := i.toAlgebra
  let _ := i
  have := (f : K →ₐ[k] H).commutes r
  exact ((hf _).1.symm.trans this)

/-- The counit of a restricted structure is that of `H`. -/
theorem counit_apply (h : IsRestrictedStructure K i) (x : K) :
    i.counit x = counit (R := k) (x : H) := by
  have ha := toAlgebra_eq h
  obtain @⟨@⟨@⟨a, _, _, _, _, _⟩, _⟩, _, _⟩ := i
  change a = K.algebra at ha
  subst ha
  obtain ⟨f, hf⟩ := h
  exact (LinearMap.congr_fun f.toCoalgHom.counit_comp x).symm.trans (congrArg _ (hf x).1)

/-- The antipode of a restricted structure is that of `H`. -/
theorem antipode_apply (h : IsRestrictedStructure K i) (x : K) :
    (i.antipode x : H) = antipode k (x : H) := by
  obtain ⟨f, hf⟩ := h
  exact (hf x).2

/-- A subalgebra has at most one restricted Hopf algebra structure. -/
theorem subsingleton {j : HopfAlgebra k K} (hi : IsRestrictedStructure K i)
    (hj : IsRestrictedStructure K j) : i = j := by
  have hci := counit_apply hi
  have hcj := counit_apply hj
  have hSi := antipode_apply hi
  have hSj := antipode_apply hj
  have hai := toAlgebra_eq hi
  have haj := toAlgebra_eq hj
  obtain @⟨@⟨@⟨ai, @⟨@⟨di, ei⟩, _, _, _⟩, _, _, _, _⟩, Si⟩, _, _⟩ := i
  obtain @⟨@⟨@⟨aj, @⟨@⟨dj, ej⟩, _, _, _⟩, _, _, _, _⟩, Sj⟩, _, _⟩ := j
  change ai = K.algebra at hai
  change aj = K.algebra at haj
  subst hai haj
  obtain ⟨f, hf⟩ := hi
  obtain ⟨g, hg⟩ := hj
  have he : ei = ej := LinearMap.ext fun x => (hci x).trans (hcj x).symm
  have hS : Si = Sj := LinearMap.ext fun x => Subtype.ext ((hSi x).trans (hSj x).symm)
  have hinj : Function.Injective (TensorProduct.map K.val.toLinearMap K.val.toLinearMap) :=
    TensorProduct.map_injective_of_flat_flat _ _
      Subtype.val_injective Subtype.val_injective
  have hd : di = dj := by
    refine LinearMap.ext fun x => hinj ?_
    have hf' : f.toCoalgHom.toLinearMap = K.val.toLinearMap :=
      LinearMap.ext fun y => (hf y).1
    have hg' : g.toCoalgHom.toLinearMap = K.val.toLinearMap :=
      LinearMap.ext fun y => (hg y).1
    have h₁ := LinearMap.congr_fun f.toCoalgHom.map_comp_comul x
    have h₂ := LinearMap.congr_fun g.toCoalgHom.map_comp_comul x
    rw [hf'] at h₁
    rw [hg'] at h₂
    exact h₁.trans h₂.symm
  subst he hS hd
  rfl

end Laws

/-- Every Hopf subalgebra has a restricted structure. -/
theorem exists_of_isHopfSubalgebra {K : Subalgebra k H} (hK : IsHopfSubalgebra K) :
    ∃ i, IsRestrictedStructure K i :=
  hK.exists_hopfAlgebra_bialgHom

/-- The group algebra `ℚ[ℤ]`. -/
abbrev Laurent : Type := MonoidAlgebra ℚ (Multiplicative ℤ)

/-- The whole of `ℚ[ℤ]` carries a restricted structure, in which `S t = t⁻¹ ≠ t`. -/
theorem exists_restricted_laurent :
    ∃ i, IsRestrictedStructure (⊤ : Subalgebra ℚ Laurent) i := by
  refine exists_of_isHopfSubalgebra ⟨fun x _ => ?_, fun _ _ => Algebra.mem_top⟩
  have hv : Function.Surjective (⊤ : Subalgebra ℚ Laurent).val :=
    fun y => ⟨⟨y, Algebra.mem_top⟩, rfl⟩
  exact Algebra.TensorProduct.map_surjective (f := (⊤ : Subalgebra ℚ Laurent).val)
    (g := (⊤ : Subalgebra ℚ Laurent).val) hv hv _

/-- The homomorphism `tⁿ ↦ (-1)ⁿ tⁿ`. -/
def signHom : Multiplicative ℤ →* Laurent where
  toFun n := MonoidAlgebra.single n ((-1 : ℚ) ^ n.toAdd)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' a b := by
    simp [MonoidAlgebra.single_mul_single, zpow_add₀]

/-- The automorphism `t ↦ -t` of `ℚ[ℤ]`. -/
def twist : Laurent ≃ₐ[ℚ] Laurent :=
  AlgEquiv.ofAlgHom (MonoidAlgebra.lift ℚ Laurent (Multiplicative ℤ) signHom)
    (MonoidAlgebra.lift ℚ Laurent (Multiplicative ℤ) signHom)
    (AlgHom.ext fun a => by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp_all
      | single n r => simp [signHom, MonoidAlgebra.smul_single, mul_assoc, ← mul_zpow])
    (AlgHom.ext fun a => by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp_all
      | single n r => simp [signHom, MonoidAlgebra.smul_single, mul_assoc, ← mul_zpow])

/-- The Hopf structure carried over by `t ↦ -t` has `ε t = -1`, so it is not restricted, although
its scalars and antipode are those of `ℚ[ℤ]`. -/
theorem not_isRestrictedStructure_twist :
    ¬ IsRestrictedStructure (⊤ : Subalgebra ℚ Laurent)
      (HopfAlgebra.ofAlgEquiv (twist.trans Subalgebra.topEquiv.symm)) := by
  intro h
  have h1 := counit_apply h
    (Subalgebra.topEquiv.symm (twist (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)))
  have h2 := HopfAlgebra.counit_ofAlgEquiv (twist.trans Subalgebra.topEquiv.symm)
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℚ))
  have h3 := h2.symm.trans h1
  simp [twist, signHom] at h3
  norm_num at h3

/-- The image of the group algebra along a homomorphism of groups, for the inclusion of a subgroup
its group algebra, carries a restricted structure. -/
theorem exists_restricted_range_mapDomain {L G : Type*} [Group L] [Group G] (f : L →* G) :
    ∃ i, IsRestrictedStructure (MonoidAlgebra.mapDomainAlgHom k k f).range i :=
  exists_of_isHopfSubalgebra (HopfSubalgebraSanity.isHopfSubalgebra_range_mapDomain f)

/-- The group algebra `ℚ[2ℤ]` of the even powers of `t` inside `ℚ[ℤ]`. -/
def evenPowers : Subalgebra ℚ Laurent :=
  (MonoidAlgebra.mapDomainAlgHom ℚ ℚ
    (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ)).range

/-- The power `t ^ n`. -/
def tpow (n : ℤ) : Laurent :=
  MonoidAlgebra.single (Multiplicative.ofAdd n) 1

/-- The square of `t` is an even power. -/
theorem tpow_two_mem : tpow 2 ∈ evenPowers :=
  ⟨tpow 1, by simp [tpow, ← ofAdd_nsmul]⟩

/-- `ℚ[2ℤ]` is neither everything nor the scalars: `t` is moved by `t ↦ -t`, which fixes it
pointwise, and `t²` is no scalar. -/
theorem evenPowers_proper : evenPowers ≠ ⊤ ∧ evenPowers ≠ ⊥ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, ha⟩ : tpow 1 ∈ evenPowers := h ▸ Algebra.mem_top
    have hfix : (twist : Laurent →ₐ[ℚ] Laurent).comp (MonoidAlgebra.mapDomainAlgHom ℚ ℚ
        (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ)) =
        MonoidAlgebra.mapDomainAlgHom ℚ ℚ (powMonoidHom 2) :=
      by ext n; simp [twist, signHom, zpow_mul]
    have h1 := AlgHom.congr_fun hfix a
    simp only [AlgHom.coe_comp, Function.comp_apply] at h1
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at ha
    rw [ha] at h1
    simp [twist, signHom, tpow] at h1
    have h2 := congrArg (fun u : Laurent => counit (R := ℚ) u) h1
    norm_num at h2
  · obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (h ▸ tpow_two_mem)
    simp [tpow] at hc
    obtain rfl : c = 1 := by simpa using congrArg (fun u : Laurent => counit (R := ℚ) u) hc
    rw [MonoidAlgebra.single_left_inj one_ne_zero] at hc
    exact absurd (congrArg Multiplicative.toAdd hc) (by simp)

/-- Example. The proper Hopf subalgebra `ℚ[2ℤ]` carries a restricted structure. -/
theorem exists_restricted_evenPowers : ∃ i, IsRestrictedStructure evenPowers i :=
  exists_restricted_range_mapDomain _

/-- In that structure `t²` has counit `1` and antipode `t⁻²`. -/
theorem evenPowers_values {i : HopfAlgebra ℚ evenPowers} (h : IsRestrictedStructure evenPowers i) :
    i.counit (⟨tpow 2, tpow_two_mem⟩ : evenPowers) = 1 ∧
      (i.antipode (⟨tpow 2, tpow_two_mem⟩ : evenPowers) : Laurent) = tpow (-2) := by
  rw [counit_apply h, antipode_apply h]
  simp [tpow]

end HopfAlgebra.RestrictedStructureSanity

end
