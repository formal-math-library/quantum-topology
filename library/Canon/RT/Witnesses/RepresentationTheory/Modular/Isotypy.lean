import Canon.RepresentationTheory.Modular.Isotypy
import Canon.RepresentationTheory.Modular.Isotypy.Sanity
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.FinGroupCharZero


open MonoidAlgebra CategoryTheory

open scoped Classical

namespace RT.Witnesses.RepresentationTheory.Modular.Isotypy

local notation "C₂" => Multiplicative (ZMod 2)
local notation "t₂" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

noncomputable abbrev red : ℤ_[2] →+* ZMod 2 := PadicInt.toZMod


section Two
variable {G : Type*} [Group G] {t : G} (ht : t ≠ 1) (hG : ∀ g : G, g = 1 ∨ g = t)
include ht hG

theorem two_mul_self (g : G) : g * g = 1 := by
  have htt : t * t = 1 := by
    rcases hG (t * t) with h | h
    · exact h
    · exact absurd (mul_eq_left.1 h) ht
  rcases hG g with rfl | rfl
  · exact one_mul 1
  · exact htt

theorem two_mul_comm (a b : G) : a * b = b * a := by
  rcases hG a with rfl | rfl <;> rcases hG b with rfl | rfl <;> simp

theorem two_sum {M : Type*} [AddCommMonoid M] [Fintype G] (F : G → M) :
    ∑ g, F g = F 1 + F t := by
  classical
  have : (Finset.univ : Finset G) = {1, t} := by
    ext g; rcases hG g with rfl | rfl <;> simp
  rw [this, Finset.sum_pair ht.symm]

theorem two_decomp {R : Type*} [CommRing R] (f : R[G]) :
    f = single 1 (f.coeff 1) + single t (f.coeff t) := by
  classical
  ext g
  rcases hG g with rfl | rfl <;> simp [coeff_add, coeff_single, ht, ht.symm]

omit hG in
theorem two_coeff {R : Type*} [CommRing R] (a b : R) :
    (single 1 a + single t b : R[G]).coeff 1 = a ∧
      (single 1 a + single t b : R[G]).coeff t = b := by
  classical
  simp [coeff_add, coeff_single, ht, ht.symm]

theorem two_idem (f : ℤ_[2][G]) (hf : f * f = f) : f = 0 ∨ f = 1 := by
  rw [two_decomp ht hG f] at hf ⊢
  set a := f.coeff 1
  set b := f.coeff t
  have hsq : (single 1 a + single t b : ℤ_[2][G]) * (single 1 a + single t b) =
      single 1 (a * a + b * b) + single t (a * b + b * a) := by
    rw [add_mul, mul_add, mul_add, single_mul_single, single_mul_single, single_mul_single,
      single_mul_single, one_mul, mul_one, one_mul, two_mul_self ht hG, single_add, single_add]
    abel
  rw [hsq] at hf
  have h1 := congrArg (fun x => x.coeff 1) hf
  have h2 := congrArg (fun x => x.coeff t) hf
  simp only [(two_coeff ht _ _).1, (two_coeff ht _ _).2] at h1 h2
  have hb : b = 0 := by
    have h2a : b * (2 * a - 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h2a with h | h
    · exact h
    · exfalso
      have := congrArg red h
      rw [map_sub, map_mul, map_one, map_zero, map_ofNat] at this
      revert this; generalize red a = x; revert x; decide
  rw [hb, mul_zero, add_zero] at h1
  rw [hb, single_zero, add_zero]
  rcases mul_eq_zero.1 (show a * (a - 1) = 0 by linear_combination h1) with h | h
  · left; rw [h, single_zero]
  · right; rw [sub_eq_zero.1 h]; rfl

theorem two_isBlock : IsBlockIdempotent (1 : ℤ_[2][G]) where
  isIdempotentElem := IsIdempotentElem.one
  isMulCentral := Set.mem_center_iff.1 (Set.one_mem_center)
  ne_zero := one_ne_zero
  eq_zero_or_eq f hf _ _ := two_idem ht hG f hf.eq

end Two


section Defect
variable {C : Type*} [CommGroup C] (hb : IsBlockIdempotent (1 : ℤ_[2][C]))

local notation "ρ" => blockRep hb.isMulCentral

open IsotypyModels in
theorem blockRep_val (p : C × C)
    (x : LinearMap.range (LinearMap.mulLeft ℤ_[2] (1 : ℤ_[2][C]))) :
    (ρ p x).1 = of ℤ_[2] C (p.1 * p.2⁻¹) * x.1 := by
  change of ℤ_[2] C p.1 * (x.1 * of ℤ_[2] C p.2⁻¹) = _
  rw [mul_comm x.1, ← mul_assoc, ← map_mul]

open IsotypyModels in
theorem blockRep_eq_of_kappa {p p' : C × C} (h : kappa C p = kappa C p') : ρ p = ρ p' := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [blockRep_val hb, blockRep_val hb]; exact congrArg (fun g => (of ℤ_[2] C g * x.1)) h

open IsotypyModels in
theorem not_isRelativelyProjective {H : Subgroup (C × C)} [Finite C] (hH : H ≤ diag C)
    {d : C × C} (hd : d ∈ diag C) (hdH : d ∉ H) (hC : ∀ g : C, g * g = 1) :
    ¬ (ρ).IsRelativelyProjective H := by
  classical
  rintro ⟨φ, -, hφ⟩
  have : Fintype ((C × C) ⧸ H) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at hφ
  set F : (C × C) ⧸ H → _ := fun q => ρ (Quotient.out q) ∘ₗ φ ∘ₗ ρ (Quotient.out q)⁻¹
  have hF : ∀ q, F (q * (d : (C × C) ⧸ H)) = F q := by
    intro q
    have hq : (Quotient.out q * d)⁻¹ * Quotient.out (q * (d : (C × C) ⧸ H)) ∈ H := by
      rw [← QuotientGroup.eq]
      simp
    have hk : kappa C (Quotient.out (q * (d : (C × C) ⧸ H))) = kappa C (Quotient.out q) := by
      have := kappa_eq_one (hH hq)
      rw [map_mul, map_inv, map_mul, kappa_eq_one hd, mul_one, inv_mul_eq_one] at this
      exact this.symm
    simp only [F]
    rw [blockRep_eq_of_kappa hb hk, blockRep_eq_of_kappa hb
      (p := (Quotient.out (q * (d : (C × C) ⧸ H)))⁻¹) (p' := (Quotient.out q)⁻¹)
      (by rw [map_inv, map_inv, hk])]
  have hdd : (d : (C × C) ⧸ H) * d = 1 := by
    rw [← QuotientGroup.mk_mul]
    rw [mem_diag] at hd
    have : d * d = 1 := Prod.ext (hC _) (hC _)
    rw [this]; rfl
  let ψ : LinearMap.range (LinearMap.mulLeft ℤ_[2] (1 : ℤ_[2][C])) →+ ZMod 2 :=
    { toFun x := red (x.1.coeff 1)
      map_zero' := by simp
      map_add' x y := by simp [coeff_add] }
  set x₀ : LinearMap.range (LinearMap.mulLeft ℤ_[2] (1 : ℤ_[2][C])) := ⟨1, 1, one_mul _⟩
  have hsum : ∑ q, ψ (F q x₀) = 0 := by
    refine Finset.sum_involution (fun q _ => q * d) (fun q _ => ?_) (fun q _ _ => ?_)
      (fun q _ => Finset.mem_univ _) (fun q _ => by rw [mul_assoc, hdd, mul_one])
    · rw [hF]; generalize ψ (F q x₀) = a; revert a; decide
    · intro h
      apply hdH
      have : (d : (C × C) ⧸ H) = 1 := by simpa using h
      rwa [QuotientGroup.eq_one_iff] at this
  have h1 : ψ x₀ = 1 := by simp [ψ, x₀, one_def, coeff_single]
  have := congrArg (fun f => ψ (f x₀)) hφ
  simp only [LinearMap.sum_apply, map_sum, LinearMap.id_apply] at this
  rw [h1, hsum] at this
  exact absurd this (by decide)

open IsotypyModels in
noncomputable def coeffOne (C : Type*) [CommGroup C] : Module.End ℤ_[2]
    (LinearMap.range (LinearMap.mulLeft ℤ_[2] (1 : ℤ_[2][C]))) where
  toFun x := ⟨single 1 (x.1.coeff 1), single 1 (x.1.coeff 1), one_mul _⟩
  map_add' x y := Subtype.ext (by simp [single_add])
  map_smul' r x := Subtype.ext (by simp)

open IsotypyModels in
theorem isRelativelyProjective_diag [Fintype C] : (ρ).IsRelativelyProjective (diag C) := by
  classical
  refine ⟨coeffOne C, fun h hh => ?_, ?_⟩
  · rw [blockRep_eq_of_kappa hb (p' := 1) (by rw [kappa_eq_one hh, map_one]), map_one]
    rfl
  set β : (C × C) ⧸ diag C → C := fun q => kappa C (Quotient.out q)
  have hβ : ∀ q, kappa C (β q, 1) = kappa C (Quotient.out q) := fun q => by
    simp [β, kappa_apply]
  have hinj : Function.Injective β := by
    intro q q' h
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    apply mem_diag_of_kappa
    rw [map_mul, map_inv]
    exact inv_mul_eq_one.2 h
  have hsurj : Function.Surjective β := by
    intro g
    refine ⟨((g, 1) : C × C), ?_⟩
    have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' (((g, 1) : C × C) : (C × C) ⧸ diag C))
    have := kappa_eq_one h
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    simp only [β]
    rw [this, kappa_apply]; simp
  have hF : ∀ q : (C × C) ⧸ diag C, ρ (Quotient.out q) ∘ₗ coeffOne C ∘ₗ ρ (Quotient.out q)⁻¹ =
      (fun g : C => ρ (g, 1) ∘ₗ coeffOne C ∘ₗ ρ (g, 1)⁻¹) (β q) := by
    intro q
    simp only
    rw [blockRep_eq_of_kappa hb (hβ q).symm, blockRep_eq_of_kappa hb (p := (Quotient.out q)⁻¹)
      (p' := (β q, 1)⁻¹) (by rw [map_inv, map_inv, hβ])]
  simp only [hF]
  have key := finsum_comp_equiv (Equiv.ofBijective β ⟨hinj, hsurj⟩) (f := fun g : C =>
    ρ (g, 1) ∘ₗ coeffOne C ∘ₗ ρ (g, 1)⁻¹)
  refine Eq.trans key ?_
  rw [finsum_eq_sum_of_fintype]
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [LinearMap.sum_apply, Submodule.coe_sum]
  have hx : ∀ g : C, ((ρ (g, 1) ∘ₗ coeffOne C ∘ₗ ρ (g, 1)⁻¹) x).1 = single g (x.1.coeff g) := by
    intro g
    rw [LinearMap.comp_apply, blockRep_val hb]
    change of ℤ_[2] C _ * single 1 ((ρ (g, 1)⁻¹ x).1.coeff 1) = _
    rw [blockRep_val hb]
    simp [of_apply, single_mul_single]
  simp only [hx, LinearMap.id_apply]
  conv_rhs => rw [← sum_coeff_single x.1]
  rw [Finsupp.sum_fintype _ _ (fun _ => single_zero _)]

open IsotypyModels in
theorem isVertex_diag [Fintype C] (hC : ∀ g : C, g * g = 1) : (ρ).IsVertex (diag C) := by
  refine ⟨isRelativelyProjective_diag hb, fun H hH hrp => ?_⟩
  by_contra hne
  obtain ⟨d, hd, hdH⟩ := SetLike.not_le_iff_exists.1 fun h => hne (le_antisymm hH h)
  exact not_isRelativelyProjective hb hH hd hdH hC hrp

end Defect


section Pairs
variable {C : Type*} [CommGroup C] {t : C} (ht : t ≠ 1) (hG : ∀ g : C, g = 1 ∨ g = t)
include ht hG

omit ht hG in
theorem mem_centralizer (S : Subgroup C) (g : C) : g ∈ Subgroup.centralizer (S : Set C) :=
  Subgroup.mem_centralizer_iff.2 fun h _ => mul_comm h g

omit ht in
theorem sub_two (K : Subgroup C) (htK : t ∈ K) : ∀ g : K, g = 1 ∨ g = ⟨t, htK⟩ :=
  fun g => (hG g.1).imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)

omit hG in
theorem sub_ne (K : Subgroup C) (htK : t ∈ K) : (⟨t, htK⟩ : K) ≠ 1 :=
  fun h => ht (congrArg Subtype.val h)

noncomputable def pairC (S : Subgroup C) : BrauerPair red 2 (1 : ℤ_[2][C]) where
  P := S
  block := 1
  isPGroup := IsPGroup.to_subgroup (fun g => ⟨1, by rw [pow_one, pow_two, two_mul_self ht hG]⟩) S
  isBlockIdempotent := two_isBlock (sub_ne ht _ (mem_centralizer S t))
    (sub_two hG _ (mem_centralizer S t))
  brauer_mul := by simp [IsotypyModels.brauerMap_one_centralizer]
  ne_zero := by simp

theorem pairC_le (S T : Subgroup C) (h : S ≤ T) : pairC ht hG S ≤ pairC ht hG T := by
  refine Relation.ReflTransGen.single ⟨h, inferInstance, fun u _ => ?_, ?_⟩
  · rw [mul_comm (of ℤ_[2] C u), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  · have h1 : mapDomain Subtype.val (1 : ℤ_[2][Subgroup.centralizer (S : Set C)]) =
        (1 : ℤ_[2][C]) := by rw [one_def, one_def, mapDomain_single]; rfl
    change brauerMap T (Subgroup.centralizer (T : Set C)) (mapRingHom C red
      (mapDomain Subtype.val (1 : ℤ_[2][Subgroup.centralizer (S : Set C)]))) *
        mapRingHom _ red (1 : ℤ_[2][Subgroup.centralizer (T : Set C)]) =
      mapRingHom _ red (1 : ℤ_[2][Subgroup.centralizer (T : Set C)])
    rw [h1, map_one, map_one, IsotypyModels.brauerMap_one_centralizer, one_mul]

omit ht hG in
theorem map_conj (S : Subgroup C) (g : C) : S.map (MulAut.conj g).toMonoidHom = S := by
  have : (MulAut.conj g).toMonoidHom = MonoidHom.id C := by
    ext x; simp [MulAut.conj_apply, mul_comm g x]
  rw [this, Subgroup.map_id]

theorem fusionMaps_pairC {D : Type*} [Group D] (j : D →* C) (S T : Subgroup C) :
    (pairC ht hG S).fusionMaps j (pairC ht hG T) =
      {φ | S ≤ T ∧ ∀ u, j u ∈ S → j (φ u) = j u} := by
  ext φ
  constructor
  · rintro ⟨g, hg, hφ⟩
    refine ⟨?_, fun u hu => by rw [hφ u hu, mul_comm g, mul_inv_cancel_right]⟩
    have := BrauerPair.map_le_of_mem_transporter hg
    rwa [map_conj] at this
  · rintro ⟨hST, hφ⟩
    refine ⟨1, ⟨pairC ht hG S, BrauerPair.isConj_one _, pairC_le ht hG S T hST⟩, fun u hu => ?_⟩
    rw [hφ u hu, one_mul, inv_one, mul_one]

noncomputable def hypSelf [Fintype C] : FusionHypotheses red 2 (1 : ℤ_[2][C])
    (1 : ℤ_[2][C]) where
  D := ⊤
  ι := (⊤ : Subgroup C).subtype
  injective := Subtype.val_injective
  isBlockG := two_isBlock ht hG
  isBlockH := two_isBlock ht hG
  isDefectG := isVertex_diag (two_isBlock ht hG) (two_mul_self ht hG)
  isDefectH := by
    rw [Subgroup.range_subtype]; exact isVertex_diag (two_isBlock ht hG) (two_mul_self ht hG)
  pairG P := pairC ht hG (P.map (⊤ : Subgroup C).subtype)
  pairH P := pairC ht hG (P.map (⊤ : Subgroup C).subtype)
  pairG_P _ := rfl
  pairH_P _ := rfl
  pairG_le P := pairC_le ht hG _ _ (Subgroup.map_mono le_top)
  pairH_le P := pairC_le ht hG _ _ (Subgroup.map_mono le_top)
  fusionMaps_eq _ _ := rfl

end Pairs

theorem c2_two : ∀ g : C₂, g = 1 ∨ g = t₂ := by decide

theorem c2_ne : t₂ ≠ 1 := by decide

abbrev tTop : (⊤ : Subgroup C₂) := ⟨t₂, trivial⟩

noncomputable def hypC2 : FusionHypotheses red 2 (1 : ℤ_[2][C₂]) (1 : ℤ_[2][C₂]) :=
  hypSelf c2_ne c2_two

noncomputable def hypN : FusionHypotheses red 2 (1 : ℤ_[2][C₂])
    (1 : ℤ_[2][(⊤ : Subgroup C₂)]) where
  D := ⊤
  ι := MonoidHom.id _
  injective := Function.injective_id
  isBlockG := two_isBlock c2_ne c2_two
  isBlockH := two_isBlock (sub_ne c2_ne ⊤ trivial) (sub_two c2_two ⊤ trivial)
  isDefectG := isVertex_diag (two_isBlock c2_ne c2_two) (two_mul_self c2_ne c2_two)
  isDefectH := by
    rw [MonoidHom.range_eq_top.2 fun x => ⟨x, rfl⟩]
    exact isVertex_diag (two_isBlock (sub_ne c2_ne ⊤ trivial) (sub_two c2_two ⊤ trivial))
      (two_mul_self (sub_ne c2_ne ⊤ trivial) (sub_two c2_two ⊤ trivial))
  pairG P := pairC c2_ne c2_two (P.map (⊤ : Subgroup C₂).subtype)
  pairH P := pairC (sub_ne c2_ne ⊤ trivial) (sub_two c2_two ⊤ trivial)
    (P.map (MonoidHom.id _))
  pairG_P _ := rfl
  pairH_P _ := rfl
  pairG_le P := pairC_le c2_ne c2_two _ _ (Subgroup.map_mono le_top)
  pairH_le P := pairC_le _ _ _ _ (Subgroup.map_mono le_top)
  fusionMaps_eq P Q := by
    rw [fusionMaps_pairC, fusionMaps_pairC]
    have hm : ∀ u : (⊤ : Subgroup C₂), (u : C₂) ∈ P.map (⊤ : Subgroup C₂).subtype ↔ u ∈ P :=
      fun u => Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)
    ext φ
    simp only [Set.mem_ofPred_eq, Subgroup.map_id, MonoidHom.id_apply,
      Subgroup.map_le_map_iff_of_injective (Subgroup.subtype_injective _), Subgroup.coe_subtype,
      Subtype.val_inj, hm]


section Scalar
variable {K : Type*} [Field K] {M : Type*} [Monoid M]

noncomputable def scalarRep (χ : M →* K) : Representation K M K where
  toFun m := χ m • LinearMap.id
  map_one' := by rw [map_one, one_smul]; rfl
  map_mul' a b := by ext; simp [mul_comm]

noncomputable abbrev scalarFD (χ : M →* K) : FDRep K M := FDRep.of (scalarRep χ)

theorem scalarFD_char (χ : M →* K) (m : M) : (scalarFD χ).character m = χ m := by
  simp [FDRep.character, scalarRep, FDRep.of_ρ']

theorem scalarFD_finrank (χ : M →* K) : Module.finrank K (scalarFD χ) = 1 :=
  Module.finrank_self K

theorem simple_of_finrank_one {G : Type*} [Group G] (V : FDRep K G)
    (hV : Module.finrank K V = 1) : Simple V where
  mono_isIso_iff_nonzero {W} f _ := by
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨fun hf h0 => ?_, fun hf => ?_⟩
    · rw [h0, Limits.isIsoZero_iff_source_target_isZero] at hf
      have h1 : 𝟙 V = 0 := hf.2.eq_of_src _ _
      apply hv
      have := congrArg (fun g : V ⟶ V => g.hom.hom.hom v) h1
      simpa using this
    · have hne : ∃ x, f.hom.hom.hom x ≠ 0 := by
        by_contra h
        push Not at h
        exact hf (Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun x => by simpa using h x)))
      obtain ⟨x, hx⟩ := hne
      have : Epi f := by
        refine Preadditive.epi_of_cancel_zero _ (fun g hg => ?_)
        refine Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext fun w => ?_))
        obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hx).1 hV w
        have := congrArg (fun h : W ⟶ _ => h.hom.hom.hom x) hg
        simp at this
        simp [this]
      exact isIso_of_mono_of_epi f

end Scalar


section Comp
variable {K : Type*} [Field K]

theorem scalar_mem {M : Type*} [Group M] [Fintype M] (χ : M →* K) (f : K[M]) (hf : f = 1) :
    (χ : M → K) ∈ blockCharacters f :=
  AddSubgroup.subset_closure ⟨scalarFD χ, by rw [hf, map_one], funext fun m =>
    (scalarFD_char χ m).symm⟩

theorem mem_comp {M N : Type*} [Group M] [Group N] [Fintype M] [Fintype N] (τ : M ≃* N)
    (e : K[N]) {f : K[M]} (he : e = 1) {β : M → K} (hβ : β ∈ blockCharacters f) :
    β ∘ τ.symm ∈ blockCharacters e := by
  let Φ : (M → K) →+ (N → K) :=
    { toFun β := β ∘ τ.symm, map_zero' := rfl, map_add' _ _ := rfl }
  suffices blockCharacters f ≤ (blockCharacters e).comap Φ from this hβ
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨V, -, rfl⟩
  refine AddSubgroup.subset_closure ⟨FDRep.of (V.ρ.comp τ.symm.toMonoidHom),
    by rw [he, map_one], funext fun n => ?_⟩
  simp [Φ, FDRep.character, FDRep.of_ρ']

end Comp


section TwoIso
variable {K : Type*} [Field K] [CharZero K] {G H : Type*} [Group G] [Group H] [Fintype G]
  [Fintype H] {t : G} (ht : t ≠ 1) (hG : ∀ g : G, g = 1 ∨ g = t) (σ : H ≃* G)
include ht hG

noncomputable def sgn : G →* K where
  toFun g := if g = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases hG a with rfl | rfl <;> rcases hG b with rfl | rfl <;> simp [ht, two_mul_self ht hG]

omit [Fintype G] [Fintype H] ht in
theorem hH : ∀ h : H, h = 1 ∨ h = σ.symm t := fun h =>
  (hG (σ h)).imp (fun e => by simpa using congrArg σ.symm e) (fun e => by simp [← e])

omit [Fintype G] [Fintype H] hG in
theorem htH : σ.symm t ≠ 1 := by simpa using ht

noncomputable def sgn2 : G × Hᵐᵒᵖ →* K where
  toFun p := sgn ht hG p.1 * sgn ht hG (σ p.2.unop)
  map_one' := by simp
  map_mul' a b := by simp only [Prod.fst_mul, Prod.snd_mul, MulOpposite.unop_mul, map_mul]; ring

noncomputable def mu (gh : G × H) : K := 1 + sgn ht hG gh.1 * sgn ht hG (σ gh.2)

omit [CharZero K] [Fintype G] [Fintype H] in
theorem sgn_one_t : sgn (K := K) ht hG 1 = 1 ∧ sgn (K := K) ht hG t = -1 := by
  simp [sgn, ht]

omit [CharZero K] [Fintype H] in
theorem card_G : Fintype.card G = 2 := by
  rw [Fintype.card_eq_sum_ones, two_sum ht hG]

omit [CharZero K] in
theorem card_H (τ : H ≃* G) : Fintype.card H = 2 :=
  (Fintype.card_congr τ.toEquiv).trans (card_G ht hG)

omit [CharZero K] [Fintype H] in
theorem card_centralizer (g : G) : Nat.card (Subgroup.centralizer ({g} : Set G)) = 2 := by
  rw [show Subgroup.centralizer ({g} : Set G) = ⊤ from eq_top_iff.2 fun x _ =>
    Subgroup.mem_centralizer_iff.2 fun y hy => by
      rw [Set.mem_singleton_iff.1 hy]; exact two_mul_comm ht hG _ _,
    Subgroup.card_top, Nat.card_eq_fintype_card, card_G ht hG]

omit [Fintype G] [Fintype H] in
theorem mu_div (gh : G × H) : mu (K := K) ht hG σ gh / 2 = 0 ∨ mu (K := K) ht hG σ gh / 2 = 1 := by
  have hs := sgn_one_t (K := K) ht hG
  rcases hG (σ gh.2) with h1 | h1 <;> rcases hG gh.1 with h2 | h2 <;>
    simp [mu, h1, h2, hs.1, hs.2]

omit [CharZero K] [Fintype G] [Fintype H] in
theorem eq_of_mu_ne_zero (gh : G × H) (h : mu (K := K) ht hG σ gh ≠ 0) : gh.1 = σ gh.2 := by
  have hs := sgn_one_t (K := K) ht hG
  rcases hG (σ gh.2) with h1 | h1 <;> rcases hG gh.1 with h2 | h2 <;> rw [h1, h2] <;>
    simp_all [mu]

theorem bimoduleInduction_mu (β : H → K) : bimoduleInduction (mu ht hG σ) β = β ∘ σ.symm := by
  funext g
  have hs := sgn_one_t (K := K) ht hG
  have htt : (σ.symm t)⁻¹ = σ.symm t := by
    rw [inv_eq_iff_mul_eq_one, ← map_mul, two_mul_self ht hG, map_one]
  simp only [bimoduleInduction, LinearMap.coe_mk, AddHom.coe_mk, card_H ht hG σ,
    two_sum (htH ht σ) (hH hG σ), inv_one, htt, mu, map_one, MulEquiv.apply_symm_apply,
    Function.comp_apply]
  rcases hG g with rfl | rfl <;> simp [hs.1, hs.2] <;> field_simp <;> ring

noncomputable def twoIso (O' : Subring K) (ℓ : ℕ) (e : K[G]) (f : K[H]) (he : e = 1)
    (hf : f = 1) : PerfectIsometry O' ℓ e f where
  toFun β := ⟨β.1 ∘ σ.symm, mem_comp σ e he β.2⟩
  invFun γ := ⟨γ.1 ∘ σ, mem_comp σ.symm f hf γ.2⟩
  left_inv β := Subtype.ext (funext fun h => by simp)
  right_inv γ := Subtype.ext (funext fun g => by simp)
  map_add' _ _ := rfl
  inner_map_map α β := by
    simp only [classFunctionInner, AddEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply,
      card_G ht hG, card_H ht hG σ]
    congr 1
    exact Fintype.sum_equiv σ.symm _ _ fun g => by simp
  exists_perfect_character := by
    have hs := sgn_one_t (K := K) ht hG
    refine ⟨mu ht hG σ, ?_, ⟨fun g h => ?_, fun g h => ?_, fun g h hμ => ?_⟩, fun β => ?_⟩
    · have : mu ht hG σ = (fun gh : G × H => (scalarFD (1 : G × Hᵐᵒᵖ →* K)).character
          (gh.1, MulOpposite.op gh.2)) + fun gh => (scalarFD (sgn2 ht hG σ)).character
          (gh.1, MulOpposite.op gh.2) := by
        funext gh; simp [scalarFD_char, mu, sgn2]
      have hf' : mapDomain MulOpposite.op f = 1 := by
        rw [hf, one_def, mapDomain_single, MulOpposite.op_one, ← one_def]
      rw [this]
      refine add_mem (AddSubgroup.subset_closure ⟨_, ?_, ?_, rfl⟩)
        (AddSubgroup.subset_closure ⟨_, ?_, ?_, rfl⟩) <;> simp [he, hf']
    · have h := mu_div (K := K) ht hG σ (g, h)
      rw [card_centralizer ht hG, Nat.cast_ofNat]
      rcases h with h | h <;> rw [h]
      exacts [zero_mem _, one_mem _]
    · have h' := mu_div (K := K) ht hG σ (g, h)
      rw [card_centralizer (htH ht σ) (hH hG σ), Nat.cast_ofNat]
      rcases h' with h' | h' <;> rw [h']
      exacts [zero_mem _, one_mem _]
    · have := eq_of_mu_ne_zero ht hG σ (g, h) hμ
      simp only at this
      rw [this]
      simp [IsPRegular, MulEquiv.orderOf_eq]
    · exact (bimoduleInduction_mu ht hG σ β.1).symm

theorem twoIso_linearExtension (O' : Subring K) (ℓ : ℕ) (e : K[G]) (f : K[H]) (he : e = 1)
    (hf : f = 1) (γ : H → K) :
    (twoIso ht hG σ O' ℓ e f he hf).linearExtension γ = γ ∘ σ.symm := by
  set I := twoIso ht hG σ O' ℓ e f he hf
  set s : H →* K := (sgn ht hG).comp σ.toMonoidHom
  have hs := sgn_one_t (K := K) ht hG
  have h1 := I.linearExtension_apply ⟨_, scalar_mem (1 : H →* K) f hf⟩
  have h2 := I.linearExtension_apply ⟨_, scalar_mem s f hf⟩
  have hγ : γ = ((γ 1 + γ (σ.symm t)) / 2) • ⇑(1 : H →* K) +
      ((γ 1 - γ (σ.symm t)) / 2) • ⇑s := by
    funext h
    rcases hH hG σ h with rfl | rfl <;> simp [s, hs.1, hs.2] <;> field_simp <;> ring
  rw [hγ, map_add, map_smul, map_smul]
  erw [h1, h2]
  rfl

end TwoIso


section Height
variable {K : Type*} [Field K] {M : Type*} [Group M] [Fintype M] {t : M} (ht : t ≠ 1)
  (hG : ∀ g : M, g = 1 ∨ g = t)
include ht hG

omit [Fintype M] in
theorem regular_eq_one (c : M) (hc : IsPRegular 2 c) : c = 1 := by
  rcases hG c with h | h
  · exact h
  · exfalso
    have : orderOf t = 2 := orderOf_eq_prime (by rw [pow_two, two_mul_self ht hG]) ht
    rw [IsPRegular, h, this] at hc
    exact absurd hc (by decide)

theorem height_trivial (e : K[M]) (he : e = 1) : (scalarFD (1 : M →* K)).height 2 e = 0 := by
  have hc : Fintype.card M = 2 := by rw [Fintype.card_eq_sum_ones, two_sum ht hG]
  have hd : MonoidAlgebra.blockDefect 2 e = 1 := by
    refine IsGreatest.csSup_eq ⟨⟨scalarFD 1, simple_of_finrank_one _ (scalarFD_finrank _),
      by rw [he, map_one], by simp [hc]⟩, ?_⟩
    rintro n ⟨W, -, -, rfl⟩
    rw [hc, padicValNat_self]
    omega
  simp [FDRep.height, hd, hc]

end Height


theorem mem_cent {C : Type*} [CommGroup C] (A : Set C) (g : C) : g ∈ Subgroup.centralizer A :=
  Subgroup.mem_centralizer_iff.2 fun h _ => mul_comm h g

def centEquiv (A : Set (⊤ : Subgroup C₂)) (B : Set C₂) :
    Subgroup.centralizer A ≃* Subgroup.centralizer B where
  toFun x := ⟨x.1.1, mem_cent _ _⟩
  invFun y := ⟨⟨y.1, trivial⟩, mem_cent _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem centTwo (B : Set C₂) :
    ∀ g : Subgroup.centralizer B, g = 1 ∨ g = ⟨t₂, mem_cent B t₂⟩ :=
  fun g => (c2_two g.1).imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)

theorem centNe (B : Set C₂) : (⟨t₂, mem_cent B t₂⟩ : Subgroup.centralizer B) ≠ 1 :=
  fun h => c2_ne (congrArg Subtype.val h)

noncomputable def lsIdC2 : hypC2.LocalSystem ℚ_[2] LinearMap.id where
  map _ _ := LinearMap.id
  comm _ _ _ _ _ _ := rfl

noncomputable def riC2 : hypC2.RecursiveIsotypy ℚ_[2] where
  iso P := twoIso (centNe _) (centTwo _) (MulEquiv.refl _) _ 2 _ _ (map_one _) (map_one _)
  comm P x _ β _ := by
    erw [twoIso_linearExtension, twoIso_linearExtension]
    rfl

theorem dmap_one {G : Type*} [Group G] (ℓ : ℕ) (x : G) {P : Subgroup G}
    (ε : ℤ_[2][Subgroup.centralizer (P : Set G)]) (hε : ε = 1) (α : G → ℚ_[2]) (c) :
    decompositionMap ℓ ℚ_[2] x ε α c = if IsPRegular ℓ c then α (x * c) else 0 := by
  subst hε
  simp [decompositionMap, one_def, Finsupp.sum_single_index]

theorem sourceOne (P : Subgroup C₂) :
    IsSourceIdempotent red (1 : ℤ_[2][C₂]) P (mapRingHom _ red 1) 1 where
  mul_block := one_mul _
  fixed _ _ := by rw [mul_one, one_mul]
  isIdempotentElem := IsIdempotentElem.one
  ne_zero := one_ne_zero
  primitive j _ _ hj _ _ := two_idem c2_ne c2_two j hj.eq
  brauer_ne_zero := by rw [map_one, IsotypyModels.brauerMap_one_centralizer]; exact one_ne_zero
  brauer_mul := by rw [map_one, map_one, mul_one]

noncomputable def sgnZ : C₂ →* ℤ_[2] where
  toFun g := if g = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases c2_two a with rfl | rfl <;> rcases c2_two b with rfl | rfl <;>
      simp [c2_ne, two_mul_self c2_ne c2_two]

theorem sgnZ_mul_self (g : C₂) : sgnZ g * sgnZ g = 1 := by
  rcases c2_two g with rfl | rfl <;> simp [sgnZ, c2_ne]

noncomputable def fceSgnC2 : FusionHypotheses.FusionCompatibleEquivalence hypC2 :=
  have hb := two_isBlock c2_ne c2_two
  have hν := sgnZ_mul_self
  { equiv := IsotypyModels.twistEquiv hb sgnZ hν
    M := ModuleCat.of ℤ_[2] (LinearMap.range (LinearMap.mulLeft ℤ_[2] (1 : ℤ_[2][C₂])))
    ρ := IsotypyModels.twistBlockRep hb sgnZ
    V := ModuleCat.of ℤ_[2] ℤ_[2]
    τ := IsotypyModels.lineRep (sgnZ.comp
      ((MonoidHom.snd C₂ C₂).comp (hypC2.D.subtype.prod hypC2.ι).range.subtype))
    free := inferInstanceAs (Module.Free ℤ_[2] ℤ_[2])
    finite := inferInstanceAs (Module.Finite ℤ_[2] ℤ_[2])
    isEndopermutation := IsotypyModels.isEndopermutation_lineRep _
    isVertex_source := IsotypyModels.isVertex_lineRep red _
      fun q => Subtype.ext (Prod.ext (two_mul_self c2_ne c2_two _) (two_mul_self c2_ne c2_two _))
    isSource := ⟨by
        change (IsotypyModels.twistBlockRep hb sgnZ).IsVertex (((⊤ : Subgroup C₂).subtype.prod
          (⊤ : Subgroup C₂).subtype).range)
        rw [IsotypyModels.range_prod_subtype]
        exact IsotypyModels.isVertex_twistRep _ (isVertex_diag hb (two_mul_self c2_ne c2_two)),
      IsotypyModels.isIndecomposable_lineRep (fun a h => by
        rcases mul_eq_zero.1 (show a * (a - 1) = 0 by linear_combination h) with h | h
        · exact Or.inl h
        · exact Or.inr (sub_eq_zero.1 h)) _,
      IsotypyModels.isDirectSummand_ind hb sgnZ hν _ IsotypyModels.range_prod_subtype⟩
    isIndecomposable := IsotypyModels.isIndecomposable_twistBlockRep hb sgnZ
    left_one := by rw [map_one]
    right_one := IsotypyModels.twistBlockRep_right_one hb sgnZ
    link :=
      { toFun x := ⟨IsotypyModels.twistAlg sgnZ (x : hb.isIdempotentElem.Corner).1, _, one_mul _⟩
        invFun m := ⟨IsotypyModels.twistAlg sgnZ m.1,
          (Subsemigroup.mem_corner_iff hb.isIdempotentElem).2 ⟨one_mul _, mul_one _⟩⟩
        left_inv x := Subtype.ext (IsotypyModels.twistAlg_twistAlg sgnZ hν _)
        right_inv m := Subtype.ext (IsotypyModels.twistAlg_twistAlg sgnZ hν _)
        map_add' x y := Subtype.ext (map_add _ _ _) }
    link_left c x := Subtype.ext <| by
      rw [IsotypyModels.twistBlockRep_inl, IsotypyModels.blockRep_inl_apply hb]
      change IsotypyModels.twistAlg sgnZ (IsotypyModels.twistAlg sgnZ c.1 *
          (x : hb.isIdempotentElem.Corner).1) =
        c.1 * IsotypyModels.twistAlg sgnZ (x : hb.isIdempotentElem.Corner).1
      rw [map_mul, IsotypyModels.twistAlg_twistAlg sgnZ hν]
    link_right c x := Subtype.ext <| by
      rw [IsotypyModels.twistBlockRep_right_apply hb sgnZ hν]
      change IsotypyModels.twistAlg sgnZ ((x : hb.isIdempotentElem.Corner).1 * c.1) =
        IsotypyModels.twistAlg sgnZ (x : hb.isIdempotentElem.Corner).1 *
          IsotypyModels.twistAlg sgnZ c.1
      exact map_mul _ _ _ }

noncomputable def isotypyIdC2 : hypC2.Isotypy ℚ_[2] where
  toPerfectIsometry := twoIso c2_ne c2_two (MulEquiv.refl _) _ 2 _ _ (map_one _) (map_one _)
  localIso P _ := twoIso (centNe _) (centTwo _) (MulEquiv.refl _) _ 2 _ _ (map_one _) (map_one _)
  comm P _ u _ β _ := by
    erw [twoIso_linearExtension, twoIso_linearExtension]
    rfl
  localIso_bot _ β _ := by
    erw [twoIso_linearExtension, twoIso_linearExtension]
    rfl

theorem isotypyIdC2_linearExtension (β : C₂ → ℚ_[2]) :
    isotypyIdC2.toPerfectIsometry.linearExtension β = β :=
  twoIso_linearExtension c2_ne c2_two (MulEquiv.refl _) _ 2 _ _ (map_one _) (map_one _) β

theorem sameType_C2 : SameType red 2 ℚ_[2] (1 : ℤ_[2][C₂]) (1 : ℤ_[2][C₂]) :=
  ⟨hypC2, ⟨isotypyIdC2⟩⟩

noncomputable def isotypyC2 : hypN.Isotypy ℚ_[2] where
  toPerfectIsometry := twoIso c2_ne c2_two Subgroup.topEquiv _ 2 _ _ (map_one _) (map_one _)
  localIso P _ := twoIso (centNe _) (centTwo _) (centEquiv _ _) _ 2 _ _ (map_one _) (map_one _)
  comm P _ u _ β _ := by
    erw [twoIso_linearExtension, twoIso_linearExtension]
    funext c
    rw [Function.comp_apply, dmap_one _ _ (hypN.pairG P).block rfl,
      dmap_one _ _ (hypN.pairH P).block rfl, IsPRegular, IsPRegular, MulEquiv.orderOf_eq]
    rfl
  localIso_bot _ β _ := by
    erw [twoIso_linearExtension, twoIso_linearExtension]
    rfl

noncomputable def nilpotentBlockC2 : NilpotentBlockIsometry red 2 ℚ_[2] hypN where
  toIsotypy := isotypyC2
  isNilpotentBlock := isNilpotentBlock_of_isPGroup
    (fun g => ⟨1, by rw [pow_one, pow_two, two_mul_self c2_ne c2_two]⟩) (two_isBlock c2_ne c2_two)
  χ := scalarFD 1
  simple := simple_of_finrank_one _ (scalarFD_finrank _)
  mem_block := by rw [map_one, map_one]
  isRational g := by rw [scalarFD_char]; exact one_mem _
  height_eq_zero := height_trivial c2_ne c2_two _ (map_one _)
  map_one η hη := by
    funext g
    change η.1 (Subgroup.topEquiv.symm g) = _
    rw [hη, scalarFD_char]; rfl
  decomposition u η := by
    funext c
    rw [Pi.smul_apply, dmap_one _ _ (hypN.pairG _).block rfl,
      dmap_one _ _ (hypN.pairG _).block rfl]
    split_ifs with hc
    · rw [regular_eq_one (centNe _) (centTwo _) c hc, scalarFD_char]
      change η.1 (Subgroup.topEquiv.symm _) = η.1 u • (1 : ℚ_[2])
      rw [smul_eq_mul, mul_one]
      refine congrArg η.1 (Subtype.ext ?_)
      exact mul_one (u : C₂)
    · rw [smul_zero]
  localOne P hP := ⟨1, scalarFD 1, simple_of_finrank_one _ (scalarFD_finrank _),
    height_trivial (centNe _) (centTwo _) _ (map_one _),
      (congrArg (Representation.asAlgebraHom _)
        (map_one (mapRingHom _ (algebraMap ℤ_[2] ℚ_[2])))).trans (map_one _),
      fun c => by rw [scalarFD_char]; exact one_mem _, fun η hη => by
      funext c
      change η.1 ((centEquiv _ _).symm c) = _
      rw [hη, Pi.smul_apply, scalarFD_char]
      simp, fun u _ η => by
      funext c
      rw [Pi.smul_apply, dmap_one _ _ (hypN.pairG _).block rfl,
        dmap_one _ _ (hypN.pairG _).block rfl]
      split_ifs with hc
      · rw [regular_eq_one (centNe _) (centTwo _) c hc, smul_eq_mul]
        have h1 : ∀ {A : Set C₂} (F : Subgroup.centralizer A → ℚ_[2]) (g : C₂),
            Function.extend Subtype.val F 0 g = F ⟨g, mem_cent _ _⟩ :=
          fun F g => Subtype.val_injective.extend_apply F 0 ⟨g, mem_cent _ _⟩
        have h2 : ∀ {A : Set (⊤ : Subgroup C₂)} (F : Subgroup.centralizer A → ℚ_[2])
            (g : (⊤ : Subgroup C₂)), Function.extend Subtype.val F 0 g = F ⟨g, mem_cent _ _⟩ :=
          fun F g => Subtype.val_injective.extend_apply F 0 ⟨g, mem_cent _ _⟩
        rw [h1, h1, h2, scalarFD_char]
        change η.1 ((centEquiv _ _).symm _) = _
        simp only [Units.val_one, Int.cast_one, mul_one, MonoidHom.one_apply]
        exact congrArg η.1 (Subtype.ext (Subtype.ext (mul_one _)))
      · rw [smul_zero]⟩


section Twist
variable {K : Type*} [Field K]

noncomputable def twist {M : Type*} [Monoid M] (ε : ℤˣ) (χ : M →* K) (β : M → K) : M → K :=
  fun m => ((ε : ℤ) : K) * (χ m * β m)

theorem eps_mul_self (ε : ℤˣ) : ((ε : ℤ) : K) * ((ε : ℤ) : K) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem twist_mem {M : Type*} [Group M] (ε : ℤˣ) (χ : M →* K) (e : K[M]) (he : e = 1)
    {β : M → K} (hβ : β ∈ blockCharacters e) : twist ε χ β ∈ blockCharacters e := by
  let Φ : (M → K) →+ (M → K) :=
    { toFun β := ⇑χ * β, map_zero' := mul_zero _, map_add' := mul_add _ }
  have hΦ : blockCharacters e ≤ (blockCharacters e).comap Φ := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨V, -, rfl⟩
    refine AddSubgroup.subset_closure ⟨FDRep.of (IsotypyModels.twistRep χ V.ρ),
      by rw [he, map_one], funext fun m => ?_⟩
    simp [Φ, FDRep.character, FDRep.of_ρ', IsotypyModels.twistRep]
  have : twist ε χ β = (ε : ℤ) • Φ β := by
    funext m; simp [twist, Φ, zsmul_eq_mul]
  rw [this]
  exact zsmul_mem (show Φ β ∈ blockCharacters e from hΦ hβ) _

end Twist


section TwoIsoTw
variable {K : Type*} [Field K] [CharZero K] {G H : Type*} [Group G] [Group H] [Fintype G]
  [Fintype H] {t : G} (ht : t ≠ 1) (hG : ∀ g : G, g = 1 ∨ g = t) (σ : H ≃* G) (ε : ℤˣ)
  (χ : G →* K)
include ht hG

omit [CharZero K] [Fintype G] [Fintype H] in
theorem char_eq (g : G) : χ g = 1 ∨ χ g = -1 :=
  mul_self_eq_one_iff.1 (by rw [← map_mul, two_mul_self ht hG, map_one])

omit [CharZero K] [Fintype G] [Fintype H] in
theorem char_mem (O' : Subring K) (g : G) : χ g ∈ O' := by
  rcases char_eq ht hG χ g with h | h <;> rw [h]
  exacts [one_mem _, neg_mem (one_mem _)]

omit ht hG [CharZero K] [Fintype G] [Group G] in
theorem bimoduleInduction_mul (c : G → K) (μ : G × H → K) (β : H → K) (g : G) :
    bimoduleInduction (fun gh => c gh.1 * μ gh) β g = c g * bimoduleInduction μ β g := by
  simp only [bimoduleInduction, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by ring

noncomputable def twoIsoTw (O' : Subring K) (ℓ : ℕ) (e : K[G]) (f : K[H]) (he : e = 1)
    (hf : f = 1) : PerfectIsometry O' ℓ e f where
  toFun β := ⟨twist ε χ (β.1 ∘ σ.symm), twist_mem ε χ e he (mem_comp σ e he β.2)⟩
  invFun γ := ⟨twist ε (χ.comp σ.toMonoidHom) (γ.1 ∘ σ),
    twist_mem ε _ f hf (mem_comp σ.symm f hf γ.2)⟩
  left_inv β := Subtype.ext (funext fun h => by
    have h1 := eps_mul_self (K := K) ε
    have h2 : χ (σ h) * χ (σ h) = 1 := by rw [← map_mul, two_mul_self ht hG, map_one]
    simp only [twist, Function.comp_apply, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
    linear_combination (χ (σ h) * χ (σ h) * β.1 h) * h1 + β.1 h * h2)
  right_inv γ := Subtype.ext (funext fun g => by
    have h1 := eps_mul_self (K := K) ε
    have h2 : χ g * χ g = 1 := by rw [← map_mul, two_mul_self ht hG, map_one]
    simp only [twist, Function.comp_apply, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply]
    linear_combination (χ g * χ g * γ.1 g) * h1 + γ.1 g * h2)
  map_add' β γ := Subtype.ext (funext fun g => by
    simp only [twist, Function.comp_apply, AddMemClass.coe_add, Pi.add_apply]; ring)
  inner_map_map α β := by
    simp only [classFunctionInner, AddEquiv.coe_mk, Equiv.coe_fn_mk, card_G ht hG,
      card_H ht hG σ]
    congr 1
    refine Fintype.sum_equiv σ.symm _ _ fun g => ?_
    have h1 := eps_mul_self (K := K) ε
    have h2 : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    simp only [twist, Function.comp_apply, MulEquiv.coe_toEquiv]
    rw [map_inv σ.symm g]
    linear_combination (χ g * χ g⁻¹ * α.1 (σ.symm g) * β.1 (σ.symm g)⁻¹) * h1 +
      α.1 (σ.symm g) * β.1 (σ.symm g)⁻¹ * h2
  exists_perfect_character := by
    have hs := sgn_one_t (K := K) ht hG
    have hc : ∀ g, ((ε : ℤ) : K) * χ g ∈ O' := fun g =>
      mul_mem (intCast_mem _ _) (char_mem ht hG χ O' g)
    refine ⟨fun gh => ((ε : ℤ) : K) * χ gh.1 * mu ht hG σ gh, ?_,
      ⟨fun g h => ?_, fun g h => ?_, fun g h hμ => ?_⟩, fun β => ?_⟩
    · let χ1 : G × Hᵐᵒᵖ →* K := χ.comp (MonoidHom.fst _ _)
      have : (fun gh : G × H => ((ε : ℤ) : K) * χ gh.1 * mu ht hG σ gh) =
          (ε : ℤ) • ((fun gh : G × H => (scalarFD χ1).character (gh.1, MulOpposite.op gh.2)) +
            fun gh => (scalarFD (χ1 * sgn2 ht hG σ)).character (gh.1, MulOpposite.op gh.2)) := by
        funext gh; simp [scalarFD_char, mu, sgn2, χ1, zsmul_eq_mul]; ring
      have hf' : mapDomain MulOpposite.op f = 1 := by
        rw [hf, one_def, mapDomain_single, MulOpposite.op_one, ← one_def]
      rw [this]
      apply zsmul_mem
      refine add_mem (AddSubgroup.subset_closure ⟨_, ?_, ?_, rfl⟩)
        (AddSubgroup.subset_closure ⟨_, ?_, ?_, rfl⟩) <;> simp [he, hf']
    · have h' := mu_div (K := K) ht hG σ (g, h)
      rw [card_centralizer ht hG, Nat.cast_ofNat, mul_div_assoc]
      refine mul_mem (hc g) ?_
      rcases h' with h' | h' <;> rw [h']
      exacts [zero_mem _, one_mem _]
    · have h' := mu_div (K := K) ht hG σ (g, h)
      rw [card_centralizer (htH ht σ) (hH hG σ), Nat.cast_ofNat, mul_div_assoc]
      refine mul_mem (hc g) ?_
      rcases h' with h' | h' <;> rw [h']
      exacts [zero_mem _, one_mem _]
    · have := eq_of_mu_ne_zero ht hG σ (g, h) (right_ne_zero_of_mul hμ)
      simp only at this
      rw [this]
      simp [IsPRegular, MulEquiv.orderOf_eq]
    · funext g
      rw [bimoduleInduction_mul (fun g => ((ε : ℤ) : K) * χ g), bimoduleInduction_mu]
      simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, twist, mul_assoc]

theorem twoIsoTw_linearExtension (O' : Subring K) (ℓ : ℕ) (e : K[G]) (f : K[H]) (he : e = 1)
    (hf : f = 1) (γ : H → K) :
    (twoIsoTw ht hG σ ε χ O' ℓ e f he hf).linearExtension γ = twist ε χ (γ ∘ σ.symm) := by
  set I := twoIsoTw ht hG σ ε χ O' ℓ e f he hf
  set s : H →* K := (sgn ht hG).comp σ.toMonoidHom
  have hs := sgn_one_t (K := K) ht hG
  have h1 := I.linearExtension_apply ⟨_, scalar_mem (1 : H →* K) f hf⟩
  have h2 := I.linearExtension_apply ⟨_, scalar_mem s f hf⟩
  have hγ : γ = ((γ 1 + γ (σ.symm t)) / 2) • ⇑(1 : H →* K) +
      ((γ 1 - γ (σ.symm t)) / 2) • ⇑s := by
    funext h
    rcases hH hG σ h with rfl | rfl <;> simp [s, hs.1, hs.2] <;> field_simp <;> ring
  rw [hγ, map_add, map_smul, map_smul]
  erw [h1, h2]
  funext g
  simp only [I, twoIsoTw, AddEquiv.coe_mk, Equiv.coe_fn_mk, twist, Function.comp_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end TwoIsoTw


local notation "D₂" => (⊤ : Subgroup C₂)

theorem mem_blockClassFunctions_one {K C : Type*} [Field K] [CommGroup C] [Fintype C]
    (α : C → K) : α ∈ blockClassFunctions (1 : K[C]) := by
  simp only [blockClassFunctions, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.coe_proj, Function.eval]
  refine ⟨fun g h => by rw [mul_comm h, mul_inv_cancel_right, sub_self], fun g => ?_⟩
  simp [one_def, coeff_single, Finsupp.single_apply]

noncomputable def epsP {X : Type*} [Group X] (P : Subgroup X) : ℤˣ := if P = ⊥ then 1 else -1

theorem epsP_zpowers {X : Type*} [Group X] (v : X →* C₂) (hv : ∀ x, v x = 1 → x = 1) (u : X) :
    ((epsP (Subgroup.zpowers u) : ℤ) : ℚ_[2]) = sgn c2_ne c2_two (v u) := by
  rcases c2_two (v u) with h | h
  · obtain rfl := hv u h
    simp [epsP, sgn]
  · have hne : Subgroup.zpowers u ≠ ⊥ := by
      rw [Ne, Subgroup.zpowers_eq_bot]
      exact fun e => c2_ne (by rw [← h, e, map_one])
    simp [epsP, sgn, hne, h]

theorem epsP_sup {X : Type*} [Group X] (v : X →* C₂) (hv : ∀ x, v x = 1 → x = 1)
    (P : Subgroup X) (x : X) :
    ((epsP P : ℤ) : ℚ_[2]) * (if P = ⊥ then sgn c2_ne c2_two (v x) else 1) =
      ((epsP (P ⊔ Subgroup.zpowers x) : ℤ) : ℚ_[2]) := by
  by_cases hP : P = ⊥
  · subst hP
    rw [bot_sup_eq, epsP_zpowers v hv, if_pos rfl]
    simp [epsP]
  · have hne : P ⊔ Subgroup.zpowers x ≠ ⊥ := fun e => hP (le_bot_iff.1 (e ▸ le_sup_left))
    simp [epsP, hP, hne]

theorem extend_cent {C : Type*} [CommGroup C] {A : Set C} (F : Subgroup.centralizer A → ℚ_[2])
    (g : C) : Function.extend Subtype.val F 0 g = F ⟨g, mem_cent _ _⟩ :=
  Subtype.val_injective.extend_apply F 0 ⟨g, mem_cent _ _⟩

theorem sgn_cent (B : Set C₂) (c : Subgroup.centralizer B) :
    sgn (K := ℚ_[2]) (centNe B) (centTwo B) c = sgn c2_ne c2_two (c : C₂) := by
  simp only [sgn, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with h1 h2 h2 <;> simp_all

noncomputable def chiP {X : Type*} [Group X] (P : Subgroup X) (B : Set C₂) :
    Subgroup.centralizer B →* ℚ_[2] :=
  if P = ⊥ then sgn (centNe B) (centTwo B) else 1

theorem chiP_apply {X : Type*} [Group X] (P : Subgroup X) (B : Set C₂)
    (c : Subgroup.centralizer B) :
    chiP P B c = if P = ⊥ then sgn c2_ne c2_two (c : C₂) else 1 := by
  unfold chiP
  split_ifs
  exacts [sgn_cent B c, rfl]

theorem dmap_apply_one {C : Type*} [Group C] {P : Subgroup C} (x : C)
    (ε : ℤ_[2][Subgroup.centralizer (P : Set C)]) (hε : ε = 1) (α : C → ℚ_[2]) :
    decompositionMap 2 ℚ_[2] x ε α 1 = α x := by
  rw [dmap_one _ _ ε hε]
  simp [IsPRegular]

theorem dmap_apply_ne {C : Type*} [CommGroup C] {t : C} (ht : t ≠ 1)
    (hG : ∀ g : C, g = 1 ∨ g = t) {P : Subgroup C} (x : C)
    (ε : ℤ_[2][Subgroup.centralizer (P : Set C)]) (hε : ε = 1) (α : C → ℚ_[2])
    {c : Subgroup.centralizer (P : Set C)} (hc : c ≠ 1) : decompositionMap 2 ℚ_[2] x ε α c = 0 := by
  rw [dmap_one _ _ ε hε, if_neg fun h => hc (regular_eq_one (t := ⟨t, mem_cent _ t⟩)
    (fun e => ht (congrArg Subtype.val e))
    (fun g => (hG g.1).imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)) c h)]

noncomputable def lsSgnC2 : hypC2.LocalSystem ℚ_[2]
    { toFun β := ⟨⇑(sgn c2_ne c2_two) * β.1, by
        have h := mem_blockClassFunctions_one (K := ℚ_[2]) (⇑(sgn c2_ne c2_two) * β.1)
        rwa [← map_one (mapRingHom C₂ (algebraMap ℤ_[2] ℚ_[2]))] at h⟩
      map_add' β γ := Subtype.ext (mul_add _ _ _)
      map_smul' c β := Subtype.ext (funext fun g => by
        simp only [SetLike.val_smul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring) } where
  map P _ := ((epsP P : ℤ) : ℚ_[2]) • LinearMap.id
  comm P _ u hu β _ := by
    have hε : ((epsP P : ℤ) : ℚ_[2]) = sgn c2_ne c2_two (u : C₂) := by
      subst hu; exact epsP_zpowers hypC2.D.subtype (fun x hx => Subtype.ext hx) u
    funext c
    by_cases hc : c = 1
    · subst hc
      show decompositionMap 2 ℚ_[2] (u : C₂) (hypC2.pairG P).block (⇑(sgn c2_ne c2_two) * β.1) 1 =
        ((epsP P : ℤ) : ℚ_[2]) * decompositionMap 2 ℚ_[2] (hypC2.ι u) (hypC2.pairH P).block β.1 1
      rw [dmap_apply_one _ (hypC2.pairG P).block rfl, dmap_apply_one _ (hypC2.pairH P).block rfl,
        hε]
      rfl
    · have hc' : (c : Subgroup.centralizer ((hypC2.pairH P).P : Set C₂)) ≠ 1 := hc
      exact (dmap_apply_ne c2_ne c2_two _ (hypC2.pairG P).block rfl _ hc).trans
        ((mul_zero _).symm.trans
          (congrArg _ (dmap_apply_ne c2_ne c2_two _ (hypC2.pairH P).block rfl _ hc').symm))

noncomputable def isotypySgnC2 : hypN.Isotypy ℚ_[2] where
  toPerfectIsometry := twoIsoTw c2_ne c2_two Subgroup.topEquiv 1 (sgn c2_ne c2_two) _ 2 _ _
    (map_one _) (map_one _)
  localIso P _ := twoIsoTw (centNe _) (centTwo _) (centEquiv _ _) (epsP P) (chiP P _) _ 2 _ _
    (map_one _) (map_one _)
  comm P _ u hu β _ := by
    have hε : ((epsP P : ℤ) : ℚ_[2]) = sgn c2_ne c2_two (u : C₂) := by
      subst hu; exact epsP_zpowers hypN.D.subtype (fun x hx => Subtype.ext hx) u
    erw [twoIsoTw_linearExtension, twoIsoTw_linearExtension]
    funext c
    by_cases hc : c = 1
    · subst hc
      show decompositionMap 2 ℚ_[2] (u : C₂) (hypN.pairG P).block
          (twist 1 (sgn c2_ne c2_two) (β ∘ Subgroup.topEquiv.symm)) 1 =
        ((epsP P : ℤ) : ℚ_[2]) * (chiP P _ 1 *
          decompositionMap 2 ℚ_[2] (hypN.ι u) (hypN.pairH P).block β 1)
      rw [dmap_apply_one _ (hypN.pairG P).block rfl, dmap_apply_one _ (hypN.pairH P).block rfl, hε,
        MonoidHom.map_one]
      simp only [twist, Function.comp_apply, Units.val_one, Int.cast_one, one_mul]
      rfl
    · have hc' : (centEquiv ((hypN.pairH P).P : Set D₂) ((hypN.pairG P).P : Set C₂)).symm c ≠ 1 :=
        fun h => hc ((centEquiv _ _).symm.injective (h.trans (MulEquiv.map_one _).symm))
      simp only [twist, Function.comp_apply]
      rw [dmap_apply_ne c2_ne c2_two _ (hypN.pairG P).block rfl _ hc,
        dmap_apply_ne (sub_ne c2_ne ⊤ trivial) (sub_two c2_two ⊤ trivial) _ (hypN.pairH P).block
          rfl _ hc',
        mul_zero, mul_zero]
  localIso_bot _ β _ := by
    erw [twoIsoTw_linearExtension, twoIsoTw_linearExtension]
    funext c
    simp only [twist, Function.comp_apply, chiP_apply, epsP]
    rfl

noncomputable def riSgnC2 : hypC2.RecursiveIsotypy ℚ_[2] where
  iso P := twoIsoTw (centNe _) (centTwo _) (MulEquiv.refl _) (epsP P) (chiP P _) _ 2 _ _
    (map_one _) (map_one _)
  comm P x _ β _ := by
    have hε : ((epsP P : ℤ) : ℚ_[2]) * (if P = ⊥ then sgn c2_ne c2_two (x : C₂) else 1) =
        ((epsP (P ⊔ Subgroup.zpowers x) : ℤ) : ℚ_[2]) :=
      epsP_sup hypC2.D.subtype (fun x hx => Subtype.ext hx) P x
    erw [twoIsoTw_linearExtension, twoIsoTw_linearExtension]
    funext c
    by_cases hc : c = 1
    · subst hc
      show decompositionMap 2 ℚ_[2] (x : C₂) (hypC2.pairG (P ⊔ Subgroup.zpowers x)).block
          (Function.extend Subtype.val (twist (epsP P) (chiP P _) β) 0) 1 =
        ((epsP (P ⊔ Subgroup.zpowers x) : ℤ) : ℚ_[2]) * (chiP (P ⊔ Subgroup.zpowers x) _ 1 *
          decompositionMap 2 ℚ_[2] (hypC2.ι x) (hypC2.pairH (P ⊔ Subgroup.zpowers x)).block
            (Function.extend Subtype.val β 0) 1)
      rw [dmap_apply_one _ (hypC2.pairG _).block rfl, dmap_apply_one _ (hypC2.pairH _).block rfl,
        MonoidHom.map_one, one_mul, extend_cent, extend_cent]
      simp only [twist, chiP_apply]
      rw [← mul_assoc, hε]
      rfl
    · have hc' : (c : Subgroup.centralizer
          ((hypC2.pairH (P ⊔ Subgroup.zpowers x)).P : Set C₂)) ≠ 1 := hc
      show decompositionMap 2 ℚ_[2] (x : C₂) (hypC2.pairG (P ⊔ Subgroup.zpowers x)).block
          (Function.extend Subtype.val (twist (epsP P) (chiP P _) β) 0) c =
        ((epsP (P ⊔ Subgroup.zpowers x) : ℤ) : ℚ_[2]) * (chiP (P ⊔ Subgroup.zpowers x) _ c *
          decompositionMap 2 ℚ_[2] (hypC2.ι x) (hypC2.pairH (P ⊔ Subgroup.zpowers x)).block
            (Function.extend Subtype.val β 0) c)
      rw [dmap_apply_ne c2_ne c2_two _ (hypC2.pairG _).block rfl _ hc,
        dmap_apply_ne c2_ne c2_two _ (hypC2.pairH _).block rfl _ hc', mul_zero, mul_zero]

theorem height_scalar {K : Type*} [Field K] {M : Type*} [Group M] [Fintype M] {t : M}
    (ht : t ≠ 1) (hG : ∀ g : M, g = 1 ∨ g = t) (χ : M →* K) (e : K[M]) (he : e = 1) :
    (scalarFD χ).height 2 e = 0 := by
  have h := height_trivial ht hG e he
  unfold FDRep.height at h ⊢
  rwa [scalarFD_finrank] at h ⊢

theorem char_mem_closure {M : Type*} [Group M] {t : M} (ht : t ≠ 1)
    (hG : ∀ g : M, g = 1 ∨ g = t) (χ : M →* ℚ_[2]) (g : M) :
    χ g ∈ Subfield.closure {ζ : ℚ_[2] | ∃ n : ℕ, 0 < n ∧ n.Coprime 2 ∧ ζ ^ n = 1} := by
  rcases char_eq ht hG χ g with h | h <;> rw [h]
  exacts [one_mem _, neg_mem (one_mem _)]

theorem isotypySgnC2_localIso (P : Subgroup hypN.D) (hP : IsCyclic P)
    (η : blockCharacters (mapRingHom _ (algebraMap ℤ_[2] ℚ_[2]) (hypN.pairH P).block)) :
    ((isotypySgnC2.localIso P hP).toAddEquiv η).1 =
      twist (epsP P) (chiP P _) (η.1 ∘ (centEquiv _ _).symm) :=
  rfl

theorem nilpotentBlockSgnC2_decomposition (P : Subgroup hypN.D) (hP : IsCyclic P) (u : hypN.D)
    (_ : u ∈ Subgroup.centralizer (P : Set hypN.D))
    (η : blockCharacters (mapRingHom _ (algebraMap ℤ_[2] ℚ_[2]) (hypN.pairH P).block)) :
    decompositionMap 2 ℚ_[2] (u : C₂) (hypN.pairG (P ⊔ Subgroup.zpowers u)).block
        (Function.extend Subtype.val ((isotypySgnC2.localIso P hP).toAddEquiv η).1 0) =
      (Function.extend Subtype.val η.1 0 (hypN.ι u) * ((epsP P : ℤ) : ℚ_[2])) •
        decompositionMap 2 ℚ_[2] (u : C₂) (hypN.pairG (P ⊔ Subgroup.zpowers u)).block
          (Function.extend Subtype.val
            (scalarFD (chiP P ((hypN.pairG P).P : Set C₂))).character 0) := by
  funext c
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hc : c = 1
  · subst hc
    rw [dmap_apply_one _ (hypN.pairG _).block rfl, dmap_apply_one _ (hypN.pairG _).block rfl,
      extend_cent, extend_cent, extend_cent, scalarFD_char, isotypySgnC2_localIso]
    have hη : η.1 ((centEquiv ((hypN.pairH P).P : Set D₂) ((hypN.pairG P).P : Set C₂)).symm
        ⟨(u : C₂), mem_cent _ _⟩) = η.1 ⟨hypN.ι u, mem_cent _ _⟩ := rfl
    simp only [twist, Function.comp_apply, hη]
    ring
  · rw [dmap_apply_ne c2_ne c2_two _ (hypN.pairG _).block rfl _ hc,
      dmap_apply_ne c2_ne c2_two _ (hypN.pairG _).block rfl _ hc, mul_zero]

noncomputable def nilpotentBlockSgnC2 : NilpotentBlockIsometry red 2 ℚ_[2] hypN where
  toIsotypy := isotypySgnC2
  isNilpotentBlock := isNilpotentBlock_of_isPGroup
    (fun g => ⟨1, by rw [pow_one, pow_two, two_mul_self c2_ne c2_two]⟩) (two_isBlock c2_ne c2_two)
  χ := scalarFD (sgn c2_ne c2_two)
  simple := simple_of_finrank_one _ (scalarFD_finrank _)
  mem_block := (congrArg (Representation.asAlgebraHom _)
    (map_one (mapRingHom C₂ (algebraMap ℤ_[2] ℚ_[2])))).trans (map_one _)
  isRational g := by rw [scalarFD_char]; exact char_mem_closure c2_ne c2_two _ g
  height_eq_zero := height_scalar c2_ne c2_two _ _ (map_one _)
  map_one η hη := by
    funext g
    change twist 1 (sgn c2_ne c2_two) (η.1 ∘ Subgroup.topEquiv.symm) g = _
    rw [scalarFD_char]
    simp [twist, hη]
  decomposition u η := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hc : c = 1
    · subst hc
      rw [dmap_apply_one _ (hypN.pairG _).block rfl, dmap_apply_one _ (hypN.pairG _).block rfl,
        scalarFD_char]
      change ((1 : ℤˣ) : ℤ) * (sgn c2_ne c2_two (u : C₂) * η.1 (Subgroup.topEquiv.symm u)) = _
      rw [Units.val_one, Int.cast_one, one_mul, mul_comm]
      rfl
    · rw [dmap_apply_ne c2_ne c2_two _ (hypN.pairG _).block rfl _ hc,
        dmap_apply_ne c2_ne c2_two _ (hypN.pairG _).block rfl _ hc, mul_zero]
  localOne P hP := ⟨epsP P, scalarFD (chiP P ((hypN.pairG P).P : Set C₂)),
    simple_of_finrank_one _ (scalarFD_finrank _),
    height_scalar (centNe _) (centTwo _) _ _ (map_one _),
    (congrArg (Representation.asAlgebraHom _)
      (map_one (mapRingHom _ (algebraMap ℤ_[2] ℚ_[2])))).trans (map_one _),
    fun c => by rw [scalarFD_char]; exact char_mem_closure (centNe _) (centTwo _) _ c,
    fun η hη => by
      funext c
      rw [isotypySgnC2_localIso, Pi.smul_apply, scalarFD_char]
      simp [twist, hη, zsmul_eq_mul],
    fun u hu η => nilpotentBlockSgnC2_decomposition P hP u hu η⟩


section Trivial
variable {X : Type*} [CommGroup X] [Subsingleton X]

theorem isBlock_one_subsingleton {Y : Type*} [Group Y] [Subsingleton Y] :
    IsBlockIdempotent (1 : ℤ_[2][Y]) where
  isIdempotentElem := IsIdempotentElem.one
  isMulCentral := Set.mem_center_iff.1 Set.one_mem_center
  ne_zero := one_ne_zero
  eq_zero_or_eq f hf _ _ := by
    have hf' : f = single 1 (f.coeff 1) := by
      ext g; rw [Subsingleton.elim g 1]; simp [coeff_single]
    have h := congrArg (fun x => x.coeff 1) hf.eq
    rw [hf', single_mul_single, one_mul] at h
    simp only [coeff_single, Finsupp.single_eq_same] at h
    rcases mul_eq_zero.1 (show f.coeff 1 * (f.coeff 1 - 1) = 0 by linear_combination h) with h | h
    · left; rw [hf', h, single_zero]
    · right; rw [hf', sub_eq_zero.1 h]; rfl

noncomputable def pairT (S : Subgroup X) : BrauerPair red 2 (1 : ℤ_[2][X]) where
  P := S
  block := 1
  isPGroup g := ⟨0, Subsingleton.elim _ _⟩
  isBlockIdempotent := isBlock_one_subsingleton
  brauer_mul := by simp [IsotypyModels.brauerMap_one_centralizer]
  ne_zero := by simp

theorem pairT_le (S T : Subgroup X) (h : S ≤ T) : pairT S ≤ pairT T := by
  refine Relation.ReflTransGen.single ⟨h, inferInstance, fun u _ => ?_, ?_⟩
  · rw [mul_comm (of ℤ_[2] X u), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  · have h1 : mapDomain Subtype.val (1 : ℤ_[2][Subgroup.centralizer (S : Set X)]) =
        (1 : ℤ_[2][X]) := by rw [one_def, one_def, mapDomain_single]; rfl
    change brauerMap T (Subgroup.centralizer (T : Set X)) (mapRingHom X red
      (mapDomain Subtype.val (1 : ℤ_[2][Subgroup.centralizer (S : Set X)]))) *
        mapRingHom _ red (1 : ℤ_[2][Subgroup.centralizer (T : Set X)]) =
      mapRingHom _ red (1 : ℤ_[2][Subgroup.centralizer (T : Set X)])
    rw [h1, map_one, map_one, IsotypyModels.brauerMap_one_centralizer, one_mul]

noncomputable def hypT [Fintype X] : FusionHypotheses red 2 (1 : ℤ_[2][X]) (1 : ℤ_[2][X]) where
  D := ⊤
  ι := (⊤ : Subgroup X).subtype
  injective := Subtype.val_injective
  isBlockG := isBlock_one_subsingleton
  isBlockH := isBlock_one_subsingleton
  isDefectG := isVertex_diag isBlock_one_subsingleton fun _ => Subsingleton.elim _ _
  isDefectH := by
    rw [Subgroup.range_subtype]
    exact isVertex_diag isBlock_one_subsingleton fun _ => Subsingleton.elim _ _
  pairG P := pairT (P.map (⊤ : Subgroup X).subtype)
  pairH P := pairT (P.map (⊤ : Subgroup X).subtype)
  pairG_P _ := rfl
  pairH_P _ := rfl
  pairG_le P := pairT_le _ _ (Subgroup.map_mono le_top)
  pairH_le P := pairT_le _ _ (Subgroup.map_mono le_top)
  fusionMaps_eq _ _ := rfl

noncomputable def isotypyT [Fintype X] : (hypT (X := X)).Isotypy ℚ_[2] where
  toPerfectIsometry := IsotypyModels.idPerfectIsometry _ _ _ (map_one _)
  localIso _ _ := IsotypyModels.idPerfectIsometry _ _ _ (map_one _)
  comm P _ u _ β _ := by
    rw [IsotypyModels.idPerfectIsometry_linearExtension]
    exact (IsotypyModels.idPerfectIsometry_linearExtension _ _ _ _ _).symm
  localIso_bot _ β _ := by
    funext c
    exact (congrFun (IsotypyModels.idPerfectIsometry_linearExtension _ _ _ _ _) c).trans
      (congrFun (IsotypyModels.idPerfectIsometry_linearExtension _ _ _ _ β) c.1).symm

end Trivial

theorem sameType_pUnit :
    SameType red 2 ℚ_[2] (1 : ℤ_[2][PUnit.{1}]) (1 : ℤ_[2][PUnit.{1}]) :=
  ⟨hypT, ⟨isotypyT⟩⟩

theorem isotypyT_pUnit_id :
    (hypT (X := PUnit.{1})).D = ⊥ ∧
      ∀ β : PUnit.{1} → ℚ_[2], (isotypyT (X := PUnit.{1})).linearExtension β = β :=
  ⟨Subsingleton.elim _ _, IsotypyModels.idPerfectIsometry_linearExtension _ _ _ (map_one _)⟩

end RT.Witnesses.RepresentationTheory.Modular.Isotypy
