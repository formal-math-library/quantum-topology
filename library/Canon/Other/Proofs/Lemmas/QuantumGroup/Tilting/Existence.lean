import Canon.Other.Proofs.Lemmas.QuantumGroup.DualWeylCriterion
import Canon.Other.Proofs.Lemmas.QuantumGroup.LinkageOrbit
import Mathlib.Data.Pi.Interval

/-!
# Existence of indecomposable tilting modules

In finite type, at every parameter, each dominant weight is the highest weight of an indecomposable
tilting module. Starting from the Weyl module, universal extensions by the Weyl modules of the
finitely many smaller dominant weights give a module with a Weyl filtration by which all
extensions of Weyl modules split, hence with a dual Weyl filtration.

## Main statements

* `Canon.LusztigSpecialisation.exists_universalExtension`
* `Canon.LusztigSpecialisation.exists_isHighestWeightTilting`
* `Canon.LusztigSpecialisation.IsTilting.exists_isHighestWeightTilting`
-/

noncomputable section

open Finsupp Module CategoryTheory

namespace Canon.CartanDatum.IsFiniteType

variable {I : Type*} {D : CartanDatum I}

/-- The pairing of a combination of simple roots with `2ρ`. -/
lemma weightPairing_rootHom_twoRho [Fintype I] (h : D.IsFiniteType) (x : I →₀ ℤ) :
    D.weightPairing (D.weightLattice.rootHom x) D.twoRho = ∑ j, x j * (2 * D.d j) := by
  let f : (I → ℤ) →+ ℤ :=
    AddMonoidHom.mk' (fun μ => D.weightPairing μ D.twoRho)
      fun μ ν => weightPairing_add_left μ ν D.twoRho
  show f (D.weightLattice.rootHom x) = _
  conv_lhs => rw [← Finsupp.univ_sum_single x, map_sum, map_sum]
  simp only [f, RootDatum.rootHom_single, AddMonoidHom.mk'_apply, weightPairing_smul,
    h.weightPairing_root_twoRho]

/-- The pairing with `2ρ` grows strictly upwards. -/
lemma weightPairing_twoRho_lt_add_rootHom [Fintype I] (h : D.IsFiniteType) (μ : I → ℤ)
    {x : I →₀ ℤ} (hx : 0 ≤ x) (hx0 : x ≠ 0) :
    D.weightPairing μ D.twoRho <
      D.weightPairing (μ + D.weightLattice.rootHom x) D.twoRho := by
  rw [weightPairing_add_left, h.weightPairing_rootHom_twoRho, lt_add_iff_pos_right]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hx0
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hx j) (by positivity)) ⟨i, Finset.mem_univ _,
    mul_pos (lt_of_le_of_ne (hx i) (Ne.symm hi)) (mul_pos two_pos (by exact_mod_cast D.d_pos i))⟩

/-- Only finitely many dominant weights lie below a given weight. -/
theorem finite_dominant_below (h : D.IsFiniteType) (l : I → ℤ) :
    {n : I → ℕ | ∃ x : I →₀ ℤ, 0 ≤ x ∧
      l = (fun i => (n i : ℤ)) + D.weightLattice.rootHom x}.Finite := by
  cases @nonempty_fintype I h.1
  set B := D.weightPairing l D.twoRho
  classical
  refine Set.Finite.subset ((Set.finite_Icc (0 : I → ℤ) fun _ => B).image fun x i =>
    ((l - D.weightLattice.rootHom (Finsupp.equivFunOnFinite.symm x)) i).toNat) fun n hn => ?_
  obtain ⟨x, hx, e⟩ := hn
  refine ⟨x, ⟨fun i => hx i, fun i => ?_⟩, funext fun i => ?_⟩
  · show x i ≤ B
    have hn0 := weightPairing_twoRho_nonneg (D := D)
      (μ := fun i => (n i : ℤ)) fun i => Int.natCast_nonneg _
    have hsum := h.weightPairing_rootHom_twoRho x
    have hB : B = D.weightPairing (fun i => (n i : ℤ)) D.twoRho + ∑ j, x j * (2 * D.d j) := by
      rw [← hsum, ← weightPairing_add_left, ← e]
    have hd : (1 : ℤ) ≤ D.d i := by exact_mod_cast D.d_pos i
    have hi : x i ≤ x i * (2 * D.d i) := le_mul_of_one_le_right (hx i) (by linarith)
    have := Finset.single_le_sum (f := fun j => x j * (2 * (D.d j : ℤ)))
      (fun j _ => mul_nonneg (hx j) (by positivity)) (Finset.mem_univ i)
    linarith
  · show ((l - D.weightLattice.rootHom (Finsupp.equivFunOnFinite.symm ⇑x)) i).toNat = n i
    rw [Finsupp.equivFunOnFinite_symm_coe, e, add_sub_cancel_right]
    simp

end Canon.CartanDatum.IsFiniteType

namespace Canon.LusztigSpecialisation

open lusztigForm

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}
  (hD : D.IsFiniteType)
include hD

/-- A map from the kernel of a surjection onto a Weyl module extends after an extension of its
target by that Weyl module. -/
lemma exists_pushout {M T : FinDimModule k (LusztigSpecialisation D ζ)} {ν : I → ℕ}
    (hM : IsTypeOne D ζ M) {π : M →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ ν}
    (hπ : Function.Surjective π) (hT : IsTypeOne D ζ T) (hTW : HasWeylFiltration D ζ T)
    (h : LinearMap.ker π →ₗ[LusztigSpecialisation D ζ] T) :
    ∃ (T' : FinDimModule k (LusztigSpecialisation D ζ))
      (ι : T →ₗ[LusztigSpecialisation D ζ] T'),
      Function.Injective ι ∧ IsTypeOne D ζ T' ∧ HasWeylFiltration D ζ T' ∧
        (∀ μ, ∀ y ∈ weightSpace D ζ T' μ, weightSpace D ζ (WeylModule D ζ ν) μ = ⊥ →
          y ∈ LinearMap.range ι) ∧
        ∃ h' : M →ₗ[LusztigSpecialisation D ζ] T', h' ∘ₗ (LinearMap.ker π).subtype = ι ∘ₗ h := by
  cases @nonempty_fintype I hD.1
  let R := LinearMap.range ((-h).prod (LinearMap.ker π).subtype)
  have : FiniteDimensional k ((T × M) ⧸ R) :=
    Module.Finite.of_surjective (R.mkQ.restrictScalars k) R.mkQ_surjective
  let p : ((T × M) ⧸ R) →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ ν :=
    R.liftQ (π ∘ₗ LinearMap.snd _ T M) (by
      rintro _ ⟨x, rfl⟩
      exact x.2)
  have hp : Function.Surjective p := fun y => by
    obtain ⟨x, rfl⟩ := hπ y
    exact ⟨R.mkQ (0, x), rfl⟩
  let ι : T →ₗ[LusztigSpecialisation D ζ] (T × M) ⧸ R := R.mkQ ∘ₗ LinearMap.inl _ T M
  have hι : Function.Injective ι := (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero R).1 hx
    obtain ⟨h1, h2⟩ := Prod.mk.inj (show (-h z, z.1) = (x, (0 : M)) from hz)
    rw [← h1, show z = 0 from Subtype.ext h2, map_zero, neg_zero]
  have hex : Function.Exact ι p := by
    intro y
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨⟨t, x⟩, rfl⟩ := R.mkQ_surjective y
      refine ⟨t + h ⟨x, hy⟩, (Submodule.Quotient.eq R).2 ⟨-⟨x, hy⟩, ?_⟩⟩
      simp
    · rintro ⟨t, rfl⟩
      exact map_zero π
  let T' : FinDimModule k (LusztigSpecialisation D ζ) :=
    FinDimModule.of k (LusztigSpecialisation D ζ) ((T × M) ⧸ R)
  refine ⟨T', ι, hι, (hT.prod hM).of_surjective R.mkQ_surjective,
    HasWeylFiltration.of_exact hι hp hex hTW (hasWeylFiltration_weylModule ν), ?_,
    R.mkQ ∘ₗ LinearMap.inr _ T M, LinearMap.ext fun x => ?_⟩
  · intro μ y hy hb
    have hpy := map_mem_weightSpace (V := (T × M) ⧸ R) p hy
    rw [hb, Submodule.mem_bot] at hpy
    exact (hex y).1 hpy
  · exact (Submodule.Quotient.eq R).2 ⟨x, by simp⟩

/-- An extension of `W(ν)` by a module with a submodule containing its weight vectors above `ν`
has a section modulo that submodule. -/
lemma exists_section_mod {T T' E : Type u} [AddCommGroup T]
    [Module (LusztigSpecialisation D ζ) T] [AddCommGroup T'] [Module k T']
    [Module (LusztigSpecialisation D ζ) T'] [IsScalarTower k (LusztigSpecialisation D ζ) T']
    [AddCommGroup E] [Module k E] [Module (LusztigSpecialisation D ζ) E]
    [IsScalarTower k (LusztigSpecialisation D ζ) E] [FiniteDimensional k E] {ν : I → ℕ}
    {ι : T →ₗ[LusztigSpecialisation D ζ] T'}
    (hwt : ∀ x : I →₀ ℤ, 0 ≤ x → x ≠ 0 →
      ∀ y ∈ weightSpace D ζ T' ((fun i => (ν i : ℤ)) + D.weightLattice.rootHom x),
        y ∈ LinearMap.range ι)
    (hE : IsTypeOne D ζ E) {q : E →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ ν}
    (hq : Function.Surjective q) (e : LinearMap.ker q ≃ₗ[LusztigSpecialisation D ζ] T') :
    ∃ sK : WeylModule D ζ ν →ₗ[LusztigSpecialisation D ζ]
        E ⧸ LinearMap.range ((LinearMap.ker q).subtype ∘ₗ e.symm.toLinearMap ∘ₗ ι),
      ∀ x v, Submodule.Quotient.mk v = sK x → q v = x := by
  cases @nonempty_fintype I hD.1
  set K := LinearMap.range ((LinearMap.ker q).subtype ∘ₗ e.symm.toLinearMap ∘ₗ ι)
  have hKq : K ≤ LinearMap.ker q := by
    rintro _ ⟨x, rfl⟩
    exact (e.symm (ι x)).2
  let qK : (E ⧸ K) →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ ν := K.liftQ q hKq
  have hqK : Function.Surjective qK := fun y => by
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨K.mkQ x, rfl⟩
  have : FiniteDimensional k (E ⧸ K) :=
    Module.Finite.of_surjective (K.mkQ.restrictScalars k) K.mkQ_surjective
  obtain ⟨sK, hsK⟩ := exists_section_of_maximal (hE.of_surjective K.mkQ_surjective) hqK
    fun x hx hx0 => by
      refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
      obtain ⟨v, hv, rfl⟩ := hE.exists_preimage K.mkQ K.mkQ_surjective hy
      have hb : weightSpace D ζ (WeylModule D ζ ν)
          ((fun i => (ν i : ℤ)) + D.weightLattice.rootHom x) = ⊥ :=
        ((isGreatestWeight_weylModule (ζ := ζ) (n := ν) hD).isMaximalWeight).2 x hx hx0
      have hqv : q v = 0 := by
        have := map_mem_weightSpace q hv
        rwa [hb, Submodule.mem_bot] at this
      obtain ⟨t, ht⟩ := hwt x hx hx0 _ (map_mem_weightSpace e.toLinearMap
        ((mem_weightSpace_submodule (LinearMap.ker q) (x := ⟨v, hqv⟩)).2 hv))
      refine (Submodule.Quotient.mk_eq_zero K).2 ⟨t, ?_⟩
      show (e.symm (ι t)).1 = v
      rw [ht]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨v, hqv⟩)
  exact ⟨sK, fun x v hv => (congrArg qK hv).trans (LinearMap.congr_fun hsK x)⟩

/-- Splitting passes to an extension by a module with no weights above the highest weight. -/
lemma SplitsExtensions.of_injective {T T' : Type u} [AddCommGroup T]
    [Module (LusztigSpecialisation D ζ) T] [AddCommGroup T'] [Module k T']
    [Module (LusztigSpecialisation D ζ) T'] [IsScalarTower k (LusztigSpecialisation D ζ) T']
    {ν : I → ℕ} (h : SplitsExtensions D ζ ν T) {ι : T →ₗ[LusztigSpecialisation D ζ] T'}
    (hι : Function.Injective ι)
    (hwt : ∀ x : I →₀ ℤ, 0 ≤ x → x ≠ 0 →
      ∀ y ∈ weightSpace D ζ T' ((fun i => (ν i : ℤ)) + D.weightLattice.rootHom x),
        y ∈ LinearMap.range ι) :
    SplitsExtensions D ζ ν T' := by
  intro E _ _ _ _ _ hE q hq he
  obtain ⟨e⟩ := he
  obtain ⟨sK, hsK⟩ := exists_section_mod hD hwt hE hq e
  let j := (LinearMap.ker q).subtype ∘ₗ e.symm.toLinearMap ∘ₗ ι
  have hj : Function.Injective j :=
    (LinearMap.ker q).injective_subtype.comp (e.symm.injective.comp hι)
  let E' : Submodule (LusztigSpecialisation D ζ) E :=
    (LinearMap.range sK).comap (LinearMap.range j).mkQ
  have : FiniteDimensional k E' :=
    Module.Finite.of_injective (E'.subtype.restrictScalars k) E'.injective_subtype
  let q' : E' →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ ν := q ∘ₗ E'.subtype
  have hq' : Function.Surjective q' := fun x => by
    obtain ⟨v, hv⟩ := (LinearMap.range j).mkQ_surjective (sK x)
    exact ⟨⟨v, x, hv.symm⟩, hsK x v hv⟩
  let ι' : T →ₗ[LusztigSpecialisation D ζ] LinearMap.ker q' :=
    LinearMap.codRestrict _ (LinearMap.codRestrict E' j fun t =>
      Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨0, by
        rw [map_zero]; exact ((Submodule.Quotient.mk_eq_zero (LinearMap.range j)).2 ⟨t,
          rfl⟩).symm⟩))
      fun t => (e.symm (ι t)).2
  have hι' : Function.Bijective ι' := by
    refine ⟨fun a b hab => hj (congrArg (fun z : LinearMap.ker q' => z.1.1) hab), fun y => ?_⟩
    obtain ⟨x, hx⟩ := y.1.2
    have h0 : x = 0 := (hsK x y.1.1 hx.symm).symm.trans y.2
    rw [h0, map_zero] at hx
    obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx.symm
    exact ⟨t, Subtype.ext (Subtype.ext ht)⟩
  obtain ⟨s, hs⟩ := h E' (hE.submodule E') q' hq' ⟨(LinearEquiv.ofBijective ι' hι').symm⟩
  exact ⟨E'.subtype ∘ₗ s, hs⟩

/-- The universal extension: a module with a Weyl filtration embeds into one by which extensions
of a given Weyl module split, with only weights of that Weyl module added. -/
theorem exists_universalExtension (ν : I → ℕ) (T : FinDimModule k (LusztigSpecialisation D ζ))
    (hT : IsTypeOne D ζ T) (hTW : HasWeylFiltration D ζ T) :
    ∃ (T' : FinDimModule k (LusztigSpecialisation D ζ))
      (ι : T →ₗ[LusztigSpecialisation D ζ] T'),
      Function.Injective ι ∧ IsTypeOne D ζ T' ∧ HasWeylFiltration D ζ T' ∧
        (∀ μ, ∀ y ∈ weightSpace D ζ T' μ, weightSpace D ζ (WeylModule D ζ ν) μ = ⊥ →
          y ∈ LinearMap.range ι) ∧ SplitsExtensions D ζ ν T' := by
  classical
  cases @nonempty_fintype I hD.1
  obtain ⟨R, hR⟩ := exists_bound_string hD (ζ := ζ) (V := T) fun i => (ν i : ℤ)
  obtain ⟨M, π, z₀, hM, hπz, hπ, -, hlift, hext⟩ := exists_weylCover hD (ζ := ζ) ν R
  set N := LinearMap.ker π
  have : SMulCommClass (LusztigSpecialisation D ζ) k T := IsScalarTower.to_smulCommClass'
  have : FiniteDimensional k N :=
    Module.Finite.of_injective (N.subtype.restrictScalars k) N.injective_subtype
  have : Module.Finite k (N →ₗ[LusztigSpecialisation D ζ] T) := Module.Finite.of_injective
    (LinearMap.restrictScalarsₗ k (LusztigSpecialisation D ζ) N T k)
    (LinearMap.restrictScalars_injective k)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := N →ₗ[LusztigSpecialisation D ζ] T)
  -- extensions of finitely many maps
  obtain ⟨T', ι, hι, hT', hT'W, hwt, hall⟩ : ∃ (T' : FinDimModule k (LusztigSpecialisation D ζ))
      (ι : T →ₗ[LusztigSpecialisation D ζ] T'),
      Function.Injective ι ∧ IsTypeOne D ζ T' ∧ HasWeylFiltration D ζ T' ∧
        (∀ μ, ∀ y ∈ weightSpace D ζ T' μ, weightSpace D ζ (WeylModule D ζ ν) μ = ⊥ →
          y ∈ LinearMap.range ι) ∧
        ∀ h ∈ s, ∃ h' : M →ₗ[LusztigSpecialisation D ζ] T', h' ∘ₗ N.subtype = ι ∘ₗ h := by
    clear hs
    induction s using Finset.induction_on with
    | empty => exact ⟨T, LinearMap.id, Function.injective_id, hT, hTW,
        fun μ y _ _ => ⟨y, rfl⟩, by simp⟩
    | @insert h s _ ih =>
      obtain ⟨T₁, ι₁, hι₁, hT₁, hT₁W, hwt₁, hall₁⟩ := ih
      obtain ⟨T₂, ι₂, hι₂, hT₂, hT₂W, hwt₂, h', hh'⟩ := exists_pushout hD hM hπ hT₁ hT₁W (ι₁ ∘ₗ h)
      refine ⟨T₂, ι₂ ∘ₗ ι₁, hι₂.comp hι₁, hT₂, hT₂W, fun μ y hy hb => ?_,
        (Finset.forall_mem_insert _ _ _).2 ⟨⟨h', hh'⟩, fun g hg => ?_⟩⟩
      · obtain ⟨y₁, rfl⟩ := hwt₂ μ y hy hb
        have hy₁ : y₁ ∈ weightSpace D ζ T₁ μ := mem_weightSpace_of_map_mem hι₂ hy
        obtain ⟨y₀, rfl⟩ := hwt₁ μ y₁ hy₁ hb
        exact ⟨y₀, rfl⟩
      · obtain ⟨g', hg'⟩ := hall₁ g hg
        exact ⟨ι₂ ∘ₗ g', by rw [LinearMap.comp_assoc, hg', LinearMap.comp_assoc]⟩
  -- every map extends
  have : SMulCommClass (LusztigSpecialisation D ζ) k T' := IsScalarTower.to_smulCommClass'
  have hmap : ∀ h : N →ₗ[LusztigSpecialisation D ζ] T,
      ∃ h' : M →ₗ[LusztigSpecialisation D ζ] T', h' ∘ₗ N.subtype = ι ∘ₗ h := fun h => by
    have hh : h ∈ Submodule.span k (s : Set (N →ₗ[LusztigSpecialisation D ζ] T)) := by
      rw [hs]; trivial
    induction hh using Submodule.span_induction with
    | mem x hx => exact hall x hx
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [LinearMap.add_comp, ha, hb, LinearMap.comp_add]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c • a, by rw [LinearMap.smul_comp, ha, LinearMap.comp_smul]⟩
  refine ⟨T', ι, hι, hT', hT'W, hwt, fun E _ _ _ _ _ hE q hq he => ?_⟩
  obtain ⟨e⟩ := he
  obtain ⟨sK, hsK⟩ := exists_section_mod hD (ι := ι) (fun x hx hx0 y hy => hwt _ y hy
    (((isGreatestWeight_weylModule (ζ := ζ) (n := ν) hD).isMaximalWeight).2 x hx hx0)) hE hq e
  let j : T' →ₗ[LusztigSpecialisation D ζ] E := (LinearMap.ker q).subtype ∘ₗ e.symm.toLinearMap
  have hjι : Function.Injective (j ∘ₗ ι) :=
    ((LinearMap.ker q).injective_subtype.comp e.symm.injective).comp hι
  let K := LinearMap.range ((LinearMap.ker q).subtype ∘ₗ e.symm.toLinearMap ∘ₗ ι)
  obtain ⟨v, hv, hvs⟩ := hE.exists_preimage K.mkQ K.mkQ_surjective
    (map_mem_weightSpace sK (weylVector_mem_weightSpace (n := ν)))
  obtain ⟨g, hg⟩ := hlift E v hv fun i r hr hrR => by
    have hmem : ofForm D ζ (dividedF D i r) • v ∈ K := (Submodule.Quotient.mk_eq_zero K).1 (by
      show K.mkQ (ofForm D ζ (dividedF D i r) • v) = 0
      rw [map_smul, hvs, ← map_smul, dividedF_smul_weylVector i hr, map_zero])
    obtain ⟨t, ht⟩ := hmem
    have ht' : t ∈ weightSpace D ζ T (fun j => (ν j : ℤ) - r * D.a j i) :=
      mem_weightSpace_of_map_mem hjι (ht.symm ▸ dividedF_smul_mem_weightSpace_sub i hv r)
    rw [hR i r hrR, Submodule.mem_bot] at ht'
    rw [← ht, ht', map_zero]
  -- `g` maps the kernel into `T`
  have hgK : K.mkQ ∘ₗ g = sK ∘ₗ π :=
    hext _ _ _ (by rw [LinearMap.comp_apply, hg, hvs, LinearMap.comp_apply, hπz])
  let h : N →ₗ[LusztigSpecialisation D ζ] T :=
    (LinearEquiv.ofInjective (j ∘ₗ ι) hjι).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict K (g ∘ₗ N.subtype) fun x => (Submodule.Quotient.mk_eq_zero K).1 (by
        refine (LinearMap.congr_fun hgK x.1).trans ?_
        rw [LinearMap.comp_apply, show π x.1 = 0 from x.2, map_zero])
  obtain ⟨h', hh'⟩ := hmap h
  let φ : M →ₗ[LusztigSpecialisation D ζ] E := g - j ∘ₗ h'
  have hφ : N ≤ LinearMap.ker φ := fun x hx => by
    have e1 : h' x = ι (h ⟨x, hx⟩) := LinearMap.congr_fun hh' ⟨x, hx⟩
    have e2 : j (ι (h ⟨x, hx⟩)) = g x := congrArg Subtype.val
      ((LinearEquiv.ofInjective (j ∘ₗ ι) hjι).apply_symm_apply ⟨g x, _⟩)
    simp [φ, e1, e2]
  refine ⟨N.liftQ φ hφ ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap, ?_⟩
  refine weylModule_hom_ext ?_
  show q (N.liftQ φ hφ ((π.quotKerEquivOfSurjective hπ).symm (weylVector D ζ ν))) =
    weylVector D ζ ν
  rw [← hπz, show (π.quotKerEquivOfSurjective hπ).symm (π z₀) = N.mkQ z₀ from
    (LinearEquiv.symm_apply_eq _).2 rfl]
  show q (g z₀ - j (h' z₀)) = π z₀
  rw [map_sub, show q (j (h' z₀)) = 0 from (e.symm (h' z₀)).2, sub_zero, hg, hπz]
  exact hsK _ v hvs

/-- Each dominant weight is the greatest weight of a tilting module of type 1. -/
theorem exists_isTilting_isGreatestWeight (n : I → ℕ) :
    ∃ T : FinDimModule k (LusztigSpecialisation D ζ),
      IsTypeOne D ζ T ∧ IsTilting D ζ T ∧ IsGreatestWeight D ζ T fun i => (n i : ℤ) := by
  classical
  cases @nonempty_fintype I hD.1
  have := finiteDimensional_weylModule (ζ := ζ) (n := n) hD
  obtain ⟨U, hU⟩ : ∃ U : Finset (I → ℕ), ∀ ν, ν ∈ U ↔ ∃ x : I →₀ ℤ, 0 ≤ x ∧
      (fun i => (n i : ℤ)) = (fun i => (ν i : ℤ)) + D.weightLattice.rootHom x :=
    ⟨_, fun ν => (hD.finite_dominant_below fun i => (n i : ℤ)).mem_toFinset⟩
  have hUle := fun ν => (hU ν).1
  obtain ⟨T, hT, hTW, hTn, hTS⟩ : ∃ T : FinDimModule k (LusztigSpecialisation D ζ),
      IsTypeOne D ζ T ∧ HasWeylFiltration D ζ T ∧
        (IsGreatestWeight D ζ T fun i => (n i : ℤ)) ∧ ∀ ν ∈ U, SplitsExtensions D ζ ν T := by
    clear hU
    induction U using Finset.induction_on_min_value
        (fun ν : I → ℕ => D.weightPairing (fun i => (ν i : ℤ)) D.twoRho) with
    | empty => exact ⟨FinDimModule.of k _ (WeylModule D ζ n), isTypeOne_weylModule D ζ n,
        hasWeylFiltration_weylModule n, isGreatestWeight_weylModule hD, by simp⟩
    | @insert ν U _ hmin ih =>
      obtain ⟨T, hT, hTW, hTn, hTS⟩ := ih fun μ hμ => hUle μ (Finset.mem_insert_of_mem hμ)
      obtain ⟨T', ι, hι, hT', hT'W, hwt, hν⟩ := exists_universalExtension hD ν T hT hTW
      refine ⟨T', hT', hT'W, ⟨hTn.1, ?_, fun μ hμ => ?_⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨hν, fun τ hτ => ?_⟩⟩
      · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hTn.2.1
        exact (Submodule.ne_bot_iff _).2 ⟨ι v, map_mem_weightSpace ι hv,
          fun h => hv0 (hι (h.trans (map_zero ι).symm))⟩
      · by_cases hb : weightSpace D ζ (WeylModule D ζ ν) μ = ⊥
        · obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hμ
          obtain ⟨y₀, rfl⟩ := hwt μ y hy hb
          exact hTn.2.2 μ ((Submodule.ne_bot_iff _).2
            ⟨y₀, mem_weightSpace_of_map_mem hι hy, fun h => hy0 (by rw [h, map_zero])⟩)
        · obtain ⟨a, ha, ea⟩ := (isGreatestWeight_weylModule (ζ := ζ) (n := ν) hD).2.2 μ hb
          obtain ⟨b, hb', eb⟩ := hUle ν (Finset.mem_insert_self _ _)
          exact ⟨a + b, add_nonneg ha hb', by rw [eb, ea, map_add, add_assoc]⟩
      · refine (hTS τ hτ).of_injective hD hι fun x hx hx0 y hy => hwt _ y hy ?_
        by_contra hb
        obtain ⟨a, ha, ea⟩ := (isGreatestWeight_weylModule (ζ := ζ) (n := ν) hD).2.2 _ hb
        rw [add_assoc, ← map_add] at ea
        have := hD.weightPairing_twoRho_lt_add_rootHom (fun i => (τ i : ℤ)) (add_nonneg hx ha)
          fun h => hx0 ((add_eq_zero_iff_of_nonneg hx ha).1 h).1
        rw [← ea] at this
        exact (hmin τ hτ).not_gt this
  refine ⟨T, hT, ⟨hTW, hasDualWeylFiltration_of_splitsExtensions hD hT fun ν => ?_⟩, hTn⟩
  by_cases hν : ν ∈ U
  · exact hTS ν hν
  intro E _ _ _ _ _ hE q hq he
  obtain ⟨e⟩ := he
  refine exists_section_of_maximal hE hq fun x hx hx0 => ?_
  refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
  by_contra hy0
  have hqy : q y = 0 := by
    have := map_mem_weightSpace q hy
    rwa [((isGreatestWeight_weylModule (ζ := ζ) (n := ν) hD).isMaximalWeight).2 x hx hx0,
      Submodule.mem_bot] at this
  obtain ⟨a, ha, ea⟩ := hTn.2.2 _ ((Submodule.ne_bot_iff _).2 ⟨e ⟨y, hqy⟩,
    map_mem_weightSpace e.toLinearMap ((mem_weightSpace_submodule (LinearMap.ker q)).2 hy),
    fun h => hy0 (congrArg Subtype.val (e.map_eq_zero_iff.1 h))⟩)
  exact hν ((hU ν).2
    ⟨x + a, add_nonneg hx ha, by rw [ea, map_add, add_assoc]⟩)

/-- Existence of `T(n)`: in finite type each dominant weight is the highest weight of an
indecomposable tilting module of type 1. -/
theorem exists_isHighestWeightTilting (n : I → ℕ) :
    ∃ T : FinDimModule k (LusztigSpecialisation D ζ),
      IsTypeOne D ζ T ∧ IsHighestWeightTilting D ζ T n := by
  obtain ⟨T, hT, hTT, hTn⟩ := exists_isTilting_isGreatestWeight hD (ζ := ζ) n
  obtain ⟨p, q, -, hp⟩ := exists_isHighestWeightTilting_summand hD hT hTT hTn
  have : FiniteDimensional k p :=
    Module.Finite.of_injective (p.subtype.restrictScalars k) p.injective_subtype
  exact ⟨FinDimModule.of k _ p, hT.submodule p, hp⟩

/-- An indecomposable tilting module of type 1 with a maximal weight `n` is a `T(n)`. -/
theorem IsTilting.isHighestWeightTilting {V : Type u} [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    [FiniteDimensional k V] (hV : IsTypeOne D ζ V) (hVT : IsTilting D ζ V)
    (hVi : IsIndecomposableModule (LusztigSpecialisation D ζ) V) {n : I → ℕ}
    (hn : IsMaximalWeight D ζ V fun i => (n i : ℤ)) : IsHighestWeightTilting D ζ V n := by
  obtain ⟨T, hT, hTn⟩ := exists_isHighestWeightTilting hD (ζ := ζ) n
  obtain ⟨e⟩ := hTn.nonempty_linearEquiv_of_isMaximalWeight hD hT hV hVT hVi hn
  refine ⟨hVT, hVi, hTn.2.2.1, hn.1, fun μ hμ => hTn.2.2.2.2 μ ?_⟩
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hμ
  exact (Submodule.ne_bot_iff _).2 ⟨e v, map_mem_weightSpace e.toLinearMap hv,
    fun h => hv0 (e.map_eq_zero_iff.1 h)⟩

/-- An indecomposable tilting module of type 1 has a highest weight. -/
theorem IsTilting.exists_isHighestWeightTilting {V : Type u} [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    [FiniteDimensional k V] (hV : IsTypeOne D ζ V) (hVT : IsTilting D ζ V)
    (hVi : IsIndecomposableModule (LusztigSpecialisation D ζ) V) :
    ∃ n, IsHighestWeightTilting D ζ V n := by
  have := hVi.1
  obtain ⟨μ, hμ⟩ := hV.exists_weight_ne_bot
  obtain ⟨l, hl, -⟩ := exists_isMaximalWeight hD hμ
  obtain ⟨n, rfl⟩ := hl.exists_natCast
  exact ⟨n, hVT.isHighestWeightTilting hD hV hVi hl⟩

end Canon.LusztigSpecialisation
