import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylExtension
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylMultiplicity
import Mathlib.RingTheory.Artinian.Module

/-!
# Maximal weights of modules with Weyl filtrations

A vector of maximal weight in a module with a Weyl filtration receives an embedded Weyl module
with a quotient that again has a Weyl filtration. So direct summands of such modules have Weyl
filtrations.

## Main statements

* `Canon.LusztigSpecialisation.exists_isMaximalWeight`
* `Canon.LusztigSpecialisation.exists_weylModuleHom_of_isMaximalWeight`
* `Canon.LusztigSpecialisation.HasWeylFiltration.of_retraction`
-/

noncomputable section

open Finsupp Module

namespace Canon.LusztigSpecialisation

open lusztigForm

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}

section

variable (D ζ) (V : Type*) [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- A weight of a module such that no other weight is above it in the dominance order. -/
def IsMaximalWeight (l : I → ℤ) : Prop :=
  weightSpace D ζ V l ≠ ⊥ ∧ ∀ η : I →₀ ℤ, 0 ≤ η → η ≠ 0 →
    weightSpace D ζ V (l + D.weightLattice.rootHom η) = ⊥

end

variable {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- A greatest weight is maximal. -/
lemma IsGreatestWeight.isMaximalWeight {l : I → ℤ} (h : IsGreatestWeight D ζ V l) :
    IsMaximalWeight D ζ V l := by
  refine ⟨h.2.1, fun η hη hne => ?_⟩
  by_contra hb
  obtain ⟨x, hx, e⟩ := h.2.2 _ hb
  rw [add_assoc, left_eq_add, ← map_add] at e
  have h0 : η + x = 0 := h.1.rootHom_injective (e.trans (map_zero _).symm)
  exact hne ((add_eq_zero_iff_of_nonneg hη hx).1 h0).1

/-- Vectors of a maximal weight are killed by all `E_i^(r)`, `r ≥ 1`. -/
lemma IsMaximalWeight.dividedE_smul_eq_zero {l : I → ℤ} (h : IsMaximalWeight D ζ V l) {v : V}
    (hv : v ∈ weightSpace D ζ V l) (i : I) (r : ℕ) (hr : r ≠ 0) :
    ofForm D ζ (dividedE D i r) • v = 0 := by
  have hmem := dividedE_smul_mem_weightSpace_add i hv r
  have e : (fun j => l j + r * D.a j i) = l + D.weightLattice.rootHom (single i (r : ℤ)) := by
    funext j
    simp [CartanDatum.weightLattice]
  rwa [e, h.2 _ (single_nonneg.2 (Int.natCast_nonneg _))
    (single_ne_zero.2 (by exact_mod_cast hr)), Submodule.mem_bot] at hmem

variable [FiniteDimensional k V]

/-- A maximal weight of a finite-dimensional module is dominant. -/
lemma IsMaximalWeight.isDominant {l : I → ℤ} (h : IsMaximalWeight D ζ V l) :
    D.weightLattice.IsDominant l := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h.1
  exact isDominant_of_highest hv hv0 fun i r hr => h.dividedE_smul_eq_zero hv i r hr

/-- A maximal weight is given by natural numbers. -/
lemma IsMaximalWeight.exists_natCast {l : I → ℤ} (h : IsMaximalWeight D ζ V l) :
    ∃ n : I → ℕ, l = fun i => (n i : ℤ) :=
  ⟨fun i => (l i).toNat, funext fun i => (Int.toNat_of_nonneg (h.isDominant i)).symm⟩

/-- Above each weight of a finite-dimensional module in finite type there is a maximal weight. -/
theorem exists_isMaximalWeight (hD : D.IsFiniteType) {μ : I → ℤ}
    (hμ : weightSpace D ζ V μ ≠ ⊥) :
    ∃ l, IsMaximalWeight D ζ V l ∧ ∃ η, 0 ≤ η ∧ l = μ + D.weightLattice.rootHom η := by
  cases @nonempty_fintype I hD.1
  let S : Set (I → ℤ) := {l | weightSpace D ζ V l ≠ ⊥ ∧
    ∃ η, 0 ≤ η ∧ l = μ + D.weightLattice.rootHom η}
  have hfin : S.Finite := (finite_weights (D := D) (ζ := ζ) (V := V)).subset fun l hl => hl.1
  obtain ⟨l, ⟨hl, η, hη, rfl⟩, hmax⟩ := hfin.exists_maximalFor
    (fun l => D.weightForm D.weylVector l) S ⟨μ, hμ, 0, le_rfl, by simp⟩
  refine ⟨_, ⟨hl, fun x hx hne => ?_⟩, η, hη, rfl⟩
  by_contra hb
  have hgrow : D.weightForm D.weylVector (μ + D.weightLattice.rootHom η) <
      D.weightForm D.weylVector
        (μ + D.weightLattice.rootHom η + D.weightLattice.rootHom x) := by
    rw [CartanDatum.weightForm_add_right D.weylVector (μ + _), hD.weightForm_rootHom,
      lt_add_iff_pos_right]
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
    have : Nonempty I := ⟨i⟩
    refine div_pos (Int.cast_pos.2 ?_) (Nat.cast_pos.2 D.symmetriserGcd_pos)
    rw [CartanDatum.weightPairing, linearCombination_apply, sum_fintype _ _ (by simp)]
    refine Finset.sum_pos' (fun j _ => mul_nonneg (hx j) ?_) ⟨i, Finset.mem_univ _, mul_pos
      (lt_of_le_of_ne (hx i) (Ne.symm hi)) ?_⟩
    · simp [CartanDatum.weylVector]
    · simp [CartanDatum.weylVector, D.d_pos i]
  exact hgrow.not_ge (hmax ⟨hb, η + x, add_nonneg hη hx, by rw [map_add, add_assoc]⟩ hgrow.le)

omit [FiniteDimensional k V] in
/-- A non-zero module of type 1 has a weight. -/
lemma IsTypeOne.exists_weight_ne_bot (hV : IsTypeOne D ζ V) [Nontrivial V] :
    ∃ μ, weightSpace D ζ V μ ≠ ⊥ := by
  by_contra h
  push Not at h
  have : (⊥ : Submodule k V) = ⊤ := by rw [← show _ = ⊤ from hV]; simp [h]
  exact bot_ne_top this

/-- A Weyl module has a Weyl filtration of one step. -/
lemma hasWeylFiltration_weylModule (n : I → ℕ) :
    HasWeylFiltration D ζ (WeylModule D ζ n) := by
  refine ⟨1, ![⊥, ⊤], rfl, rfl, fun j => ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine ⟨bot_le, n, ⟨(Submodule.quotEquivOfEqBot _ ?_).trans Submodule.topEquiv⟩⟩
  exact Submodule.ker_subtype _

omit [Module k V] [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V] in
/-- The end of a Weyl filtration of a non-zero module. -/
lemma HasWeylFiltration.exists_top_piece (h : HasWeylFiltration D ζ V) [Nontrivial V] :
    ∃ (P : Submodule (LusztigSpecialisation D ζ) V) (n : I → ℕ),
      HasWeylFiltration D ζ P ∧ Nonempty ((V ⧸ P) ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ
        n) := by
  obtain ⟨m, S, h0, hm, hS⟩ := h
  cases m with
  | zero => exact absurd (hm.symm.trans h0) top_ne_bot
  | succ c =>
    obtain ⟨-, n, ⟨e⟩⟩ := hS (Fin.last c)
    rw [Fin.succ_last] at e
    set P := S (Fin.last c).castSucc
    have hle : ∀ j : Fin (c + 1), S j.castSucc ≤ P := by
      intro j
      induction j using Fin.reverseInduction with
      | last => exact le_rfl
      | cast j ihj => exact (hS j.castSucc).1.trans (by rwa [Fin.succ_castSucc])
    refine ⟨P, n, ⟨c, fun j => (S j.castSucc).comap P.subtype, by simp [h0],
      Submodule.comap_subtype_self P, fun j =>
        ⟨Submodule.comap_mono (by simpa using (hS j.castSucc).1), ?_⟩⟩, ⟨?_⟩⟩
    · obtain ⟨n', ⟨e'⟩⟩ := (hS j.castSucc).2
      rw [Fin.succ_castSucc] at e'
      refine ⟨n', ⟨(Submodule.Quotient.equiv _ _
        (Submodule.comapSubtypeEquivOfLe (hle j.succ)) ?_).trans e'⟩⟩
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        exact ⟨(Submodule.comapSubtypeEquivOfLe (hle j.succ)).symm x, hx,
          (Submodule.comapSubtypeEquivOfLe (hle j.succ)).apply_symm_apply x⟩
    · refine LinearEquiv.trans (Submodule.Quotient.equiv _ _
        ((LinearEquiv.ofEq _ _ hm).trans Submodule.topEquiv).symm ?_) e
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        exact ⟨x.1, hx, Subtype.ext rfl⟩

/-- A non-zero vector of maximal weight `n` in a module with a Weyl filtration receives an
embedded Weyl module whose quotient has a Weyl filtration. -/
theorem exists_weylModuleHom_of_isMaximalWeight (hD : D.IsFiniteType)
    (hV : IsTypeOne D ζ V) (hW : HasWeylFiltration D ζ V) {n : I → ℕ}
    (hmax : IsMaximalWeight D ζ V fun i => (n i : ℤ)) {v : V}
    (hv : v ∈ weightSpace D ζ V fun i => (n i : ℤ)) (hv0 : v ≠ 0) :
    ∃ f : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] V, f (weylVector D ζ n) = v ∧
      Function.Injective f ∧ HasWeylFiltration D ζ (V ⧸ LinearMap.range f) := by
  suffices key : ∀ (d : ℕ) (V : Type _) [AddCommGroup V] [Module k V]
      [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
      [FiniteDimensional k V], finrank k V = d → IsTypeOne D ζ V → HasWeylFiltration D ζ V →
      IsMaximalWeight D ζ V (fun i => (n i : ℤ)) →
      ∀ v ∈ weightSpace D ζ V fun i => (n i : ℤ), v ≠ 0 →
        ∃ f : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] V, f (weylVector D ζ n) = v ∧
          Function.Injective f ∧ HasWeylFiltration D ζ (V ⧸ LinearMap.range f) from
    key _ V rfl hV hW hmax v hv hv0
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ _ _ hd hV hW hmax v hv hv0
  have : Nontrivial V := nontrivial_of_ne _ _ hv0
  obtain ⟨P, γ, hP, ⟨e⟩⟩ := hW.exists_top_piece
  have : FiniteDimensional k P :=
    Module.Finite.of_injective (P.subtype.restrictScalars k) P.injective_subtype
  obtain ⟨f, hf⟩ := exists_weylModuleHom_of_highest hv (hmax.dividedE_smul_eq_zero hv)
  let π : V →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ γ := e.toLinearMap ∘ₗ P.mkQ
  have hπs : Function.Surjective π := e.surjective.comp P.mkQ_surjective
  have hπ0 : ∀ x, π x = 0 ↔ x ∈ P := fun x => by
    show e _ = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero _
  by_cases hc : π v = 0
  · -- the vector lies in the first part of the filtration
    have hvP : v ∈ P := (hπ0 v).1 hc
    have hlt : finrank k P < d := by
      have h1 : 0 < finrank k (V ⧸ P) := by
        have : Nontrivial (V ⧸ P) := e.toEquiv.nontrivial_congr.2
          (nontrivial_of_ne _ _ (weylVector_ne_zero D ζ γ))
        have : FiniteDimensional k (V ⧸ P) :=
          Module.Finite.of_surjective (P.mkQ.restrictScalars k) P.mkQ_surjective
        exact finrank_pos
      have h2 : finrank k (V ⧸ P) + finrank k P = finrank k V :=
        (P.restrictScalars k).finrank_quotient_add_finrank
      omega
    have hmaxP : IsMaximalWeight D ζ P fun i => (n i : ℤ) :=
      ⟨(Submodule.ne_bot_iff _).2 ⟨⟨v, hvP⟩, (mem_weightSpace_submodule P).2 hv,
        fun h => hv0 (congrArg Subtype.val h)⟩, fun η hη hne => (Submodule.eq_bot_iff _).2
          fun x hx => Subtype.ext (by
            have := (mem_weightSpace_submodule P).1 hx
            rw [hmax.2 η hη hne] at this
            exact (Submodule.mem_bot k).1 this)⟩
    obtain ⟨f', hf', hinj, hQ⟩ := ih _ hlt P rfl (hV.submodule P) hP hmaxP ⟨v, hvP⟩
      ((mem_weightSpace_submodule P).2 hv) fun h => hv0 (congrArg Subtype.val h)
    refine ⟨P.subtype ∘ₗ f', by simp [hf'], P.injective_subtype.comp hinj, ?_⟩
    set R := LinearMap.range (P.subtype ∘ₗ f') with hR
    let i₁ : (P ⧸ LinearMap.range f') →ₗ[LusztigSpecialisation D ζ] V ⧸ R :=
      Submodule.mapQ _ _ P.subtype (by rintro _ ⟨w, rfl⟩; exact ⟨w, rfl⟩)
    have hRP : R ≤ P := by rintro _ ⟨w, rfl⟩; exact (f' w).2
    let π₁ : (V ⧸ R) →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ γ :=
      Submodule.liftQ R π fun x hx => (hπ0 x).2 (hRP hx)
    refine HasWeylFiltration.of_exact (f := i₁) (g := π₁)
      ((injective_iff_map_eq_zero _).2 fun x => ?_) (fun w => ?_) (fun y => ?_) hQ ?_
    · induction x using Submodule.Quotient.induction_on with | _ x => ?_
      intro hx
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero R).1 hx
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨w, Subtype.ext hw⟩
    · obtain ⟨x, rfl⟩ := hπs w
      exact ⟨Submodule.Quotient.mk x, rfl⟩
    · induction y using Submodule.Quotient.induction_on with | _ y => ?_
      constructor
      · exact fun hy => ⟨Submodule.Quotient.mk ⟨y, (hπ0 y).1 hy⟩, rfl⟩
      · rintro ⟨x, hx⟩
        induction x using Submodule.Quotient.induction_on with | _ x => ?_
        rw [← hx]
        exact (hπ0 _).2 x.2
    · exact hasWeylFiltration_weylModule γ
  · -- the vector generates the last piece
    obtain ⟨η, hη, hγ⟩ := (isGreatestWeight_weylModule (ζ := ζ) (n := γ) hD).2.2 _
      ((Submodule.ne_bot_iff _).2 ⟨π v, map_mem_weightSpace π hv, hc⟩)
    have hη0 : η = 0 := by
      by_contra hne
      obtain ⟨x, hx, hxv⟩ := hV.exists_preimage P.mkQ P.mkQ_surjective
        (map_mem_weightSpace e.symm.toLinearMap
          (weylVector_mem_weightSpace (D := D) (ζ := ζ) (n := γ)))
      rw [hγ, hmax.2 η hη hne, Submodule.mem_bot] at hx
      rw [hx, map_zero] at hxv
      exact weylVector_ne_zero D ζ γ (e.symm.map_eq_zero_iff.1 hxv.symm)
    rw [hη0, map_zero, add_zero] at hγ
    obtain rfl : γ = n := funext fun i => by have := congrFun hγ i; simpa using this
    have htop : π v ∈ k ∙ weylVector D ζ γ :=
      weightSpace_weylModule_top (ζ := ζ) hD ▸ map_mem_weightSpace π hv
    obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.1 htop
    have hc0 : c ≠ 0 := fun h => hc (by rw [← hc', h, zero_smul])
    have hcomp : ∀ w : WeylModule D ζ γ, π (f w) = c • w := fun w => by
      obtain ⟨a, rfl⟩ := WeylModule.mk_surjective w
      rw [WeylModule.mk_eq_smul, map_smul, map_smul, hf, ← hc', smul_comm]
    have hbij : Function.Bijective fun w : WeylModule D ζ γ => π (f w) := by
      refine ⟨fun a b h => ?_, fun w => ⟨c⁻¹ • w, ?_⟩⟩
      · have h' : c • a = c • b := (hcomp a).symm.trans (h.trans (hcomp b))
        exact (smul_right_injective _ hc0) h'
      · exact (hcomp _).trans (smul_inv_smul₀ hc0 w)
    refine ⟨f, hf, fun a b h => hbij.1 (congrArg π h), ?_⟩
    refine hP.of_linearEquiv (LinearEquiv.ofBijective ((LinearMap.range f).mkQ ∘ₗ P.subtype)
      ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩)
    · obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
      have hπx : π (f w) = 0 := by rw [hw]; exact (hπ0 _).2 x.2
      have : w = 0 := hbij.1 (by simpa using hπx)
      rw [this, map_zero] at hw
      exact Subtype.ext hw.symm
    · induction y using Submodule.Quotient.induction_on with | _ y => ?_
      obtain ⟨w, hw⟩ := hbij.2 (π y)
      refine ⟨⟨y - f w, (hπ0 _).1 (by rw [map_sub, show π (f w) = π y from hw, sub_self])⟩, ?_⟩
      exact (Submodule.Quotient.eq _).2 ⟨-w, by simp⟩

/-- Complementary submodules of a module with a Weyl filtration have Weyl filtrations. -/
theorem HasWeylFiltration.of_isCompl (hD : D.IsFiniteType) (hV : IsTypeOne D ζ V)
    (hW : HasWeylFiltration D ζ V) {p q : Submodule (LusztigSpecialisation D ζ) V}
    (h : IsCompl p q) : HasWeylFiltration D ζ p := by
  suffices key : ∀ (d : ℕ) (V : Type _) [AddCommGroup V] [Module k V]
      [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
      [FiniteDimensional k V], finrank k V = d → IsTypeOne D ζ V → HasWeylFiltration D ζ V →
      ∀ p q : Submodule (LusztigSpecialisation D ζ) V, IsCompl p q →
        HasWeylFiltration D ζ p ∧ HasWeylFiltration D ζ q from (key _ V rfl hV hW p q h).1
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ _ _ hd hV hW p q h
  have hzero : ∀ p : Submodule (LusztigSpecialisation D ζ) V, p = ⊥ → HasWeylFiltration D ζ p :=
    fun p hp => ⟨0, fun _ => ⊥, rfl, (Submodule.eq_bot_iff _).2 (fun x _ =>
      Subtype.ext ((Submodule.mem_bot _).1 (hp.le x.2))) |>.symm, fun j => j.elim0⟩
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact ⟨hzero _ (Subsingleton.elim _ _), hzero _ (Subsingleton.elim _ _)⟩
  obtain ⟨μ, hμ⟩ := hV.exists_weight_ne_bot
  obtain ⟨l, hl, -⟩ := exists_isMaximalWeight hD hμ
  obtain ⟨n, rfl⟩ := hl.exists_natCast
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hl.1
  suffices step : ∀ p q : Submodule (LusztigSpecialisation D ζ) V, IsCompl p q →
      ∀ a ∈ p, a ∈ weightSpace D ζ V (fun i => (n i : ℤ)) → a ≠ 0 →
        HasWeylFiltration D ζ p ∧ HasWeylFiltration D ζ q by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top.ge (Submodule.mem_top (x := v)))
    have key : ∀ (p q : Submodule (LusztigSpecialisation D ζ) V), IsCompl p q → ∀ a ∈ p, ∀ b ∈ q,
        a + b ∈ weightSpace D ζ V (fun i => (n i : ℤ)) →
          a ∈ weightSpace D ζ V fun i => (n i : ℤ) := by
      intro p q h a ha b hb hab
      have e := map_mem_weightSpace (p.projectionOnto q h) hab
      rw [map_add, Submodule.projectionOnto_apply_of_mem_right h hb, add_zero,
        show p.projectionOnto q h a = (⟨a, ha⟩ : p) from
          Submodule.projectionOnto_apply_left h ⟨a, ha⟩] at e
      exact (mem_weightSpace_submodule p).1 e
    by_cases ha0 : a = 0
    · subst ha0
      rw [zero_add] at hv hv0
      exact (step q p h.symm b hb hv hv0).symm
    · exact step p q h a ha (key p q h a ha b hb hv) ha0
  intro p q h a ha hw ha0
  obtain ⟨f, hf, hinj, hQ⟩ := exists_weylModuleHom_of_isMaximalWeight hD hV hW hl hw ha0
  set R := LinearMap.range f
  have hR : R ≤ p := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨c, rfl⟩ := WeylModule.mk_surjective w
    rw [WeylModule.mk_eq_smul, map_smul, hf]
    exact p.smul_mem c ha
  have hlt : finrank k (V ⧸ R) < d := by
    have h1 : finrank k (V ⧸ R) + finrank k R = finrank k V :=
      (R.restrictScalars k).finrank_quotient_add_finrank
    have : FiniteDimensional k R :=
      Module.Finite.of_injective (R.subtype.restrictScalars k) R.injective_subtype
    have : Nontrivial R := nontrivial_of_ne (⟨a, ⟨_, hf⟩⟩ : R) 0 fun e =>
      ha0 (congrArg Subtype.val e)
    have h2 : 0 < finrank k R := finrank_pos
    omega
  have hfinQ : FiniteDimensional k (V ⧸ R) :=
    Module.Finite.of_surjective (R.mkQ.restrictScalars k) R.mkQ_surjective
  obtain ⟨hp', hq'⟩ := ih _ hlt (V ⧸ R) rfl (hV.of_surjective R.mkQ_surjective) hQ
    (p.map R.mkQ) (q.map R.mkQ) (by
      refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (by
        rw [← Submodule.map_sup, h.sup_eq_top, Submodule.map_top, Submodule.range_mkQ])⟩
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      have hxy : y - x ∈ p := hR ((Submodule.Quotient.eq R).1 e)
      have hy0 : y = 0 := Submodule.disjoint_def.1 h.disjoint y (by simpa using add_mem hxy hx) hy
      rw [← e, hy0, map_zero])
  have hqe : HasWeylFiltration D ζ q := hq'.of_linearEquiv
    (LinearEquiv.ofBijective ((R.mkQ.domRestrict q).codRestrict (q.map R.mkQ)
        fun x => ⟨x, x.2, rfl⟩)
      ⟨(injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext
          (Submodule.disjoint_def.1 h.disjoint x.1
            (hR ((Submodule.Quotient.mk_eq_zero R).1 (congrArg Subtype.val hx))) x.2),
        fun y => by obtain ⟨x, hx, e⟩ := y.2; exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩).symm
  refine ⟨?_, hqe⟩
  let f' : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] p :=
    LinearMap.codRestrict p f fun w => hR ⟨w, rfl⟩
  let g' : p →ₗ[LusztigSpecialisation D ζ] p.map R.mkQ :=
    (R.mkQ.domRestrict p).codRestrict _ fun x => ⟨x, x.2, rfl⟩
  refine HasWeylFiltration.of_exact (f := f') (g := g')
    (fun x y e => hinj (congrArg Subtype.val e)) (fun y => ?_) (fun x => ?_) ?_ hp'
  · obtain ⟨x, hx, e⟩ := y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  · constructor
    · intro hx
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero R).1 (congrArg Subtype.val hx)
      exact ⟨w, Subtype.ext hw⟩
    · rintro ⟨w, rfl⟩
      exact Subtype.ext ((Submodule.Quotient.mk_eq_zero R).2 ⟨w, rfl⟩)
  · exact hasWeylFiltration_weylModule n

/-- A direct summand of a module with a Weyl filtration has a Weyl filtration. -/
theorem HasWeylFiltration.of_retraction (hD : D.IsFiniteType) (hV : IsTypeOne D ζ V)
    (hW : HasWeylFiltration D ζ V) {A : Type*} [AddCommGroup A] [Module k A]
    [Module (LusztigSpecialisation D ζ) A] [IsScalarTower k (LusztigSpecialisation D ζ) A]
    {ι : A →ₗ[LusztigSpecialisation D ζ] V} {π : V →ₗ[LusztigSpecialisation D ζ] A}
    (h : π ∘ₗ ι = LinearMap.id) : HasWeylFiltration D ζ A :=
  have hinj : Function.Injective ι := fun a b e => by
    rw [← LinearMap.id_apply (R := LusztigSpecialisation D ζ) a,
      ← LinearMap.id_apply (R := LusztigSpecialisation D ζ) b, ← h, LinearMap.comp_apply,
      LinearMap.comp_apply, e]
  (hW.of_isCompl hD hV (LinearMap.isCompl_of_proj (f := ((LinearEquiv.ofInjective ι
    hinj).toLinearMap
    ∘ₗ π)) fun x => by
      obtain ⟨_, a, rfl⟩ := x
      exact Subtype.ext (congrArg ι (LinearMap.congr_fun h a)))).of_linearEquiv
    (LinearEquiv.ofInjective ι hinj).symm

end Canon.LusztigSpecialisation
