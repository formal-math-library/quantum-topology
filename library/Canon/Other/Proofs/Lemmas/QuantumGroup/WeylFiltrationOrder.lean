import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylTopWeight

/-!
# Reordering Weyl filtrations

An extension of a Weyl module whose highest weight no weight of the middle term exceeds splits. So
two neighbouring steps of a Weyl filtration whose weights are not in increasing order can be
exchanged, and a non-zero map to a Weyl module makes a smaller one the last step of some filtration.

## Main statements

* `Canon.LusztigSpecialisation.exists_section_of_maximal`
* `Canon.LusztigSpecialisation.HasWeylFiltration.exists_quotient_below`
-/

noncomputable section

open Finsupp Module

namespace Canon.LusztigSpecialisation

open lusztigForm

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}
  {V : Type u} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]

/-- A map onto a Weyl module from a module of type 1 with no weight above its highest weight has a
section. -/
theorem exists_section_of_maximal (hV : IsTypeOne D ζ V) {n : I → ℕ}
    {g : V →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n} (hg : Function.Surjective g)
    (hmax : ∀ η : I →₀ ℤ, 0 ≤ η → η ≠ 0 →
      weightSpace D ζ V ((fun i => (n i : ℤ)) + D.weightLattice.rootHom η) = ⊥) :
    ∃ s : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] V, g ∘ₗ s = LinearMap.id := by
  obtain ⟨v, hv, hgv⟩ := hV.exists_preimage g hg (weylVector_mem_weightSpace (n := n))
  have hmax' : IsMaximalWeight D ζ V fun i => (n i : ℤ) :=
    ⟨(Submodule.ne_bot_iff _).2 ⟨v, hv, fun h => weylVector_ne_zero D ζ n
      (by rw [← hgv, h, map_zero])⟩, hmax⟩
  obtain ⟨s, hs⟩ := exists_weylModuleHom_of_highest hv (hmax'.dividedE_smul_eq_zero hv)
  exact ⟨s, weylModule_hom_ext (by simp [hs, hgv])⟩

/-- A non-zero map to a Weyl module `W(n)` gives a last step `W(m)` of some Weyl filtration with
`m` at most `n`. -/
theorem HasWeylFiltration.exists_quotient_below (hD : D.IsFiniteType) (hV : IsTypeOne D ζ V)
    (hW : HasWeylFiltration D ζ V) {n : I → ℕ}
    {h : V →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n} (h0 : h ≠ 0) :
    ∃ (m : I → ℕ) (π : V →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ m),
      (∃ η : I →₀ ℤ, 0 ≤ η ∧ (fun i => (n i : ℤ)) = (fun i => (m i : ℤ)) +
        D.weightLattice.rootHom η) ∧
        Function.Surjective π ∧ HasWeylFiltration D ζ (LinearMap.ker π) := by
  suffices key : ∀ (d : ℕ) (V : Type u) [AddCommGroup V] [Module k V]
      [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
      [FiniteDimensional k V], finrank k V = d → IsTypeOne D ζ V → HasWeylFiltration D ζ V →
      ∀ h : V →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n, h ≠ 0 →
      ∃ (m : I → ℕ) (π : V →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ m),
        (∃ η : I →₀ ℤ, 0 ≤ η ∧
          (fun i => (n i : ℤ)) = (fun i => (m i : ℤ)) + D.weightLattice.rootHom η) ∧
          Function.Surjective π ∧ HasWeylFiltration D ζ (LinearMap.ker π) from
    key _ V rfl hV hW h h0
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ _ _ hd hV hW h h0
  obtain ⟨x₀, hx₀⟩ : ∃ x, h x ≠ 0 := by
    by_contra! hc
    exact h0 (LinearMap.ext hc)
  have : Nontrivial V := nontrivial_of_ne x₀ 0 fun e => hx₀ (by rw [e, map_zero])
  obtain ⟨P, σ, hP, ⟨e⟩⟩ := hW.exists_top_piece
  let π₁ : V →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ σ := e.toLinearMap ∘ₗ P.mkQ
  have hπ₁ : Function.Surjective π₁ := e.surjective.comp P.mkQ_surjective
  have hker₁ : LinearMap.ker π₁ = P := by
    ext x
    rw [LinearMap.mem_ker]
    show e _ = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero _
  by_cases hhP : h ∘ₗ P.subtype = 0
  · refine ⟨σ, π₁, ?_, hπ₁, by rw [hker₁]; exact hP⟩
    let h' : WeylModule D ζ σ →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n :=
      P.liftQ h (fun x hx => LinearMap.congr_fun hhP ⟨x, hx⟩) ∘ₗ e.symm.toLinearMap
    have hh' : h' (weylVector D ζ σ) ≠ 0 := fun hz => hx₀ (by
      obtain ⟨u, hu⟩ := WeylModule.mk_surjective (π₁ x₀)
      have h1 : h' (π₁ x₀) = h x₀ := by
        show P.liftQ h (fun x hx => LinearMap.congr_fun hhP ⟨x, hx⟩) (e.symm (e (P.mkQ x₀))) = h x₀
        rw [LinearEquiv.symm_apply_apply]
        rfl
      rw [← h1, ← hu, WeylModule.mk_eq_smul, map_smul, hz, smul_zero])
    obtain ⟨η, hη, eη⟩ := (isGreatestWeight_weylModule (ζ := ζ) (n := n) hD).2.2 _
      ((Submodule.ne_bot_iff _).2 ⟨_, map_mem_weightSpace h' weylVector_mem_weightSpace, hh'⟩)
    exact ⟨η, hη, eη⟩
  have : FiniteDimensional k P :=
    Module.Finite.of_injective (P.subtype.restrictScalars k) P.injective_subtype
  have hlt : finrank k P < d := by
    have : FiniteDimensional k (V ⧸ P) :=
      Module.Finite.of_surjective (P.mkQ.restrictScalars k) P.mkQ_surjective
    have : Nontrivial (V ⧸ P) := e.toEquiv.nontrivial_congr.2
      (nontrivial_of_ne _ _ (weylVector_ne_zero D ζ σ))
    have h1 : 0 < finrank k (V ⧸ P) := finrank_pos
    have h2 : finrank k (V ⧸ P) + finrank k P = finrank k V :=
      (P.restrictScalars k).finrank_quotient_add_finrank
    omega
  obtain ⟨τ, π, ⟨η, hη, eη⟩, hπ, hK⟩ := ih _ hlt P rfl (hV.submodule P) hP _ hhP
  by_cases habove : ∃ x : I →₀ ℤ, 0 ≤ x ∧
      (fun i => (τ i : ℤ)) = (fun i => (σ i : ℤ)) + D.weightLattice.rootHom x
  · obtain ⟨x, hx, ex⟩ := habove
    exact ⟨σ, π₁, ⟨x + η, add_nonneg hx hη, by rw [eη, ex, map_add, add_assoc]⟩, hπ₁,
      by rw [hker₁]; exact hP⟩
  -- the two last steps are exchanged
  set K := (LinearMap.ker π).map P.subtype with hKdef
  have hKP : K ≤ P := Submodule.map_subtype_le P _
  let g : (V ⧸ K) →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ σ :=
    K.liftQ π₁ (by rw [hker₁]; exact hKP)
  have hg : Function.Surjective g := fun w => by
    obtain ⟨x, rfl⟩ := hπ₁ w
    exact ⟨K.mkQ x, rfl⟩
  have hVK : IsTypeOne D ζ (V ⧸ K) := hV.of_surjective K.mkQ_surjective
  have : FiniteDimensional k (V ⧸ K) :=
    Module.Finite.of_surjective (K.mkQ.restrictScalars k) K.mkQ_surjective
  let ι : (P ⧸ LinearMap.ker π) →ₗ[LusztigSpecialisation D ζ] V ⧸ K :=
    Submodule.mapQ _ K P.subtype fun x hx => ⟨x, hx, rfl⟩
  have hι : Function.Injective ι := (injective_iff_map_eq_zero _).2 fun z => by
    induction z using Submodule.Quotient.induction_on with | _ z => ?_
    intro hz
    obtain ⟨z', hz', e'⟩ := (Submodule.Quotient.mk_eq_zero K).1 hz
    obtain rfl : z' = z := Subtype.ext e'
    exact (Submodule.Quotient.mk_eq_zero _).2 hz'
  let eτ : (P ⧸ LinearMap.ker π) ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ τ :=
    π.quotKerEquivOfSurjective hπ
  obtain ⟨s, hs⟩ := exists_section_of_maximal hVK hg fun x hx hx0 => by
    refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
    by_contra hy0
    by_cases hgy : g y = 0
    · obtain ⟨z, hz⟩ : ∃ z, ι z = y := by
        obtain ⟨v, rfl⟩ := K.mkQ_surjective y
        exact ⟨Submodule.Quotient.mk ⟨v, hker₁ ▸ (LinearMap.mem_ker.2 hgy)⟩, rfl⟩
      obtain ⟨w, rfl⟩ := eτ.symm.surjective z
      rw [← hz] at hy
      have hw : w ∈ weightSpace D ζ (WeylModule D ζ τ)
          ((fun i => (σ i : ℤ)) + D.weightLattice.rootHom x) :=
        mem_weightSpace_of_map_mem (f := ι ∘ₗ eτ.symm.toLinearMap)
          (hι.comp eτ.symm.injective) hy
      obtain ⟨c, hc, ec⟩ := (isGreatestWeight_weylModule (ζ := ζ) (n := τ) hD).2.2 _
        ((Submodule.ne_bot_iff _).2 ⟨w, hw, fun h => hy0 (by rw [← hz, h, map_zero, map_zero])⟩)
      exact habove ⟨x + c, add_nonneg hx hc, by rw [ec, map_add, add_assoc]⟩
    · obtain ⟨c, hc, ec⟩ := (isGreatestWeight_weylModule (ζ := ζ) (n := σ) hD).2.2 _
        ((Submodule.ne_bot_iff _).2 ⟨_, map_mem_weightSpace g hy, hgy⟩)
      rw [add_assoc, left_eq_add, ← map_add] at ec
      exact hx0 ((add_eq_zero_iff_of_nonneg hx hc).1
        (hD.rootHom_injective (ec.trans (map_zero _).symm))).1
  -- the quotient by the section and by `K` is `W(τ)`
  let q : V →ₗ[LusztigSpecialisation D ζ] (V ⧸ K) ⧸ LinearMap.range s :=
    (LinearMap.range s).mkQ ∘ₗ K.mkQ
  have hbij : Function.Bijective ((LinearMap.range s).mkQ ∘ₗ ι) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
    · induction z using Submodule.Quotient.induction_on with | _ z => ?_
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 hz
      have hgz : g (K.mkQ z.1) = 0 := by
        show π₁ z.1 = 0
        rw [← LinearMap.mem_ker, hker₁]
        exact z.2
      have hw0 : w = 0 := by
        have := LinearMap.congr_fun hs w
        rw [LinearMap.comp_apply, show s w = K.mkQ z.1 from hw, hgz] at this
        exact this.symm
      rw [hw0, map_zero] at hw
      obtain ⟨z', hz', e'⟩ := (Submodule.Quotient.mk_eq_zero K).1 hw.symm
      obtain rfl : z' = z := Subtype.ext e'
      exact (Submodule.Quotient.mk_eq_zero _).2 hz'
    · induction y using Submodule.Quotient.induction_on with | _ y => ?_
      induction y using Submodule.Quotient.induction_on with | _ y => ?_
      have hmem : g (K.mkQ y - s (g (K.mkQ y))) = 0 := by
        rw [map_sub, show g (s (g (K.mkQ y))) = g (K.mkQ y) from LinearMap.congr_fun hs _, sub_self]
      obtain ⟨v, hv⟩ := K.mkQ_surjective (K.mkQ y - s (g (K.mkQ y)))
      rw [← hv] at hmem
      refine ⟨Submodule.Quotient.mk ⟨v, hker₁ ▸ (LinearMap.mem_ker.2 hmem)⟩, ?_⟩
      show (LinearMap.range s).mkQ (K.mkQ v) = _
      rw [hv]
      exact (Submodule.Quotient.eq _).2 ⟨-g (K.mkQ y), by simp⟩
  let π' : V →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ τ :=
    eτ.toLinearMap ∘ₗ (LinearEquiv.ofBijective _ hbij).symm.toLinearMap ∘ₗ q
  refine ⟨τ, π', ⟨η, hη, eη⟩, eτ.surjective.comp
    ((LinearEquiv.ofBijective _ hbij).symm.surjective.comp
      ((Submodule.mkQ_surjective _).comp K.mkQ_surjective)), ?_⟩
  have hker : LinearMap.ker π' = (LinearMap.range s).comap K.mkQ := by
    ext x
    simp only [LinearMap.mem_ker, π', LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, Submodule.mem_comap]
    exact Submodule.Quotient.mk_eq_zero _
  rw [hker]
  let R := (LinearMap.range s).comap K.mkQ
  have hK0 : ∀ x : LinearMap.ker π, K.mkQ (x.1 : V) = 0 := fun x =>
    (Submodule.Quotient.mk_eq_zero K).2 ⟨x.1, x.2, rfl⟩
  have hKR : ∀ x : LinearMap.ker π, (x.1 : V) ∈ R := fun x => by
    rw [Submodule.mem_comap, hK0]
    exact zero_mem _
  let f₁ : LinearMap.ker π →ₗ[LusztigSpecialisation D ζ] R :=
    LinearMap.codRestrict R (P.subtype ∘ₗ (LinearMap.ker π).subtype) hKR
  let g₁ : R →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ σ := g ∘ₗ K.mkQ ∘ₗ R.subtype
  refine HasWeylFiltration.of_exact (f := f₁) (g := g₁)
    (fun x y e => Subtype.ext (Subtype.ext (congrArg (fun z : R => (z : V)) e))) (fun w => ?_)
      (fun y => ?_)
    hK (hasWeylFiltration_weylModule σ)
  · obtain ⟨v, hv⟩ := K.mkQ_surjective (s w)
    have hvR : v ∈ R := by rw [Submodule.mem_comap, hv]; exact ⟨w, rfl⟩
    refine ⟨⟨v, hvR⟩, ?_⟩
    show g (K.mkQ v) = w
    rw [hv]
    exact LinearMap.congr_fun hs w
  · constructor
    · intro hy
      obtain ⟨w, hw⟩ : K.mkQ y.1 ∈ LinearMap.range s := y.2
      have hw0 : w = 0 := by
        have := LinearMap.congr_fun hs w
        rw [LinearMap.comp_apply, hw, show g (K.mkQ y.1) = 0 from hy] at this
        exact this.symm
      rw [hw0, map_zero] at hw
      obtain ⟨z, hz, e'⟩ := (Submodule.Quotient.mk_eq_zero K).1 hw.symm
      exact ⟨⟨z, hz⟩, Subtype.ext e'⟩
    · rintro ⟨x, rfl⟩
      show g (K.mkQ (x.1 : V)) = 0
      rw [hK0, map_zero]

end Canon.LusztigSpecialisation
