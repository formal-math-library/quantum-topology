import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Restriction
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Category

/-!
# Subrepresentations as weight representations

A subrepresentation of a weight representation over a principal ideal domain is itself a weight
representation. Over a field, in finite type and off roots of unity, its inclusion has a left
inverse, so every subrepresentation
gives an idempotent endomorphism that factors through it.

## Main definitions

* `Canon.WeightRepresentation.Subrepresentation.toRepresentation`: it as a weight representation.
* `Canon.WeightRepresentation.Subrepresentation.incl`: the inclusion.

## Main results

* `Canon.WeightRepresentation.Subrepresentation.exists_leftInverse_incl`.
-/

noncomputable section

open CategoryTheory

namespace Canon.WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}

section Domain

variable {S : Type u} [CommRing S] {q : Sˣ} {V : WeightRepresentation R q}

/-- The quantum Serre expression of restricted operators is the restriction of theirs. -/
theorem coe_quantumSerre_restrict {W : Submodule S V.space} (T : I → Module.End S V.space)
    (hT : ∀ i, ∀ x ∈ W, T i x ∈ W) (i j : I) (x : W) :
    (D.quantumSerre q (fun l => (T l).restrict (hT l)) i j x : V.space) =
      D.quantumSerre q T i j x := by
  have hpow : ∀ (n : ℕ) (y : W),
      ((((T i).restrict (hT i)) ^ n) y : V.space) = (T i ^ n) (y : V.space) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih y]
      rfl
  simp [CartanDatum.quantumSerre, hpow]

namespace Subrepresentation

variable (U : V.Subrepresentation)

/-- The weight spaces of a subrepresentation cover it. -/
theorem mem_iSup_comap_weightSpace (x : U.toSubmodule) :
    x ∈ ⨆ μ, (V.weightSpace μ).comap U.toSubmodule.subtype := by
  classical
  obtain ⟨s, hs⟩ := V.exists_weights
  have hx : x = ∑ μ ∈ s, (⟨V.weightProj μ x, U.weightProj_mem' μ x x.2⟩ : U.toSubmodule) := by
    refine Subtype.ext ?_
    have h := LinearMap.congr_fun (V.sum_weightProj hs) (x : V.space)
    simp only [LinearMap.sum_apply, Module.End.one_apply] at h
    rw [Submodule.coe_sum]
    exact h.symm
  rw [hx]
  exact Submodule.sum_mem _ fun μ _ => Submodule.mem_iSup_of_mem μ (V.weightProj_mem μ
    (x : V.space))

variable [IsDomain S] [IsPrincipalIdealRing S]

/-- A subrepresentation as a weight representation. -/
@[reducible]
def toRepresentation : WeightRepresentation R q where
  space := U.toSubmodule
  weightSpace μ := (V.weightSpace μ).comap U.toSubmodule.subtype
  weightSpace_indep := iSupIndep_def.2 fun μ => Submodule.disjoint_def.2 fun x hx hx' =>
    Subtype.ext <| Submodule.disjoint_def.1 (iSupIndep_def.1 V.weightSpace_indep μ) (x : V.space)
      hx ((iSup₂_le fun ν hν y hy => Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν hy) :
        ⨆ (ν) (_ : ν ≠ μ), (V.weightSpace ν).comap U.toSubmodule.subtype ≤
          (⨆ (ν) (_ : ν ≠ μ), V.weightSpace ν).comap U.toSubmodule.subtype) hx')
  iSup_weightSpace := eq_top_iff.2 fun x _ => U.mem_iSup_comap_weightSpace x
  E i := (V.E i).restrict (U.E_mem' i)
  F i := (V.F i).restrict (U.F_mem' i)
  E_mem i μ x hx := V.E_mem i μ x hx
  F_mem i μ x hx := V.F_mem i μ x hx
  E_F_self i μ x hx := Subtype.ext (V.E_F_self i μ x hx)
  E_F_ne i j h := LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun (V.E_F_ne i j h) (x : V.space))
  serre_E i j h := LinearMap.ext fun x => Subtype.ext <| by
    rw [coe_quantumSerre_restrict V.E U.E_mem' i j x]
    exact LinearMap.congr_fun (V.serre_E i j h) (x : V.space)
  serre_F i j h := LinearMap.ext fun x => Subtype.ext <| by
    rw [coe_quantumSerre_restrict V.F U.F_mem' i j x]
    exact LinearMap.congr_fun (V.serre_F i j h) (x : V.space)

/-- The inclusion of a subrepresentation. -/
def incl : U.toRepresentation ⟶ V where
  toLinearMap := U.toSubmodule.subtype
  map_mem _ _ hx := hx
  comm_E _ _ := rfl
  comm_F _ _ := rfl

@[simp]
theorem incl_apply (x : U.toRepresentation.space) : U.incl.toLinearMap x = (x : V.space) := rfl

end Subrepresentation

end Domain

namespace Subrepresentation

variable {K : Type u} [Field K] {q : Kˣ} {V : WeightRepresentation R q} (U : V.Subrepresentation)

/-- In finite type and off roots of unity the inclusion of a subrepresentation splits. -/
theorem exists_leftInverse_incl (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    ∃ p : V ⟶ U.toRepresentation, U.incl ≫ p = 𝟙 _ := by
  obtain ⟨e, he, hid⟩ := U.exists_retraction hD hq
  exact ⟨⟨e.toLinearMap.codRestrict U.toSubmodule he, fun μ x hx => e.map_mem μ x hx,
    fun i x => Subtype.ext (e.comm_E i x), fun i x => Subtype.ext (e.comm_F i x)⟩,
    hom_ext (LinearMap.ext fun x => Subtype.ext (hid _ x.2))⟩

end Subrepresentation

end Canon.WeightRepresentation
