/-
Restriction of representations along the quantum Frobenius homomorphism.
-/
import Canon.QuantumGroup.ClassicalRep
import Canon.QuantumGroup.FrobeniusRoot
import Canon.QuantumGroup.LusztigRepLocallyFinite
import Canon.Lemmas.QuantumGroup.FrobeniusPullback
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.Existence

/-!
# The pull-back along the quantum Frobenius homomorphism

Composing the action with Lusztig's quantum Frobenius homomorphism turns a representation of a
connected reductive group into an object of `Rep_q(G)`; this is the functor
`QuantumGroup.ReductiveDatum.frobeniusPullback`.  It needs only that the order of `q` is allowed:
that `Fr` then has its two laws is
`QuantumGroup.ReductiveDatum.isQuantumFrobenius_restrictedFrobenius`.
-/

open CategoryTheory

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

namespace ReductiveDatum

open IsQuantumFrobenius

variable (hq : G.IsFrobeniusOrder q)

/-- On a module pulled back along `Fr` the element `K_μ` multiplies degree `x` by `q^⟨x, μ⟩`. -/
theorem pullback_K_apply_weight (V : ClassicalRep G ℂ) (μ : Λ →+ ℤ) (x : Λ) (v : V.V)
    (hv : v ∈ IsQuantumFrobenius.pullbackWeight q V.ρ x) :
    V.ρ (G.restrictedFrobenius q (RestrictedUq.K G.latticeDatum ℂ q μ)) v =
      ((q ^ μ x : ℂˣ) : ℂ) • v := by
  refine IsQuantumFrobenius.pullbackWeight_induction V.ρ
    (P := LinearMap.eqLocus (V.ρ (G.restrictedFrobenius q (RestrictedUq.K G.latticeDatum ℂ q μ)))
      (((q ^ μ x : ℂˣ) : ℂ) • (LinearMap.id : V.V →ₗ[ℂ] V.V))) hv fun y hy w _ => ?_
  change V.ρ _ w = ((q ^ μ x : ℂˣ) : ℂ) • w
  rw [IsQuantumFrobenius.pullback_K_apply, ← hy, map_nsmul, nsmul_eq_mul, zpow_mul,
    zpow_natCast, pow_orderOf_eq_one, one_zpow, Units.val_one, one_smul]

/-- The module of `V` with `u` acting as `Fr u`, weight `y` in degree `ℓ y`. -/
def frobeniusPullbackRep (V : ClassicalRep G ℂ) : LusztigRep G ℂ q where
  V := V.V
  ρ := (V.ρ.comp (G.lusztigFrobenius q).toAlgHom).comp
    (LusztigUq.ofRestrictedAlgHom G.latticeDatum q)
  weight x := ⨆ (y : Λ) (_ : orderOf q • y = x), envelopingAlgebra.weightSpace G ℂ V.ρ y
  iSupIndep_weight := iSupIndep_pullbackWeight hq V.ρ
  iSup_weight := iSup_pullbackWeight V.ρ V.iSup_weightSpace
  K_apply := pullback_K_apply_weight V
  kBinomial_apply i c t _ _ :=
    (isQuantumFrobenius_restrictedFrobenius hq).kBinomial_apply_of_mem_pullbackWeight hq V.ρ i c t
  E_mem i r _ _ := (isQuantumFrobenius_restrictedFrobenius hq).E_mem_pullbackWeight hq V.ρ i r
  F_mem i r _ _ := (isQuantumFrobenius_restrictedFrobenius hq).F_mem_pullbackWeight hq V.ρ i r
  finite_E := (isQuantumFrobenius_restrictedFrobenius hq).finite_pullback_E hq V.ρ V.locallyFinite
    V.iSup_weightSpace
  finite_F := (isQuantumFrobenius_restrictedFrobenius hq).finite_pullback_F hq V.ρ V.locallyFinite
    V.iSup_weightSpace

/-- A pulled back object is locally finite-dimensional. -/
theorem isLocallyFiniteDim_pullback (V : ClassicalRep G ℂ) :
    LusztigRep.isLocallyFiniteDim G ℂ q (frobeniusPullbackRep hq V) := fun v => by
  obtain ⟨N, hv, hN, hρ⟩ := V.locallyFinite v
  exact ⟨N, hv, hN, fun a => hρ _,
    IsQuantumFrobenius.le_iSup_inf_pullbackWeight V.ρ V.iSup_weightSpace N hρ⟩

/-- **The pull-back functor** `Fr^* : Rep(G) → Rep_q(G)`: the restriction of the action along
the quantum Frobenius homomorphism.  The vector space and the maps stay, `u` acts as `Fr u`, and
a vector of weight `y` gets degree `ℓ y`.

See more: ganev-jordan-safronov p.7
Convention: the functor `Fr^*` of the passage, without its braiding; that `Fr` has its two laws at every allowed order is Lusztig's theorem, proved in the library; the degree, which `Rep_q(G)` records, is `ℓ` times the weight. -/
def frobeniusPullback : ClassicalRep G ℂ ⥤ LocallyFiniteLusztigRep G ℂ q where
  obj V := ⟨frobeniusPullbackRep hq V, isLocallyFiniteDim_pullback hq V⟩
  map f := ObjectProperty.homMk ⟨f.1, fun _ => f.2 _,
    fun _ _ hv => IsQuantumFrobenius.map_mem_pullbackWeight _ f.2 hv⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end ReductiveDatum

end QuantumGroup

end
