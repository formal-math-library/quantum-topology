import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.KanFibration
import Canon.PrTensor.Presentation.Proofs.Model4.Small.HoSmall

/-!
# Homotopically small unions of path components

A monomorphism of simplicial sets is the inclusion of a union of path components when maps whose
vertices come from the source factor through it and the two ends of an edge come from the source
together. Such a union of components of a homotopically small simplicial set is homotopically
small. In particular, the homotopy fibre product over the space of invertible arrows of a
simplicial space is homotopically small when the one over the space of all arrows is.

## Main results

* `BraidedDualizability.BrTensModel.Small.IsHoSmall.of_fullSubspace`
* `BraidedDualizability.BrTensModel.Small.IsHoSmall.hoPullback_invSpace`
-/

universe w v

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  HigherCat

namespace BraidedDualizability.BrTensModel.Small

/-- A union of path components of a homotopically small simplicial set is homotopically small. -/
theorem IsHoSmall.of_fullSubspace {P Q : SSet.{v}} (j : P ⟶ Q) [Mono j]
    (hlift : ∀ (M : SSet.{v}) (φ : M ⟶ Q),
      (∀ x : M _⦋0⦌, φ.app _ x ∈ Set.range (j.app (op ⦋0⦌))) → ∃ ψ : M ⟶ P, ψ ≫ j = φ)
    (hedge : ∀ e : Q _⦋1⦌, Q.δ 0 e ∈ Set.range (j.app (op ⦋0⦌)) ↔
      Q.δ 1 e ∈ Set.range (j.app (op ⦋0⦌)))
    (hQ : IsHoSmall.{w} Q) : IsHoSmall.{w} P := by
  rw [isHoSmall_iff] at hQ ⊢
  intro n b
  obtain ⟨S, hS, hSb, hSmeet⟩ := hQ n (b ≫ j)
  refine ⟨{σ | σ ≫ j ∈ S}, ?_, fun σ hσ => ?_, fun τ hτ => ?_⟩
  · exact small_of_injective (f := fun σ : {σ : (Δ[n] : SSet.{v}) ⟶ P // σ ≫ j ∈ S} =>
      (⟨σ.1 ≫ j, σ.2⟩ : S)) fun σ σ' h =>
        Subtype.ext ((cancel_mono j).1 (congrArg Subtype.val h))
  · rw [← cancel_mono j, Category.assoc]
    exact hSb _ hσ
  obtain ⟨σ, hσ, H, h₀, h₁, hH⟩ := hSmeet (τ ≫ j) (by rw [← Category.assoc, hτ])
  have start : ∀ q : (Δ[n] : SSet.{v}) _⦋0⦌,
      H.app _ (q, SSet.stdSimplex.obj₀Equiv.symm 1) ∈ Set.range (j.app (op ⦋0⦌)) :=
    fun q => ⟨τ.app _ q, (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) q).symm⟩
  obtain ⟨ρ, hρ⟩ := hlift _ H (fun x => by
    obtain ⟨p, e⟩ := x
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective e
    fin_cases i
    · let c : (Δ[n] ⊗ Δ[1] : SSet.{v}) _⦋1⦌ :=
        ((Δ[n] : SSet.{v}).σ 0 p, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hc₁ : (Δ[n] ⊗ Δ[1] : SSet.{v}).δ 1 c = (p, SSet.stdSimplex.obj₀Equiv.symm 0) := by
        refine Eq.trans (b := ((Δ[n] : SSet.{v}).δ 1 ((Δ[n] : SSet.{v}).σ 0 p),
          (Δ[1] : SSet.{v}).δ 1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) rfl ?_
        rw [show (Δ[n] : SSet.{v}).δ 1 ((Δ[n] : SSet.{v}).σ 0 p) = p from
          ConcreteCategory.congr_hom ((Δ[n] : SSet.{v}).δ_comp_σ_succ (i := 0)) p]
        refine congrArg (p, ·) ?_
        ext i
        fin_cases i
        rfl
      have hc₀ : (Δ[n] ⊗ Δ[1] : SSet.{v}).δ 0 c = (p, SSet.stdSimplex.obj₀Equiv.symm 1) := by
        refine Eq.trans (b := ((Δ[n] : SSet.{v}).δ 0 ((Δ[n] : SSet.{v}).σ 0 p),
          (Δ[1] : SSet.{v}).δ 0 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) rfl ?_
        rw [show (Δ[n] : SSet.{v}).δ 0 ((Δ[n] : SSet.{v}).σ 0 p) = p from
          ConcreteCategory.congr_hom ((Δ[n] : SSet.{v}).δ_comp_σ_self (i := 0)) p]
        refine congrArg (p, ·) ?_
        ext i
        fin_cases i
        rfl
      have hn : ∀ i, Q.δ i (H.app _ c) = H.app _ ((Δ[n] ⊗ Δ[1] : SSet.{v}).δ i c) := fun i =>
        (NatTrans.naturality_apply H (SimplexCategory.δ i).op c).symm
      have h := (hedge (H.app _ c)).1 (by rw [hn, hc₀]; exact start p)
      rw [hn, hc₁] at h
      exact h
    · exact start p)
  refine ⟨SSet.ι₀ ≫ ρ, ?_, ρ, rfl, ?_, ?_⟩
  · change _ ≫ j ∈ S
    rw [Category.assoc, hρ, h₀]
    exact hσ
  · rw [← cancel_mono j, Category.assoc, hρ, h₁]
  · rw [← cancel_mono j, Category.assoc, hρ, hH]
    simp [h₀, hρ]

/-- The homotopy fibre product over the space of invertible arrows of a simplicial space with Kan
levels is homotopically small when the one over the space of all arrows is. -/
theorem IsHoSmall.hoPullback_invSpace {V : SimplicialObject SSet.{v}}
    (hV : ∀ m : ℕ, SSet.KanComplex (V _⦋m⦌)) {Y Z : SSet.{v}} (f : V _⦋1⦌ ⟶ Z) (g : Y ⟶ Z)
    (h : IsHoSmall.{w} (hoPullback f g)) :
    IsHoSmall.{w} (hoPullback ((invSpace V).ι ≫ f) g) := by
  let j := hoPullback.map (f := (invSpace V).ι ≫ f) (g := g) (f' := f) (g' := g)
    (invSpace V).ι (𝟙 Y) (𝟙 Z) (by simp) (by simp)
  have sq : IsPullback j (hoPullback.fst _ g) (hoPullback.fst f g) (invSpace V).ι :=
    isPullback_hoPullback_map_fst _ f g
  have : Mono j := ⟨fun a b hab => sq.hom_ext hab ((cancel_mono (invSpace V).ι).1
    (by rw [Category.assoc, Category.assoc, ← sq.w, reassoc_of% hab]))⟩
  have range : ∀ x, x ∈ Set.range (j.app (op ⦋0⦌)) ↔
      IsInvertible V ((hoPullback.fst f g).app _ x) := fun x => by
    constructor
    · rintro ⟨y, rfl⟩
      rw [show (hoPullback.fst f g).app _ (j.app _ y) =
        (invSpace V).ι.app _ ((hoPullback.fst _ g).app _ y) from
          ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) y]
      exact isInvertible_of_mem_invSpace ((hoPullback.fst _ g).app _ y).2
    · intro hx
      have hr := range_le_invSpace ((SSet.const x : Δ[0] ⟶ _) ≫ hoPullback.fst f g)
        (fun t => by
          rw [SSet.const_comp]
          convert hx using 1
          rw [SSet.const_app]
          exact ConcreteCategory.congr_hom ((congrArg (V _⦋1⦌).map
            (Subsingleton.elim _ (𝟙 _))).trans ((V _⦋1⦌).map_id _)) _)
      refine ⟨SSet.yonedaEquiv (sq.lift (SSet.const x) (SSet.Subcomplex.lift _ hr)
        (SSet.Subcomplex.lift_ι _ _).symm), ?_⟩
      rw [← SSet.yonedaEquiv_comp, sq.lift_fst, SSet.yonedaEquiv_const]
  refine h.of_fullSubspace j (fun M φ hφ => ?_) (fun e => ?_)
  · have hr := range_le_invSpace (φ ≫ hoPullback.fst f g) fun t => (range _).1 (hφ t)
    exact ⟨sq.lift φ (SSet.Subcomplex.lift _ hr) (SSet.Subcomplex.lift_ι _ _).symm,
      sq.lift_fst _ _ _⟩
  · rw [range, range]
    refine isInvertible_congr_of_π₀_mk_eq hV ?_
    have hn : ∀ i, (hoPullback.fst f g).app _ ((hoPullback f g).δ i e) =
        (V _⦋1⦌).δ i ((hoPullback.fst f g).app _ e) := fun i =>
      NatTrans.naturality_apply (hoPullback.fst f g) (SimplexCategory.δ i).op e
    rw [hn, hn]
    exact (SSet.π₀.sound (SSet.Edge.mk' ((hoPullback.fst f g).app _ e))).symm

end BraidedDualizability.BrTensModel.Small
