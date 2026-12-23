/-
When two module categories M(L, ψ) over Vec_G^ω are equivalent.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.ConjugateAlgebra
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedGroupAlgebraLink
import Canon.TensorCat.GroupTheoretical.Statements

/-!
# When two module categories `M(L, ψ)` are equivalent

* `TensorCat.isRightModuleEquivalent_twistedModuleCat_iff_proved`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology VecG RightAction

universe w

variable {k : Type w} [Field k] {G : Type} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The conjugate cochain is the cochain of the fixed free module. -/
theorem conjugateCochain_eq_conjCochain {L L' : Subgroup G} (ψ : L → L → kˣ) (g : G)
    (hL : L' = L.map (MulAut.conj g⁻¹).toMonoidHom)
    (hL' : L' = L.comap (MulAut.conj g : G →* G)) (a b : L') :
    conjugateCochain ω g ψ hL.le a b =
      IsTwistedGroupAlgebra.conjCochain ω ψ g ⟨a, hL' ▸ a.2⟩ ⟨b, hL' ▸ b.2⟩ := by
  simp only [conjugateCochain, IsTwistedGroupAlgebra.conjCochain, IsTwistedGroupAlgebra.conjElem]
  rw [mul_right_comm (ω.1 _ g _), mul_comm (ω.1 _ g _ * _) (ψ _ _)]

/-- When two module categories `M(L, ψ)` over `Vec_G^ω` are equivalent.

Route: the page gives no proof of the remark, which rests on Example 9.7.2: the simple modules form
a homogeneous `G`-set. Each is free on a line
(`RightAction.IsTwistedGroupAlgebra.exists_iso_free_of_simple`), has a conjugate of `L` as
stabiliser (`RightAction.IsTwistedGroupAlgebra.nonempty_action_iso_iff`) and a cochain on it that is
unique up to coboundaries (`RightAction.IsStableCochain.cohomologous`); an equivalence of module
categories keeps both (`RightAction.IsTwistedGroupAlgebra.exists_conjugate_of_equivalence`). The
converse is left translation by `δ_{g⁻¹}`
(`RightAction.IsTwistedGroupAlgebra.exists_equivalence_of_conjugate`). The algebra form of the
criterion is read off the basis of the conjugate algebra, whose product differs from the conjugate
cochain by a coboundary (`RightAction.IsTwistedGroupAlgebra.conjugate`,
`RightAction.IsTwistedGroupAlgebra.conjugateCochain_mul_algebraShift`,
`RightAction.IsTwistedGroupAlgebra.nonempty_iso_iff`). Departure: the bare substitution of the
remark is replaced by the corrected conjugate cochain. -/
theorem isRightModuleEquivalent_twistedModuleCat_iff_proved {k : Type w} [Field k] [IsAlgClosed k]
    {G : Type} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ)
    (hω : IsNormalizedMulCocycle₃ ω.1) (L : Subgroup G) (ψ : L → L → kˣ)
    (hψ : IsTwistedCochain ω L ψ) (hn : ∀ a : L, ψ 1 a = 1 ∧ ψ a 1 = 1) :
    (∀ g : G, ∃ hg : IsTwistedCochain ω (L.map (MulAut.conj g⁻¹).toMonoidHom)
          (conjugateCochain ω g ψ le_rfl),
        (∀ a : L.map (MulAut.conj g⁻¹).toMonoidHom, conjugateCochain ω g ψ le_rfl 1 a = 1 ∧
            conjugateCochain ω g ψ le_rfl a 1 = 1) ∧
          Nonempty (twistedGroupAlgebra ω (L.map (MulAut.conj g⁻¹).toMonoidHom)
              (conjugateCochain ω g ψ le_rfl) hg ≅
            conjugateAlgebra g (twistedGroupAlgebra ω L ψ hψ)) ∧
          ∀ (φ : L.map (MulAut.conj g⁻¹).toMonoidHom → L.map (MulAut.conj g⁻¹).toMonoidHom → kˣ)
            (hφ : IsTwistedCochain ω (L.map (MulAut.conj g⁻¹).toMonoidHom) φ),
            IsCohomologousCochain (conjugateCochain ω g ψ le_rfl) φ ↔
              Nonempty (twistedGroupAlgebra ω (L.map (MulAut.conj g⁻¹).toMonoidHom) φ hφ ≅
                conjugateAlgebra g (twistedGroupAlgebra ω L ψ hψ))) ∧
      ∀ (L' : Subgroup G) (ψ' : L' → L' → kˣ) (hψ' : IsTwistedCochain ω L' ψ'),
        (∀ a : L', ψ' 1 a = 1 ∧ ψ' a 1 = 1) →
          (IsRightModuleEquivalent k (VecG k ω) (TwistedModuleCat ω L ψ hψ)
              (TwistedModuleCat ω L' ψ' hψ') ↔
            ∃ (g : G) (hL : L' = L.map (MulAut.conj g⁻¹).toMonoidHom),
              IsCohomologousCochain (conjugateCochain ω g ψ hL.le) ψ') := by
  have hA := isTwistedGroupAlgebra_twistedGroupAlgebra ω L ψ hψ
  have hmap : ∀ g : G, L.map (MulAut.conj g⁻¹).toMonoidHom =
      L.comap (MulAut.conj g : G →* G) := fun g => by
    rw [Subgroup.map_equiv_eq_comap_symm']
    congr 1
    ext x
    simp
  constructor
  · intro g
    have hT := hA.conjugate g (L' := L.map (MulAut.conj g⁻¹).toMonoidHom) rfl
    have hg : IsTwistedCochain ω (L.map (MulAut.conj g⁻¹).toMonoidHom)
        (conjugateCochain ω g ψ le_rfl) := isTwistedCochain_conjugateCochain ω g hψ le_rfl
    have hiff : ∀ φ, IsCohomologousCochain (IsTwistedGroupAlgebra.conjugateProductCochain ω g ψ
          (le_refl (L.map (MulAut.conj g⁻¹).toMonoidHom))) φ ↔
        IsCohomologousCochain (conjugateCochain ω g ψ le_rfl) φ := fun φ => by
      have h := IsTwistedGroupAlgebra.conjugateCochain_mul_algebraShift hω ψ g
        (le_refl (L.map (MulAut.conj g⁻¹).toMonoidHom))
      have h' := fun a b => eq_mul_inv_iff_mul_eq.mpr (h a b)
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨fun a => c a * algebraShift ω.1 g a, fun a b => ?_⟩
        calc _ = _ * _ * algebraShift ω.1 g ((a * b : _) : G) := (mul_assoc _ _ _).symm
          _ = _ := by
            rw [hc a b, mul_assoc, h a b]
            simp only [mul_comm, mul_left_comm, mul_assoc]
      · rintro ⟨c, hc⟩
        refine ⟨fun a => c a * (algebraShift ω.1 g a)⁻¹, fun a b => ?_⟩
        calc _ = _ * _ * (algebraShift ω.1 g ((a * b : _) : G))⁻¹ := (mul_assoc _ _ _).symm
          _ = _ := by
            rw [hc a b, h' a b]
            apply Additive.ofMul.injective
            simp only [ofMul_mul, ofMul_inv]
            abel
    refine ⟨hg, fun a => ?_, ?_, fun φ hφ => ?_⟩
    · have h11 : conjugateCochain ω g ψ (le_refl (L.map (MulAut.conj g⁻¹).toMonoidHom)) 1 1 =
          1 := by
        have hψ1 : ∀ (h : (1 : G) ∈ L), ψ ⟨1, h⟩ ⟨1, h⟩ = 1 := fun _ => (hn 1).1
        simp [conjugateCochain, hω.2, hω.map_one_fst, hψ1]
      refine ⟨?_, ?_⟩
      · rw [hg.map_one_left, h11, hω.map_one_fst, inv_one, mul_one]
      · rw [hg.map_one_right, h11, hω.2, one_mul]
    · exact ((isTwistedGroupAlgebra_twistedGroupAlgebra ω _ _ hg).nonempty_iso_iff hω hT).2
        ((hiff _).2 ⟨fun _ => 1, fun a b => by simp⟩)
    · exact ((hiff φ).symm.trans
        ((isTwistedGroupAlgebra_twistedGroupAlgebra ω _ φ hφ).nonempty_iso_iff hω hT).symm)
  · intro L' ψ' hψ' _
    have hA' := isTwistedGroupAlgebra_twistedGroupAlgebra ω L' ψ' hψ'
    constructor
    · rintro ⟨F, hF, hadd, hlin, heq⟩
      obtain ⟨g, hL', c, hc⟩ := hA.exists_conjugate_of_equivalence hω hA' F
      refine ⟨g, hL'.trans (hmap g).symm, c, fun a b => ?_⟩
      rw [conjugateCochain_eq_conjCochain ψ g (hL'.trans (hmap g).symm) hL' a b]
      exact hc a b
    · rintro ⟨g, hL, c, hc⟩
      obtain ⟨F, hF, hadd, hlin, heq⟩ := hA.exists_equivalence_of_conjugate hω hA' g
        (hL.trans (hmap g)) c fun a b => by
          rw [← conjugateCochain_eq_conjCochain ψ g hL (hL.trans (hmap g)) a b]
          exact hc a b
      exact ⟨F, hF, hadd, hlin, heq⟩

end TensorCat
