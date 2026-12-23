import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.OfModel.Circle
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.OfModel.Saddle
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.OfModel.SaddleFlip
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Frobenius

/-!
# The Frobenius structure of the Morse cells of a stellar algebra

Morse cells on the elbows of a stellar algebra which satisfy the Morse relations, the flip of the
cusps and the compatibility of the cap with the twists are those of a unique separable symmetric
Frobenius structure compatible with the stellar structure.
-/

universe u

namespace Canon.StellarStructure

open CategoryTheory Bicategory Alg2 Bord2
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k} (S : StellarStructure A)

/-- A tensor whose window fixes every element of the context has window the unit. -/
lemma eq_one_of_lact_eq {w : A} (h : ∀ m, lact S.context.hom (opLin A w) m = m) : w = 1 := by
  apply (opLin A).injective
  suffices hb : ∀ b, opLin A w * b = b from ((mul_one _).symm.trans (hb 1)).trans rfl
  intro b
  induction b using counitPairing_induction S.context with
  | zero => simp
  | pairing m n => rw [← counitPairing_lact, h]
  | add x y hx hy => rw [mul_add, hx, hy]

/-- A window makes a bicentral tensor separable. -/
lemma isSeparableAlgebra_of_sandwich {e : A ⊗[k] A} (he : IsCentralTensor k e) {z : A}
    (hz : sandwich e z = 1) : IsSeparableAlgebra k A := by
  refine ⟨((1 : A) ⊗ₜ[k] z) * e, fun w => ?_, ?_⟩
  · rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      show (w ⊗ₜ[k] z : A ⊗[k] A) = ((1 : A) ⊗ₜ[k] z) * (w ⊗ₜ[k] (1 : A)) by simp, mul_assoc,
      he w, mul_assoc]
  · refine Eq.trans ?_ hz
    clear he hz
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [sandwich_tmul]
    | add p q hp hq => simp only [mul_add, map_add, LinearMap.add_apply, hp, hq]

variable (d : ElbowCells A A (evMor S.context) (coevMor S.context) (evMor S.context)
  (coevMor S.context))

set_option maxHeartbeats 1600000 in
-- The cells with the saddle replaced are compared with the given ones.
/-- Morse cells with the relations come from a separable symmetric Frobenius structure compatible
with the stellar structure. -/
theorem exists_stellarFrobenius
    (hcap : coevMor S.context ◁ S.evTwistIso.inv ≫ d.cap =
      (α_ (coevMor S.context) (braiding A A) (evMor S.context)).inv ≫
        S.coevTwistIso.inv ▷ evMor S.context ≫ d.cap)
    (hsc : d.saddleCap = 𝟙 (coevMor S.context)) (hscEv : d.saddleCapEv = 𝟙 (evMor S.context))
    (hcsEv : d.cupSaddleEv = 𝟙 (evMor S.context))
    (hs : d.saddle'.inv = d.saddle.inv) (hfst : d.cuspFst.hom = S.cuspIso.hom)
    (hrefl : d.cuspFst'.inv = S.cuspReflIso.inv)
    (hflip : d.flipCuspSaddle = d.flipSaddleCusp) :
    ∃ (F : FrobeniusTriple k A) (hF : F.IsSymmetric),
      IsSeparableAlgebra k A ∧ S.IsCompatible F ∧ d.cap = capHom S.context hF ∧
        d.saddle.hom = saddleHom S.context (F.isBicentralTensor hF) ∧
        d.saddle.inv = saddleInv S.context (F.isBicentralTensor hF) ∧
        ∀ z, exchangeSandwich F.copairing z = 1 → d.cup = cupHom S.context z := by
  have hinv : ∀ n m, capTrace S.context d.cap ((opLin A).symm (counitPairing S.context m n)) =
      capTrace S.context d.cap (unitPairing S.context n m) :=
    fun n m => S.capTrace_counitPairing_eq d.cap hcap n m
  have hc := S.eq_capHom d.cap hcap
  obtain ⟨F, hF, hl, hsi⟩ := exists_saddleInv_eq S.context d
    (isSymmetricTrace_capTrace S.context d.cap) hinv hc hsc hscEv
  have hc' : d.cap = capHom S.context hF := by
    refine hc.trans (hom₂_ext fun x => ?_)
    induction x using cmk_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
    | tmul m n =>
      obtain ⟨m, rfl⟩ := (evElt S.context).surjective m
      obtain ⟨n, rfl⟩ := (coevElt S.context).surjective n
      exact ((app_capHom _ _ m n).trans (LinearMap.congr_fun hl _).symm).trans
        (app_capHom _ _ m n).symm
  let d' : ElbowCells A A (evMor S.context) (coevMor S.context) (evMor S.context)
      (coevMor S.context) :=
    { d with saddle := (saddleHom S.context (F.isBicentralTensor hF), d.saddle.inv) }
  have hinvF : ∀ n m, F.counit ((opLin A).symm (counitPairing S.context m n)) =
      F.counit (unitPairing S.context n m) := fun n m => by rw [hl]; exact hinv n m
  have hsh : d.saddle.hom = saddleHom S.context (F.isBicentralTensor hF) :=
    S.saddle_eq_of_flipCuspSaddle_eq d d' hrefl hrefl (hflip.trans
      (S.flipCuspSaddle_eq d' F hF hinvF rfl (hs.trans hsi) hfst hrefl).symm)
  obtain ⟨z, hz⟩ := exists_eq_cupHom S.context d.cup
  have hwin : sandwich F.copairing z = 1 := S.eq_one_of_lact_eq fun m =>
    (evElt S.context).injective ((app_cupSaddleEv S.context (F.isBicentralTensor hF) d hsh hz
      m).symm.trans ((congrArg (fun φ => app φ (evElt S.context m)) hcsEv).trans (app_id _)))
  refine ⟨F, hF, isSeparableAlgebra_of_sandwich F.central hwin, fun n m => ?_, hc', hsh, hsi,
    fun z' hz' => hz.trans (cupHom_congr S.context hwin hz').symm⟩
  rw [hl]
  exact S.capTrace_flipInv d.cap hcap n m

end Canon.StellarStructure
