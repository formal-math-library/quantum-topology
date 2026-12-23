import Canon.QT.Witnesses.CategoryTheory.Monoidal.Fusion.CrossedBraided
import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided.TiedGrading

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open TannakaDuality.FiniteGroup

noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.CrossedBraided

open _root_.CategoryTheory.BraidedCategory
open _root_.CategoryTheory.BraidedCategory.Deequivariantization

/-- `(a, b) ↦ (1 ↦ a, u ↦ b)`. -/
def pairToFunLin : (ℂ × ℂ) →ₗ[ℂ] (Z2 → ℂ) where
  toFun x t := if t = 1 then x.1 else x.2
  map_add' x y := by
    funext t
    by_cases ht : t = 1
    · simp only [ht, if_true, Prod.fst_add, Pi.add_apply]
    · simp only [ht, if_false, Prod.snd_add, Pi.add_apply]
  map_smul' c x := by
    funext t
    by_cases ht : t = 1
    · simp only [ht, if_true, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]
    · simp only [ht, if_false, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]

/-- `f ↦ (f 1, f u)`. -/
def funToPairLin : (Z2 → ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun f := (f 1, f gen)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pairToFunLin_one (x : ℂ × ℂ) : pairToFunLin x 1 = x.1 := by
  change (if (1 : Z2) = 1 then x.1 else x.2) = x.1
  rw [if_pos rfl]

theorem pairToFunLin_gen (x : ℂ × ℂ) : pairToFunLin x gen = x.2 := by
  change (if gen = 1 then x.1 else x.2) = x.2
  rw [if_neg gen_ne_one]

theorem pairToFunLin_apply (x : ℂ × ℂ) (t : Z2) :
    pairToFunLin x t = if t = 1 then x.1 else x.2 := rfl

/-- The algebra isomorphism `Fun(ℤ/2) ≅ rightFDRep` in `Rep(ℤ/2)`. -/
def funIso : funA ≅ rightFDRep (k := ℂ) (G := Z2) where
  hom := mkHom pairToFunLin (fun x => by
    funext t
    change pairToFunLin (swapRep ℂ gen x) t = pairToFunLin x (t * gen)
    rw [swapRep_gen]
    rcases z2_cases t with rfl | rfl
    · rw [_root_.one_mul, pairToFunLin_one, pairToFunLin_gen]
    · rw [gen_mul_gen, pairToFunLin_one, pairToFunLin_gen])
  inv := mkHom funToPairLin (fun f => by
    change ((f : Z2 → ℂ) (1 * gen), (f : Z2 → ℂ) (gen * gen)) = swapRep ℂ gen (f 1, f gen)
    rw [swapRep_gen, _root_.one_mul, gen_mul_gen])
  hom_inv_id := hom_ext' fun x => by
    change (pairToFunLin x 1, pairToFunLin x gen) = x
    rw [pairToFunLin_one, pairToFunLin_gen]
  inv_hom_id := hom_ext' fun f => by
    funext t
    change pairToFunLin ((f : Z2 → ℂ) 1, (f : Z2 → ℂ) gen) t = (f : Z2 → ℂ) t
    rcases z2_cases t with rfl | rfl
    · rw [pairToFunLin_one]
    · rw [pairToFunLin_gen]

theorem funIso_hom_apply (x : ℂ × ℂ) :
    (funIso.hom.hom.hom.hom x : Z2 → ℂ) = pairToFunLin x := rfl

/-- The translation action is tied: `funIso` is an algebra isomorphism carrying the swap `σ_g`
to the left translation `L_g`. -/
theorem funAlg_tied : IsTranslationTied (𝟭 (FDRep ℂ Z2)) funA funAlg.σ :=
  ⟨funIso, tensor_ext fun (x y : ℂ × ℂ) => by
    funext t
    change pairToFunLin (x * y) t = pairToFunLin x t * pairToFunLin y t
    rcases z2_cases t with rfl | rfl
    · rw [pairToFunLin_one, pairToFunLin_one, pairToFunLin_one]
      rfl
    · rw [pairToFunLin_gen, pairToFunLin_gen, pairToFunLin_gen]
      rfl,
    fun g => hom_ext' fun x => by
      funext t
      change pairToFunLin (swapRep ℂ g x) t = pairToFunLin x (g⁻¹ * t)
      rcases z2_cases g with rfl | rfl
      · rw [swapRep_one, inv_one, _root_.one_mul]
      · rw [swapRep_gen, z2_inv]
        rcases z2_cases t with rfl | rfl
        · rw [_root_.mul_one, pairToFunLin_one, pairToFunLin_gen]
        · rw [gen_mul_gen, pairToFunLin_one, pairToFunLin_gen]⟩

/-- The tied Tannakian grading of `Rep(ℤ/2)_{ℤ/2} ≃ Vec` on the model `Vec_fd`: the witness
page's `pairTannakianGrading`, whose translation action is tied by `funIso`. -/
def pairTiedTannakianGrading : TiedTannakianGrading funAlg (FGModuleCat.{0} ℂ) where
  toTannakianGrading := pairTannakianGrading
  tied := funAlg_tied

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.CrossedBraided

end
