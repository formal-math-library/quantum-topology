/-
Twists act on the classes of loops by transvections of the linking pairing.
-/
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.LinkMatrix
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.WordMatrix
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop

/-!
# Twists as transvections

A map of the surface pushes the classes of loops forward. The twist along a band is the
transvection of the core by the skew part of the linking pairing, with the sign of the letter.

## Main definitions

* `StableMappingClass.pushClass φ`: the image of classes under a continuous map.

## Main results

* `StableMappingClass.pushClass_twist`: the transvection;
* `StableMappingClass.pushClass_twist_sum`: the transvection on combinations of a family.
-/

noncomputable section

open Set Function Matrix
open scoped Manifold ContDiff

namespace StableMappingClass

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The class of every loop is that of some smooth loop. -/
theorem exists_smoothLoop_toClass_eq {γ : ℝ → F} (hγ : IsLoop γ) :
    ∃ δ : SmoothLoop F, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ δ.toFun ∧ δ.toClass = loopClass hγ := by
  let p : Path (γ 0) (γ 0) :=
    ⟨⟨fun t => γ t, hγ.continuous.comp continuous_subtype_val⟩, rfl, by simpa using hγ.periodic 0⟩
  obtain ⟨f, r, H, hf, hfp, -, -, hper, h0, h1, -⟩ :=
    Canon.Skein.exists_smooth_loop_homotopy (I := 𝓡 2) p
  have e : (fun t => H (0, t)) = γ := funext fun t => by
    rw [h0, Path.extend_apply _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩]
    show γ (Int.fract t) = γ t
    simpa using hγ.periodic.sub_int_mul_eq ⌊t⌋ (x := t)
  refine ⟨⟨f, hf.of_le (by simp), hfp⟩, hf, DFunLike.ext _ _ fun h => ?_⟩
  show winding h f = winding h γ
  rw [← e, show f = fun t => H (1, t) from funext fun t => (h1 t).symm]
  exact (winding_eq_of_homotopy (Γ := fun s t => H (s, t)) H.continuous (fun s t => hper s t)
    h).symm

/-- The class of every loop lies in the lattice. -/
theorem IsLoop.loopClass_mem {γ : ℝ → F} (hγ : IsLoop γ) : loopClass hγ ∈ loopLattice F := by
  obtain ⟨δ, -, hδ⟩ := exists_smoothLoop_toClass_eq hγ
  exact hδ ▸ δ.latticeClass.2

/-- The class of a loop in the lattice. -/
def IsLoop.latticeClass {γ : ℝ → F} (hγ : IsLoop γ) : loopLattice F :=
  ⟨loopClass hγ, hγ.loopClass_mem⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] in
/-- Functionals are pushed forward by composing with a pull-back. -/
def pullTurn (φ : C(F, F)) : C(F, AddCircle (1 : ℝ)) →+ C(F, AddCircle (1 : ℝ)) :=
  AddMonoidHom.mk' (fun h => h.comp φ) fun _ _ => rfl

/-- A continuous map pushes the lattice into itself. -/
theorem comp_pullTurn_mem (φ : C(F, F)) (x : loopLattice F) :
    (x : C(F, AddCircle (1 : ℝ)) →+ ℤ).comp (pullTurn φ) ∈ loopLattice F := by
  obtain ⟨_, n, rfl⟩ := x
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, AddMonoidHom.add_comp] at *
    exact add_mem hf hg
  | single γ k =>
    have h : classSum (Finsupp.single γ k) = k • γ.toClass := by simp [classSum]
    simp only [h, AddMonoidHom.smul_comp]
    exact zsmul_mem ((γ.isLoop.map φ.continuous).loopClass_mem : _ ∈ loopLattice F) k

/-- The image of classes under a continuous map. -/
def pushClass (φ : C(F, F)) : loopLattice F →+ loopLattice F :=
  AddMonoidHom.mk' (fun x => ⟨_, comp_pullTurn_mem φ x⟩) fun _ _ =>
    Subtype.ext (AddMonoidHom.add_comp _ _ _)

variable [T2Space F] (c : Canon.LayerCollar F) (b : Canon.SignedBand F)

/-- **A twist is a transvection.** It adds to a class its skew pairing with the core, in the
sense of the letter, times the core. -/
theorem pushClass_twist (x : loopLattice F) :
    pushClass ⟨b.twist, b.twist.contMDiff.continuous⟩ x = x +
      ((letterSign c b : ℤ) * (levelPairing c x (coreLoop b).latticeClass -
        levelPairing c (coreLoop b).latticeClass x)) • (coreLoop b).latticeClass := by
  let B := (coreLoop b).latticeClass
  let d : loopLattice F →+ ℤ := (levelPairing c).flip B - levelPairing c B
  let R : loopLattice F →+ loopLattice F :=
    AddMonoidHom.id _ + (zmultiplesHom _ B).comp ((letterSign c b : ℤ) • d)
  suffices h : pushClass ⟨b.twist, b.twist.contMDiff.continuous⟩ = R by
    rw [h]
    simp [R, d, B, mul_sub, sub_smul]
  refine loopLattice_hom_ext fun γ => Subtype.ext (DFunLike.ext _ _ fun h => ?_)
  have hs : ((bandHand c b : ℤ) : ℤ) * (bandHand c b : ℤ) = 1 := by simp [← Units.val_mul]
  show winding h (b.twist ∘ γ.toFun) = _
  rw [winding_comp_twist b h γ.isLoop]
  simp only [R, d, B, AddMonoidHom.add_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
    zmultiplesHom_apply, AddMonoidHom.smul_apply, AddMonoidHom.sub_apply, AddMonoidHom.flip_apply,
    smul_eq_mul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul,
    levelPairing_sub_levelPairing c b (bandHand_pos c b) γ, letterSign, Units.val_mul]
  show _ = winding h γ.toFun + _ * winding h (fun t => b.band (t, 0))
  linear_combination (-((b.sign : ℤ) * winding h (fun t => b.band (t, 0)) *
    winding (bandTurn b) γ.toFun)) * hs

variable {m : Type*} [Fintype m] [DecidableEq m] (e : m → loopLattice F) {S : Matrix m m ℤ}
  (hS : ∀ a b, S a b = levelPairing c (e a) (e b))

include hS in
/-- A twist whose core is a combination of a family acts on combinations by a transvection. -/
theorem pushClass_twist_sum {v : m → ℤ} (hb : (coreLoop b).latticeClass = ∑ a, v a • e a)
    (x : m → ℤ) :
    pushClass ⟨b.twist, b.twist.contMDiff.continuous⟩ (∑ a, x a • e a) =
      ∑ a, ((1 - (letterSign c b : ℤ) • vecMulVec v (v ᵥ* (S - Sᵀ))) *ᵥ x) a • e a := by
  have hV : ∀ p q : m → ℤ, levelPairing c (∑ a, p a • e a) (∑ a, q a • e a) = p ⬝ᵥ S *ᵥ q := by
    intro p q
    simp only [map_sum, map_zsmul, AddMonoidHom.coe_finsetSum, Finset.sum_apply,
      AddMonoidHom.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, hS]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hk : levelPairing c (∑ a, x a • e a) (coreLoop b).latticeClass -
      levelPairing c (coreLoop b).latticeClass (∑ a, x a • e a) =
        -((v ᵥ* (S - Sᵀ)) ⬝ᵥ x) := by
    rw [hb, hV, hV, vecMul_sub, sub_dotProduct, vecMul_transpose, ← dotProduct_mulVec,
      dotProduct_comm (S *ᵥ v) x]
    ring
  rw [pushClass_twist c b, hk, hb, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, ← add_smul, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  congr 1
  simp
  ring

end StableMappingClass
