import Canon.Other.Proofs.Lemmas.Category.Modular.GaussOrder
import Canon.Other.Proofs.Lemmas.Category.Modular.HandleLoop
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuotientMultiplicity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertModel.Pieces

/-!
# The value of a handle

In a modular category a pair of strands making Borromean rings with a strand of simple colour `x`,
both in the Kirby colour, has the value `(dim C) ^ 2 / dim x`: one of the two cuts the strand, and
what is left is a sum of products of entries of the S-matrix at dual colours.

## Main results

* `Canon.BraidLine.sum_qdim_mul_lineTrace_handleLetters`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

open StateSum

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [IsFiniteSemisimpleSpherical k C]

omit [IsAlgClosed k] [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RibbonCategory C] [RigidCategory C] [IsModularCategory k C] [IsFiniteSemisimpleSpherical k C] in
private theorem act_handle {α : Type*} (f : α → C) (b x a : α)
    (h : top [b, x, a] [(1, false), (1, false), (0, true), (0, true), (1, true), (1, true),
      (0, false), (0, false)] = [b, x, a]) :
    act f [b, x, a] [(1, false), (1, false), (0, true), (0, true), (1, true), (1, true),
        (0, false), (0, false)] ≫ eqToHom (congrArg (tensorList f) h) =
      (whiskerLeftIso (f b) (whiskerLeftIso (f x) (ρ_ (f a))) ≪≫ (α_ _ _ _).symm).hom ≫
        (((α_ _ _ _).hom ≫ f b ◁ ((β_ (f a) (f x)).inv ≫ (β_ (f x) (f a)).inv) ≫
          (α_ _ _ _).inv ≫ ((β_ (f b) (f x)).hom ≫ (β_ (f x) (f b)).hom) ▷ f a ≫
          (α_ _ _ _).hom ≫ f b ◁ ((β_ (f x) (f a)).hom ≫ (β_ (f a) (f x)).hom) ≫
          (α_ _ _ _).inv) ≫ ((β_ (f x) (f b)).inv ≫ (β_ (f b) (f x)).inv) ▷ f a) ≫
        (whiskerLeftIso (f b) (whiskerLeftIso (f x) (ρ_ (f a))) ≪≫ (α_ _ _ _).symm).inv := by
  change _ ≫ 𝟙 _ = _
  simp only [act, cross, SlicedTangle.swapAt, top, overUnder,
    Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom,
    Iso.symm_inv]
  monoidal

omit [IsAlgClosed k] [IsModularCategory k C] in
/-- A handle as a trace on the strand it hangs from and one of its components. -/
private theorem lineTrace_handle {α : Type*} (f : α → C) (x a b : α) :
    lineTrace k f [x, a, b] handleLetters = traceScalar k (f b ⊗ f x)
      (rightPartialTrace (f a) ((α_ _ _ _).hom ≫
        f b ◁ ((β_ (f a) (f x)).inv ≫ (β_ (f x) (f a)).inv) ≫
        (α_ _ _ _).inv ≫ ((β_ (f b) (f x)).hom ≫ (β_ (f x) (f b)).hom) ▷ f a ≫
        (α_ _ _ _).hom ≫ f b ◁ ((β_ (f x) (f a)).hom ≫ (β_ (f a) (f x)).hom) ≫
        (α_ _ _ _).inv) ≫ (β_ (f x) (f b)).inv ≫ (β_ (f b) (f x)).inv) := by
  let rest : List (ℕ × Bool) := [(0, false), (0, false), (1, false), (1, false), (0, true),
    (0, true), (1, true), (1, true)]
  let w8 : List (ℕ × Bool) := [(1, false), (1, false), (0, true), (0, true), (1, true),
    (1, true), (0, false), (0, false)]
  have h₁ : top [x, a, b] (backLetters 2 ++ (rest ++ upLetters 2)) = [x, a, b] :=
    top_handleLetters x a b
  have h₂ : top [b, x, a] (rest ++ (upLetters 2 ++ backLetters 2)) = [b, x, a] := by
    simp [rest, upLetters, backLetters, top, SlicedTangle.swapAt, List.range_succ]
  have h₃ : top [b, x, a] ([(0, false), (0, false)] ++ [(1, false), (1, false), (0, true),
      (0, true), (1, true), (1, true)]) = [b, x, a] := by
    simp [top, SlicedTangle.swapAt]
  have h₄ : top [b, x, a] w8 = [b, x, a] := by simp [w8, top, SlicedTangle.swapAt]
  have hr : top [b, x, a] rest = [b, x, a] := by simp [rest, top, SlicedTangle.swapAt]
  have e : lineTrace k f [x, a, b] handleLetters = closedTrace k f h₄ := by
    rw [← lineTrace_eq h₄]
    rw [show handleLetters = backLetters 2 ++ (rest ++ upLetters 2) from rfl,
      lineTrace_rotate f h₁,
      show top [x, a, b] (backLetters 2) = [b, x, a] by
        simp [backLetters, top, SlicedTangle.swapAt],
      List.append_assoc, lineTrace_rotate f h₂, hr, List.append_assoc,
      ← List.append_assoc (upLetters 2), lineTrace_cancel_up _ _ _ _ hr,
      show rest = [(0, false), (0, false)] ++ [(1, false), (1, false), (0, true),
        (0, true), (1, true), (1, true)] from rfl,
      lineTrace_rotate f h₃,
      show top [b, x, a] [(0, false), (0, false)] = [b, x, a] by simp [top, SlicedTangle.swapAt]]
    rfl
  rw [e]
  have key : ∀ {U V : C} (i : U ≅ V) (g : V ⟶ V),
      traceScalar k U (i.hom ≫ g ≫ i.inv) = traceScalar k V g := fun i g => by
    rw [traceScalar_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ((congrArg (traceScalar k _) (act_handle f b x a h₄)).trans (key _ _)).trans ?_
  rw [traceScalar_apply, traceScalar_apply, catTrace_tensor_eq,
    rightPartialTrace_comp_whiskerRight]

omit [IsModularCategory k C] [IsFiniteSemisimpleSpherical k C] in
/-- The trace of a loop round a strand backwards is the Hopf link with the dual. -/
private theorem endScalar_catTrace_inv_monodromy [IsFusionCategory k C] (X a : C) [Simple X] :
    endScalar k (catTrace ((β_ a X).inv ≫ (β_ X a).inv)) = hopfLinkScalar k (Xᘁ : C) a := by
  have := GrothendieckRing.simple_rightDual k X
  have hε : ε_ X (Xᘁ : C) ≠ 0 := fun h0 => id_nonzero X <| by
    have h := ExactPairing.evaluation_coevaluation X (Xᘁ : C)
    rw [h0] at h
    simp only [MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero] at h
    rw [← cancel_epi (λ_ X).hom, ← cancel_mono (ρ_ X).inv]
    simpa using h.symm
  set c := endScalar k (rightPartialTrace a ((β_ a X).inv ≫ (β_ X a).inv))
  have hc : rightPartialTrace a ((β_ a X).inv ≫ (β_ X a).inv) = c • 𝟙 X :=
    (endScalar_smul_id _).symm
  have h := rightPartialTrace_inv_monodromy_comp a (ε_ X (Xᘁ : C))
  rw [hc, rightPartialTrace_monodromy k, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, whiskerLeft_id, id_whiskerRight, Linear.smul_comp,
    Linear.smul_comp, Category.id_comp] at h
  rw [catTrace_tensor_eq, hc, catTrace_eq_smul_qdim, hopfLinkScalar_eq_loopScalar_mul,
    smul_left_injective k hε h, qdim_rightDual]

variable [Finite (SimpleClass C)]

/-- **A handle on a strand of simple colour,** its two components in the Kirby colour. -/
theorem sum_qdim_mul_lineTrace_handleLetters_rep (s : SimpleClass C) :
    ∑ t : SimpleClass C, ∑ u : SimpleClass C, qdim k t.rep * (qdim k u.rep *
        lineTrace k SimpleClass.rep [s, t, u] handleLetters) =
      sphericalDim k C ^ 2 / qdim k s.rep := by
  classical
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hS : IsUnit (sMatrix k C) := IsModularCategory.isUnit_sMatrix
  have := simple_unit k (C := C)
  have hd : qdim k s.rep ≠ 0 := qdim_ne_zero (k := k) s.rep (id_nonzero _)
  have hG : ∀ t : SimpleClass C, traceScalar k _ ((β_ s.rep t.rep).inv ≫ (β_ t.rep s.rep).inv) =
      hopfLinkScalar k (t.repᘁ : C) s.rep := fun t =>
    (traceScalar_apply _).trans (endScalar_catTrace_inv_monodromy t.rep s.rep)
  calc ∑ t : SimpleClass C, ∑ u : SimpleClass C, qdim k t.rep * (qdim k u.rep *
        lineTrace k SimpleClass.rep [s, t, u] handleLetters)
      = ∑ t : SimpleClass C, qdim k t.rep *
          traceScalar k _ ((∑ u : SimpleClass C, qdim k u.rep • rightPartialTrace u.rep
            ((α_ t.rep s.rep u.rep).hom ≫
              t.rep ◁ ((β_ u.rep s.rep).inv ≫ (β_ s.rep u.rep).inv) ≫ (α_ _ _ _).inv ≫
              ((β_ t.rep s.rep).hom ≫ (β_ s.rep t.rep).hom) ▷ u.rep ≫ (α_ _ _ _).hom ≫
              t.rep ◁ ((β_ s.rep u.rep).hom ≫ (β_ u.rep s.rep).hom) ≫ (α_ _ _ _).inv)) ≫
            (β_ s.rep t.rep).inv ≫ (β_ t.rep s.rep).inv) := by
        rw [Finset.sum_comm]
        simp only [lineTrace_handle, Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul,
          smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
    _ = ∑ t : SimpleClass C, sphericalDim k C / qdim k s.rep * (sMatrix k C s t *
          sMatrix k C t (GrothendieckRing.dualClass k s)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [sum_qdim_smul_rightPartialTrace_conjMonodromy s,
          rightPartialTrace_monodromy k, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
          smul_smul, Linear.smul_comp, Category.id_comp, map_smul, smul_eq_mul, hG,
          ← sMatrix_dualClass_left hS, sMatrix_comm s t]
        have e₁ : sMatrix k C t s = loopScalar k t.rep s.rep * qdim k t.rep :=
          hopfLinkScalar_eq_loopScalar_mul _ _
        have e₂ : sMatrix k C (GrothendieckRing.dualClass k t) s =
            hopfLinkScalar k (t.repᘁ : C) s.rep :=
          hopfLinkScalar_congr ((GrothendieckRing.dualClass_eq_iff k t _).1 rfl).some.symm
            (Iso.refl _)
        rw [e₁, e₂]
        ring
    _ = _ := by
        rw [← Finset.mul_sum, sum_sMatrix_mul_sMatrix hS, if_pos rfl]
        ring

/-- **A handle in a family of simple colours.** -/
theorem sum_qdim_mul_lineTrace_handleLetters {ι : Type*} [Fintype ι] {J : ι → C}
    (hJ : IsSplittingFamily k J) (x : ι) :
    ∑ a, ∑ b, qdim k (J a) * (qdim k (J b) * lineTrace k J [x, a, b] handleLetters) =
      (∑ i, qdim k (J i) ^ 2) ^ 2 / qdim k (J x) := by
  classical
  have := fun i => hJ.simple i
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have φ := fun i => (SimpleClass.rep_mk (J i)).some.symm
  have hq : ∀ i, qdim k (J i) = qdim k (SimpleClass.mk (J i)).rep := fun i => qdim_congr (φ i)
  have hsum : ∀ g : SimpleClass C → k, ∑ i, g (SimpleClass.mk (J i)) = ∑ s, g s := fun g =>
    Fintype.sum_bijective _ hJ.bijective_simpleClass_mk _ _ fun _ => rfl
  have hD : ∑ i, qdim k (J i) ^ 2 = sphericalDim k C := by
    simp only [hq]
    rw [hsum fun s => qdim k s.rep ^ 2, sphericalDim]
  rw [hD, hq x, ← sum_qdim_mul_lineTrace_handleLetters_rep, ← hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hsum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hq, ← hq, lineTrace_map_of_iso J SimpleClass.rep (fun i => SimpleClass.mk (J i)) φ
    (fun y hy => by have := mem_handleLetters hy; simp; omega) (top_handleLetters x a b)]
  rfl

end Canon.BraidLine

end
