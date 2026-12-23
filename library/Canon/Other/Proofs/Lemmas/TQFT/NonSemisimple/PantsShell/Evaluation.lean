import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereCircle
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Evaluation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Creation

/-!
# The value of the snake of opposite spheres

Where a pair of opposite spheres is created and one of its lines turns back into the pair of the
pants, the drawing is two coupons with a maximum and a minimum of a one-dimensional colour between
them. As lines of one-dimensional modules have scalar endomorphisms, it is a non-zero multiple of
the strands of the sphere.

## Main definitions

* `Canon.PantsShell.snakeEnds`, `Canon.PantsShell.snakeSlices`.

## Main results

* `Canon.SlicedTangle.exists_capMap_cupMap_eq_smul`
* `Canon.PantsShell.exists_eval_snake`
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

namespace SlicedTangle

open RibbonCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {k : Type*} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

omit [BraidedCategory C] [RibbonCategory C] in
/-- Padding with identities is linear. -/
private theorem padEnds_smul_scalar (L R : List (TangleEnd C)) {s t : List (TangleEnd C)} (c : k)
    (f : endsObject _root_.id s ⟶ endsObject _root_.id t) :
    padEnds _root_.id L R (c • f) = c • padEnds _root_.id L R f := by
  simp [padEnds, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]

omit [MonoidalLinear k C] in
/-- If a colour times its dual is the unit and that has scalar endomorphisms, a maximum of the
colour and then a minimum of it is a non-zero multiple of the identity. -/
theorem exists_capMap_cupMap_eq_smul {X L : C} (hX : 𝟙 X ≠ 0) (z : L ≅ 𝟙_ C) (θ : X ⊗ Xᘁ ≅ L)
    (hL : ∀ g : L ⟶ L, ∃ c : k, g = c • 𝟙 L) :
    ∃ c : k, c ≠ 0 ∧ capMap _root_.id (X, true) ≫ cupMap _root_.id (X, true) = c • 𝟙 _ := by
  have hzig : ∀ {f : 𝟙_ C ⟶ X ⊗ Xᘁ} {g : Xᘁ ⊗ X ⟶ 𝟙_ C},
      f ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ g = (λ_ X).hom ≫ (ρ_ X).inv → f ≠ 0 ∧ g ≠ 0 := by
    intro f g h
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> refine hX ?_
    all_goals
      simp only [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero,
        Limits.comp_zero, Limits.zero_comp] at h
      rw [← cancel_mono (ρ_ X).inv, ← cancel_epi (λ_ X).hom, Category.id_comp, Limits.zero_comp,
        Limits.comp_zero]
      exact h.symm
  obtain ⟨hη, hε⟩ := hzig (evaluation_coevaluation X Xᘁ)
  obtain ⟨p, hp⟩ := hL (θ.inv ≫ leftEvaluation X ≫ z.inv)
  obtain ⟨q, hq⟩ := hL (z.hom ≫ η_ X Xᘁ ≫ θ.hom)
  have hp' : leftEvaluation X = p • (θ.hom ≫ z.hom) := by
    rw [← cancel_epi θ.inv, ← cancel_mono z.inv, Category.assoc, hp, Linear.comp_smul,
      Iso.inv_hom_id_assoc, Linear.smul_comp, Iso.hom_inv_id]
  have hq' : η_ X Xᘁ = q • (z.inv ≫ θ.inv) := by
    rw [← cancel_epi z.hom, ← cancel_mono θ.hom, Category.assoc, hq, Linear.comp_smul,
      Iso.hom_inv_id_assoc, Linear.smul_comp, Iso.inv_hom_id]
  refine ⟨p * q, mul_ne_zero (fun h ↦ hε ?_) (fun h ↦ hη ?_), ?_⟩
  · rw [leftEvaluation, h, zero_smul] at hp'
    rw [← cancel_epi (β_ X Xᘁ).hom, ← cancel_epi ((twist X).hom ▷ Xᘁ), Limits.comp_zero,
      Limits.comp_zero]
    exact hp'
  · rw [hq', h, zero_smul]
  · show leftEvaluation X ≫ η_ X Xᘁ = _
    rw [hp', hq', Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    rfl

/-- A coupon making a pair from nothing and one taking it back, with a maximum and a minimum of
its second end between them, are the multiple by their scalar of vertical strands. -/
theorem eval_pairSlices {u w b a : TangleEnd C} {s t : List (TangleEnd C)} (hs : s = [])
    (ht : t = [b, a]) (f : endsObject _root_.id s ⟶ endsObject _root_.id t)
    (g : endsObject _root_.id t ⟶ endsObject _root_.id s) (hfg : f ≫ g = 𝟙 _) {c : k}
    (hc : capMap _root_.id a ≫ cupMap _root_.id a = c • 𝟙 _)
    (d : SlicedTangle C (fun s t ↦ endsObject _root_.id s ⟶ endsObject _root_.id t) [u, a.flip, w]
      [u, a.flip, w])
    (hd : d.slices = [⟨[u], .coupon f, [a.flip, w]⟩, ⟨[u, b], .cap a, [w]⟩,
      ⟨[u, b], .cup a, [w]⟩, ⟨[u], .coupon g, [a.flip, w]⟩]) :
    d.eval _root_.id (fun _ _ x ↦ x) = c • 𝟙 _ := by
  obtain ⟨ws, hws⟩ := d
  subst hd hs ht
  set G : ∀ ⦃s t : List (TangleEnd C)⦄, (endsObject _root_.id s ⟶ endsObject _root_.id t) →
    (endsObject _root_.id s ⟶ endsObject _root_.id t) := fun _ _ x ↦ x
  have hmid : (Generator.cap
      (Coupon := fun s t ↦ endsObject _root_.id s ⟶ endsObject _root_.id t) a).eval _root_.id G ≫
      (Generator.cup a).eval _root_.id G = c • 𝟙 (endsObject _root_.id [a, a.flip]) := by
    show (_ ◁ (ρ_ _).hom ≫ capMap _root_.id a) ≫ cupMap _root_.id a ≫ _ ◁ (ρ_ _).inv = _
    rw [Category.assoc, reassoc_of% hc, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
    rfl
  show 𝟙 _ ≫ padEnds _root_.id [u] [a.flip, w] f ≫
    𝟙 _ ≫ padEnds _root_.id [u, b] [w] ((Generator.cap a).eval _root_.id G) ≫
    𝟙 _ ≫ padEnds _root_.id [u, b] [w] ((Generator.cup a).eval _root_.id G) ≫
    𝟙 _ ≫ padEnds _root_.id [u] [a.flip, w] g ≫ 𝟙 _ = _
  simp only [Category.id_comp]
  erw [Category.comp_id]
  have hm' := (padEnds_comp _root_.id [u, b] [w] _ _).symm.trans
    ((congrArg (padEnds _root_.id _ _) hmid).trans ((padEnds_smul_scalar _ _ _ _).trans
      (congrArg (c • ·) (padEnds_eqToHom _root_.id _ _ rfl))))
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hm').trans ((Linear.smul_comp ..).trans
      (congrArg (c • ·) (Category.id_comp _)))))).trans ?_
  refine (Linear.comp_smul ..).trans (congrArg (c • ·) ?_)
  refine (padEnds_comp _root_.id [u] [a.flip, w] f g).symm.trans ?_
  rw [hfg]
  exact padEnds_eqToHom _root_.id _ _ rfl

end SlicedTangle

namespace UnrolledWeightModule

open SlicedTangle

variable {r : ℕ} [r.AtLeastTwo]

/-- The coupon from a line to the same line does nothing. -/
theorem lineFusionLabel_box_self (s : List ℤ) :
    (lineFusionLabel r s s rfl).box = 𝟙 (endsObject id (lineEnds r s)) := by
  show (lineEndsIso r s).hom ≫ eqToHom _ ≫ (lineEndsIso r s).inv = _
  rw [eqToHom_refl, Category.id_comp, Iso.hom_inv_id]

/-- A pair of lines from nothing, a maximum and a minimum of one of them, and the pair back to
nothing. -/
def pairSlices (u w : TangleEnd (UnrolledWeightModule r)) (m n : ℤ)
    (h : ([] : List ℤ).sum = [m, n].sum) :
    List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :=
  [⟨[u], fusionGenerator [] [m, n] h, [(lineModule r n, false), w]⟩,
    ⟨[u, (lineModule r m, true)], .cap (lineModule r n, true), [w]⟩,
    ⟨[u, (lineModule r m, true)], .cup (lineModule r n, true), [w]⟩,
    ⟨[u], fusionGenerator [m, n] [] h.symm, [(lineModule r n, false), w]⟩]

/-- A pair of lines from nothing, turned back into nothing after a maximum and a minimum of its
second line, is a non-zero multiple of vertical strands. -/
theorem exists_eval_pairSlices (u w : TangleEnd (UnrolledWeightModule r)) (m n : ℤ)
    (h : ([] : List ℤ).sum = [m, n].sum)
    (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      [u, (lineModule r n, false), w] [u, (lineModule r n, false), w])
    (hd : d.slices = pairSlices u w m n h) :
    ∃ a : ℂ, a ≠ 0 ∧ d.eval id (fun _ _ f => f) = a • 𝟙 _ := by
  have hid : 𝟙 (lineModule r n) ≠ 0 := fun e ↦ one_ne_zero (α := ℂ)
    (show (1 : ℂ) = 0 from LinearMap.congr_fun (congrArg linearMap e) (1 : ℂ))
  obtain ⟨ψ⟩ := nonempty_lineModule_rightDual (r := r) n
  obtain ⟨c, hc, hcc⟩ := SlicedTangle.exists_capMap_cupMap_eq_smul (k := ℂ) hid lineModuleZeroIso
    (whiskerLeftIso _ ψ ≪≫ lineModuleTensorIso n (-n) ≪≫
      eqToIso (congrArg (lineModule r) (add_neg_cancel n)))
    (exists_smul_id_lineModule 0)
  exact ⟨c, hc, eval_pairSlices (C := UnrolledWeightModule r) (k := ℂ) (u := u) (w := w)
    (b := (lineModule r m, true)) (a := (lineModule r n, true))
    (s := lineEnds r []) (t := lineEnds r [m, n]) rfl rfl
    (lineFusionLabel r [] [m, n] h).box (lineFusionLabel r [m, n] [] h.symm).box
    ((lineFusionLabel_box_comp (r := r) [] [m, n] [] h h.symm).trans
      (lineFusionLabel_box_self (r := r) [])) hcc d hd⟩

/-- The slices of a pair of lines from nothing and back are a path. -/
theorem isPath_pairSlices (u w : TangleEnd (UnrolledWeightModule r)) (m n : ℤ)
    (h : ([] : List ℤ).sum = [m, n].sum) :
    IsPath [u, (lineModule r n, false), w] (pairSlices u w m n h)
      [u, (lineModule r n, false), w] := by
  simp [pairSlices, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, lineEnds,
    TangleEnd.flip]

end UnrolledWeightModule

end Canon

namespace Canon.PantsShell

open RoundPants (colour label)
open UnrolledWeightModule (fusionGenerator)
open SlicedTangle (Slice)

variable {r : ℕ} [r.AtLeastTwo] {l : ℤ}

/-- The ends of the strands through the sphere of degree `l`. -/
def snakeEnds (l : ℤ) (r : ℕ) [r.AtLeastTwo] : List (TangleEnd (UnrolledWeightModule r)) :=
  [(colour l (-l) r 0, false), (colour l (-l) r 4, false), (colour l (-l) r 0, true)]

/-- The coupon of the pants, the line of `l` turned back by a maximum and a minimum, and the
coupon turned over. -/
def snakeSlices (l : ℤ) (r : ℕ) [r.AtLeastTwo] :
    List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :=
  [⟨[(colour l (-l) r 0, false)], .coupon (label l (-l) r).box,
      [(colour l (-l) r 4, false), (colour l (-l) r 0, true)]⟩,
    ⟨[(colour l (-l) r 0, false), (colour l (-l) r 5, true)], .cap (colour l (-l) r 4, true),
      [(colour l (-l) r 0, true)]⟩,
    ⟨[(colour l (-l) r 0, false), (colour l (-l) r 5, true)], .cup (colour l (-l) r 4, true),
      [(colour l (-l) r 0, true)]⟩,
    ⟨[(colour l (-l) r 0, false)], .coupon (turnedLabel l r).box,
      [(colour l (-l) r 4, false), (colour l (-l) r 0, true)]⟩]

omit [r.AtLeastTwo] in
private theorem sum_opposite (l : ℤ) :
    ([] : List ℤ).sum =
      [if Even r then -l else 2 * -l, if Even r then l else 2 * l].sum := by
  simp only [List.sum_cons, List.sum_nil]
  split <;> ring

private theorem colour_four (l : ℤ) :
    colour l (-l) r 4 = UnrolledWeightModule.lineModule r (if Even r then l else 2 * l) := rfl

private theorem colour_five (l : ℤ) :
    colour l (-l) r 5 = UnrolledWeightModule.lineModule r (if Even r then -l else 2 * -l) := rfl

private theorem snakeSlices_eq (hl : l ≠ 0) :
    snakeSlices l r = UnrolledWeightModule.pairSlices (colour l (-l) r 0, false)
      (colour l (-l) r 0, true) (if Even r then -l else 2 * -l) (if Even r then l else 2 * l)
      (sum_opposite l) := by
  have hB : ([l + -l].filter (· ≠ 0)).map (fun j : ℤ ↦ if Even r then j else 2 * j) = [] := by
    simp
  have hT : ([-l, l].filter (· ≠ 0)).map (fun j : ℤ ↦ if Even r then j else 2 * j) =
      [if Even r then -l else 2 * -l, if Even r then l else 2 * l] := by
    simp [hl]
  rw [snakeSlices, UnrolledWeightModule.pairSlices, colour_four, colour_five,
    ← UnrolledWeightModule.fusionGenerator_congr (r := r) hB hT
      (RoundPants.sum_line_indices l (-l) r),
    ← UnrolledWeightModule.fusionGenerator_congr (r := r) hT hB
      (RoundPants.sum_line_indices l (-l) r).symm]
  rfl

/-- The slices of the snake are a path from the strands of the sphere to themselves. -/
theorem isPath_snakeSlices (hl : l ≠ 0) :
    SlicedTangle.IsPath (snakeEnds l r) (snakeSlices l r) (snakeEnds l r) := by
  rw [snakeSlices_eq hl, snakeEnds, colour_four]
  exact UnrolledWeightModule.isPath_pairSlices _ _ _ _ _

/-- The snake is a non-zero multiple of the strands of the sphere. -/
theorem exists_eval_snake (hl : l ≠ 0)
    (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (snakeEnds l r) (snakeEnds l r))
    (hd : d.slices = snakeSlices l r) :
    ∃ a : ℂ, a ≠ 0 ∧ d.eval id (fun _ _ f => f) = a • 𝟙 _ := by
  revert d
  rw [snakeSlices_eq hl, snakeEnds, colour_four]
  exact fun d hd ↦ UnrolledWeightModule.exists_eval_pairSlices _ _ _ _ (sum_opposite l) d hd

end Canon.PantsShell

end
