import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Action
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Arcs based through the front upper quarter

An arc between points of the front upper quarter of the standard surface gives a loop at the base
point, out by the ray to its start and back by the ray from its end. A map that fixes a set of such
points acts on the based arcs between them by an endomorphism of the fundamental group, up to the
loops by which it moves the rays.

## Main definitions

* `Canon.StandardSurface.basedArc`: the loop of an arc;
* `Canon.StandardSurface.basedHom`: the homomorphism on the loops at a point;
* `Canon.StandardSurface.movedArc`: the image of an arc between fixed points;
* `Canon.StandardSurface.ShiftsArcs`: the action on based arcs.

## Main results

* `Canon.StandardSurface.ShiftsArcs.iterate`: the action of the iterates;
* `Canon.StandardSurface.basedArc_movedArc_of_homotopy`: a map homotopic to another conjugates
  by the tracks.
-/

noncomputable section

open Set Function
open scoped unitInterval Manifold ContDiff
open Path.Homotopic.Quotient (mk)

namespace Canon.StandardSurface

open HandlebodyProfile

variable {g : ℕ} {a b c : Surface g}

/-- The loop at the base point given by an arc between points of the front upper quarter. -/
def basedArc (ha : a ∈ quarter g (true, true)) (hb : b ∈ quarter g (true, true))
    (q : Path.Homotopic.Quotient a b) : FundamentalGroup (Surface g) (base g) :=
  FundamentalGroup.fromPath (((ray ha).trans q).trans (ray hb).symm)

/-- Consecutive arcs give the product of their loops. -/
theorem basedArc_trans (ha : a ∈ quarter g (true, true)) (hb : b ∈ quarter g (true, true))
    (hc : c ∈ quarter g (true, true)) (q : Path.Homotopic.Quotient a b)
    (r : Path.Homotopic.Quotient b c) :
    basedArc ha hc (q.trans r) = basedArc hb hc r * basedArc ha hb q := by
  simp only [basedArc, FundamentalGroup.mul_def, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (ray hb).symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- The loop of the constant arc is trivial. -/
theorem basedArc_refl (ha : a ∈ quarter g (true, true)) : basedArc ha ha (.refl a) = 1 := by
  simp [basedArc]
  rfl

/-- The loop of the reversed arc is the inverse. -/
theorem basedArc_symm (ha : a ∈ quarter g (true, true)) (hb : b ∈ quarter g (true, true))
    (q : Path.Homotopic.Quotient a b) : basedArc hb ha q.symm = (basedArc ha hb q)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← basedArc_trans ha hb ha q q.symm, Path.Homotopic.Quotient.trans_symm, basedArc_refl]

/-- Every loop at the base point is the loop of an arc. -/
theorem basedArc_surjective (ha : a ∈ quarter g (true, true)) (hb : b ∈ quarter g (true, true)) :
    Surjective (basedArc ha hb) := fun γ =>
  ⟨((ray ha).symm.trans γ.toPath).trans (ray hb), by
    simp only [basedArc, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc (ray ha), Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]⟩

/-- The loops at a point of the front upper quarter, carried to the base point along the ray. -/
def basedHom (ha : a ∈ quarter g (true, true)) :
    FundamentalGroup (Surface g) a →* FundamentalGroup (Surface g) (base g) :=
  MonoidHom.mk' (fun q => basedArc ha ha q.toPath) fun _ _ => basedArc_trans ha ha ha _ _

/-- The value of the based homomorphism. -/
theorem basedHom_apply (ha : a ∈ quarter g (true, true))
    (q : FundamentalGroup (Surface g) a) : basedHom ha q = basedArc ha ha q.toPath :=
  rfl

/-- Carrying loops along the ray is bijective. -/
theorem basedHom_bijective (ha : a ∈ quarter g (true, true)) : Bijective (basedHom ha) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun q hq => ?_, fun γ => ?_⟩
  · have h : ∀ r : Path.Homotopic.Quotient a a,
        r = ((ray ha).symm.trans (basedArc ha ha r).toPath).trans (ray ha) := fun r => by
      simp only [basedArc, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
      rw [← Path.Homotopic.Quotient.trans_assoc (ray ha).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    refine (h q.toPath).trans ?_
    rw [← basedHom_apply, hq]
    show ((ray ha).symm.trans (Path.Homotopic.Quotient.refl _)).trans (ray ha) = _
    rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.symm_trans]
    rfl
  · obtain ⟨r, rfl⟩ := basedArc_surjective ha ha γ
    exact ⟨FundamentalGroup.fromPath r, rfl⟩

/-- The image of an arc between fixed points. -/
def movedArc (f : C(Surface g, Surface g)) (ha : f a = a) (hb : f b = b)
    (q : Path.Homotopic.Quotient a b) : Path.Homotopic.Quotient a b :=
  (q.map f).cast ha.symm hb.symm

/-- The image of consecutive arcs. -/
theorem movedArc_trans (f : C(Surface g, Surface g)) (ha : f a = a) (hb : f b = b) (hc : f c = c)
    (q : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient b c) :
    movedArc f ha hc (q.trans r) = (movedArc f ha hb q).trans (movedArc f hb hc r) := by
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  induction r using Path.Homotopic.Quotient.ind with | mk r => ?_
  simp only [movedArc, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  refine congrArg mk (Path.ext (funext fun t => ?_))
  simp only [Path.cast_coe, Path.map_coe, Path.trans_apply, Function.comp_apply]
  split_ifs <;> rfl

/-- The image of a reversed arc. -/
theorem movedArc_symm (f : C(Surface g, Surface g)) (ha : f a = a) (hb : f b = b)
    (q : Path.Homotopic.Quotient a b) :
    movedArc f hb ha q.symm = (movedArc f ha hb q).symm := by
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  exact congrArg mk (Path.ext rfl)

/-- The image under a composite. -/
theorem movedArc_comp (f f' : C(Surface g, Surface g)) (ha : f a = a) (hb : f b = b)
    (ha' : f' a = a) (hb' : f' b = b) (q : Path.Homotopic.Quotient a b) :
    movedArc (f'.comp f) (by simp [ha, ha']) (by simp [hb, hb']) q =
      movedArc f' ha' hb' (movedArc f ha hb q) := by
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  exact congrArg mk (Path.ext rfl)

/-- The image of a loop at the base point is that of the action. -/
theorem movedArc_eq_loopAction (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (h : φ (base g) = base g)
    (γ : FundamentalGroup (Surface g) (base g)) :
    FundamentalGroup.fromPath (movedArc ⟨φ, φ.continuous⟩ h h γ.toPath) = loopAction φ h γ :=
  (FundamentalGroup.mapOfEq_apply _ _ _).symm

/-- A map that keeps the rays to two fixed points acts on the based arcs between them as on the
loops. -/
theorem basedArc_movedArc_of_ray (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (h : φ (base g) = base g)
    (ha : a ∈ quarter g (true, true)) (hb : b ∈ quarter g (true, true)) (hfa : φ a = a)
    (hfb : φ b = b) (hra : movedArc ⟨φ, φ.continuous⟩ h hfa (ray ha) = ray ha)
    (hrb : movedArc ⟨φ, φ.continuous⟩ h hfb (ray hb) = ray hb)
    (q : Path.Homotopic.Quotient a b) :
    basedArc ha hb (movedArc ⟨φ, φ.continuous⟩ hfa hfb q) = loopAction φ h (basedArc ha hb q) := by
  rw [← movedArc_eq_loopAction]
  simp only [basedArc]
  rw [movedArc_trans _ h hfb h, movedArc_trans _ h hfa hfb, movedArc_symm, hra, hrb]

/-- A map homotopic to another that fixes two points moves an arc between them to the image under
the other, conjugated by the tracks. -/
theorem basedArc_movedArc_of_homotopy {f f' : C(Surface g, Surface g)} (H : f.Homotopy f')
    (ha : a ∈ quarter g (true, true)) (hb : b ∈ quarter g (true, true)) (hfa : f a = a)
    (hfb : f b = b) (hfa' : f' a = a) (hfb' : f' b = b) {τa : Path a a} {τb : Path b b}
    (hτa : ∀ t, τa t = H (t, a)) (hτb : ∀ t, τb t = H (t, b))
    (q : Path.Homotopic.Quotient a b) :
    basedArc ha hb (movedArc f' hfa' hfb' q) = basedArc hb hb (mk τb) *
      basedArc ha hb (movedArc f hfa hfb q) * (basedArc ha ha (mk τa))⁻¹ := by
  have h : (movedArc f hfa hfb q).trans (mk τb) = (mk τa).trans (movedArc f' hfa' hfb' q) := by
    induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
    have e := (Path.Homotopic.map_trans_evalAt H q).pathCast hfa.symm hfb'.symm
    simp only [movedArc, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_trans]
    rw [Path.Homotopic.Quotient.eq]
    convert e using 1 <;> refine Path.ext (funext fun t => ?_) <;>
      simp only [Path.cast_coe, Path.trans_apply, Path.map_coe, Function.comp_apply] <;>
      split_ifs <;> simp [hτa, hτb]
  have h' := congrArg (basedArc ha hb) h
  rw [basedArc_trans ha hb hb, basedArc_trans ha ha hb] at h'
  rw [h', mul_inv_cancel_right]

/-- A map homotopic to another relative to two points moves the arcs between them alike. -/
theorem movedArc_eq_of_homotopy {f f' : C(Surface g, Surface g)} (H : f.Homotopy f')
    (hfa : f a = a) (hfb : f b = b) (hfa' : f' a = a) (hfb' : f' b = b)
    (hτa : ∀ t, H (t, a) = a) (hτb : ∀ t, H (t, b) = b)
    (q : Path.Homotopic.Quotient a b) : movedArc f hfa hfb q = movedArc f' hfa' hfb' q := by
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  have e := (Path.Homotopic.map_trans_evalAt H q).pathCast hfa.symm hfb'.symm
  have h : (movedArc f hfa hfb (mk q)).trans (.refl b) =
      (Path.Homotopic.Quotient.refl a).trans (movedArc f' hfa' hfb' (mk q)) := by
    simp only [movedArc, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_trans]
    rw [Path.Homotopic.Quotient.eq]
    convert e using 1 <;> refine Path.ext (funext fun t => ?_) <;>
      simp only [Path.cast_coe, Path.trans_apply, Path.map_coe, Function.comp_apply] <;>
      split_ifs <;> simp [hτa, hτb]
  simpa using h

/-- The map fixes the points of `Z` and acts on the based arcs between them by `ψ`, conjugated by
the loops `d`. -/
def ShiftsArcs (f : C(Surface g, Surface g)) (Z : Set (Surface g))
    (ψ : FundamentalGroup (Surface g) (base g) → FundamentalGroup (Surface g) (base g))
    (d : Surface g → FundamentalGroup (Surface g) (base g)) : Prop :=
  ∀ a ∈ Z, f a = a ∧ ∀ b ∈ Z, ∀ (ha : a ∈ quarter g (true, true))
    (hb : b ∈ quarter g (true, true)) (hfa : f a = a) (hfb : f b = b)
    (q : Path.Homotopic.Quotient a b),
      basedArc ha hb (movedArc f hfa hfb q) = d b * ψ (basedArc ha hb q) * (d a)⁻¹

/-- The identity shifts nothing. -/
theorem shiftsArcs_id (Z : Set (Surface g)) :
    ShiftsArcs (ContinuousMap.id (Surface g)) Z id fun _ => 1 := fun a _ =>
  ⟨rfl, fun b _ ha hb _ _ q => by
    rw [inv_one, mul_one, one_mul]
    refine congrArg (basedArc ha hb) ?_
    induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
    exact congrArg mk (Path.ext rfl)⟩

/-- Composites shift by the composite, with the loops moved. -/
theorem ShiftsArcs.comp {f f' : C(Surface g, Surface g)} {Z : Set (Surface g)}
    {ψ : FundamentalGroup (Surface g) (base g) → FundamentalGroup (Surface g) (base g)}
    {ψ' : FundamentalGroup (Surface g) (base g) →* FundamentalGroup (Surface g) (base g)}
    {d d' : Surface g → FundamentalGroup (Surface g) (base g)}
    (h' : ShiftsArcs f' Z ψ' d') (h : ShiftsArcs f Z ψ d) :
    ShiftsArcs (f'.comp f) Z (ψ' ∘ ψ) fun a => d' a * ψ' (d a) := fun a haZ =>
  ⟨by simp [(h a haZ).1, (h' a haZ).1], fun b hbZ ha hb _ _ q => by
    rw [movedArc_comp f f' (h a haZ).1 (h b hbZ).1 (h' a haZ).1 (h' b hbZ).1,
      (h' a haZ).2 b hbZ, (h a haZ).2 b hbZ]
    simp only [map_mul, map_inv, mul_inv_rev, mul_assoc, Function.comp_apply]⟩

/-- The loops by which the iterates shift. -/
def iterateShift (ψ : FundamentalGroup (Surface g) (base g) → FundamentalGroup (Surface g) (base g))
    (d : Surface g → FundamentalGroup (Surface g) (base g)) :
    ℕ → Surface g → FundamentalGroup (Surface g) (base g)
  | 0 => fun _ => 1
  | m + 1 => fun a => d a * ψ (iterateShift ψ d m a)

/-- Iterates shift by the iterates. -/
theorem ShiftsArcs.iterate {f : C(Surface g, Surface g)} {Z : Set (Surface g)}
    {ψ : FundamentalGroup (Surface g) (base g) →* FundamentalGroup (Surface g) (base g)}
    {d : Surface g → FundamentalGroup (Surface g) (base g)} (h : ShiftsArcs f Z ψ d) (m : ℕ)
    {f' : C(Surface g, Surface g)} (hf' : ⇑f' = (⇑f)^[m]) :
    ShiftsArcs f' Z (⇑ψ)^[m] (iterateShift ψ d m) := by
  induction m generalizing f' with
  | zero =>
    obtain rfl : f' = ContinuousMap.id _ := ContinuousMap.coe_injective hf'
    exact shiftsArcs_id Z
  | succ m ih =>
    have hc : Continuous (⇑f)^[m] := f.continuous.iterate m
    obtain rfl : f' = f.comp ⟨(⇑f)^[m], hc⟩ :=
      ContinuousMap.coe_injective (hf'.trans (Function.iterate_succ' ⇑f m))
    rw [Function.iterate_succ']
    exact h.comp (ih rfl)

/-- An action on arcs between some points restricts to fewer points. -/
theorem ShiftsArcs.mono {f : C(Surface g, Surface g)} {Z Z' : Set (Surface g)}
    {ψ : FundamentalGroup (Surface g) (base g) → FundamentalGroup (Surface g) (base g)}
    {d : Surface g → FundamentalGroup (Surface g) (base g)} (h : ShiftsArcs f Z ψ d)
    (hZ : Z' ⊆ Z) : ShiftsArcs f Z' ψ d :=
  fun a ha => ⟨(h a (hZ ha)).1, fun b hb => (h a (hZ ha)).2 b (hZ hb)⟩

/-- Maps homotopic relative to the points shift alike. -/
theorem ShiftsArcs.congr_homotopy {f f' : C(Surface g, Surface g)} {Z : Set (Surface g)}
    {ψ : FundamentalGroup (Surface g) (base g) → FundamentalGroup (Surface g) (base g)}
    {d : Surface g → FundamentalGroup (Surface g) (base g)} (h : ShiftsArcs f Z ψ d)
    (H : f.Homotopy f') (hH : ∀ a ∈ Z, ∀ t, H (t, a) = a) : ShiftsArcs f' Z ψ d := by
  have hfix : ∀ a ∈ Z, f' a = a := fun a ha => (H.apply_one a).symm.trans (hH a ha 1)
  exact fun a haZ => ⟨hfix a haZ, fun b hbZ ha hb hfa hfb q => by
    rw [← movedArc_eq_of_homotopy H (h a haZ).1 (h b hbZ).1 hfa hfb (hH a haZ) (hH b hbZ) q,
      (h a haZ).2 b hbZ]⟩

end Canon.StandardSurface

end
