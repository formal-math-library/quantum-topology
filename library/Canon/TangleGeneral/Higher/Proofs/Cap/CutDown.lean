import Canon.TangleGeneral.Labels.Proofs.Labelled
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Labelled tangles over smaller boxes

A family of labelled tangles is cut down to smaller boxes which it is cut by submersively.  Smooth
rates lead from one to given ones.

## Main definitions

* `TangleGeneral.Labels.LabelledSimplex.cutDown`: labelled tangles over smaller boxes.
* `TangleGeneral.Higher.rampRate`: the rates from one to given ones.
-/

open Set HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Labels

variable {r e n l : ℕ} {k k' : Fin (e + n) → ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}

/-- The part of a family of labelled tangles over smaller boxes, with new intervals over which it
is cut submersively, with the restricted labels. -/
def LabelledSimplex.cutDown (σ : LabelledSimplex a k l) (J : ∀ i, IntSimplex (k' i) l)
    (hJ : boxFamily J ⊆ boxFamily σ.I)
    (hcut : ∀ i j, ∀ x ∈ σ.M, x.2 ∈ boxFamily J → (J i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (J i).b j x.2.2 →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (cutProj r (e + n) l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient) :
    LabelledSimplex a k' l where
  I := J
  M := σ.M ∩ Prod.snd ⁻¹' boxFamily J
  subset_box _ hx := hx.2
  isBounded := σ.simplicial_isBounded _
  isClosed x hx hbox := ⟨σ.isClosed x (closure_mono inter_subset_left hx) (hJ hbox), hbox⟩
  proper K hK hKc := by
    rw [inter_assoc, show Prod.snd ⁻¹' boxFamily J ∩ Prod.snd ⁻¹' K =
        (Prod.snd ⁻¹' K : Set (Total r (e + n) l)) from
      inter_eq_right.2 (preimage_mono hK)]
    exact σ.proper K (hK.trans hJ) hKc
  submersion x hx := σ.simplicial_submersion J x hx.1 hx.2
  cut_submersive i j x hx h1 h2 := by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r J
    rw [Total.image_inter_box σ.M J hW]
    exact (hcut i j x hx.1 hx.2 h1 h2).inter_open hWo ((hW x).2 hx.2)
  isSubmanifold s x hx := (σ.isSubmanifold s x hx.1).imp fun F hF =>
    (isLocalEquationAt_inter_iff (isOpen_setOf_mem_boxFamily r J s) hx.2 F).mpr hF
  label := σ.label.comp ⟨fun q => ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  toSubmodule_label q :=
    (σ.toSubmodule_label ⟨q.1, q.2.1⟩).trans
      (congrArg (fun T => (Submodule.map _ (Submodule.prod T ⊤))ᗮ) (tangentSpaceAt_inter_of_isOpen
        (isOpen_setOf_mem_boxFamily r J q.1.2) q.2.2).symm)

end TangleGeneral.Labels

namespace TangleGeneral.Higher

variable {l m : ℕ}

/-- The rates which go from one to given rates as the values at the vertices go from zero to
one. -/
def rampRate (w : Fin (l + 1) → ℝ) (R : ExtSimplex l → ℝ) (s : ExtSimplex l) : ℝ :=
  1 - Real.smoothTransition (ExtSimplex.affine w s) * (1 - R s)

/-- The ramp is smooth. -/
theorem isSmooth_rampRate (w : Fin (l + 1) → ℝ) {R : ExtSimplex l → ℝ}
    (hR : ExtSimplex.IsSmooth R) : ExtSimplex.IsSmooth (rampRate w R) :=
  (ExtSimplex.isSmooth_const 1).sub (((ExtSimplex.isSmooth_affine w).comp_contDiff
    Real.smoothTransition.contDiff).mul ((ExtSimplex.isSmooth_const 1).sub hR))

/-- The ramp stays positive and at most one. -/
theorem rampRate_mem (w : Fin (l + 1) → ℝ) {R : ExtSimplex l → ℝ} {s : ExtSimplex l}
    (hR : R s ∈ Ioc (0 : ℝ) 1) : rampRate w R s ∈ Ioc (0 : ℝ) 1 := by
  have h₀ := Real.smoothTransition.nonneg (ExtSimplex.affine w s)
  have h₁ := Real.smoothTransition.le_one (ExtSimplex.affine w s)
  constructor <;> unfold rampRate <;> nlinarith [hR.1, hR.2]

/-- The ramp commutes with maps of vertex sets. -/
theorem rampRate_map (f : Fin (m + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (R : ExtSimplex l → ℝ) (s : ExtSimplex m) :
    rampRate w R (ExtSimplex.map f s) = rampRate (w ∘ f) (R ∘ ExtSimplex.map f) s := by
  rw [rampRate, ExtSimplex.affine_map]
  rfl

/-- At the values zero the ramp is one. -/
theorem rampRate_zero (R : ExtSimplex l → ℝ) (s : ExtSimplex l) :
    rampRate (fun _ ↦ 0) R s = 1 := by
  simp [rampRate, ExtSimplex.affine_zero]

/-- At the values one it is the given rate. -/
theorem rampRate_one (R : ExtSimplex l → ℝ) (s : ExtSimplex l) :
    rampRate (fun _ ↦ 1) R s = R s := by
  simp [rampRate, ExtSimplex.affine_one]

end TangleGeneral.Higher
