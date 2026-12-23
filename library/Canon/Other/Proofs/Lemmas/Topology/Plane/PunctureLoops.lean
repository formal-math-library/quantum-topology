import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisEndLoops
import Canon.Other.Proofs.Lemmas.Topology.LoopClass
import Canon.Other.Proofs.Manifold.Surface.AnnularBand

/-!
# Closed curves as loops in subsets of the plane

A closed curve of period one in a subset of the plane gives a loop there. Its classes at a base
point are kept by deformations, shifts of the parameter and reversal, and any two of them are
conjugate or inversely conjugate. For a circle at an end of the punctured plane they are the
conjugates of the element of the end and its inverse.

## Main definitions

* `Canon.AxisPunctures.periodLoop`, `Canon.AxisPunctures.endLoop`,
  `Canon.AxisPunctures.edgeLoop`: the loops.

## Main results

* `Canon.IsLoopClass.map_eq`: classes of one loop in a group of exponent two;
* `Canon.IsLoopClass.periodLoop_deform`: deformations;
* `Canon.AxisPunctures.exists_eq_conj_endWord`: the circles at the ends.
-/

noncomputable section

open Set Function
open scoped Manifold unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

open AxisPunctures

namespace IsLoopClass

variable {X : Type*} [TopologicalSpace X] {x p : X} {z w : FundamentalGroup X x} {m : Quotient p p}

/-- A loop and its reverse have the same classes. -/
theorem reverse (h : IsLoopClass z m) : IsLoopClass z m.symm := by
  obtain ⟨r, h⟩ := h
  have e : FundamentalGroup.fromPath ((r.trans m.symm).trans r.symm) =
      (FundamentalGroup.fromPath ((r.trans m).trans r.symm))⁻¹ := by
    rw [FundamentalGroup.inv_def]
    induction r using Path.Homotopic.Quotient.ind with | mk r => ?_
    induction m using Path.Homotopic.Quotient.ind with | mk m => ?_
    simp only [FundamentalGroup.fromPath, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.symm_symm]
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
  refine ⟨r, ?_⟩
  rw [e, inv_inj]
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl (inv_eq_iff_eq_inv.1 h)

/-- A loop is null at every base point when one class of it is one. -/
theorem eq_one (h : IsLoopClass z m) (h' : IsLoopClass w m) (hw : w = 1) : z = 1 := by
  obtain ⟨g, hg | hg⟩ := h'.exists_conj h
  · rw [hg, hw, mul_one, mul_inv_cancel]
  · rw [hg, hw, inv_one, mul_one, mul_inv_cancel]

/-- Classes of one loop have the same value in a group of exponent two. -/
theorem map_eq (h : IsLoopClass z m) (h' : IsLoopClass w m) {A : Type*} [CommGroup A]
    (hA : ∀ a : A, a * a = 1) (ψ : FundamentalGroup X x →* A) : ψ z = ψ w := by
  obtain ⟨g, hg | hg⟩ := h'.exists_conj h
  · rw [hg, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  · rw [hg, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm,
      inv_eq_iff_mul_eq_one, hA]

end IsLoopClass

namespace AxisPunctures

variable {n : ℕ} {Y : Set ℂ}

/-- A closed curve of period one as a loop in a set that contains it. -/
def periodLoop (c : ℝ → ℂ) (hc : Continuous c) (hp : c.Periodic 1) (h : ∀ t, c t ∈ Y) :
    Path (⟨c 0, h 0⟩ : Y) ⟨c 0, h 0⟩ where
  toFun t := ⟨c t, h t⟩
  continuous_toFun := (hc.comp continuous_subtype_val).subtype_mk _
  source' := by simp
  target' := Subtype.ext (by simpa using hp 0)

theorem continuous_endPoint (l : Option (Fin n)) (r : ℝ) : Continuous (endPoint l r) := by
  cases l <;> (unfold endPoint; fun_prop)

/-- The circle at an end, as a loop in a set that contains it. -/
def endLoop (l : Option (Fin n)) (r : ℝ) (h : ∀ t, endPoint l r t ∈ Y) :
    Path (⟨endPoint l r 0, h 0⟩ : Y) ⟨endPoint l r 0, h 0⟩ :=
  periodLoop (endPoint l r) (continuous_endPoint l r) (endPoint_periodic l r) h

/-- The edge of a band at a height, as a loop in a set that contains it. -/
def edgeLoop {b : ℝ × ℝ → ℂ} (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) (u : ℝ)
    (h : ∀ t, b (t, u) ∈ Y) : Path (⟨b (0, u), h 0⟩ : Y) ⟨b (0, u), h 0⟩ :=
  periodLoop (fun t => b (t, u)) (hb.contMDiff.continuous.comp (by fun_prop))
    (fun t => hb.periodic t u) h

end AxisPunctures

namespace IsLoopClass

variable {Y : Set ℂ} {y : Y} {z : FundamentalGroup Y y}

/-- A deformation inside the set keeps the classes. -/
theorem periodLoop_deform {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (hp : ∀ t s, F (t + 1, s) = F (t, s)) (hY : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, F (t, s) ∈ Y)
    {c c' : ℝ → ℂ} {hc : Continuous c} {hcp : c.Periodic 1} {h : ∀ t, c t ∈ Y}
    (hc' : Continuous c') (hcp' : c'.Periodic 1) (h' : ∀ t, c' t ∈ Y)
    (h0 : ∀ t, F (t, 0) = c t) (h1 : ∀ t, F (t, 1) = c' t)
    (hz : IsLoopClass z (cls (periodLoop c hc hcp h))) :
    IsLoopClass z (cls (periodLoop c' hc' hcp' h')) := by
  let G : C(ℝ × ℝ, Y) := ⟨fun x => ⟨F (x.1, projIcc (0 : ℝ) 1 zero_le_one x.2),
      hY x.1 _ (projIcc (0 : ℝ) 1 zero_le_one x.2).2⟩,
    (hF.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))).subtype_mk _⟩
  let s : Path (⟨c 0, h 0⟩ : Y) ⟨c' 0, h' 0⟩ :=
    { toFun := fun u => G (0, u)
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simpa [G] using h0 0)
      target' := Subtype.ext (by simpa [G] using h1 0) }
  have hG : ∀ t, G (t + 1, 0) = G (t, 0) := fun t => Subtype.ext (hp _ _)
  refine hz.trans_loop (cls s) ?_
  have hsq := square_trans G (a := (⟨c 0, h 0⟩ : Y)) (b := ⟨c 0, h 0⟩) (c := ⟨c' 0, h' 0⟩)
    (d := ⟨c' 0, h' 0⟩) (Subtype.ext (by simpa [G] using h0 0))
    (Subtype.ext (by simpa [G] using (hp 0 0).trans (h0 0)))
    (Subtype.ext (by simpa [G] using (hp 0 1).trans (h1 0)))
    (Subtype.ext (by simpa [G] using h1 0)) (periodLoop c hc hcp h) s s (periodLoop c' hc' hcp' h')
    (fun t => Subtype.ext (by simpa [G, periodLoop] using (h0 t).symm))
    (fun u => Subtype.ext (by simpa [G, s] using (hp 0 u).symm)) (fun u => rfl)
    (fun t => Subtype.ext (by simpa [G, periodLoop] using (h1 t).symm))
  rw [← hsq, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

/-- The curve run backwards has the same classes. -/
theorem periodLoop_neg {c : ℝ → ℂ} {hc : Continuous c} {hcp : c.Periodic 1}
    {h : ∀ t, c t ∈ Y} (hz : IsLoopClass z (cls (periodLoop c hc hcp h))) :
    IsLoopClass z (cls (periodLoop (fun t => c (-t)) (hc.comp continuous_neg)
      (fun t => by
        show c (-(t + 1)) = c (-t)
        rw [neg_add, ← sub_eq_add_neg]; exact hcp.sub_eq _) fun t => h _)) := by
  have e : cls ((periodLoop c hc hcp h).symm) =
      (cls (periodLoop (fun t => c (-t)) (hc.comp continuous_neg)
        (fun t => by
        show c (-(t + 1)) = c (-t)
        rw [neg_add, ← sub_eq_add_neg]; exact hcp.sub_eq _) fun t => h _)).cast
        (Subtype.ext (by simp)) (Subtype.ext (by simp)) := by
    rw [← Path.Homotopic.Quotient.mk_cast]
    refine congrArg cls (Path.ext (funext fun t => Subtype.ext ?_))
    show c ((unitInterval.symm t : I) : ℝ) = c (-(t : ℝ))
    rw [unitInterval.coe_symm_eq, show (1 : ℝ) - t = -t + 1 by ring, hcp]
  have hz' := hz.reverse
  rw [← Path.Homotopic.Quotient.mk_symm, e] at hz'
  have key : ∀ {p q : Y} (m : Quotient p p) (e : q = p), IsLoopClass z (m.cast e e) →
      IsLoopClass z m := by
    rintro p q m rfl h; simpa [Path.Homotopic.Quotient.cast_rfl_rfl] using h
  exact key _ (Subtype.ext (show c 0 = c (-0) by simp)) hz'

end IsLoopClass

namespace AxisPunctures

variable {n : ℕ}

/-- A class of a circle at an end of the punctured plane is a conjugate of the element of the end
or of its inverse. -/
theorem exists_eq_conj_endWord {l : Option (Fin n)} {r : ℝ} (hr : 0 < r) (hrn : r * (n + 4) ≤ 1)
    {h : ∀ t, endPoint l r t ∈ complement n} {z : FundamentalGroup (complement n) (base n)}
    (hz : IsLoopClass z (cls (endLoop l r h))) :
    ∃ g, z = g * endWord l * g⁻¹ ∨ z = g * (endWord l)⁻¹ * g⁻¹ := by
  obtain ⟨w, hw⟩ := hz
  obtain ⟨g, hg⟩ := exists_tie_endCircle_eq_conj l hr hrn w
  have e : FundamentalGroup.fromPath ((w.trans (cls (endLoop l r h))).trans w.symm) =
      g * endWord l * g⁻¹ := hg
  refine ⟨g, ?_⟩
  rw [e] at hw
  refine hw.imp id fun hw => ?_
  rw [← inv_inv z, hw]
  group

end AxisPunctures

end Canon

end
