/-
Homeomorphisms of the flat torus which move points along their rows.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Shear

/-!
# Row maps of the torus

The map `(x, y) ↦ (x + d(x, y), y)` of the flat torus is a homeomorphism when `x + d(x, y)` is
strictly increasing in the real number `x`.

## Main definitions

* `StatementNotions.HoledTorus.rowMap d`, `StatementNotions.HoledTorus.rowHomeo`

## Main results

* `StatementNotions.HoledTorus.exists_row_eq`: such a row is onto.
-/

open Function
open BordismPresentation.ModularFunctor

noncomputable section

namespace StatementNotions.HoledTorus

theorem torusPoint_eq_coordPoint (ζ : ℂ) :
    torusPoint ζ = coordPoint (ζ.re : AddCircle (1 : ℝ)) (ζ.im : AddCircle (1 : ℝ)) := by
  funext i
  fin_cases i <;> rfl

/-- The map of the torus which moves each point along its row by the amount `d`. -/
def rowMap (d : Manifold.FlatTorus 2 → ℝ) (q : Manifold.FlatTorus 2) : Manifold.FlatTorus 2 :=
  coordPoint (q 0 + (d q : AddCircle (1 : ℝ))) (q 1)

theorem rowMap_torusPoint (d : Manifold.FlatTorus 2 → ℝ) (ζ : ℂ) :
    rowMap d (torusPoint ζ) = torusPoint (ζ + d (torusPoint ζ)) := by
  rw [torusPoint_eq_coordPoint (ζ + _), Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, add_zero]
  rfl

theorem continuous_rowMap {X : Type*} [TopologicalSpace X] {d : X → Manifold.FlatTorus 2 → ℝ}
    (hd : Continuous fun p : X × Manifold.FlatTorus 2 => d p.1 p.2) :
    Continuous fun p : X × Manifold.FlatTorus 2 => rowMap (d p.1) p.2 :=
  continuous_coordPoint (((continuous_apply 0).comp continuous_snd).add
    ((AddCircle.continuous_mk' (1 : ℝ)).comp hd)) ((continuous_apply 1).comp continuous_snd)

variable {d : Manifold.FlatTorus 2 → ℝ}

/-- A row with an increasing amount is onto. -/
theorem exists_row_eq (hd : Continuous d) (b : AddCircle (1 : ℝ)) (c : ℝ) :
    ∃ x : ℝ, x + d (coordPoint (x : AddCircle (1 : ℝ)) b) = c := by
  have hc : Continuous fun x : ℝ => x + d (coordPoint (x : AddCircle (1 : ℝ)) b) :=
    continuous_id.add (hd.comp (continuous_coordPoint (AddCircle.continuous_mk' (1 : ℝ))
      continuous_const))
  have hn : ∀ n : ℤ, ((n : ℝ) : AddCircle (1 : ℝ)) = 0 := fun n =>
    (AddCircle.coe_eq_zero_iff _).2 ⟨n, by simp⟩
  refine mem_range_of_exists_le_of_exists_ge hc ⟨⌊c - d (coordPoint 0 b)⌋, ?_⟩
    ⟨⌈c - d (coordPoint 0 b)⌉, ?_⟩
  · rw [hn]
    linarith [Int.floor_le (c - d (coordPoint 0 b))]
  · rw [hn]
    linarith [Int.le_ceil (c - d (coordPoint 0 b))]

theorem bijective_rowMap (hd : Continuous d) (hm : ∀ b : AddCircle (1 : ℝ),
    StrictMono fun x : ℝ => x + d (coordPoint (x : AddCircle (1 : ℝ)) b)) :
    Bijective (rowMap d) := by
  refine ⟨fun q q' e => ?_, fun q => ?_⟩
  · obtain ⟨ζ, rfl⟩ := surjective_torusPoint q
    obtain ⟨ξ, rfl⟩ := surjective_torusPoint q'
    rw [rowMap_torusPoint, rowMap_torusPoint, torusPoint_eq_iff] at e
    obtain ⟨⟨m, hm'⟩, n, hn⟩ := e
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      add_zero] at hm' hn
    have e1 : torusPoint (ζ + m) = torusPoint ζ :=
      torusPoint_eq_iff.2 ⟨⟨-m, by simp⟩, 0, by simp⟩
    have hb : ((ζ + m).im : AddCircle (1 : ℝ)) = (ξ.im : AddCircle (1 : ℝ)) := by
      rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨n, by simpa using hn.symm⟩
    have h := (hm (ξ.im : AddCircle (1 : ℝ))).injective (a₁ := (ζ + m).re) (a₂ := ξ.re) (by
      show _ + d _ = _ + d _
      rw [← torusPoint_eq_coordPoint ξ, ← hb, ← torusPoint_eq_coordPoint (ζ + m), e1]
      simp only [Complex.add_re, Complex.intCast_re]
      linarith)
    rw [← e1, torusPoint_eq_coordPoint, torusPoint_eq_coordPoint, h, hb]
  · obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (q 0)
    obtain ⟨x, hx⟩ := exists_row_eq hd (q 1) c
    refine ⟨coordPoint (x : AddCircle (1 : ℝ)) (q 1), ?_⟩
    refine Eq.trans ?_ (coordPoint_eta q)
    refine congrArg (fun a => coordPoint a (q 1)) (Eq.trans ?_ hc)
    rw [← hx]
    rfl

/-- The row map as a homeomorphism. -/
def rowHomeo (hd : Continuous d) (hm : ∀ b : AddCircle (1 : ℝ),
    StrictMono fun x : ℝ => x + d (coordPoint (x : AddCircle (1 : ℝ)) b)) :
    Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_rowMap hd hm))
    ((continuous_rowMap (X := Unit) (d := fun _ => d) (hd.comp continuous_snd)).comp
      (Continuous.prodMk_right ()))

end StatementNotions.HoledTorus

end
