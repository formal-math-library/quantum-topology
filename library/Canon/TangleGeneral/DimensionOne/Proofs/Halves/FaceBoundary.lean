import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.BoundaryFamily
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FaceEnds
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShiftedLower

/-!
# The ends of a centred extremum on the boundary of its cell

On the boundary of the cell the centred extremum of radius one half leaves, in two colours, what a
selection leaves of the two ends of an extremum: nothing unless the time reaches its side and all
directions of the space are selected.

## Main results

* `TangleGeneral.DimensionOne.endsConfiguration_eq_endsFace`
-/

open CategoryTheory Simplicial Set HigherBord HigherTangle TangleGeneral.Generation
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- A number between minus one and one is between the outer selected standard intervals exactly
when both of these are selected. -/
theorem between_standardIntervals_iff {a l : ℕ} (f : Fin (a + 1) →o Fin 2) (s : ExtSimplex l)
    {y : ℝ} (hy : |y| ≤ 1) :
    (((standardIntervals 1 l).reindex f).a 0 s < y ∧
      y < ((standardIntervals 1 l).reindex f).b (Fin.last a) s) ↔
      f 0 = 0 ∧ f (Fin.last a) = 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hy
  show (4 * ((f 0 : ℕ) : ℝ) - 3 < y ∧ y < 4 * ((f (Fin.last a) : ℕ) : ℝ) - 1) ↔ _
  generalize f 0 = u
  generalize f (Fin.last a) = v
  fin_cases u <;> fin_cases v <;> norm_num <;>
    first | (constructor <;> linarith) | (intro h; linarith)

variable {k l : ℕ} {K : Fin (k + (0 + 1)) → SimplexCategory}
  {σ : LabelledSimplex (withRadius (halfPlanes k))
    (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l}
  (hm : HasMargins (K := fun i ↦ K i.castSucc) σ.I (toColouredSpread σ))
  (u : Directions k l) (hu : ∀ s, ∑ i, u.curve.toFun s i ^ 2 = 1)
  (ψ : K (Fin.last k) ⟶ ⦋1⦌) (up : Bool)
  (g : K ⟶ HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1)))

/-- **The ends of a centred extremum on the boundary of its cell** are what the selection leaves
of the two ends of the extremum, coloured by their sides. -/
theorem endsConfiguration_eq_endsFace
    (hψ : ∀ j, (ψ.toOrderHom j : ℕ) = select g (Fin.last (k + 0)) j)
    (hI : ∀ i : Fin (k + 0), σ.I i = (standardIntervals 1 l).reindex (select g i.castSucc))
    (hM : ∀ x, x ∈ σ.M ↔ x.2.1 = 0 ∧ x.2 ∈ boxFamily σ.I)
    (hlab : ∀ q, σ.label q = (Sum.inr up, 1 / 2)) :
    endsConfiguration hm u hu ψ = endsFace up g u (endColour up (ExtSimplex l)) := by
  have hI' : σ.I = fun i : Fin (k + 0) ↦ (standardIntervals 1 l).reindex (select g i.castSucc) :=
    funext hI
  have hbox : ∀ (s : ExtSimplex l) (y : Fin (k + 0) → ℝ), (∀ i, |y i| ≤ 1) →
      ((y, s) ∈ boxFamily σ.I ↔ ∀ i : Fin (k + 0),
        select g i.castSucc 0 = 0 ∧ select g i.castSucc (Fin.last _) = 1) := fun s y hy ↦ by
    rw [hI']
    exact forall_congr' fun i ↦ between_standardIntervals_iff _ s (hy i)
  have hcol : ∀ p : HalfPoint σ, pointColour p = Sum.inr up := fun p ↦
    congrArg Prod.fst (hlab _)
  have hpt : ∀ (x : HalfPoint σ × Bool) (s : ExtSimplex l),
      (endPoint hm u x).toFun s = (u.endCurve x.2).toFun s := fun x s ↦ funext fun i ↦ by
    have hc : x.1.1.toFun s = 0 := ((hM _).1 (mem_sections.1 x.1.2 s)).1
    have hr : pointRadius hm x.1 s.1 = 1 / 2 :=
      (pointRadius_apply hm x.1 s).trans (congrArg Prod.snd (hlab _))
    change x.1.1.toFun s i + endFactor (pointColour x.1) x.2 * pointRadius hm x.1 s.1 * _ = _
    rw [hc, hcol x.1, hr]
    change 0 + signOf x.2 * (1 / 2) * u.curve.toFun s i = _ * u.curve.toFun s i
    cases x.2 <;> simp [signOf]
  have hkeep : ∀ x : HalfPoint σ × Bool,
      EndKeep ψ (pointColour x.1) x.2 ↔ Reaches up g := fun x ↦ by
    rw [hcol x.1]
    cases up
    · change ψ.toOrderHom 0 = 0 ↔ _
      exact ⟨fun h ↦ Fin.ext ((hψ _).symm.trans (congrArg Fin.val h)),
        fun h ↦ Fin.ext ((hψ _).trans (congrArg Fin.val h))⟩
    · change ψ.toOrderHom (Fin.last _) = 1 ↔ _
      exact ⟨fun h ↦ Fin.ext ((hψ _).symm.trans (congrArg Fin.val h)),
        fun h ↦ Fin.ext ((hψ _).trans (congrArg Fin.val h))⟩
  refine LabelledSimplex.ext_label (PBordSimplex.ext ?_ (Set.ext fun x ↦ ?_)) fun q hq hq' ↦ ?_
  · exact hI'.trans (endsFace_I _ _ _ _).symm
  · refine (mem_endsConfiguration_M hm u hu ψ x).trans
      (Iff.trans ?_ (mem_endsFace_M _ _ _ _ _).symm)
    rw [← hI']
    constructor
    · rintro ⟨y, hy, e⟩
      rw [hpt y] at e
      refine ⟨(hkeep y).1 hy, ?_, y.2, e⟩
      have h0 := (hM _).1 (mem_sections.1 y.1.2 x.2.2)
      have hc : y.1.1.toFun x.2.2 = 0 := h0.1
      refine (hbox x.2.2 x.2.1 fun i ↦ ?_).2 ((hbox x.2.2 _ fun i ↦ ?_).1 h0.2)
      · rw [e]
        exact (u.abs_endCurve y.2 x.2.2 i).le
      · rw [hc]
        simp
    · rintro ⟨ht, hb, c, e⟩
      have hsel := (hbox x.2.2 x.2.1 fun i ↦ by
        rw [e]
        exact (u.abs_endCurve c x.2.2 i).le).1 hb
      let p : HalfPoint σ := ⟨⟨fun _ ↦ 0, ExtSimplex.isSmooth_const _⟩,
        mem_sections.2 fun s ↦ (hM _).2 ⟨rfl, (hbox s 0 fun i ↦ by simp).2 hsel⟩⟩
      exact ⟨(p, c), (hkeep (p, c)).2 ht, e.trans (hpt (p, c) _).symm⟩
  · obtain ⟨y, hy, e⟩ := (mem_endsConfiguration_M hm u hu ψ _).1 hq
    refine (endsConfiguration_label hm u hu ψ hy ⟨q, hq⟩ e).trans ?_
    refine Eq.trans ?_ (endsFace_label up g u _ ⟨q, hq'⟩ (e.trans (hpt y _))).symm
    rw [hcol y.1]
    rfl

end TangleGeneral.DimensionOne
