import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CapColumn
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelIn
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowRelabel
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowSplit.Basic
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.BallCylinder

/-!
# Splitting along the sphere of a degree

At any increasing places the ends of the sphere of degree `k` make a row whose sphere is
relabelled to that sphere, with the degrees of the colours. So a variation of the identity cylinder
of a row that shows straight lines of these ends at the middle of the column of a cut is a
composite through the sphere of degree `k`. The column is given as the chart of the ball before the
cut reads it: the direction reflected and turned up, and the time `4 / (‖v‖² + 4)`.

## Main results

* `Canon.RowSplit.exists_isComposite_gradingSphere`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule (gradingEnds)
open DecoratedSurface (gradingSphere Relabelling)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

namespace RowSplit

open Skein (SpacePicture ShowsInCube IsPositiveEmbedding closedBox columnBox)
open Skein.RibbonLevel (lineRibbons)
open SpherePlane (slopePlace strictMono_slopePlace)

/-- The point of the column of a cut is read by the chart as the point of the column of the
cylinder. -/
lemma spaceUpturn_capColumn (c : ℝ) {z : EuclideanSpace ℝ (Fin 3)} (hz : z 1 ≤ 12) :
    spaceUpturn !₂[capColumn c z 0, -(capColumn c z 1), capColumn c z 2] =
      (11 / 5 : ℝ) • columnPoint c z := by
  rw [spaceUpturn_apply, capColumn_apply c hz]
  ext i
  fin_cases i <;> simp [columnPoint]
  ring

private lemma lineRibbons_cast {l l' : List (TangleEnd (UnrolledWeightModule r))} (e : l = l')
    (y : Fin l'.length → ℝ) (J : Set ℝ) :
    lineRibbons l (fun j => y (Fin.cast (congrArg List.length e) j)) J = lineRibbons l' y J := by
  subst e
  rfl

/-- **Splitting along the sphere of a degree.** A variation of the identity cylinder of a row in
the column of a cut that shows there straight lines of the ends of the sphere of degree `k` round
the middle is a composite through that sphere. -/
theorem exists_isComposite_gradingSphere {R : SphereRow r}
    {s t : List (TangleEnd (UnrolledWeightModule r))} {M : DecoratedCobordism R.sphere R.sphere}
    {ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ R.sphere.identityCylinder.Carrier}
    {χ : EuclideanSpace ℝ (Fin 3) → UnitSphere 2 × Icc (0 : ℝ) 1}
    {d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
    {c δ μ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hψ : R.sphere.identityCylinder.IsVariation M ψ (χ '' closedBox))
    (hχ : IsPositiveEmbedding SphereCurves.sphere₂.cylinderOrientation χ)
    (hc : c ∈ Ioc (0 : ℝ) (1 / 20)) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hfst : ∀ z ∈ columnBox (-(1 + δ)) (1 + δ),
      ((χ z).1 : EuclideanSpace ℝ (Fin 3)) =
        ‖capColumn c z‖⁻¹ •
          spaceUpturn !₂[capColumn c z 0, -(capColumn c z 1), capColumn c z 2])
    (hsnd : ∀ z ∈ columnBox (-(1 + δ)) (1 + δ),
      ((χ z).2 : ℝ) = 4 / (‖capColumn c z‖ ^ 2 + 4))
    (hμ : 0 < μ) (hμ' : μ < 1) (hd : ShowsInCube (ψ.symm ∘ χ) M.graph d δ x x' P)
    {k : ℤ} {y : Fin (gradingEnds r k).length → ℝ} (hy : StrictMono y) (hym : ∀ j, |y j| < 1)
    (hslab : P.restrict {z | z 1 ∈ Icc (-μ) μ} =
      (lineRibbons (gradingEnds r k) y (Icc (-μ) μ), ∅))
    (hR : ∀ m, ∃ a, |a| ≤ 1 ∧ R.place m = slopePlace (c * a)) :
    ∃ (A : DecoratedCobordism R.sphere (gradingSphere r k))
      (G : DecoratedCobordism (gradingSphere r k) R.sphere),
      DecoratedCobordism.IsComposite A G M := by
  obtain ⟨R', he, hplace, hdeg, ⟨L⟩⟩ := SphereRow.exists_gradingRow k
    (b := fun j => slopePlace (c * y j))
    (strictMono_slopePlace.comp (hy.const_mul hc.1))
  have hnorm : ∀ z ∈ columnBox (-(1 + δ)) (1 + δ),
      ‖capColumn c z‖ = 11 / 5 * ‖columnPoint c z‖ ∧
        spaceUpturn !₂[capColumn c z 0, -(capColumn c z 1), capColumn c z 2] =
          (11 / 5 : ℝ) • columnPoint c z := fun z hz => by
    have h12 : z 1 ≤ 12 := by linarith [hz.2.2.2, hδ.2]
    refine ⟨?_, spaceUpturn_capColumn c h12⟩
    have := congrArg norm (spaceUpturn_capColumn c h12)
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 11 / 5)] at this
    rw [← this]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h : IsSlab R R' M ψ χ d c δ μ x x'
      (fun j => y (Fin.cast (congrArg List.length he) j)) P :=
    { variation := hψ
      isOpenEmbedding := hχ.1
      smooth := hχ.2.1
      width := hc
      delta_pos := hδ.1
      delta_le := hδ.2
      fst_eq := fun z hz => by
        rw [hfst z hz, (hnorm z hz).2, (hnorm z hz).1, smul_smul, mul_inv, mul_comm (11 / 5 : ℝ)⁻¹,
          mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]
      snd_eq := fun z hz => by
        rw [hsnd z hz, (hnorm z hz).1, mul_pow]
        norm_num
      mu_pos := hμ
      mu_lt := hμ'
      shows := hd
      slab := hslab.trans (Prod.ext (lineRibbons_cast he y _).symm rfl)
      abs_lt := fun j => hym _
      place_eq := hplace
      exists_place := hR }
  have hext : ∀ F₁ F₂ : singularHomology 1 ↥R'.pointSetᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (∀ i γ, IsPointMeridian SphereCurves.sphere₂ R'.pointSet (R'.point i).proj γ →
        F₁ (loopHomologyClass γ) = F₂ (loopHomologyClass γ)) → F₁ = F₂ := fun F₁ F₂ hF => by
    have := subsingleton_singularHomology_sphere₂
    refine singularHomology_hom_ext_pointMeridians (S := SphereCurves.sphere₂) (finite_range _) ?_
    rintro _ ⟨i, rfl⟩ γ hγ
    exact hF i γ hγ
  obtain ⟨A, G, -, hg⟩ := (h.isSplit hdeg hext).exists_isGluing
  exact ⟨A.relabel L, G.relabelIn L.symm, _, _, _, DecoratedCobordism.isDiffeomorphic_refl _,
    DecoratedCobordism.isDiffeomorphic_refl _, DecoratedCobordism.isDiffeomorphic_refl _,
    hg.relabel_middle L⟩

end RowSplit

end Canon

end
