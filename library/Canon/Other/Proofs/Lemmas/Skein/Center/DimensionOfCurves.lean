import Canon.Other.Proofs.Lemmas.Skein.Center.DimensionOfData
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.EvenCenter
import Canon.Other.Proofs.Lemmas.Skein.Center.ColourClasses
import Canon.Other.Proofs.Lemmas.Skein.Center.OfCurves
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Parity
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.DiagramData
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.CurvePair
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.ClassCount
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.FourthRoot
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.KauffmanValue
import Canon.Other.Proofs.Lemmas.Skein.Unicity.Domain

/-!
# The dimension over the centre from systems of curves

On a surface of genus `g` with `p` punctures and negative Euler characteristic the dimension over
the centre at a root of unity follows from loops round the punctures with copies off every compact
set and disjoint loops with partners, `g` of which meet them once and `2g + p - 3` twice. The
parities of winding of maps of compact support grade the data; the part of class zero is twisted
from `-1` and threaded into the centre.
-/

noncomputable section

open Module Function
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.SkeinAlgebra

open ChordCalculus StandardFaces Skein.BandModel BandData

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡 2) F} {ζ : ℂˣ}

/-- **The dimension formula from curves.** -/
theorem rankOverCenter_of_curves {g p : ℕ} (hneg : (2 : ℤ) - 2 * g - p < 0)
    (hF : IsPuncturedClosedSurface g p F) (hζ : IsOfFinOrder ζ)
    (P : Fin p → SimpleClosedCurve (𝓡 2) F) (hPp : ∀ j, (P j).IsPeripheral)
    (hP : Injective fun j => (Quot.mk _ (P j) : SimpleClosedCurve.IsotopyClass (𝓡 2) F))
    (hPloop : ∀ j (K : Set F), IsCompact K → ∃ c : SimpleClosedCurve (𝓡 2) F,
      Disjoint c.range K ∧ c.IsIsotopic (P j) ∧ ¬c.BoundsDisc)
    (hPb : ∀ j, ¬(P j).BoundsDisc)
    (c e : Fin g ⊕ Fin (2 * g + p - 3) → SimpleClosedCurve (𝓡 2) F)
    (hc : Pairwise fun i j => Disjoint (c i).range (c j).range) (hcb : ∀ i, ¬(c i).BoundsDisc)
    (heb : ∀ i, ¬(e (.inl i)).BoundsDisc)
    (hce : ∀ i j, i ≠ j → Disjoint (c i).range (e j).range)
    (honce : ∀ i, (c (.inl i)).IsTransverse (e (.inl i)) ∧
      ∃ x, (c (.inl i)).range ∩ (e (.inl i)).range = {x})
    (htwice : ∀ i, ((ζ : ℂ) ^ 4 ≠ 1 → (c (.inr i)).skein o ℂ ζ * (e (.inr i)).skein o ℂ ζ ≠
        (e (.inr i)).skein o ℂ ζ * (c (.inr i)).skein o ℂ ζ) ∧
      ∃ a : ℂ, Commute ((c (.inr i)).skein o ℂ ζ)
        ((c (.inr i)).skein o ℂ ζ * (c (.inr i)).skein o ℂ ζ * (e (.inr i)).skein o ℂ ζ -
            ((ζ : ℂ) ^ 4 + ((ζ : ℂ) ^ 4)⁻¹) •
              ((c (.inr i)).skein o ℂ ζ * (e (.inr i)).skein o ℂ ζ * (c (.inr i)).skein o ℂ ζ) +
          (e (.inr i)).skein o ℂ ζ * (c (.inr i)).skein o ℂ ζ * (c (.inr i)).skein o ℂ ζ -
          a • (e (.inr i)).skein o ℂ ζ)) :
    IsDomain (Subring.center (SkeinAlgebra o ℂ ζ)) ∧
    (¬4 ∣ orderOf ζ → rankOverCenter (SkeinAlgebra o ℂ ζ) =
        ((orderOf (ζ ^ 4) ^ (6 * g + 2 * p - 6) : ℕ) : Cardinal)) ∧
      (4 ∣ orderOf ζ → rankOverCenter (SkeinAlgebra o ℂ ζ) =
        ((2 ^ (2 * g) * orderOf (ζ ^ 4) ^ (6 * g + 2 * p - 6) : ℕ) : Cardinal)) := by
  classical
  have hfin := hF.isFiniteTypeSurface
  have := hF.connectedSpace
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := Fact.out
  have hfree := exists_basis_flatLift_of_isFiniteTypeSurface o hfin ℂ
  have hone := eq_zero_of_smul_one_eq_zero o hfin ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
  -- one band graph with data of one shape at every parameter
  obtain ⟨G, hG, S, D, d, hd, hdA, -, hindep, hcurves, hloops⟩ :=
    exists_diagramData hfin ℂ (a₀ := 1) (by norm_num) fun A G hG => hG.exists_rules ℂ A hE
  have hskein : ∀ γ : SimpleClosedCurve (𝓡 2) F, ¬γ.BoundsDisc → γ.skein o ℂ ζ ≠ 0 :=
    fun γ hγ h0 => by
    obtain ⟨b, hb⟩ := hfree ζ
    refine b.ne_zero (Multicurve.mk ⟨1, fun _ => γ, Subsingleton.pairwise, fun _ => hγ⟩) ?_
    rw [hb]
    exact h0
  -- the peripheral members
  have hstd := fun j => exists_standard_of_disjoint (D ζ) (hindep ζ) (hcurves ζ)
    (fun _ : Fin 1 => P j) Subsingleton.pairwise fun _ => hPb j
  choose d' _ _ hd' using hstd
  have hdP : ∀ j, ∃ b : ℂ, (D ζ).basis (d' j 0) = b • (P j).skein o ℂ ζ := fun j =>
    let ⟨b, _, hb⟩ := hd' j 0
    ⟨b, hb⟩
  obtain ⟨M⟩ := exists_classMap hE (D ζ) (hindep ζ) (hcurves ζ) (fun j => d' j 0) P hdP hP hPloop
  -- the members of the loops
  obtain ⟨s, hs, hssum, hsc⟩ := exists_standard_of_disjoint (D ζ) (hindep ζ) (hcurves ζ)
    (fun i => c (finSumFinEquiv.symm i))
    (fun i j hij => hc fun h => hij (finSumFinEquiv.symm.injective h)) fun i => hcb _
  choose a _ ha using hsc
  have hbs : ∀ i, (D ζ).basis (s (finSumFinEquiv i)) =
      a (finSumFinEquiv i) • (c i).skein o ℂ ζ := fun i => by
    rw [ha, Equiv.symm_apply_apply]
  -- the grading by parities of winding
  obtain ⟨W, hW⟩ := hG.exists_windingCharacter (I := 𝓡 2)
  have hDB : ∀ A, IsDiagramBasis G (D A) := fun A t =>
    ⟨d t, (hd t).1, (hd t).2.2, 1, by rw [hdA A t, one_smul]⟩
  have h2 : (-1 : ℂ) ≠ 1 := by norm_num
  have hgr := fun A => isGraded_windingClass hG hW (hDB A) h2
  have hnull : ∀ t : (S.degreeZero (windingClass W _)).L, d ⟨t, t.2.1⟩ ∈ nullDiagrams G W :=
    fun t => by
    refine ⟨(hd _).1, (hd _).2.1, ?_⟩
    simp only [(hd _).2.2]
    exact congrArg Subtype.val t.2.2
  refine rankOverCenter_of_isPuncturedClosedSurface hneg hF hζ D (fun ε => hloops ε ζ)
    (fun j => d' j 0) (fun j => ⟨P j, hPp j, hdP j⟩) M.add_mem
    (fun r r' _ hx _ hy h => M.residue_unique r r' hx hy h) (G := W.range)
    (cls := windingClass W _) (fun x => ?_) ?_ hgr (fun h4 => ⟨?_, ?_⟩)
    (fun i => s (finSumFinEquiv i)) (fun i => hs _)
    ((Equiv.sum_comp finSumFinEquiv fun i =>
      (s i : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ)).symm ▸ hssum)
    (fun i => (e i).skein o ℂ ζ) (fun i => ⟨hskein _ (heb i), ?_⟩) (fun i => ?_) (fun i j hij => ?_)
    fun i j => ?_
  · exact Subtype.ext (funext fun q => by
      rw [AddSubgroup.coe_nsmul, Pi.smul_apply, two_nsmul, ZModModule.add_self]; rfl)
  · exact hG.exists_finset_windingClass hF hW fun t => ⟨d t, (hd t).1, (hd t).2.2⟩
  · -- the twist from `-1`
    obtain ⟨i, hi⟩ : ∃ i : ℂˣ, (i : ℂ) * i = -1 :=
      ⟨Units.mk0 Complex.I Complex.I_ne_zero, Complex.I_mul_I⟩
    obtain ⟨T, hT1, hTmul, hTl⟩ := hG.exists_fourthRootTwist hfree hone
      (fun A => hG.isKauffmanValue ℂ A hE) hW hi (Canon.pow_sq_orderOf_pow_four_trichotomy ζ)
    have hspan : ∀ x ∈ Data.degreeZero (hgr (-1)),
        x ∈ Submodule.span ℂ (diagramSkein o ℂ (-1) G '' nullDiagrams G W) := fun x hx =>
      Data.mem_of_basis_mem_degreeZero (hgr (-1)) LinearMap.id
        (Submodule.span ℂ (diagramSkein o ℂ (-1) G '' nullDiagrams G W))
        (fun t => Submodule.subset_span ⟨_, hnull t, (hdA _ _).symm⟩) hx
    refine ⟨T, hT1, fun x hx y hy => hTmul x (hspan x hx) y (hspan y hy), fun t => ?_⟩
    obtain ⟨u, hu, hul⟩ := hTl _ (hnull t)
    exact ⟨u, hu, by rw [hdA, hdA, hul]⟩
  · -- class zero is even, and the threaded even skeins are central
    intro Ch hCh t
    obtain ⟨C, -, u, hu, -, -⟩ := hcurves (ζ ^ (orderOf (ζ ^ 4) ^ 2)) ⟨t, t.2.1⟩
    have h0 : u ≠ 0 ∧ SkeinAlgebra.mk o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) C.flatLift ≠ 0 := by
      have := (D (ζ ^ (orderOf (ζ ^ 4) ^ 2))).basis.ne_zero ⟨t, t.2.1⟩
      rw [hu] at this
      exact smul_ne_zero_iff.1 this
    refine hCh.map_evenSkeins_mem_center o ?_ _ (hu ▸ Submodule.smul_mem _ u
      (Submodule.subset_span ⟨C, C.isEven_of_windingEquiv_eq o h2 h0.2 fun q hq hqs => ?_, rfl⟩))
    · rw [pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
        Units.val_one]
    · refine smul_right_injective _ h0.1 ?_
      show u • _ = u • _
      rw [← map_smul, ← hu, hdA, hG.windingEquiv_diagramSkein ℂ _ hW ⟨q, hq, hqs⟩ (hd _).1,
        congrFun (hnull t).2.2 ⟨q, hq, hqs⟩]
      simp
  · obtain ⟨ht, x, hx⟩ := honce i
    have key : (c (.inl i)).skein o ℂ ζ * (c (.inl i)).skein o ℂ ζ * (e (.inl i)).skein o ℂ ζ -
          ((ζ : ℂ) ^ 2 + (↑ζ⁻¹ : ℂ) ^ 2) •
            ((c (.inl i)).skein o ℂ ζ * (e (.inl i)).skein o ℂ ζ * (c (.inl i)).skein o ℂ ζ) +
        (e (.inl i)).skein o ℂ ζ * (c (.inl i)).skein o ℂ ζ * (c (.inl i)).skein o ℂ ζ =
          -((ζ : ℂ) ^ 2 - (↑ζ⁻¹ : ℂ) ^ 2) ^ 2 • (e (.inl i)).skein o ℂ ζ :=
      QuantumCommutation.quadratic_relation_of_meet_once o ℂ ζ ht hx
    refine ⟨a (finSumFinEquiv (.inl i)) * a (finSumFinEquiv (.inl i)) *
      -((ζ : ℂ) ^ 2 - (↑ζ⁻¹ : ℂ) ^ 2) ^ 2, ?_⟩
    rw [mul_smul, ← key, hbs, Units.val_inv_eq_inv_val, inv_pow]
    simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
    simp only [mul_comm]
  · obtain ⟨hne, b, hb⟩ := htwice i
    have ha0 : a (finSumFinEquiv (.inr i)) ≠ 0 := fun h =>
      (D ζ).basis.ne_zero (s (finSumFinEquiv (.inr i))) (by rw [hbs, h, zero_smul])
    refine ⟨fun hζ4 => ?_, a (finSumFinEquiv (.inr i)) * a (finSumFinEquiv (.inr i)) * b, ?_⟩
    · rw [hbs, smul_mul_assoc, mul_smul_comm]
      exact fun h => hne hζ4 (smul_right_injective _ ha0 h)
    · rw [hbs]
      convert (hb.smul_left (a (finSumFinEquiv (.inr i)))).smul_right
        (a (finSumFinEquiv (.inr i)) * a (finSumFinEquiv (.inr i))) using 1
      simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
      ring_nf
  · rw [hbs, smul_mul_assoc, mul_smul_comm, (commute_skein_of_disjoint (hce i j hij)).eq]
  · rcases eq_or_ne i j with rfl | hij
    · rfl
    rw [hbs, hbs, smul_mul_smul_comm, smul_mul_smul_comm,
      (commute_skein_of_disjoint (hc hij)).eq, mul_comm (a _)]

end Canon.SkeinAlgebra

end
