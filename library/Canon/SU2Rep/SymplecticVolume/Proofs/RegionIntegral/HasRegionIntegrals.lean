/-
The integrals of the traces of the curves of a curve system.
-/
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.CharacterSum
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.ContractLimit
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.RegionCut
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.WeightedMass
import Canon.SU2Rep.SymplecticVolume.Proofs.SurfaceCircle.Assembly
import Canon.Lemmas.SU2Rep.Liouville

/-!
# The region integrals

The traces of the curves of a curve system are a class function of the letters of the cut surface.
Its average near the relations of the regions tends on the one hand to a multiple of its integral
against the Liouville measure, on the other to the sum over the colourings of the regions.

## Main results

* `ConjectureProofs.SymplecticVolume.hasRegionIntegrals`: the integrals.
-/

open Matrix MeasureTheory Filter Topology WittenVolume SymplecticVolume SU2Rep Canon
open scoped ENNReal ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

namespace ConjectureProofs.SymplecticVolume

attribute [local instance] isTopologicalGroup_su2 compactSpace_su2 secondCountableTopology_su2

/-- The product of the traces of the loops along the edges is admissible. -/
theorem isAdmissible_prod_trace {κ α : Type*} [Fintype κ] {c u : κ → α}
    (hinj : Function.Injective (Sum.elim c u)) {Fs : List (Face α κ)}
    (hwf : IsWellFormed c u Fs) (hends : ∀ i, (i, false) ∈ Fs.flatMap Face.ends) :
    IsAdmissible c u Fs fun x : α → specialUnitaryGroup (Fin 2) ℂ =>
      ∏ i, (x (c i)).1.trace.re where
  congr x y h := Finset.prod_congr rfl fun i _ => by
    rw [h (c i) (.inr ⟨i, false, hends i, .inl rfl⟩)]
  gauge F hF k x := Finset.prod_congr rfl fun i _ => by
    have hl := (hwf.leftLetter_iff hinj hF (hends i)).1
    have hr := (hwf.rightLetter_iff hinj hF (hends i)).1
    by_cases h : (i, false) ∈ F.ends
    · simp only [gauge, gaugeLeft, gaugeRight, hl, hr, h, if_true, Submonoid.coe_mul]
      rw [Matrix.trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mul]
    · simp only [gauge, gaugeLeft, gaugeRight, hl, hr, h, if_false, one_mul, mul_one]

/-- The product of the traces of elements is continuous on the representation space. -/
theorem continuous_prod_trace {Γ κ : Type*} [Group Γ] [Fintype κ] (η : κ → Γ) :
    Continuous fun x : RepSpace Γ => ∏ i, RepSpace.trace (η i) x :=
  continuous_finsetProd _ fun i _ => continuous_repSpaceTrace (η i)

/-- **The region integrals.** -/
theorem hasRegionIntegrals {g : ℕ} (hg : 2 ≤ g) : HasRegionIntegrals g := by
  intro X _ hX x₀ _ _ a b hab C _
  classical
  let _ : MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup (Fin 2) ℂ) := ⟨rfl⟩
  let μ : Measure (specialUnitaryGroup (Fin 2) ℂ) := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨l, rt, nV, α, _, c, u, val, order, F, hsides, hcol, hconn, hχ, hpar, hinj, hnd, hfull,
    hcut, hloop, hends, hn⟩ := exists_regionCut X.orientation hX (x₀ := x₀) hab C
  have hsum : ∑ V : C.regions, nV V = 2 - 2 * (g : ℤ) := by
    rw [← C.finsum_regions_eq X.orientation hX hχ, ← finsum_set_coe_eq_finsum_mem,
      finsum_eq_sum_of_fintype]
  obtain ⟨χ, hχu, hχc, hlim⟩ := exists_tendsto_integral_regionSum hinj hnd hfull
    hcut.wellFormed (fun V i => (hends V i).1) (fun V i => (hends V i).2) μ hconn hn hg hsum
  let G : C(α → specialUnitaryGroup (Fin 2) ℂ, ℝ) :=
    ⟨fun x => ∏ i, (x (c i)).1.trace.re, continuous_finsetProd _ fun i _ =>
      Complex.continuous_re.comp ((continuous_subtype_val.comp (continuous_apply _)).matrix_trace)⟩
  have hG : IsAdmissible c u (order.map F) G := isAdmissible_prod_trace hinj hcut.wellFormed
    fun i => mem_flatMap_ends (List.mem_map.2 ⟨_, hfull (l i), rfl⟩) ((hends _ i).1.2 rfl)
  refine ⟨l, rt, nV, fun i => val (c i), hsides, hcol, hconn, hχ, hpar, hloop,
    integrable_liouvilleMeasure hab hg (continuous_prod_trace _), ?_⟩
  have hcutlim := tendsto_integral_cut μ hinj hab hg
    (Fs := (order.map F).map fun V => (V, χ))
    (by simpa [List.map_map, Function.comp_def] using hcut)
    (fun p hp => by
      obtain ⟨V, -, rfl⟩ := List.mem_map.1 hp
      exact ⟨hχu, hχc⟩)
    G (by simpa [List.map_map, Function.comp_def] using hG)
    ⟨fun x => ∏ i, RepSpace.trace (val (c i)) x, continuous_prod_trace _⟩ fun ρ => rfl
  have h := tendsto_nhds_unique hlim (hcutlim.congr fun n => by
    simp only [List.map_map, Function.comp_def]
    rfl)
  rw [h, volumeFactor]
  simp only [ContinuousMap.coe_mk]
  field_simp

end ConjectureProofs.SymplecticVolume
