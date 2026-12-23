import Canon.Lemmas.Links2.SpherePoints

/-!
# The assembly map of an infinite loop space

The infinite loop space of a spectrum `E` is a Γ-space, `⟨m⟩ ↦ Ω^∞ (E ∧ ⟨m⟩)`, and so it gives a
spectrum.  This spectrum maps to the spectrum of the infinite loop spaces `Ω^∞ (E ∧ S^n)`.

## Main definitions

* `Published2.Spectrum.assembly E`: the assembly map.
-/

open CategoryTheory CobordismProgram Published2.SpectrumFamilies Published2.SpherePoints

namespace Published2.Spectrum

/-- The **assembly map** of a spectrum `E`: the map from the spectrum of the Γ-space
`⟨m⟩ ↦ Ω^∞ (E ∧ ⟨m⟩)` to the spectrum with the levels `Ω^∞ (E ∧ S^n)`.

A simplex of degree `k` of the level `n` of the first spectrum is a simplex of `Ω^∞ (E ∧ ⟨m⟩)`, where
`⟨m⟩` is the set of the elements of degree `k` of the simplicial sphere `S^n`.  It is represented by
loops `γ_t` in `E_q ∧ ⟨m⟩` for the points `t` of the topological simplex.  Each element of `⟨m⟩` is a
singular simplex `σ` of the topological sphere, and the loop `γ_t` goes to the loop in `E_q ∧ S^n` with
the value `[y, σ(t)]` where `γ_t` has the value `[y, σ]`.

See more: standard notion (Bousfield and Friedlander, Homotopy theory of Γ-spaces, spectra, and bisimplicial sets)
Convention: the spectra are spectra of simplicial sets. -/
noncomputable def assembly (E : SequentialSpectrum.{0}) :
    deloopingSpectrumSSet (infiniteLoopGamma E) ⟶ sphereLevels.obj E :=
  SSet.Spectrum.Hom.mk
    (fun n =>
      { app := fun k => ↾Quot.lift
          (fun a => a.elim (((sphereLevels.obj E).base n).app k PUnit.unit) fun a =>
            diagonal _ k ((infiniteLoop.map (points E n k)).app k a))
          (by rintro _ _ ⟨rfl, a, rfl⟩; exact diagonal_map_points_fromZero a)
        naturality := fun k l θ => by
          ext ⟨_ | a⟩
          · exact NatTrans.naturality_apply ((sphereLevels.obj E).base n) θ PUnit.unit
          · exact diagonal_map_points_map θ a })
    (fun n => rfl)
    (fun n => by
      ext k ⟨⟨_ | a⟩, e⟩
      · exact (congrArg (fun f => f.app k (PUnit.unit, e)) ((sphereLevels.obj E).σ_base n)).symm
      · exact (congrArg (fun a => diagonal _ k ((infiniteLoop.map (points E (n + 1) k)).app k a))
          (((infiniteLoopGamma E).obj ((sphereIndex (n + 1)).obj k)).map_id_apply k _)).trans
            (diagonal_map_points_sliceMap e a))

end Published2.Spectrum
