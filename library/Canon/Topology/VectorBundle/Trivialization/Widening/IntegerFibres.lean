import Canon.Topology.VectorBundle.Trivialization

open Bundle Set

namespace Bundle.BundleMapWidening

/-- Outside the usual regime: the bundle map `⟨b, v⟩ ↦ ⟨b + 1, -v⟩` of the trivial bundle
`ℝ × ℤ` (fibres `ℤ`-modules, `ℤ` discrete), covering the translation `b ↦ b + 1`, each fibre
carried onto the next by the `ℤ`-linear isomorphism `v ↦ -v`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Sossinsky, Topology-2, 12.1; May, A Concise Course in Algebraic Topology, Ch. 23, §1;
Nicolaescu, Lectures on the Geometry of Manifolds.
Catalogue: ht-def-bundle-map. -/
def shiftNeg : BundleMap ℤ ℤ (Trivial ℝ ℤ) ℤ (Trivial ℝ ℤ) where
  baseMap b := b + 1
  fiberEquiv _ := LinearEquiv.neg ℤ
  continuous_toFun := by
    have h := (Trivial.homeomorphProd ℝ ℤ).continuous
    exact (Trivial.homeomorphProd ℝ ℤ).symm.continuous.comp
      ((h.fst.add continuous_const).prodMk h.snd.neg)

/-- `shiftNeg` sends `⟨b, v⟩` to `⟨b + 1, -v⟩`; it moves every point of the base and is not the
identity on any fibre, e.g. `⟨0, 1⟩ ↦ ⟨1, -1⟩`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: May, A Concise Course in Algebraic Topology, Ch. 23, §1; Michor, Topics in Differential
Geometry, 18.10; Nicolaescu, Lectures on the Geometry of Manifolds.
Catalogue: ht-def-bundle-map. -/
theorem shiftNeg_toFun (b : ℝ) (v : ℤ) :
    shiftNeg.toFun ⟨b, v⟩ = ⟨b + 1, -v⟩ ∧ shiftNeg.baseMap b ≠ b ∧
      (v ≠ 0 → shiftNeg.fiberEquiv b v ≠ v) :=
  ⟨rfl, fun h => by simp [shiftNeg] at h, fun hv h => hv (by
    change -v = v at h
    omega)⟩

/-- The usual standing assumption fails of the fibres `ℤ`: there is no real vector space
structure on the additive group `ℤ` (it would make `1 = ½ • 1 + ½ • 1` even).
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Sossinsky, Topology-2, 12.1; May, A Concise Course in Algebraic Topology, Ch. 23, §1;
Nicolaescu, Lectures on the Geometry of Manifolds.
Catalogue: ht-def-bundle-map. -/
theorem isEmpty_module_real_int : IsEmpty (Module ℝ ℤ) :=
  ⟨fun _ => by
    have h : ((1 / 2 : ℝ) • (1 : ℤ)) + ((1 / 2 : ℝ) • (1 : ℤ)) = 1 := by
      rw [← add_smul]
      norm_num
    omega⟩

/-- An instance of the usual case given back: over real scalars, `⟨b, v⟩ ↦ ⟨b + 1, -v⟩` is a
bundle map of
the real line bundle `ℝ × ℝ`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Sossinsky, Topology-2, 12.1; May, A Concise Course in Algebraic Topology, Ch. 23, §1;
Nicolaescu, Lectures on the Geometry of Manifolds.
Catalogue: ht-def-bundle-map. -/
theorem exists_bundleMap_real_shiftNeg :
    ∃ g : BundleMap ℝ ℝ (Trivial ℝ ℝ) ℝ (Trivial ℝ ℝ),
      ∀ (b v : ℝ), g.toFun ⟨b, v⟩ = ⟨b + 1, -v⟩ := by
  refine ⟨⟨fun b => b + 1, fun _ => LinearEquiv.neg ℝ, ?_⟩, fun _ _ => rfl⟩
  have h := (Trivial.homeomorphProd ℝ ℝ).continuous
  exact (Trivial.homeomorphProd ℝ ℝ).symm.continuous.comp
    ((h.fst.add continuous_const).prodMk h.snd.neg)

end Bundle.BundleMapWidening
