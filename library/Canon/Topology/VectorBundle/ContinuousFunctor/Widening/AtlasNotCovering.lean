import Canon.Topology.VectorBundle.ContinuousFunctor

open CategoryTheory Bundle Topology FGModuleCat RealIsoCat

namespace ContinuousFunctorWidening

/-- The plane `ℝ²` as an object of `𝒱`.

Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, §2.4.5 Definition;
Proposition 2.4.8.
Catalogue: ht-con-the-bundle-t-1-k. -/
abbrev plane : RealIsoCat.{0} := mk (Fin 2 → ℝ)

/-- The evaluation functor `(V) ↦ V` of one variable (a continuous functor).

Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, §2.4.5 Definition;
Proposition 2.4.8.
Catalogue: ht-con-the-bundle-t-1-k. -/
abbrev evalOne : (Fin 1 → RealIsoCat.{0}) ⥤ RealIsoCat.{0} :=
  Pi.eval (fun _ : Fin 1 => RealIsoCat.{0}) 0

/-- The model fibres `V₀ = ℝ²` of the one bundle `ξ₁`.

Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, §2.4.5 Definition;
Proposition 2.4.8.
Catalogue: ht-con-the-bundle-t-1-k. -/
abbrev planeModel : Fin 1 → RealIsoCat.{0} := fun _ => plane

/-- The fibres `F_b ξ₁ = ℝ²` over every `b ∈ ℝ`.

Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, §2.4.5 Definition;
Proposition 2.4.8.
Catalogue: ht-con-the-bundle-t-1-k. -/
abbrev planeFamily : ℝ → Fin 1 → RealIsoCat.{0} := fun _ _ => plane

/-- The coordinate system over `U = {b ≠ 0}` with `h_b : ℝ² → ℝ²` the dilation `v ↦ b • v`.

Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1.
Catalogue: ht-con-the-bundle-t-1-k. -/
noncomputable def punctured : LocalCoordSystem plane fun _ : ℝ => plane where
  baseSet := {b | b ≠ 0}
  isOpen_baseSet := isOpen_ne
  iso b hb := homMk (LinearEquiv.smulOfNeZero ℝ (Fin 2 → ℝ) b hb)

/-- The atlas `𝒜 0 = {punctured}`: one coordinate system, whose open set misses `0`.

Original citation: Milnor, Stasheff, Characteristic Classes, Theorem 3.6.
See more: Michor, Topics in Differential Geometry; Behzadan, Holst, Sobolev-Slobodeckij spaces on
compact manifolds, revisited, arXiv:1704.07930.
Catalogue: ht-con-the-bundle-t-1-k. -/
def puncturedAtlas :
    ∀ i : Fin 1, Set (LocalCoordSystem (planeModel i) fun b => planeFamily b i) :=
  fun _ => {punctured}

/-- The total space of `T(ξ₁)` for the evaluation functor and the plane fibres over `ℝ`.

Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, §2.4.5 Definition;
Proposition 2.4.8.
Catalogue: ht-con-the-bundle-t-1-k. -/
abbrev PlaneTotal : Type :=
  TotalSpace (FunctorModel evalOne planeModel) (FunctorBundle evalOne planeFamily)

/-- Fact (1), the declaration at the instance: for the atlas `{punctured}`, which misses `0`,
`functorBundleTopology` makes every set of points over `b = 0` open (no chart reaches them, so the
final topology is discrete there).
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, §2.4.5 Definition;
Proposition 2.4.8.
Catalogue: ht-con-the-bundle-t-1-k. -/
theorem isOpen_of_proj_eq_zero (S : Set PlaneTotal) (hS : ∀ x ∈ S, x.proj = 0) :
    IsOpen[functorBundleTopology evalOne puncturedAtlas] S := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]
  intro c hc
  convert isOpen_empty
  ext p
  simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  intro hp
  have h0 : (p.1 : ℝ) = 0 := hS _ hp
  have hmem : (p.1 : ℝ) ∈ (c 0).baseSet := p.1.2 0
  have hc0 : c 0 = punctured := Set.mem_singleton_iff.mp (hc 0)
  rw [hc0] at hmem
  exact hmem h0

/-- Fact (1), non-degenerate form: the zero vector over `b = 0` is an isolated point of the
declared total space (a vector bundle with fibre `ℝ²` over `ℝ` has no isolated point).
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, §2.4.5 Definition;
Proposition 2.4.8.
Catalogue: ht-con-the-bundle-t-1-k. -/
theorem isOpen_singleton_zero :
    IsOpen[functorBundleTopology evalOne puncturedAtlas]
      ({⟨(0 : ℝ), 0⟩} : Set PlaneTotal) :=
  isOpen_of_proj_eq_zero _ fun x hx => by rw [Set.mem_singleton_iff.mp hx]

/-- Fact (2), the dropped assumption negated at the same instance: the open sets of the atlas
`{punctured}` do not cover `ℝ` (the point `0` lies in none), whereas the print's `ξ₁` is a vector
bundle, whose local coordinate systems cover the base by the condition of local triviality.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1.
Catalogue: ht-con-the-bundle-t-1-k. -/
theorem not_covers : ¬ ∀ b : ℝ, ∃ c ∈ puncturedAtlas 0, b ∈ c.baseSet := by
  intro h
  obtain ⟨c, hc, hb⟩ := h 0
  rw [Set.mem_singleton_iff.mp hc] at hb
  exact hb rfl

/-- The global coordinate system of the trivial plane bundle over `ℝ`: `U = ℝ`, `h_b = id`.

Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1.
Catalogue: ht-con-the-bundle-t-1-k. -/
def wholeLine : LocalCoordSystem plane fun _ : ℝ => plane where
  baseSet := Set.univ
  isOpen_baseSet := isOpen_univ
  iso _ _ := 𝟙 plane

/-- The atlas `{punctured, wholeLine}`, whose open sets cover `ℝ`, as in the print.

Original citation: Milnor, Stasheff, Characteristic Classes, Theorem 3.6.
See more: Michor, Topics in Differential Geometry; Behzadan, Holst, Sobolev-Slobodeckij spaces on
compact manifolds, revisited, arXiv:1704.07930.
Catalogue: ht-con-the-bundle-t-1-k. -/
noncomputable def coveringAtlas :
    ∀ i : Fin 1, Set (LocalCoordSystem (planeModel i) fun b => planeFamily b i) :=
  fun _ => {punctured, wholeLine}

/-- The standard case back, the hypothesis: the open sets of `{punctured, wholeLine}` cover `ℝ`.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory, Definition 1.1.1.
Catalogue: ht-con-the-bundle-t-1-k. -/
theorem covers : ∀ b : ℝ, ∃ c ∈ coveringAtlas 0, b ∈ c.baseSet :=
  fun _ => ⟨wholeLine, Or.inr rfl, trivial⟩

/-- The standard case back, the conclusion: once the atlas covers `ℝ`, the point `(0, 0)` is no
longer isolated in the declared topology (the line `t ↦ (0, t • (1, 1))` is continuous into it).
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, §2.4.5 Definition,
Proposition 2.4.8; Michor, Topics in Differential Geometry.
Catalogue: ht-con-the-bundle-t-1-k. -/
theorem not_isOpen_singleton_zero_covering :
    ¬ IsOpen[functorBundleTopology evalOne coveringAtlas]
      ({⟨(0 : ℝ), 0⟩} : Set PlaneTotal) := by
  intro h
  let c : ∀ i : Fin 1, LocalCoordSystem (planeModel i) fun b => planeFamily b i :=
    fun _ => wholeLine
  have hc : ∀ i, c i ∈ coveringAtlas i := fun _ => Or.inr rfl
  have hchart : Continuous[_, functorBundleTopology evalOne coveringAtlas] (functorChart c) :=
    continuous_iff_coinduced_le.2 (le_iSup₂_of_le c hc le_rfl)
  have : IsModuleTopology ℝ (FunctorModel evalOne planeModel) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd ℝ (FunctorModel evalOne planeModel)
  let w : FunctorModel evalOne planeModel := fun _ => (1 : ℝ)
  have hline : Continuous fun t : ℝ => t • w :=
    IsModuleTopology.continuous_of_linearMap (LinearMap.toSpanSingleton ℝ _ w)
  let g : ℝ → {b // ∀ i, b ∈ (c i).baseSet} × FunctorModel evalOne planeModel :=
    fun t => (⟨0, fun _ => trivial⟩, t • w)
  have hg : Continuous g := continuous_const.prodMk hline
  let : TopologicalSpace PlaneTotal := functorBundleTopology evalOne coveringAtlas
  have hopen : IsOpen ((functorChart c ∘ g) ⁻¹' ({⟨(0 : ℝ), 0⟩} : Set PlaneTotal)) :=
    continuous_def.1 (hchart.comp hg) _ h
  have hpre : (functorChart c ∘ g) ⁻¹' ({⟨(0 : ℝ), 0⟩} : Set PlaneTotal) = {(0 : ℝ)} := by
    ext t
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
    constructor
    · intro ht
      have ht' : (TotalSpace.mk (0 : ℝ) (t • w : FunctorBundle evalOne planeFamily 0) :
          PlaneTotal) = TotalSpace.mk 0 0 := ht
      have h2 : (t • w : FunctorBundle evalOne planeFamily 0) = 0 :=
        eq_of_heq (TotalSpace.mk.inj ht').2
      have h3 : t * 1 = 0 := congrFun h2 0
      simpa using h3
    · intro ht
      subst ht
      show (TotalSpace.mk (0 : ℝ) ((0 : ℝ) • w : FunctorBundle evalOne planeFamily 0) :
        PlaneTotal) = TotalSpace.mk 0 0
      rw [zero_smul]
  rw [hpre] at hopen
  exact not_isOpen_singleton (0 : ℝ) hopen

end ContinuousFunctorWidening
