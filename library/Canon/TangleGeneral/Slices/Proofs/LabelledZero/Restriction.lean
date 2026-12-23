import Canon.Lemmas.CobordismLow.Equivariant.ExtendedRetraction
import Canon.TangleGeneral.DimensionZero.Proofs.Restriction
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Forget

/-!
# Restriction of coloured configurations to the standard simplex

Coloured configurations over the standard simplex and over the hyperplanes of its faces extend to
the extended simplex: the curves extend smoothly without meeting and each colour extends
continuously along the retraction of the extended simplex onto these pieces.  With the forgetting
of intervals this compares labelled tangles of dimension zero and coloured configurations.

## Main results

* `TangleGeneral.DimensionZero.isWeakEquivalence_colouredRestrict`.
* `TangleGeneral.DimensionZero.isWeakEquivalence_toColoured_app`: labelled tangles of dimension
  zero are levelwise weakly equivalent to coloured configurations.
-/

open CategoryTheory Simplicial Opposite InfinityCat HigherBord
open Canon (TopologicalSimplex)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionZero

variable {X : Type} [TopologicalSpace X] {d n : ℕ} {K : Fin d → SimplexCategory}

/-- Every coloured configuration over the point is a restriction. -/
theorem exists_colouredRestrict_eq_zero (σ : Coloured X K 0) :
    ∃ ρ : ColouredSpread X K 0, ρ.restrict = σ := by
  obtain ⟨ρ, hρ⟩ := exists_restrict_eq_zero σ.uncolour
  have hex : ∀ b : ρ.points, ∃ u, (u, b.1.1.restrict, b.1.2) ∈ σ.points := fun b =>
    Coloured.mem_uncolour.1 (hρ ▸ Spread.mem_restrict.2 ⟨b.1.1, b.2, rfl⟩)
  choose u hu using hex
  let c : ρ.points → C(ExtSimplex 0, X) := fun b => .const _ (u b (stdSimplex.vertex 0))
  refine ⟨.ofSpread ρ c, Coloured.ext_uncolour ?_ fun b v w hv hw => ?_⟩
  · rw [ColouredSpread.uncolour_restrict, ColouredSpread.uncolour_ofSpread, hρ]
  obtain ⟨⟨v', x⟩, hx, e⟩ := ColouredSpread.mem_restrict.1 hv
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  obtain ⟨(h : x ∈ ρ.points), (hc₀ : v' = c ⟨x, h⟩)⟩ :=
    ColouredSpread.mem_ofSpread.1 hx
  subst hc₀
  refine (ContinuousMap.ext fun t => ?_).trans (σ.colour_eq (hu ⟨x, h⟩) hw)
  exact congrArg (u ⟨x, h⟩) (Subtype.ext ((congrArg Subtype.val (subsingleton_extSimplex_zero
    (ExtCurve.extPoint (stdSimplex.vertex 0)) (ExtCurve.extPoint t)) :)))

/-- The colours over the faces of a curve and its colour over the standard simplex come from one
colour over the extended simplex. -/
theorem exists_colour_extension {τ : Fin (n + 2) → ColouredSpread X K n}
    (hττ : ∀ (j k : Fin (n + 2)) (y : ExtSimplex (n + 1)), j < k → y.1 j = 0 → y.1 k = 0 →
      ∃ (m : ℕ) (f g : Fin (m + 1) → Fin (n + 1)) (w : ExtSimplex m),
        (τ j).spatial f = (τ k).spatial g ∧ j.succAbove ∘ f = k.succAbove ∘ g ∧
          ExtSimplex.faceProj j y = ExtSimplex.map f w ∧
            ExtSimplex.faceProj k y = ExtSimplex.map g w)
    {x : ExtCurve d (n + 1)} {p : DeltaN.Cell K} {u : C(TopologicalSimplex (n + 1), X)}
    {v : Fin (n + 2) → C(ExtSimplex n, X)}
    (hv : ∀ j, (v j, x.spatial j.succAbove, p) ∈ (τ j).points)
    (hface : ∀ j, colourRestrict (v j) =
      colourPull (fun k => stdSimplex.vertex (j.succAbove k)) u) :
    ∃ c : C(ExtSimplex (n + 1), X), (∀ t, c (ExtCurve.extPoint t) = u t) ∧
      ∀ j z, c (ExtSimplex.map j.succAbove z) = v j z := by
  obtain ⟨c, hc, hc', -⟩ := CobordismLow.exists_extSimplex_extension u v
    (fun j k y hj hk => by
      wlog hjk : j < k generalizing j k
      · rcases (not_lt.1 hjk).eq_or_lt with rfl | h
        · rfl
        · exact (this k j hk hj h).symm
      obtain ⟨m, f, g, w, hfg, hfg', hwf, hwg⟩ := hττ j k y hjk hj hk
      have hcurve : (x.spatial j.succAbove).spatial f =
          (x.spatial k.succAbove).spatial g := by
        rw [← ExtCurve.spatial_comp, ← ExtCurve.spatial_comp, hfg']
      have h₁ : (colourSpatial f (v j), (x.spatial j.succAbove).spatial f, p) ∈
          ((τ j).spatial f).points := ColouredSpread.mem_spatial.2 ⟨_, hv j, rfl⟩
      have h₂ : (colourSpatial g (v k), (x.spatial k.succAbove).spatial g, p) ∈
          ((τ k).spatial g).points := ColouredSpread.mem_spatial.2 ⟨_, hv k, rfl⟩
      rw [← hfg, ← hcurve] at h₂
      rw [hwf, hwg]
      exact congrArg (fun c : C(ExtSimplex m, X) => c w)
        (((τ j).spatial f).colour_eq h₁ h₂))
    fun j y hy => by
      have hz := ExtSimplex.map_faceProj j (ExtSimplex.ofStdSimplex y) hy
      let z : TopologicalSimplex n := ⟨(ExtSimplex.faceProj j (ExtSimplex.ofStdSimplex y)).1,
        fun i => by
          rw [← ExtSimplex.map_succAbove_val_succAbove j _ i, hz]
          exact y.2.1 _,
        (ExtSimplex.faceProj j (ExtSimplex.ofStdSimplex y)).2⟩
      refine Eq.trans ?_ (congrArg (fun c : C(TopologicalSimplex n, X) => c z) (hface j)).symm
      exact congrArg u (Subtype.ext (congrArg Subtype.val
        ((ExtCurve.extPoint_affinePoint j.succAbove z).trans hz)).symm)
  exact ⟨c, hc, hc'⟩

/-- **Lifting a coloured configuration**: a coloured configuration over the standard simplex and
coloured spread configurations over its faces which restrict to its faces and agree with each
other come from one coloured spread configuration. -/
theorem exists_colouredSpread_lift (σ : Coloured X K (n + 1))
    (τ : Fin (n + 2) → ColouredSpread X K n)
    (hτσ : ∀ j, (τ j).restrict = σ.pull fun k => stdSimplex.vertex (j.succAbove k))
    (hττ : ∀ (j k : Fin (n + 2)) (y : ExtSimplex (n + 1)), j < k → y.1 j = 0 → y.1 k = 0 →
      ∃ (m : ℕ) (f g : Fin (m + 1) → Fin (n + 1)) (w : ExtSimplex m),
        (τ j).spatial f = (τ k).spatial g ∧ j.succAbove ∘ f = k.succAbove ∘ g ∧
          ExtSimplex.faceProj j y = ExtSimplex.map f w ∧
            ExtSimplex.faceProj k y = ExtSimplex.map g w) :
    ∃ ρ : ColouredSpread X K (n + 1), ρ.restrict = σ ∧
      ∀ j, ρ.spatial j.succAbove = τ j := by
  obtain ⟨ρ, hρ, hρτ⟩ := exists_spread_lift σ.uncolour (fun j => (τ j).uncolour)
    (fun j => by rw [← ColouredSpread.uncolour_restrict, hτσ, Coloured.uncolour_pull])
    fun j k y hjk hj hk => by
      obtain ⟨m, f, g, w, h, h'⟩ := hττ j k y hjk hj hk
      exact ⟨m, f, g, w, by
        rw [← ColouredSpread.uncolour_spatial, ← ColouredSpread.uncolour_spatial, h], h'⟩
  have hex : ∀ b : ρ.points, ∃ u, (u, b.1.1.restrict, b.1.2) ∈ σ.points := fun b =>
    Coloured.mem_uncolour.1 (hρ ▸ Spread.mem_restrict.2 ⟨b.1.1, b.2, rfl⟩)
  choose u hu using hex
  have hex' : ∀ (b : ρ.points) j, ∃ v, (v, b.1.1.spatial j.succAbove, b.1.2) ∈ (τ j).points :=
    fun b j => ColouredSpread.mem_uncolour.1 (hρτ j ▸ Spread.mem_spatial.2 ⟨b.1.1, b.2, rfl⟩)
  choose v hv using hex'
  have hface : ∀ b j, colourRestrict (v b j) =
      colourPull (fun k => stdSimplex.vertex (j.succAbove k)) (u b) := fun b j => by
    have h : (colourRestrict (v b j), (b.1.1.spatial j.succAbove).restrict, b.1.2) ∈
        (τ j).restrict.points := ColouredSpread.mem_restrict.2 ⟨_, hv b j, rfl⟩
    rw [hτσ j, ExtCurve.restrict_spatial] at h
    exact (σ.pull _).colour_eq h (Coloured.mem_pull.2 ⟨_, hu b, rfl⟩)
  have hext : ∀ b : ρ.points, ∃ c : C(ExtSimplex (n + 1), X),
      (∀ t, c (ExtCurve.extPoint t) = u b t) ∧
        ∀ j z, c (ExtSimplex.map j.succAbove z) = v b j z := fun b =>
    exists_colour_extension hττ (hv b) (hface b)
  choose c hc hc' using hext
  refine ⟨.ofSpread ρ c, Coloured.ext_uncolour ?_ fun b x w hx hw => ?_,
    fun j => ColouredSpread.ext_uncolour ?_ fun b x w hx hw => ?_⟩
  · rw [ColouredSpread.uncolour_restrict, ColouredSpread.uncolour_ofSpread, hρ]
  · obtain ⟨⟨x', p⟩, hp, e⟩ := ColouredSpread.mem_restrict.1 hx
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    obtain ⟨(h : p ∈ ρ.points), (hc₀ : x' = c ⟨p, h⟩)⟩ :=
      ColouredSpread.mem_ofSpread.1 hp
    subst hc₀
    exact (ContinuousMap.ext fun t => hc ⟨p, h⟩ t).trans (σ.colour_eq (hu ⟨p, h⟩) hw)
  · rw [ColouredSpread.uncolour_spatial, ColouredSpread.uncolour_ofSpread, hρτ]
  · obtain ⟨⟨x', p⟩, hp, e⟩ := ColouredSpread.mem_spatial.1 hx
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    obtain ⟨(h : p ∈ ρ.points), (hc₀ : x' = c ⟨p, h⟩)⟩ :=
      ColouredSpread.mem_ofSpread.1 hp
    subst hc₀
    exact (ContinuousMap.ext fun z => hc' ⟨p, h⟩ j z).trans
      ((τ j).colour_eq (hv ⟨p, h⟩ j) hw)

/-- **Restriction of coloured spread configurations lifts against the boundary inclusions.** -/
theorem hasLiftingProperty_colouredRestrict (K : Fin d → SimplexCategory) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι (colouredRestrict X K) := by
  refine ⟨fun {f b} sq => ?_⟩
  let σ : Coloured X K n := SSet.yonedaEquiv b
  obtain _ | n := n
  · obtain ⟨ρ, hρ⟩ := exists_colouredRestrict_eq_zero σ
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm (show (colouredSpread X K) _⦋0⦌ from ρ),
      SSet.boundary.hom_ext₀, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hρ
  let τ : Fin (n + 2) → ColouredSpread X K n := fun j =>
    SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)
  have hτσ : ∀ j, (τ j).restrict = σ.pull fun k => stdSimplex.vertex (j.succAbove k) := fun j => by
    have h : SSet.stdSimplex.δ j ≫ b = SSet.boundary.ι j ≫ f ≫ colouredRestrict X K := by
      rw [sq.w, ← Category.assoc, SSet.boundary.ι_ι]
    have h2 := congrArg SSet.yonedaEquiv h
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp] at h2
    exact h2.symm
  have hττ : ∀ (j k : Fin (n + 2)) (y : ExtSimplex (n + 1)), j < k → y.1 j = 0 → y.1 k = 0 →
      ∃ (m : ℕ) (f g : Fin (m + 1) → Fin (n + 1)) (w : ExtSimplex m),
        (τ j).spatial f = (τ k).spatial g ∧ j.succAbove ∘ f = k.succAbove ∘ g ∧
          ExtSimplex.faceProj j y = ExtSimplex.map f w ∧
            ExtSimplex.faceProj k y = ExtSimplex.map g w := fun j k y hjk hj hk => by
    obtain ⟨m, f₀, g₀, w, hδ, h'⟩ := exists_common_face j k y hjk hj hk
    obtain ⟨f', g', rfl, rfl, hc⟩ := hδ f
    exact ⟨m, _, _, w, hc, h'⟩
  obtain ⟨ρ, hρ, hρτ⟩ := exists_colouredSpread_lift σ τ hτσ hττ
  refine CommSq.HasLift.mk'
    { l := SSet.yonedaEquiv.symm (show (colouredSpread X K) _⦋n + 1⦌ from ρ)
      fac_left := SSet.boundary.hom_ext fun j => ?_
      fac_right := ?_ }
  · apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact hρτ j
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hρ

/-- **Restriction of coloured spread configurations is a weak equivalence.** -/
theorem isWeakEquivalence_colouredRestrict (K : Fin d → SimplexCategory) :
    HigherCat.IsWeakEquivalence (colouredRestrict X K) := by
  have h : (MorphismProperty.monomorphisms SSet.{0}).rlp (colouredRestrict X K) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hasLiftingProperty_colouredRestrict K n
  exact CobordismLow.isWeakEquivalence_of_rlp
    fun i _ => h i (MorphismProperty.monomorphisms.infer_property i)

/-- **Labelled tangles of dimension zero are levelwise weakly equivalent to coloured
configurations.** -/
theorem isWeakEquivalence_toColoured_app {k : ℕ}
    (a : C(X, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))))
    (K : (Fin (k + 0) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((toColoured a).app K) :=
  (isWeakEquivalence_toColouredSpreadHom K.unop a).comp
    (isWeakEquivalence_colouredRestrict K.unop)

end TangleGeneral.DimensionZero
