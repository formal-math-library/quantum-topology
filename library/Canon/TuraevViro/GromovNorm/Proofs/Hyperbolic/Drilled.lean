/-
The growth rate is bounded by a triangulation of the manifold less finitely many circles.
-/
import Canon.Bridge.Proofs.TuraevViro.OfOther
import Canon.Lemmas.TuraevViro.ExponentialBound
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Rate
import Canon.TuraevViro.GromovNorm.Proofs.DehnFilling
import Canon.TuraevViro.GromovNorm.Proofs.Hyperbolic.DrilledExterior

/-!
# The rate of a manifold with drilled circles

Let a gluing of tetrahedra be, off some of its vertices, the interior of a compact oriented
3-manifold bounded by tori less finitely many circles with tubes.  The manifold is a Dehn filling
of its exterior of the tubes, whose state sums at odd levels are those of the gluing, so its
growth rates are at most a universal multiple of the number of tetrahedra.

## Main results

* `TuraevViro.Drilled.upperGrowthRate_le_card`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold Real

namespace TuraevViro.Drilled

/-- Gluings by identities of the labels reverse no edge. -/
theorem hasNoReversedEdge_of_vertexMap_eq_one {σ : Type} {K : TetrahedralGluing σ}
    (hK : ∀ f, K.vertexMap f = 1) : K.HasNoReversedEdge := fun t i j hij h => by
  have := congrArg (Quot.lift (fun x : σ × Fin 4 × Fin 4 => x.2) fun x y ⟨a, _, _, e⟩ => by
    rw [← e, hK]
    rfl) h
  exact hij (congrArg Prod.fst this)

/-- A smaller norm at all large odd levels gives a smaller rate. -/
theorem upperRate_mono {u v : ℕ → ℂ}
    (h : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, ‖u r‖ ≤ ‖v r‖) : upperRate u ≤ upperRate v :=
  upperRate_le_of_norm_le_mul (v := fun _ => (1 : ℂ))
    (h.mono fun r hr => by simpa using hr) (upperRate_const one_ne_zero).le

/-- A gluing by identities whose space off the marked vertices is the connected interior of a
compact manifold bounds the rates of that manifold by its number of tetrahedra. -/
theorem upperGrowthRate_le_card_of_interior {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [ConnectedSpace ↥(TopManifold.boundary 3 N)ᶜ] {σ : Type} [Finite σ] (K : TetrahedralGluing σ)
    (hK : ∀ f, K.vertexMap f = 1) (m : σ × Fin 4 → Prop) (hm : K.RespectsGluing m)
    (φ : ↥(TopManifold.boundary 3 N)ᶜ ≃ₜ
      ↥((fun c : σ × Fin 4 => K.vertex c.1 c.2) '' {c | m c})ᶜ)
    (T : GluedTetrahedra N) :
    T.upperGrowthRate ≤ ((110 * π * Real.log 2 * Nat.card σ : ℝ) : EReal) := by
  classical
  let G : Canon.TetrahedralGluing :=
    { Tetrahedron := σ
      fintype := Fintype.ofFinite σ
      partner := K.partner
      vertexMap := K.vertexMap
      partner_partner := K.partner_partner
      partner_ne := K.partner_ne
      vertexMap_opposite := K.vertexMap_self
      vertexMap_partner := fun f => (K.vertexMap_partner f).trans (Equiv.Perm.inv_def _)
      IsIdealCorner := fun t a => m (t, a)
      isIdealCorner_glue := fun f c h => (hm f.1 f.2 c h.symm).symm }
  obtain ⟨S, hS⟩ := GluedTetrahedra.exists_toOtherGluing_eq G (Homeomorph.refl _)
  have hR : S.toOtherGluing.plain.HasNoReversedEdge := by
    rw [hS]
    exact hasNoReversedEdge_of_vertexMap_eq_one (K := G.plain) hK
  have χ : Nonempty (↥(TopManifold.boundary 3 N)ᶜ ≃ₜ {z : S.toOtherGluing.plain.space //
      S.toOtherGluing.plain.rootHeight S.toOtherGluing.plainRoots z < 1}) := by
    rw [hS]
    refine ⟨φ.trans (Homeomorph.setCongr (Set.ext fun z => ?_))⟩
    refine Iff.trans ?_ (G.plain.rootHeight_lt_one_iff G.plainRoots z).symm
    refine ⟨fun h c hc e => h ⟨c, (G.cornerClass_mem_plainRoots_iff c).1 hc, e.symm⟩, ?_⟩
    rintro h ⟨c, hc, e⟩
    exact h c ((G.cornerClass_mem_plainRoots_iff c).2 hc) e.symm
  obtain ⟨χ⟩ := χ
  calc T.upperGrowthRate = S.upperGrowthRate := by
        rw [T.upperGrowthRate_eq_upperRate_invariantSO3,
          S.upperGrowthRate_eq_upperRate_invariantSO3]
        refine limsup_congr (OddLevels.eventually_iff.2 ⟨3, fun r h3 ho => ?_⟩)
        have hA : IsPrimitiveRoot
            (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) (2 * r) := by
          rw [← IsPrimitiveRoot.coe_units_iff, Units.val_mk0]
          have h2 : Complex.exp (π * Complex.I / r) =
              Complex.exp (2 * π * Complex.I / (2 * r : ℕ)) := by
            congr 1
            push_cast
            field_simp
          rw [h2]
          exact Complex.isPrimitiveRoot_exp _ (by omega)
        simp only [levelRate]
        exact congrArg (fun z : ℂ => ((2 * π / r : ℝ) : EReal) * ENNReal.log ‖z‖ₑ)
          (S.turaevViroSO3_eq_of_offVertices hR χ T ho h3 _ hA).symm
    _ ≤ _ := by
        refine S.upperGrowthRate_le_card_tet.trans (le_of_eq ?_)
        rw [← Nat.card_eq_fintype_card, show S.Tet = σ from congrArg (·.Tetrahedron) hS]

/-- **Lane H, the topology.**  A compact oriented 3-manifold `M` bounded by tori contains `n`
disjoint tubes in its connected interior `X`.  If a gluing of tetrahedra by identities is, off its
marked vertices, `X` less the cores, then every triangulation of `M` has upper growth rate at most
`110 π log 2` times the number of tetrahedra of the gluing. -/
theorem upperGrowthRate_le_card {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ} (B : Manifold3.BoundaryTori M k)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)
    {X : Type} [TopologicalSpace X] [ConnectedSpace X] (e : ↥(TopManifold.boundary 3 M)ᶜ ≃ₜ X)
    {n : ℕ} {ν : Fin n × (Circle × ℂ) → X} (hν : IsOpenEmbedding ν)
    {σ : Type} [Finite σ] (K : TetrahedralGluing σ) (hK : ∀ f, K.vertexMap f = 1)
    (m : σ × Fin 4 → Prop) (hm : K.RespectsGluing m)
    (φ : ↥((fun c : σ × Fin 4 => K.vertex c.1 c.2) '' {c | m c})ᶜ ≃ₜ
      ↥(ν '' {p | p.2.2 = 0})ᶜ)
    (T : GluedTetrahedra M) :
    T.upperGrowthRate ≤ ((110 * π * Real.log 2 * Nat.card σ : ℝ) : EReal) := by
  have := e.symm.isEmbedding.t2Space
  have := connectedSpace_compl_cores hν
  have hν' : IsOpenEmbedding (e.symm ∘ ν) := e.symm.isOpenEmbedding.comp hν
  obtain ⟨N, _, _, _, _, BN, μN, tori, slope, hfill, ⟨c⟩⟩ := exists_exterior B μ hν'
  let d : ↥((e.symm ∘ ν) '' {p | p.2.2 = 0})ᶜ ≃ₜ ↥(ν '' {p | p.2.2 = 0})ᶜ :=
    e.subtype fun x => by
      show x ∉ _ ↔ e x ∉ _
      rw [image_comp, e.image_symm]
      rfl
  have : ConnectedSpace ↥(TopManifold.boundary 3 N)ᶜ :=
    ((c.trans d).symm.surjective.connectedSpace (c.trans d).symm.continuous)
  obtain ⟨T'⟩ := nonempty_gluedTetrahedra_of_boundaryTori BN μN
  have hN := upperGrowthRate_le_card_of_interior K hK m hm ((c.trans d).trans φ.symm) T'
  refine le_trans ?_ hN
  rcases Nat.eq_zero_or_pos (n + k) with h0 | h0
  · have : IsEmpty (Fin n) := by
      rw [show n = 0 by omega]
      infer_instance
    obtain ⟨-, ⟨e'⟩⟩ := Manifold3.isDehnFilling_isEmpty_iff.1 hfill
    exact (T'.upperGrowthRate_eq_of_homeomorph BN μN e' T).ge
  · exact upperRate_mono (OddLevels.eventually_iff.2 ⟨3, fun r h3 ho =>
      (norm_invariantOdd_le_of_boundaryTori h0 BN μN tori slope hfill T' T r ho h3).2.2.2⟩)

end TuraevViro.Drilled

end
