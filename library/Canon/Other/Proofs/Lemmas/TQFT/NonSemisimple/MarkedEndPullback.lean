import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# Marked ends along carried arcs

When a map that is a local diffeomorphism near a boundary point carries an arc onto an arc with a
marked end there, the first arc has a marked end too.

## Main results

* `Canon.IsMarkedEnd.of_carriesStrand_back`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {M N : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
  [IsManifold (collarModel 2) ∞ M] [TopologicalSpace N]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) N]
  [IsManifold (collarModel 2) ∞ N]
  {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : EmbeddedRibbonGraph κ Coupon (collarModel 2) M}
  {G' : EmbeddedRibbonGraph κ Coupon (collarModel 2) N}

/-- An arc carried onto an arc with a marked end has a marked end, when the map takes the one
parametrisation of the boundary to the other and is an injective immersion near it. -/
theorem IsMarkedEnd.of_carriesStrand_back {f : M → N} {face : X → M} {face' : X → N}
    (hface : ∀ x, f (face x) = face' x) {V : Set M} (hinj : InjOn f V)
    {p : TangentBundle (𝓡 2) X} {s : Bool} {c : κ} {i : Fin G.numEdges} {i' : Fin G'.numEdges}
    {b : Fin 2} (hV : (G.edge i ((b : ℕ) : ℝ)).proj ∈ V) (hpV : face p.proj ∈ V)
    (hd : MDifferentiableAt (collarModel 2) (collarModel 2) f (face p.proj))
    (hdi : Injective (differential (collarModel 2) (collarModel 2) f (face p.proj)))
    (hfd : MDifferentiableAt (𝓡 2) (collarModel 2) face p.proj) {g : IntervalReparam}
    {F : ℝ × ℝ → TangentBundle (collarModel 2) N}
    (hF : EmbeddedRibbonGraph.CarriesStrand f G G' (Sum.inr i) (Sum.inr i') g.toFun {0, 1} F)
    (hc : G.edgeColour i = G'.edgeColour i') (h : IsMarkedEnd G' face' p s c i' b) :
    IsMarkedEnd G face p s c i b := by
  obtain ⟨hcol, hproj, hvel, a, ha, hfr⟩ := h
  set t : ℝ := ((b : ℕ) : ℝ) with ht_def
  have ht : t ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp [ht_def]
  have htb : t ∈ ({0, 1} : Set ℝ) := by fin_cases b <;> simp [ht_def]
  have hgt : g.toFun t = t := by fin_cases b <;> simp [ht_def, g.map_zero, g.map_one]
  obtain ⟨hcur, -, -, hb, hfix⟩ := hF
  have hq : (G.edge i t).proj = face p.proj := hinj hV hpV (by
    rw [show f (G.edge i t).proj = G'.curve (.inr i') (g.toFun t) from hcur t ht, hgt, hface]
    exact hproj)
  let D : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    differential (collarModel 2) (collarModel 2) f (face p.proj)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    differential (𝓡 2) (collarModel 2) face p.proj
  let A' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    differential (𝓡 2) (collarModel 2) face' p.proj
  have hA : ∀ v, A' v = D (A v) := fun v => by
    show differential (𝓡 2) (collarModel 2) face' p.proj v = _
    rw [show face' = f ∘ face from funext fun x => (hface x).symm, differential_comp hd hfd]
    rfl
  refine ⟨hc.trans hcol, hq, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have hder := EmbeddedRibbonGraph.velocity_eq_smul (T' := G') (e := .inr i) (e' := .inr i')
      (g.smooth.differentiable (by simp)) (fun _ hu => g.mem_Icc hu) hcur ht
      (show MDifferentiableAt _ _ f (G.edge i t).proj by rw [hq]; exact hd)
    have h1 : (D (A v) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        deriv g.toFun t • (G'.velocity (.inr i') t) := by
      refine Eq.trans ?_ (hder.trans (by rw [hgt]))
      show differential (collarModel 2) (collarModel 2) f (face p.proj) _ = _
      rw [show differential (collarModel 2) (collarModel 2) f (G.curve (.inr i) t) =
        differential (collarModel 2) (collarModel 2) f (face p.proj) from
          congrArg (differential (collarModel 2) (collarModel 2) f) hq]
      exact congrArg _ hv
    refine hvel ⟨(deriv g.toFun t)⁻¹ • v, ?_⟩
    show A' ((deriv g.toFun t)⁻¹ • v) = _
    rw [map_smul, hA, h1, smul_smul, inv_mul_cancel₀ (g.deriv_pos t).ne', one_smul]
  · obtain ⟨a₁, ha₁, he⟩ := hfix 1 (right_mem_Icc.2 zero_le_one) t htb
    refine ⟨a / a₁, div_pos ha ha₁, hdi ?_⟩
    have h0 : (D (G.edge i t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        (F (0, t)).2 := by
      refine Eq.trans ?_ (hb t ht).1.symm
      show differential (collarModel 2) (collarModel 2) f (face p.proj) _ =
        differential (collarModel 2) (collarModel 2) f (G.edge i t).proj _
      rw [hq]
      rfl
    have h1 : ((F (1, t)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        a • A' ((if s then (1 : ℝ) else -1) • p.2) := by
      refine ((hb t ht).2.trans ?_).trans hfr
      rw [hgt]
      rfl
    let w : EuclideanSpace ℝ (Fin 2) := (if s then (1 : ℝ) else -1) • p.2
    let y₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := (F (0, t)).2
    let y₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := (F (1, t)).2
    have he' : y₁ = a₁ • y₀ := he
    have h1' : y₁ = a • D (A w) := h1.trans (congrArg (a • ·) (hA w))
    refine h0.trans (Eq.trans ?_ (map_smul D (a / a₁) (A w)).symm)
    show y₀ = (a / a₁) • D (A w)
    rw [div_eq_inv_mul, ← smul_smul, ← h1', he', smul_smul, inv_mul_cancel₀ ha₁.ne', one_smul]

end Canon

end
