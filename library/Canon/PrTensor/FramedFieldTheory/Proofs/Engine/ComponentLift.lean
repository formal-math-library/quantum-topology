/-
Weak equivalences onto unions of path components in pure subdiagrams.
-/
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.WeakEquivalence

/-!
# Weak equivalences onto unions of components

A natural map of supported functors may land in a union of path components of its target, as the
degeneracy of a simplicial space does in the invertible arrows. When it is a weak equivalence
onto that union at the whole diagram, it is one onto the corresponding union at a pure
subdiagram.

## Main results

* `BraidedDualizability.FFTEngine.isWeakEquivalence_lift_sub`
-/

universe v

open CategoryTheory Opposite Simplicial HigherCat MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Limits

namespace BraidedDualizability.FFTEngine

/-- The two ends of a path have the same path component at every vertex. -/
theorem π₀_mk_app_eq_of_path {K Y : SSet.{v}} (q : (Δ[1] : SSet.{v}) ⊗ K ⟶ Y) (k : K _⦋0⦌)
    (i : Fin 2) :
    SSet.π₀.mk (q.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i, k)) =
      SSet.π₀.mk (q.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1, k)) := by
  let γ : (Δ[1] : SSet.{v}) ⟶ Y := lift (𝟙 _) (SSet.const k) ≫ q
  have hγ : ∀ j : Fin 2, γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j) =
      q.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j, k) := fun j => by
    have hk : (SSet.const k : (Δ[1] : SSet.{v}) ⟶ K).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm j) = k := SSet.const_app_vertex _ _
    exact congrArg (fun z => q.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j, z)) hk
  rw [← hγ, ← hγ, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
  refine congrArg (SSet.mapπ₀ γ) ?_
  fin_cases i
  · exact SSet.π₀.sound (SSet.Edge.mk (SSet.stdSimplex.edge 1 0 1 (by simp))
      (by ext t; fin_cases t; rfl) (by ext t; fin_cases t; rfl))
  · rfl

/-- A simplex of the homotopy fibre product of `f` and an identity whose end lies in a union of
path components has its path there. -/
theorem range_uncurry_path_le {K A Y : SSet.{v}} {f : A ⟶ Y} (l : K ⟶ hoPullback f (𝟙 Y))
    {U : Y.Subcomplex} (t : K ⟶ (U : SSet.{v})) (ht : l ≫ hoPullback.snd f (𝟙 Y) = t ≫ U.ι)
    (hU : ∀ {T : SSet.{v}} (h : T ⟶ Y),
      (∀ x, ∃ y ∈ U.obj (op ⦋0⦌), SSet.π₀.mk (h.app _ x) = SSet.π₀.mk y) →
        SSet.Subcomplex.range h ≤ U) :
    SSet.Subcomplex.range (uncurry (l ≫ hoPullback.path f (𝟙 Y))) ≤ U := by
  refine hU _ fun x => ⟨((t ≫ U.ι).app _ x.2), (t.app _ x.2).2, ?_⟩
  obtain ⟨j, hj⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x.1
  have h₁ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 K) ≫
      uncurry (l ≫ hoPullback.path f (𝟙 Y)) = t ≫ U.ι := by
    rw [← ht]
    have h := congrArg (l ≫ ·) (hoPullback.condition₁ f (𝟙 Y))
    simp only [Category.comp_id] at h
    rw [h, pathSpace.ev, uncurry_eq]
    simp only [← Category.assoc]
    congr 1
  obtain ⟨x₁, x₂⟩ := x
  dsimp only at hj ⊢
  subst hj
  rw [π₀_mk_app_eq_of_path, ← h₁]
  refine congrArg SSet.π₀.mk ?_
  refine congrArg (fun z => (uncurry (l ≫ hoPullback.path f (𝟙 Y))).app _ (z, x₂)) ?_
  exact (SSet.const_app_vertex _ _).symm

variable {n : ℕ} {X : Diagram.{v} n} {B : Set (El X)} (hB : IsPureSet B)
  {Φ Ψ : Diagram.{v} n ⥤ SSet.{v}}

include hB in
/-- **Weak equivalences onto unions of components in pure subdiagrams.** -/
theorem isWeakEquivalence_lift_sub (hΦ : IsSupportedSpace Φ) (hΨ : IsSupportedSpace Ψ) (τ : Φ ⟶ Ψ)
    [SSet.KanComplex (Φ.obj X)] [SSet.KanComplex (Ψ.obj X)]
    {V : (Ψ.obj X).Subcomplex} {V' : (Ψ.obj (sub B hB.isClosedSet)).Subcomplex}
    [SSet.KanComplex (V : SSet.{v})] [SSet.KanComplex (V' : SSet.{v})]
    (c : (V' : SSet.{v}) ⟶ V) (hc : c ≫ V.ι = V'.ι ≫ Ψ.map (subι B hB.isClosedSet))
    (hV' : ∀ {T : SSet.{v}} (h : T ⟶ Ψ.obj (sub B hB.isClosedSet)),
      (∀ x, ∃ y ∈ V'.obj (op ⦋0⦌), SSet.π₀.mk (h.app _ x) = SSet.π₀.mk y) →
        SSet.Subcomplex.range h ≤ V')
    (g : Φ.obj X ⟶ (V : SSet.{v})) (hg : g ≫ V.ι = τ.app X)
    (g' : Φ.obj (sub B hB.isClosedSet) ⟶ (V' : SSet.{v}))
    (hg' : g' ≫ V'.ι = τ.app (sub B hB.isClosedSet))
    (h : IsWeakEquivalence g) : IsWeakEquivalence g' := by
  have := kanComplex_sub hB hΦ
  have := kanComplex_sub hB hΨ
  rw [isWeakEquivalence_iff_boundary] at h ⊢
  intro m s t w
  let ι := subι B hB.isClosedSet
  have hgc : g' ≫ c = Φ.map ι ≫ g := by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, hc, reassoc_of% hg', hg]
    exact (τ.naturality ι).symm
  -- into the unions of the whole diagram
  obtain ⟨l₀, hl₀, hl₀'⟩ := h m
    (s ≫ hoPullback.map (Φ.map ι) c c hgc (by simp)) (t ≫ c)
    (by rw [Category.assoc, hoPullback.map_snd, reassoc_of% w])
  -- down to the subdiagram
  let P := hoPullbackFunctor τ (𝟙 Ψ)
  have hP : IsSupportedSpace P := hΦ.hoPullback hΨ hΨ τ (𝟙 Ψ)
  let p : P ⟶ Ψ :=
    { app := fun Y => hoPullback.snd (τ.app Y) ((𝟙 Ψ : Ψ ⟶ Ψ).app Y)
      naturality := fun _ _ α => hoPullback.map_snd _ _ _ (τ.naturality α).symm
        ((𝟙 Ψ : Ψ ⟶ Ψ).naturality α).symm }
  let ρ : homsFrom Δ[m] P ⟶ pairs (homsFrom (∂Δ[m] : SSet.{v}) P) (homsFrom Δ[m] Ψ) :=
    { app := fun Y => ↾fun l : Δ[m] ⟶ P.obj Y =>
        ((∂Δ[m] : (Δ[m] : SSet.{v}).Subcomplex).ι ≫ l, l ≫ p.app Y)
      naturality := fun Y Y' α => by
        ext l
        refine Prod.ext ?_ ?_
        · exact (Category.assoc _ _ _).symm
        · exact (Category.assoc _ (P.map α) (p.app Y')).trans ((congrArg (_ ≫ ·)
            (p.naturality α)).trans (Category.assoc _ (p.app Y) (Ψ.map α)).symm) }
  let i := hoPullback.map (f := g') (g := 𝟙 _) (f' := τ.app (sub B hB.isClosedSet))
    (g' := 𝟙 _) (𝟙 _) V'.ι V'.ι (by simp [hg']) (by simp)
  obtain ⟨(l : Δ[m] ⟶ hoPullback (τ.app (sub B hB.isClosedSet))
      (𝟙 (Ψ.obj (sub B hB.isClosedSet)))), hl⟩ := (hP _ (countable_stdSimplex_obj _)).exists_lift
    ((hP _ (countable_boundary_obj m)).pairs (hΨ _ (countable_stdSimplex_obj _))) ρ hB
    (s ≫ i, t ≫ V'.ι)
    ⟨l₀ ≫ hoPullback.map (f' := τ.app X) (g' := 𝟙 _) (𝟙 _) V.ι V.ι (by simp [hg]) (by simp),
      by
        refine Prod.ext ?_ ?_
        · change (∂Δ[m] : (Δ[m] : SSet.{v}).Subcomplex).ι ≫ l₀ ≫ _ =
            (s ≫ i) ≫ hoPullback.map (f' := τ.app X) (g' := 𝟙 _) (Φ.map ι) (Ψ.map ι) (Ψ.map ι)
              (τ.naturality ι).symm (by simp)
          rw [reassoc_of% hl₀, Category.assoc, hoPullback.map_comp, hoPullback.map_comp]
          congr 2 <;> simp [hc, ι]
        · change (l₀ ≫ _) ≫ hoPullback.snd (τ.app X) (𝟙 _) = (t ≫ V'.ι) ≫ Ψ.map ι
          rw [Category.assoc, hoPullback.map_snd, reassoc_of% hl₀', hc, Category.assoc]⟩
  have hl₁ : (∂Δ[m] : (Δ[m] : SSet.{v}).Subcomplex).ι ≫ l = s ≫ i := congrArg Prod.fst hl
  have hl₂ : l ≫ hoPullback.snd (τ.app (sub B hB.isClosedSet)) (𝟙 _) = t ≫ V'.ι :=
    congrArg Prod.snd hl
  -- back into the union
  have hr := range_uncurry_path_le l t hl₂ hV'
  let q := SSet.Subcomplex.lift _ hr
  have hq : curry q ≫ (ihom Δ[1]).map V'.ι =
      l ≫ hoPullback.path (τ.app (sub B hB.isClosedSet)) (𝟙 _) := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, SSet.Subcomplex.lift_ι]
  have e₀ : (l ≫ hoPullback.fst (τ.app (sub B hB.isClosedSet)) (𝟙 _)) ≫ g' =
      curry q ≫ pathSpace.ev _ 0 := by
    rw [← cancel_mono V'.ι, Category.assoc, hg', Category.assoc, hoPullback.condition₀,
      Category.assoc, ← pathSpace.map_ev, reassoc_of% hq]
  have e₁ : t ≫ 𝟙 _ = curry q ≫ pathSpace.ev _ 1 := by
    rw [← cancel_mono V'.ι, Category.comp_id, Category.assoc, ← pathSpace.map_ev, reassoc_of% hq,
      ← hl₂]
    simpa using congrArg (l ≫ ·) (hoPullback.condition₁ (τ.app (sub B hB.isClosedSet)) (𝟙 _))
  refine ⟨hoPullback.mk (l ≫ hoPullback.fst _ _) t (curry q) e₀ e₁, ?_, by simp⟩
  apply hoPullback.hom_ext
  · rw [Category.assoc, hoPullback.mk_fst, reassoc_of% hl₁]
    simp [i]
  · rw [Category.assoc, hoPullback.mk_snd, w]
  · rw [← cancel_mono ((ihom (Δ[1] : SSet.{v})).map V'.ι), Category.assoc, Category.assoc,
      hoPullback.mk_path_assoc, hq, reassoc_of% hl₁]
    simp [i]

end BraidedDualizability.FFTEngine
