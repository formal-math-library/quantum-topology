/-
The growth rate of a manifold cut along several tori, and of homeomorphic copies.
-/
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Rate
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Toral

/-!
# Cutting along several tori

A bound for the growth rates on all triangulations passes to homeomorphic copies, and, when
cutting along one torus keeps it, cutting along finitely many disjoint tori keeps it. With the
bound for components, the rates of the pieces add up to a bound for the rate of the manifold.

## Main results

* `TuraevViro.Assembly.upperGrowthRate_le_of_homeomorph`: transport of a bound.
* `TuraevViro.Assembly.upperGrowthRate_le_of_isCutAlong`: the bound of the cut manifold bounds
  the manifold.
* `TuraevViro.Assembly.upperGrowthRate_le_finsum_pieces`: the sum over the pieces.
-/

noncomputable section

open Set Function Topology TopManifold

namespace TuraevViro.Assembly

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']

/-- A bound for all triangulations passes along a homeomorphism. -/
theorem upperGrowthRate_le_of_homeomorph (e : M ≃ₜ M') {a : EReal}
    (h : ∀ T : GluedTetrahedra M, T.upperGrowthRate ≤ a) (T : GluedTetrahedra M') :
    T.upperGrowthRate ≤ a := by
  let T' : GluedTetrahedra M := { T with homeo := T.homeo.trans e.symm }
  have hT : T.upperGrowthRate = T'.upperGrowthRate := by
    rw [T.upperGrowthRate_eq_upperRate_invariantSO3, T'.upperGrowthRate_eq_upperRate_invariantSO3]
    rfl
  exact hT ▸ h T'

variable {X : Type} [TopologicalSpace X]

/-- What is left outside bands round tori is bounded by tori. -/
theorem IsToralManifold.compl_band (h : IsToralManifold M) {k : ℕ}
    (eX : X ≃ₜ Fin k × (Circle × Circle)) {c : X × ℝ → M} (hc : IsOpenEmbedding c) :
    IsToralManifold ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
  have := h.t2Space
  have : CompactSpace X := eX.symm.compactSpace
  have h0 : IsEmbedding fun x : X => c (x, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let e : X ≃ₜ ↥(range fun x : X => c (x, 0)) := h0.toHomeomorph
  let c' : ↥(range fun x : X => c (x, 0)) × ℝ → M := fun p => c (e.symm p.1, p.2)
  have hc' : IsOpenEmbedding c' :=
    hc.comp (e.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  have him : ∀ I : Set ℝ, c' '' {p | p.2 ∈ I} = c '' {p | p.2 ∈ I} := fun I => by
    ext y
    exact ⟨fun ⟨p, hp, hy⟩ => ⟨(e.symm p.1, p.2), hp, hy⟩, fun ⟨p, hp, hy⟩ =>
      ⟨(e p.1, p.2), hp, by simpa [c'] using hy⟩⟩
  refine h.cut (e.symm.trans eX) ⟨c', hc', fun s => ?_, ?_, ?_⟩
  · exact congrArg Subtype.val (e.apply_symm_apply s)
  · rw [him, show {p : X × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 by ext p; simp]
    exact ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  · rw [him]

/-- Taking away bands round finitely many tori keeps a bound. -/
theorem upperGrowthRate_le_of_bands (hcut : CutTorusBound) {A : ℝ} : ∀ (k : ℕ) (M : Type)
    [TopologicalSpace M], IsToralManifold M → ∀ c : (Fin k × (Circle × Circle)) × ℝ → M,
    IsOpenEmbedding c →
    (∀ T : GluedTetrahedra ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
      T.upperGrowthRate ≤ (A : EReal)) →
    ∀ T : GluedTetrahedra M, T.upperGrowthRate ≤ (A : EReal) := by
  intro k
  induction k with
  | zero =>
    intro M _ _ c _ hA
    refine upperGrowthRate_le_of_homeomorph ((Homeomorph.setCongr ?_).trans
      (Homeomorph.Set.univ M)) hA
    rw [eq_empty_of_isEmpty {p : (Fin 0 × (Circle × Circle)) × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1},
      image_empty, compl_empty]
  | succ k ih =>
    intro M _ h c hc hA
    let c₀ : (Circle × Circle) × ℝ → M := fun p => c ((0, p.1), p.2)
    have hj₀ : IsOpenEmbedding fun p : (Circle × Circle) × ℝ =>
        (((0 : Fin (k + 1)), p.1), p.2) := by
      refine ⟨((isEmbedding_prodMkRight (0 : Fin (k + 1))).prodMap IsEmbedding.id), ?_⟩
      have hr : range (fun p : (Circle × Circle) × ℝ => (((0 : Fin (k + 1)), p.1), p.2)) =
          (fun q : (Fin (k + 1) × (Circle × Circle)) × ℝ => q.1.1) ⁻¹' {0} := by
        ext q
        exact ⟨fun ⟨p, hp⟩ => hp ▸ rfl, fun hq =>
          ⟨(q.1.2, q.2), Prod.ext (Prod.ext (Eq.symm hq) rfl) rfl⟩⟩
      rw [hr]
      exact (isOpen_discrete _).preimage (by fun_prop)
    have hc₀ : IsOpenEmbedding c₀ := hc.comp hj₀
    let one : (Circle × Circle) ≃ₜ Fin 1 × (Circle × Circle) :=
      (Homeomorph.uniqueProd _ _).symm
    have hN₁ := h.compl_band one hc₀
    refine hcut M h c₀ hc₀ A ?_
    -- the other bands lie in what is left
    have hmem : ∀ p : (Fin k × (Circle × Circle)) × ℝ,
        c ((p.1.1.succ, p.1.2), p.2) ∈ (c₀ '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
      rintro p ⟨q, -, hq⟩
      exact Fin.succ_ne_zero _ (congrArg (fun z => z.1.1) (hc.injective hq)).symm
    let c₁ : (Fin k × (Circle × Circle)) × ℝ → ↥(c₀ '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ :=
      fun p => ⟨c ((p.1.1.succ, p.1.2), p.2), hmem p⟩
    have hj₁ : IsOpenEmbedding fun p : (Fin k × (Circle × Circle)) × ℝ =>
        ((p.1.1.succ, p.1.2), p.2) := by
      exact ((IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
        (Fin.succ_injective k) fun U _ => isOpen_discrete _).prodMap IsOpenEmbedding.id).prodMap
          IsOpenEmbedding.id
    have hc₁ : IsOpenEmbedding c₁ := by
      refine ⟨(hc.comp hj₁).isEmbedding.codRestrict _ hmem, ?_⟩
      rw [show range c₁ = Subtype.val ⁻¹' range (c ∘ fun p : (Fin k × (Circle × Circle)) × ℝ =>
        ((p.1.1.succ, p.1.2), p.2)) from Set.ext fun y => ⟨fun ⟨p, hp⟩ => ⟨p, hp ▸ rfl⟩,
          fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩]
      exact (hc.comp hj₁).isOpen_range.preimage continuous_subtype_val
    -- the same points are left
    have h₀ : ∀ y : ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
        (y : M) ∈ (c₀ '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := fun y ⟨q, hq, hy⟩ =>
      y.2 ⟨_, hq, hy⟩
    have h₁ : ∀ y : ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
        (⟨y, h₀ y⟩ : ↥(c₀ '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) ∈
          (c₁ '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ :=
      fun y ⟨q, hq, hy⟩ => y.2 ⟨_, hq, congrArg Subtype.val hy⟩
    have h₂ : ∀ y : ↥(c₁ '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
        (y.1.1 : M) ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
      rintro y ⟨⟨⟨i, u⟩, t⟩, hq, hy⟩
      refine Fin.cases (motive := fun i => c ((i, u), t) = y.1.1 → False) ?_ ?_ i hy
      · exact fun hy => y.1.2 ⟨(u, t), hq, hy⟩
      · exact fun j hy => y.2 ⟨((j, u), t), hq, Subtype.ext hy⟩
    exact ih _ hN₁ c₁ hc₁ (upperGrowthRate_le_of_homeomorph
      { toFun := fun y => ⟨⟨y.1, h₀ y⟩, h₁ y⟩
        invFun := fun y => ⟨y.1.1, h₂ y⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
      hA)

variable {S N : Set M} {k : ℕ}

/-- The bound for what is left on cutting along tori bounds the manifold. -/
theorem upperGrowthRate_le_of_isCutAlong (hcut : CutTorusBound) (h : IsToralManifold M)
    (eS : S ≃ₜ Fin k × (Circle × Circle)) (hN : Manifold3.IsCutAlong S N) {A : ℝ}
    (hA : ∀ T : GluedTetrahedra ↥N, T.upperGrowthRate ≤ (A : EReal)) (T : GluedTetrahedra M) :
    T.upperGrowthRate ≤ (A : EReal) := by
  obtain ⟨c, hc, -, -, hNdef⟩ := hN
  let j : (Fin k × (Circle × Circle)) × ℝ ≃ₜ ↥S × ℝ := eS.symm.prodCongr (Homeomorph.refl ℝ)
  refine upperGrowthRate_le_of_bands hcut k M h (c ∘ j) (hc.comp j.isOpenEmbedding)
    (upperGrowthRate_le_of_homeomorph (Homeomorph.setCongr ?_) hA) T
  have him : (c ∘ j) '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
    ext y
    exact ⟨fun ⟨p, hp, hy⟩ => ⟨j p, hp, hy⟩, fun ⟨p, hp, hy⟩ =>
      ⟨j.symm p, hp, by rw [comp_apply, j.apply_symm_apply]; exact hy⟩⟩
  rw [him, hNdef]

/-- The rates of the pieces add up to a bound for the rate of the manifold. -/
theorem upperGrowthRate_le_finsum_pieces (hcut : CutTorusBound) (hcomp : ComponentsBound)
    (h : IsToralManifold M) (eS : S ≃ₜ Fin k × (Circle × Circle))
    (hN : Manifold3.IsCutAlong S N) (a : ConnectedComponents ↥N → ℝ)
    (ha : ∀ (x : ↥N) (T : GluedTetrahedra ↥(connectedComponentIn N (x : M))),
      T.upperGrowthRate ≤ (a (ConnectedComponents.mk x) : EReal))
    (T : GluedTetrahedra M) : T.upperGrowthRate ≤ ((∑ᶠ C, a C : ℝ) : EReal) := by
  refine upperGrowthRate_le_of_isCutAlong hcut h eS hN (hcomp ↥N (h.cut eS hN) a fun x => ?_) T
  exact upperGrowthRate_le_of_homeomorph
    ((Homeomorph.setCongr (connectedComponentIn_eq_image x.2)).trans
      (IsEmbedding.subtypeVal.homeomorphImage _).symm) (ha x)

end TuraevViro.Assembly
