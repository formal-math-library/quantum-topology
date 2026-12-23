import Canon.Lemmas.FloerAnalysis.Diagram.CliffordPointed
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.Links2.HeegaardDiagram.SphereTurn
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Published2.AmbientIsotopy.Operations
import Canon.Published2.HeegaardDiagram.Embedded

/-!
# Tests for embedded Heegaard diagrams and their moves

* The embedded diagrams are the diagrams of the manifold together with an embedding; the standard
  diagram of genus one of the three-sphere is an example.
* An ambient isotopy carries every diagram along; the relation is symmetric.
* Every diagram differs from itself by a move of the circles, the constant one.
* Moves keep the number of basepoints; a stabilisation adds one circle of each kind and a handle,
  and the new lower circle meets the upper circles in one point.
-/

namespace Published2.HeegaardDiagram.EmbeddedSanity

open scoped Manifold ContDiff
open EmbeddedDiagram Metric Set

section Property

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {P : Set M} {D D' : EmbeddedDiagram o}

/-- The diagrams of a manifold are those that have an embedding. -/
theorem isDiagramOf_iff (D : FloerAnalysis.PointedDiagram) :
    D.IsDiagramOf o ↔ ∃ E : EmbeddedDiagram o, E.toPointedDiagram = D := by
  constructor
  · rintro ⟨H₁, H₂, ι, h⟩
    exact ⟨⟨D, H₁, H₂, ι, h⟩, rfl⟩
  · rintro ⟨E, rfl⟩
    exact ⟨E.lowerBody, E.upperBody, E.inclusion, E.isDiagram⟩

/-- The surface of an embedded diagram has no self-intersections. -/
theorem inclusion_injective (D : EmbeddedDiagram o) : Function.Injective D.inclusion :=
  D.isDiagram.complexStructure.isEmbedding.injective

/-- The end of an ambient isotopy carries every diagram along. -/
theorem exists_isAmbientIsotopic (D : EmbeddedDiagram o) (F : AmbientIsotopy (𝓡 3) M)
    (hF : ∀ t, ∀ p ∈ P, F.stage t p = p) :
    ∃ D' : EmbeddedDiagram o, IsAmbientIsotopic P D D' ∧
      D'.lowerBody = F.stage 1 '' D.lowerBody := by
  have ho : o.Preserves o (F.stage 1) := o.preserves_of_diffeomorph_family F.stage
    (contMDiff_snd.comp F.track.contMDiff)
    (Diffeomorph.ext fun x => congrArg Prod.snd (F.track_zero x)) 1
  exact ⟨⟨D.toPointedDiagram, F.stage 1 '' D.lowerBody, F.stage 1 '' D.upperBody,
    F.stage 1 ∘ D.inclusion, D.isDiagram.map_diffeomorph _ ho⟩,
    ⟨F, hF, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The points of `P` stay in their bodies. -/
theorem mem_lowerBody_iff (h : IsAmbientIsotopic P D D') {p : M} (hp : p ∈ P) :
    p ∈ D'.lowerBody ↔ p ∈ D.lowerBody := by
  obtain ⟨F, hP, hl, -⟩ := h
  rw [← hl]
  nth_rw 1 [← hP 1 p hp]
  exact (F.stage 1).injective.mem_set_image

/-- An ambient isotopy can be run backwards. -/
theorem isAmbientIsotopic_symm (h : IsAmbientIsotopic P D D') : IsAmbientIsotopic P D' D := by
  obtain ⟨F, hP, hl, hu, hL, hU, hw⟩ := h
  have hinv : ∀ x, F.symm.stage 1 (F.stage 1 x) = x := fun x => (F.stage 1).symm_apply_apply x
  have himage : ∀ A : Set M, F.symm.stage 1 '' (F.stage 1 '' A) = A := fun A => by
    simp [image_image, hinv]
  have hcomp : ∀ (f : M → M) {n : ℕ} (γ : Fin n → Circle → M),
      (range fun i => range (f ∘ γ i)) = image f '' range fun i => range (γ i) := fun f n γ => by
    rw [← range_comp]
    exact congrArg range (funext fun i => range_comp f (γ i))
  refine ⟨F.symm, fun t p hp => ?_, by rw [← hl, himage], by rw [← hu, himage], ?_, ?_, ?_⟩
  · exact (F.stage t).symm_apply_eq.2 (hP t p hp).symm
  · rw [hcomp, ← hL, hcomp, image_image]
    simp [himage]
  · rw [hcomp, ← hU, hcomp, image_image]
    simp [himage]
  · rw [range_comp, ← hw, range_comp (F.stage 1), himage]

/-- Every diagram differs from itself by a move of the circles, the constant one. -/
theorem isCircleMove_self (D : EmbeddedDiagram o) : IsCircleMove D D := by
  have hdis : ∀ δ : Fin D.d → Circle → D.Surface,
      (∀ i, range (δ i) ⊆ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) →
        ∀ i, Disjoint (range (δ i)) (range D.w) := fun δ hδ i => by
    rw [disjoint_right]
    rintro _ ⟨m, rfl⟩ hx
    exact D.w_notMem m (hδ i hx)
  refine ⟨rfl, rfl, Diffeomorph.refl _ _ _, rfl, image_id _, .inl ⟨?_, ?_⟩⟩
  · exact ⟨fun i p => D.lower i p.2,
      fun i => (D.lower_isSmoothEmbedding i).contMDiff.comp contMDiff_snd, rfl, rfl, fun _ _ =>
        ⟨fun i => ⟨D.lower_isSmoothEmbedding i, hdis D.lower (fun i =>
          subset_union_of_subset_left (subset_iUnion (fun i => range (D.lower i)) i) _) i⟩,
          D.lower_disjoint⟩⟩
  · exact ⟨fun i p => D.upper i p.2,
      fun i => (D.upper_isSmoothEmbedding i).contMDiff.comp contMDiff_snd, rfl, rfl, fun _ _ =>
        ⟨fun i => ⟨D.upper_isSmoothEmbedding i, hdis D.upper (fun i =>
          subset_union_of_subset_right (subset_iUnion (fun i => range (D.upper i)) i) _) i⟩,
          D.upper_disjoint⟩⟩

/-- The constant move of the circles is an elementary move. -/
theorem isElementaryMove_self (D : EmbeddedDiagram o) : IsElementaryMove P D D :=
  .inr (.inl (isCircleMove_self D))

/-- A stabilisation keeps the basepoints and adds one circle of each kind and a handle. -/
theorem card_eq_of_isLocalStabilisation (h : IsLocalStabilisation D D') :
    D'.k = D.k ∧ D'.d = D.d + 1 ∧ D'.genus = D.genus + 1 := by
  have hι : ∀ E : EmbeddedDiagram o, Function.Injective E.inclusion := inclusion_injective
  obtain ⟨φ, -, -, -, hl, -, -, -, -, hw, A, B, x, hAB, hx, hL, -⟩ := h
  have hcard : ∀ E : EmbeddedDiagram o,
      (range fun i => range (E.inclusion ∘ E.lower i)).ncard = E.d := fun E => by
    rw [ncard_range_of_injective fun i j hij => ?_, Nat.card_fin]
    by_contra hne
    obtain ⟨t, ht⟩ : E.inclusion (E.lower i 1) ∈ range (E.inclusion ∘ E.lower j) :=
      hij ▸ mem_range_self (1 : Circle)
    exact disjoint_left.1 (E.lower_disjoint hne) (mem_range_self 1) ⟨t, hι E ht⟩
  have hk : D'.k = D.k := by
    have h1 := congrArg Set.ncard hw
    rwa [ncard_range_of_injective ((hι D').comp D'.w_injective),
      ncard_range_of_injective ((hι D).comp D.w_injective), Nat.card_fin, Nat.card_fin] at h1
  have hxA : x ∈ A := (hx ▸ mem_singleton x : x ∈ A ∩ B).1
  have hA : A ∉ range fun i => range (D.inclusion ∘ D.lower i) := by
    rintro ⟨i, hi⟩
    have h1 : x ∈ range φ := image_subset_range _ _ (hAB (.inl hxA))
    exact disjoint_left.1 (hl i) h1 (hi.ge hxA)
  have hd : D'.d = D.d + 1 := by
    rw [← hcard D', hL, ncard_insert_of_notMem hA (finite_range _), hcard D]
  have := D.d_add_one
  have := D'.d_add_one
  exact ⟨hk, hd, by omega⟩

/-- No diagram is a stabilisation of itself. -/
theorem not_isLocalStabilisation_self (D : EmbeddedDiagram o) : ¬ IsLocalStabilisation D D :=
  fun h => by
    have := (card_eq_of_isLocalStabilisation h).2.1
    omega

/-- After a stabilisation one of the lower circles meets the upper circles in one point. -/
theorem exists_lower_of_isLocalStabilisation (h : IsLocalStabilisation D D') :
    ∃ (i : Fin D'.d) (x : D'.Surface), range (D'.lower i) ∩ ⋃ j, range (D'.upper j) = {x} := by
  have hι : Function.Injective D'.inclusion := inclusion_injective D'
  obtain ⟨φ, -, -, -, -, hu, -, -, -, -, A, B, x, hAB, hx, hL, hU⟩ := h
  obtain ⟨a, ha⟩ : A ∈ range fun i => range (D'.inclusion ∘ D'.lower i) := hL ▸ mem_insert A _
  obtain ⟨b, hb⟩ : B ∈ range fun i => range (D'.inclusion ∘ D'.upper i) := hU ▸ mem_insert B _
  have hxAB : x ∈ A ∩ B := hx ▸ mem_singleton x
  obtain ⟨s, hs⟩ : x ∈ range (D'.inclusion ∘ D'.lower a) := ha.ge hxAB.1
  obtain ⟨t, ht⟩ : x ∈ range (D'.inclusion ∘ D'.upper b) := hb.ge hxAB.2
  refine ⟨a, D'.lower a s, Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_range_self s,
    mem_iUnion.2 ⟨b, t, hι (ht.trans hs.symm)⟩⟩)⟩
  rintro _ ⟨⟨u, rfl⟩, hy⟩
  obtain ⟨j, v, hv⟩ := mem_iUnion.1 hy
  have hyA : D'.inclusion (D'.lower a u) ∈ A := ha.le (mem_range_self u)
  have hyj : D'.inclusion (D'.lower a u) ∈ range (D'.inclusion ∘ D'.upper j) :=
    ⟨v, congrArg D'.inclusion hv⟩
  have hj : range (D'.inclusion ∘ D'.upper j) ∈
      insert B (range fun i => range (D.inclusion ∘ D.upper i)) :=
    hU ▸ mem_range_self (f := fun i => range (D'.inclusion ∘ D'.upper i)) j
  rcases hj with hj | ⟨i, hi⟩
  · have h1 : D'.inclusion (D'.lower a u) ∈ A ∩ B := ⟨hyA, hj ▸ hyj⟩
    rw [hx, mem_singleton_iff, ← hs] at h1
    exact hι h1
  · exact (disjoint_left.1 (hu i) (image_subset_range _ _ (hAB (.inl hyA))) (hi.ge hyj)).elim

/-- A move relative to the basepoints of a diagram keeps them in their places. -/
theorem basepoints_eq_of_isEmbeddedMove (h : IsEmbeddedMove P D D')
    (hP : range (D.inclusion ∘ D.w) ⊆ P) :
    range (D'.inclusion ∘ D'.w) = range (D.inclusion ∘ D.w) := by
  have key : ∀ {E E' : EmbeddedDiagram o}, IsElementaryMove P E E' →
      range (E.inclusion ∘ E.w) ⊆ P ∨ range (E'.inclusion ∘ E'.w) ⊆ P →
        range (E'.inclusion ∘ E'.w) = range (E.inclusion ∘ E.w) := by
    intro E E' h hP
    rcases h with ⟨F, hF, -, -, -, -, hw⟩ | ⟨-, -, e, he, hw, -⟩ |
      ⟨-, -, -, -, -, -, -, -, -, hw, -⟩
    · rw [← hw]
      refine congrArg range (funext fun i => ?_)
      rcases hP with hP | hP
      · exact hF 1 _ (hP (mem_range_self i))
      · exact (F.stage 1).injective (hF 1 _ (hP (hw.le (mem_range_self i))))
    · rw [range_comp, ← hw, ← image_comp, he, range_comp]
    · exact hw
  exact h.elim (fun h => key h (.inl hP)) fun h => (key h (.inr hP)).symm

/-- A move keeps the number of basepoints. -/
theorem k_eq_of_isEmbeddedMove (h : IsEmbeddedMove P D D') : D'.k = D.k := by
  have key : ∀ {E E' : EmbeddedDiagram o}, IsElementaryMove P E E' → E'.k = E.k := by
    intro E E' h
    rcases h with ⟨F, -, -, -, -, -, hw⟩ | ⟨-, -, e, -, hw, -⟩ | h
    · have h1 := congrArg Set.ncard hw
      rw [ncard_range_of_injective ((show Function.Injective (F.stage 1) from
          (F.stage 1).injective).comp
        ((inclusion_injective E).comp E.w_injective)),
        ncard_range_of_injective ((inclusion_injective E').comp E'.w_injective),
        Nat.card_fin, Nat.card_fin] at h1
      exact h1.symm
    · have h1 := congrArg Set.ncard hw
      rw [ncard_image_of_injective _ (show Function.Injective e from e.injective),
        ncard_range_of_injective E.w_injective,
        ncard_range_of_injective E'.w_injective, Nat.card_fin, Nat.card_fin] at h1
      exact h1.symm
    · exact (card_eq_of_isLocalStabilisation h).1
  exact h.elim key fun h => (key h).symm

end Property

section Example

/-- The standard diagram of genus one of the three-sphere. -/
noncomputable def clifford : EmbeddedDiagram (Manifold.sphereOrientation 3) where
  toPointedDiagram := FloerAnalysis.CliffordDiagram.diagram
  lowerBody := FloerAnalysis.CliffordDiagram.lowerBody
  upperBody := FloerAnalysis.CliffordDiagram.upperBody
  inclusion := FloerAnalysis.CliffordDiagram.inclusion
  isDiagram := FloerAnalysis.CliffordDiagram.isComplexHeegaardDiagram

/-- The standard diagram can be turned until its two solid tori have changed places. -/
theorem exists_turned_clifford : ∃ D : EmbeddedDiagram (Manifold.sphereOrientation 3),
    IsAmbientIsotopic ∅ clifford D ∧ D.lowerBody = clifford.upperBody := by
  obtain ⟨F, hF⟩ := Links.exists_sphereTurn
  obtain ⟨D, hD, hl⟩ := exists_isAmbientIsotopic (P := ∅) clifford F (by simp)
  have hmem : ∀ x, F.stage 1 x ∈ clifford.upperBody ↔ x ∈ clifford.lowerBody := fun x => by
    change (F.stage 1 x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (F.stage 1 x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
      (F.stage 1 x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (F.stage 1 x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ↔ _
    rw [hF]
    simp [clifford]
  refine ⟨D, hD, hl.trans (Subset.antisymm ?_ fun x hx => ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hmem x).2 hx
  · obtain ⟨y, rfl⟩ := (F.stage 1).surjective x
    exact ⟨y, (hmem y).1 hx, rfl⟩

end Example

end Published2.HeegaardDiagram.EmbeddedSanity
