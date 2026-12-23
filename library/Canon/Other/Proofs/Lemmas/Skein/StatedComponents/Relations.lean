import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Part
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Skein.Stated.Relations

/-!
# Stated skein relations and closed and open parts of a surface

The relations over a closed and open part `U` are relations over the surface. Conversely the
column of a relation over the surface lies over `U` or misses it, so the parts over `U` of the
tangles in a relation form a relation or are all isotopic.
-/

noncomputable section

open Set Function TopologicalSpace Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {U : Opens F}

section Column

variable {π : EuclideanSpace ℝ (Fin 3) → U} {box : Set (EuclideanSpace ℝ (Fin 3))} {c r : ℝ}

/-- The framed points of a model over the part, seen over the surface. -/
lemma opensFramed_image_columnPiece (S : Set (EuclideanSpace ℝ (Fin 3))) :
    opensFramed U '' columnPiece π c r S = columnPiece (Subtype.val ∘ π) c r S := by
  rw [columnPiece, columnPiece, image_image]
  rfl

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The signed ends of a model over the part, seen over the surface. -/
lemma opensEnd_image_columnEnds (e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)) :
    opensEnd U '' columnEnds π c r e = columnEnds (Subtype.val ∘ π) c r e := by
  rw [columnEnds, columnEnds, image_image]
  rfl

/-- A column over the part is one over the surface. -/
lemma IsColumn.pushOpens {K : Set (FramedPoint U)} (h : IsColumn π box c r K) :
    IsColumn (Subtype.val ∘ π) box c r (opensFramed U '' K) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ ⟨p, hp, e⟩
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  exact Set.disjoint_left.1 h.2.2.2 ⟨k, hk, rfl⟩ ⟨p, hp, Prod.ext (Subtype.ext e₁) e₂⟩

/-- A gap of heights over the part is one over the surface. -/
lemma IsHeightGap.pushOpens (hU : IsEdgeReflecting U) {x : U} {K : Set (FramedPoint U)}
    (h : IsHeightGap x c r K) : IsHeightGap (x : F) c r (opensFramed U '' K) := by
  rintro _ ⟨k, hk, rfl⟩ hs
  exact h k hk ((sameBoundaryEdge_val_iff hU).1 hs)

/-- A column over the surface that lies over the part is one over the part. -/
lemma IsColumn.part {K : Set (FramedPoint F)} (h : IsColumn (Subtype.val ∘ π) box c r K) :
    IsColumn π box c r (opensFramed U ⁻¹' K) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨k, hk, rfl⟩ ⟨p, hp, e⟩
  exact Set.disjoint_left.1 h.2.2.2 ⟨_, hk, rfl⟩
    ⟨p, hp, congrArg (fun z : U × ℝ => ((z.1 : F), z.2)) e⟩

/-- A gap of heights over the surface gives one over the part. -/
lemma IsHeightGap.part {x : U} {K : Set (FramedPoint F)} (h : IsHeightGap (x : F) c r K) :
    IsHeightGap x c r (opensFramed U ⁻¹' K) :=
  fun _ hk hs => h _ hk hs.val

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- Agreement in a column over the part is agreement over the surface. -/
lemma AgreesInColumn.pushOpens (hU : IsEdgeReflecting U) {K : Set (FramedPoint U)}
    {E : Set ((U × ℝ) × ℤˣ)} {S : Set (EuclideanSpace ℝ (Fin 3))}
    {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)} {α : StatedTangle U}
    (h : AgreesInColumn π box c r K E S e α) :
    AgreesInColumn (Subtype.val ∘ π) box c r (opensFramed U '' K) (opensEnd U '' E) S e
      (α.pushOpens hU) :=
  ⟨by rw [Tangle.support_pushOpens hU, h.1, image_union, opensFramed_image_columnPiece],
    by rw [StatedTangle.statedEnds_pushOpens hU, h.2, image_union, opensEnd_image_columnEnds]⟩

/-- Agreement in a column over the part passes to the parts. -/
lemma AgreesInColumn.part {K : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)}
    {α : StatedTangle F} {β : StatedTangle U}
    (h : AgreesInColumn (Subtype.val ∘ π) box c r K E S e α) (hβ : IsOpensPart α β) :
    AgreesInColumn π box c r (opensFramed U ⁻¹' K) (opensEnd U ⁻¹' E) S e β :=
  ⟨by rw [hβ.1, h.1, preimage_union, ← opensFramed_image_columnPiece,
      preimage_image_eq _ opensFramed_injective],
    by rw [hβ.2, h.2, preimage_union, ← opensEnd_image_columnEnds,
      preimage_image_eq _ opensEnd_injective]⟩

/-- A model in a column that misses the part is invisible there. -/
lemma AgreesInColumn.part_of_forall_notMem {π : EuclideanSpace ℝ (Fin 3) → F}
    (hπ : ∀ p, π p ∉ U) {K : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)}
    {α : StatedTangle F} {β : StatedTangle U} (h : AgreesInColumn π box c r K E S e α)
    (hβ : IsOpensPart α β) :
    β.support = opensFramed U ⁻¹' K ∧ β.statedEnds = opensEnd U ⁻¹' E := by
  constructor
  · rw [hβ.1, h.1, preimage_union, union_eq_left]
    rintro z ⟨p, -, hp⟩
    refine absurd z.proj.1.2 fun hz => hπ p ?_
    rw [show π p = (z.proj.1 : F) from congrArg (fun w : FramedPoint F => w.proj.1) hp]
    exact hz
  · rw [hβ.2, h.2, preimage_union, union_eq_left]
    rintro z ⟨p, -, hp⟩
    refine absurd z.1.1.2 fun hz => hπ p.1 ?_
    rw [show π p.1 = (z.1.1 : F) from congrArg (fun w : (F × ℝ) × ℤˣ => w.1.1) hp]
    exact hz

end Column

variable [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}

/-- A map into an open part makes frames positive exactly when it does so in the surface. -/
lemma isPositiveFrame_restrict_iff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → U} {p : M} (hf : MDifferentiableAt J (𝓡∂ 2) f p)
    (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → E) :
    (IsPositiveFrame (o.orient (f p : F)) fun i =>
        differential J (𝓡∂ 2) (Subtype.val ∘ f) p (v i)) ↔
      IsPositiveFrame ((o.restrict U).orient (f p)) fun i => differential J (𝓡∂ 2) f p (v i) := by
  obtain ⟨h', hiff⟩ := ManifoldOrientation.isOrientationPreserving_restrict o U (f p)
  refine Iff.trans (Iff.of_eq ?_) (hiff _).symm
  refine congrArg (IsPositiveFrame (o.orient (f p : F))) (funext fun i => ?_)
  exact DFunLike.congr_fun
    (mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) hf) (v i)

/-- A plane chart of the part is one of the surface. -/
lemma IsPositivePlaneChart.pushOpens {f : EuclideanSpace ℝ (Fin 2) → U}
    (h : IsPositivePlaneChart (o.restrict U) f) : IsPositivePlaneChart o (Subtype.val ∘ f) :=
  ⟨U.isOpen.isOpenEmbedding_subtypeVal.comp h.1, (contMDiff_subtype_val (n := ∞)).comp h.2.1,
    fun p => (isPositiveFrame_restrict_iff (h.2.1.mdifferentiableAt (by simp)) _).2 (h.2.2 p)⟩

/-- A half plane chart of the part is one of the surface. -/
lemma IsPositiveHalfPlaneChart.pushOpens {f : EuclideanHalfSpace 2 → U}
    (h : IsPositiveHalfPlaneChart (o.restrict U) f) :
    IsPositiveHalfPlaneChart o (Subtype.val ∘ f) :=
  ⟨U.isOpen.isOpenEmbedding_subtypeVal.comp h.1, (contMDiff_subtype_val (n := ∞)).comp h.2.1,
    fun p => (isPositiveFrame_restrict_iff (h.2.1.mdifferentiableAt (by simp)) _).2 (h.2.2 p)⟩

/-- A plane chart lies over a closed and open part or misses it. -/
lemma IsPositivePlaneChart.part (hU : IsClosed (U : Set F)) {f : EuclideanSpace ℝ (Fin 2) → F}
    (h : IsPositivePlaneChart o f) :
    (∃ f' : EuclideanSpace ℝ (Fin 2) → U, Subtype.val ∘ f' = f ∧
      IsPositivePlaneChart (o.restrict U) f') ∨ ∀ p, f p ∉ U := by
  by_cases hm : ∃ p, f p ∈ U
  · left
    obtain ⟨p₀, hp₀⟩ := hm
    have hall : ∀ p, f p ∈ U := fun p => (isPreconnected_range h.1.continuous).subset_isClopen
      (t := (U : Set F)) ⟨hU, U.isOpen⟩ ⟨_, ⟨p₀, rfl⟩, hp₀⟩ ⟨p, rfl⟩
    have hs : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ fun p => (⟨f p, hall p⟩ : U) :=
      (ContMDiff.subtypeVal_comp_iff U _).1 h.2.1
    exact ⟨fun p => ⟨f p, hall p⟩, rfl,
      ⟨Topology.IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal h.1, hs,
        fun p => (isPositiveFrame_restrict_iff (hs.mdifferentiableAt (by simp)) _).1 (h.2.2 p)⟩⟩
  · exact .inr fun p hp => hm ⟨p, hp⟩

/-- A half plane chart lies over a closed and open part or misses it. -/
lemma IsPositiveHalfPlaneChart.part (hU : IsClosed (U : Set F)) {f : EuclideanHalfSpace 2 → F}
    (h : IsPositiveHalfPlaneChart o f) :
    (∃ f' : EuclideanHalfSpace 2 → U, Subtype.val ∘ f' = f ∧
      IsPositiveHalfPlaneChart (o.restrict U) f') ∨ ∀ p, f p ∉ U := by
  by_cases hm : ∃ p, f p ∈ U
  · left
    obtain ⟨p₀, hp₀⟩ := hm
    have hall : ∀ p, f p ∈ U := fun p => (isPreconnected_range h.1.continuous).subset_isClopen
      (t := (U : Set F)) ⟨hU, U.isOpen⟩ ⟨_, ⟨p₀, rfl⟩, hp₀⟩ ⟨p, rfl⟩
    have hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun p => (⟨f p, hall p⟩ : U) :=
      (ContMDiff.subtypeVal_comp_iff U _).1 h.2.1
    exact ⟨fun p => ⟨f p, hall p⟩, rfl,
      ⟨Topology.IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal h.1, hs,
        fun p => (isPositiveFrame_restrict_iff (hs.mdifferentiableAt (by simp)) _).1 (h.2.2 p)⟩⟩
  · exact .inr fun p hp => hm ⟨p, hp⟩

section Push

variable (hU : IsEdgeReflecting U) {α α' αA αB β : StatedTangle U}
include hU

/-- A Kauffman triple over the part is one over the surface. -/
lemma IsStatedKauffmanTriple.pushOpens (h : IsStatedKauffmanTriple (o.restrict U) α αA αB) :
    IsStatedKauffmanTriple o (α.pushOpens hU) (αA.pushOpens hU) (αB.pushOpens hU) :=
  let ⟨ψ, _, _, _, _, hψ, hc, h₁, h₂, h₃⟩ := h
  ⟨Subtype.val ∘ ψ, _, _, _, _, hψ.pushOpens, hc.pushOpens, h₁.pushOpens hU, h₂.pushOpens hU,
    h₃.pushOpens hU⟩

/-- A trivial loop over the part is one over the surface. -/
lemma IsStatedTrivialLoop.pushOpens (h : IsStatedTrivialLoop (o.restrict U) β α) :
    IsStatedTrivialLoop o (β.pushOpens hU) (α.pushOpens hU) := by
  obtain ⟨ψ, c, r, hψ, hc, hα⟩ := h
  refine ⟨Subtype.val ∘ ψ, c, r, hψ.pushOpens, ?_, ?_⟩
  · rw [Tangle.support_pushOpens hU]
    exact hc.pushOpens
  · rw [Tangle.support_pushOpens hU, StatedTangle.statedEnds_pushOpens hU]
    exact hα.pushOpens hU

/-- A cap over the part is one over the surface. -/
lemma IsCapExtension.pushOpens {ε ε' : ℤˣ} (h : IsCapExtension (o.restrict U) ε ε' β α) :
    IsCapExtension o ε ε' (β.pushOpens hU) (α.pushOpens hU) := by
  obtain ⟨ψ, c, r, hψ, hc, hg, hα⟩ := h
  refine ⟨Subtype.val ∘ ψ, c, r, hψ.pushOpens, ?_, ?_, ?_⟩
  · rw [Tangle.support_pushOpens hU]
    exact hc.pushOpens
  · rw [Tangle.support_pushOpens hU]
    exact hg.pushOpens hU
  · rw [Tangle.support_pushOpens hU, StatedTangle.statedEnds_pushOpens hU]
    exact hα.pushOpens hU

/-- A boundary triple over the part is one over the surface. -/
lemma IsBoundaryTriple.pushOpens (h : IsBoundaryTriple (o.restrict U) α α' β) :
    IsBoundaryTriple o (α.pushOpens hU) (α'.pushOpens hU) (β.pushOpens hU) :=
  let ⟨ψ, _, _, _, _, hψ, hc, hg, h₁, h₂, h₃⟩ := h
  ⟨Subtype.val ∘ ψ, _, _, _, _, hψ.pushOpens, hc.pushOpens, hg.pushOpens hU, h₁.pushOpens hU,
    h₂.pushOpens hU, h₃.pushOpens hU⟩

end Push

end Canon.Skein

end
