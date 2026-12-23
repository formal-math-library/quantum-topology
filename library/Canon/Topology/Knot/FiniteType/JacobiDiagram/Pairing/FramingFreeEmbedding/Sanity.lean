import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing.FramingFreeEmbedding
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing.Sanity

noncomputable section

open Classical
open JacobiDiagram (HalfEdge)

namespace JacobiDiagram.PairingSanity

variable (R : Type*) [CommRing R]

/-- There is no embedding `A'(X) ↪ A(X)` in this sense when `X` has a circle: catches the
embedding without its standing assumption.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem embedding_isEmpty (Y : Type*) :
    IsEmpty (FramingFreeJacobiSpace.Embedding R ((TangleSkeleton.twist 0).withCircles 1) Y) :=
  ⟨fun e => absurd e.circles_eq_zero (by decide)⟩

/-- The embedding `A'(∅) ↪ A(∅)` over the empty skeleton, `B` with one label: the framing
relations vanish, and the section is the inverse of the quotient map.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def embeddingTwistZero : FramingFreeJacobiSpace.Embedding ℤ (.twist 0) Unit where
  toLinearMap := (Submodule.quotEquivOfEqBot _ (framingRelations_twist_zero ℤ Unit)).toLinearMap
  mkQ_comp := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    simp [Submodule.quotEquivOfEqBot_apply_mk]
  circles_eq_zero := rfl

/-- An embedding `A'(↑) ↪ A(↑)` over `ℚ`, one interval, no labels: a linear section of the quotient
map, which exists because every `ℚ`-vector space is free. Degenerate as a witness: a section chosen
by choice, not the canonical θ-splitting embedding of the source (the structure asks only for a
section).
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def embeddingInterval : FramingFreeJacobiSpace.Embedding ℚ (.twist 1) Empty where
  toLinearMap := Classical.choose <|
    (JacobiSpace.framingRelations ℚ (.twist 1) Empty).mkQ.exists_rightInverse_of_surjective
      (Submodule.range_mkQ _)
  mkQ_comp := Classical.choose_spec <|
    (JacobiSpace.framingRelations ℚ (.twist 1) Empty).mkQ.exists_rightInverse_of_surjective
      (Submodule.range_mkQ _)
  circles_eq_zero := rfl

/-- A renaming keeps a diagram empty or nonempty. -/
theorem ffe_ends_eq_empty_iff {X : TangleSkeleton} {Y : Type*} {σ : Equiv.Perm (HalfEdge X Y)}
    {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D') : D.ends = ∅ ↔ D'.ends = ∅ := by
  simp only [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun hD e => ?_, fun hD' e => ?_⟩
  · rw [← σ.apply_symm_apply e, relabel_mem h]
    exact hD _
  · rw [← relabel_mem h]
    exact hD' _

/-- The coefficient of the empty diagram, on the free module. -/
def ffeEmptyWeight (X : TangleSkeleton) (Y : Type*) : (JacobiDiagram X Y →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun D => if D.ends = ∅ then 1 else 0

/-- `ffeEmptyWeight` on a diagram. -/
theorem ffeEmptyWeight_single {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) :
    ffeEmptyWeight R X Y (.single D 1) = if D.ends = ∅ then 1 else 0 := by
  simp [ffeEmptyWeight]

/-- `ffeEmptyWeight` kills every relator (renaming, AS, IHX, STU). -/
theorem ffeEmptyWeight_relator {X : TangleSkeleton} {Y : Type*} {r : JacobiDiagram X Y →₀ R}
    (hr : Relator R true r) : ffeEmptyWeight R X Y r = 0 := by
  have ne : ∀ {D : JacobiDiagram X Y} {e : HalfEdge X Y}, e ∈ D.ends → D.ends ≠ ∅ :=
    fun he h => by rw [h] at he; exact Finset.notMem_empty _ he
  rcases hr with ⟨⟨σ, hσ, -⟩⟩ | ⟨-, ⟨v, hv, hr⟩⟩ | ⟨-, ⟨u, w, huw, hp, h12, h23⟩⟩ |
    ⟨⟨v, j, t, t', htt, hS0, -, hTU, hT⟩⟩
  · rw [map_sub, ffeEmptyWeight_single, ffeEmptyWeight_single,
      if_congr (ffe_ends_eq_empty_iff hσ) rfl rfl, sub_self]
  · have h1 := ne hv
    rw [map_add, ffeEmptyWeight_single, ffeEmptyWeight_single, if_neg h1,
      if_neg (fun h => h1 ((ffe_ends_eq_empty_iff hr).2 h)), add_zero]
  · have h1 := ne (mem_of_pair_ne _ (by
      rw [hp]; exact fun h => huw (HalfEdge.inner.inj h).1.symm))
    have h2 : _ ≠ ∅ := fun h => h1 ((ffe_ends_eq_empty_iff h12).2 h)
    have h3 : _ ≠ ∅ := fun h => h2 ((ffe_ends_eq_empty_iff h23).2 h)
    rw [map_add, map_add, ffeEmptyWeight_single, ffeEmptyWeight_single, ffeEmptyWeight_single,
      if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero]
  · have hS := ne (mem_of_pair_ne _ (by rw [hS0]; exact fun h => by cases h))
    have hT' : _ ≠ ∅ := ne (mem_of_pair_ne _ (x := .foot j t) (by
      rw [hT, if_pos rfl]
      split_ifs
      · exact fun h => by cases h; omega
      · intro h
        rw [← hS0] at h
        exact absurd (HalfEdge.inner.inj (Function.LeftInverse.injective (pair_pair _) h)).2
          (by decide)))
    rw [map_add, map_sub, ffeEmptyWeight_single, ffeEmptyWeight_single, ffeEmptyWeight_single,
      if_neg hS, if_neg hT', if_neg (fun h => hT' ((ffe_ends_eq_empty_iff hTU).2 h)), sub_self,
      add_zero]

/-- The coefficient of the empty diagram, on `A'(X)`: it kills the relators and every
diagram with an isolated chord. -/
def ffeEmptyCoeff (X : TangleSkeleton) (Y : Type*) : FramingFreeJacobiSpace R X Y →ₗ[R] R :=
  (JacobiSpace.framingRelations R X Y).liftQ
    (Submodule.liftQ _ (ffeEmptyWeight R X Y) (Submodule.span_le.2 fun r hr =>
      LinearMap.mem_ker.2 (ffeEmptyWeight_relator R hr)))
    (show JacobiSpace.framingRelations R X Y ≤ _ from Submodule.span_le.2 <| by
      rintro _ ⟨D, ⟨j, t, t', htt, hp, -⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Submodule.liftQ_apply, ffeEmptyWeight_single,
        if_neg]
      intro h
      have := mem_of_pair_ne D (x := .foot j t) (by rw [hp]; exact fun h => by cases h; omega)
      rw [h] at this
      exact Finset.notMem_empty _ this)

/-- `ffeEmptyCoeff` on the class of a diagram. -/
theorem ffeEmptyCoeff_mk {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) :
    ffeEmptyCoeff R X Y (Submodule.Quotient.mk (Submodule.Quotient.mk (.single D 1))) =
      if D.ends = ∅ then 1 else 0 := by
  rw [ffeEmptyCoeff, Submodule.liftQ_apply, Submodule.liftQ_apply, ffeEmptyWeight_single]

/-- The sections `A'(↑) → A(↑)` of the quotient map are not unique: there are two terms of
`FramingFreeJacobiSpace.Embedding` over `ℚ`, one interval, no labels, with different maps (the
second adds to the first the coefficient of the empty diagram times the isolated chord).
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem exists_embedding_toLinearMap_ne :
    ∃ e e' : FramingFreeJacobiSpace.Embedding ℚ (.linesCircles 1 0) Empty,
      e.toLinearMap ≠ e'.toLinearMap := by
  obtain ⟨s, hs⟩ := (JacobiSpace.framingRelations ℚ (.linesCircles 1 0) Empty).mkQ
    |>.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  obtain ⟨hiso, hθ⟩ := isolatedChord_ne_zero ℚ
  set θ : JacobiSpace ℚ (.linesCircles 1 0) Empty :=
    Submodule.Quotient.mk (.single (footChord a0 0 1 zero_ne_one) 1)
  have hθ0 : (JacobiSpace.framingRelations ℚ (.linesCircles 1 0) Empty).mkQ θ = 0 :=
    isolatedChord_eq_zero ℚ _ hiso
  refine ⟨⟨s, hs, rfl⟩, ⟨s + (ffeEmptyCoeff ℚ _ _).smulRight θ, ?_, rfl⟩, fun h => hθ ?_⟩
  · rw [LinearMap.comp_add, hs, add_eq_left]
    ext x
    simp [hθ0]
  · have := congrArg (fun f => f (Submodule.Quotient.mk (Submodule.Quotient.mk
      (.single (emptyD : JacobiDiagram (.linesCircles 1 0) Empty) 1)))) h
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, left_eq_add] at this
    rwa [ffeEmptyCoeff_mk, if_pos emptyD_ends, one_smul] at this

end JacobiDiagram.PairingSanity
