import Canon.Bordism.Glue
import Canon.Bordism.OfDiffeo
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.SpinTQFT.Rigid.BordismGluing
import Canon.Published2.Bordism.Composite
import Canon.Published2.Bordism.DisjointUnion

/-!
# Tests for composites of two bordisms

* Any two composable bordisms have a composite: a gluing along collars is one, whatever the collars.
* The underlying space of a composite is the union of the two spaces along `N`, so two composites
  are homeomorphic, and `N` lies in the interior.
* Composites depend only on the classes of the bordisms under diffeomorphisms that fix the ends.
* A composite along the empty manifold is the disjoint union.
* A bordism is not a composite of itself with itself by two identities.
-/

namespace Published2.Bordism.CompositeSanity

open scoped Manifold ContDiff
open Set Function Manifold Topology BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X X' : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {j₁' : W₁.carrier → X'.carrier} {j₂' : W₂.carrier → X'.carrier}

/-- A gluing along the collars is a composite. -/
theorem isComposite_of_isGluing (h : IsGluing W₁ W₂ X j₁ j₂) : IsComposite W₁ W₂ X j₁ j₂ where
  contMDiff_left := h.contMDiff_left
  contMDiff_right := h.contMDiff_right
  injective_left := h.injective_left
  injective_right := h.injective_right
  preserves_left := h.preserves_left
  preserves_right := h.preserves_right
  range_union := h.range_union
  eq_iff := h.eq_iff
  left_inEnd x := by
    obtain ⟨ε, hε, h'⟩ := h.exists_inCollar
    exact h' (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk] using hε)
  right_outEnd z := by
    obtain ⟨ε, hε, h'⟩ := h.exists_outCollar
    exact h' (Manifold.halfLineMk 0, z) (by simpa [Manifold.halfLineMk] using hε)

/-- Any two composable bordisms have a composite. -/
theorem isComposite_glue (W₁ : BordismB M N) (W₂ : BordismB N P) :
    IsComposite W₁ W₂ (glue W₁ W₂) (glueInl W₁ W₂) (glueInr W₁ W₂) :=
  isComposite_of_isGluing (isGluing_glue W₁ W₂)

/-- The two pieces together cover a composite, which has the quotient topology. -/
private theorem isQuotientMap_sumElim (h : IsComposite W₁ W₂ X j₁ j₂) :
    IsQuotientMap (Sum.elim j₁ j₂) := by
  have hc : Continuous (Sum.elim j₁ j₂) :=
    h.contMDiff_left.continuous.sumElim h.contMDiff_right.continuous
  refine hc.isClosedMap.isQuotientMap hc fun x => ?_
  rcases (h.range_union.symm ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨w, rfl⟩ | ⟨w, rfl⟩
  exacts [⟨.inl w, rfl⟩, ⟨.inr w, rfl⟩]

/-- **The space of a composite is the pushout.**  Two continuous maps out of the pieces that agree
along the middle come from one continuous map out of the composite. -/
theorem existsUnique_continuousMap (h : IsComposite W₁ W₂ X j₁ j₂) {Y : Type*} [TopologicalSpace Y]
    (f₁ : C(W₁.carrier, Y)) (f₂ : C(W₂.carrier, Y))
    (hf : ∀ y, f₁ (W₁.outEnd y) = f₂ (W₂.inEnd y)) :
    ∃! f : C(X.carrier, Y), (∀ w, f (j₁ w) = f₁ w) ∧ ∀ w, f (j₂ w) = f₂ w := by
  have hq := isQuotientMap_sumElim h
  have hfac : ∀ a b, Sum.elim j₁ j₂ a = Sum.elim j₁ j₂ b →
      Sum.elim f₁ f₂ a = Sum.elim f₁ f₂ b := by
    rintro (a | a) (b | b) hab
    · exact congrArg f₁ (h.injective_left hab)
    · obtain ⟨y, rfl, rfl⟩ := (h.eq_iff a b).1 hab
      exact hf y
    · obtain ⟨y, rfl, rfl⟩ := (h.eq_iff b a).1 hab.symm
      exact (hf y).symm
    · exact congrArg f₂ (h.injective_right hab)
  let g : C(W₁.carrier ⊕ W₂.carrier, Y) := ⟨Sum.elim f₁ f₂, f₁.continuous.sumElim f₂.continuous⟩
  let q : C(W₁.carrier ⊕ W₂.carrier, X.carrier) := ⟨Sum.elim j₁ j₂, hq.continuous⟩
  have hq' : IsQuotientMap q := hq
  have hl : ∀ a, hq'.lift g hfac (q a) = g a := fun a =>
    DFunLike.congr_fun (hq'.lift_comp g hfac) a
  refine ⟨hq'.lift g hfac, ⟨fun w => hl (.inl w), fun w => hl (.inr w)⟩, fun f hf' => ?_⟩
  ext x
  obtain ⟨a | a, rfl⟩ := hq.surjective x
  · exact (hf'.1 a).trans (hl (.inl a)).symm
  · exact (hf'.2 a).trans (hl (.inr a)).symm

/-- Two composites of the same pieces are homeomorphic, by a homeomorphism that is the identity on
the pieces and on the ends. -/
theorem exists_homeomorph (h : IsComposite W₁ W₂ X j₁ j₂) (h' : IsComposite W₁ W₂ X' j₁' j₂') :
    ∃ e : X.carrier ≃ₜ X'.carrier, (∀ w, e (j₁ w) = j₁' w) ∧ (∀ w, e (j₂ w) = j₂' w) ∧
      (∀ x, e (X.inEnd x) = X'.inEnd x) ∧ ∀ z, e (X.outEnd z) = X'.outEnd z := by
  obtain ⟨f, ⟨hf₁, hf₂⟩, -⟩ := existsUnique_continuousMap h ⟨j₁', h'.contMDiff_left.continuous⟩
    ⟨j₂', h'.contMDiff_right.continuous⟩ fun y => (h'.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  obtain ⟨g, ⟨hg₁, hg₂⟩, -⟩ := existsUnique_continuousMap h' ⟨j₁, h.contMDiff_left.continuous⟩
    ⟨j₂, h.contMDiff_right.continuous⟩ fun y => (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  refine ⟨⟨⟨f, g, fun x => ?_, fun x => ?_⟩, f.continuous, g.continuous⟩, hf₁, hf₂, fun x => ?_,
    fun z => ?_⟩
  · obtain ⟨a | a, rfl⟩ := (isQuotientMap_sumElim h).surjective x
    · exact (congrArg g (hf₁ a)).trans (hg₁ a)
    · exact (congrArg g (hf₂ a)).trans (hg₂ a)
  · obtain ⟨a | a, rfl⟩ := (isQuotientMap_sumElim h').surjective x
    · exact (congrArg f (hg₁ a)).trans (hf₁ a)
    · exact (congrArg f (hg₂ a)).trans (hf₂ a)
  · exact (congrArg f (h.left_inEnd x).symm).trans ((hf₁ _).trans (h'.left_inEnd x))
  · exact (congrArg f (h.right_outEnd z).symm).trans ((hf₂ _).trans (h'.right_outEnd z))

/-- The middle lies in the interior of a composite. -/
theorem left_outEnd_notMem_boundary (h : IsComposite W₁ W₂ X j₁ j₂) (y : N.carrier) :
    j₁ (W₁.outEnd y) ∉ (𝓡∂ (m + 1)).boundary X.carrier := by
  rw [X.boundary_eq]
  rintro (⟨⟨s, x⟩, hs, hx⟩ | ⟨⟨s, z⟩, hs, hz⟩)
  · obtain rfl : s = Manifold.halfLineMk 0 := by
      rw [← Manifold.halfLineMk_coord s]
      exact congrArg _ hs
    exact W₁.disjoint_range.ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩
      (h.injective_left ((h.left_inEnd x).trans hx))
  · obtain rfl : s = Manifold.halfLineMk 0 := by
      rw [← Manifold.halfLineMk_coord s]
      exact congrArg _ hs
    obtain ⟨y', -, hy'⟩ := (h.eq_iff _ _).1 (hz.symm.trans (h.right_outEnd z).symm)
    exact W₂.disjoint_range.ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩ hy'.symm

/-- Away from the middle, the first inclusion is a local diffeomorphism, also at the points of the
incoming end. -/
theorem isLocalDiffeomorphAt_left (h : IsComposite W₁ W₂ X j₁ j₂) {w : W₁.carrier}
    (hw : w ∉ range W₁.outEnd) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ w := by
  obtain ⟨A, hA, -⟩ := h.preserves_left w
  refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary h.contMDiff_left
    ((funext hA : ⇑A = _) ▸ A.bijective) ?_
  filter_upwards [(isCompact_range W₁.outEnd.continuous).isClosed.isOpen_compl.mem_nhds hw]
    with w' hw' hb
  rw [W₁.boundary_eq] at hb
  rcases hb with ⟨⟨s, x⟩, hs, rfl⟩ | ⟨⟨s, y⟩, hs, rfl⟩
  · obtain rfl : s = Manifold.halfLineMk 0 := by
      rw [← Manifold.halfLineMk_coord s]
      exact congrArg _ hs
    rw [X.boundary_eq]
    exact .inl ⟨(Manifold.halfLineMk 0, x), hs, (h.left_inEnd x).symm⟩
  · obtain rfl : s = Manifold.halfLineMk 0 := by
      rw [← Manifold.halfLineMk_coord s]
      exact congrArg _ hs
    exact absurd ⟨y, rfl⟩ hw'

/-- Away from the middle, the second inclusion is a local diffeomorphism, also at the points of the
outgoing end. -/
theorem isLocalDiffeomorphAt_right (h : IsComposite W₁ W₂ X j₁ j₂) {w : W₂.carrier}
    (hw : w ∉ range W₂.inEnd) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ w := by
  obtain ⟨A, hA, -⟩ := h.preserves_right w
  refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary h.contMDiff_right
    ((funext hA : ⇑A = _) ▸ A.bijective) ?_
  filter_upwards [(isCompact_range W₂.inEnd.continuous).isClosed.isOpen_compl.mem_nhds hw]
    with w' hw' hb
  rw [W₂.boundary_eq] at hb
  rcases hb with ⟨⟨s, y⟩, hs, rfl⟩ | ⟨⟨s, z⟩, hs, rfl⟩
  · obtain rfl : s = Manifold.halfLineMk 0 := by
      rw [← Manifold.halfLineMk_coord s]
      exact congrArg _ hs
    exact absurd ⟨y, rfl⟩ hw'
  · obtain rfl : s = Manifold.halfLineMk 0 := by
      rw [← Manifold.halfLineMk_coord s]
      exact congrArg _ hs
    rw [X.boundary_eq]
    exact .inr ⟨(Manifold.halfLineMk 0, z), hs, (h.right_outEnd z).symm⟩

/-- **A composite along the empty manifold is the disjoint union** of the two pieces. -/
theorem exists_diffeomorph_disjointUnion [IsEmpty N.carrier] (h : IsComposite W₁ W₂ X j₁ j₂) :
    ∃ φ : (disjointUnion W₁ W₂).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X.carrier,
      (disjointUnion W₁ W₂).orientation.Preserves X.orientation φ ∧
        (∀ w, φ (.inl w) = j₁ w) ∧ ∀ w, φ (.inr w) = j₂ w := by
  have hloc : IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞
      (Sum.elim j₁ j₂ : W₁.carrier ⊕ W₂.carrier → X.carrier) := by
    rintro (w | w)
    · exact isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorphAt_inl w)
        (isLocalDiffeomorphAt_left h (w := w) fun ⟨y, _⟩ => isEmptyElim y)
    · exact isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorphAt_inr w)
        (isLocalDiffeomorphAt_right h (w := w) fun ⟨y, _⟩ => isEmptyElim y)
  have hinj : Injective (Sum.elim j₁ j₂) := by
    refine h.injective_left.sumElim h.injective_right fun a b hab => ?_
    obtain ⟨y, -⟩ := (h.eq_iff a b).1 hab
    exact isEmptyElim y
  refine ⟨hloc.diffeomorphOfBijective ⟨hinj, (isQuotientMap_sumElim h).surjective⟩, ?_,
    fun _ => rfl, fun _ => rfl⟩
  exact (Orientation.preserves_sum_iff W₁.orientation W₂.orientation X.orientation _).2
    ⟨h.preserves_left, h.preserves_right⟩

/-- Composites depend on the three bordisms only up to orientation-preserving diffeomorphisms that
fix the ends.  In particular the collars may be changed. -/
theorem isComposite_of_diffeomorph {W₁' : BordismB M N} {W₂' : BordismB N P}
    (h : IsComposite W₁ W₂ X j₁ j₂)
    (φ₁ : W₁'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W₁.carrier)
    (h₁ : W₁'.orientation.Preserves W₁.orientation φ₁) (hin₁ : ∀ x, φ₁ (W₁'.inEnd x) = W₁.inEnd x)
    (hout₁ : ∀ y, φ₁ (W₁'.outEnd y) = W₁.outEnd y)
    (φ₂ : W₂'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W₂.carrier)
    (h₂ : W₂'.orientation.Preserves W₂.orientation φ₂) (hin₂ : ∀ y, φ₂ (W₂'.inEnd y) = W₂.inEnd y)
    (hout₂ : ∀ z, φ₂ (W₂'.outEnd z) = W₂.outEnd z)
    (ψ : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.carrier)
    (hψ : X.orientation.Preserves X'.orientation ψ) (hinψ : ∀ x, ψ (X.inEnd x) = X'.inEnd x)
    (houtψ : ∀ z, ψ (X.outEnd z) = X'.outEnd z) :
    IsComposite W₁' W₂' X' (ψ ∘ j₁ ∘ φ₁) (ψ ∘ j₂ ∘ φ₂) where
  contMDiff_left := ψ.contMDiff.comp (h.contMDiff_left.comp φ₁.contMDiff)
  contMDiff_right := ψ.contMDiff.comp (h.contMDiff_right.comp φ₂.contMDiff)
  injective_left := ψ.injective.comp (h.injective_left.comp φ₁.injective)
  injective_right := ψ.injective.comp (h.injective_right.comp φ₂.injective)
  preserves_left w :=
    have hj := (h.contMDiff_left (φ₁ w)).mdifferentiableAt (by simp)
    (hψ _).comp ((h.preserves_left _).comp (h₁ w) hj (φ₁.mdifferentiable (by simp) w))
      (ψ.mdifferentiable (by simp) _) (hj.comp w (φ₁.mdifferentiable (by simp) w))
  preserves_right w :=
    have hj := (h.contMDiff_right (φ₂ w)).mdifferentiableAt (by simp)
    (hψ _).comp ((h.preserves_right _).comp (h₂ w) hj (φ₂.mdifferentiable (by simp) w))
      (ψ.mdifferentiable (by simp) _) (hj.comp w (φ₂.mdifferentiable (by simp) w))
  range_union := by
    have h₁ : range (j₁ ∘ φ₁) = range j₁ := φ₁.surjective.range_comp j₁
    have h₂ : range (j₂ ∘ φ₂) = range j₂ := φ₂.surjective.range_comp j₂
    rw [range_comp ψ, range_comp ψ, ← image_union, h₁, h₂, h.range_union, image_univ]
    exact ψ.surjective.range_eq
  eq_iff w₁ w₂ := by
    refine (ψ.injective.eq_iff.trans (h.eq_iff _ _)).trans (exists_congr fun y => ?_)
    rw [← hout₁, ← hin₂]
    exact and_congr φ₁.injective.eq_iff φ₂.injective.eq_iff
  left_inEnd x := by simp only [comp_apply, hin₁, h.left_inEnd, hinψ]
  right_outEnd z := by simp only [comp_apply, hout₂, h.right_outEnd, houtψ]

/-- A bordism with a point is not a composite of itself with itself by the identities: the two
pieces meet only in the middle. -/
theorem not_isComposite_id (W : BordismB M M) [Nonempty W.carrier] : ¬ IsComposite W W W id id := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W.carrier›
  obtain ⟨y, hy, hy'⟩ := (h.eq_iff w w).1 rfl
  exact W.disjoint_range.ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩ (hy'.symm.trans hy)

end Published2.Bordism.CompositeSanity
