import Canon.Lemmas.Links3.BassSerre.Coboundary
import Canon.Published3.BassSerre.PieceGraph
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Tests for the graph of the pieces over two sets

Two pieces are neighbours when they have a common point (`adj_iff`).  Over a simply connected space
the graph is a tree (`isTree_pieceGraph`); an example is the line over two arcs of the circle
(`isTree_circle`).  The circle itself, with the same two arcs, has two vertices and two edges
(`not_simple_circle`).
-/

namespace Published3.BassSerre.PieceGraphSanity

open Set Topology

variable {E X : Type*} [TopologicalSpace E] {p : E → X} {A B : Set X}

/-- The edge through a point joins the pieces over `A` and over `B` that contain the point. -/
theorem isLink_mk (x : E) (hA : p x ∈ A) (hB : p x ∈ B) :
    (pieceGraph p A B).IsLink (.mk ⟨x, hA, hB⟩) (.inl (.mk ⟨x, hA⟩)) (.inr (.mk ⟨x, hB⟩)) :=
  ⟨⟨x, hA, hB⟩, rfl, rfl⟩

/-- Two pieces are neighbours exactly when one is a piece over `A`, the other one a piece over `B`,
and they have a common point. -/
theorem adj_iff (v w : ZerothHomotopy (p ⁻¹' A) ⊕ ZerothHomotopy (p ⁻¹' B)) :
    (pieceGraph p A B).Adj v w ↔ ∃ (x : E) (hA : p x ∈ A) (hB : p x ∈ B),
      s(v, w) = s(.inl (.mk ⟨x, hA⟩), .inr (.mk ⟨x, hB⟩)) :=
  ⟨fun ⟨_, x, _, h⟩ => ⟨x, x.2.1, x.2.2, h⟩, fun ⟨x, hA, hB, h⟩ => ⟨_, ⟨x, hA, hB⟩, rfl, h⟩⟩

/-- The points of a piece of an open subset of a locally path-connected space form an open set. -/
theorem isOpen_piece [LocallyPathConnectedSpace E] {U : Set E} (hU : IsOpen U)
    (S : Set (ZerothHomotopy U)) : IsOpen {x | ∃ h : x ∈ U, .mk ⟨x, h⟩ ∈ S} := by
  have := hU.locallyPathConnectedSpace
  convert! hU.isOpenMap_subtype_val _
    ((isOpen_discrete S).preimage ZerothHomotopy.isQuotientMap_mk.continuous)
  ext x
  simp

/-- Over a simply connected space every edge separates the graph: the vertices can be coloured with
two colours so that the edge is the only one with ends of different colours. -/
theorem exists_colouring [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hA : IsOpen (p ⁻¹' A)) (hB : IsOpen (p ⁻¹' B)) (hAB : A ∪ B = univ)
    (e : ZerothHomotopy (p ⁻¹' (A ∩ B))) :
    ∃ F : ZerothHomotopy (p ⁻¹' A) ⊕ ZerothHomotopy (p ⁻¹' B) → Bool,
      ∀ e' v w, (pieceGraph p A B).IsLink e' v w → (F v ≠ F w ↔ e' = e) := by
  have hW := isOpen_piece (hA.inter hB)
  obtain ⟨f, g, hf, hg, H⟩ := exists_continuousOn_ne_iff hA hB (by rw [← preimage_union, hAB]; rfl)
    (hW {e}) (by
      convert hW {e}ᶜ using 1
      ext x
      simp only [mem_sdiff, mem_ofPred_eq, mem_compl_iff, not_exists]
      exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun ⟨h, h'⟩ => ⟨h, fun _ => h'⟩⟩)
  have key : ∀ {U : Set E} {k : E → Bool}, ContinuousOn k U → ∀ ⦃x y : U⦄, Path x y → k x = k y :=
    fun hk x y γ => by
      have := (inferInstance : PreconnectedSpace unitInterval).constant
        ((continuousOn_iff_continuous_domRestrict.1 hk).comp γ.continuous) (x := 0) (y := 1)
      simpa using this
  refine ⟨Sum.elim (ZerothHomotopy.lift _ (key hf)) (ZerothHomotopy.lift _ (key hg)), ?_⟩
  rintro _ v w ⟨x, rfl, h⟩
  have hx : f x ≠ g x ↔ ZerothHomotopy.mk x = e :=
    (H x x.2).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
  rw [← hx]
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact ne_comm

/-- **The graph of the universal covering is a tree**: for two open sets that cover the space, and
more generally for a simply connected space over it, the graph has no loops, no multiple edges and
no cycles, and it is connected. -/
theorem isTree_pieceGraph [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hA : IsOpen (p ⁻¹' A)) (hB : IsOpen (p ⁻¹' B)) (hAB : A ∪ B = univ) :
    (pieceGraph p A B).Simple ∧ (pieceGraph p A B).toSimpleGraph.IsTree := by
  have hs : (pieceGraph p A B).Simple :=
    { not_isLoopAt := by
        rintro _ v ⟨x, rfl, h⟩
        rcases Sym2.eq_iff.1 h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h
      eq_of_isLink := by
        intro e e' v w he he'
        obtain ⟨F, hF⟩ := exists_colouring hA hB hAB e
        exact ((hF e' v w he').1 ((hF e v w he).2 rfl)).symm }
  let V : ZerothHomotopy (p ⁻¹' A) ⊕ ZerothHomotopy (p ⁻¹' B) → (pieceGraph p A B).vertexSet :=
    fun v => ⟨v, mem_univ v⟩
  refine ⟨hs, ?_, ?_⟩
  · have hx : ∀ x, p x ∈ A ∨ p x ∈ B := fun x => hAB.ge (mem_univ (p x))
    have : Nonempty (pieceGraph p A B).vertexSet := by
      obtain ⟨x⟩ : Nonempty E := inferInstance
      exact (hx x).elim (fun h => ⟨V (.inl (.mk ⟨x, h⟩))⟩) fun h => ⟨V (.inr (.mk ⟨x, h⟩))⟩
    refine ⟨fun v w => ?_⟩
    let R : ZerothHomotopy (p ⁻¹' A) ⊕ ZerothHomotopy (p ⁻¹' B) → Prop := fun u =>
      (pieceGraph p A B).toSimpleGraph.Reachable v (V u)
    have hR : ∀ x (hA : p x ∈ A) (hB : p x ∈ B),
        R (.inl (.mk ⟨x, hA⟩)) ↔ R (.inr (.mk ⟨x, hB⟩)) := fun x hA hB => by
      have h : (pieceGraph p A B).toSimpleGraph.Adj (V _) (V _) :=
        ⟨fun h => Sum.inl_ne_inr (congrArg Subtype.val h), _, isLink_mk x hA hB⟩
      exact ⟨fun h' => h'.trans h.reachable, fun h' => h'.trans h.symm.reachable⟩
    let T : Prop → Set E := fun P =>
      {x | ∃ h : x ∈ p ⁻¹' A, .mk ⟨x, h⟩ ∈ {a | R (.inl a) ↔ P}} ∪
        {x | ∃ h : x ∈ p ⁻¹' B, .mk ⟨x, h⟩ ∈ {b | R (.inr b) ↔ P}}
    have hT : ∀ P, IsOpen (T P) := fun P => (isOpen_piece hA _).union (isOpen_piece hB _)
    have hTc : (T True)ᶜ = T False := by
      ext x
      by_cases h₁ : p x ∈ A <;> by_cases h₂ : p x ∈ B
      · simp [T, h₁, h₂, hR x h₁ h₂]
      · simp [T, h₁, h₂]
      · simp [T, h₁, h₂]
      · exact absurd (hx x) (by simp [h₁, h₂])
    have hmem : ∀ x, x ∈ T True → (∀ h : p x ∈ A, R (.inl (.mk ⟨x, h⟩))) ∧
        ∀ h : p x ∈ B, R (.inr (.mk ⟨x, h⟩)) := by
      rintro x (⟨h, hR'⟩ | ⟨h, hR'⟩)
      · exact ⟨fun _ => hR'.2 trivial, fun h' => (hR x h h').1 (hR'.2 trivial)⟩
      · exact ⟨fun h' => (hR x h' h).2 (hR'.2 trivial), fun _ => hR'.2 trivial⟩
    have huniv : T True = univ := by
      refine ((isClopen_iff (s := T True)).1 ⟨⟨hTc ▸ hT _⟩, hT _⟩).resolve_left fun h => ?_
      obtain ⟨⟨⟨x⟩⟩ | ⟨⟨x⟩⟩, hv⟩ := v
      · exact h.le (show x.1 ∈ T True from .inl ⟨x.2, iff_true_intro .rfl⟩)
      · exact h.le (show x.1 ∈ T True from .inr ⟨x.2, iff_true_intro .rfl⟩)
    obtain ⟨⟨⟨x⟩⟩ | ⟨⟨x⟩⟩, hw⟩ := w
    · exact (hmem x (huniv ▸ mem_univ _)).1 x.2
    · exact (hmem x (huniv ▸ mem_univ _)).2 x.2
  · rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    rintro v w ⟨-, e, he⟩
    obtain ⟨F, hF⟩ := exists_colouring hA hB hAB e
    rw [SimpleGraph.isBridge_iff]
    rintro ⟨γ⟩
    refine (hF e _ _ he).2 rfl ?_
    have key : ∀ {a b}, ((pieceGraph p A B).toSimpleGraph.deleteEdges {s(v, w)}).Walk a b →
        F a = F b := by
      intro a b γ
      induction γ with
      | nil => rfl
      | cons h _ ih =>
        refine .trans ?_ ih
        rw [SimpleGraph.deleteEdges_adj] at h
        obtain ⟨⟨-, e', he'⟩, hvw⟩ := h
        by_contra hne
        obtain rfl := (hF e' _ _ he').1 hne
        rw [he.isLink_iff_sym2_eq] at he'
        refine hvw (Sym2.map.injective Subtype.val_injective ?_)
        simpa using he'.symm
    exact key γ

/-- The complements of `1` and of `-1` are open and cover the circle. -/
theorem compl_union_compl : ({1}ᶜ ∪ {-1}ᶜ : Set Circle) = univ := by
  rw [← compl_inter, compl_univ_iff, singleton_inter_eq_empty]
  intro h
  have := congrArg (fun z : Circle => (z : ℂ).re) h
  norm_num at this

/-- Example: the line covers the circle, and the graph for two arcs of the circle is a tree. -/
theorem isTree_circle : (pieceGraph Circle.exp {1}ᶜ {-1}ᶜ).Simple ∧
    (pieceGraph Circle.exp {1}ᶜ {-1}ᶜ).toSimpleGraph.IsTree :=
  isTree_pieceGraph (isOpen_compl_singleton.preimage Circle.exp.continuous)
    (isOpen_compl_singleton.preimage Circle.exp.continuous) compl_union_compl

/-- Non-example: without the covering, the two arcs of the circle are joined by two edges, since
their intersection has two pieces. -/
theorem not_simple_circle : ¬ (pieceGraph (id : Circle → Circle) {1}ᶜ {-1}ᶜ).Simple := by
  intro h
  let z : ℝ → Circle := Circle.exp
  have hz : ∀ t, ((z t : ℂ).re = Real.cos t) ∧ (z t : ℂ).im = Real.sin t := fun t => by
    simp [z, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have key : ∀ {S : Set Circle} {a b : ℝ}, a ≤ b → (∀ t ∈ Icc a b, z t ∈ S) →
      JoinedIn S (z a) (z b) := fun {S a b} hab hS =>
    ((((convex_Icc a b).isPathConnected (nonempty_Icc.2 hab)).image Circle.exp.continuous).joinedIn
      _ (mem_image_of_mem _ (left_mem_Icc.2 hab)) _ (mem_image_of_mem _ (right_mem_Icc.2 hab))).mono
        (image_subset_iff.2 hS)
  have hpi := Real.pi_pos
  have hne : ∀ {t s : ℝ}, Real.cos t ≠ s → (z t : ℂ) ≠ s := fun h h' =>
    h ((hz _).1.symm.trans (by rw [h', Complex.ofReal_re]))
  have hA : ∀ {t}, Real.cos t ≤ 0 → z t ∈ ({1}ᶜ : Set Circle) := fun {t} ht h => by
    have := hne (t := t) (s := 1) (by linarith)
    simp_all
  have hB : ∀ {t}, 0 ≤ Real.cos t → z t ∈ ({-1}ᶜ : Set Circle) := fun {t} ht h => by
    have := hne (t := t) (s := -1) (by linarith)
    simp_all
  have hper : z (-(Real.pi / 2)) = z (3 * Real.pi / 2) :=
    (congrArg z (by ring)).trans (Circle.periodic_exp.sub_eq (3 * Real.pi / 2))
  have h₁ := key (a := Real.pi / 2) (b := 3 * Real.pi / 2) (by linarith) fun t ht =>
    hA (Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
  have h₂ := (key (a := -(Real.pi / 2)) (b := Real.pi / 2) (by linarith) fun t ht =>
    hB (Real.cos_nonneg_of_mem_Icc ht)).symm
  rw [hper] at h₂
  have hx := isLink_mk (p := id) (z (Real.pi / 2)) h₁.source_mem h₂.source_mem
  have hy := isLink_mk (p := id) (z (3 * Real.pi / 2)) h₁.target_mem h₂.target_mem
  have e₁ : (.mk ⟨_, h₁.target_mem⟩ : ZerothHomotopy (id ⁻¹' ({1}ᶜ : Set Circle))) = .mk ⟨_, _⟩ :=
    Quotient.sound h₁.symm.joined_subtype
  have e₂ : (.mk ⟨_, h₂.target_mem⟩ : ZerothHomotopy (id ⁻¹' ({-1}ᶜ : Set Circle))) = .mk ⟨_, _⟩ :=
    Quotient.sound h₂.symm.joined_subtype
  rw [e₁, e₂] at hy
  obtain ⟨γ⟩ := Quotient.exact (h.eq_of_isLink hx hy)
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := 0)
    (f := fun t => ((γ t).1 : ℂ).im) (by fun_prop)
    ⟨1, by rw [γ.target, (hz _).2, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring]; simp⟩
    ⟨0, by rw [γ.source, (hz _).2]; simp⟩
  have hn := Circle.normSq_coe (γ t).1
  rw [Complex.normSq_apply, show ((γ t).1 : ℂ).im = 0 from ht, mul_zero, add_zero,
    mul_self_eq_one_iff] at hn
  rcases hn with hn | hn
  · exact (γ t).2.1 (Subtype.ext (Complex.ext hn ht))
  · exact (γ t).2.2 (Subtype.ext (Complex.ext (by simpa using hn) (by simpa using ht)))

end Published3.BassSerre.PieceGraphSanity
