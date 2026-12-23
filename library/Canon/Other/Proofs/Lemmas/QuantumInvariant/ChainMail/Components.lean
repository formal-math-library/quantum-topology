import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourTrace
import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplexLink
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Word
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.StateSum.Incidence

/-!
# The components of the chain mail

Whatever colours are given to its strands, the chain mail has one colour for each edge, as the
link of an edge is connected, and one for the meridian of each triangle. So the chain mail of
colours that number the edges and the triangles is labelled by its components.

## Main result

* `Canon.ChainMail.isComponentLabelled_word`
-/

noncomputable section

namespace Canon.ChainMail

open SlicedTangle OrientedSingularManifold OrderedSimplicialComplex Kuperberg

universe u v w

variable {V : Type u} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)
  {κ : Type v} (ec : T.Simplex 1 → κ) (dc : T.Simplex 2 → κ) {α : Type w}

omit [Fintype V] in
/-- An edge of a simplex determines the positions of its ends. -/
theorem edge_eq_edge_iff {K : OrderedSimplicialComplex V} {n : ℕ} {t : K.Simplex n}
    {i j k l : Fin (n + 1)} {h : i < j} {h' : k < l} :
    t.edge i j h = t.edge k l h' ↔ i = k ∧ j = l := by
  refine ⟨fun he => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  exact ⟨t.injective (congrArg (fun x : K.Simplex 1 => x.1 0) he),
    t.injective (congrArg (fun x : K.Simplex 1 => x.1 1) he)⟩

/-- The colours of the bundle at a side, for colours of the edges. -/
def sideColours (ψ : T.Simplex 1 → α) (x : T.Simplex 2 × Bool) : List α :=
  (sideEnds T ψ x).map Prod.fst

theorem length_sideColours (ψ : T.Simplex 1 → α) (x : T.Simplex 2 × Bool) :
    (sideColours T ψ x).length = 3 := by
  obtain ⟨s, _ | _⟩ := x <;> rfl

theorem length_sideEnds (x : T.Simplex 2 × Bool) : (sideEnds T ec x).length = 3 := by
  obtain ⟨s, _ | _⟩ := x <;> rfl

theorem exists_triangleSide_of_mem_sideColours {ψ : T.Simplex 1 → α} {x : T.Simplex 2 × Bool}
    {c : α} (h : c ∈ sideColours T ψ x) : ∃ m, ψ (triangleSide (x.1, m)) = c := by
  obtain ⟨s, _ | _⟩ := x <;> simp [sideColours, sideEnds] at h <;>
    rcases h with rfl | rfl | rfl <;>
    first
      | exact ⟨0, rfl⟩
      | exact ⟨1, rfl⟩
      | exact ⟨2, rfl⟩

/-- The two bundles of a triangle agree only if they have one colour on each side. -/
theorem eq_of_sideColours_eq_reverse {ψ ψ' : T.Simplex 1 → α} {s : T.Simplex 2}
    (h : sideColours T ψ' (s, false) = (sideColours T ψ (s, true)).reverse) (m : Fin 3) :
    ψ' (triangleSide (s, m)) = ψ (triangleSide (s, m)) := by
  simp [sideColours, sideEnds] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  fin_cases m <;> assumption

/-- The tetrahedron that puts out a side. -/
def sideTetrahedron (x : T.Simplex 2 × Bool) : T.Simplex 3 :=
  ((Equiv.ofBijective _ (side_bijective T)).symm x).1

theorem sideTetrahedron_side (p : T.Simplex 3 × Fin 4) :
    sideTetrahedron T (side T p) = p.1 :=
  congrArg Prod.fst ((Equiv.ofBijective _ (side_bijective T)).symm_apply_apply p)

/-- The six arcs of a block have one colour each, and nothing else happens in it. -/
theorem eq_of_traces_tetrahedronBlock {σ : Bool} {p q r s t u : κ} {top C : List α}
    (h : Traces (tetrahedronBlock σ p q r s t u : SlicedTangle κ (NoCoupon κ) _ _).slices
      [] top C) :
    ∃ a b c d e f, C = [a, b, c, d, e, f] ∧ top = [a, b, c, c, d, f, d, b, e, f, e, a] := by
  simp [tetrahedronBlock, blockCups, passRight, Slice.whisker, Traces] at h
  obtain ⟨a, b, c, d, e, f, rfl, rfl⟩ := h
  exact ⟨a, b, c, d, e, f, rfl, rfl⟩

/-- The block of a tetrahedron has one colour for each edge of the tetrahedron. -/
theorem exists_eq_of_traces_block (τ : T.Simplex 3) {top C : List α}
    (h : Traces (block T ec τ : SlicedTangle κ (NoCoupon κ) _ _).slices [] top C) :
    ∃ ψ : T.Simplex 1 → α, top = (blockSides T τ).flatMap (sideColours T ψ) ∧
      ∀ c ∈ C, c ∈ top := by
  classical
  have hψ : ∀ a b c d e f : α, ∃ ψ : T.Simplex 1 → α,
      ψ (τ.edge 0 1 (by decide)) = a ∧ ψ (τ.edge 0 2 (by decide)) = b ∧
      ψ (τ.edge 1 2 (by decide)) = c ∧ ψ (τ.edge 2 3 (by decide)) = d ∧
      ψ (τ.edge 1 3 (by decide)) = e ∧ ψ (τ.edge 0 3 (by decide)) = f := fun a b c d e f =>
    ⟨fun x => if x = τ.edge 0 1 (by decide) then a else if x = τ.edge 0 2 (by decide) then b
      else if x = τ.edge 1 2 (by decide) then c else if x = τ.edge 2 3 (by decide) then d
      else if x = τ.edge 1 3 (by decide) then e else f, by simp [edge_eq_edge_iff]⟩
  by_cases hσ : T.sign τ = 1
  · simp only [block, dif_pos hσ, slices_copy, positiveBlock] at h
    obtain ⟨a, b, c, d, e, f, rfl, rfl⟩ := eq_of_traces_tetrahedronBlock h
    obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hψ b d e f a c
    refine ⟨ψ, ?_, by simp⟩
    have := congrArg (List.map Prod.fst) (flatMap_blockSides_pos T ψ hσ)
    rw [List.map_flatMap] at this
    exact (this.trans (by simp [h₁, h₂, h₃, h₄, h₅, h₆])).symm
  · simp only [block, dif_neg hσ, slices_copy, negativeBlock] at h
    obtain ⟨a, b, c, d, e, f, rfl, rfl⟩ := eq_of_traces_tetrahedronBlock h
    obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hψ b e d f c a
    refine ⟨ψ, ?_, by simp⟩
    have := congrArg (List.map Prod.fst) (flatMap_blockSides_neg T ψ hσ)
    rw [List.map_flatMap] at this
    exact (this.trans (by simp [h₁, h₂, h₃, h₄, h₅, h₆])).symm

/-- A row of blocks has one colour for each edge of each tetrahedron. -/
theorem exists_eq_of_traces_blocks [Nonempty α] : ∀ (ts : List (T.Simplex 3)), ts.Nodup →
    ∀ {top C : List α},
    Traces (blocks T ec ts : SlicedTangle κ (NoCoupon κ) _ _).slices [] top C →
    ∃ ψ : T.Simplex 3 → T.Simplex 1 → α,
      top = (ts.flatMap (blockSides T)).flatMap
        (fun x => sideColours T (ψ (sideTetrahedron T x)) x) ∧ ∀ c ∈ C, c ∈ top
  | [], _, top, C, h => ⟨fun _ _ => Classical.arbitrary α, h.1.symm, by simp [h.2]⟩
  | τ :: ts, hts, top, C, h => by
    classical
    obtain ⟨hτ, hts⟩ := List.nodup_cons.1 hts
    obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append (w' := _) h
    obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := ([] : List α)) (M := []) (R := [])
      h₁ rfl rfl rfl
    obtain ⟨ψ₁, hψ₁, hC₁⟩ := exists_eq_of_traces_block T ec τ hN
    have hlen := Traces.length_eq (block T ec τ).isPath hN rfl
    obtain ⟨N', hN', rfl⟩ := Traces.exists_of_whisker (L := N) (M := []) (R := [])
      h₂ (by simp) hlen rfl
    obtain ⟨ψ, hψ, hC₂⟩ := exists_eq_of_traces_blocks ts hts hN'
    refine ⟨Function.update ψ τ ψ₁, ?_, fun c hc => ?_⟩
    · have hb : ∀ τ', ∀ x ∈ blockSides T τ', sideTetrahedron T x = τ' := fun τ' x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact sideTetrahedron_side T _
      rw [List.flatMap_cons, List.flatMap_append, List.append_nil, hψ, hψ₁]
      refine congrArg₂ (· ++ ·) (List.flatMap_congr fun x hx => ?_)
        (List.flatMap_congr fun x hx => ?_)
      · rw [hb τ x hx, Function.update_self]
      · obtain ⟨τ', hτ', hx⟩ := List.mem_flatMap.1 hx
        rw [hb τ' x hx, Function.update_of_ne fun e : τ' = τ => hτ (e ▸ hτ')]
    · rw [List.append_nil]
      rcases List.mem_append.1 hc with hc | hc
      · exact List.mem_append_left _ (hC₁ c hc)
      · exact List.mem_append_right _ (hC₂ c hc)

/-- Sorting bundles sorts their colours. -/
theorem eq_of_traces_sortBundles {β : Type*} [DecidableEq β] (ends : β → List (TangleEnd κ))
    {χ : β → List α} (hχ : ∀ x, (χ x).length = (ends x).length) :
    ∀ (L L' : List β) (hp : L.Perm L') {top C : List α},
      Traces (sortBundles ends L L' hp : SlicedTangle κ (NoCoupon κ) _ _).slices
        (L.flatMap χ) top C → top = L'.flatMap χ ∧ C = []
  | L, [], hp, top, C, h => by
    obtain rfl := hp.eq_nil
    exact ⟨h.1.symm, h.2⟩
  | L, x :: L', hp, top, C, h => by
    have hlen : ∀ A : List β, (A.flatMap χ).length = (A.flatMap ends).length := fun A => by
      simp [List.length_flatMap, hχ]
    obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append (w' := _) h
    rw [congrArg (List.flatMap χ)
      (eq_take_cons_drop (hp.mem_iff.2 List.mem_cons_self : x ∈ L))] at h₁
    obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := ([] : List α))
      (M := (L.take (L.idxOf x)).flatMap χ ++ χ x) (R := (L.drop (L.idxOf x + 1)).flatMap χ)
      h₁ (by simp) rfl (hlen _)
    obtain ⟨rfl, rfl⟩ := Traces.eq_of_braidWord true hN (hlen _) (hχ x)
    obtain ⟨N', hN', rfl⟩ := Traces.exists_of_whisker (L := χ x)
      (M := (L.take (L.idxOf x) ++ L.drop (L.idxOf x + 1)).flatMap χ) (R := [])
      h₂ (by simp) (hχ x) rfl
    obtain ⟨rfl, rfl⟩ := eq_of_traces_sortBundles ends hχ _ L' (perm_take_append_drop hp) hN'
    exact ⟨by simp, rfl⟩

/-- A meridian has one colour of its own. -/
theorem eq_of_traces_meridian {s : List (TangleEnd κ)} {δ : κ} {S top C : List α}
    (h : Traces (meridian s δ : SlicedTangle κ (NoCoupon κ) s s).slices S top C)
    (hS : S.length = s.length) : top = S ∧ ∃ c, C = [c] := by
  simp only [meridian, slices_comp, slices_copy, slices_whiskerLeft, slices_whiskerRight,
    ofGenerator] at h
  obtain ⟨U₁, C₁, _, h₁, h', rfl⟩ := Traces.exists_of_append h
  obtain ⟨U₂, C₂, _, h₂, h'', rfl⟩ := Traces.exists_of_append h'
  obtain ⟨U₃, C₃, C₄, h₃, h₄, rfl⟩ := Traces.exists_of_append h''
  obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := S) (M := []) (R := [])
    h₁ (by simp) hS rfl
  obtain ⟨-, c, _, rfl, rfl, rfl⟩ := hN
  obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := ([] : List α)) (M := S ++ [c]) (R := [c])
    h₂ (by simp) rfl rfl
  obtain ⟨rfl, rfl⟩ := Traces.eq_of_braidWord true hN hS rfl
  obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := ([] : List α)) (M := [c] ++ S) (R := [c])
    h₃ (by simp) rfl rfl
  obtain ⟨rfl, rfl⟩ := Traces.eq_of_braidWord true hN rfl hS
  obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := S) (M := [c, c]) (R := [])
    h₄ (by simp) hS rfl
  obtain ⟨-, c', -, rfl, rfl⟩ := hN
  exact ⟨by simp, c, rfl⟩

/-- The two bundles of a triangle are closed by equal colours, and its meridian has one more. -/
theorem eq_of_traces_triangleCaps {s : T.Simplex 2} {X Y top C : List α}
    (h : Traces (triangleCaps T ec dc s : SlicedTangle κ (NoCoupon κ) _ _).slices (X ++ Y) top C)
    (hX : X.length = 3) (hY : Y.length = 3) :
    top = [] ∧ Y = X.reverse ∧ ∃ c, C = [c] := by
  simp only [triangleCaps, slices_copy] at h
  obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append h
  obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := ([] : List α)) (M := X) (R := Y)
    h₁ rfl rfl (hY.trans (length_sideEnds T ec _).symm)
  obtain ⟨rfl, c, rfl⟩ := eq_of_traces_meridian hN (hX.trans (length_sideEnds T ec _).symm)
  obtain ⟨a₁, a₂, a₃, rfl⟩ := List.length_eq_three.1 hX
  obtain ⟨b₁, b₂, b₃, rfl⟩ := List.length_eq_three.1 hY
  simp [bundleCaps, Traces] at h₂
  obtain ⟨_, ⟨rfl, rfl⟩, _, ⟨rfl, rfl⟩, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := h₂
  exact ⟨rfl, by simp_all, c, rfl⟩

/-- The closed bundles have equal colours, and one more colour for each triangle. -/
theorem eq_of_traces_caps {χ : T.Simplex 2 × Bool → List α} (hχ : ∀ x, (χ x).length = 3) :
    ∀ (ts : List (T.Simplex 2)) {top C : List α},
      Traces (caps T ec dc ts : SlicedTangle κ (NoCoupon κ) _ _).slices
        ((ts.flatMap (triangleSides T)).flatMap χ) top C →
      (∀ s ∈ ts, χ (s, false) = (χ (s, true)).reverse) ∧ C.length = ts.length
  | [], top, C, h => ⟨by simp, by simp [h.2]⟩
  | s :: ts, top, C, h => by
    obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append (w' := _) h
    obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := ([] : List α))
      (M := χ (s, true) ++ χ (s, false)) (R := (ts.flatMap (triangleSides T)).flatMap χ)
      h₁ (by simp [triangleSides]) rfl
      (by simp [List.length_flatMap, hχ, length_sideEnds])
    obtain ⟨rfl, hs, c, rfl⟩ := eq_of_traces_triangleCaps T ec dc hN (hχ _) (hχ _)
    obtain ⟨N', hN', rfl⟩ := Traces.exists_of_whisker (L := ([] : List α))
      (M := (ts.flatMap (triangleSides T)).flatMap χ) (R := []) h₂ (by simp) rfl rfl
    obtain ⟨hts, hC⟩ := eq_of_traces_caps hχ ts hN'
    exact ⟨List.forall_mem_cons.2 ⟨hs, hts⟩, by simp [hC, add_comm]⟩

/-- What is the same for two sides in one tetrahedron is the same all round an edge. -/
theorem eq_of_forall_tetrahedron {val : T.Simplex 2 × Fin 3 → α}
    (hval : ∀ (τ : T.Simplex 3) i j m n,
      triangleSide (τ.face i, m) = triangleSide (τ.face j, n) →
        val (τ.face i, m) = val (τ.face j, n))
    {p q : T.Simplex 2 × Fin 3} (h : triangleSide p = triangleSide q) : val p = val q := by
  refine eq_of_linkGraph_connected (T.isSingularManifold.edge_link_connected _
    (triangleSide p).2.2 (Simplex.card_vertices _)) (F := triangleSide p) (fun τ i j m n hmn => ?_)
    (triangleSide_eq_face p).symm ((triangleSide_eq_face q).symm.trans h.symm)
  exact hval τ i j m n (by rw [triangleSide_eq_face, triangleSide_eq_face, hmn])

/-- One line of the caps shows the first bundle of a given triangle and its meridian. -/
theorem exists_mem_tgt_caps : ∀ (ts : List (T.Simplex 2)), ∀ s ∈ ts,
    ∃ x ∈ (caps T ec dc ts : SlicedTangle κ (NoCoupon κ) _ _).slices,
      ∀ a ∈ sideEnds T ec (s, true) ++ [(dc s, true)], a ∈ x.tgt
  | [], s, hs => by simp at hs
  | s' :: ts, s, hs => by
    rcases List.mem_cons.1 hs with rfl | hs
    · refine ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_append_left _
        (List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩),
          rfl⟩), rfl⟩), fun a ha => ?_⟩
      simp [Slice.tgt, Slice.whisker, Generator.tgt] at ha ⊢
      tauto
    · obtain ⟨x, hx, h⟩ := exists_mem_tgt_caps ts s hs
      refine ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩), fun a ha => ?_⟩
      simp [h a ha]

/-- **The chain mail is labelled by its components**, one for each edge and one meridian for
each triangle, when its colours number these. -/
theorem isComponentLabelled_word {m : ℕ} (e : T.Simplex 1 ⊕ T.Simplex 2 ≃ Fin m) :
    (word T (e ∘ Sum.inl) (e ∘ Sum.inr) :
      SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).IsComponentLabelled := by
  classical
  refine isComponentLabelled_of_traces _ (fun i => ?_) ?_
  · have hi : ∃ s, ∃ a ∈ sideEnds T (e ∘ Sum.inl) (s, true) ++ [(e (Sum.inr s), true)],
        a.1 = i := by
      obtain ⟨e' | s, rfl⟩ := e.surjective i
      · obtain ⟨⟨s, k⟩, rfl⟩ := exists_triangleSide_eq T e'
        refine ⟨s, ?_⟩
        fin_cases k <;> simp [sideEnds, triangleSide]
      · exact ⟨s, _, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    obtain ⟨s, a, ha, rfl⟩ := hi
    obtain ⟨x, hx, h⟩ := exists_mem_tgt_caps T (e ∘ Sum.inl) (e ∘ Sum.inr)
      Finset.univ.toList s (by simp)
    exact ⟨x, List.mem_append_right _ (List.mem_append_right _ hx), a,
      List.mem_append_right _ (h a ha), rfl⟩
  · intro α _ C h
    obtain ⟨U₁, C₁, _, h₁, h', rfl⟩ := Traces.exists_of_append (w' := _) h
    obtain ⟨U₂, C₂, C₃, h₂, h₃, rfl⟩ := Traces.exists_of_append (w' := _) h'
    obtain ⟨ψ, hU₁, hC₁⟩ := exists_eq_of_traces_blocks T _ _ (Finset.nodup_toList _) h₁
    subst hU₁
    let χ := fun x => sideColours T (ψ (sideTetrahedron T x)) x
    obtain ⟨rfl, rfl⟩ := eq_of_traces_sortBundles (χ := χ) (sideEnds T (e ∘ Sum.inl))
      (fun x => by simp [χ, length_sideColours, length_sideEnds]) _ _ _ h₂
    obtain ⟨hrev, hC₃⟩ := eq_of_traces_caps T _ _ (χ := χ)
      (fun x => length_sideColours T _ x) _ h₃
    let val : T.Simplex 2 × Fin 3 → α := fun p =>
      ψ (sideTetrahedron T (p.1, true)) (triangleSide p)
    have hval : ∀ p b, ψ (sideTetrahedron T (p.1, b)) (triangleSide p) = val p := by
      rintro ⟨s, k⟩ (_ | _)
      · exact eq_of_sideColours_eq_reverse T (hrev s (by simp)) k
      · rfl
    have hconst : ∀ p q, triangleSide p = triangleSide q → val p = val q := fun p q =>
      eq_of_forall_tetrahedron T fun τ i j k l hkl => by
        have hτ : ∀ i, sideTetrahedron T (τ.face i, (side T (τ, i)).2) = τ := fun i =>
          sideTetrahedron_side T (τ, i)
        rw [← hval (τ.face i, k) (side T (τ, i)).2, ← hval (τ.face j, l) (side T (τ, j)).2,
          hτ, hτ, hkl]
    choose side' hside' using exists_triangleSide_eq T
    have hidx : ∀ s : T.Simplex 2, Finset.univ.toList.idxOf s < C₃.length := fun s => by
      rw [hC₃]; exact List.idxOf_lt_length_iff.2 (by simp)
    refine ⟨fun i => Sum.elim (fun e' => val (side' e'))
      (fun s => C₃[Finset.univ.toList.idxOf s]'(hidx s)) (e.symm i), fun c hc => ?_⟩
    simp only [List.nil_append, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 (hC₁ c hc)
      obtain ⟨k, rfl⟩ := exists_triangleSide_of_mem_sideColours T hx
      refine ⟨e (Sum.inl (triangleSide (x.1, k))), ?_⟩
      simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      exact (hconst _ _ (hside' _)).trans (hval (x.1, k) x.2).symm
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      refine ⟨e (Sum.inr (Finset.univ.toList[k]'(hC₃ ▸ hk))), ?_⟩
      simp [(Finset.nodup_toList _).idxOf_getElem]

end Canon.ChainMail
