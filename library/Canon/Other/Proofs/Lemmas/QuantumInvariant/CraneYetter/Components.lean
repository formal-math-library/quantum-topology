import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourTrace
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.TriangleLink
import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplexLink
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Components
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Word

/-!
# The components of the Crane–Yetter word

Whatever colours are given to its strands, the word has one colour for each triangle, as the link
of a triangle is connected, and one for the meridian of each tetrahedron. So the word of colours
that number the triangles and the tetrahedra is labelled by its components.

## Main result

* `Canon.CraneYetter.isComponentLabelled_word`
-/

noncomputable section

namespace Canon.CraneYetter

open SlicedTangle OrderedSimplicialComplex

universe v w

variable {V : Type} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)
  {κ : Type v} (ec : W.Simplex 2 → κ) (dc : W.Simplex 3 → κ) {α : Type w}

omit [Fintype V] in
/-- A triangle of a simplex determines the positions of its corners. -/
theorem triangle_eq_triangle_iff {K : OrderedSimplicialComplex V} {n : ℕ} {t : K.Simplex n}
    {i j l i' j' l' : Fin (n + 1)} {h : i < j ∧ j < l} {h' : i' < j' ∧ j' < l'} :
    t.triangle i j l h = t.triangle i' j' l' h' ↔ i = i' ∧ j = j' ∧ l = l' := by
  refine ⟨fun he => ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  exact ⟨t.injective (congrArg (fun x : K.Simplex 2 => x.1 0) he),
    t.injective (congrArg (fun x : K.Simplex 2 => x.1 1) he),
    t.injective (congrArg (fun x : K.Simplex 2 => x.1 2) he)⟩

omit [Fintype V] in
/-- The triangles of a tetrahedron are its faces. -/
theorem triangle_eq_face {K : OrderedSimplicialComplex V} (τ : K.Simplex 3) :
    τ.triangle 1 2 3 (by decide) = τ.face 0 ∧ τ.triangle 0 2 3 (by decide) = τ.face 1 ∧
      τ.triangle 0 1 3 (by decide) = τ.face 2 ∧ τ.triangle 0 1 2 (by decide) = τ.face 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Subtype.ext (funext fun i => by fin_cases i <;> rfl)

/-- The colours of the bundle at a side, for colours of the triangles. -/
def sideColours (ψ : W.Simplex 2 → α) (x : W.Simplex 3 × Bool) : List α :=
  (sideEnds W ψ x).map Prod.fst

theorem length_sideColours (ψ : W.Simplex 2 → α) (x : W.Simplex 3 × Bool) :
    (sideColours W ψ x).length = 4 := by
  obtain ⟨τ, _ | _⟩ := x <;> rfl

theorem length_sideEnds (x : W.Simplex 3 × Bool) : (sideEnds W ec x).length = 4 := by
  obtain ⟨τ, _ | _⟩ := x <;> rfl

theorem exists_face_of_mem_sideColours {ψ : W.Simplex 2 → α} {x : W.Simplex 3 × Bool} {c : α}
    (h : c ∈ sideColours W ψ x) : ∃ m, ψ (x.1.face m) = c := by
  obtain ⟨τ, b⟩ := x
  obtain ⟨h₀, h₁, h₂, h₃⟩ := triangle_eq_face τ
  cases b <;> simp [sideColours, sideEnds, h₀, h₁, h₂, h₃] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨0, rfl⟩
      | exact ⟨1, rfl⟩
      | exact ⟨2, rfl⟩
      | exact ⟨3, rfl⟩

/-- The two bundles of a tetrahedron agree only if they have one colour on each side. -/
theorem eq_of_sideColours_eq_reverse {ψ ψ' : W.Simplex 2 → α} {τ : W.Simplex 3}
    (h : sideColours W ψ' (τ, false) = (sideColours W ψ (τ, true)).reverse) (m : Fin 4) :
    ψ' (τ.face m) = ψ (τ.face m) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := triangle_eq_face τ
  simp [sideColours, sideEnds, h₀, h₁, h₂, h₃] at h
  obtain ⟨_, _, _, _⟩ := h
  fin_cases m <;> assumption

/-- The 4-simplex that puts out a side. -/
def sideSimplex (x : W.Simplex 3 × Bool) : W.Simplex 4 :=
  ((Equiv.ofBijective _ (side_bijective W)).symm x).1

theorem sideSimplex_side (p : W.Simplex 4 × Fin 5) : sideSimplex W (side W p) = p.1 :=
  congrArg Prod.fst ((Equiv.ofBijective _ (side_bijective W)).symm_apply_apply p)

variable (a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : κ) in
/-- The ten arcs of a positive block have one colour each, and nothing else happens in it. -/
theorem eq_of_traces_positiveBlock {top C : List α}
    (h : Traces (positiveBlock (Coupon := NoCoupon κ) a012 a013 a014 a023 a024 a034 a123 a124 a134
        a234).slices [] top C) :
    ∃ p q r s t u v w x y, C = [p, q, r, s, t, u, v, w, x, y] ∧
      top = [p, q, r, w, r, s, t, v, w, v, x, y, x, t, u, q, y, u, s, p] := by
  simp [positiveBlock, positiveCups, ChainMail.crossBundles, braidWord, passRight, bundle,
    slices_comp, slices_copy, slices_whiskerLeft, slices_whiskerRight, ofGenerator, Slice.whisker,
    Traces] at h
  obtain ⟨p, q, r, s, t, u, v, w, x, y, rfl, rfl⟩ := h
  exact ⟨p, q, r, s, t, u, v, w, x, y, rfl, rfl⟩

variable (a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : κ) in
/-- The ten arcs of a negative block have one colour each, and nothing else happens in it. -/
theorem eq_of_traces_negativeBlock {top C : List α}
    (h : Traces (negativeBlock (Coupon := NoCoupon κ) a012 a013 a014 a023 a024 a034 a123 a124 a134
        a234).slices [] top C) :
    ∃ p q r s t u v w x y, C = [p, q, r, s, t, u, v, w, x, y] ∧
      top = [p, s, u, y, q, u, t, x, y, x, v, w, v, t, s, r, w, r, q, p] := by
  simp [negativeBlock, negativeCups, ChainMail.crossBundles, braidWord, passRight, bundle,
    slices_comp, slices_copy, slices_whiskerLeft, slices_whiskerRight, ofGenerator, Slice.whisker,
    Traces] at h
  obtain ⟨p, q, r, s, t, u, v, w, x, y, rfl, rfl⟩ := h
  exact ⟨p, q, r, s, t, u, v, w, x, y, rfl, rfl⟩

/-- The block of a 4-simplex has one colour for each triangle of the simplex. -/
theorem exists_eq_of_traces_block (ξ : W.Simplex 4) {top C : List α}
    (h : Traces (block W ec ξ : SlicedTangle κ (NoCoupon κ) _ _).slices [] top C) :
    ∃ ψ : W.Simplex 2 → α, top = (blockSides W ξ).flatMap (sideColours W ψ) ∧
      ∀ c ∈ C, c ∈ top := by
  classical
  have hψ : ∀ p q r s t u v w x y : α, ∃ ψ : W.Simplex 2 → α,
      ψ (ξ.triangle 0 1 3 (by decide)) = p ∧
      ψ (ξ.triangle 1 2 3 (by decide)) = q ∧
      ψ (ξ.triangle 0 2 3 (by decide)) = r ∧
      ψ (ξ.triangle 0 3 4 (by decide)) = s ∧
      ψ (ξ.triangle 2 3 4 (by decide)) = t ∧
      ψ (ξ.triangle 1 3 4 (by decide)) = u ∧
      ψ (ξ.triangle 0 2 4 (by decide)) = v ∧
      ψ (ξ.triangle 0 1 2 (by decide)) = w ∧
      ψ (ξ.triangle 1 2 4 (by decide)) = x ∧
      ψ (ξ.triangle 0 1 4 (by decide)) = y :=
    fun p q r s t u v w x y => ⟨fun z => if z = ξ.triangle 0 1 3 (by decide) then p else
      if z = ξ.triangle 1 2 3 (by decide) then q else
      if z = ξ.triangle 0 2 3 (by decide) then r else
      if z = ξ.triangle 0 3 4 (by decide) then s else
      if z = ξ.triangle 2 3 4 (by decide) then t else
      if z = ξ.triangle 1 3 4 (by decide) then u else
      if z = ξ.triangle 0 2 4 (by decide) then v else
      if z = ξ.triangle 0 1 2 (by decide) then w else
      if z = ξ.triangle 1 2 4 (by decide) then x else
      y,
      by simp [triangle_eq_triangle_iff]⟩
  by_cases hσ : W.sign ξ = 1
  · simp only [block, dif_pos hσ, slices_copy] at h
    obtain ⟨p, q, r, s, t, u, v, w, x, y, rfl, rfl⟩ :=
      eq_of_traces_positiveBlock _ _ _ _ _ _ _ _ _ _ h
    obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := hψ p q r s t u v w x y
    refine ⟨ψ, ?_, by simp⟩
    have := congrArg (List.map Prod.fst) (flatMap_blockSides_pos W ψ hσ)
    rw [List.map_flatMap] at this
    exact (this.trans (by simp [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀])).symm
  · simp only [block, dif_neg hσ, slices_copy] at h
    obtain ⟨p, q, r, s, t, u, v, w, x, y, rfl, rfl⟩ :=
      eq_of_traces_negativeBlock _ _ _ _ _ _ _ _ _ _ h
    obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := hψ p q r s t u v w x y
    refine ⟨ψ, ?_, by simp⟩
    have := congrArg (List.map Prod.fst) (flatMap_blockSides_neg W ψ hσ)
    rw [List.map_flatMap] at this
    exact (this.trans (by simp [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀])).symm

/-- A row of blocks has one colour for each triangle of each 4-simplex. -/
theorem exists_eq_of_traces_blocks [Nonempty α] : ∀ (xs : List (W.Simplex 4)), xs.Nodup →
    ∀ {top C : List α},
    Traces (blocks W ec xs : SlicedTangle κ (NoCoupon κ) _ _).slices [] top C →
    ∃ ψ : W.Simplex 4 → W.Simplex 2 → α,
      top = (xs.flatMap (blockSides W)).flatMap
        (fun x => sideColours W (ψ (sideSimplex W x)) x) ∧ ∀ c ∈ C, c ∈ top
  | [], _, top, C, h => ⟨fun _ _ => Classical.arbitrary α, h.1.symm, by simp [h.2]⟩
  | ξ :: xs, hxs, top, C, h => by
    classical
    obtain ⟨hξ, hxs⟩ := List.nodup_cons.1 hxs
    obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append (w' := _) h
    obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := ([] : List α)) (M := []) (R := [])
      h₁ rfl rfl rfl
    obtain ⟨ψ₁, hψ₁, hC₁⟩ := exists_eq_of_traces_block W ec ξ hN
    have hlen := Traces.length_eq (block W ec ξ).isPath hN rfl
    obtain ⟨N', hN', rfl⟩ := Traces.exists_of_whisker (L := N) (M := []) (R := [])
      h₂ (by simp) hlen rfl
    obtain ⟨ψ, hψ, hC₂⟩ := exists_eq_of_traces_blocks xs hxs hN'
    refine ⟨Function.update ψ ξ ψ₁, ?_, fun c hc => ?_⟩
    · have hb : ∀ ξ', ∀ x ∈ blockSides W ξ', sideSimplex W x = ξ' := fun ξ' x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact sideSimplex_side W _
      rw [List.flatMap_cons, List.flatMap_append, List.append_nil, hψ, hψ₁]
      refine congrArg₂ (· ++ ·) (List.flatMap_congr fun x hx => ?_)
        (List.flatMap_congr fun x hx => ?_)
      · rw [hb ξ x hx, Function.update_self]
      · obtain ⟨ξ', hξ', hx⟩ := List.mem_flatMap.1 hx
        rw [hb ξ' x hx, Function.update_of_ne fun e : ξ' = ξ => hξ (e ▸ hξ')]
    · rw [List.append_nil]
      rcases List.mem_append.1 hc with hc | hc
      · exact List.mem_append_left _ (hC₁ c hc)
      · exact List.mem_append_right _ (hC₂ c hc)

/-- The two bundles of a tetrahedron are closed by equal colours, and its meridian has one more. -/
theorem eq_of_traces_tetrahedronCaps {τ : W.Simplex 3} {X Y top C : List α}
    (h : Traces (tetrahedronCaps W ec dc τ : SlicedTangle κ (NoCoupon κ) _ _).slices
      (X ++ Y) top C)
    (hX : X.length = 4) (hY : Y.length = 4) :
    top = [] ∧ Y = X.reverse ∧ ∃ c, C = [c] := by
  simp only [tetrahedronCaps, slices_copy] at h
  obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append h
  obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := ([] : List α)) (M := X) (R := Y)
    h₁ rfl rfl (hY.trans (length_sideEnds W ec _).symm)
  obtain ⟨rfl, c, rfl⟩ :=
    ChainMail.eq_of_traces_meridian hN (hX.trans (length_sideEnds W ec _).symm)
  obtain ⟨a₁, a₂, a₃, a₄, rfl⟩ := List.length_eq_four.1 hX
  obtain ⟨b₁, b₂, b₃, b₄, rfl⟩ := List.length_eq_four.1 hY
  simp [bundleCaps, Traces] at h₂
  obtain ⟨_, ⟨rfl, rfl⟩, _, ⟨rfl, rfl⟩, _, ⟨rfl, rfl⟩, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := h₂
  exact ⟨by assumption, by simp_all, c, rfl⟩

/-- The closed bundles have equal colours, and one more colour for each tetrahedron. -/
theorem eq_of_traces_caps {χ : W.Simplex 3 × Bool → List α} (hχ : ∀ x, (χ x).length = 4) :
    ∀ (ts : List (W.Simplex 3)) {top C : List α},
      Traces (caps W ec dc ts : SlicedTangle κ (NoCoupon κ) _ _).slices
        ((ts.flatMap (tetrahedronSides W)).flatMap χ) top C →
      (∀ τ ∈ ts, χ (τ, false) = (χ (τ, true)).reverse) ∧ C.length = ts.length
  | [], top, C, h => ⟨by simp, by simp [h.2]⟩
  | τ :: ts, top, C, h => by
    obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append (w' := _) h
    obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := ([] : List α))
      (M := χ (τ, true) ++ χ (τ, false)) (R := (ts.flatMap (tetrahedronSides W)).flatMap χ)
      h₁ (by simp [tetrahedronSides]) rfl
      (by simp [List.length_flatMap, hχ, length_sideEnds])
    obtain ⟨rfl, hτ, c, rfl⟩ := eq_of_traces_tetrahedronCaps W ec dc hN (hχ _) (hχ _)
    obtain ⟨N', hN', rfl⟩ := Traces.exists_of_whisker (L := ([] : List α))
      (M := (ts.flatMap (tetrahedronSides W)).flatMap χ) (R := []) h₂ (by simp) rfl rfl
    obtain ⟨hts, hC⟩ := eq_of_traces_caps hχ ts hN'
    exact ⟨List.forall_mem_cons.2 ⟨hτ, hts⟩, by simp [hC, add_comm]⟩

/-- One line of the caps shows the first bundle of a given tetrahedron and its meridian. -/
theorem exists_mem_tgt_caps : ∀ (ts : List (W.Simplex 3)), ∀ τ ∈ ts,
    ∃ x ∈ (caps W ec dc ts : SlicedTangle κ (NoCoupon κ) _ _).slices,
      ∀ a ∈ sideEnds W ec (τ, true) ++ [(dc τ, true)], a ∈ x.tgt
  | [], τ, hτ => by simp at hτ
  | τ' :: ts, τ, hτ => by
    rcases List.mem_cons.1 hτ with rfl | hτ
    · refine ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_append_left _
        (List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩),
          rfl⟩), rfl⟩), fun a ha => ?_⟩
      simp [Slice.tgt, Slice.whisker, Generator.tgt] at ha ⊢
      tauto
    · obtain ⟨x, hx, h⟩ := exists_mem_tgt_caps ts τ hτ
      refine ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩), fun a ha => ?_⟩
      simp [h a ha]

/-- Every triangle is a face of a tetrahedron. -/
theorem exists_face_eq (F : W.Simplex 2) : ∃ p : W.Simplex 3 × Fin 4, p.1.face p.2 = F :=
  exists_face_eq_of_connected (W.connected_linkGraph_triangle F)

/-- **The word is labelled by its components**, one for each triangle and one meridian for each
tetrahedron, when its colours number these. -/
theorem isComponentLabelled_word {m : ℕ} (e : W.Simplex 2 ⊕ W.Simplex 3 ≃ Fin m) :
    (word W (e ∘ Sum.inl) (e ∘ Sum.inr) :
      SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).IsComponentLabelled := by
  classical
  refine isComponentLabelled_of_traces _ (fun i => ?_) ?_
  · have hi : ∃ τ, ∃ a ∈ sideEnds W (e ∘ Sum.inl) (τ, true) ++ [(e (Sum.inr τ), true)],
        a.1 = i := by
      obtain ⟨F | τ, rfl⟩ := e.surjective i
      · obtain ⟨⟨τ, k⟩, rfl⟩ := exists_face_eq W F
        obtain ⟨h₀, h₁, h₂, h₃⟩ := triangle_eq_face τ
        refine ⟨τ, ?_⟩
        fin_cases k <;> simp [sideEnds, h₀, h₁, h₂, h₃]
      · exact ⟨τ, _, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    obtain ⟨τ, a, ha, rfl⟩ := hi
    obtain ⟨x, hx, h⟩ := exists_mem_tgt_caps W (e ∘ Sum.inl) (e ∘ Sum.inr)
      Finset.univ.toList τ (by simp)
    exact ⟨x, List.mem_append_right _ (List.mem_append_right _ hx), a,
      List.mem_append_right _ (h a ha), rfl⟩
  · intro α _ C h
    obtain ⟨U₁, C₁, _, h₁, h', rfl⟩ := Traces.exists_of_append (w' := _) h
    obtain ⟨U₂, C₂, C₃, h₂, h₃, rfl⟩ := Traces.exists_of_append (w' := _) h'
    obtain ⟨ψ, hU₁, hC₁⟩ := exists_eq_of_traces_blocks W _ _ (Finset.nodup_toList _) h₁
    subst hU₁
    let χ := fun x => sideColours W (ψ (sideSimplex W x)) x
    obtain ⟨rfl, rfl⟩ := ChainMail.eq_of_traces_sortBundles (χ := χ) (sideEnds W (e ∘ Sum.inl))
      (fun x => by simp [χ, length_sideColours, length_sideEnds]) _ _ _ h₂
    obtain ⟨hrev, hC₃⟩ := eq_of_traces_caps W _ _ (χ := χ)
      (fun x => length_sideColours W _ x) _ h₃
    let val : W.Simplex 3 × Fin 4 → α := fun p => ψ (sideSimplex W (p.1, true)) (p.1.face p.2)
    have hval : ∀ p b, ψ (sideSimplex W (p.1, b)) (p.1.face p.2) = val p := by
      rintro ⟨τ, k⟩ (_ | _)
      · exact eq_of_sideColours_eq_reverse W (hrev τ (by simp)) k
      · rfl
    have hconst : ∀ p q : W.Simplex 3 × Fin 4, p.1.face p.2 = q.1.face q.2 → val p = val q :=
      fun p q hpq => eq_of_linkGraph_connected (W.connected_linkGraph_triangle _)
        (fun ξ i j k l hkl => by
          have hξ : ∀ i, sideSimplex W (ξ.face i, (side W (ξ, i)).2) = ξ := fun i =>
            sideSimplex_side W (ξ, i)
          rw [← hval (ξ.face i, k) (side W (ξ, i)).2, ← hval (ξ.face j, l) (side W (ξ, j)).2,
            hξ, hξ, hkl]) hpq rfl
    choose side' hside' using exists_face_eq W
    have hidx : ∀ τ : W.Simplex 3, Finset.univ.toList.idxOf τ < C₃.length := fun τ => by
      rw [hC₃]; exact List.idxOf_lt_length_iff.2 (by simp)
    refine ⟨fun i => Sum.elim (fun F => val (side' F))
      (fun τ => C₃[Finset.univ.toList.idxOf τ]'(hidx τ)) (e.symm i), fun c hc => ?_⟩
    simp only [List.nil_append, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 (hC₁ c hc)
      obtain ⟨k, rfl⟩ := exists_face_of_mem_sideColours W hx
      refine ⟨e (Sum.inl (x.1.face k)), ?_⟩
      simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      exact (hconst _ _ (hside' _)).trans (hval (x.1, k) x.2).symm
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      refine ⟨e (Sum.inr (Finset.univ.toList[k]'(hC₃ ▸ hk))), ?_⟩
      simp [(Finset.nodup_toList _).idxOf_getElem]

end Canon.CraneYetter
