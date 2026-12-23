/-
Tests for orientations of regions and frames of edge germs.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.CornerWalk
import Canon.Lemmas.SimplicialComplex.TriangleList
import Canon.TensorCat.Shadow.TetrahedralSymbol
import Canon.Topology.PiecewiseLinear.Shadow.GermFrame
import Mathlib.Data.Fintype.Perm

/-!
# Tests for triangulated simple polyhedra

The models of the neighbourhoods in a simple polyhedron: three pages on a path of two binding
edges, and the cone over the edges of a tetrahedron.  Their regions are orientable and they have
frames; in every frame the two germs at the middle of the binding are listed in opposite orders
and the four germs at the true vertex as the nodes of the planar tetrahedral graph.  In every
triangulated simple polyhedron the germs at a vertex, in the order of a frame, carry the legs that
the pairing and the 6j-symbol take.  The Möbius band has no orientation of its region, and four
pages on one edge have no frame.
-/

noncomputable section

namespace Geometry.SimplicialComplex.GermFrameSanity

open FurtherTheory.ShadowFrames TensorCat TriangleList

variable {ι : Type*} [DecidableEq ι] {T : Finset (Finset ι)}

/-- A segment is singular when three or more of the listed triangles contain it. -/
theorem isSingularEdge_point_iff (hT : ∀ t ∈ T, t.card = 3) (a b : ι) :
    (triangleComplex T).IsSingularEdge (point a) (point b) ↔
      a ≠ b ∧ 3 ≤ (T.filter fun t => a ∈ t ∧ b ∈ t).card := by
  rw [IsSingularEdge, encard_triangles_through hT, ne_eq, point_eq_iff, Nat.ofNat_le_cast]

/-- The singular edges at a vertex, by index. -/
theorem branches_point (hT : ∀ t ∈ T, t.card = 3) [Fintype ι] (a : ι) :
    (triangleComplex T).branches (point a) =
      ↑((Finset.univ.filter fun b => a ≠ b ∧ 3 ≤ (T.filter fun t => a ∈ t ∧ b ∈ t).card).image
        point) := by
  ext x
  simp only [branches, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨a', b, ha, rfl⟩ := exists_point_of_three_le_encard h.2
    rw [point_eq_iff] at ha
    exact ⟨b, (isSingularEdge_point_iff hT a b).1 h, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact (isSingularEdge_point_iff hT a b).2 hb

/-- A vertex with singular edges is one of the listed vertices. -/
theorem exists_point_of_ncard_branches {w : ι →₀ ℝ} {n : ℕ}
    (h : ((triangleComplex T).branches w).ncard = n + 1) : ∃ a, point a = w := by
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    ((triangleComplex T).branches w).ncard ≠ 0)
  obtain ⟨a, -, ha, -⟩ := exists_point_of_three_le_encard hx.2
  exact ⟨a, ha⟩

/-- The number of singular edges at a vertex. -/
theorem ncard_branches_point (hT : ∀ t ∈ T, t.card = 3) [Fintype ι] (a : ι) :
    ((triangleComplex T).branches (point a)).ncard =
      (Finset.univ.filter fun b => a ≠ b ∧ 3 ≤ (T.filter fun t => a ∈ t ∧ b ∈ t).card).card := by
  rw [branches_point hT, Set.ncard_coe_finset, Finset.card_image_of_injective _ point_injective]

/-- The third vertices at a segment, by index. -/
theorem isOrderedFace_third_iff (a b : ι) (y : ι →₀ ℝ) :
    (triangleComplex T).IsOrderedFace ![point a, point b, y] ↔
      ∃ c, point c = y ∧ Function.Injective ![a, b, c] ∧ ∃ t ∈ T, ∀ i, ![a, b, c] i ∈ t := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := exists_comp_eq_of_isOrderedFace h
    have h0 : u 0 = a := point_injective (congrFun hu 0)
    have h1 : u 1 = b := point_injective (congrFun hu 1)
    have hu' : u = ![a, b, u 2] := by
      funext i; fin_cases i <;> simp [h0, h1]
    rw [← hu, isOrderedFace_comp_iff, hu'] at h
    exact ⟨u 2, congrFun hu 2, h⟩
  · rintro ⟨c, rfl, h⟩
    have : ![point a, point b, point c] = point ∘ ![a, b, c] := by
      funext i; fin_cases i <;> rfl
    rw [this, isOrderedFace_comp_iff]
    exact h

/-- An edge in infinitely many triangles is singular too, so no coherence is asked across it. -/
theorem isSingularEdge_of_infinite {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) {w x : E} (hwx : w ≠ x)
    (h : {t | t ∈ K.faces ∧ t.card = 3 ∧ w ∈ t ∧ x ∈ t}.Infinite) : K.IsSingularEdge w x :=
  ⟨hwx, by rw [h.encard_eq]; exact le_top⟩

/-- An orientation of the regions from signs on the listings of the triangles. -/
def regionOrientation (hT : ∀ t ∈ T, t.card = 3) (f : (Fin 3 → ι) → ℤ)
    (hf : ∀ u, Function.Injective u ∧ (∃ t ∈ T, ∀ a, u a ∈ t) → f u = 1 ∨ f u = -1)
    (hf0 : ∀ u, ¬(Function.Injective u ∧ ∃ t ∈ T, ∀ a, u a ∈ t) → f u = 0)
    (hp : ∀ u (π : Equiv.Perm (Fin 3)), f (u ∘ π) = (Equiv.Perm.sign π : ℤ) * f u)
    (ho : ∀ a b x y : ι, a ≠ b → ¬(x ≠ y ∧ 3 ≤ (T.filter fun t => x ∈ t ∧ y ∈ t).card) →
      (Function.Injective ![a, x, y] ∧ ∃ t ∈ T, ∀ i, ![a, x, y] i ∈ t) →
      (Function.Injective ![b, x, y] ∧ ∃ t ∈ T, ∀ i, ![b, x, y] i ∈ t) →
      f ![a, x, y] = -f ![b, x, y]) :
    (triangleComplex T).RegionOrientation where
  toFun := pushSigns f
  toFun_eq_zero v hv := by
    by_cases h : ∃ u, point ∘ u = v
    · obtain ⟨u, rfl⟩ := h
      rw [pushSigns_comp]
      exact hf0 u fun h => hv ((isOrderedFace_comp_iff u).2 h)
    · exact Function.extend_apply' _ _ _ h
  toFun_eq_one_or v hv := by
    obtain ⟨u, rfl⟩ := exists_comp_eq_of_isOrderedFace hv
    rw [pushSigns_comp]
    exact hf u ((isOrderedFace_comp_iff u).1 hv)
  toFun_comp_perm := pushSigns_comp_perm f hp
  opposite a b x y hab hs ha hb := by
    obtain ⟨u, hu⟩ := exists_comp_eq_of_isOrderedFace ha
    obtain ⟨v, hv⟩ := exists_comp_eq_of_isOrderedFace hb
    obtain rfl : point (u 0) = a := congrFun hu 0
    obtain rfl : point (u 1) = x := congrFun hu 1
    obtain rfl : point (u 2) = y := congrFun hu 2
    obtain rfl : point (v 0) = b := congrFun hv 0
    have hu' : u = ![u 0, u 1, u 2] := by funext i; fin_cases i <;> rfl
    have hv' : v = ![v 0, u 1, u 2] := by
      funext i
      fin_cases i
      · rfl
      · exact point_injective (congrFun hv 1)
      · exact point_injective (congrFun hv 2)
    rw [← hu, isOrderedFace_comp_iff, hu'] at ha
    rw [← hv, isOrderedFace_comp_iff, hv'] at hb
    rw [← hu, ← hv, pushSigns_comp, pushSigns_comp, hu', hv']
    exact ho _ _ _ _ (fun h => hab (congrArg point h))
      (fun h => hs ((isSingularEdge_point_iff hT _ _).2 h)) ha hb

/-! ### Orientations of regions -/

/-- The signs on the cone over the edges of a tetrahedron that put the apex first and the base
in increasing order. -/
def coneSigns (u : Fin 3 → Fin 5) : ℤ :=
  if Function.Injective u ∧ ∃ t ∈ cone, ∀ a, u a ∈ t then
    (if u 0 = 4 then (if u 1 < u 2 then 1 else -1)
      else if u 1 = 4 then (if u 2 < u 0 then 1 else -1)
      else (if u 0 < u 1 then 1 else -1))
  else 0

/-- Example. The regions at a true vertex are oriented independently: there is an orientation in
which two triangles on a singular edge induce the same orientation on it. -/
theorem exists_regionOrientation_cone :
    ∃ ω : (triangleComplex cone).RegionOrientation,
      ω.toFun ![point 1, point 4, point 0] = ω.toFun ![point 2, point 4, point 0] ∧
        ω.toFun ![point 1, point 4, point 0] ≠ 0 := by
  refine ⟨regionOrientation (by decide) coneSigns (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel),
    ?_⟩
  have : ∀ a b c : Fin 5, ![point a, point b, point c] = point ∘ ![a, b, c] := fun a b c => by
    funext i; fin_cases i <;> rfl
  change pushSigns coneSigns _ = pushSigns coneSigns _ ∧ pushSigns coneSigns _ ≠ 0
  rw [this, this, pushSigns_comp, pushSigns_comp]
  decide

/-- An orientation of the regions is nothing more than signs on the listings of the triangles. -/
theorem regionOrientation_cone_ext (ω ω' : (triangleComplex cone).RegionOrientation)
    (h : ∀ v, (triangleComplex cone).IsOrderedFace v → ω.toFun v = ω'.toFun v) : ω = ω' := by
  refine RegionOrientation.ext (funext fun v => ?_)
  by_cases hv : (triangleComplex cone).IsOrderedFace v
  · exact h v hv
  · rw [ω.toFun_eq_zero v hv, ω'.toFun_eq_zero v hv]

/-- Non-example. The Möbius band is one region and it has no orientation. -/
theorem isEmpty_regionOrientation_mobius :
    IsEmpty (triangleComplex mobius).RegionOrientation := by
  refine ⟨fun ω => ?_⟩
  have hT : ∀ t ∈ mobius, t.card = 3 := by decide
  have hlist : ∀ a b c : Fin 5, ![point a, point b, point c] = point ∘ ![a, b, c] := fun a b c => by
    funext i; fin_cases i <;> rfl
  have step : ∀ i : Fin 5, ω.toFun ![point i, point (i + 1), point (i + 2)] =
      -ω.toFun ![point (i + 1), point (i + 2), point (i + 3)] := fun i => by
    rw [ω.opposite (point i) (point (i + 3)) _ _
      (fun h => by revert h; rw [point_eq_iff]; revert i; decide)
      (fun h => by rw [isSingularEdge_point_iff hT] at h; revert h; revert i; decide)
      (by rw [hlist, isOrderedFace_comp_iff]; revert i; decide)
      (by rw [hlist, isOrderedFace_comp_iff]; revert i; decide)]
    have := ω.toFun_comp_perm ![point (i + 1), point (i + 2), point (i + 3)]
      ((finRotate 3).symm)
    rw [show ![point (i + 1), point (i + 2), point (i + 3)] ∘ ⇑(finRotate 3).symm =
      ![point (i + 3), point (i + 1), point (i + 2)] by
        funext j; fin_cases j <;> rfl] at this
    rw [this, show ((Equiv.Perm.sign (finRotate 3).symm : ℤˣ) : ℤ) = 1 by decide, one_mul]
  have e0 := step 0
  have e1 := step 1
  have e2 := step 2
  have e3 := step 3
  have e4 := step 4
  have h := ω.toFun_eq_one_or ![point 0, point 1, point 2]
    (by rw [hlist, isOrderedFace_comp_iff]; decide)
  simp only [show (0 : Fin 5) + 1 = 1 by rfl, show (0 : Fin 5) + 2 = 2 by rfl,
    show (0 : Fin 5) + 3 = 3 by rfl, show (1 : Fin 5) + 1 = 2 by rfl,
    show (1 : Fin 5) + 2 = 3 by rfl, show (1 : Fin 5) + 3 = 4 by rfl,
    show (2 : Fin 5) + 1 = 3 by rfl, show (2 : Fin 5) + 2 = 4 by rfl,
    show (2 : Fin 5) + 3 = 0 by rfl, show (3 : Fin 5) + 1 = 4 by rfl,
    show (3 : Fin 5) + 2 = 0 by rfl, show (3 : Fin 5) + 3 = 1 by rfl,
    show (4 : Fin 5) + 1 = 0 by rfl, show (4 : Fin 5) + 2 = 1 by rfl,
    show (4 : Fin 5) + 3 = 2 by rfl] at e0 e1 e2 e3 e4
  omega

/-- The signs on the book that put each page `p` in increasing order, times `e p`. -/
def bookSigns (e : Fin 3 → Bool) (u : Fin 3 → Fin 6) : ℤ :=
  if Function.Injective u ∧ ∃ t ∈ book, ∀ a, u a ∈ t then
    (if u 0 < u 1 then 1 else -1) * (if u 1 < u 2 then 1 else -1) *
      (if u 0 < u 2 then 1 else -1) *
      (if e (if ∃ a, u a = 3 then 0 else if ∃ a, u a = 4 then 1 else 2) then 1 else -1)
  else 0

/-- Example. A page of two triangles is one region: it can be oriented either way, each page on
its own, and whatever the orientation the two triangles of the page agree. -/
theorem exists_regionOrientation_book (e : Fin 3 → Bool) :
    ∃ ω : (triangleComplex book).RegionOrientation, ∀ p : Fin 3,
      ω.toFun ![point 0, point 1, point (![3, 4, 5] p)] = if e p then 1 else -1 := by
  refine ⟨regionOrientation (by decide) (bookSigns e) ?_ ?_ ?_ ?_, fun p => ?_⟩
  · revert e; decide +kernel
  · revert e; decide +kernel
  · revert e; decide +kernel
  · revert e; decide +kernel
  · have : ![point 0, point 1, point (![3, 4, 5] p)] =
        (point : Fin 6 → Fin 6 →₀ ℝ) ∘ ![0, 1, ![3, 4, 5] p] := by
      funext i; fin_cases i <;> rfl
    change pushSigns (bookSigns e) _ = _
    rw [this, pushSigns_comp]
    clear this
    revert e p
    decide +kernel

/-- In every orientation of the book the two triangles of a page are oriented as one sheet. -/
theorem regionOrientation_book_page (ω : (triangleComplex book).RegionOrientation) (p : Fin 3) :
    ω.toFun ![point 1, point 2, point (![3, 4, 5] p)] =
      ω.toFun ![point 0, point 1, point (![3, 4, 5] p)] := by
  have hT : ∀ t ∈ book, t.card = 3 := by decide
  have hl : ∀ a b c : Fin 6, ![point a, point b, point c] =
      (point : Fin 6 → Fin 6 →₀ ℝ) ∘ ![a, b, c] := fun a b c => by
    funext i; fin_cases i <;> rfl
  have h := ω.opposite (point 0) (point 2) (point 1) (point (![3, 4, 5] p)) (by simp)
    (fun h => by rw [isSingularEdge_point_iff hT] at h; revert h; revert p; decide)
    (by rw [hl, isOrderedFace_comp_iff]; revert p; decide)
    (by rw [hl, isOrderedFace_comp_iff]; revert p; decide)
  have hsw : ![point 2, point 1, point (![3, 4, 5] p)] ∘ Equiv.swap (0 : Fin 3) 1 =
      ![point 1, point 2, (point (![3, 4, 5] p) : Fin 6 →₀ ℝ)] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [h, ← hsw, ω.toFun_comp_perm, Equiv.Perm.sign_swap (by decide)]
  simp

/-- Reversing all regions gives an orientation again. -/
theorem exists_regionOrientation_neg {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} (ω : K.RegionOrientation) :
    ∃ ω' : K.RegionOrientation, ∀ v, ω'.toFun v = -ω.toFun v :=
  ⟨{  toFun := fun v => -ω.toFun v
      toFun_eq_zero := fun v h => by simp [ω.toFun_eq_zero v h]
      toFun_eq_one_or := fun v h => by
        rcases ω.toFun_eq_one_or v h with h' | h' <;> simp [h']
      toFun_comp_perm := fun v π => by simp [ω.toFun_comp_perm v π]
      opposite := fun a b x y h₁ h₂ h₃ h₄ => by simp [ω.opposite a b x y h₁ h₂ h₃ h₄] },
    fun _ => rfl⟩

/-! ### Frames -/

/-- At the middle of the binding a corner keeps to one page. -/
theorem sameCorner_book {s t : Finset (Fin 6 →₀ ℝ)}
    (h : (triangleComplex book).SameCorner (point 1) s t) (p : Fin 6)
    (hp : p = 3 ∨ p = 4 ∨ p = 5) (hs : point p ∈ s) : point p ∈ t := by
  have hT : ∀ t ∈ book, t.card = 3 := by decide
  induction h with
  | refl => exact hs
  | tail _ hst ih =>
    obtain ⟨hs', ht', h3, h3', z, hz, hwz, hns⟩ := hst
    obtain ⟨u, hu, v, hv, a, c, ha, rfl, rfl, rfl, huv⟩ := exists_of_inter_eq hT hs' ht' h3 h3' hz
    rw [point_eq_iff] at ha
    subst ha
    rw [isSingularEdge_point_iff hT] at hns
    have hac : (1 : Fin 6) ≠ c := fun e => hwz (congrArg point e)
    simp only [Finset.mem_image, point_eq_iff, exists_eq_right] at ih ⊢
    have hc : c ∈ u ∩ v := by simp [huv]
    have hc' : 1 = c ∨ c = 3 ∨ c = 4 ∨ c = 5 := by
      exact (show ∀ c : Fin 6,
        ¬(1 ≠ c ∧ 3 ≤ (book.filter fun t => (1 : Fin 6) ∈ t ∧ c ∈ t).card) →
          1 = c ∨ c = 3 ∨ c = 4 ∨ c = 5 by decide +kernel) c hns
    have hone : ∀ u ∈ book, ∀ p c : Fin 6, p ∈ u → c ∈ u → (p = 3 ∨ p = 4 ∨ p = 5) →
        (c = 3 ∨ c = 4 ∨ c = 5) → p = c := by decide +kernel
    rw [hone u hu p c ih (Finset.mem_inter.1 hc).1 hp (hc'.resolve_left hac)]
    exact (Finset.mem_inter.1 hc).2

/-- The two germs at the middle of the binding are listed in opposite orders: in every frame the
page in place `j` at one is the page in place `2 - j` at the other. -/
theorem book_side_rev (F : (triangleComplex book).GermFrame) (j : Fin 3) :
    F.side (point 1) (point 0) j = F.side (point 1) (point 2) j.rev := by
  have hT : ∀ t ∈ book, t.card = 3 := by decide
  have hbr : (triangleComplex book).branches (point 1) = {point 0, point 2} := by
    rw [branches_point hT, show (Finset.univ.filter fun b : Fin 6 =>
      1 ≠ b ∧ 3 ≤ (book.filter fun t => 1 ∈ t ∧ b ∈ t).card) = {0, 2} by decide]
    simp [Set.pair_comm]
  have hne : (point 0 : Fin 6 →₀ ℝ) ≠ point 2 := by simp
  have hsing : ∀ b : Fin 6, b = 0 ∨ b = 2 →
      (triangleComplex book).IsSingularEdge (point 1) (point b) := fun b hb => by
    rw [isSingularEdge_point_iff hT]; revert b; decide
  have hpage : ∀ b : Fin 6, b = 0 ∨ b = 2 → ∀ i, ∃ p : Fin 6, (p = 3 ∨ p = 4 ∨ p = 5) ∧
      point p = F.side (point 1) (point b) i := fun b hb i => by
    obtain ⟨c, hc, h⟩ := (isOrderedFace_third_iff 1 b _).1
      (((F.side_spec _ _ (hsing b hb)).2 _).2 ⟨i, rfl⟩)
    have key : ∀ b c : Fin 6, b = 0 ∨ b = 2 →
        (Function.Injective ![1, b, c] ∧ ∃ t ∈ book, ∀ i, ![1, b, c] i ∈ t) →
          c = 3 ∨ c = 4 ∨ c = 5 := by decide +kernel
    exact ⟨c, key b c hb h, hc⟩
  obtain ⟨hrange, hpair⟩ := F.pair_spec (point 1) (by rw [hbr, Set.ncard_pair hne])
  rw [hbr] at hrange
  have hmem : ∀ i, F.pairNumbering (point 1) i = point 0 ∨ F.pairNumbering (point 1) i = point 2 :=
    fun i => by
      have : F.pairNumbering (point 1) i ∈ ({point 0, point 2} : Set (Fin 6 →₀ ℝ)) :=
        hrange.le (Set.mem_range_self i)
      simpa using this
  have hdiff : F.pairNumbering (point 1) 0 ≠ F.pairNumbering (point 1) 1 := fun e => hne (by
    have h0 : point 0 ∈ Set.range (F.pairNumbering (point 1)) := hrange ▸ Set.mem_insert _ _
    have h2 : point 2 ∈ Set.range (F.pairNumbering (point 1)) :=
      hrange ▸ Set.mem_insert_of_mem _ rfl
    obtain ⟨i, hi⟩ := h0
    obtain ⟨k, hk⟩ := h2
    rw [← hi, ← hk]
    fin_cases i <;> fin_cases k <;> simp [e])
  have key : ∀ b c : Fin 6, b = 0 ∨ b = 2 → c = 0 ∨ c = 2 → ∀ i k,
      (triangleComplex book).SameCorner (point 1) {point 1, point b, F.side (point 1) (point b) i}
        {point 1, point c, F.side (point 1) (point c) k} →
      F.side (point 1) (point b) i = F.side (point 1) (point c) k := by
    intro b c hb hc i k hcorner
    obtain ⟨p, hp, hpb⟩ := hpage b hb i
    obtain ⟨p', hp', hpc⟩ := hpage c hc k
    have := sameCorner_book hcorner p hp (by simp [hpb])
    rw [← hpc] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, point_eq_iff] at this
    rw [← hpb, ← hpc, point_eq_iff]
    rcases hc with rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> simp_all
  rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hdiff
  · have := hpair j
    rw [h0, h1] at this
    exact key 0 2 (Or.inl rfl) (Or.inr rfl) _ _ this
  · have := hpair j.rev
    rw [h0, h1, Fin.rev_rev] at this
    exact (key 2 0 (Or.inr rfl) (Or.inl rfl) _ _ this).symm
  · exact absurd (h0.trans h1.symm) hdiff

/-- At a true vertex every leg of every germ leads to the node that the planar graph puts
there. -/
theorem cone_side_numbering (F : (triangleComplex cone).GermFrame) (p : Fin 4) (i : Fin 3) :
    F.side (point 4) (F.quadNumbering (point 4) p) i =
      F.quadNumbering (point 4) (planarTarget p i) := by
  classical
  have hT : ∀ t ∈ cone, t.card = 3 := by decide
  have hcard : ((triangleComplex cone).branches (point 4)).ncard = 4 := by
    rw [ncard_branches_point hT]; decide
  obtain ⟨hrange, hquad⟩ := F.quad_spec (point 4) hcard
  set n := F.quadNumbering (point 4)
  have hninj : Function.Injective n := by
    have h : (Finset.univ.image n).card = Fintype.card (Fin 4) := by
      rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ, hrange, hcard,
        Fintype.card_fin]
    exact fun a b e => Finset.card_image_iff.1 h (Finset.mem_univ a) (Finset.mem_univ b) e
  have hcorner : ∀ {s t}, (triangleComplex cone).SameCorner (point 4) s t → s = t := by
    intro s t h
    induction h with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨hs', ht', h3, h3', z, hz, hwz, hns⟩ := hst
      obtain ⟨u, hu, v, hv, a, c, ha, rfl, rfl, rfl, huv⟩ :=
        exists_of_inter_eq hT hs' ht' h3 h3' hz
      rw [point_eq_iff] at ha
      subst ha
      rw [isSingularEdge_point_iff hT] at hns
      exact absurd (fun e => hwz (congrArg point e)) fun hac =>
        (show ∀ u ∈ cone, ∀ v ∈ cone, ∀ c : Fin 5, u ∩ v = {4, c} → 4 ≠ c →
          ¬(4 ≠ c ∧ 3 ≤ (cone.filter fun t => (4 : Fin 5) ∈ t ∧ c ∈ t).card) → False by decide)
          u hu v hv c huv hac hns
  have hleg : ∀ p q : Fin 4, p ≠ q → ∀ i j, planarTarget p i = q → planarTarget q j = p →
      F.side (point 4) (n p) i = n q := by
    intro p q hpq i j hi hj
    have he := hcorner (hquad p q i j hi hj)
    have hmem : n q ∈ ({point 4, n p, F.side (point 4) (n p) i} : Finset (Fin 5 →₀ ℝ)) := by
      rw [he]; simp
    have hq4 : n q ≠ point 4 := fun e => by
      have : n q ∈ (triangleComplex cone).branches (point 4) := hrange ▸ Set.mem_range_self q
      exact this.1 e.symm
    simp only [Finset.mem_insert, Finset.mem_singleton, hq4, false_or] at hmem
    exact (hmem.resolve_left fun e => hpq (hninj e).symm).symm
  obtain ⟨hpq, j, hj⟩ := (show ∀ (p : Fin 4) (i : Fin 3),
    p ≠ planarTarget p i ∧ ∃ j, planarTarget (planarTarget p i) j = p by decide) p i
  exact hleg p _ hpq i j rfl hj

/-- The listings at a true vertex are a rotation of the complete graph on the four nodes: each
node lists the three others, each once. -/
theorem planarTarget_complete :
    ∀ p q : Fin 4, p ≠ q ↔ ∃! i : Fin 3, planarTarget p i = q := by
  simp only [ExistsUnique]
  decide

/-- The listings are those of the plane: walking from a node along a leg and turning to the leg
listed next where it arrives returns after three legs, so the graph has four triangular faces,
as many as Euler's formula asks on the sphere. -/
theorem planarTarget_faces :
    ∀ (a b c d : Fin 4) (i j l m : Fin 3), planarTarget a i = b → planarTarget b j = a →
      planarTarget b (j + 1) = c → planarTarget c l = b → planarTarget c (l + 1) = d →
        planarTarget d m = c → d = a ∧ planarTarget d (m + 1) = b := by
  intro a b c d i j l m h₁ h₂ h₃ h₄ h₅ h₆
  have key : ∀ (a : Fin 4) (i j l m : Fin 3), planarTarget (planarTarget a i) j = a →
      planarTarget (planarTarget (planarTarget a i) (j + 1)) l = planarTarget a i →
      planarTarget (planarTarget (planarTarget (planarTarget a i) (j + 1)) (l + 1)) m =
        planarTarget (planarTarget a i) (j + 1) →
      planarTarget (planarTarget (planarTarget a i) (j + 1)) (l + 1) = a ∧
        planarTarget (planarTarget (planarTarget (planarTarget a i) (j + 1)) (l + 1)) (m + 1) =
          planarTarget a i := by
    decide +kernel
  subst h₁; subst h₃; subst h₅
  exact key a i j l m h₂ h₄ h₆

/-- In every frame the orders of the germs at a true vertex are those of a plane graph: going out
along a leg, and on along the leg listed next where it arrives, closes up after three legs at each
of the four germs. -/
theorem cone_side_faces (F : (triangleComplex cone).GermFrame) {x₀ x₁ x₂ x₃ : Fin 5 →₀ ℝ}
    (hx : x₀ ∈ (triangleComplex cone).branches (point 4)) {i j k : Fin 3}
    (h₁ : F.side (point 4) x₀ i = x₁) (h₂ : F.side (point 4) x₁ j = x₀)
    (h₃ : F.side (point 4) x₁ (j + 1) = x₂) (h₄ : F.side (point 4) x₂ k = x₁)
    (h₅ : F.side (point 4) x₂ (k + 1) = x₃) : x₃ = x₀ := by
  classical
  have hcard : ((triangleComplex cone).branches (point 4)).ncard = 4 := by
    rw [ncard_branches_point (by decide)]; decide
  have hrange := (F.quad_spec (point 4) hcard).1
  have hn : Function.Injective (F.quadNumbering (point 4)) := by
    have h : (Finset.univ.image (F.quadNumbering (point 4))).card = Fintype.card (Fin 4) := by
      rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ, hrange, hcard,
        Fintype.card_fin]
    exact fun a b e => Finset.card_image_iff.1 h (Finset.mem_univ a) (Finset.mem_univ b) e
  obtain ⟨p, rfl⟩ := (hrange ▸ hx : x₀ ∈ Set.range (F.quadNumbering (point 4)))
  rw [cone_side_numbering] at h₁
  subst h₁
  rw [cone_side_numbering] at h₂ h₃
  subst h₃
  rw [cone_side_numbering] at h₄ h₅
  subst h₅
  obtain ⟨m, hm⟩ := (show ∀ (c : Fin 4) (l : Fin 3), ∃ m, planarTarget (planarTarget c l) m = c by
    decide) (planarTarget (planarTarget p i) (j + 1)) (k + 1)
  rw [(planarTarget_faces p _ _ _ i j k m rfl (hn h₂) rfl (hn h₄) rfl hm).1]

/-! ### Frames and the legs of the germs -/

section Legs

variable {E κ : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}

/-- However the regions are oriented and coloured, the two germs at a singular vertex of valence two
carry opposite legs in opposite orders, as `TensorCat.multiplicityPairing` takes them.  A leg is the
colour of the region on its side and the direction in which that region runs. -/
theorem exists_legs_pairNumbering (F : K.GermFrame) (ω : K.RegionOrientation) (c : Finset E → κ)
    (hc : ∀ w s t, K.SameCorner w s t → c s = c t) {w : E} (hw : (K.branches w).ncard = 2) :
    ∃ x y z : κ × Bool, ∀ (p : Fin 2) (i : Fin 3),
      (c {w, F.pairNumbering w p, F.side w (F.pairNumbering w p) i},
        decide (ω.toFun ![w, F.pairNumbering w p, F.side w (F.pairNumbering w p) i] = 1)) =
      ![![x, y, z], ![negLeg z, negLeg y, negLeg x]] p i := by
  set leg : Fin 2 → Fin 3 → κ × Bool := fun p i =>
    (c {w, F.pairNumbering w p, F.side w (F.pairNumbering w p) i},
      decide (ω.toFun ![w, F.pairNumbering w p, F.side w (F.pairNumbering w p) i] = 1)) with hleg
  have key : ∀ j : Fin 3, leg 1 j.rev = negLeg (leg 0 j) := fun j => by
    have hs := toFun_pairNumbering ω F hw j
    have h₀ := isOrderedFace_side F ((F.pair_spec w hw).1.subset ⟨0, rfl⟩) j
    rcases ω.toFun_eq_one_or _ h₀ with h' | h' <;>
      simp [hleg, negLeg, hs, h', hc w _ _ ((F.pair_spec w hw).2 j)]
  refine ⟨leg 0 0, leg 0 1, leg 0 2, fun p i => ?_⟩
  change leg p i = _
  fin_cases p <;> fin_cases i
  exacts [rfl, rfl, rfl, key 2, key 1, key 0]

/-- However the regions are oriented and coloured, the four germs at a true vertex carry the legs
of the four arguments of the 6j-symbol `TensorCat.normalisedSixJ`, in its order. -/
theorem exists_legs_quadNumbering (F : K.GermFrame) (ω : K.RegionOrientation) (c : Finset E → κ)
    (hc : ∀ w s t, K.SameCorner w s t → c s = c t) {w : E} (hw : (K.branches w).ncard = 4) :
    ∃ x y z u v t : κ × Bool, ∀ (p : Fin 4) (i : Fin 3),
      (c {w, F.quadNumbering w p, F.side w (F.quadNumbering w p) i},
        decide (ω.toFun ![w, F.quadNumbering w p, F.side w (F.quadNumbering w p) i] = 1)) =
      ![![x, y, z], ![negLeg z, u, v], ![negLeg v, t, negLeg x],
        ![negLeg t, negLeg u, negLeg y]] p i := by
  set leg : Fin 4 → Fin 3 → κ × Bool := fun p i =>
    (c {w, F.quadNumbering w p, F.side w (F.quadNumbering w p) i},
      decide (ω.toFun ![w, F.quadNumbering w p, F.side w (F.quadNumbering w p) i] = 1)) with hleg
  have key : ∀ (p q : Fin 4) (i j : Fin 3), planarTarget p i = q → planarTarget q j = p →
      leg q j = negLeg (leg p i) := fun p q i j hp hq => by
    have hs := toFun_quadNumbering ω F hw hp hq
    have h₀ := isOrderedFace_side F ((F.quad_spec w hw).1.subset ⟨p, rfl⟩) i
    rcases ω.toFun_eq_one_or _ h₀ with h' | h' <;>
      simp [hleg, negLeg, hs, h', hc w _ _ ((F.quad_spec w hw).2 p q i j hp hq)]
  refine ⟨leg 0 0, leg 0 1, leg 0 2, leg 1 1, leg 1 2, leg 2 1, fun p i => ?_⟩
  change leg p i = _
  fin_cases p <;> fin_cases i
  exacts [rfl, rfl, rfl, key 0 1 2 0 rfl rfl, rfl, rfl, key 1 2 2 0 rfl rfl, rfl,
    key 0 2 0 2 rfl rfl, key 2 3 1 0 rfl rfl, key 1 3 1 1 rfl rfl, key 0 3 1 2 rfl rfl]

end Legs

/-- A frame from listings by index. -/
def germFrame [Fintype ι] [Nonempty ι] (hT : ∀ t ∈ T, t.card = 3) (S : ι → ι → Fin 3 → ι)
    (first : ι → ι → Prop) (P : ι → Fin 2 → ι) (Q : ι → Fin 4 → ι)
    (hS : ∀ a b, a ≠ b → 3 ≤ (T.filter fun t => a ∈ t ∧ b ∈ t).card →
      Function.Injective (S a b) ∧ ∀ c, (Function.Injective ![a, b, c] ∧
        ∃ t ∈ T, ∀ i, ![a, b, c] i ∈ t) ↔ ∃ i, S a b i = c)
    (hfirst : ∀ a b, a ≠ b → (first a b ↔ ¬first b a))
    (hP : ∀ a, (Finset.univ.filter fun b =>
        a ≠ b ∧ 3 ≤ (T.filter fun t => a ∈ t ∧ b ∈ t).card).card = 2 →
      Finset.univ.image (P a) =
          (Finset.univ.filter fun b => a ≠ b ∧ 3 ≤ (T.filter fun t => a ∈ t ∧ b ∈ t).card) ∧
        ∀ j : Fin 3, S a (P a 0) j = S a (P a 1) j.rev ∧
          P a 0 ≠ P a 1 ∧ P a 0 ≠ a ∧ P a 0 ≠ S a (P a 0) j ∧
          ({a, P a 0, S a (P a 0) j} : Finset ι) ∈ T ∧
          ({a, P a 1, S a (P a 0) j} : Finset ι) ∈ T ∧ a ≠ S a (P a 0) j ∧
          (T.filter fun t => a ∈ t ∧ S a (P a 0) j ∈ t).card < 3)
    (hQ : ∀ a, (Finset.univ.filter fun b =>
        a ≠ b ∧ 3 ≤ (T.filter fun t => a ∈ t ∧ b ∈ t).card).card = 4 →
      Finset.univ.image (Q a) =
          (Finset.univ.filter fun b => a ≠ b ∧ 3 ≤ (T.filter fun t => a ∈ t ∧ b ∈ t).card) ∧
        ∀ p i, S a (Q a p) i = Q a (planarTarget p i)) :
    (triangleComplex T).GermFrame where
  side w x i := point (S (index w) (index x) i)
  isFirst w x := first (index w) (index x)
  pairNumbering w i := point (P (index w) i)
  quadNumbering w p := point (Q (index w) p)
  side_spec w x h := by
    obtain ⟨a, b, rfl, rfl⟩ := exists_point_of_three_le_encard h.2
    obtain ⟨hne, hcard⟩ := (isSingularEdge_point_iff hT a b).1 h
    obtain ⟨hinj, hiff⟩ := hS a b hne hcard
    simp only [index_point]
    refine ⟨point_injective.comp hinj, fun y => ?_⟩
    rw [isOrderedFace_third_iff]
    constructor
    · rintro ⟨c, rfl, hc⟩
      obtain ⟨i, rfl⟩ := (hiff c).1 hc
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨S a b i, rfl, (hiff _).2 ⟨i, rfl⟩⟩
  isFirst_spec w x h := by
    obtain ⟨a, b, rfl, rfl⟩ := exists_point_of_three_le_encard h.2
    simp only [index_point]
    exact hfirst a b ((isSingularEdge_point_iff hT a b).1 h).1
  pair_spec w h := by
    obtain ⟨a, rfl⟩ := exists_point_of_ncard_branches h
    rw [ncard_branches_point hT] at h
    obtain ⟨him, hj⟩ := hP a h
    refine ⟨?_, fun j => ?_⟩
    · rw [branches_point hT, ← him]
      ext y
      simp
    · obtain ⟨hrev, hne, -, hne', h0, h1, hw, hcard⟩ := hj j
      simp only [index_point]
      rw [← hrev]
      refine Relation.ReflTransGen.single ?_
      have hface : ∀ b, ({a, b, S a (P a 0) j} : Finset ι) ∈ T →
          ({point a, point b, point (S a (P a 0) j)} : Finset (ι →₀ ℝ)) ∈
              (triangleComplex T).faces ∧
            ({point a, point b, point (S a (P a 0) j)} : Finset (ι →₀ ℝ)).card = 3 := by
        intro b hb
        refine (mem_triangles_iff hT).2 ⟨_, hb, ?_⟩
        simp only [Finset.image_insert, Finset.image_singleton]
      refine ⟨(hface _ h0).1, (hface _ h1).1, (hface _ h0).2, (hface _ h1).2,
        point (S a (P a 0) j), inter_eq_of_triangles hne ?_ hne', by simpa using hw, ?_⟩
      · exact (hj j).2.2.1
      · rw [isSingularEdge_point_iff hT]
        omega
  quad_spec w h := by
    obtain ⟨a, rfl⟩ := exists_point_of_ncard_branches h
    rw [ncard_branches_point hT] at h
    obtain ⟨him, hj⟩ := hQ a h
    refine ⟨?_, fun p q i j hi hq => ?_⟩
    · rw [branches_point hT, ← him]
      ext y
      simp
    · simp only [index_point]
      rw [hj p i, hi, hj q j, hq, Finset.pair_comm (point (Q a p))]
      exact Relation.ReflTransGen.refl

/-- The pages at a binding edge of the book, reversed at the far edge. -/
def bookListing (a b : Fin 6) : Fin 3 → Fin 6 :=
  if a = 2 ∨ b = 2 then ![5, 4, 3] else ![3, 4, 5]

/-- Example. The book has a frame. -/
theorem nonempty_germFrame_book : Nonempty (triangleComplex book).GermFrame :=
  ⟨germFrame (by decide) bookListing (· < ·) (fun _ => ![0, 2]) (fun _ => ![0, 0, 0, 0])
    (by decide) (fun a b h => by rw [not_lt]; exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' h⟩)
    (by decide) (by decide)⟩

/-- The corners at a true vertex, read as at the nodes of the planar tetrahedral graph. -/
def coneListing (a b : Fin 5) : Fin 3 → Fin 5 :=
  ![![2, 3, 1], ![0, 3, 2], ![1, 3, 0], ![2, 1, 0], ![0, 0, 0]] (if a = 4 then b else a)

/-- Example. The cone over the edges of a tetrahedron has a frame. -/
theorem nonempty_germFrame_cone : Nonempty (triangleComplex cone).GermFrame :=
  ⟨germFrame (by decide) coneListing (· < ·) (fun _ => ![0, 0]) (fun _ => ![0, 1, 2, 3])
    (by decide) (fun a b h => by rw [not_lt]; exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' h⟩)
    (by decide) (by decide)⟩

/-- The corners at a true vertex whose germ of node `p` leads to the vertex `σ p`. -/
def numberedListing (σ : Equiv.Perm (Fin 4)) (a b : Fin 5) : Fin 3 → Fin 5 :=
  if a = 4 then
    if h : (b : ℕ) < 4 then fun i => (σ (planarTarget (σ.symm ⟨b, h⟩) i)).castSucc else fun _ => 0
  else coneListing a b

/-- Three pages on a path of two binding edges, the first page cut into three triangles at the
middle of the binding, by the edges to `3` and to `6`. -/
def fanBook : Finset (Finset (Fin 7)) :=
  {{0, 1, 3}, {1, 3, 6}, {1, 6, 2}, {0, 1, 4}, {1, 2, 4}, {0, 1, 5}, {1, 2, 5}}

/-- Two listed triangles across an edge at `a` that is not singular lie in one corner. -/
theorem sameCorner_step (hT : ∀ t ∈ T, t.card = 3) {a z : ι} {u v : Finset ι} (hu : u ∈ T)
    (hv : v ∈ T) (h : u ∩ v = {a, z}) (haz : a ≠ z)
    (hz : (T.filter fun t => a ∈ t ∧ z ∈ t).card < 3) :
    (triangleComplex T).SameCorner (point a) (u.image point) (v.image point) := by
  obtain ⟨hu₁, hu₂⟩ := (mem_triangles_iff hT).2 ⟨u, hu, rfl⟩
  obtain ⟨hv₁, hv₂⟩ := (mem_triangles_iff hT).2 ⟨v, hv, rfl⟩
  refine Relation.ReflTransGen.single ⟨hu₁, hv₁, hu₂, hv₂, point z, ?_, by simpa using haz, ?_⟩
  · rw [← Finset.image_inter _ _ point_injective, h, Finset.image_insert, Finset.image_singleton]
  · rw [isSingularEdge_point_iff hT]
    omega

/-- The pages at a binding edge of the fanned book. -/
def fanListing (a b : Fin 7) : Fin 3 → Fin 7 :=
  if a = 2 ∨ b = 2 then ![5, 4, 6] else ![3, 4, 5]

/-- Example. A corner may have several triangles: a frame of the fanned book has the triangle at
`3` in place `0` at one germ and that at `6`, two steps away, in place `2` at the other. -/
theorem exists_germFrame_fanBook :
    ∃ F : (triangleComplex fanBook).GermFrame,
      F.side (point 1) (point 0) 0 = point 3 ∧ F.side (point 1) (point 2) 2 = point 6 := by
  have hT : ∀ t ∈ fanBook, t.card = 3 := by decide +kernel
  refine ⟨{
    side := fun w x i => point (fanListing (index w) (index x) i)
    isFirst := fun w x => index w < index x
    pairNumbering := fun _ i => point (![0, 2] i)
    quadNumbering := fun w _ => w
    side_spec := fun w x h => ?_
    isFirst_spec := fun w x h => ?_
    pair_spec := fun w h => ?_
    quad_spec := fun w h => ?_ }, by simp [fanListing], by simp [fanListing]⟩
  · obtain ⟨a, b, rfl, rfl⟩ := exists_point_of_three_le_encard h.2
    have hab := (isSingularEdge_point_iff hT a b).1 h
    have key : ∀ a b : Fin 7, (a ≠ b ∧ 3 ≤ (fanBook.filter fun t => a ∈ t ∧ b ∈ t).card) →
        Function.Injective (fanListing a b) ∧ ∀ c, (Function.Injective ![a, b, c] ∧
          ∃ t ∈ fanBook, ∀ i, ![a, b, c] i ∈ t) ↔ ∃ i, fanListing a b i = c := by decide +kernel
    obtain ⟨hinj, hiff⟩ := key a b hab
    simp only [index_point]
    refine ⟨point_injective.comp hinj, fun y => ?_⟩
    rw [isOrderedFace_third_iff]
    constructor
    · rintro ⟨c, rfl, hc⟩
      obtain ⟨i, rfl⟩ := (hiff c).1 hc
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl, (hiff _).2 ⟨i, rfl⟩⟩
  · obtain ⟨a, b, rfl, rfl⟩ := exists_point_of_three_le_encard h.2
    simp only [index_point, not_lt]
    exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' ((isSingularEdge_point_iff hT a b).1 h).1⟩
  · obtain ⟨a, rfl⟩ := exists_point_of_ncard_branches h
    rw [ncard_branches_point hT] at h
    obtain rfl : a = 1 := (show ∀ a : Fin 7, (Finset.univ.filter fun b => a ≠ b ∧
      3 ≤ (fanBook.filter fun t => a ∈ t ∧ b ∈ t).card).card = 2 → a = 1 by decide +kernel) a h
    refine ⟨?_, fun j => ?_⟩
    · rw [branches_point hT, show (Finset.univ.filter fun b : Fin 7 =>
        1 ≠ b ∧ 3 ≤ (fanBook.filter fun t => 1 ∈ t ∧ b ∈ t).card) = {0, 2} by decide]
      ext y
      simp [eq_comm]
    have himage : ∀ a b c : Fin 7, ({point a, point b, point c} : Finset (Fin 7 →₀ ℝ)) =
        ({a, b, c} : Finset (Fin 7)).image point := fun a b c => by simp
    simp only [index_point, himage]
    fin_cases j
    · exact (sameCorner_step hT (z := 3) (v := {1, 3, 6}) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans
        (sameCorner_step hT (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact sameCorner_step hT (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact sameCorner_step hT (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
  · obtain ⟨a, rfl⟩ := exists_point_of_ncard_branches h
    rw [ncard_branches_point hT] at h
    exact absurd h ((show ∀ a : Fin 7, (Finset.univ.filter fun b => a ≠ b ∧
      3 ≤ (fanBook.filter fun t => a ∈ t ∧ b ∈ t).card).card ≠ 4 by decide +kernel) a)

/-- Of the four germs at a true vertex any one may be any node: every numbering is that of a
frame, so the planar table is no condition on the numbering. -/
theorem exists_germFrame_cone_numbering (σ : Equiv.Perm (Fin 4)) :
    ∃ F : (triangleComplex cone).GermFrame,
      ∀ p, F.quadNumbering (point 4) p = point (σ p).castSucc := by
  have hinj : ∀ a b : Fin 5, a ≠ b → 3 ≤ (cone.filter fun t => a ∈ t ∧ b ∈ t).card →
      Function.Injective (numberedListing σ a b) := by
    revert σ
    decide +kernel
  have himage : ∀ a b : Fin 5, a ≠ b → 3 ≤ (cone.filter fun t => a ∈ t ∧ b ∈ t).card →
      ∀ c, (Function.Injective ![a, b, c] ∧ ∃ t ∈ cone, ∀ i, ![a, b, c] i ∈ t) ↔
        ∃ i, numberedListing σ a b i = c := by
    clear hinj
    revert σ
    decide +kernel
  refine ⟨germFrame (by decide) (numberedListing σ) (· < ·) (fun _ => ![0, 0])
    (fun _ p => (σ p).castSucc)
    (fun a b h h' => ⟨hinj a b h h', himage a b h h'⟩)
    (fun a b h => by rw [not_lt]; exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' h⟩)
    ?_ ?_, fun p => by simp [germFrame]⟩
  · clear hinj himage
    revert σ
    decide +kernel
  · clear hinj himage
    revert σ
    decide +kernel

/-- A frame lists exactly three triangles at a singular edge, and the same three at both of its
ends: it exists only where the singular points are triple. -/
theorem triangles_at_singular_edge {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} (F : K.GermFrame) {w x : E} (h : K.IsSingularEdge w x) :
    {t | t ∈ K.faces ∧ t.card = 3 ∧ w ∈ t ∧ x ∈ t}.encard = 3 ∧
      Set.range (F.side w x) = Set.range (F.side x w) := by
  have hperm : ∀ a b y : E, K.IsOrderedFace ![a, b, y] → K.IsOrderedFace ![b, a, y] :=
    fun a b y hv => by
      have hsw : ![b, a, y] = ![a, b, y] ∘ Equiv.swap (0 : Fin 3) 1 := by
        funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
      refine ⟨hsw ▸ hv.1.comp (Equiv.injective _), ?_⟩
      rw [hsw, ← Finset.image_image, Finset.image_univ_equiv]
      exact hv.2
  obtain ⟨hinj, hiff⟩ := F.side_spec w x h
  have hswap : K.IsSingularEdge x w :=
    ⟨h.1.symm, by simpa only [and_comm (a := x ∈ _)] using h.2⟩
  refine ⟨?_, Set.ext fun y => ?_⟩
  · have himg : ∀ y, Finset.univ.image ![w, x, y] = ({w, x, y} : Finset E) := fun y => by
      ext u; simp [Fin.exists_fin_succ, eq_comm]
    have hset : {t | t ∈ K.faces ∧ t.card = 3 ∧ w ∈ t ∧ x ∈ t} =
        Set.range fun i => ({w, x, F.side w x i} : Finset E) := by
      ext t
      constructor
      · rintro ⟨ht, hc, hwt, hxt⟩
        obtain ⟨y, hy⟩ : (t \ {w, x}).Nonempty := by
          rw [Finset.sdiff_nonempty]
          intro hsub
          have := Finset.card_le_card hsub
          rw [hc, Finset.card_pair h.1] at this
          omega
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        obtain ⟨hyt, hyw, hyx⟩ := hy
        have hcard : ({w, x, y} : Finset E).card = 3 :=
          Finset.card_eq_three.2 ⟨w, x, y, h.1, Ne.symm hyw, Ne.symm hyx, rfl⟩
        have ht' : ({w, x, y} : Finset E) = t :=
          Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hwt, hxt, hyt])
            (by rw [hc, hcard])
        obtain ⟨i, hi⟩ := (hiff y).1 ⟨fun i j e => by
          fin_cases i <;> fin_cases j <;> simp_all [eq_comm], (himg y).symm ▸ ht'.symm ▸ ht⟩
        exact ⟨i, by simp only [hi, ht']⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨hv, hf⟩ := (hiff _).2 ⟨i, rfl⟩
        rw [himg] at hf
        refine ⟨hf, ?_, by simp, by simp⟩
        simp only [← himg, Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
    have hti : Function.Injective fun i => ({w, x, F.side w x i} : Finset E) := fun i j e => by
      obtain ⟨hv, -⟩ := (hiff _).2 ⟨i, rfl⟩
      have e' : ({w, x, F.side w x i} : Finset E) = {w, x, F.side w x j} := e
      have hm : F.side w x i ∈ ({w, x, F.side w x j} : Finset E) := by rw [← e']; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact absurd (@hv 2 0 (by simpa using hm)) (by decide)
      · exact absurd (@hv 2 1 (by simpa using hm)) (by decide)
      · exact hinj hm
    rw [hset, ← Set.image_univ, hti.encard_image]
    simp
  · rw [← hiff, ← (F.side_spec x w hswap).2]
    exact ⟨hperm w x y, hperm x w y⟩

/-- Exactly one of the two ends of a singular edge is first: the first ends are an orientation of
each edge, one end for each. -/
theorem existsUnique_first_end {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} (F : K.GermFrame) {w x : E} (h : K.IsSingularEdge w x) :
    ∃! e : E × E, (e = (w, x) ∨ e = (x, w)) ∧ F.isFirst e.1 e.2 := by
  have hs := F.isFirst_spec w x h
  by_cases hw : F.isFirst w x
  · refine ⟨(w, x), ⟨Or.inl rfl, hw⟩, ?_⟩
    rintro e ⟨rfl | rfl, he⟩
    · rfl
    · exact absurd he (hs.1 hw)
  · refine ⟨(x, w), ⟨Or.inr rfl, by_contra fun h' => hw (hs.2 h')⟩, ?_⟩
    rintro e ⟨rfl | rfl, he⟩
    · exact absurd he hw
    · rfl

/-- Of the two ends of a binding edge exactly one is first. -/
theorem book_first_end (F : (triangleComplex book).GermFrame) :
    (F.isFirst (point 1) (point 0) ∨ F.isFirst (point 0) (point 1)) ∧
      ¬(F.isFirst (point 1) (point 0) ∧ F.isFirst (point 0) (point 1)) := by
  have h := F.isFirst_spec (point 1) (point 0) ((isSingularEdge_point_iff (by decide) 1 0).2 (by decide))
  tauto

/-- Non-example. Four pages on one edge have no frame, as three places do not list them. -/
theorem isEmpty_germFrame_fourPages : IsEmpty (triangleComplex fourPages).GermFrame := by
  refine ⟨fun F => ?_⟩
  have hT : ∀ t ∈ fourPages, t.card = 3 := by decide
  have hs : (triangleComplex fourPages).IsSingularEdge (point 0) (point 1) :=
    (isSingularEdge_point_iff hT _ _).2 (by decide)
  have h : ∀ c : Fin 6, 2 ≤ c → point c ∈ Set.range (F.side (point 0) (point 1)) := fun c hc =>
    ((F.side_spec _ _ hs).2 _).1
      ((isOrderedFace_third_iff 0 1 _).2 ⟨c, rfl, by revert c; decide⟩)
  choose g hg using fun c : Fin 4 => h c.succ.succ (by simp [Fin.le_def])
  have hinj : Function.Injective g := fun c d e => by
    have := point_injective ((hg c).symm.trans ((congrArg _ e).trans (hg d)))
    simpa using this
  simpa using Fintype.card_le_of_injective g hinj

end Geometry.SimplicialComplex.GermFrameSanity

end
