import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.StateSum.Incidence
import Canon.Other.Proofs.Manifold.Triangulation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Piecewise

/-!
# Weights placed on the vertices of a tetrahedron

A flag of an oriented singular 3-manifold is a tetrahedron with an order of its four vertices.
Every point of the realisation whose greatest sum of two weights is less than one has weights
which decrease along some flag, and these four numbers do not depend on the flag. So a rule that
changes the sorted weights, keeping equal ones equal and zero ones zero, is a map of the
realisation, continuous where the rule is.

## Main definitions

* `place F f`: the weights `f` placed on the vertices of the flag `F`;
* `IsSorted F x`: the weights of `x` decrease along `F`, and `x` has no others;
* `transfer g`: the map changing the sorted weights by the rule `g`;
* `pairMax x`: the greatest sum of two weights.
-/

noncomputable section

open Set Function Filter

namespace Canon.Kuperberg.TriangulationDiagram

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- A tetrahedron with an order of its vertices. -/
abbrev Flag (T : OrientedSingularManifold V) : Type := T.Simplex 3 × Equiv.Perm (Fin 4)

/-- The vertex of a flag with the given rank. -/
def vertexAt (F : Flag T) (k : Fin 4) : V := F.1.1 (F.2 k)

theorem vertexAt_injective (F : Flag T) : Injective (vertexAt F) :=
  F.1.injective.comp F.2.injective

theorem exists_vertexAt_eq {F : Flag T} {w : V} (hw : w ∈ F.1.vertices) :
    ∃ k, vertexAt F k = w := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
  exact ⟨F.2.symm i, by simp [vertexAt]⟩

/-- The weights `f` placed on the vertices of a flag. -/
def place (F : Flag T) (f : Fin 4 → ℝ) : V → ℝ :=
  fun w => ∑ k, if vertexAt F k = w then f k else 0

@[simp]
theorem place_vertexAt (F : Flag T) (f : Fin 4 → ℝ) (k : Fin 4) :
    place F f (vertexAt F k) = f k := by
  rw [place, Finset.sum_eq_single k (fun j _ hj => if_neg fun h => hj (vertexAt_injective F h))
    (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]

theorem place_apply_of_ne {F : Flag T} {f : Fin 4 → ℝ} {w : V} (hw : ∀ k, vertexAt F k ≠ w) :
    place F f w = 0 :=
  Finset.sum_eq_zero fun k _ => if_neg (hw k)

theorem place_apply_cases (F : Flag T) (f : Fin 4 → ℝ) (w : V) :
    (∃ k, vertexAt F k = w ∧ place F f w = f k) ∨
      (∀ k, vertexAt F k ≠ w) ∧ place F f w = 0 := by
  by_cases h : ∃ k, vertexAt F k = w
  · obtain ⟨k, rfl⟩ := h
    exact .inl ⟨k, rfl, place_vertexAt F f k⟩
  · rw [not_exists] at h
    exact .inr ⟨h, place_apply_of_ne h⟩

theorem continuous_place (F : Flag T) : Continuous (place F) :=
  continuous_pi fun w => continuous_finsetSum _ fun k _ => by
    by_cases h : vertexAt F k = w
    · simp only [h, if_true]; exact continuous_apply k
    · simp only [h, if_false]; exact continuous_const

theorem sum_place (F : Flag T) (f : Fin 4 → ℝ) : ∑ w, place F f w = ∑ k, f k := by
  simp only [place]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by simp

/-- Placed weights that are not negative and add up to one give a point of the realisation. -/
theorem place_mem {F : Flag T} {f : Fin 4 → ℝ} (h0 : ∀ k, 0 ≤ f k) (h1 : ∑ k, f k = 1) :
    place F f ∈ geometricRealization T.toAbstractSimplicialComplex := by
  refine mem_iUnion₂.2 ⟨F.1.vertices, F.1.2.2, ⟨fun w => Finset.sum_nonneg fun k _ => ?_,
    (sum_place F f).trans h1⟩, fun w hw => place_apply_of_ne fun k hk => hw (hk ▸
      Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  split_ifs
  exacts [h0 k, le_rfl]

/-- Equal weights of `f` are equal in `g`, and vanishing ones vanish. -/
def Degenerates (f g : Fin 4 → ℝ) : Prop :=
  (∀ j k, f j = f k → g j = g k) ∧ ∀ j, f j = 0 → g j = 0

theorem Degenerates.refl (f : Fin 4 → ℝ) : Degenerates f f := ⟨fun _ _ => id, fun _ => id⟩

theorem Degenerates.trans {f g e : Fin 4 → ℝ} (h : Degenerates f g) (h' : Degenerates g e) :
    Degenerates f e :=
  ⟨fun j k hjk => h'.1 j k (h.1 j k hjk), fun j hj => h'.2 j (h.2 j hj)⟩

/-- Decreasing weights degenerate as soon as neighbouring and vanishing ones do. -/
theorem Degenerates.of_neighbours {f g : Fin 4 → ℝ} (hf : Antitone f)
    (h01 : f 0 = f 1 → g 0 = g 1) (h12 : f 1 = f 2 → g 1 = g 2) (h23 : f 2 = f 3 → g 2 = g 3)
    (hz : ∀ j, f j = 0 → g j = 0) : Degenerates f g := by
  have a := hf (show (0 : Fin 4) ≤ 1 by decide)
  have b := hf (show (1 : Fin 4) ≤ 2 by decide)
  have c := hf (show (2 : Fin 4) ≤ 3 by decide)
  refine ⟨fun j k h => ?_, hz⟩
  fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h ⊢
  all_goals first
    | rfl
    | exact h01 (by linarith)
    | exact (h01 (by linarith)).symm
    | exact h12 (by linarith)
    | exact (h12 (by linarith)).symm
    | exact h23 (by linarith)
    | exact (h23 (by linarith)).symm
    | linarith [h01 (by linarith), h12 (by linarith)]
    | linarith [h12 (by linarith), h23 (by linarith)]
    | linarith [h01 (by linarith), h12 (by linarith), h23 (by linarith)]

/-- If two flags place `f` on one point, they place everything to which `f` degenerates on one
point. -/
theorem place_eq_place {F F' : Flag T} {f g : Fin 4 → ℝ} (h : place F f = place F' f)
    (hd : Degenerates f g) : place F g = place F' g := by
  funext w
  have hw := congrFun h w
  rcases place_apply_cases F f w with ⟨k, rfl, e⟩ | ⟨hk, e⟩ <;>
    rcases place_apply_cases F' f _ with ⟨l, hl, e'⟩ | ⟨hl, e'⟩ <;> rw [e, e'] at hw
  · rw [place_vertexAt, ← hl, place_vertexAt, hd.1 _ _ hw]
  · rw [place_vertexAt, place_apply_of_ne hl, hd.2 _ hw]
  · rw [place_apply_of_ne hk, ← hl, place_vertexAt, hd.2 _ hw.symm]
  · rw [place_apply_of_ne hk, place_apply_of_ne hl]

theorem le_of_place_eq {F F' : Flag T} {f f' : Fin 4 → ℝ} (hf : Antitone f) (hf' : Antitone f')
    (h0 : ∀ k, 0 ≤ f k) (h : place F f = place F' f') (k : Fin 4) : f' k ≤ f k := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have key : ∀ j ≤ k, ∃ l, vertexAt F l = vertexAt F' j ∧ l < k := fun j hj => by
    have hw := congrFun h (vertexAt F' j)
    rw [place_vertexAt] at hw
    have hjk := hf' hj
    rcases place_apply_cases F f (vertexAt F' j) with ⟨l, hl, e⟩ | ⟨-, e⟩ <;> rw [e] at hw
    · refine ⟨l, hl, lt_of_not_ge fun hle => ?_⟩
      linarith [hf hle]
    · linarith [h0 k]
  choose! l hl hlk using key
  have hcard : (Finset.Iic k).card ≤ (Finset.Iio k).card :=
    Finset.card_le_card_of_injOn l
      (fun j hj => Finset.mem_coe.2 (Finset.mem_Iio.2 (hlk j (Finset.mem_Iic.1 hj))))
      fun a ha b hb hab => vertexAt_injective F'
        (by rw [← hl a (Finset.mem_Iic.1 ha), ← hl b (Finset.mem_Iic.1 hb), hab])
  simp [Fin.card_Iic, Fin.card_Iio] at hcard

/-- Decreasing weights placed on one point are the same. -/
theorem eq_of_place_eq {F F' : Flag T} {f f' : Fin 4 → ℝ} (hf : Antitone f) (hf' : Antitone f')
    (h0 : ∀ k, 0 ≤ f k) (h0' : ∀ k, 0 ≤ f' k) (h : place F f = place F' f') : f = f' :=
  funext fun k => le_antisymm (le_of_place_eq hf' hf h0' h.symm k) (le_of_place_eq hf hf' h0 h k)

/-- The weights of `x` at the vertices of a flag. -/
def weightsAt (F : Flag T) (x : V → ℝ) : Fin 4 → ℝ := fun k => x (vertexAt F k)

theorem continuous_weightsAt (F : Flag T) : Continuous (weightsAt F) :=
  continuous_pi fun k => continuous_apply (vertexAt F k)

/-- The weights of `x` decrease along the flag `F`, are not negative, and `x` has no others. -/
structure IsSorted (F : Flag T) (x : V → ℝ) : Prop where
  eq_place : x = place F (weightsAt F x)
  antitone : Antitone (weightsAt F x)
  nonneg : ∀ k, 0 ≤ weightsAt F x k

theorem isSorted_place {F : Flag T} {f : Fin 4 → ℝ} (hf : Antitone f) (h0 : ∀ k, 0 ≤ f k) :
    IsSorted F (place F f) := by
  have h : weightsAt F (place F f) = f := funext (place_vertexAt F f)
  exact ⟨by rw [h], h.symm ▸ hf, h.symm ▸ h0⟩

theorem IsSorted.weightsAt_eq {F F' : Flag T} {x : V → ℝ} (h : IsSorted F x)
    (h' : IsSorted F' x) : weightsAt F x = weightsAt F' x :=
  eq_of_place_eq h.antitone h'.antitone h.nonneg h'.nonneg (h.eq_place.symm.trans h'.eq_place)

theorem IsSorted.sum_weightsAt {F : Flag T} {x : V → ℝ} (h : IsSorted F x)
    (hx : x ∈ geometricRealization T.toAbstractSimplicialComplex) :
    ∑ k, weightsAt F x k = 1 := by
  obtain ⟨s, -, ⟨-, h1⟩, -⟩ := mem_iUnion₂.1 hx
  rw [← sum_place F, ← h.eq_place, h1]

theorem isClosed_setOf_isSorted (F : Flag T) : IsClosed {x : V → ℝ | IsSorted F x} := by
  have hc : ∀ k, Continuous fun x : V → ℝ => weightsAt F x k := fun k => continuous_apply _
  have : {x : V → ℝ | IsSorted F x} = {x | x = place F (weightsAt F x)} ∩
      ((⋂ (j : Fin 4) (k : Fin 4) (_ : j ≤ k), {x | weightsAt F x k ≤ weightsAt F x j}) ∩
        ⋂ k, {x | 0 ≤ weightsAt F x k}) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h => ⟨h.1, fun j k hjk => h.2 hjk, h.3⟩,
      fun h => ⟨h.1, fun j k hjk => h.2.1 j k hjk, h.2.2⟩⟩
  rw [this]
  exact (isClosed_eq continuous_id ((continuous_place F).comp (continuous_weightsAt F))).inter
    ((isClosed_iInter fun j => isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le (hc k) (hc j)).inter (isClosed_iInter fun k =>
      isClosed_le continuous_const (hc k)))

open Classical in
/-- The map changing the sorted weights by the rule `g`. -/
def transfer (T : OrientedSingularManifold V) (g : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : V → ℝ) :
    V → ℝ :=
  if h : ∃ F : Flag T, IsSorted F x then place h.choose (g (weightsAt h.choose x)) else 0

theorem transfer_eq {g : (Fin 4 → ℝ) → Fin 4 → ℝ} {F : Flag T} {x : V → ℝ} (h : IsSorted F x)
    (hd : Degenerates (weightsAt F x) (g (weightsAt F x))) :
    transfer T g x = place F (g (weightsAt F x)) := by
  have hex : ∃ F : Flag T, IsSorted F x := ⟨F, h⟩
  rw [transfer, dif_pos hex, hex.choose_spec.weightsAt_eq h]
  refine place_eq_place ?_ hd
  conv_lhs => rw [← hex.choose_spec.weightsAt_eq h]
  rw [← hex.choose_spec.eq_place, ← h.eq_place]

/-- A map given by continuous rules on the points sorted along each flag is continuous. -/
theorem continuousOn_of_isSorted {Y : Type*} [TopologicalSpace Y] {S : Set (V → ℝ)}
    {φ : (V → ℝ) → Y} (ψ : Flag T → (V → ℝ) → Y) (hex : ∀ x ∈ S, ∃ F : Flag T, IsSorted F x)
    (hψ : ∀ F, ContinuousOn (ψ F) (S ∩ {x | IsSorted F x}))
    (heq : ∀ x ∈ S, ∀ F, IsSorted F x → φ x = ψ F x) : ContinuousOn φ S := by
  intro x hx
  have hcover : S ⊆ ⋃ F, S ∩ {x | IsSorted F x} := fun y hy =>
    mem_iUnion.2 ((hex y hy).imp fun F h => ⟨hy, h⟩)
  refine (ContinuousWithinAt.mono ?_ hcover)
  rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
  intro F
  by_cases hF : IsSorted F x
  · exact (hψ F x ⟨hx, hF⟩).congr (fun y hy => heq y hy.1 F hy.2) (heq x hx F hF)
  · refine continuousWithinAt_of_notMem_closure fun h => hF ?_
    exact (isClosed_setOf_isSorted F).closure_subset (closure_mono inter_subset_right h)

/-- A continuous rule on sorted weights, with no more distinct values than they have, gives a
continuous map. -/
theorem continuousOn_transfer {S : Set (V → ℝ)} {D : Set (Fin 4 → ℝ)}
    {g : (Fin 4 → ℝ) → Fin 4 → ℝ} (hex : ∀ x ∈ S, ∃ F : Flag T, IsSorted F x)
    (hD : ∀ x ∈ S, ∀ F : Flag T, IsSorted F x → weightsAt F x ∈ D) (hg : ContinuousOn g D)
    (hd : ∀ f ∈ D, Degenerates f (g f)) : ContinuousOn (transfer T g) S :=
  continuousOn_of_isSorted (fun F x => place F (g (weightsAt F x))) hex
    (fun F => (continuous_place F).comp_continuousOn
      (hg.comp (continuous_weightsAt F).continuousOn fun x hx => hD x hx.1 F hx.2))
    fun x hx F hF => transfer_eq hF (hd _ (hD x hx F hF))

/-- The greatest sum of the weights of two vertices. -/
def pairMax (x : V → ℝ) : ℝ :=
  ⨆ p : V × V, if p.1 = p.2 then 0 else x p.1 + x p.2

theorem add_le_pairMax (x : V → ℝ) {u w : V} (h : u ≠ w) : x u + x w ≤ pairMax x := by
  have := le_ciSup (f := fun p : V × V => if p.1 = p.2 then (0 : ℝ) else x p.1 + x p.2)
    (Finite.bddAbove_range _) (u, w)
  simpa only [pairMax, h, if_false] using this

theorem continuous_pairMax : Continuous (pairMax (V := V)) := by
  rcases isEmpty_or_nonempty (V × V) with hV | hV
  · unfold pairMax
    simp only [Real.iSup_of_isEmpty]
    exact continuous_const
  · unfold pairMax
    simp only [← Finset.sup'_univ_eq_ciSup]
    refine Continuous.finset_sup'_apply _ fun p _ => ?_
    split_ifs
    exacts [continuous_const, (continuous_apply _).add (continuous_apply _)]

theorem IsSorted.pairMax_eq {F : Flag T} {x : V → ℝ} (h : IsSorted F x) :
    pairMax x = weightsAt F x 0 + weightsAt F x 1 := by
  set f := weightsAt F x
  have ha := h.antitone
  have : Nonempty V := ⟨vertexAt F 0⟩
  refine le_antisymm (ciSup_le fun ⟨u, w⟩ => ?_)
    (add_le_pairMax x fun e => absurd (vertexAt_injective F e) (by decide))
  have h0 := h.nonneg 0
  have h1 := h.nonneg 1
  split_ifs with huw
  · linarith
  · rw [h.eq_place]
    rcases place_apply_cases F f u with ⟨j, rfl, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
      rcases place_apply_cases F f w with ⟨k, rfl, e'⟩ | ⟨-, e'⟩ <;> rw [e']
    · rcases lt_or_gt_of_ne (show j ≠ k from fun e => huw (congrArg (vertexAt F) e)) with hlt | hlt
      · linarith [ha (show (0 : Fin 4) ≤ j from Fin.zero_le _),
          ha (show (1 : Fin 4) ≤ k by omega)]
      · linarith [ha (show (0 : Fin 4) ≤ k from Fin.zero_le _),
          ha (show (1 : Fin 4) ≤ j by omega)]
    · linarith [ha (show (0 : Fin 4) ≤ j from Fin.zero_le _)]
    · linarith [ha (show (0 : Fin 4) ≤ k from Fin.zero_le _)]
    · linarith

/-- Two or more vertices of a simplex lie in a tetrahedron. -/
theorem exists_tetrahedron_superset {s : Finset V} (hs : s ∈ T.faces) (h2 : 2 ≤ s.card) :
    ∃ τ : T.Simplex 3, s ⊆ τ.vertices := by
  have h4 := T.isSingularManifold.card_le s hs
  have tri : ∀ t : T.Simplex 2, ∃ τ : T.Simplex 3, t.vertices ⊆ τ.vertices := fun t =>
    ⟨(coface T t 1).1, by
      conv_lhs => rw [← coface_face T t 1, OrderedSimplicialComplex.Simplex.vertices_face]
      exact Finset.erase_subset _ _⟩
  obtain hc | hc | hc : s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  · obtain ⟨e, rfl⟩ := OrderedSimplicialComplex.exists_simplex
      (K := T.toOrderedSimplicialComplex) (n := 1) hs hc
    obtain ⟨⟨t, m⟩, rfl⟩ := exists_triangleSide_eq T e
    obtain ⟨τ, hτ⟩ := tri t
    exact ⟨τ, by
      rw [triangleSide_eq_face, OrderedSimplicialComplex.Simplex.vertices_face]
      exact (Finset.erase_subset _ _).trans hτ⟩
  · obtain ⟨t, rfl⟩ := OrderedSimplicialComplex.exists_simplex
      (K := T.toOrderedSimplicialComplex) (n := 2) hs hc
    exact tri t
  · obtain ⟨τ, rfl⟩ := OrderedSimplicialComplex.exists_simplex
      (K := T.toOrderedSimplicialComplex) (n := 3) hs hc
    exact ⟨τ, subset_rfl⟩

/-- A point with the greatest sum of two weights between zero and one is sorted along a flag. -/
theorem exists_isSorted {x : V → ℝ}
    (hx : x ∈ geometricRealization T.toAbstractSimplicialComplex)
    (hp : pairMax x ∈ Ioo (0 : ℝ) 1) : ∃ F : Flag T, IsSorted F x := by
  classical
  obtain ⟨s, hs, ⟨h0, h1⟩, hsupp⟩ := mem_iUnion₂.1 hx
  have h2 : 2 ≤ s.card := by
    by_contra hlt
    have hzero : ∀ v ∈ s, ∀ w, w ≠ v → x w = 0 := fun v hv w hw =>
      hsupp w fun hws => hw (Finset.card_le_one.1 (by omega) w hws v hv)
    obtain ⟨v, hv⟩ : s.Nonempty := Finset.nonempty_iff_ne_empty.2 fun he => by
      subst he
      simp [hsupp] at h1
    have hxv : x v = 1 := by
      rw [← h1, Finset.sum_eq_single v (fun w _ hw => hzero v hv w hw)
        fun h => absurd (Finset.mem_univ v) h]
    by_cases hone : ∃ w, w ≠ v
    · obtain ⟨w, hw⟩ := hone
      have := add_le_pairMax x hw.symm
      rw [hxv, hzero v hv w hw, add_zero] at this
      linarith [hp.2]
    · push Not at hone
      have : Nonempty V := ⟨v⟩
      have hle : pairMax x ≤ 0 := ciSup_le fun p => by simp [hone p.1, hone p.2]
      linarith [hp.1, hle]
  obtain ⟨τ, hτ⟩ := exists_tetrahedron_superset hs h2
  set y : Fin 4 → ℝ := fun i => -x (τ.1 i)
  refine ⟨(τ, Tuple.sort y), ?_, fun j k hjk => ?_, fun k => h0 _⟩
  · funext w
    rcases place_apply_cases (τ, Tuple.sort y) (weightsAt (τ, Tuple.sort y) x) w with
      ⟨k, hk, e⟩ | ⟨hk, e⟩
    · rw [e, ← hk, weightsAt]
    · rw [e]
      exact hsupp w fun hw => by
        obtain ⟨k, hk'⟩ := exists_vertexAt_eq (F := ((τ, Tuple.sort y) : Flag T)) (hτ hw)
        exact hk k hk'
  · exact neg_le_neg_iff.1 (Tuple.monotone_sort y hjk)

end Canon.Kuperberg.TriangulationDiagram

end
