import Canon.Lemmas.Links3.PolyhedralGluing.Examples
import Canon.Lemmas.Links3.Surface.FlagCount
import Canon.Lemmas.Links3.Surface.FlagSurfacePart
import Canon.Published3.PolyhedralGluing.ParallelityBundle
import Canon.Published3.PolyhedralGluing.SurfaceFlags
import Canon.Published3.Surface.FlagSurfaceBoundary

/-!
# Tests for the parallelity bundle of a surface

The fibres of the bundle end on the surface.  The examples are two spheres around the vertex of a
lens space.  In `L(2, 1)` the outside of the sphere is the twisted interval bundle over the
projective plane.  In `L(3, 1)` the bundle is a thickened part of the edge.
-/

namespace Published3.PolyhedralGluing.ParallelityBundleSanity

open Surface

variable {D : Type*} [Finite D] {G : PolyhedralGluing D} (S : G.Surface)

/-! ### The bundle -/

/-- The points of the surface at the ends of a next gap. -/
private theorem nextGap_ends {x : Place S.count} {i k : Fin 3} (h : S.HasParallelityHandle x i)
    (hk : k ≠ i) {p q : Crossing S.count} (hp : x = p.place)
    (hq : G.nextPlace S.count x = q.place) :
    S.nextGap k x = (S.toFlagSurface.switch k q).place ∧
      G.nextPlace S.count (S.nextGap k x) = (S.toFlagSurface.switch k p).place := by
  subst hp
  have h0 : i ≠ 0 → ∃ y, S.IsStrip p.place y := fun hi => by
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    exacts [⟨_, h.1⟩, h _ .refl]
  have h2 : i ≠ 2 → G.glue p.1 ≠ p.1 := fun hi => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [fun h' => h.2 ⟨1, one_mem _, h'⟩, h.2]
  match k with
  | 0 =>
    obtain ⟨y, hy⟩ := h0 hk.symm
    rw [hy.nextGap_eq]
    obtain ⟨p', q', -, hp', hq', rfl, hy⟩ := hy
    rw [Crossing.place_injective hp', Crossing.place_injective (hq.symm.trans hq')]
    exact ⟨rfl, hy⟩
  | 1 => exact nextPlace_reverseGap S.count_flip hq
  | 2 =>
    have hp := h2 hk.symm
    have hq' := (eq_of_nextPlace_place hq).1 ▸ hp
    rw [show S.toFlagSurface.switch 2 p = _ from if_neg hp,
      show S.toFlagSurface.switch 2 q = _ from if_neg hq']
    exact nextPlace_reverseGap S.count_glue hq

/-- A gap at which there is a parallelity handle lies between two crossings. -/
private theorem exists_crossings {x : Place S.count} {i : Fin 3} (h : S.HasParallelityHandle x i) :
    ∃ p q : Crossing S.count, x = p.place ∧ G.nextPlace S.count x = q.place := by
  by_cases hi : i = 0
  · subst hi
    obtain ⟨⟨h1, h2⟩, -⟩ := h
    have h3 := x.2.2
    refine ⟨⟨x.1, x.2.1 - 1, by omega⟩, ⟨x.1, x.2.1, by omega⟩, Place.ext_val rfl ?_, ?_⟩
    · exact (Nat.succ_pred h1).symm
    · rw [nextPlace_of_lt G (by omega)]
      rfl
  · obtain ⟨y, p, q, -, hp, hq, -⟩ : ∃ y, S.IsStrip x y := by
      obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
      exacts [⟨_, h.1⟩, h _ .refl]
    exact ⟨p, q, hp, hq⟩

/-- **The ends of the fibres** lie on the surface.  The ends of the gap of a flag are the two
crossings next to it.  They form a double covering of the base, which is mapped to the surface: a
step to a next gap is a step on the surface at both ends. -/
theorem exists_ends : ∃ e : S.ParallelityFlag × ℤˣ → Crossing S.count,
    (∀ f : S.ParallelityFlag, f.1.1 = (e (f, 1)).place ∧
      G.nextPlace S.count f.1.1 = (e (f, -1)).place) ∧
    ∀ f, e (S.parallelityBundle.derivedMap.switch 0 f) =
        S.toFlagSurface.switch f.1.1.2.2 (e f) ∧
      ∀ k ≠ 0, e (S.parallelityBundle.derivedMap.switch k f) = e f := by
  choose p q hp hq using fun f : S.ParallelityFlag => exists_crossings S f.2.2
  have hu : ∀ u : ℤˣ, u = 1 ∨ u = -1 := Int.units_eq_one_or
  refine ⟨fun f => if f.2 = 1 then p f.1 else q f.1, fun f => ⟨hp f, hq f⟩, fun ⟨f, u⟩ => ⟨?_, ?_⟩⟩
  · have h := nextGap_ends S f.2.2 f.2.1 (hp f) (hq f)
    have h1 := (hp (S.parallelityBase.switch 0 f)).symm.trans h.1
    have h2 := (hq (S.parallelityBase.switch 0 f)).symm.trans h.2
    obtain rfl | rfl := hu u
    · exact Crossing.place_injective h2
    · exact Crossing.place_injective h1
  · intro k hk
    have h : (S.parallelityBase.switch k f).1.1 = f.1.1 := by
      obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
      · rfl
      · change (S.parallelitySwitch 2 f).1.1 = f.1.1
        rw [parallelitySwitch]
        split_ifs <;> rfl
    have h1 := (hp (S.parallelityBase.switch k f)).symm.trans (h.trans (hp f))
    have h2 := (hq (S.parallelityBase.switch k f)).symm.trans ((congrArg _ h).trans (hq f))
    have h3 : S.parallelityBundle.derivedMap.switch k (f, u) = (S.parallelityBase.switch k f, u) :=
      Prod.ext rfl (by simp [FlagSurface.Voltage.derivedMap, hk])
    rw [h3]
    exact if_congr Iff.rfl (Crossing.place_injective h1) (Crossing.place_injective h2)

/-- Over every disc of the base the bundle is a product. -/
theorem isCocycle_parallelityBundle : S.parallelityBundle.IsCocycle := by
  intro f n hn
  let t := S.parallelityBase.switch 1 * S.parallelityBase.switch 0
  have h1 : ∀ f, (t f).1.2 = (f.1.2.1, -(f.1.2.1 + f.1.2.2)) := fun f => rfl
  have h2 : ∀ m, ((t ^ (2 * m)) f).1.2 = f.1.2 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [mul_add, add_comm, pow_add, Equiv.Perm.mul_apply, mul_one, pow_two, Equiv.Perm.mul_apply,
        h1, h1, ih]
      exact Prod.ext rfl ((by decide : ∀ i k : Fin 3, -(i + -(i + k)) = k) _ _)
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · simp [parallelityBundle]
  · have h3 := congrArg (fun f => f.1.2.2) hn
    rw [add_comm, pow_add, pow_one, Equiv.Perm.mul_apply] at h3
    have h4 := (congrArg Prod.snd (h1 _)).symm.trans h3
    rw [h2] at h4
    exact absurd h4 ((by decide : ∀ i k : Fin 3, k ≠ i → -(i + k) ≠ k) _ _ f.2.1)

/-! ### The outside of a vertex link -/

/-- The gap between the two points of a vertex link on the side `d`. -/
private def middle (G : PolyhedralGluing D) (d : D) : Place G.vertexLink.count :=
  ⟨d, (1 : Fin 3)⟩

/-- The gaps with a parallelity handle are those in the middle of an edge. -/
private theorem eq_middle {x : Place G.vertexLink.count} {i : Fin 3}
    (h : G.vertexLink.HasParallelityHandle x i) : x = middle G x.1 := by
  obtain ⟨p, q, rfl, hq⟩ := exists_crossings _ h
  have h1 := (eq_of_nextPlace_place hq).2
  have h2 : q.2.1 < 2 := q.2.2
  exact Place.ext_val rfl (show p.2.1 + 1 = 1 by omega)

/-- The part of an edge between two vertex links is a parallelity handle. -/
private theorem middle_zero {d : D} (h : ¬ G.IsBoundaryEdge d) :
    G.vertexLink.HasParallelityHandle (middle G d) 0 :=
  ⟨⟨(by decide : (1 : ℕ) ≠ 0), (by decide : (1 : ℕ) ≠ 2)⟩, h⟩

/-- The switches of the base as functions with which one can compute, when the handles `i` with
`b i = true` are parallelity handles. -/
private def turn (G : PolyhedralGluing D) (b : Fin 3 → Bool) :
    Fin 3 → D × Fin 3 × Fin 3 → D × Fin 3 × Fin 3
  | 0, f => ((G.vertexLink.nextGap f.2.2 (middle G f.1)).1, f.2)
  | 1, f => (f.1, f.2.1, -(f.2.1 + f.2.2))
  | 2, f => if b (-(f.2.1 + f.2.2)) then (f.1, -(f.2.1 + f.2.2), f.2.2) else f

section

variable {b : Fin 3 → Bool}
  (hb : ∀ d i, G.vertexLink.HasParallelityHandle (middle G d) i ↔ b i = true)

/-- A flag of the base as a side with a handle and a step. -/
private def code (f : G.vertexLink.ParallelityFlag) : D × Fin 3 × Fin 3 :=
  (f.1.1.1, f.1.2)

private theorem code_injective : Function.Injective (code (G := G)) := fun f g h => by
  refine Subtype.ext (Prod.ext ?_ (congrArg Prod.snd h :))
  rw [eq_middle f.2.2, eq_middle g.2.2]
  exact congrArg (fun f => middle G f.1) h

include hb

private theorem code_switch (k : Fin 3) (f : G.vertexLink.ParallelityFlag) :
    code (G.vertexLink.parallelityBase.switch k f) = turn G b k (code f) := by
  have hf := eq_middle f.2.2
  match k with
  | 0 => exact congrArg (fun x => ((G.vertexLink.nextGap f.1.2.2 x).1, f.1.2)) hf
  | 1 => rfl
  | 2 =>
    have h := hb f.1.1.1 (-(f.1.2.1 + f.1.2.2))
    rw [← hf] at h
    by_cases h' : G.vertexLink.HasParallelityHandle f.1.1 (-(f.1.2.1 + f.1.2.2))
    · exact (congrArg code (dif_pos h')).trans (if_pos (h.1 h')).symm
    · exact (congrArg code (dif_neg h')).trans (if_neg fun h1 => h' (h.2 h1)).symm

private theorem code_iterate (i j : Fin 3) (n : ℕ) (f : G.vertexLink.ParallelityFlag) :
    code ((G.vertexLink.parallelityBase.switch i ∘ G.vertexLink.parallelityBase.switch j)^[n] f) =
      (turn G b i ∘ turn G b j)^[n] (code f) :=
  Function.Semiconj.iterate_right (f := code) (fun f => by simp [code_switch hb]) n f

private theorem code_mem (f : G.vertexLink.ParallelityFlag) :
    (code f).2.2 ≠ (code f).2.1 ∧ b (code f).2.1 = true :=
  ⟨f.2.1, (hb f.1.1.1 _).1 (eq_middle f.2.2 ▸ f.2.2)⟩

/-- The number of cells of the base, computed with `turn`. -/
private theorem card_cell {k : Fin 3} (i j : Fin 3) (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j)
    {V : Type*} (f : D × Fin 3 × Fin 3 → V) (r : V → D × Fin 3 × Fin 3)
    (hr : ∀ v, ((r v).2.2 ≠ (r v).2.1 ∧ b (r v).2.1 = true) ∧ f (r v) = v)
    (hf : ∀ x, x.2.2 ≠ x.2.1 ∧ b x.2.1 = true → f (turn G b i x) = f x ∧ f (turn G b j x) = f x)
    (n : ℕ) (h : ∀ x, x.2.2 ≠ x.2.1 ∧ b x.2.1 = true → ∃ m ∈ Finset.range n,
      (turn G b i ∘ turn G b j)^[m] x = r (f x) ∨
        turn G b j ((turn G b i ∘ turn G b j)^[m] x) = r (f x)) :
    Nat.card (G.vertexLink.parallelityBase.Cell k) = Nat.card V := by
  refine FlagSurface.card_cell_of_turn (fun _ _ => rfl) i j hi hj hij (fun x => f (code x))
    (fun v => ⟨(middle G (r v).1, (r v).2), (hr v).1.1, (hb _ _).2 (hr v).1.2⟩)
    (fun v => (hr v).2) (fun x => ?_) n fun x => ?_
  · rw [code_switch hb, code_switch hb]
    exact hf _ (code_mem hb x)
  · obtain ⟨m, hm, h⟩ := h (code x) (code_mem hb x)
    refine ⟨m, hm, h.imp (fun h => code_injective ((code_iterate hb i j m x).trans h)) fun h =>
      code_injective ?_⟩
    rw [code_switch hb, code_iterate hb]
    exact h

/-- The base is connected when one comes from one flag to all others, first around its vertex, then
around a disc and at last to the other side of the disc. -/
private theorem component_eq_univ (f : G.vertexLink.ParallelityFlag) (n : ℕ)
    (h : ∀ x, x.2.2 ≠ x.2.1 ∧ b x.2.1 = true → ∃ k ∈ Finset.range 3, ∃ l ∈ Finset.range n,
      ∃ m ∈ Finset.range 2, (turn G b 1)^[m] ((turn G b 0 ∘ turn G b 1)^[l]
        ((turn G b 1 ∘ turn G b 2)^[k] (code f))) = x) :
    G.vertexLink.parallelityBase.component f = Set.univ := by
  have hmem (i j : Fin 3) (m : ℕ) {x} (hx : x ∈ G.vertexLink.parallelityBase.component f) :
      (G.vertexLink.parallelityBase.switch i ∘ G.vertexLink.parallelityBase.switch j)^[m] x ∈
        G.vertexLink.parallelityBase.component f := by
    induction m generalizing x with
    | zero => exact hx
    | succ m ih => exact ih (FlagSurface.switch_mem_component_iff.2
        (FlagSurface.switch_mem_component_iff.2 hx))
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨k, -, l, -, m, hm, h⟩ := h (code g) (code_mem hb g)
  have h1 := hmem 0 1 l (hmem 1 2 k (MulAction.mem_orbit_self f))
  obtain rfl | rfl : m = 0 ∨ m = 1 := by
    have := Finset.mem_range.1 hm
    omega
  · convert h1
    refine code_injective ?_
    rw [← h, code_iterate hb, code_iterate hb]
    rfl
  · convert FlagSurface.switch_mem_component_iff (k := 1).2 h1
    refine code_injective ?_
    rw [← h, code_switch hb, code_iterate hb, code_iterate hb]
    rfl

end

/-! ### The twisted bundle over the projective plane -/

/-- No edge of a lens space lies on the boundary. -/
private theorem not_isBoundaryEdge_lens {n : ℕ} [NeZero n] {k : ZMod n} (d : ZMod n × Bool) :
    ¬ (lens n k).IsBoundaryEdge d := fun ⟨s, _, h⟩ => by
  have := congrArg Prod.snd h
  simp [lens] at this

/-- Outside of the sphere around the vertex of `L(2, 1)` there are all three kinds of parallelity
handles. -/
private theorem hasParallelityHandle_two (d : ZMod 2 × Bool) (i : Fin 3) :
    (lens 2 1).vertexLink.HasParallelityHandle (middle _ d) i ↔
      (fun _ : Fin 3 => true) i = true := by
  let S := (lens 2 1).vertexLink
  have hstrip (d : ZMod 2 × Bool) : S.IsStrip (middle _ d) (S.nextGap 0 (middle _ d)) := by
    have key : ∀ d, ∃ p : Crossing S.count, middle _ d = p.place ∧
        ∃ q : Crossing S.count, (lens 2 1).nextPlace S.count (middle _ d) = q.place ∧
          S.arc p ≠ q ∧ S.nextGap 0 (middle _ d) = (S.arc q).place ∧
            (lens 2 1).nextPlace S.count (S.nextGap 0 (middle _ d)) = (S.arc p).place := by
      decide +kernel
    obtain ⟨p, h1, q, h2, h3, h4, h5⟩ := key d
    exact ⟨p, q, h3, h1, h2, h4, h5⟩
  refine iff_of_true ?_ rfl
  match i with
  | 0 => exact middle_zero (not_isBoundaryEdge_lens d)
  | 1 => exact ⟨hstrip d, fun h' => not_isBoundaryEdge_lens d ⟨1, one_mem _, h'⟩⟩
  | 2 =>
    intro y hy
    obtain ⟨e, rfl⟩ : ∃ e, y = middle _ e := by
      induction hy with
      | refl => exact ⟨d, rfl⟩
      | tail _ hs ih =>
        obtain ⟨e, rfl⟩ := ih
        obtain rfl | hs := hs
        · exact ⟨(lens 2 1).flip e, rfl⟩
        · exact ⟨_, hs.nextGap_eq ▸ (by decide : ∀ e, S.nextGap 0 (middle _ e) =
            middle _ (S.nextGap 0 (middle _ e)).1) e⟩
    exact ⟨_, hstrip e⟩

/-- A flag of the base outside of this sphere. -/
private def flagTwo (d : ZMod 2 × Bool) (i k : Fin 3) (h : k ≠ i) :
    (lens 2 1).vertexLink.ParallelityFlag :=
  ⟨(middle _ d, i, k), h, (hasParallelityHandle_two d i).2 rfl⟩

/-- Outside of a sphere around the vertex of the projective space `L(2, 1)` the base is a projective
plane: a closed connected surface with the Euler characteristic one. -/
theorem base_two : (lens 2 1).vertexLink.parallelityBase.eulerChar = 1 ∧
    (lens 2 1).vertexLink.parallelityBase.boundary = ∅ ∧
      (lens 2 1).vertexLink.parallelityBase.IsConnected := by
  have h0 := card_cell hasParallelityHandle_two (k := 0) 1 2 (by decide) (by decide) (by decide)
    Prod.fst (fun d => (d, 0, 1)) (by decide) (by decide) 3 (by decide)
  have h1 := card_cell hasParallelityHandle_two (k := 1) 0 2 (by decide) (by decide) (by decide)
    (fun f => (f.2.2, if f.2.2 = 0 then f.1.2 else if f.2.2 = 1 then f.1.1 == 0 else
      xor (f.1.1 == 0) f.1.2))
    (fun v => ((if v.1 = 1 ∧ v.2 = false then 1 else 0, if v.1 = 0 then v.2 else !v.2), v.1 + 1,
      v.1)) (by decide) (by decide) 2 (by decide)
  have h2 := card_cell hasParallelityHandle_two (k := 2) 0 1 (by decide) (by decide) (by decide)
    (fun f => f.2.1) (fun i => ((0, true), i, i + 1)) (by decide) (by decide) 4 (by decide)
  refine ⟨?_, Set.eq_empty_of_forall_notMem fun f hf => ?_, flagTwo (0, true) 0 1 (by decide), ?_⟩
  · rw [FlagSurface.eulerChar, h0, h1, h2]
    simp
  · have h := congrArg (fun f => (code f).2.1) (show _ = f from hf)
    rw [code_switch hasParallelityHandle_two] at h
    exact (by decide : ∀ i k : Fin 3, k ≠ i → -(i + k) ≠ i) _ _ f.2.1 h
  · exact component_eq_univ hasParallelityHandle_two _ 4 (by decide)

/-- The bundle over this projective plane is **twisted**: it is not a product. -/
theorem bundle_two : ¬ (lens 2 1).vertexLink.parallelityBundle.IsCoboundary := by
  rintro ⟨c, hc⟩
  let B := (lens 2 1).vertexLink.parallelityBase
  let x := flagTwo (0, true) 0 1 (by decide)
  let y := B.switch 1 (B.switch 0 x)
  let z := B.switch 1 (B.switch 2 (B.switch 0 y))
  have hx : x = B.switch 1 (B.switch 2 (B.switch 1 (B.switch 0 z))) := by
    refine code_injective ?_
    simp only [B, z, y, code_switch hasParallelityHandle_two]
    decide
  have h1 : B.cellOf 0 y = B.cellOf 0 (B.switch 0 x) := FlagSurface.cellOf_switch (by decide) _
  have h2 : B.cellOf 0 z = B.cellOf 0 (B.switch 0 y) := by
    simp only [z]
    rw [FlagSurface.cellOf_switch (by decide), FlagSurface.cellOf_switch (by decide)]
  have h3 : B.cellOf 0 x = B.cellOf 0 (B.switch 0 z) := by
    rw [hx, FlagSurface.cellOf_switch (by decide), FlagSurface.cellOf_switch (by decide),
      FlagSurface.cellOf_switch (by decide)]
  exact (by decide : ∀ u v w : ℤˣ, -1 = u⁻¹ * v → -1 = v⁻¹ * w → -1 ≠ w⁻¹ * u) _ _ _
    (h1 ▸ hc x) (h2 ▸ hc y) (h3 ▸ hc z)

/-! ### A thickened part of an edge -/

/-- Outside of the sphere around the vertex of `L(3, 1)` only the thickened part of the edge is a
parallelity handle. -/
private theorem hasParallelityHandle_three (d : ZMod 3 × Bool) (i : Fin 3) :
    (lens 3 1).vertexLink.HasParallelityHandle (middle _ d) i ↔ (i == 0) = true := by
  have h (y) : ¬ (lens 3 1).vertexLink.IsStrip (middle _ d) y := by
    rintro ⟨p, q, -, hp, hq, rfl, h⟩
    exact (by decide +kernel : ∀ p q : Crossing (lens 3 1).vertexLink.count,
      (lens 3 1).nextPlace (lens 3 1).vertexLink.count p.place = q.place →
        (lens 3 1).nextPlace _ ((lens 3 1).vertexLink.arc q).place ≠
          ((lens 3 1).vertexLink.arc p).place) p q (hp ▸ hq) h
  match i with
  | 0 => exact iff_of_true (middle_zero (not_isBoundaryEdge_lens d)) rfl
  | 1 => exact iff_of_false (fun h' => h _ h'.1) (by decide)
  | 2 => exact iff_of_false (fun h' => (h' _ .refl).elim h) (by decide)

/-- Outside of a sphere around the vertex of `L(3, 1)` the base is a **disc**. -/
theorem base_three : (lens 3 1).vertexLink.parallelityBase.IsDisc := by
  have h (f) : (lens 3 1).vertexLink.parallelityBase.switch 2 f = f := by
    refine code_injective ?_
    rw [code_switch hasParallelityHandle_three]
    exact (by decide : ∀ x : (ZMod 3 × Bool) × Fin 3 × Fin 3, x.2.2 ≠ x.2.1 ∧ (x.2.1 == 0) = true →
      turn (lens 3 1) (· == 0) 2 x = x) _ (code_mem hasParallelityHandle_three f)
  let x : (lens 3 1).vertexLink.ParallelityFlag :=
    ⟨(middle _ (0, true), 0, 1), by decide, (hasParallelityHandle_three _ 0).2 rfl⟩
  have hx := component_eq_univ hasParallelityHandle_three x 6 (by decide)
  exact ⟨⟨x, h x, hx⟩, FlagSurface.eulerChar_of_polygon h hx⟩

end Published3.PolyhedralGluing.ParallelityBundleSanity
