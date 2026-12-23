import Canon.Lemmas.Links3.PolyhedralGluing.Parallelity
import Canon.Published3.PolyhedralGluing.Pattern
import Canon.Published3.Surface.FlagSurfaceVoltage

/-!
# The parallelity bundle of a surface

A surface with many parallel discs cuts the polyhedra of a gluing into many pieces, but most of them
are products of a disc with an interval whose ends lie on the surface.  These products form an
interval bundle over a surface.

## Main definitions

* `Published3.PolyhedralGluing.Surface.parallelityBase`: the base surface of the bundle.
* `Published3.PolyhedralGluing.Surface.parallelityBundle`: the parallelity bundle.
-/

namespace Published3.PolyhedralGluing.Surface

variable {D : Type*} [Finite D] {G : PolyhedralGluing D} (S : G.Surface)

/-- The gaps next to the gap `x`.

* For `k = 0` this is the other end of the strip, when `x` is one end of a strip in its face.
  Otherwise it is not used.
* For `k = 1` it is the same part of the edge as a part of the other face of the polyhedron there.
* For `k = 2` it is the same part of the edge as a part of the face that is glued to that of `x`. -/
def nextGap : Fin 3 → Place S.count → Place S.count
  | 0, x => if h : x.2.1 < S.count x.1 then (S.arc ⟨x.1, x.2.1, h⟩).place else x
  | 1, x => reverseGap G.flip S.count_flip x
  | 2, x => reverseGap G.glue S.count_glue x

/-- The gap `x` lies at a **parallelity handle** of the kind `i` of the manifold cut along `S`.
This is a product `D² × I` whose ends `D² × ∂I` lie on `S`:

* for `i = 0` the thickened gap itself, if it is between two points of `S` on an edge inside the
  manifold;
* for `i = 1` the thickened piece of the face at `x`, if it is a strip and the face is glued;
* for `i = 2` the region of the polyhedron at `x`, if it is between two parallel discs. -/
def HasParallelityHandle (x : Place S.count) : Fin 3 → Prop
  | 0 => (x.2.1 ≠ 0 ∧ x.2.1 ≠ S.count x.1) ∧ ¬ G.IsBoundaryEdge x.1
  | 1 => S.IsStrip x (S.nextGap 0 x) ∧ G.glue x.1 ≠ x.1
  | 2 => S.IsParallel x

variable {S} {x y : Place S.count} {i k : Fin 3}

/-- The other end of a strip. -/
theorem IsStrip.nextGap_eq (h : S.IsStrip x y) : S.nextGap 0 x = y := by
  obtain ⟨p, q, -, rfl, hq, rfl, -⟩ := h
  obtain ⟨h1, h2⟩ := eq_of_nextPlace_place hq
  have h3 : p.place.2.1 < S.count p.place.1 := by
    change p.2.1 + 1 < S.count p.1
    rw [h2, h1]
    exact q.2.2
  rw [nextGap, dif_pos h3]
  exact congrArg (fun r => (S.arc r).place) (Crossing.ext_val h1 h2)

private theorem HasParallelityHandle.isStrip (h : S.HasParallelityHandle x i) (hi : i ≠ 0) :
    S.IsStrip x (S.nextGap 0 x) := by
  match i with
  | 0 => exact absurd rfl hi
  | 1 => exact h.1
  | 2 =>
    obtain ⟨z, hz⟩ := h x .refl
    exact hz.nextGap_eq ▸ hz

private theorem isBoundaryEdge_apply {d : D} {s : Equiv.Perm D} (hs : s = G.flip ∨ s = G.glue)
    (h : G.IsBoundaryEdge (s d)) : G.IsBoundaryEdge d := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t * s, mul_mem ht (Subgroup.subset_closure hs), h⟩

private theorem HasParallelityHandle.nextGap (h : S.HasParallelityHandle x i) (hk : k ≠ i) :
    S.HasParallelityHandle (S.nextGap k x) i := by
  have hx := x.2.2
  have h0 {f : Equiv.Perm D} (hc : ∀ d, S.count (f d) = S.count d)
      (h : x.2.1 ≠ 0 ∧ x.2.1 ≠ S.count x.1) : (reverseGap f hc x).2.1 ≠ 0 ∧
        (reverseGap f hc x).2.1 ≠ S.count (reverseGap f hc x).1 := by
    simp only [reverseGap, Fin.val_cast, Fin.val_rev, hc]
    omega
  match i, k with
  | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hk
  | 0, 1 => exact ⟨h0 S.count_flip h.1, fun h' => h.2 (isBoundaryEdge_apply (.inl rfl) h')⟩
  | 0, 2 => exact ⟨h0 S.count_glue h.1, fun h' => h.2 (isBoundaryEdge_apply (.inr rfl) h')⟩
  | 1, 0 =>
    refine ⟨?_, G.glue_ne_of_sameCycle h.1.sameCycle h.2⟩
    rw [h.1.symm.nextGap_eq]
    exact h.1.symm
  | 1, 2 =>
    have h1 := h.1.reverseGap_glue h.2
    exact ⟨h1.nextGap_eq ▸ h1, fun h' => h.2 (G.glue.injective h')⟩
  | 2, 0 => exact h.of_isStep (.inr (h.isStrip (i := 2) (by decide)))
  | 2, 1 => exact h.of_isStep (.inl rfl)

private theorem HasParallelityHandle.nextGap_nextGap (h : S.HasParallelityHandle x i)
    (hk : k ≠ i) : S.nextGap k (S.nextGap k x) = x := by
  match k with
  | 0 => exact (h.isStrip hk.symm).symm.nextGap_eq
  | 1 => exact reverseGap_reverseGap G.flip_flip S.count_flip x
  | 2 => exact reverseGap_reverseGap G.glue_glue S.count_glue x

private theorem HasParallelityHandle.nextGap_ne (h : S.HasParallelityHandle x i) (hk : k ≠ i) :
    S.nextGap k x ≠ x := by
  match i, k with
  | _, 0 => exact (h.isStrip hk.symm).ne
  | _, 1 => exact fun h' => G.flip_ne x.1 (congrArg Sigma.fst h')
  | 0, 2 => exact fun h' => h.2 ⟨1, one_mem _, congrArg Sigma.fst h'⟩
  | 1, 2 => exact fun h' => h.2 (congrArg Sigma.fst h')
  | 2, 2 => exact absurd rfl hk

private theorem neg_add_ne : ∀ {i k : Fin 3}, k ≠ i → -(i + k) ≠ i ∧ k ≠ -(i + k) := by
  decide

private theorem neg_add_neg_add : ∀ i k : Fin 3, -(i + -(i + k)) = k ∧ -(-(i + k) + k) = i := by
  decide

variable (S)

/-- The flags of the base surface of the parallelity bundle: see
`Published3.PolyhedralGluing.Surface.parallelityBase`. -/
abbrev ParallelityFlag : Type _ :=
  {f : Place S.count × Fin 3 × Fin 3 // f.2.2 ≠ f.2.1 ∧ S.HasParallelityHandle f.1 f.2.1}

open scoped Classical in
/-- The switches between the flags of the base surface: see
`Published3.PolyhedralGluing.Surface.parallelityBase`. -/
noncomputable def parallelitySwitch : Fin 3 → S.ParallelityFlag → S.ParallelityFlag
  | 0, f => ⟨(S.nextGap f.1.2.2 f.1.1, f.1.2), f.2.1, f.2.2.nextGap f.2.1⟩
  | 1, f => ⟨(f.1.1, f.1.2.1, -(f.1.2.1 + f.1.2.2)), (neg_add_ne f.2.1).1, f.2.2⟩
  | 2, f => if h : S.HasParallelityHandle f.1.1 (-(f.1.2.1 + f.1.2.2)) then
      ⟨(f.1.1, -(f.1.2.1 + f.1.2.2), f.1.2.2), (neg_add_ne f.2.1).2, h⟩ else f

private theorem parallelitySwitch_involutive : ∀ k, Function.Involutive (S.parallelitySwitch k)
  | 0 => fun f => Subtype.ext (congrArg (·, f.1.2) (f.2.2.nextGap_nextGap f.2.1))
  | 1 => fun f => Subtype.ext (congrArg (f.1.1, f.1.2.1, ·) (neg_add_neg_add _ _).1)
  | 2 => fun f => by
    by_cases h : S.HasParallelityHandle f.1.1 (-(f.1.2.1 + f.1.2.2))
    · have h1 : S.parallelitySwitch 2 f = ⟨(f.1.1, -(f.1.2.1 + f.1.2.2), f.1.2.2),
        (neg_add_ne f.2.1).2, h⟩ := dif_pos h
      have h2 := (neg_add_neg_add f.1.2.1 f.1.2.2).2
      rw [h1]
      exact (dif_pos (h2.symm ▸ f.2.2)).trans (Subtype.ext (congrArg (f.1.1, ·, f.1.2.2) h2))
    · have h1 : S.parallelitySwitch 2 f = f := dif_neg h
      rw [h1, h1]

/-- The **base surface** of the parallelity bundle of `S`, as a surface given by flags.  It is glued
from the discs `D²` of the parallelity handles `D² × I`.  Handles of all three kinds meet at a gap,
and the corners of the discs are given by the gaps.  So a flag `(x, i, k)` is a gap `x`, the kind
`i` of a parallelity handle at it, and a step `k ≠ i` along the boundary of the disc of this handle.

* `switch 0` takes the step, to the gap `nextGap k x`.
* `switch 1` passes to the other side of the disc at the same corner, that is, to the other step.
* `switch 2` passes to the disc on the other side of the step, which belongs to the third kind of
  handles, if there is a parallelity handle of this kind.

See more: lackenby-certification-knottedness p.71
See more: lackenby-certification-knottedness p.72 -/
noncomputable def parallelityBase : FlagSurface S.ParallelityFlag where
  switch k := (S.parallelitySwitch_involutive k).toPerm
  switch_switch := S.parallelitySwitch_involutive
  switch_comm f := by
    change S.parallelitySwitch 0 (S.parallelitySwitch 2 f) =
      S.parallelitySwitch 2 (S.parallelitySwitch 0 f)
    by_cases h : S.HasParallelityHandle f.1.1 (-(f.1.2.1 + f.1.2.2))
    · have h1 : S.parallelitySwitch 2 f = ⟨(f.1.1, -(f.1.2.1 + f.1.2.2), f.1.2.2),
        (neg_add_ne f.2.1).2, h⟩ := dif_pos h
      rw [h1]
      symm
      exact dif_pos (h.nextGap (neg_add_ne f.2.1).2)
    · have h1 : S.parallelitySwitch 2 f = f := dif_neg h
      rw [h1]
      symm
      refine dif_neg fun h2 => h ?_
      exact f.2.2.nextGap_nextGap f.2.1 ▸ h2.nextGap (neg_add_ne f.2.1).2
  switch_zero_ne f h := f.2.2.nextGap_ne f.2.1 (congrArg (fun f => f.1.1) h :)
  switch_one_ne f h := (neg_add_ne f.2.1).2 (congrArg (fun f => f.1.2.2) h.symm :)
  switch_two_ne f h := by
    refine f.2.2.nextGap_ne f.2.1 (.trans (congrArg (fun f => f.1.1) h.symm :) ?_)
    change (S.parallelitySwitch 2 f).1.1 = f.1.1
    rw [parallelitySwitch]
    split_ifs <;> rfl

/-- The **parallelity bundle** of the surface `S`: the interval bundle over `S.parallelityBase` that
the parallelity handles `D² × I` of the manifold cut along `S` form.  The fibre over a corner of the
base is the gap there.

An interval bundle over a surface is given by a voltage with the values `1` and `-1`, when a
direction of the fibre over every corner is chosen: along an edge with the voltage `-1` the two
directions do not agree.  Here every gap has the direction of the side on which it lies.  A step to
a next gap always reverses it.

See more: lackenby-algorithms-3-manifold-theory p.33
See more: lackenby-certification-knottedness p.71
See more: lackenby-certification-knottedness p.72 -/
noncomputable def parallelityBundle : S.parallelityBase.Voltage ℤˣ where
  toFun _ := -1
  map_switch_zero _ := rfl
  map_switch_two _ := rfl

end Published3.PolyhedralGluing.Surface
