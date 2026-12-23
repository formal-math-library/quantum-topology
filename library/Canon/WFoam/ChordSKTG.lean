import Canon.WFoam.ChordSpace
import Canon.Lemmas.WFoam.ChordRel.OnSkeleton
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The chord diagrams of signed knotted trivalent graphs and their homomorphic expansions

The graded structure `𝒜ᵘ` of Bar-Natan and Dancso, *Finite type invariants of w-knotted
objects II*, Section 4.7, with the signature of `WFoamB.sKTG`. For a skeleton `s` and a degree
`m` its space is `WFoamB.ChordSpace`. The operations on diagrams respect
the relations and send diagrams on the skeleta of their inputs to diagrams on the skeleton of
their output, so they act on these spaces. A homomorphic expansion is a family of maps from
the knotted graphs to the sequences of elements of these spaces.

## Main definitions

* `WFoamB.Au K`: the algebraic structure of these spaces, with the signature of `WFoamB.sKTG`.
* `WFoamB.IsHomomorphicExpansionU`: homomorphic expansions of signed knotted trivalent
  graphs with values in chord diagrams.
-/

namespace WFoamB

open Diagram SKTG ChordRel

namespace SKTG

/-- Exchange the two marks of each of the chords numbered in `T`. -/
def flipMark (T : Finset ℕ) : Mark → Mark
  | Mark.over c => if c ∈ T then Mark.under c else Mark.over c
  | Mark.under c => if c ∈ T then Mark.over c else Mark.under c
  | Mark.wen => Mark.wen

end SKTG

namespace ChordSpace

variable (K : Type*) [Field K]

/-- An operation with one input on the classes of chord diagrams. -/
noncomputable def aux (i : Op₁) : Raw K →ₗ[K] Raw K :=
  (ChordRel K).mapQ (ChordRel K) (unaryLin K i) (le_comap_unaryLin i)

/-- With a first input fixed, an operation with two inputs respects the relations. -/
theorem binaryLin_mem_compatibleMaps (j : Op₂) (x : Diag →₀ K) :
    binaryLin K j x ∈ (ChordRel K).compatibleMaps (ChordRel K) :=
  le_comap_binaryLin j x

/-- An operation with two inputs whose first input is a relation is zero on the classes. -/
theorem mapQLinear_binaryLin_eq_zero (j : Op₂) (x : Diag →₀ K) (hx : x ∈ ChordRel K) :
    (Submodule.mapQLinear (ChordRel K) (ChordRel K)).comp
      ((binaryLin K j).codRestrict ((ChordRel K).compatibleMaps (ChordRel K))
        (binaryLin_mem_compatibleMaps K j)) x = 0 := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro z
  exact (Submodule.Quotient.mk_eq_zero _).2 (le_comap_binaryLin_flip j z hx)

/-- An operation with two inputs on the classes of chord diagrams, linear in both. -/
noncomputable def bin (j : Op₂) : Raw K →ₗ[K] Raw K →ₗ[K] Raw K :=
  (ChordRel K).liftQ
    ((Submodule.mapQLinear (ChordRel K) (ChordRel K)).comp
      ((binaryLin K j).codRestrict ((ChordRel K).compatibleMaps (ChordRel K))
        (binaryLin_mem_compatibleMaps K j)))
    (fun x hx => LinearMap.mem_ker.2 (mapQLinear_binaryLin_eq_zero K j x hx))

/-- An operation with one input on the class of a combination. -/
theorem aux_mk (i : Op₁) (x : Diag →₀ K) : aux K i (mk K x) = mk K (unaryLin K i x) :=
  rfl

/-- An operation with two inputs on the classes of two combinations. -/
theorem bin_mk (j : Op₂) (x y : Diag →₀ K) :
    bin K j (mk K x) (mk K y) = mk K (binaryLin K j x y) :=
  rfl

/-- An operation with one input on a chord diagram. -/
theorem aux_of (i : Op₁) {d : Diagram Unit} (hd : IsChordDiagram d) :
    aux K i (of K d) = mk K (chordSum K (chordUnary i d)) := by
  have e : chordSum K [(1, d)] = Finsupp.single (⟨d, hd⟩ : Diag) 1 := chordSum_singleton ⟨d, hd⟩
  rw [of, e, aux_mk]
  simp [unaryLin]

/-- An operation with two inputs on two chord diagrams. -/
theorem bin_of (j : Op₂) {a b : Diagram Unit} (ha : IsChordDiagram a) (hb : IsChordDiagram b) :
    bin K j (of K a) (of K b) = mk K (chordSum K (chordBinary j a b)) := by
  rw [of, of, show chordSum K [(1, a)] = Finsupp.single (⟨a, ha⟩ : Diag) 1 from
      chordSum_singleton ⟨a, ha⟩,
    show chordSum K [(1, b)] = Finsupp.single (⟨b, hb⟩ : Diag) 1 from chordSum_singleton ⟨b, hb⟩,
    bin_mk]
  simp [binaryLin]

end ChordSpace

namespace ChordSpace

variable (K : Type*) [Field K]

/-- The class of a list of chord diagrams with `m` chords on `s` lies in their space. -/
theorem mk_chordSum_mem {s : sKTGSig.Kind} {m : ℕ} {ts : List (ℤ × Diagram Unit)}
    (h : ∀ t ∈ ts, IsOn s t.2 ∧ t.2.chords.length = m) :
    mk K (chordSum K ts) ∈ ChordSpace K s m := by
  show (Submodule.Quotient.mk (chordSum K ts) : Classes K) ∈ _
  rw [mk_chordSum]
  refine list_sum_mem fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨t.2, (h t ht).1, (h t ht).2, rfl⟩)

/-- An operation with one input sends chord diagrams on a skeleton to chord diagrams with as
many chords on the skeleton of its output. -/
theorem aux_mem (i : Op₁ × SKTG.Kind) {m : ℕ} {x : Raw K} (h : x ∈ ChordSpace K i.2 m) :
    aux K i.1 x ∈ ChordSpace K (sKTGSig.cod (Sum.inl i)) m := by
  refine (Submodule.map_span_le _ _ _).2 ?_ (Submodule.mem_map_of_mem h)
  rintro _ ⟨d, ⟨hd, hs⟩, hm, rfl⟩
  rw [aux_of K i.1 hd]
  refine mk_chordSum_mem K fun t ht => ⟨⟨isChordDiagram_of_mem_chordUnary i.1 hd ht, ?_⟩, ?_⟩
  · rw [quot_skeleton_chordUnary i.1 hd ht, hs]
    rfl
  · rw [length_chords_of_mem_chordUnary i.1 d ht, hm]

/-- An operation with two inputs sends chord diagrams on the skeleta of its inputs to chord
diagrams on the skeleton of its output, and the numbers of chords add up. -/
theorem bin_mem (j : {j : Op₂ × SKTG.Kind × SKTG.Kind // SKTG.Applies j.1 j.2.1 j.2.2})
    {p q : ℕ} {x y : Raw K} (hx : x ∈ ChordSpace K j.1.2.1 p) (hy : y ∈ ChordSpace K j.1.2.2 q) :
    bin K j.1.1 x y ∈ ChordSpace K (sKTGSig.cod (Sum.inr j)) (p + q) := by
  refine Submodule.map₂_span_span K (bin K j.1.1) _ _ |>.le.trans (Submodule.span_le.2 ?_)
    (Submodule.apply_mem_map₂ _ hx hy)
  rintro _ ⟨_, ⟨a, ⟨ha, has⟩, hp, rfl⟩, _, ⟨b, ⟨hb, hbs⟩, hq, rfl⟩, rfl⟩
  show bin K j.1.1 (of K a) (of K b) ∈ _
  rw [bin_of K j.1.1 ha hb]
  refine mk_chordSum_mem K fun t ht => ?_
  have hf := fits_of_applies j.2 has hbs
  simp only [chordBinary, if_pos hf, List.mem_singleton] at ht
  subst ht
  refine ⟨⟨isChordDiagram_glue j.1.1 ha hb hf, ?_⟩, ?_⟩
  · rw [quot_skeleton_glue j.1.1 ha hb hf, has, hbs]
    rfl
  · rw [length_chords_glue j.1.1 ha hf, hp, hq]

/-- An operation with two inputs acts on the sequences of chord diagrams: in degree `m`, the
sum over the ways to write `m` as a sum of two degrees. -/
theorem sum_bin_mem (j : {j : Op₂ × SKTG.Kind × SKTG.Kind // SKTG.Applies j.1 j.2.1 j.2.2})
    (x y : ℕ → Raw K) (hx : ∀ m, x m ∈ ChordSpace K j.1.2.1 m)
    (hy : ∀ m, y m ∈ ChordSpace K j.1.2.2 m) (m : ℕ) :
    (∑ t ∈ Finset.antidiagonal m, bin K j.1.1 (x t.1) (y t.2)) ∈
      ChordSpace K (sKTGSig.cod (Sum.inr j)) m := by
  refine Submodule.sum_mem _ fun t ht => ?_
  have e := Finset.mem_antidiagonal.1 ht
  subst e
  exact bin_mem K j (hx t.1) (hy t.2)

end ChordSpace

/-- The algebraic structure `𝒜ᵘ` of **chord diagrams on trivalent graph skeleta**, with the
signature of `WFoamB.sKTG`. Its objects on a skeleton `s` are the sequences, indexed by the
degree `m`, of elements of the spaces of chord diagrams with `m` chords on `s`. The operations
are those induced on chord diagrams:

* the orientation switch multiplies a diagram by `-1` for every chord end on the edge;
* the unzip sends a diagram to the sum of the ways to move each chord end of the edge to one
  of its two copies;
* the insertion, the disjoint union and the two stick-ons act on the diagrams, and the degrees
  add: the term of degree `m` is the sum over `p + q = m` of the operation on the terms of
  degrees `p` and `q`.

See more: bar-natan-dancso-w-knotted-ii p.48
See more: bar-natan-dancso-w-knotted-ii p.49
Convention: an object is the sequence of its homogeneous terms (their formal sum: the degree completion), over a field K; the orientation switch also changes vertex signs as on skeleta; as in sKTG, a switch or unzip of an absent edge, or an unzip not allowed (also: unmatched directions), is the identity. -/
noncomputable def Au (K : Type*) [Field K] : AlgStructure sKTGSig where
  Obj s := ∀ m, ChordSpace K s m
  op
    | Sum.inl i, x => fun m =>
      ⟨ChordSpace.aux K i.1 (x ⟨0, Nat.zero_lt_one⟩ m).1,
        ChordSpace.aux_mem K i (x ⟨0, Nat.zero_lt_one⟩ m).2⟩
    | Sum.inr j, x => fun m =>
      ⟨∑ t ∈ Finset.antidiagonal m, ChordSpace.bin K j.1.1
          (x ⟨0, Nat.zero_lt_two⟩ t.1).1 (x ⟨1, Nat.one_lt_two⟩ t.2).1,
        ChordSpace.sum_bin_mem K j (fun m => (x ⟨0, Nat.zero_lt_two⟩ m).1)
          (fun m => (x ⟨1, Nat.one_lt_two⟩ m).1) (fun m => (x ⟨0, Nat.zero_lt_two⟩ m).2)
          (fun m => (x ⟨1, Nat.one_lt_two⟩ m).2) m⟩

/-! ### Expansions -/

namespace IsHomomorphicExpansionU

/-- The diagram obtained from `d` when the crossings numbered in `T` are switched: the over
and the under passage of each of them are exchanged and its sign changes. -/
def resolve (d : Diagram Bool) (T : Finset ℕ) : Diagram Bool :=
  (d.mapMarks (flipMark T)).setChords
    (d.chords.zipIdx.map fun a => if a.2 ∈ T then !a.1 else a.1)

/-- The chord diagram of the crossings numbered in `S` of the diagram `d`: every crossing in
`S` becomes a chord that joins its two passages, and the other crossings are removed. -/
def chords (d : Diagram Bool) (S : Finset ℕ) : Diagram Unit :=
  (d.removeChords ((List.range d.chords.length).filter fun c => c ∉ S)).mapChords fun _ => ()

/-- The diagrams with `m` double points on the skeleton `α`: a valid Gauss diagram `d`
together with a set of `m` of its crossings, the double points, such that every diagram
obtained from `d` by switching some crossings is a knotted graph with skeleton `α`. -/
def Singular (m : ℕ) (α : SKTG.Skeleton) : Type :=
  {g : Diagram Bool × Finset ℕ // g.1.Valid ∧ g.2 ⊆ Finset.range g.1.chords.length ∧
    g.2.card = m ∧ ∀ T : Finset ℕ, IsGen (Quot.mk _ (resolve g.1 T)) ∧
      Class.skeleton (Quot.mk _ (resolve g.1 T) : Class) = α}

/-- Switching no crossing changes nothing. -/
theorem resolve_empty (d : Diagram Bool) : resolve d ∅ = d := by
  have e : flipMark ∅ = id := funext fun x => by
    rcases ArrowFlow.mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl <;> rfl
  simp [resolve, e, Diagram.mapMarks, setStrands, setLoops, setChords, mk_eta]

/-- The chord diagram of a diagram with `m` double points on the skeleton `α` is a chord
diagram with `m` chords on `α`. -/
theorem Singular.isOn {m : ℕ} {α : sKTGSig.Kind} (g : Singular m α.1) :
    ChordSpace.IsOn α (chords g.1.1 g.1.2) ∧ (chords g.1.1 g.1.2).chords.length = m := by
  obtain ⟨⟨d, S⟩, hv, hS, hm, hT⟩ := g
  have hsk : skeletonOf d = α.1 := by
    have h := (hT ∅).2
    rw [resolve_empty] at h
    exact h
  obtain ⟨hc, hw, he⟩ := of_skeleton_isChordSkeleton hv (hsk ▸ exists_on_kind α)
  obtain ⟨h1, h2, h3⟩ := isChordDiagram_removeChords hv hc hw he
    ((List.range d.chords.length).filter fun c => c ∉ S)
  refine ⟨⟨h1, ?_⟩, ?_⟩
  · show Quot.mk _ (((d.removeChords _).mapChords fun _ => ()).skeleton : Diagram Unit) = α.1
    rw [h2, ← hsk]
    show _ = Quot.mk _ (d.proper.skeleton : Diagram Unit)
    rw [proper_eq hv]
  · refine h3.trans ?_
    rw [← hm, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext c
    have hS' : ∀ x ∈ S, x < d.chords.length := fun x hx => Finset.mem_range.1 (hS hx)
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => by_contra fun hc => h.2 ⟨h.1, hc⟩, fun h => ⟨hS' c h, fun h' => h'.2 h⟩⟩

/-- The combination of knotted graphs that a diagram with `m` double points stands for: every
double point is replaced by the difference of a positive and a negative crossing, so that the
diagram becomes the sum over all sets `T` of double points of the diagram in which the
double points of `T` are switched, with the product of the signs that the `m` double points
have in that diagram as coefficient. -/
noncomputable def resolution (K : Type*) [Field K] (m : ℕ) (α : SKTG.Skeleton)
    (g : Singular m α) : {x : Class // IsGen x ∧ x.skeleton = α} →₀ K :=
  ∑ T ∈ g.1.2.powerset,
    Finsupp.single ⟨Quot.mk _ (resolve g.1.1 T), g.2.2.2.2 T⟩
      (∏ c ∈ g.1.2, if sgn (resolve g.1.1 T) c then (1 : K) else -1)

/-- The element of `𝒜ᵘ` of a diagram with `m` double points: the class of its chord diagram. -/
noncomputable def symbol (K : Type*) [Field K] (m : ℕ) (α : sKTGSig.Kind)
    (g : Singular m α.1) : ChordSpace K α m :=
  ⟨ChordSpace.of K (chords g.1.1 g.1.2),
    Submodule.subset_span ⟨_, g.isOn.1, g.isOn.2, rfl⟩⟩

end IsHomomorphicExpansionU

/-- A **homomorphic expansion of signed knotted trivalent graphs** `Zᵘ : sKTG → 𝒜ᵘ`: maps
from the graphs of each skeleton to the sequences, by degree, of chord diagrams on that
skeleton, such that

* `Zᵘ` is an `A`-expansion for `A` the chord diagrams (`AlgStructure.IsAExpansion`). The
  projection `π` from the chord diagrams with `m` chords to the piece `Iᵐ / Iᵐ⁺¹` of the
  associated graded structure is linear and surjective and is the one that reads a chord as a
  double point: for a diagram with `m` double points, all of whose resolutions are graphs with
  one skeleton, the combination of graphs in which each double point becomes a positive crossing
  minus a negative crossing lies in `Iᵐ`, and `π` sends the chord diagram of the double points,
  with `m` chords joining their two passages, to its class. On `Iᵐ` the linear extension of
  `Zᵘ` vanishes below degree `m`, and its term of degree `m` inverts `π`: it is `a` whenever
  `π a` is the class of the argument.
* `Zᵘ` is homomorphic: it commutes with every orientation switch, unzip, insertion, disjoint
  union and stick-on.

See more: bar-natan-dancso-w-knotted-ii p.49
See more: bar-natan-dancso-w-knotted-ii p.10
See more: bar-natan-dancso-w-knotted-ii p.11
Convention: the value of Zᵘ on a graph is the sequence of its terms by degree, in the field K; a chord stands for a double point, a positive crossing minus a negative crossing; I is the augmentation ideal: the combinations of graphs of one skeleton whose coefficients add up to zero. -/
def IsHomomorphicExpansionU (K : Type*) [Field K]
    (Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m) : Prop :=
  (∃ π : ∀ m α, ChordSpace K α m →ₗ[K] sKTG.GradPiece K m α,
      (∀ m α (g : IsHomomorphicExpansionU.Singular m α.1),
        ∃ h : IsHomomorphicExpansionU.resolution K m α.1 g ∈ sKTG.augSubmodule K m α,
          π m α (IsHomomorphicExpansionU.symbol K m α g) = sKTG.gradMk K m α ⟨_, h⟩) ∧
      AlgStructure.IsAExpansion sKTG K π Z) ∧
    AlgStructure.IsHom sKTG (Au K) Z

end WFoamB
