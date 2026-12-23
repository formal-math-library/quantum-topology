import Canon.WFoam.ArrowDiagram
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-!
# The space of arrow diagrams on foam skeleta

The structures `𝒜ˢʷ` of arrow diagrams on the skeleta of w-tangled foams and of orientable
w-tangled foams of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*,
Sections 4.3 and 4.6: formal combinations of arrow diagrams on foam skeleta modulo the
relations 4T, TC, RI, VI, CP (and FR, W², CW, TV when the skeleta carry wens), with the
operations induced by the circuit algebra operations, the orientation switches, the unzips,
the deletions of long strands and wenjugation.

## Main definitions

* `WFoamB.ArrowSpace K o s m`: the space of arrow diagrams with `m` arrows on the foam
  skeleton `s`, with wens (`o = false`) or without the wen relations (`o = true`).
* `WFoamB.Asw K`, `WFoamB.Aswo K`: the algebraic structures of these spaces, with the
  signatures of `WFoamB.wTF` and `WFoamB.wTFo`; an object of kind `s` is a sequence of elements
  of the spaces on `s`, one of every degree.
-/

namespace WFoamB

open Diagram

/-- The combinations of arrow diagrams that are zero in the space of arrow diagrams: the
smallest subspace that contains the relations and is stable under disjoint union with any
valid diagram on either side, under the action of every wiring diagram and under every
auxiliary operation, all of them taken on valid diagrams only. -/
noncomputable def ArrowSpace.ideal (K : Type*) [Field K] (o : Bool) :
    Submodule K (Diagram Unit →₀ K) :=
  sInf {N | ArrowRel K o ⊆ N ∧ ArrowSpace.Stable K N}

/-- The formal combinations of diagrams, of all shapes and with any number of arrows, modulo
the relations 4T, TC, RI, VI and CP and, when `o` is `false` (skeleta with wens), the
relations FR, W², CW and TV. The relations are applied anywhere in a valid diagram, inside
any composite of the circuit algebra operations and the auxiliary operations on valid
diagrams: the subspace divided out is the smallest one that contains the relations and is
stable under disjoint union with any valid diagram, under the action of every wiring diagram
and under every auxiliary operation. The spaces of arrow diagrams on the foam skeleta are
subspaces of this space. -/
abbrev ArrowSpace.Raw (K : Type*) [Field K] (o : Bool) : Type _ :=
  (Diagram Unit →₀ K) ⧸ ArrowSpace.ideal K o

namespace ArrowSpace

/-- The quotient map from formal combinations of arrow diagrams onto the space of arrow
diagrams. -/
noncomputable def mk (K : Type*) [Field K] (o : Bool) : (Diagram Unit →₀ K) →ₗ[K] Raw K o :=
  (ideal K o).mkQ

/-- The class of an arrow diagram in the space of arrow diagrams. -/
noncomputable def of (K : Type*) [Field K] (o : Bool) (d : Diagram Unit) : Raw K o :=
  mk K o (Finsupp.single d 1)

variable (K : Type*) [Field K] (o : Bool)

/-- The relations lie in the subspace that is divided out. -/
theorem subset_ideal : ArrowRel K o ⊆ ideal K o := by
  intro r hr
  unfold ideal
  rw [SetLike.mem_coe, Submodule.mem_sInf]
  exact fun N hN => hN.1 hr

/-- The subspace that is divided out is stable under the auxiliary operations. -/
theorem ideal_aux (i : (End ⊕ End ⊕ End) ⊕ Unit) :
    ideal K o ≤ (ideal K o).comap (auxLin K i) := by
  intro x hx
  rw [Submodule.mem_comap]
  unfold ideal at hx ⊢
  rw [Submodule.mem_sInf] at hx ⊢
  exact fun N hN => hN.2.2.2.2 i x (hx N hN)

/-- The subspace that is divided out is stable under the action of wiring diagrams. -/
theorem ideal_rewire {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out) :
    ideal K o ≤ (ideal K o).comap (rewireLin K W) := by
  intro x hx
  rw [Submodule.mem_comap]
  unfold ideal at hx ⊢
  rw [Submodule.mem_sInf] at hx ⊢
  exact fun N hN => hN.2.2.2.1 ins out W x (hx N hN)

/-- The subspace that is divided out is stable under disjoint union with any combination of
diagrams on the left. -/
theorem ideal_juxt_right (x : Diagram Unit →₀ K) :
    ideal K o ≤ (ideal K o).comap (juxtLin K x) := by
  intro y hy
  rw [Submodule.mem_comap]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hf hg
  | single a r =>
    have h : juxtLin K (Finsupp.single a r) y = r • juxtLin K (Finsupp.single a 1) y := by
      rw [← LinearMap.smul_apply, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h]
    refine Submodule.smul_mem _ r ?_
    unfold ideal at hy ⊢
    rw [Submodule.mem_sInf] at hy ⊢
    exact fun N hN => hN.2.1 a y (hy N hN)

/-- The subspace that is divided out is stable under disjoint union with any combination of
diagrams on the right. -/
theorem ideal_juxt_left (y : Diagram Unit →₀ K) :
    ideal K o ≤ (ideal K o).comap ((juxtLin K).flip y) := by
  intro x hx
  rw [Submodule.mem_comap]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hf hg
  | single a r =>
    have h : (juxtLin K).flip (Finsupp.single a r) x =
        r • (juxtLin K).flip (Finsupp.single a 1) x := by
      rw [← LinearMap.smul_apply, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h]
    refine Submodule.smul_mem _ r ?_
    unfold ideal at hx ⊢
    rw [Submodule.mem_sInf] at hx ⊢
    exact fun N hN => hN.2.2.1 a x (hx N hN)

/-- An auxiliary operation on the space of arrow diagrams: the orientation switch
(`Sum.inl (Sum.inl ε)`), which multiplies a diagram by `-1` for every arrow end on the edge;
the unzip (`Sum.inl (Sum.inr (Sum.inl ε))`), which sends every arrow end on the edge to the
sum of its two lifts; the deletion of a long strand (`Sum.inl (Sum.inr (Sum.inr ε))`), which
kills the diagrams with an arrow end on the strand; and wenjugation (`Sum.inr ()`), which
multiplies a diagram by `-1` for every arrow tail. -/
noncomputable def aux (i : (End ⊕ End ⊕ End) ⊕ Unit) : Raw K o →ₗ[K] Raw K o :=
  (ideal K o).mapQ (ideal K o) (auxLin K i) (ideal_aux K o i)

/-- The action of a wiring diagram on the space of arrow diagrams. -/
noncomputable def rewire {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out) :
    Raw K o →ₗ[K] Raw K o :=
  (ideal K o).mapQ (ideal K o) (rewireLin K W) (ideal_rewire K o W)

/-- Disjoint union with a combination of diagrams on the left respects the relations. -/
theorem juxtLin_mem_compatibleMaps (x : Diagram Unit →₀ K) :
    juxtLin K x ∈ (ideal K o).compatibleMaps (ideal K o) :=
  ideal_juxt_right K o x

/-- Disjoint union with a combination of diagrams that is zero in the space of arrow
diagrams gives the zero map. -/
theorem mapQLinear_juxtLin_eq_zero (x : Diagram Unit →₀ K) (hx : x ∈ ideal K o) :
    (Submodule.mapQLinear (ideal K o) (ideal K o)).comp
      ((juxtLin K).codRestrict ((ideal K o).compatibleMaps (ideal K o))
        (juxtLin_mem_compatibleMaps K o)) x = 0 := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro z
  have h := ideal_juxt_left K o z hx
  rw [Submodule.mem_comap, LinearMap.flip_apply] at h
  exact (Submodule.Quotient.mk_eq_zero _).2 h

/-- The disjoint union on the space of arrow diagrams, linear in both arguments. -/
noncomputable def juxt : Raw K o →ₗ[K] Raw K o →ₗ[K] Raw K o :=
  (ideal K o).liftQ
    ((Submodule.mapQLinear (ideal K o) (ideal K o)).comp
      ((juxtLin K).codRestrict ((ideal K o).compatibleMaps (ideal K o))
        (juxtLin_mem_compatibleMaps K o)))
    (fun x hx => LinearMap.mem_ker.2 (mapQLinear_juxtLin_eq_zero K o x hx))

/-- The disjoint union of a list of elements of the space of arrow diagrams, the first one
numbered first. -/
noncomputable def juxtAll (l : List (Raw K o)) : Raw K o :=
  l.foldr (fun x y => juxt K o x y) (of K o Diagram.empty)

/-- The action of a wiring diagram on a family of sequences of elements of the space of
arrow diagrams, one sequence for each input: in degree `m`, the sum over all ways to write
`m` as a sum of degrees, one for each input, of the action of the wiring diagram on the
disjoint union of the terms of these degrees. -/
noncomputable def wire {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out)
    {n : ℕ} (x : Fin n → ℕ → Raw K o) (m : ℕ) : Raw K o :=
  ∑ t ∈ Finset.Nat.antidiagonalTuple n m,
    rewire K o W (juxtAll K o (List.ofFn fun i => x i (t i)))

/-- The action of a wiring diagram on the class of a combination of diagrams. -/
theorem rewire_mk {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out)
    (x : Diagram Unit →₀ K) : rewire K o W (mk K o x) = mk K o (rewireLin K W x) :=
  rfl

/-- An auxiliary operation on the class of a combination of diagrams. -/
theorem aux_mk (i : (End ⊕ End ⊕ End) ⊕ Unit) (x : Diagram Unit →₀ K) :
    aux K o i (mk K o x) = mk K o (auxLin K i x) :=
  rfl

/-- The disjoint union of the classes of two combinations of diagrams. -/
theorem juxt_mk (x y : Diagram Unit →₀ K) :
    juxt K o (mk K o x) (mk K o y) = mk K o (juxtLin K x y) :=
  rfl

/-- The disjoint union of the classes of a list of combinations of diagrams. -/
theorem juxtAll_map_mk (l : List (Diagram Unit →₀ K)) :
    juxtAll K o (l.map (mk K o)) =
      mk K o (l.foldr (fun x z => juxtLin K x z) (Finsupp.single Diagram.empty 1)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change juxt K o (mk K o x) (juxtAll K o (l.map (mk K o))) = _
    rw [ih, juxt_mk]
    rfl

end ArrowSpace

section Part

variable (K : Type*) [Field K] {S γ κ : Type} (k : γ → S) (G : γ → Diagram Bool)
  (W : (Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) → List S → S)
  (U : κ → S → S) (a : κ → (End ⊕ End ⊕ End) ⊕ Unit)

open ArrowSpace

/-- The formal combinations of the arrow diagrams with `m` arrows on the skeleton `s`: the
smallest family of subspaces of the formal combinations of diagrams, indexed by the skeleton
and the number of arrows, that contains the generators and is closed under the operations.
Here `k g` is the skeleton of the generator `g` of the foams, whose diagram is `G g`, and `W`
and `U` give the skeleton of the output of a wiring diagram and of an auxiliary operation.
The generators are the generators of the foams with their crossings turned into arrows, the
tail on the over strand, each on its skeleton and of degree the number of its crossings: the
single arrow on the skeleton of a crossing, of degree `1`, and the vertices, the cap and the
wen, of degree `0`. A wiring diagram acts on the disjoint union of its inputs, the first one
numbered first, and the numbers of arrows add up; the auxiliary operation `i` acts as the
operation `a i` on arrow diagrams and keeps the number of arrows. -/
noncomputable def ArrowSpace.combOn (s : S) (m : ℕ) : Submodule K (Diagram Unit →₀ K) :=
  sInf {N | ∃ P : S → ℕ → Submodule K (Diagram Unit →₀ K),
    (∀ g, Finsupp.single ((G g).mapChords fun _ => ()) 1 ∈ P (k g) (G g).chords.length) ∧
    (∀ (D : Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) (l : List S)
      (t : Fin l.length → ℕ) (y : Fin l.length → Diagram Unit →₀ K),
      (∀ i, y i ∈ P (l.get i) (t i)) →
        rewireLin K D.2.2 ((List.ofFn y).foldr (fun x z => juxtLin K x z)
          (Finsupp.single Diagram.empty 1)) ∈ P (W D l) (∑ i, t i)) ∧
    (∀ (i : κ) (s : S) (m : ℕ), ∀ y ∈ P s m, auxLin K (a i) y ∈ P (U i s) m) ∧ N = P s m}

namespace ArrowSpace

variable {K k G W U a}

/-- A combination of diagrams is one of arrow diagrams with `m` arrows on `s` exactly when it
lies in the corresponding member of every family of subspaces that contains the generators
and is closed under the operations. -/
theorem mem_combOn_iff {s : S} {m : ℕ} {x : Diagram Unit →₀ K} :
    x ∈ combOn K k G W U a s m ↔ ∀ P : S → ℕ → Submodule K (Diagram Unit →₀ K),
      (∀ g, Finsupp.single ((G g).mapChords fun _ => ()) 1 ∈ P (k g) (G g).chords.length) →
      (∀ (D : Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out)
        (l : List S) (t : Fin l.length → ℕ) (y : Fin l.length → Diagram Unit →₀ K),
        (∀ i, y i ∈ P (l.get i) (t i)) →
          rewireLin K D.2.2 ((List.ofFn y).foldr (fun x z => juxtLin K x z)
            (Finsupp.single Diagram.empty 1)) ∈ P (W D l) (∑ i, t i)) →
      (∀ (i : κ) (s : S) (m : ℕ), ∀ y ∈ P s m, auxLin K (a i) y ∈ P (U i s) m) → x ∈ P s m := by
  unfold combOn
  rw [Submodule.mem_sInf]
  constructor
  · exact fun h P h1 h2 h3 => h _ ⟨P, h1, h2, h3, rfl⟩
  · rintro h N ⟨P, h1, h2, h3, rfl⟩
    exact h P h1 h2 h3

variable (K k G W U a)

/-- The generators are arrow diagrams on their skeleta. -/
theorem gen_mem_combOn (g : γ) :
    Finsupp.single ((G g).mapChords fun _ => ()) 1 ∈
      combOn K k G W U a (k g) (G g).chords.length :=
  mem_combOn_iff.2 fun _ h1 _ _ => h1 g

/-- A wiring diagram sends arrow diagrams on the skeleta of its inputs to arrow diagrams on
the skeleton of its output, and the numbers of arrows add up. -/
theorem rewireLin_mem_combOn
    (D : Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) (l : List S)
    (t : Fin l.length → ℕ) (y : Fin l.length → Diagram Unit →₀ K)
    (h : ∀ i, y i ∈ combOn K k G W U a (l.get i) (t i)) :
    rewireLin K D.2.2 ((List.ofFn y).foldr (fun x z => juxtLin K x z)
      (Finsupp.single Diagram.empty 1)) ∈ combOn K k G W U a (W D l) (∑ i, t i) :=
  mem_combOn_iff.2 fun P h1 h2 h3 =>
    h2 D l t y fun i => mem_combOn_iff.1 (h i) P h1 h2 h3

/-- An auxiliary operation sends arrow diagrams on a skeleton to arrow diagrams with the
same number of arrows on the skeleton of its output. -/
theorem auxLin_mem_combOn (i : κ) {s : S} {m : ℕ} {y : Diagram Unit →₀ K}
    (h : y ∈ combOn K k G W U a s m) : auxLin K (a i) y ∈ combOn K k G W U a (U i s) m :=
  mem_combOn_iff.2 fun P h1 h2 h3 => h3 i s m y (mem_combOn_iff.1 h P h1 h2 h3)

/-- The action of a wiring diagram on sequences of classes of arrow diagrams, the terms of
degree `m` with `m` arrows, has in degree `m` the class of a combination of arrow diagrams
with `m` arrows on the skeleton of the output. -/
theorem wire_mem_map_combOn (o : Bool)
    (D : Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) (l : List S)
    (x : Fin l.length → ℕ → Raw K o)
    (h : ∀ i m, x i m ∈ (combOn K k G W U a (l.get i) m).map (mk K o)) (m : ℕ) :
    wire K o D.2.2 x m ∈ (combOn K k G W U a (W D l) m).map (mk K o) := by
  refine Submodule.sum_mem _ fun t ht => ?_
  have e := Finset.Nat.mem_antidiagonalTuple.1 ht
  subst e
  choose y hy hxy using fun i => Submodule.mem_map.1 (h i (t i))
  have e : (List.ofFn fun i => x i (t i)) = (List.ofFn y).map (mk K o) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => (hxy i).symm)
  rw [e, juxtAll_map_mk, rewire_mk]
  exact Submodule.mem_map_of_mem (rewireLin_mem_combOn K k G W U a D l t y hy)

/-- An auxiliary operation sends the class of a combination of arrow diagrams with `m` arrows
on a skeleton to such a class on the skeleton of its output. -/
theorem aux_mem_map_combOn (o : Bool) (i : κ) {s : S} {m : ℕ} {x : Raw K o}
    (h : x ∈ (combOn K k G W U a s m).map (mk K o)) :
    aux K o (a i) x ∈ (combOn K k G W U a (U i s) m).map (mk K o) := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 h
  rw [aux_mk]
  exact Submodule.mem_map_of_mem (auxLin_mem_combOn K k G W U a i hy)

end ArrowSpace

end Part

/-- The signature of the w-tangled foams (`o = false`) or of the orientable w-tangled foams
(`o = true`). -/
abbrev foamSig : Bool → AlgSignature
  | false => skeletonSig
  | true => oSkeletonSig

/-- The subspace of the classes, modulo the relations, of the formal combinations of the
arrow diagrams with `m` arrows on the skeleton `s` of a w-tangled foam (`o = false`) or of an
orientable w-tangled foam (`o = true`): the generators are the generators of the foams with
their crossings turned into arrows, each on its skeleton, and the operations are the wiring
diagrams, the orientation switches, the unzips, the deletions of long strands and, for
orientable foams, wenjugation, each with the skeleton of its output in the signature of the
foams. -/
noncomputable def ArrowSpace.part (K : Type*) [Field K] :
    ∀ (o : Bool), (foamSig o).Kind → ℕ → Submodule K (ArrowSpace.Raw K o)
  | false, s, m =>
    (ArrowSpace.combOn K (fun g => (wTF.gen g).1) foamGen
      (fun D l => skeletonSig.cod
        (@Sum.inl (_ × List skeletonSig.Kind) ((End ⊕ End ⊕ End) × skeletonSig.Kind) (D, l)))
      (fun i s => skeletonSig.cod
        (@Sum.inr ((Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) ×
          List skeletonSig.Kind) (_ × skeletonSig.Kind) (i, s)))
      Sum.inl s m).map (ArrowSpace.mk K false)
  | true, s, m =>
    (ArrowSpace.combOn K (fun g => (wTFo.gen g).1) (fun g => foamGen (Sum.inl g))
      (fun D l => oSkeletonSig.cod
        (@Sum.inl (_ × List oSkeletonSig.Kind) (((End ⊕ End ⊕ End) ⊕ Unit) × oSkeletonSig.Kind)
          (D, l)))
      (fun i s => oSkeletonSig.cod
        (@Sum.inr ((Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) ×
          List oSkeletonSig.Kind) (_ × oSkeletonSig.Kind) (i, s)))
      id s m).map (ArrowSpace.mk K true)

noncomputable section

/-- The space `𝒜ˢʷ(s)` of **arrow diagrams on the foam skeleton `s`**, in degree `m`: the
formal combinations of the arrow diagrams with `m` arrows on `s`, modulo the relations 4T,
TC, RI, VI and CP and, when `o` is `false` (skeleta with wens), the relations FR, W², CW and
TV. For `o = true` these are the arrow diagrams for orientable w-tangled foams. The arrow
diagrams on foam skeleta are those generated, as a circuit algebra with auxiliary
operations, by the single arrow, of degree `1`, and the skeleton features, of degree `0`:
the vertices, the cap and, when `o` is `false`, the wen; the operations are the wiring
diagrams, under which the degrees add up, and the orientation switches, the unzips, the
deletions of long strands and, when `o` is `true`, wenjugation, which keep the degree. The
relations are applied anywhere in a diagram, inside any composite of the operations.

See more: bar-natan-dancso-w-knotted-ii p.37
See more: bar-natan-dancso-w-knotted-ii p.38
See more: bar-natan-dancso-w-knotted-ii p.47
Convention: over a field K; the space is the image of the combinations of arrow diagrams with m arrows on s in the quotient of combinations of diagrams of all shapes by the relations, closed under all operations on valid diagrams (a tuple that is no valid diagram goes to zero); wenjugation is a sign by degree. -/
def ArrowSpace (K : Type*) [Field K] (o : Bool) (s : (foamSig o).Kind) (m : ℕ) : Type _ :=
  ArrowSpace.part K o s m

/-- The additive group of the space of arrow diagrams on a skeleton, in each degree. -/
instance ArrowSpace.addCommGroup (K : Type*) [Field K] (o : Bool) (s : (foamSig o).Kind)
    (m : ℕ) : AddCommGroup (ArrowSpace K o s m) :=
  Submodule.addCommGroup (ArrowSpace.part K o s m)

/-- The vector space structure of the space of arrow diagrams on a skeleton, in each
degree. -/
instance ArrowSpace.module (K : Type*) [Field K] (o : Bool) (s : (foamSig o).Kind) (m : ℕ) :
    Module K (ArrowSpace K o s m) :=
  Submodule.module (ArrowSpace.part K o s m)

/-- The additive group of the space of arrow diagrams on a skeleton that is given as the
first component of the signature, as the skeleta of the generators are. -/
instance ArrowSpace.addCommGroupFst (K : Type*) [Field K] (o : Bool) (s : (foamSig o).1)
    (m : ℕ) : AddCommGroup (ArrowSpace K o s m) :=
  inferInstanceAs (AddCommGroup (ArrowSpace.part K o s m))

/-- The vector space structure of the space of arrow diagrams on a skeleton that is given as
the first component of the signature. -/
instance ArrowSpace.moduleFst (K : Type*) [Field K] (o : Bool) (s : (foamSig o).1) (m : ℕ) :
    Module K (ArrowSpace K o s m) :=
  inferInstanceAs (Module K (ArrowSpace.part K o s m))

end

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- A wiring diagram acts on the sequences of arrow diagrams on the skeleta of w-tangled
foams, degree by degree, with values on the skeleton of the output. -/
theorem wire_mem_part_false
    (D : (Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) ×
      List skeletonSig.Kind)
    (x : ∀ i : Fin D.2.length, ∀ m, ArrowSpace K false (D.2.get i) m) (m : ℕ) :
    wire K false D.1.2.2 (fun i m => (x i m).1) m ∈
      part K false (skeletonSig.cod (Sum.inl D)) m :=
  wire_mem_map_combOn K _ _ _ _ _ false D.1 D.2 _ (fun i m => (x i m).2) m

/-- An auxiliary operation of the w-tangled foams acts on the arrow diagrams on a skeleton,
with values on the skeleton of the output and of the same degree. -/
theorem aux_mem_part_false (i : (End ⊕ End ⊕ End) × skeletonSig.Kind) {m : ℕ}
    (x : ArrowSpace K false i.2 m) :
    aux K false (Sum.inl i.1) x.1 ∈ part K false (skeletonSig.cod (Sum.inr i)) m :=
  aux_mem_map_combOn K _ _ _ _ Sum.inl false i.1 x.2

/-- A wiring diagram acts on the sequences of arrow diagrams on the skeleta of orientable
w-tangled foams, degree by degree, with values on the skeleton of the output. -/
theorem wire_mem_part_true
    (D : (Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) ×
      List oSkeletonSig.Kind)
    (x : ∀ i : Fin D.2.length, ∀ m, ArrowSpace K true (D.2.get i) m) (m : ℕ) :
    wire K true D.1.2.2 (fun i m => (x i m).1) m ∈
      part K true (oSkeletonSig.cod (Sum.inl D)) m :=
  wire_mem_map_combOn K _ _ _ _ _ true D.1 D.2 _ (fun i m => (x i m).2) m

/-- An auxiliary operation of the orientable w-tangled foams acts on the arrow diagrams on a
skeleton, with values on the skeleton of the output and of the same degree. -/
theorem aux_mem_part_true (i : ((End ⊕ End ⊕ End) ⊕ Unit) × oSkeletonSig.Kind) {m : ℕ}
    (x : ArrowSpace K true i.2 m) :
    aux K true i.1 x.1 ∈ part K true (oSkeletonSig.cod (Sum.inr i)) m :=
  aux_mem_map_combOn K _ _ _ _ id true i.1 x.2

end ArrowSpace

/-- The algebraic structure `𝒜ˢʷ` of **arrow diagrams on the skeleta of w-tangled foams**,
with the signature of `WFoamB.wTF`: the structure that the source presents as associated
graded to the w-tangled foams. Its objects on a skeleton `s` are the sequences, indexed by
the degree `m`, of elements of the spaces of arrow diagrams with `m` arrows on `s`, with wens
and the relations 4T, TC, RI, VI, CP, FR, W², CW and TV. A wiring diagram acts on the disjoint
union of its inputs, degree by degree, and the auxiliary operations are those induced on arrow diagrams: the
orientation switch multiplies a diagram by `-1` for every arrow end on the edge, the unzip
sends every arrow end on the edge to the sum of its two lifts, the deletion of a long strand
kills the diagrams with an arrow end on it. The relations are taken closed under the
operations, and this closure is their linear span: it adds nothing to the relations applied
in a diagram.

See more: bar-natan-dancso-w-knotted-ii p.37
See more: bar-natan-dancso-w-knotted-ii p.38
See more: bar-natan-dancso-w-knotted-ii p.36
See more: bar-natan-dancso-w-knotted-ii p.37
See more: bar-natan-dancso-w-knotted-ii p.39
Convention: degree completion, over a field K; the relations' closure is proved to be their span; an edge is named by an end; a wen on an unzipped edge goes to both copies, as if moved off (p.37); off the source's domain wiring is disjoint union, an auxiliary operation the identity, invalid tuples zero. -/
noncomputable def Asw (K : Type*) [Field K] : AlgStructure skeletonSig where
  Obj s := ∀ m, ArrowSpace K false s m
  op
    | Sum.inl D, x => fun m =>
      ⟨ArrowSpace.wire K false D.1.2.2 (fun i m => (x i m).1) m,
        ArrowSpace.wire_mem_part_false K D x m⟩
    | Sum.inr i, x => fun m =>
      ⟨ArrowSpace.aux K false (Sum.inl i.1) (x ⟨0, Nat.zero_lt_one⟩ m).1,
        ArrowSpace.aux_mem_part_false K i (x ⟨0, Nat.zero_lt_one⟩ m)⟩

/-- The algebraic structure `𝒜ˢʷ` of **arrow diagrams on the skeleta of orientable w-tangled
foams**, with the signature of `WFoamB.wTFo`: the structure that the source presents as
associated graded to the orientable w-tangled foams. Its objects on a skeleton `s` are the
sequences, indexed by the degree `m`, of elements of the spaces of arrow diagrams with `m`
arrows on `s`, with the relations 4T, TC, RI, VI and CP. A wiring diagram acts on the disjoint union of its inputs,
degree by degree; the orientation switch, the unzip and the deletion of a long strand act as
on arrow diagrams with wens, and wenjugation multiplies a diagram by `-1` for every arrow
tail. The relations are taken closed under the operations, and this closure is their linear
span: it adds nothing to the relations applied in a diagram.

See more: bar-natan-dancso-w-knotted-ii p.47
See more: bar-natan-dancso-w-knotted-ii p.39
Convention: an object is the sequence of its homogeneous terms (the degree completion), over a field K; wenjugation exchanges the two types of vertices; where the source gives no value a wiring diagram acts as disjoint union, an auxiliary operation as the identity; a tuple that is no valid diagram goes to zero. -/
noncomputable def Aswo (K : Type*) [Field K] : AlgStructure oSkeletonSig where
  Obj s := ∀ m, ArrowSpace K true s m
  op
    | Sum.inl D, x => fun m =>
      ⟨ArrowSpace.wire K true D.1.2.2 (fun i m => (x i m).1) m,
        ArrowSpace.wire_mem_part_true K D x m⟩
    | Sum.inr i, x => fun m =>
      ⟨ArrowSpace.aux K true i.1 (x ⟨0, Nat.zero_lt_one⟩ m).1,
        ArrowSpace.aux_mem_part_true K i (x ⟨0, Nat.zero_lt_one⟩ m)⟩

end WFoamB
