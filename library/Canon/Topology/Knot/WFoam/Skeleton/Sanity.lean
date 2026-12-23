import Canon.Lemmas.CircuitAlgebra.Weight
import Canon.Topology.Knot.WFoam.Skeleton

/-!
# Tests for the circuit algebra of skeleta

The tests count the strands at a vertex and the generators, read the wirings of the bare strand
and of the two strands side by side off the free directed circuit algebra, check that the
relations `W²`, `CW` and `TV` hold among skeleta, and show by two invariants that they identify
no more than they should: the number of vertices with given strand directions, and, where there
is no cap, the parity of the number of wens and positive vertices.
-/

namespace WFoam.SkeletonSanity

open DirectedCircuitAlgebra

/-! ### The strands at a vertex -/

/-- The strand directions of the positive (merging) vertex: the inner and the outer strand run
in, the stem runs out. -/
def mergeDir : VertexLeg → Bool
  | .stem => false
  | .inner => true
  | .outer => true

/-- The strand directions of the negative (splitting) vertex: the stem runs in, the inner and
the outer strand run out. -/
def splitDir : VertexLeg → Bool
  | .stem => true
  | .inner => false
  | .outer => false

/-- Mixed strand directions: the stem and the inner strand run in, the outer strand runs out. -/
def mixedDir : VertexLeg → Bool
  | .stem => true
  | .inner => true
  | .outer => false

/-- A vertex has three strands. -/
theorem card_vertexLeg : Fintype.card VertexLeg = 3 :=
  rfl

/-- The three strands of a vertex can be directed in eight ways. -/
theorem card_directions : Fintype.card (VertexLeg → Bool) = 8 := by
  simp [card_vertexLeg]

/-- Two strands run into the merging vertex. -/
theorem inCount_mergeDir : inCount mergeDir = 2 :=
  rfl

/-- One strand runs into the splitting vertex. -/
theorem inCount_splitDir : inCount splitDir = 1 :=
  rfl

/-- `inCount` is the number of strands that run in. -/
theorem inCount_eq_card (d : VertexLeg → Bool) :
    inCount d = (Finset.univ.filter fun l => d l = true).card := by
  revert d
  decide

/-- Each of the three strands runs in, or runs in once all directions are reversed. -/
theorem inCount_add_inCount_not (d : VertexLeg → Bool) :
    inCount d + inCount (fun l => !d l) = 3 := by
  revert d
  decide

/-! ### The generators -/

/-- The generators of all types together: a vertex is given by its strand directions and its
kind, and there are one cap and one wen besides. -/
def genEquiv : (Σ p q, SkeletonGen p q) ≃ ((VertexLeg → Bool) × Bool) ⊕ (Unit ⊕ Unit) where
  toFun x :=
    match x with
    | ⟨_, _, .vertex d o⟩ => Sum.inl (d, o)
    | ⟨_, _, .cap⟩ => Sum.inr (Sum.inl ())
    | ⟨_, _, .wen⟩ => Sum.inr (Sum.inr ())
  invFun y :=
    match y with
    | Sum.inl (d, o) => ⟨_, _, .vertex d o⟩
    | Sum.inr (Sum.inl _) => ⟨_, _, .cap⟩
    | Sum.inr (Sum.inr _) => ⟨_, _, .wen⟩
  left_inv := by
    rintro ⟨p, q, g⟩
    cases g <;> rfl
  right_inv := by
    rintro (⟨d, o⟩ | _ | _) <;> rfl

/-- There are eighteen generators: two kinds of vertex for each of the eight ways of directing
the strands, the cap and the wen. -/
theorem card_skeletonGen : Nat.card (Σ p q, SkeletonGen p q) = 18 := by
  rw [Nat.card_congr genEquiv, Nat.card_eq_fintype_card]
  simp [card_vertexLeg]

/-- A generator has three legs, or it is the cap with its one incoming leg, or the wen with one
incoming and one outgoing leg. -/
theorem skeletonGen_legs {p q : ℕ} (g : SkeletonGen p q) :
    p + q = 3 ∨ (p, q) = (1, 0) ∨ (p, q) = (1, 1) := by
  cases g with
  | vertex d o =>
    have := inCount_add_inCount_not d
    exact Or.inl (by omega)
  | cap => exact Or.inr (Or.inl rfl)
  | wen => exact Or.inr (Or.inr rfl)

/-- No generator has just one outgoing leg: no strand starts at a cap. -/
theorem isEmpty_skeletonGen_zero_one : IsEmpty (SkeletonGen 0 1) :=
  ⟨fun g => by simpa using skeletonGen_legs g⟩

/-- Some generator has just one incoming leg: the cap. -/
theorem nonempty_skeletonGen_one_zero : Nonempty (SkeletonGen 1 0) :=
  ⟨SkeletonGen.cap⟩

/-- The vertex with strand directions `d` has as many incoming legs as strands that run in, and
as many outgoing legs as strands that run out. -/
theorem vertex_legs (d : VertexLeg → Bool) (o : Bool) {p q : ℕ} (g : SkeletonGen p q)
    (h : (⟨p, q, g⟩ : Σ p q, SkeletonGen p q) = ⟨_, _, SkeletonGen.vertex d o⟩) :
    p = (Finset.univ.filter fun l => d l = true).card ∧
      q = (Finset.univ.filter fun l => d l = false).card := by
  have key : ∀ d : VertexLeg → Bool, inCount d = (Finset.univ.filter fun l => d l = true).card ∧
      3 - inCount d = (Finset.univ.filter fun l => d l = false).card := by
    decide
  obtain rfl : p = inCount d := congrArg Sigma.fst h
  obtain rfl : q = 3 - inCount d := congrArg (fun x => x.2.1) h
  exact key d

/-! ### Elements of the free directed circuit algebra -/

/-- The number of generators of an element of the free directed circuit algebra. -/
def genCount {t : ℕ × ℕ} (x : (Free SkeletonGen).C t) : ℕ :=
  Free.weight (fun {_ _} _ => 1) x

/-- The weight of a generator. -/
theorem weight_freeGen {A : Type} [AddCommMonoid A] (w : ∀ {p q : ℕ}, SkeletonGen p q → A)
    {p q : ℕ} (g : SkeletonGen p q) : Free.weight w (freeGen g) = w g :=
  Free.weight_gen w g

/-- The bare strand has weight zero. -/
theorem weight_freeStrand {A : Type} [AddCommMonoid A] (w : ∀ {p q : ℕ}, SkeletonGen p q → A) :
    Free.weight w freeStrand = 0 :=
  Free.weight_mk_zero w _ rfl

/-- The two strands side by side have weight zero. -/
theorem weight_freePairing {A : Type} [AddCommMonoid A]
    (w : ∀ {p q : ℕ}, SkeletonGen p q → A) : Free.weight w freePairing = 0 :=
  Free.weight_mk_zero w _ rfl

/-- A generator is one generator. -/
theorem genCount_freeGen {p q : ℕ} (g : SkeletonGen p q) : genCount (freeGen g) = 1 :=
  weight_freeGen _ g

/-- A generator comes with no closed circle. -/
theorem circles_freeGen {p q : ℕ} (g : SkeletonGen p q) : Free.circles (freeGen g) = 0 :=
  rfl

/-- Every incoming leg of a generator runs into the generator. -/
theorem direct_freeGen {p q : ℕ} (g : SkeletonGen p q) (i : Fin p) :
    Free.direct (freeGen g) i = none :=
  rfl

/-- The bare strand has no generator. -/
theorem genCount_freeStrand : genCount freeStrand = 0 :=
  weight_freeStrand _

/-- The bare strand has no closed circle. -/
theorem circles_freeStrand : Free.circles freeStrand = 0 :=
  rfl

/-- The bare strand joins its incoming point to its outgoing point. -/
theorem direct_freeStrand : Free.direct freeStrand 0 = some 0 :=
  rfl

/-- The two strands side by side have no generator. -/
theorem genCount_freePairing : genCount freePairing = 0 :=
  weight_freePairing _

/-- The two strands side by side have no closed circle. -/
theorem circles_freePairing : Free.circles freePairing = 0 :=
  rfl

/-- The two strands side by side join the `i`-th incoming point to the `i`-th outgoing point:
the leg `1` to the leg `3` and the leg `2` to the leg `4`. -/
theorem direct_freePairing (i : Fin 2) : Free.direct freePairing i = some i := by
  revert i
  decide

/-- The diagram of two inputs in a row has no closed circle. -/
theorem circles_wenChain : wenChain.circles = 0 :=
  rfl

/-- The diagram that cuts every leg has no closed circle. -/
theorem circles_wenAll (t : ℕ × ℕ) : (wenAll t).circles = 0 :=
  rfl

/-- A weight of an element with a wen on each leg: the weight of the element and that of a wen
for each leg. -/
theorem weight_withWens {A : Type} [AddCommMonoid A] (w : ∀ {p q : ℕ}, SkeletonGen p q → A)
    {t : ℕ × ℕ} (x : (Free SkeletonGen).C t) :
    Free.weight w (withWens x) = Free.weight w x + (t.1 + t.2) • w SkeletonGen.wen := by
  rw [withWens, Free.weight_act, Fintype.sum_option]
  congr 1
  rw [show (t.1 + t.2) • w SkeletonGen.wen = ∑ _ : Fin t.1 ⊕ Fin t.2, w SkeletonGen.wen by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum]]
  exact Finset.sum_congr rfl fun l _ => weight_freeGen w SkeletonGen.wen

/-- Putting a wen on each leg adds one generator for each leg. -/
theorem genCount_withWens {t : ℕ × ℕ} (x : (Free SkeletonGen).C t) :
    genCount (withWens x) = genCount x + (t.1 + t.2) := by
  rw [genCount, weight_withWens]
  simp [genCount]

/-- Two wens in a row are two generators. -/
theorem genCount_wenChain :
    genCount ((Free SkeletonGen).act wenChain fun _ => freeGen SkeletonGen.wen) = 2 := by
  rw [genCount, Free.weight_act]
  simp [weight_freeGen]

/-- Each relation takes away one generator for each leg: the two wens of `W²`, the wen of `CW`
and the three wens of `TV`. -/
theorem skeletonRel_genCount {t : ℕ × ℕ} {a b : (Free SkeletonGen).C t}
    (h : SkeletonRel t a b) : genCount a = genCount b + (t.1 + t.2) := by
  cases h with
  | wenWen => exact genCount_wenChain.trans (congrArg (· + 2) genCount_freeStrand.symm)
  | cappedWen => exact genCount_withWens _
  | twistedVertex d o => rw [genCount_withWens, genCount_freeGen, genCount_freeGen]

/-- The relations are among elements with one incoming and one outgoing leg (`W²`), with one
incoming leg (`CW`), or with three legs (`TV`). -/
theorem skeletonRel_legs {t : ℕ × ℕ} {a b : (Free SkeletonGen).C t} (h : SkeletonRel t a b) :
    t = (1, 1) ∨ t = (1, 0) ∨ t.1 + t.2 = 3 := by
  cases h with
  | wenWen => exact Or.inl rfl
  | cappedWen => exact Or.inr (Or.inl rfl)
  | twistedVertex d o =>
    have := inCount_add_inCount_not d
    exact Or.inr (Or.inr (by dsimp only; omega))

/-- No element is related to itself: `SkeletonRel` holds the relations `W²`, `CW` and `TV`
alone, and the circuit algebra of skeleta is what closes them up. -/
theorem skeletonRel_irrefl {t : ℕ × ℕ} (a : (Free SkeletonGen).C t) : ¬ SkeletonRel t a a := by
  intro h
  have h1 := skeletonRel_genCount h
  rcases skeletonRel_legs h with rfl | rfl | h3
  · simp at h1
  · simp at h1
  · omega

/-! ### The relations hold among skeleta -/

/-- The bare strand as a skeleton. -/
noncomputable def strand : Skeleton 1 1 :=
  Quot.mk _ freeStrand

/-- A skeleton with a wen put on each of its legs. -/
noncomputable def skeletonWithWens {t : ℕ × ℕ} (x : Skeleta.C t) : Skeleta.C t :=
  Skeleta.act (wenAll t) fun i =>
    match i with
    | none => x
    | some _ => Skeleta.of SkeletonGen.wen

/-- Putting wens on the legs of a class is the class of putting them on a representative. -/
theorem skeletonWithWens_mk {t : ℕ × ℕ} (x : (Free SkeletonGen).C t) :
    skeletonWithWens (Quot.mk _ x : Skeleta.C t) = Quot.mk _ (withWens x) := by
  have hfam : (fun i => match i with
      | none => (Quot.mk _ x : Skeleta.C t)
      | some _ => Skeleta.of SkeletonGen.wen) =
      fun i => Quot.mk (PresentedRel SkeletonGen skeletonRelations (wenAllIns t i))
        (match i with
          | none => x
          | some _ => freeGen SkeletonGen.wen) := by
    funext i
    rcases i with _ | _ <;> rfl
  exact (congrArg (Skeleta.act (wenAll t)) hfam).trans (presentedAct_mk (wenAll t) _)

/-- `W²`: two wens in a row are the bare strand. -/
theorem wen_wen : Skeleta.act wenChain (fun _ => Skeleta.of SkeletonGen.wen) = strand :=
  (presentedAct_mk wenChain fun _ => freeGen SkeletonGen.wen).trans
    (Quot.sound (presentedRel_of_mem (p := (_, freeStrand)) SkeletonRel.wenWen))

/-- `CW`: the cap with a wen on its leg is the cap. -/
theorem withWens_cap :
    skeletonWithWens (Skeleta.of SkeletonGen.cap) = Skeleta.of SkeletonGen.cap :=
  (skeletonWithWens_mk _).trans
    (Quot.sound (presentedRel_of_mem (p := (_, _)) SkeletonRel.cappedWen))

/-- `TV`: a vertex with a wen on each leg is the vertex of the other kind. -/
theorem withWens_vertex (d : VertexLeg → Bool) (o : Bool) :
    skeletonWithWens (Skeleta.of (SkeletonGen.vertex d o)) =
      Skeleta.of (SkeletonGen.vertex d !o) :=
  (skeletonWithWens_mk _).trans
    (Quot.sound (presentedRel_of_mem (p := (_, _)) (SkeletonRel.twistedVertex d o)))

/-- Putting a wen on each leg of a vertex twice gives the vertex back. -/
theorem withWens_withWens_vertex (d : VertexLeg → Bool) (o : Bool) :
    skeletonWithWens (skeletonWithWens (Skeleta.of (SkeletonGen.vertex d o))) =
      Skeleta.of (SkeletonGen.vertex d o) := by
  rw [withWens_vertex, withWens_vertex, Bool.not_not]

/-! ### The number of vertices with given strand directions -/

/-- Related elements of the free directed circuit algebra have the same class among skeleta,
and conversely. -/
theorem rel_of_eq {t : ℕ × ℕ} {a b : (Free SkeletonGen).C t}
    (h : (Quot.mk _ a : Skeleta.C t) = Quot.mk _ b) :
    PresentedRel SkeletonGen skeletonRelations t a b :=
  (presentedRel_equivalence SkeletonGen skeletonRelations _).eqvGen_iff.mp (Quot.eqvGen_exact h)

/-- The weight that is one on the vertices with strand directions `d`, of either kind. -/
def patternWeight (d : VertexLeg → Bool) {p q : ℕ} : SkeletonGen p q → ℕ
  | .vertex d' _ => if d' = d then 1 else 0
  | .cap => 0
  | .wen => 0

/-- The relations keep the number of vertices with strand directions `d`: `TV` changes the
kind of a vertex, not the directions of its strands. -/
theorem skeletonRel_patternWeight (d : VertexLeg → Bool) {t : ℕ × ℕ}
    {a b : (Free SkeletonGen).C t} (hp : SkeletonRel t a b) :
    Free.weight (patternWeight d) a = Free.weight (patternWeight d) b := by
  cases hp with
  | wenWen =>
    rw [Free.weight_act, weight_freeStrand]
    simp [weight_freeGen, patternWeight]
  | cappedWen =>
    rw [weight_withWens]
    simp [patternWeight]
  | twistedVertex incoming ccw =>
    rw [weight_withWens]
    simp [weight_freeGen, patternWeight]

/-- The number of vertices of a skeleton with strand directions `d`. -/
def vertexCount (d : VertexLeg → Bool) {p q : ℕ} (x : Skeleton p q) : ℕ :=
  Quot.lift (r := PresentedRel SkeletonGen skeletonRelations (p, q))
    (Free.weight (patternWeight d))
    (fun _ _ h => Free.weight_eq_of_presentedRel _
      (fun _ _ hp => skeletonRel_patternWeight d hp) h) x

/-- A vertex, as a skeleton, counts once for its own strand directions and not for others. -/
theorem vertexCount_of_vertex (d d' : VertexLeg → Bool) (o : Bool) :
    vertexCount d (Skeleta.of (SkeletonGen.vertex d' o)) = if d' = d then 1 else 0 :=
  weight_freeGen _ _

/-- The cap and the wen have no vertex. -/
theorem vertexCount_of_cap_wen (d : VertexLeg → Bool) :
    vertexCount d (Skeleta.of SkeletonGen.cap) = 0 ∧
      vertexCount d (Skeleta.of SkeletonGen.wen) = 0 :=
  ⟨weight_freeGen _ _, weight_freeGen _ _⟩

/-- The skeleton of a crossing has no vertex. -/
theorem vertexCount_pairingP (d : VertexLeg → Bool) : vertexCount d pairingP = 0 :=
  weight_freePairing _

/-- The merging vertex is not the vertex with mixed strand directions of the same type. -/
theorem of_merge_ne_of_mixed :
    (Skeleta.of (SkeletonGen.vertex mergeDir true) : Skeleton 2 1) ≠
      Skeleta.of (SkeletonGen.vertex mixedDir true) := by
  intro h
  have h1 := vertexCount_of_vertex mergeDir mergeDir true
  have h2 := vertexCount_of_vertex mergeDir mixedDir true
  exact absurd (h1.symm.trans ((congrArg (vertexCount mergeDir) h).trans h2)) (by decide)

/-! ### Caps, and the parity of wens and positive vertices -/

/-- The weight that is one on the cap. -/
def capWeight {p q : ℕ} : SkeletonGen p q → ℕ
  | .vertex _ _ => 0
  | .cap => 1
  | .wen => 0

/-- The weight modulo two that is one on the wen and on the vertices of the positive kind. -/
def twistWeight {p q : ℕ} : SkeletonGen p q → ZMod 2
  | .vertex _ ccw => if ccw then 1 else 0
  | .cap => 0
  | .wen => 1

/-- The relations keep the number of caps, and, where there is no cap, the parity of the number
of wens and positive vertices: `W²` removes two wens, `CW` needs a cap, and `TV` removes three
wens and changes the kind of one vertex. -/
theorem skeletonRel_twist {t : ℕ × ℕ} {a b : (Free SkeletonGen).C t} (hp : SkeletonRel t a b) :
    Free.weight capWeight a = Free.weight capWeight b ∧
      (Free.weight capWeight a = 0 → Free.weight twistWeight a = Free.weight twistWeight b) := by
  cases hp with
  | wenWen =>
    refine ⟨?_, fun _ => ?_⟩
    · rw [Free.weight_act, weight_freeStrand]
      simp [weight_freeGen, capWeight]
    · rw [Free.weight_act, weight_freeStrand]
      simp only [weight_freeGen, twistWeight, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      decide
  | cappedWen =>
    refine ⟨?_, fun h => ?_⟩
    · rw [weight_withWens]
      simp [capWeight]
    · rw [weight_withWens] at h
      simp [weight_freeGen, capWeight] at h
  | twistedVertex incoming ccw =>
    have h3 : inCount incoming + (3 - inCount incoming) = 3 := by
      have := inCount_add_inCount_not incoming
      omega
    refine ⟨?_, fun _ => ?_⟩
    · rw [weight_withWens]
      simp [weight_freeGen, capWeight]
    · rw [weight_withWens]
      simp only [weight_freeGen, twistWeight, h3]
      cases ccw <;> decide

/-- Two elements of the free directed circuit algebra with the same class among skeleta have
the same number of caps, and, if that is zero, the same parity of wens and positive vertices. -/
theorem twist_of_eq {t : ℕ × ℕ} {a b : (Free SkeletonGen).C t}
    (h : (Quot.mk _ a : Skeleta.C t) = Quot.mk _ b) :
    Free.weight capWeight a = Free.weight capWeight b ∧
      (Free.weight capWeight a = 0 → Free.weight twistWeight a = Free.weight twistWeight b) :=
  Free.weight_agree_of_presentedRel capWeight twistWeight (fun _ _ hp => skeletonRel_twist hp)
    (rel_of_eq h)

/-- The number of caps of a skeleton. -/
def capCount {p q : ℕ} (x : Skeleton p q) : ℕ :=
  Quot.lift (r := PresentedRel SkeletonGen skeletonRelations (p, q)) (Free.weight capWeight)
    (fun _ _ h => (Free.weight_agree_of_presentedRel capWeight twistWeight
      (fun _ _ hp => skeletonRel_twist hp) h).1) x

/-- The cap has one cap, and the wen has none. -/
theorem capCount_of_cap_wen :
    capCount (Skeleta.of SkeletonGen.cap) = 1 ∧ capCount (Skeleta.of SkeletonGen.wen) = 0 :=
  ⟨weight_freeGen _ _, weight_freeGen _ _⟩

/-- The skeleton of a crossing has no cap. -/
theorem capCount_pairingP : capCount pairingP = 0 :=
  weight_freePairing _

/-- The two kinds of vertex with the same strand directions are different skeleta. -/
theorem of_vertex_ne_of_not (d : VertexLeg → Bool) (o : Bool) :
    Skeleta.of (SkeletonGen.vertex d o) ≠ Skeleta.of (SkeletonGen.vertex d !o) := by
  intro h
  have ht := (twist_of_eq h).2 (weight_freeGen _ _)
  rw [weight_freeGen, weight_freeGen] at ht
  have key : ∀ o : Bool, (if o then (1 : ZMod 2) else 0) ≠ if !o then 1 else 0 := by decide
  exact key o ht

/-- Three wens do change a vertex: a vertex with a wen on each leg is not that vertex. -/
theorem withWens_vertex_ne (d : VertexLeg → Bool) (o : Bool) :
    skeletonWithWens (Skeleta.of (SkeletonGen.vertex d o)) ≠
      Skeleta.of (SkeletonGen.vertex d o) := by
  rw [withWens_vertex]
  exact (of_vertex_ne_of_not d o).symm

/-- The wen is not the bare strand. -/
theorem of_wen_ne_strand : Skeleta.of SkeletonGen.wen ≠ strand := by
  intro h
  have ht := (twist_of_eq h).2 (weight_freeGen _ _)
  rw [weight_freeGen, weight_freeStrand] at ht
  revert ht
  decide

/-- The diagram that closes one input of type `(1, 1)` up: its outgoing leg runs into its
incoming leg, and there is no further circle. -/
def closeUp : WiringDiagram (fun _ : Fin 1 => ((1, 1) : ℕ × ℕ)) (0, 0) where
  arc := Equiv.refl _
  circles := 0

/-- A closed strand that carries one wen. -/
noncomputable def freeWenLoop : (Free SkeletonGen).C (0, 0) :=
  (Free SkeletonGen).act closeUp fun _ => freeGen SkeletonGen.wen

/-- A bare closed circle: no generator, no boundary point, one closed circle. -/
noncomputable def freeCircle : (Free SkeletonGen).C (0, 0) :=
  Quot.mk _ ⟨0, fun i : Fin 0 => Fin.elim0 i,
    { arc := (Equiv.refl (Fin 0)).sumCongr (noInputs _ _), circles := 1 },
    fun i => Fin.elim0 i⟩

/-- A closed strand with one wen is not a bare circle: `W²` removes wens in pairs only. -/
theorem wenLoop_ne_circle : (Quot.mk _ freeWenLoop : Skeleton 0 0) ≠ Quot.mk _ freeCircle := by
  intro h
  have hc : Free.weight capWeight freeWenLoop = 0 := by
    rw [freeWenLoop, Free.weight_act]
    simp [weight_freeGen, capWeight]
  have ht := (twist_of_eq h).2 hc
  rw [freeWenLoop, Free.weight_act, show Free.weight twistWeight freeCircle = 0 from
    Free.weight_mk_zero _ _ rfl] at ht
  simp only [weight_freeGen, twistWeight, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at ht
  exact absurd ht (by decide)

/-- The arcs of `wenOnFirst`: the first incoming point runs into the input, the input to the
first outgoing point, and the second incoming point to the second outgoing point.  The map is
its own inverse. -/
def wenOnFirstArc : Fin 2 ⊕ (Σ _ : Fin 1, Fin 1) → Fin 2 ⊕ (Σ _ : Fin 1, Fin 1)
  | Sum.inl i => if i = 0 then Sum.inr ⟨0, 0⟩ else Sum.inl i
  | Sum.inr _ => Sum.inl 0

/-- Two strands side by side with one input of type `(1, 1)` on the first, and no closed
circle. -/
def wenOnFirst : WiringDiagram (fun _ : Fin 1 => ((1, 1) : ℕ × ℕ)) (2, 2) where
  arc :=
    { toFun := wenOnFirstArc
      invFun := wenOnFirstArc
      left_inv := by decide
      right_inv := by decide }
  circles := 0

/-- The skeleton of a crossing carries no wen: two strands side by side with a wen on the first
are another skeleton. -/
theorem wenOnFirst_ne_pairingP :
    Skeleta.act wenOnFirst (fun _ => Skeleta.of SkeletonGen.wen) ≠ pairingP := by
  intro h
  rw [show Skeleta.act wenOnFirst (fun _ => Skeleta.of SkeletonGen.wen) =
    Quot.mk _ ((Free SkeletonGen).act wenOnFirst fun _ => freeGen SkeletonGen.wen) from
    presentedAct_mk wenOnFirst fun _ => freeGen SkeletonGen.wen] at h
  have hc : Free.weight capWeight
      ((Free SkeletonGen).act wenOnFirst fun _ => freeGen SkeletonGen.wen) = 0 := by
    rw [Free.weight_act]
    simp [weight_freeGen, capWeight]
  have ht := (twist_of_eq h).2 hc
  rw [Free.weight_act, weight_freePairing] at ht
  simp only [weight_freeGen, twistWeight, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at ht
  exact absurd ht (by decide)

/-! ### The generators generate -/

/-- Every term of the free directed circuit algebra is its own diagram acting on its
generators. -/
theorem act_freeGen_term {t : ℕ × ℕ} (a : FreeTerm SkeletonGen t) :
    (Free SkeletonGen).act a.2.2.1 (fun i => freeGen (a.2.2.2 i)) = Quot.mk _ a := by
  obtain ⟨n, ins, D, g⟩ := a
  refine (freeAct_mk D (fun i => (⟨1, fun _ => ins i, WiringDiagram.id (ins i), fun _ => g i⟩ :
    FreeTerm SkeletonGen (ins i))) (WiringDiagram.sigmaUnitRight (Fin n)).symm).trans ?_
  refine congrArg (Quot.mk _) ?_
  show FreeTerm.numbered (D.comp fun j => WiringDiagram.id (ins j)) (fun p => g p.1) _ = _
  rw [WiringDiagram.comp_id D]
  refine (FreeTerm.numbered_reindex_diagram D g (WiringDiagram.sigmaUnitRight (Fin n)) _).trans ?_
  rw [Equiv.self_trans_symm]
  show (⟨n, fun i => ins i, D.reindex (Equiv.refl _), fun i => g i⟩ : FreeTerm SkeletonGen t) = _
  rw [WiringDiagram.reindex_refl D]

/-- The vertices of the positive kind, the cap and the wen generate the circuit algebra of
skeleta: a property of skeleta that holds for them and passes from the inputs of every wiring
diagram to its output holds for every skeleton.  The vertices of the negative kind are not
needed, by `TV`. -/
theorem skeleta_generated (P : ∀ t : ℕ × ℕ, Skeleta.C t → Prop)
    (hv : ∀ d : VertexLeg → Bool, P _ (Skeleta.of (SkeletonGen.vertex d true)))
    (hc : P _ (Skeleta.of SkeletonGen.cap)) (hw : P _ (Skeleta.of SkeletonGen.wen))
    (hact : ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
      (D : WiringDiagram ins out) (x : ∀ i, Skeleta.C (ins i)),
      (∀ i, P (ins i) (x i)) → P out (Skeleta.act D x))
    {t : ℕ × ℕ} (x : Skeleta.C t) : P t x := by
  have hof : ∀ {p q : ℕ} (g : SkeletonGen p q), P (p, q) (Skeleta.of g) := by
    intro p q g
    cases g with
    | vertex d o =>
      cases o with
      | true => exact hv d
      | false =>
        refine (withWens_vertex d true) ▸ hact _ _ fun i => ?_
        rcases i with _ | l
        · exact hv d
        · exact hw
    | cap => exact hc
    | wen => exact hw
  revert x
  show ∀ x : Quot (PresentedRel SkeletonGen skeletonRelations t), P t x
  refine Quot.ind fun a => ?_
  revert a
  refine Quot.ind fun a => ?_
  obtain ⟨n, ins, D, g⟩ := a
  have h : (Quot.mk _ (Quot.mk _ ⟨n, ins, D, g⟩) : Skeleta.C t) =
      Skeleta.act D (fun i => Skeleta.of (g i)) :=
    (congrArg (Quot.mk _) (act_freeGen_term ⟨n, ins, D, g⟩)).symm.trans
      (presentedAct_mk D _).symm
  rw [h]
  exact hact D _ fun i => hof (g i)

end WFoam.SkeletonSanity
