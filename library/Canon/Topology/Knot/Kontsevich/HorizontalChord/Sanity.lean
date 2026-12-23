import Canon.Topology.Knot.Kontsevich.HorizontalChord
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Tests for chord diagrams drawn in a space and for their algebra

A `SurfaceChordAlgebra.Diagram S X` is a map of `S` to `X` with a finite set of chords, each joining two points of
`S` with the same image.  For `S` a union of `m` circles these are the chord diagrams drawn in
`X`, and `SurfaceChordAlgebra X` is the algebra that they generate, subject to the relations
`SurfaceChordAlgebra.Rel X`.

The tests first check the laws of a diagram and build diagrams: unions, renumberings, added
chords.  For the algebra they prove that the empty diagram is the unit, that the product is the
disjoint union, that the algebra is commutative and spanned by the classes of the diagrams, that
a deformation does not change the class, and that the four-term relation holds, with an instance
of it on one circle.  Algebra maps to the polynomials (the number of chords, the number of chords
with both ends on one circle, the circles mapped into a closed and open subset, the circles of
non-zero degree over a map to the circle) show that the algebra is not zero and separate
diagrams: a chord inside a circle from a chord that joins two circles, and maps on the torus.
-/

namespace SurfaceChordAlgebra.Sanity

open unitInterval Polynomial

open scoped Classical Pointwise

noncomputable section

section Laws

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- Non-example. No chord joins a point to itself. -/
theorem diag_notMem_chords (D : SurfaceChordAlgebra.Diagram S X) (p : S) : s(p, p) ∉ D.chords := fun h =>
  D.not_isDiag _ h (Sym2.mk_isDiag_iff.2 rfl)

/-- Non-example. Two chords do not end at the same point: chords with a common end have the
same other end. -/
theorem eq_of_mk_mem_chords (D : SurfaceChordAlgebra.Diagram S X) {p q r : S} (h1 : s(p, q) ∈ D.chords)
    (h2 : s(p, r) ∈ D.chords) : q = r := by
  have h := D.eq_of_mem _ h1 _ h2 p (Sym2.mem_mk_left p q) (Sym2.mem_mk_left p r)
  rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h3, h4⟩
  · exact h
  · exact h4.trans h3

/-- Property. A chord has two ends and distinct chords have no end in common: a diagram has
twice as many ends of chords as chords. -/
theorem card_biUnion_toFinset (D : SurfaceChordAlgebra.Diagram S X) :
    (D.chords.biUnion Sym2.toFinset).card = 2 * D.chords.card := by
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun c hc => Sym2.card_toFinset_of_not_isDiag c (D.not_isDiag c hc)]
    simp [mul_comm]
  · intro c hc c' hc' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    exact hne (D.eq_of_mem c hc c' hc' p (Sym2.mem_toFinset.1 hp) (Sym2.mem_toFinset.1 hp'))

/-- Non-example. The two ends of a chord have the same image, so a diagram drawn by an
injective map has no chords. -/
theorem chords_eq_empty_of_injective (D : SurfaceChordAlgebra.Diagram S X) (h : Function.Injective D.toFun) :
    D.chords = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
  induction c using Sym2.inductionOn with
  | _ p q =>
    have hpq := h (D.map_chord _ hc p (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q))
    exact D.not_isDiag _ hc (Sym2.mk_isDiag_iff.2 hpq)

/-- Property. The map of a diagram descends to the space obtained from its source by gluing
the two ends of each chord. -/
theorem exists_quot_lift (D : SurfaceChordAlgebra.Diagram S X) :
    ∃ g : C(Quot fun p q => s(p, q) ∈ D.chords, X), ∀ p, g (Quot.mk _ p) = D.toFun p :=
  ⟨⟨Quot.lift D.toFun fun p q h =>
      D.map_chord _ h p (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q),
    continuous_quot_lift _ D.toFun.continuous⟩, fun _ => rfl⟩

/-- Two diagrams with the same map and the same chords are equal. -/
theorem ext' {D D' : SurfaceChordAlgebra.Diagram S X} (h1 : D.toFun = D'.toFun) (h2 : D.chords = D'.chords) :
    D = D' := by
  cases D
  cases D'
  simp only at h1 h2
  subst h1 h2
  rfl

end Laws

section Constructions

variable {S S' X : Type*} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace X]

/-- The diagram without chords drawn by the map `f`. -/
def plain (f : C(S, X)) : SurfaceChordAlgebra.Diagram S X where
  toFun := f
  chords := ∅
  not_isDiag := by simp
  eq_of_mem := by simp
  map_chord := by simp

/-- The diagram drawn by `f` with one chord, joining two distinct points with the same
image. -/
def single (f : C(S, X)) (p q : S) (hpq : p ≠ q) (h : f p = f q) : SurfaceChordAlgebra.Diagram S X where
  toFun := f
  chords := {s(p, q)}
  not_isDiag := fun c hc => by
    rw [Finset.mem_singleton.1 hc, Sym2.mk_isDiag_iff]
    exact hpq
  eq_of_mem := fun c hc c' hc' _ _ _ => by
    rw [Finset.mem_singleton.1 hc, Finset.mem_singleton.1 hc']
  map_chord := fun c hc a ha b hb => by
    rw [Finset.mem_singleton.1 hc, Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [h]

/-- Two diagrams drawn by the same map, no chord of one having an end on a chord of the other,
put together. -/
def add [DecidableEq S] (D D' : SurfaceChordAlgebra.Diagram S X) (hf : D'.toFun = D.toFun)
    (h : ∀ c ∈ D.chords, ∀ c' ∈ D'.chords, ∀ p ∈ c, p ∉ c') : SurfaceChordAlgebra.Diagram S X where
  toFun := D.toFun
  chords := D.chords ∪ D'.chords
  not_isDiag := fun c hc => (Finset.mem_union.1 hc).elim (D.not_isDiag c) (D'.not_isDiag c)
  eq_of_mem := fun c hc c' hc' p hp hp' => by
    rcases Finset.mem_union.1 hc with hc | hc <;> rcases Finset.mem_union.1 hc' with hc' | hc'
    · exact D.eq_of_mem c hc c' hc' p hp hp'
    · exact (h c hc c' hc' p hp hp').elim
    · exact (h c' hc' c hc p hp' hp).elim
    · exact D'.eq_of_mem c hc c' hc' p hp hp'
  map_chord := fun c hc p hp q hq => by
    rcases Finset.mem_union.1 hc with hc | hc
    · exact D.map_chord c hc p hp q hq
    · rw [← hf]
      exact D'.map_chord c hc p hp q hq

/-- The chords of two diagrams put together are the chords of the one and those of the other,
and no chord belongs to both. -/
theorem add_chords [DecidableEq S] (D D' : SurfaceChordAlgebra.Diagram S X) (hf : D'.toFun = D.toFun)
    (h : ∀ c ∈ D.chords, ∀ c' ∈ D'.chords, ∀ p ∈ c, p ∉ c') :
    ∃ hd, (add D D' hf h).chords = Finset.disjUnion D.chords D'.chords hd := by
  refine ⟨Finset.disjoint_left.2 fun c hc hc' => ?_, ?_⟩
  · induction c using Sym2.inductionOn with
    | _ p q => exact h _ hc _ hc' p (Sym2.mem_mk_left p q) (Sym2.mem_mk_left p q)
  · rw [Finset.disjUnion_eq_union]
    rfl

/-- The diagram carried over by an injective map `j` of the sources, drawn by a map that
restricts to the given one along `j`. -/
def push [DecidableEq S'] (D : SurfaceChordAlgebra.Diagram S X) (j : S → S') (hj : Function.Injective j)
    (f : C(S', X)) (hf : ∀ p, f (j p) = D.toFun p) : SurfaceChordAlgebra.Diagram S' X where
  toFun := f
  chords := D.chords.image (Sym2.map j)
  not_isDiag := fun c hc => by
    obtain ⟨c1, h1, rfl⟩ := Finset.mem_image.1 hc
    rw [Sym2.isDiag_map hj]
    exact D.not_isDiag c1 h1
  eq_of_mem := fun c hc c' hc' p hp hp' => by
    obtain ⟨c1, h1, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨c2, h2, rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨p1, hp1, rfl⟩ := Sym2.mem_map.1 hp
    obtain ⟨p2, hp2, h⟩ := Sym2.mem_map.1 hp'
    rw [hj h] at hp2
    rw [D.eq_of_mem c1 h1 c2 h2 p1 hp1 hp2]
  map_chord := fun c hc p hp q hq => by
    obtain ⟨c1, h1, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨p1, hp1, rfl⟩ := Sym2.mem_map.1 hp
    obtain ⟨q1, hq1, rfl⟩ := Sym2.mem_map.1 hq
    rw [hf, hf, D.map_chord c1 h1 p1 hp1 q1 hq1]

/-- A diagram with one more chord, joining two points with the same image that are not ends
of its chords. -/
def addChord (D : SurfaceChordAlgebra.Diagram S X) (p q : S) (hpq : p ≠ q) (h : D.toFun p = D.toFun q)
    (hp : ∀ c ∈ D.chords, p ∉ c) (hq : ∀ c ∈ D.chords, q ∉ c) : SurfaceChordAlgebra.Diagram S X :=
  add D (single D.toFun p q hpq h) rfl fun c hc c' hc' r hr hr' => by
    rw [show c' = s(p, q) from Finset.mem_singleton.1 hc', Sym2.mem_iff] at hr'
    rcases hr' with rfl | rfl
    · exact hp c hc hr
    · exact hq c hc hr

/-- The chords of a diagram with one more chord. -/
theorem addChord_chords (D : SurfaceChordAlgebra.Diagram S X) (p q : S) (hpq : p ≠ q)
    (h : D.toFun p = D.toFun q) (hp : ∀ c ∈ D.chords, p ∉ c) (hq : ∀ c ∈ D.chords, q ∉ c) :
    (addChord D p q hpq h hp hq).chords = insert s(p, q) D.chords := by
  ext c
  simp [addChord, add, single, or_comm]

end Constructions

section Algebra

variable {Y : Type*} [TopologicalSpace Y]

/-- The class in the algebra of a chord diagram on `m` circles drawn in `Y`. -/
def of {m : ℕ} (D : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y) : SurfaceChordAlgebra Y :=
  RingQuot.mkAlgHom ℂ (Rel Y) (FreeAlgebra.ι ℂ ⟨m, D⟩)

/-- A function of the diagrams drawn in `Y`, with values in an algebra, respects the relations
when its multiplicative extension to the formal sums of products of diagrams takes equal
values on related elements. -/
def Respects {B : Type*} [Semiring B] [Algebra ℂ B]
    (w : (Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) Y) → B) : Prop :=
  ∀ ⦃a b⦄, Rel Y a b → FreeAlgebra.lift ℂ w a = FreeAlgebra.lift ℂ w b

/-- A function of the diagrams that respects the relations gives an algebra map with the
same values on the classes of the diagrams. -/
theorem exists_algHom_of_respects {B : Type*} [Semiring B] [Algebra ℂ B]
    {w : (Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) Y) → B} (hw : Respects w) :
    ∃ φ : SurfaceChordAlgebra Y →ₐ[ℂ] B,
      ∀ (m : ℕ) (D : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y), φ (of D) = w ⟨m, D⟩ :=
  ⟨RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ w, fun _ _ h => hw h⟩, fun m D => by
    rw [of, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]⟩

/-- Value. The class of the empty diagram is the unit. -/
theorem of_fin_zero (D : SurfaceChordAlgebra.Diagram (Fin 0 × Circle) Y) : of D = 1 := by
  rw [of, RingQuot.mkAlgHom_rel ℂ (Rel.unit D), map_one]

end Algebra

section Union

variable {Y : Type*} [TopologicalSpace Y] {m m' : ℕ}

/-- A circle among the first `m` is not one of the last `m'`. -/
theorem castAdd_ne_natAdd (i : Fin m) (j : Fin m') : Fin.castAdd m' i ≠ Fin.natAdd m j :=
  fun h => by
    have h1 := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
    omega

/-- The map of `m + m'` circles that is `f` on the first `m` and `g` on the last `m'`. -/
def unionMap (f : C(Fin m × Circle, Y)) (g : C(Fin m' × Circle, Y)) :
    C(Fin (m + m') × Circle, Y) :=
  ⟨fun q => Fin.addCases (fun i => f (i, q.2)) (fun j => g (j, q.2)) q.1, by
    rw [continuous_prod_of_discrete_left]
    intro a
    refine Fin.addCases (fun i => ?_) (fun j => ?_) a
    · simp only [Fin.addCases_left]
      fun_prop
    · simp only [Fin.addCases_right]
      fun_prop⟩

/-- The union of two maps on one of the first circles. -/
theorem unionMap_castAdd (f : C(Fin m × Circle, Y)) (g : C(Fin m' × Circle, Y)) (i : Fin m)
    (p : Circle) : unionMap f g (Fin.castAdd m' i, p) = f (i, p) := by
  simp [unionMap]

/-- The union of two maps on one of the last circles. -/
theorem unionMap_natAdd (f : C(Fin m × Circle, Y)) (g : C(Fin m' × Circle, Y)) (j : Fin m')
    (p : Circle) : unionMap f g (Fin.natAdd m j, p) = g (j, p) := by
  simp [unionMap]

/-- The disjoint union of two diagrams: the first on the circles `0, …, m - 1`, the second on
the circles `m, …, m + m' - 1`. -/
def union (x : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y) (y : SurfaceChordAlgebra.Diagram (Fin m' × Circle) Y) :
    SurfaceChordAlgebra.Diagram (Fin (m + m') × Circle) Y :=
  add
    (push x (Prod.map (Fin.castAdd m') id)
      ((Fin.castAdd_injective m m').prodMap Function.injective_id)
      (unionMap x.toFun y.toFun) fun p => unionMap_castAdd _ _ p.1 p.2)
    (push y (Prod.map (Fin.natAdd m) id)
      ((Fin.natAdd_injective m' m).prodMap Function.injective_id)
      (unionMap x.toFun y.toFun) fun p => unionMap_natAdd _ _ p.1 p.2)
    rfl
    fun c hc c' hc' p hp hp' => by
      obtain ⟨c1, -, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨c2, -, rfl⟩ := Finset.mem_image.1 hc'
      obtain ⟨p1, -, rfl⟩ := Sym2.mem_map.1 hp
      obtain ⟨p2, -, h⟩ := Sym2.mem_map.1 hp'
      exact castAdd_ne_natAdd p1.1 p2.1 (congrArg Prod.fst h).symm

/-- The chords of a disjoint union are the chords of the first diagram and those of the second,
carried over to the union of the circles. -/
theorem union_chords (x : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y) (y : SurfaceChordAlgebra.Diagram (Fin m' × Circle) Y) :
    ∃ hd, (union x y).chords = Finset.disjUnion
      (x.chords.image (Sym2.map (Prod.map (Fin.castAdd m') id)))
      (y.chords.image (Sym2.map (Prod.map (Fin.natAdd m) id))) hd :=
  add_chords (push x _ _ _ _) (push y _ _ _ _) _ _

/-- Value. The product of the classes of two diagrams is the class of their disjoint union. -/
theorem of_union (x : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y) (y : SurfaceChordAlgebra.Diagram (Fin m' × Circle) Y) :
    of (union x y) = of x * of y := by
  rw [of, of, of, ← map_mul]
  exact RingQuot.mkAlgHom_rel ℂ (Rel.union m m' (union x y) x y
    (fun i p => unionMap_castAdd _ _ i p) (fun i p => unionMap_natAdd _ _ i p) (union_chords x y))

/-- The diagram with its circles renumbered by `e`. -/
def relabelBy {n n' : ℕ} (e : Fin n ≃ Fin n') (D : SurfaceChordAlgebra.Diagram (Fin n × Circle) Y) :
    SurfaceChordAlgebra.Diagram (Fin n' × Circle) Y :=
  push D (Prod.map e id) (e.injective.prodMap Function.injective_id)
    (D.toFun.comp ⟨Prod.map e.symm id, continuous_of_discreteTopology.prodMap continuous_id⟩)
    fun p => congrArg D.toFun (Prod.ext (e.symm_apply_apply p.1) rfl)

/-- Property. Renumbering the circles does not change the class of a diagram. -/
theorem of_relabelBy {n n' : ℕ} (e : Fin n ≃ Fin n') (D : SurfaceChordAlgebra.Diagram (Fin n × Circle) Y) :
    of (relabelBy e D) = of D := by
  obtain rfl : n = n' := Fin.equiv_iff_eq.1 ⟨e⟩
  exact RingQuot.mkAlgHom_rel ℂ (Rel.relabel n e (relabelBy e D) D
    (fun i p => by simp [relabelBy, push]) rfl)

/-- The union of two diagrams, with the circles of the first renumbered after those of the
second, is the union in the other order. -/
theorem relabelBy_finAddFlip_union (x : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y)
    (y : SurfaceChordAlgebra.Diagram (Fin m' × Circle) Y) : relabelBy finAddFlip (union x y) = union y x := by
  refine ext' (ContinuousMap.ext fun q => ?_) ?_
  · obtain ⟨k, p⟩ := q
    refine Fin.addCases (fun j => ?_) (fun i => ?_) k
    · have h : (finAddFlip (m := m) (n := m')).symm (Fin.castAdd m j) = Fin.natAdd m j := by
        rw [Equiv.symm_apply_eq, finAddFlip_apply_natAdd]
      change unionMap x.toFun y.toFun (finAddFlip.symm (Fin.castAdd m j), p) =
        unionMap y.toFun x.toFun (Fin.castAdd m j, p)
      rw [h, unionMap_natAdd, unionMap_castAdd]
    · have h : (finAddFlip (m := m) (n := m')).symm (Fin.natAdd m' i) = Fin.castAdd m' i := by
        rw [Equiv.symm_apply_eq, finAddFlip_apply_castAdd]
      change unionMap x.toFun y.toFun (finAddFlip.symm (Fin.natAdd m' i), p) =
        unionMap y.toFun x.toFun (Fin.natAdd m' i, p)
      rw [h, unionMap_natAdd, unionMap_castAdd]
  · have e1 : ∀ c : Sym2 (Fin m × Circle),
        Sym2.map (Prod.map (finAddFlip (m := m) (n := m')) id)
          (Sym2.map (Prod.map (Fin.castAdd m') id) c) =
          Sym2.map (Prod.map (Fin.natAdd m') id) c := by
      intro c
      induction c using Sym2.inductionOn with
      | _ p q => simp [Prod.ext_iff]
    have e2 : ∀ c : Sym2 (Fin m' × Circle),
        Sym2.map (Prod.map (finAddFlip (m := m) (n := m')) id)
          (Sym2.map (Prod.map (Fin.natAdd m) id) c) =
          Sym2.map (Prod.map (Fin.castAdd m) id) c := by
      intro c
      induction c using Sym2.inductionOn with
      | _ p q => simp [Prod.ext_iff]
    ext c
    simp only [relabelBy, union, add, push, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨c', ⟨c1, h1, rfl⟩ | ⟨c2, h2, rfl⟩, rfl⟩
      · exact Or.inr ⟨c1, h1, (e1 c1).symm⟩
      · exact Or.inl ⟨c2, h2, (e2 c2).symm⟩
    · rintro (⟨c2, h2, rfl⟩ | ⟨c1, h1, rfl⟩)
      · exact ⟨_, Or.inr ⟨c2, h2, rfl⟩, e2 c2⟩
      · exact ⟨_, Or.inl ⟨c1, h1, rfl⟩, e1 c1⟩

/-- The classes of two diagrams commute. -/
theorem of_mul_of_comm (x : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y) (y : SurfaceChordAlgebra.Diagram (Fin m' × Circle) Y) :
    of x * of y = of y * of x := by
  rw [← of_union, ← of_union, ← relabelBy_finAddFlip_union, of_relabelBy]

/-- The class of a diagram commutes with every element of the algebra. -/
theorem commute_of_mkAlgHom (D : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y)
    (v : FreeAlgebra ℂ (Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) Y)) :
    Commute (of D) (RingQuot.mkAlgHom ℂ (Rel Y) v) := by
  induction v using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Algebra.commute_algebraMap_right r _
  | grade1 x => exact of_mul_of_comm D x.2
  | mul a b ha hb =>
    rw [map_mul]
    exact ha.mul_right hb
  | add a b ha hb =>
    rw [map_add]
    exact ha.add_right hb

/-- Property. The algebra is commutative. -/
theorem algebra_mul_comm (a b : SurfaceChordAlgebra Y) : a * b = b * a := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Rel Y) a
  obtain ⟨v, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Rel Y) b
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Algebra.commutes r _
  | grade1 x => exact commute_of_mkAlgHom x.2 v
  | mul a b ha hb =>
    rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb =>
    rw [map_add, add_mul, mul_add, ha, hb]

/-- The empty diagram. -/
def empty : SurfaceChordAlgebra.Diagram (Fin 0 × Circle) Y :=
  plain ⟨fun p => p.1.elim0, continuous_prod_of_discrete_left.2 fun a => a.elim0⟩

/-- Property. The classes of the diagrams span the algebra as a vector space. -/
theorem span_range_of :
    Submodule.span ℂ (Set.range fun D : Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) Y => of D.2) = ⊤ := by
  have hmul : (Set.range fun D : Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) Y => of D.2) *
      (Set.range fun D : Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) Y => of D.2) ⊆
      Set.range fun D : Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) Y => of D.2 := by
    rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨⟨_, union x.2 y.2⟩, of_union x.2 y.2⟩
  have key : ∀ u, RingQuot.mkAlgHom ℂ (Rel Y) u ∈ Submodule.span ℂ
      (Set.range fun D : Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) Y => of D.2) := by
    intro u
    induction u using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, empty⟩, of_fin_zero _⟩)
    | grade1 x => exact Submodule.subset_span ⟨x, rfl⟩
    | mul a b ha hb =>
      rw [map_mul]
      have h := Submodule.mul_mem_mul ha hb
      rw [Submodule.span_mul_span] at h
      exact Submodule.span_mono hmul h
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  rw [eq_top_iff]
  rintro a -
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Rel Y) a
  exact key u

end Union

section Homotopy

variable {Y : Type*} [TopologicalSpace Y] {m : ℕ}

/-- Property. Diagrams without chords drawn by homotopic maps have the same class. -/
theorem of_plain_eq_of_homotopic {f g : C(Fin m × Circle, Y)} (h : f.Homotopic g) :
    of (plain f) = of (plain g) := by
  obtain ⟨H⟩ := h
  refine RingQuot.mkAlgHom_rel ℂ (Rel.homotopy m _ _
    ⟨fun s => plain (H.curry s), 0, fun _ l => l.elim0, ?_, ?_, fun _ => trivial, ?_,
      fun l => l.elim0, fun s => ⟨?_, rfl⟩⟩)
  · exact congrArg plain (ContinuousMap.ext fun p => H.apply_zero p)
  · exact congrArg plain (ContinuousMap.ext fun p => H.apply_one p)
  · exact H.continuous
  · simp [plain]

/-- The diagram on one circle drawn at the point `y`, with one chord, joining `z` and `w`. -/
def chordAt (y : Y) (z w : Circle) (h : z ≠ w) : SurfaceChordAlgebra.Diagram (Fin 1 × Circle) Y :=
  single (ContinuousMap.const _ y) (0, z) (0, w) (fun e => h (congrArg Prod.snd e)) rfl

/-- Property. A chord may slide along the circle: rotating both of its ends does not change
the class. -/
theorem of_chordAt_mul (y : Y) (z w : Circle) (h : z ≠ w) (u : Circle) :
    of (chordAt y z w h) = of (chordAt y (u * z) (u * w) fun e => h (mul_left_cancel e)) := by
  have hF : ∀ s : I, Circle.exp (s * (u : ℂ).arg) * z ≠ Circle.exp (s * (u : ℂ).arg) * w :=
    fun s e => h (mul_left_cancel e)
  refine RingQuot.mkAlgHom_rel ℂ (Rel.homotopy 1 _ _
    ⟨fun s => chordAt y (Circle.exp (s * (u : ℂ).arg) * z) (Circle.exp (s * (u : ℂ).arg) * w)
        (hF s), 1,
      fun s _ => ((0, Circle.exp (s * (u : ℂ).arg) * z), (0, Circle.exp (s * (u : ℂ).arg) * w)),
      ?_, ?_, fun _ => trivial, continuous_const, fun _ => by fun_prop, fun s => ⟨?_, ?_⟩⟩)
  · refine ext' rfl ?_
    simp [chordAt, single]
  · refine ext' rfl ?_
    simp [chordAt, single, Circle.exp_arg]
  · simp [chordAt, single]
  · simp [chordAt, single]

end Homotopy

section FourTerm

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]

/-- A diagram with two more chords, each joining two points of arcs that the diagram maps to
one point and that none of its chords meets. -/
def twoMore (B : SurfaceChordAlgebra.Diagram S Y) (γ : Fin 3 → C(I, S))
    (hγ : Function.Injective fun p : Fin 3 × I => γ p.1 p.2) (y : Y)
    (hy : ∀ a t, B.toFun (γ a t) = y) (hB : ∀ c ∈ B.chords, ∀ p ∈ c, ∀ a t, p ≠ γ a t)
    (P Q R T : Fin 3 × I) (hPQ : P ≠ Q) (hRT : R ≠ T) (hPR : P ≠ R) (hPT : P ≠ T)
    (hQR : Q ≠ R) (hQT : Q ≠ T) : SurfaceChordAlgebra.Diagram S Y :=
  addChord
    (addChord B (γ R.1 R.2) (γ T.1 T.2) (hγ.ne hRT) ((hy _ _).trans (hy _ _).symm)
      (fun c hc h => hB c hc _ h _ _ rfl) (fun c hc h => hB c hc _ h _ _ rfl))
    (γ P.1 P.2) (γ Q.1 Q.2) (hγ.ne hPQ)
    (show B.toFun (γ P.1 P.2) = B.toFun (γ Q.1 Q.2) from (hy _ _).trans (hy _ _).symm)
    (fun c hc h => by
      rw [addChord_chords, Finset.mem_insert] at hc
      rcases hc with rfl | hc
      · rcases Sym2.mem_iff.1 h with h | h
        · exact hPR (hγ h)
        · exact hPT (hγ h)
      · exact hB c hc _ h _ _ rfl)
    (fun c hc h => by
      rw [addChord_chords, Finset.mem_insert] at hc
      rcases hc with rfl | hc
      · rcases Sym2.mem_iff.1 h with h | h
        · exact hQR (hγ h)
        · exact hQT (hγ h)
      · exact hB c hc _ h _ _ rfl)

/-- The chords of a diagram with two more chords. -/
theorem twoMore_chords (B : SurfaceChordAlgebra.Diagram S Y) (γ : Fin 3 → C(I, S))
    (hγ : Function.Injective fun p : Fin 3 × I => γ p.1 p.2) (y : Y)
    (hy : ∀ a t, B.toFun (γ a t) = y) (hB : ∀ c ∈ B.chords, ∀ p ∈ c, ∀ a t, p ≠ γ a t)
    (P Q R T : Fin 3 × I) (hPQ : P ≠ Q) (hRT : R ≠ T) (hPR : P ≠ R) (hPT : P ≠ T)
    (hQR : Q ≠ R) (hQT : Q ≠ T) :
    (twoMore B γ hγ y hy hB P Q R T hPQ hRT hPR hPT hQR hQT).chords =
      insert s(γ P.1 P.2, γ Q.1 Q.2) (insert s(γ R.1 R.2, γ T.1 T.2) B.chords) :=
  (addChord_chords _ _ _ _ _ _ _).trans (congrArg _ (addChord_chords _ _ _ _ _ _ _))

/-- The four diagrams of a four-term relation, on a diagram `B` and three arcs that `B` maps to
one point and none of its chords meets.  In the first two, a chord joins the ends of the arcs
`0` and `1`, and a second chord joins the start of the arc `2` to the start of the arc `0`, or
of the arc `1`.  In the last two, a chord joins the starts of the arcs `0` and `1`, and a second
chord joins the end of the arc `2` to the end of the arc `0`, or of the arc `1`. -/
def fourTerm (B : SurfaceChordAlgebra.Diagram S Y) (γ : Fin 3 → C(I, S))
    (hγ : Function.Injective fun p : Fin 3 × I => γ p.1 p.2) (y : Y)
    (hy : ∀ a t, B.toFun (γ a t) = y) (hB : ∀ c ∈ B.chords, ∀ p ∈ c, ∀ a t, p ≠ γ a t) :
    Fin 4 → SurfaceChordAlgebra.Diagram S Y :=
  ![twoMore B γ hγ y hy hB (0, 1) (1, 1) (0, 0) (2, 0) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp),
    twoMore B γ hγ y hy hB (0, 1) (1, 1) (1, 0) (2, 0) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp),
    twoMore B γ hγ y hy hB (0, 1) (2, 1) (0, 0) (1, 0) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp),
    twoMore B γ hγ y hy hB (1, 1) (2, 1) (0, 0) (1, 0) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)]

/-- The four diagrams are the terms of a four-term relation, for every condition on the arcs
that the three arcs satisfy. -/
theorem isFourTerm_fourTerm (arcs : (Fin 3 → C(I, S)) → Prop) (B : SurfaceChordAlgebra.Diagram S Y)
    (γ : Fin 3 → C(I, S)) (hγ : Function.Injective fun p : Fin 3 × I => γ p.1 p.2) (y : Y)
    (hy : ∀ a t, B.toFun (γ a t) = y) (hB : ∀ c ∈ B.chords, ∀ p ∈ c, ∀ a t, p ≠ γ a t)
    (h : arcs γ) : SurfaceChordAlgebra.Diagram.IsFourTerm arcs (fourTerm B γ hγ y hy hB) :=
  ⟨γ, B.chords, y, h, hγ, fun r => by fin_cases r <;> rfl, hy, hB,
    twoMore_chords B γ hγ y hy hB (0, 1) (1, 1) (0, 0) (2, 0) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp),
    twoMore_chords B γ hγ y hy hB (0, 1) (1, 1) (1, 0) (2, 0) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp),
    twoMore_chords B γ hγ y hy hB (0, 1) (2, 1) (0, 0) (1, 0) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp),
    twoMore_chords B γ hγ y hy hB (1, 1) (2, 1) (0, 0) (1, 0) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)⟩

/-- Two chords between four distinct ends of arcs, added to chords that do not meet the arcs,
make two more chords. -/
theorem card_insert_insert (γ : Fin 3 → C(I, S))
    (hγ : Function.Injective fun p : Fin 3 × I => γ p.1 p.2) (C : Finset (Sym2 S))
    (hC : ∀ c ∈ C, ∀ p ∈ c, ∀ a t, p ≠ γ a t) (a b c d : Fin 3) (t u v w : I)
    (h1 : (a, t) ≠ (c, v)) (h2 : (a, t) ≠ (d, w)) :
    (insert s(γ a t, γ b u) (insert s(γ c v, γ d w) C)).card = C.card + 2 := by
  have hn : ∀ (a b : Fin 3) (t u : I), s(γ a t, γ b u) ∉ C := fun a b t u h =>
    hC _ h (γ a t) (Sym2.mem_mk_left _ _) a t rfl
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (hn _ _ _ _)]
  rw [Finset.mem_insert, not_or]
  refine ⟨fun h => ?_, hn _ _ _ _⟩
  have hm : γ a t ∈ s(γ c v, γ d w) := h ▸ Sym2.mem_mk_left _ _
  rcases Sym2.mem_iff.1 hm with h | h
  · exact h1 (hγ h)
  · exact h2 (hγ h)

/-- Each of the four diagrams has two chords more than the diagram they are built on. -/
theorem card_fourTerm_zero (B : SurfaceChordAlgebra.Diagram S Y) (γ : Fin 3 → C(I, S))
    (hγ : Function.Injective fun p : Fin 3 × I => γ p.1 p.2) (y : Y)
    (hy : ∀ a t, B.toFun (γ a t) = y) (hB : ∀ c ∈ B.chords, ∀ p ∈ c, ∀ a t, p ≠ γ a t) :
    (fourTerm B γ hγ y hy hB 0).chords.card = B.chords.card + 2 := by
  have hc : (fourTerm B γ hγ y hy hB 0).chords =
      insert s(γ 0 1, γ 1 1) (insert s(γ 0 0, γ 2 0) B.chords) :=
    twoMore_chords B γ hγ y hy hB (0, 1) (1, 1) (0, 0) (2, 0) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
  rw [hc, card_insert_insert γ hγ _ hB _ _ _ _ _ _ _ _ (by simp) (by simp)]

/-- In a four-term relation the two diagrams on the left have a chord in common that neither
diagram on the right has, and a chord common to the two diagrams on the right lies in both
diagrams on the left or in neither. -/
theorem common_of_isFourTerm {arcs : (Fin 3 → C(I, S)) → Prop} {D : Fin 4 → SurfaceChordAlgebra.Diagram S Y}
    (h : SurfaceChordAlgebra.Diagram.IsFourTerm arcs D) :
    (∀ c ∈ (D 2).chords, c ∈ (D 3).chords → (c ∈ (D 0).chords ↔ c ∈ (D 1).chords)) ∧
      ∃ c ∈ (D 0).chords, c ∈ (D 1).chords ∧ c ∉ (D 2).chords ∧ c ∉ (D 3).chords := by
  obtain ⟨γ, C, x, -, hγ, -, -, hC, h0, h1, h2, h3⟩ := h
  have hi : ∀ a b t u, γ a t = γ b u ↔ a = b ∧ t = u := fun a b t u =>
    ⟨fun e => Prod.mk.inj (hγ (a₁ := (a, t)) (a₂ := (b, u)) e), fun e => by rw [e.1, e.2]⟩
  have hn : ∀ a b t u, s(γ a t, γ b u) ∉ C := fun a b t u h =>
    hC _ h (γ a t) (Sym2.mem_mk_left _ _) a t rfl
  rw [h0, h1, h2, h3]
  refine ⟨fun c hc2 hc3 => ?_, s(γ 0 1, γ 1 1), by simp, by simp, by simp [hi, hn],
    by simp [hi, hn]⟩
  simp only [Finset.mem_insert] at hc2 hc3 ⊢
  rcases hc2 with rfl | rfl | hc2
  · simp [hi, hn] at hc3
  · simp [hi, hn]
  · simp [hc2]

end FourTerm

section Arcs

variable {Y : Type*} [TopologicalSpace Y]

/-- Two angles less than a full turn apart give different points of the circle. -/
theorem exp_ne_exp {x y : ℝ} (h : x < y) (h' : y < x + 2 * Real.pi) :
    Circle.exp x ≠ Circle.exp y := by
  intro e
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 e
  have hpi := Real.pi_pos
  have hn0 : (n : ℝ) < 0 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have hn1 : (n : ℝ) ≤ -1 := by
    have h0 : n < 0 := by exact_mod_cast hn0
    have h1 : n ≤ -1 := by omega
    exact_mod_cast h1
  nlinarith

/-- Three arcs of the circle numbered `i`, counterclockwise from the angles `0`, `1` and `2`,
each of length `1 / 2`. -/
def arc {m : ℕ} (i : Fin m) (k : Fin 3) : C(I, Fin m × Circle) :=
  ⟨fun t => (i, Circle.exp ((k : ℕ) + t * (1 / 2))), by fun_prop⟩

/-- The angles of the three arcs lie between `0` and `5 / 2`. -/
theorem arc_bounds (k : Fin 3) (t : I) :
    (0 : ℝ) ≤ (k : ℕ) + t * (1 / 2) ∧ ((k : ℕ) : ℝ) + t * (1 / 2) ≤ 5 / 2 := by
  have h1 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
  have h2 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  constructor <;> linarith [t.2.1, t.2.2]

/-- The three arcs are disjoint and without double points. -/
theorem arc_injective {m : ℕ} (i : Fin m) :
    Function.Injective fun p : Fin 3 × I => arc i p.1 p.2 := by
  rintro ⟨k, t⟩ ⟨k', t'⟩ h
  have h1 : Circle.exp ((k : ℕ) + t * (1 / 2)) = Circle.exp ((k' : ℕ) + t' * (1 / 2)) :=
    congrArg Prod.snd h
  have hb := arc_bounds k t
  have hb' := arc_bounds k' t'
  have hpi := Real.two_le_pi
  have h2 : ((k : ℕ) : ℝ) + t * (1 / 2) = (k' : ℕ) + t' * (1 / 2) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact exp_ne_exp hlt (by linarith) h1
    · exact exp_ne_exp hlt (by linarith) h1.symm
  have h3 : (k : ℕ) = (k' : ℕ) := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : ((k : ℕ) : ℝ) + 1 ≤ ((k' : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith [t.2.1, t.2.2, t'.2.1, t'.2.2]
    · have : ((k' : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith [t.2.1, t.2.2, t'.2.1, t'.2.2]
  have h4 : t = t' := by
    apply Subtype.ext
    rw [h3] at h2
    linarith
  rw [Fin.ext h3, h4]

/-- Value. The four-term relation holds in the algebra, for a diagram on `m` circles and the
three arcs of one of the circles. -/
theorem of_fourTerm {m : ℕ} (i : Fin m) (B : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y) (y : Y)
    (hy : ∀ a t, B.toFun (arc i a t) = y) (hB : ∀ c ∈ B.chords, ∀ p ∈ c, ∀ a t, p ≠ arc i a t) :
    of (fourTerm B (arc i) (arc_injective i) y hy hB 0) +
        of (fourTerm B (arc i) (arc_injective i) y hy hB 1) =
      of (fourTerm B (arc i) (arc_injective i) y hy hB 2) +
        of (fourTerm B (arc i) (arc_injective i) y hy hB 3) := by
  simp only [of, ← map_add]
  exact RingQuot.mkAlgHom_rel ℂ (Rel.fourTerm m _ (isFourTerm_fourTerm _ B (arc i)
    (arc_injective i) y hy hB fun k =>
      ⟨i, (k : ℕ), 1 / 2, by norm_num, by linarith [Real.two_le_pi], fun t => rfl⟩))

/-- The diagram on one circle drawn at `y` with one chord, joining the angles `3` and
`7 / 2`. -/
def base (y : Y) : SurfaceChordAlgebra.Diagram (Fin 1 × Circle) Y :=
  chordAt y (Circle.exp 3) (Circle.exp (7 / 2))
    (exp_ne_exp (by norm_num) (by linarith [Real.two_le_pi]))

/-- The chord of this diagram does not meet the three arcs. -/
theorem base_avoids (y : Y) : ∀ c ∈ (base y).chords, ∀ p ∈ c, ∀ a t, p ≠ arc 0 a t := by
  intro c hc p hp a t
  have hb := arc_bounds a t
  have hpi := Real.two_le_pi
  rw [show c = s((0, Circle.exp 3), (0, Circle.exp (7 / 2))) from Finset.mem_singleton.1 hc,
    Sym2.mem_iff] at hp
  rcases hp with rfl | rfl
  · exact fun e => exp_ne_exp (by linarith) (by linarith) (congrArg Prod.snd e).symm
  · exact fun e => exp_ne_exp (by linarith) (by linarith) (congrArg Prod.snd e).symm

/-- Example. A four-term relation among diagrams with three chords on one circle, drawn at a
point: the two diagrams on the left have a chord in common that neither diagram on the right
has, and a chord common to the two diagrams on the right lies in both diagrams on the left or
in neither. -/
theorem exists_rel_fourTerm :
    ∃ D : Fin 4 → SurfaceChordAlgebra.Diagram (Fin 1 × Circle) Unit,
      Rel Unit (FreeAlgebra.ι ℂ ⟨1, D 0⟩ + FreeAlgebra.ι ℂ ⟨1, D 1⟩)
        (FreeAlgebra.ι ℂ ⟨1, D 2⟩ + FreeAlgebra.ι ℂ ⟨1, D 3⟩) ∧
      (D 0).chords.card = 3 ∧
      (∀ c ∈ (D 2).chords, c ∈ (D 3).chords → (c ∈ (D 0).chords ↔ c ∈ (D 1).chords)) ∧
      ∃ c ∈ (D 0).chords, c ∈ (D 1).chords ∧ c ∉ (D 2).chords ∧ c ∉ (D 3).chords := by
  have h := isFourTerm_fourTerm (fun γ => ∀ k, ∃ (a : Fin 1) (θ ε : ℝ), 0 < ε ∧
      ε < 2 * Real.pi ∧ ∀ t : I, γ k t = (a, Circle.exp (θ + t * ε))) (base ()) (arc 0)
    (arc_injective 0) () (fun _ _ => rfl) (base_avoids ()) fun k =>
      ⟨0, (k : ℕ), 1 / 2, by norm_num, by linarith [Real.two_le_pi], fun t => rfl⟩
  refine ⟨_, Rel.fourTerm 1 _ h, ?_, common_of_isFourTerm h⟩
  rw [card_fourTerm_zero]
  rfl

end Arcs

section Invariants

variable {Y : Type*} [TopologicalSpace Y]

/-- The function `1` of the diagrams respects the relations. -/
theorem respects_one : Respects (fun _ : Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) Y => (1 : ℂ)) := by
  intro a b h
  cases h <;> simp

/-- Property. The augmentation: an algebra map to `ℂ` that takes every diagram to `1`. -/
theorem exists_augmentation :
    ∃ ε : SurfaceChordAlgebra Y →ₐ[ℂ] ℂ,
      ∀ (m : ℕ) (D : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y), ε (of D) = 1 :=
  exists_algHom_of_respects respects_one

/-- Property. The algebra is not zero. -/
theorem algebra_one_ne_zero : (1 : SurfaceChordAlgebra Y) ≠ 0 := by
  obtain ⟨ε, -⟩ := exists_augmentation (Y := Y)
  intro h
  have h1 := map_one ε
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The monomial whose degree is the number of chords of a diagram respects the relations. -/
theorem respects_card :
    Respects (fun D : Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) Y => (X : ℂ[X]) ^ D.2.chords.card) := by
  intro a b h
  cases h with
  | unit D => simp [Finset.eq_empty_of_isEmpty D.chords]
  | union m m' u x y h1 h2 h3 =>
    obtain ⟨h, hu⟩ := h3
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [hu, Finset.card_disjUnion,
      Finset.card_image_of_injective _ (Sym2.map.injective
        ((Fin.castAdd_injective _ _).prodMap Function.injective_id)),
      Finset.card_image_of_injective _ (Sym2.map.injective
        ((Fin.natAdd_injective _ _).prodMap Function.injective_id)), pow_add]
  | relabel m g u x h1 hu =>
    simp only [FreeAlgebra.lift_ι_apply]
    rw [hu, Finset.card_image_of_injective _ (Sym2.map.injective
        (g.injective.prodMap Function.injective_id))]
  | homotopy m D D' h =>
    obtain ⟨F, k, e, h0, h1, -, -, -, hk⟩ := h
    simp only [FreeAlgebra.lift_ι_apply]
    rw [← h0, ← h1, (hk 0).2, (hk 1).2]
  | fourTerm m D h =>
    obtain ⟨γ, C, x, -, hγ, -, -, hC, h0, h1, h2, h3⟩ := h
    simp only [map_add, FreeAlgebra.lift_ι_apply]
    rw [h0, h1, h2, h3, card_insert_insert γ hγ C hC _ _ _ _ _ _ _ _ (by simp) (by simp),
      card_insert_insert γ hγ C hC _ _ _ _ _ _ _ _ (by simp) (by simp),
      card_insert_insert γ hγ C hC _ _ _ _ _ _ _ _ (by simp) (by simp),
      card_insert_insert γ hγ C hC _ _ _ _ _ _ _ _ (by simp) (by simp)]

/-- Property. The number of chords is a degree: an algebra map to the polynomials takes a
diagram with `n` chords to `X ^ n`. -/
theorem exists_degree :
    ∃ δ : SurfaceChordAlgebra Y →ₐ[ℂ] ℂ[X],
      ∀ (m : ℕ) (D : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y), δ (of D) = X ^ D.chords.card :=
  exists_algHom_of_respects respects_card

/-- Non-example. Diagrams with different numbers of chords have different classes. -/
theorem of_ne_of_of_card_ne {m m' : ℕ} (D : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y)
    (D' : SurfaceChordAlgebra.Diagram (Fin m' × Circle) Y) (h : D.chords.card ≠ D'.chords.card) :
    of D ≠ of D' := by
  obtain ⟨δ, hδ⟩ := exists_degree (Y := Y)
  intro he
  have h1 := congrArg δ he
  rw [hδ, hδ] at h1
  exact h (by simpa using congrArg Polynomial.natDegree h1)

/-- Non-example. No relation identifies two diagrams with different numbers of chords. -/
theorem not_rel_of_card_ne {m m' : ℕ} (D : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y)
    (D' : SurfaceChordAlgebra.Diagram (Fin m' × Circle) Y) (h : D.chords.card ≠ D'.chords.card) :
    ¬Rel Y (FreeAlgebra.ι ℂ ⟨m, D⟩) (FreeAlgebra.ι ℂ ⟨m', D'⟩) := fun hr =>
  h (by simpa using congrArg Polynomial.natDegree (respects_card hr))

/-- The chords of a diagram on circles that have both ends on one circle. -/
def innerChords {m : ℕ} (D : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y) : Finset (Sym2 (Fin m × Circle)) :=
  D.chords.filter fun c => (c.map Prod.fst).IsDiag

/-- A chord `{p, q}` has both ends on one circle when `p` and `q` lie on the same circle. -/
theorem mk_mem_innerChords {m : ℕ} (D : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y) (p q : Fin m × Circle) :
    s(p, q) ∈ innerChords D ↔ s(p, q) ∈ D.chords ∧ p.1 = q.1 := by
  rw [innerChords, Finset.mem_filter, Sym2.map_mk, Sym2.mk_isDiag_iff]

/-- An injective renumbering of the circles keeps the number of chords with both ends on one
circle. -/
theorem card_filter_image_map {m m' : ℕ} (j : Fin m → Fin m') (hj : Function.Injective j)
    (C : Finset (Sym2 (Fin m × Circle))) :
    ((C.image (Sym2.map (Prod.map j id))).filter fun c => (c.map Prod.fst).IsDiag).card =
      (C.filter fun c => (c.map Prod.fst).IsDiag).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ (Sym2.map.injective
    (hj.prodMap Function.injective_id))]
  refine congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
  have h : Prod.fst ∘ Prod.map j (id : Circle → Circle) = j ∘ Prod.fst := rfl
  rw [Sym2.map_map, h, ← Sym2.map_map, Sym2.isDiag_map hj]

/-- If `k` chords are listed without repetition by their pairs of ends, the chords with a given
property are as many as the indices whose chord has it. -/
theorem card_filter_of_eq_image {S : Type*} {k : ℕ} (C : Finset (Sym2 S)) (f : Fin k → S × S)
    (hC : C = Finset.univ.image fun l => s((f l).1, (f l).2)) (hk : C.card = k)
    (P : Sym2 S → Prop) [DecidablePred P] :
    (C.filter P).card = (Finset.univ.filter fun l => P s((f l).1, (f l).2)).card := by
  subst hC
  have hinj : Set.InjOn (fun l : Fin k => s((f l).1, (f l).2))
      (Finset.univ : Finset (Fin k)) := by
    refine Finset.card_image_iff.1 ?_
    rw [hk, Finset.card_univ, Fintype.card_fin]
  rw [Finset.filter_image,
    Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]

/-- Two chords between four distinct ends of arcs, added to chords that do not meet the arcs:
the chords with a given property are those among the old ones, and each of the two new chords
that has it. -/
theorem card_filter_insert_insert {S : Type*} [TopologicalSpace S] (γ : Fin 3 → C(I, S))
    (hγ : Function.Injective fun p : Fin 3 × I => γ p.1 p.2) (C : Finset (Sym2 S))
    (hC : ∀ c ∈ C, ∀ p ∈ c, ∀ a t, p ≠ γ a t) (a b c d : Fin 3) (t u v w : I)
    (h1 : (a, t) ≠ (c, v)) (h2 : (a, t) ≠ (d, w)) (P : Sym2 S → Prop) [DecidablePred P] :
    ((insert s(γ a t, γ b u) (insert s(γ c v, γ d w) C)).filter P).card =
      (C.filter P).card + (if P s(γ a t, γ b u) then 1 else 0) +
        (if P s(γ c v, γ d w) then 1 else 0) := by
  have hn : ∀ (a b : Fin 3) (t u : I), s(γ a t, γ b u) ∉ C := fun a b t u h =>
    hC _ h (γ a t) (Sym2.mem_mk_left _ _) a t rfl
  have hne : s(γ a t, γ b u) ≠ s(γ c v, γ d w) := fun h => by
    have hm : γ a t ∈ s(γ c v, γ d w) := h ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 hm with h | h
    · exact h1 (hγ h)
    · exact h2 (hγ h)
  have h3 : s(γ c v, γ d w) ∉ C.filter P := fun h => hn _ _ _ _ (Finset.mem_filter.1 h).1
  have h4 : s(γ a t, γ b u) ∉ C.filter P := fun h => hn _ _ _ _ (Finset.mem_filter.1 h).1
  have h5 : s(γ a t, γ b u) ∉ insert s(γ c v, γ d w) (C.filter P) := fun h =>
    (Finset.mem_insert.1 h).elim hne h4
  rw [Finset.filter_insert, Finset.filter_insert]
  split_ifs <;> simp [Finset.card_insert_of_notMem, h3, h4, h5]

/-- The monomial whose degree is the number of chords of a diagram with both ends on one circle
respects the relations: a deformation moves each end of a chord along its circle, and the two
sides of a four-term relation have the same chords of this kind, up to the order of the ends on
the arcs. -/
theorem respects_card_innerChords :
    Respects (fun D : Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) Y =>
      (X : ℂ[X]) ^ (innerChords D.2).card) := by
  intro a b h
  cases h with
  | unit D => simp [innerChords, Finset.eq_empty_of_isEmpty D.chords]
  | union m m' u x y h1 h2 h3 =>
    obtain ⟨h, hu⟩ := h3
    simp only [map_mul, FreeAlgebra.lift_ι_apply, innerChords]
    rw [hu, Finset.filter_disjUnion, Finset.card_disjUnion,
      card_filter_image_map _ (Fin.castAdd_injective _ _),
      card_filter_image_map _ (Fin.natAdd_injective _ _), pow_add]
  | relabel m g u x h1 hu =>
    simp only [FreeAlgebra.lift_ι_apply, innerChords]
    rw [hu, card_filter_image_map _ g.injective]
  | homotopy m D D' h =>
    obtain ⟨F, k, e, h0, h1, -, -, he, hk⟩ := h
    simp only [FreeAlgebra.lift_ι_apply]
    have hcount : ∀ s : I, (innerChords (F s)).card =
        (Finset.univ.filter fun l : Fin k => (e s l).1.1 = (e s l).2.1).card := fun s => by
      rw [innerChords, card_filter_of_eq_image _ (e s) (hk s).1 (hk s).2]
      refine congrArg Finset.card (Finset.filter_congr fun l _ => ?_)
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
    have hconst : ∀ l : Fin k, (e 0 l).1.1 = (e 1 l).1.1 ∧ (e 0 l).2.1 = (e 1 l).2.1 :=
      fun l => ⟨PreconnectedSpace.constant inferInstance
          (f := fun s : I => (e s l).1.1) (by have := he l; fun_prop),
        PreconnectedSpace.constant inferInstance
          (f := fun s : I => (e s l).2.1) (by have := he l; fun_prop)⟩
    rw [← h0, ← h1, hcount 0, hcount 1]
    refine congrArg _ (congrArg Finset.card (Finset.filter_congr fun l _ => ?_))
    rw [(hconst l).1, (hconst l).2]
  | fourTerm m D h =>
    obtain ⟨γ, C, x, harcs, hγ, -, -, hC, h0, h1, h2, h3⟩ := h
    choose c θ ε hc using harcs
    have hfst : ∀ (k : Fin 3) (t : I), (γ k t).1 = c k := fun k t => by rw [(hc k).2.2 t]
    simp only [map_add, FreeAlgebra.lift_ι_apply, innerChords]
    rw [h0, h1, h2, h3,
      card_filter_insert_insert γ hγ C hC _ _ _ _ _ _ _ _ (by simp) (by simp),
      card_filter_insert_insert γ hγ C hC _ _ _ _ _ _ _ _ (by simp) (by simp),
      card_filter_insert_insert γ hγ C hC _ _ _ _ _ _ _ _ (by simp) (by simp),
      card_filter_insert_insert γ hγ C hC _ _ _ _ _ _ _ _ (by simp) (by simp)]
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, hfst]
    rw [add_right_comm (Finset.card _) (if c 0 = c 2 then 1 else 0),
      add_right_comm (Finset.card _) (if c 1 = c 2 then 1 else 0)]

/-- Property. The number of chords with both ends on one circle is a second degree: an algebra
map to the polynomials takes a diagram with `n` such chords to `X ^ n`. -/
theorem exists_innerDegree :
    ∃ δ : SurfaceChordAlgebra Y →ₐ[ℂ] ℂ[X],
      ∀ (m : ℕ) (D : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y), δ (of D) = X ^ (innerChords D).card :=
  exists_algHom_of_respects respects_card_innerChords

/-- Non-example. Diagrams with different numbers of chords that have both ends on one circle
have different classes, whatever their maps and their numbers of circles and of chords. -/
theorem of_ne_of_of_card_innerChords_ne {m m' : ℕ} (D : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y)
    (D' : SurfaceChordAlgebra.Diagram (Fin m' × Circle) Y) (h : (innerChords D).card ≠ (innerChords D').card) :
    of D ≠ of D' := by
  obtain ⟨δ, hδ⟩ := exists_innerDegree (Y := Y)
  intro he
  have h1 := congrArg δ he
  rw [hδ, hδ] at h1
  exact h (by simpa using congrArg Polynomial.natDegree h1)

/-- Non-example. On two circles mapped to a point, a chord with both ends on the first circle
and a chord that joins the two circles have different classes, wherever their ends are: a
deformation cannot carry an end of a chord from one circle to the other. -/
theorem of_single_ne_of_single_joining (y : Y) (z w : Circle) (h : z ≠ w) (u v : Circle) :
    of (single (ContinuousMap.const (Fin 2 × Circle) y) (0, z) (0, w)
        (fun e => h (congrArg Prod.snd e)) rfl) ≠
      of (single (ContinuousMap.const (Fin 2 × Circle) y) (0, u) (1, v)
        (fun e => zero_ne_one (congrArg Prod.fst e)) rfl) := by
  refine of_ne_of_of_card_innerChords_ne _ _ ?_
  have h1 : innerChords (single (ContinuousMap.const (Fin 2 × Circle) y) (0, z) (0, w)
      (fun e => h (congrArg Prod.snd e)) rfl) = {s((0, z), (0, w))} :=
    Finset.filter_true_of_mem fun c hc => by
      rw [Finset.mem_singleton.1 hc, Sym2.map_mk, Sym2.mk_isDiag_iff]
  have h2 : innerChords (single (ContinuousMap.const (Fin 2 × Circle) y) (0, u) (1, v)
      (fun e => zero_ne_one (congrArg Prod.fst e)) rfl) = ∅ :=
    Finset.filter_false_of_mem fun c hc => by
      rw [Finset.mem_singleton.1 hc, Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact zero_ne_one
  rw [h1, h2, Finset.card_singleton, Finset.card_empty]
  exact one_ne_zero

/-- The monomial whose degree is the number of circles of a diagram with base point mapped
into a closed and open subset respects the relations. -/
theorem respects_circlesIn {U : Set Y} (hU : IsClopen U) :
    Respects (fun D : Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) Y =>
      ∏ i : Fin D.1, if D.2.toFun (i, 1) ∈ U then (X : ℂ[X]) else 1) := by
  intro a b h
  cases h with
  | unit D => simp
  | union m m' u x y h1 h2 h3 =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [Fin.prod_univ_add]
    simp only [h1, h2]
  | relabel m g u x h1 hu =>
    simp only [FreeAlgebra.lift_ι_apply]
    rw [← Equiv.prod_comp g]
    simp only [h1]
  | homotopy m D D' h =>
    obtain ⟨F, k, e, h0, h1, -, hc, -, -⟩ := h
    simp only [FreeAlgebra.lift_ι_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hcont : Continuous fun s : I => (F s).toFun (i, 1) :=
      hc.comp (Continuous.prodMk_left (i, (1 : Circle)))
    have key : (F 0).toFun (i, 1) ∈ U ↔ (F 1).toFun (i, 1) ∈ U := by
      rcases isClopen_iff.1 (hU.preimage hcont) with he | he
      · have e0 : (0 : I) ∉ (fun s : I => (F s).toFun (i, 1)) ⁻¹' U := by
          rw [he]
          exact Set.notMem_empty 0
        have e1 : (1 : I) ∉ (fun s : I => (F s).toFun (i, 1)) ⁻¹' U := by
          rw [he]
          exact Set.notMem_empty 1
        exact ⟨fun h => (e0 h).elim, fun h => (e1 h).elim⟩
      · have e0 : (0 : I) ∈ (fun s : I => (F s).toFun (i, 1)) ⁻¹' U := by
          rw [he]
          exact Set.mem_univ 0
        have e1 : (1 : I) ∈ (fun s : I => (F s).toFun (i, 1)) ⁻¹' U := by
          rw [he]
          exact Set.mem_univ 1
        exact ⟨fun _ => e1, fun _ => e0⟩
    rw [h0, h1] at key
    simp only [key]
  | fourTerm m D h =>
    obtain ⟨γ, C, x, -, -, hD, -⟩ := h
    simp only [map_add, FreeAlgebra.lift_ι_apply]
    rw [hD 1, hD 2, hD 3]

/-- Non-example. The algebra remembers the maps: two maps of a circle, one with base point in
a closed and open subset and one with base point outside, give different classes. -/
theorem of_plain_ne_of_isClopen {U : Set Y} (hU : IsClopen U) {f g : C(Fin 1 × Circle, Y)}
    (hf : f (0, 1) ∈ U) (hg : g (0, 1) ∉ U) : of (plain f) ≠ of (plain g) := by
  obtain ⟨φ, hφ⟩ := exists_algHom_of_respects (respects_circlesIn hU)
  intro h
  have h1 := congrArg φ h
  rw [hφ, hφ] at h1
  have h2 : (plain f).toFun (0, 1) ∈ U := hf
  have h3 : (plain g).toFun (0, 1) ∉ U := hg
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton, h2,
    h3, if_true, if_false] at h1
  simpa using congrArg Polynomial.natDegree h1

/-- The loop in the circle that the circle numbered `i` of a diagram traces, seen through a map
`q` of the space to the circle. -/
def loopOf (q : C(Y, Circle)) {m : ℕ} (D : SurfaceChordAlgebra.Diagram (Fin m × Circle) Y) (i : Fin m) :
    C(Circle, Circle) :=
  q.comp (D.toFun.comp ⟨fun z => (i, z), by fun_prop⟩)

/-- The monomial whose degree is the number of circles of a diagram that wind a non-zero number
of times around the circle, seen through a map `q` to the circle, respects the relations. -/
theorem respects_degree (q : C(Y, Circle)) :
    Respects (fun D : Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) Y =>
      ∏ i : Fin D.1, if Circle.degree (loopOf q D.2 i) = 0 then (1 : ℂ[X]) else X) := by
  intro a b h
  cases h with
  | unit D => simp
  | union m m' u x y h1 h2 h3 =>
    have e1 : ∀ i, loopOf q u (Fin.castAdd m' i) = loopOf q x i := fun i =>
      ContinuousMap.ext fun z => congrArg q (h1 i z)
    have e2 : ∀ i, loopOf q u (Fin.natAdd m i) = loopOf q y i := fun i =>
      ContinuousMap.ext fun z => congrArg q (h2 i z)
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [Fin.prod_univ_add]
    simp only [e1, e2]
  | relabel m g u x h1 hu =>
    have e1 : ∀ i, loopOf q u (g i) = loopOf q x i := fun i =>
      ContinuousMap.ext fun z => congrArg q (h1 i z)
    simp only [FreeAlgebra.lift_ι_apply]
    rw [← Equiv.prod_comp g]
    simp only [e1]
  | homotopy m D D' h =>
    obtain ⟨F, k, e, h0, h1, -, hc, -, -⟩ := h
    simp only [FreeAlgebra.lift_ι_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hH : (loopOf q (F 0) i).Homotopic (loopOf q (F 1) i) :=
      ⟨{ toFun := fun p => q ((F p.1).toFun (i, p.2))
         continuous_toFun := q.continuous.comp
           (hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
         map_zero_left := fun _ => rfl
         map_one_left := fun _ => rfl }⟩
    rw [h0, h1] at hH
    rw [Circle.degree_eq_of_homotopic hH]
  | fourTerm m D h =>
    obtain ⟨γ, C, x, -, -, hD, -⟩ := h
    have e : ∀ r i, loopOf q (D r) i = loopOf q (D 0) i := fun r i =>
      ContinuousMap.ext fun z => congrArg q (congrArg (fun f : C(Fin m × Circle, Y) => f (i, z))
        (hD r))
    simp only [map_add, FreeAlgebra.lift_ι_apply, e 1, e 2, e 3]

end Invariants

section Torus

/-- Example. On the torus: a circle wound twice around the first factor, with a chord joining
the two points that go to the base point. -/
def doubleLoop : SurfaceChordAlgebra.Diagram (Fin 1 × Circle) (Circle × Circle) :=
  single ⟨fun p => (p.2 ^ 2, 1), by fun_prop⟩ (0, Circle.exp 0) (0, Circle.exp Real.pi)
    (fun e => exp_ne_exp Real.pi_pos (by linarith [Real.pi_pos]) (congrArg Prod.snd e))
    (by
      have h : Circle.exp Real.pi ^ 2 = 1 := by
        rw [pow_two, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
      simp [h])

/-- Example. On the torus the class of this diagram is not that of a diagram without
chords. -/
theorem of_doubleLoop_ne_of_plain {m : ℕ} (f : C(Fin m × Circle, Circle × Circle)) :
    of doubleLoop ≠ of (plain f) :=
  of_ne_of_of_card_ne _ _ (by simp [doubleLoop, single, plain])

/-- Example. On the torus the algebra remembers the maps: a circle going once around the first
factor and a circle mapped to a point have different classes. -/
theorem of_plain_meridian_ne_of_plain_const :
    of (plain (⟨fun p => (p.2, 1), by fun_prop⟩ : C(Fin 1 × Circle, Circle × Circle))) ≠
      of (plain (ContinuousMap.const (Fin 1 × Circle) ((1 : Circle), (1 : Circle)))) := by
  obtain ⟨φ, hφ⟩ := exists_algHom_of_respects (respects_degree (ContinuousMap.fst (α := Circle)
    (β := Circle)))
  intro h
  have h1 := congrArg φ h
  rw [hφ, hφ] at h1
  have e1 : loopOf ContinuousMap.fst (plain (⟨fun p => (p.2, 1), by fun_prop⟩ :
      C(Fin 1 × Circle, Circle × Circle))) 0 = ContinuousMap.id Circle := rfl
  have e2 : loopOf ContinuousMap.fst (plain (ContinuousMap.const (Fin 1 × Circle)
      ((1 : Circle), (1 : Circle)))) 0 = ContinuousMap.const Circle 1 := rfl
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton, e1, e2,
    Circle.degree_id, Circle.degree_const, if_true] at h1
  simpa using congrArg Polynomial.natDegree h1

end Torus

end

end SurfaceChordAlgebra.Sanity
