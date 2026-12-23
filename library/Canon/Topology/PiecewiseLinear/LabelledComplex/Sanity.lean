import Canon.Topology.PiecewiseLinear.LabelledComplex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.WellFounded
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finsupp.Encodable

open Geometry TensorProduct

namespace LabelledComplexSanity

/-- The standard ordered `n`-simplex `Δⁿ`: all nonempty subsets of `Fin (n+1)`, ordered by `<`. -/
def stdSimplex (n : ℕ) : OrderedSimplicialComplex (Fin (n + 1)) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ hb => hb⟩
  lt := (· < ·)
  exists_mem_of_lt := fun _ =>
    ⟨Finset.univ, Finset.univ_nonempty, Finset.mem_univ _, Finset.mem_univ _⟩
  irrefl := lt_irrefl
  trans := fun _ _ _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂
  total := fun _ _ _ _ _ _ h => lt_or_gt_of_ne h

/-- `Δⁿ` with every edge labelled `f e`. -/
def labStd {I : Type*} (n : ℕ) (f : Finset (Fin (n + 1)) → I) :
    LabelledSimplicialComplex (Fin (n + 1)) I :=
  { toOrderedSimplicialComplex := stdSimplex n, label := fun e => f e.1 }

/-- A strictly increasing self-map of `Fin n` is the identity. -/
lemma strictMono_eq_id {n : ℕ} {t : Fin n → Fin n} (ht : StrictMono t) : t = id :=
  (ht.range_inj strictMono_id).1 (by
    rw [Set.range_id, Set.range_eq_univ]
    exact Finite.injective_iff_surjective.1 ht.injective)

/-- `Δⁿ` has exactly one ordered `n`-simplex. -/
instance uniqueTop {I : Type*} (n : ℕ) (f : Finset (Fin (n + 1)) → I) :
    Unique ((labStd n f).OrderedSimplex n) where
  default := ⟨id, fun _ _ h => h, ⟨Finset.univ, Finset.univ_nonempty, fun _ => Finset.mem_univ _⟩⟩
  uniq t := Subtype.ext (strictMono_eq_id (fun i j h => t.2.1 i j h))

/-- The labelled complexes on `Δ¹` with labels in `Bool` correspond to the label of its edge. -/
def labelDelta1Equiv :
    {M : LabelledSimplicialComplex (Fin 2) Bool // M.toOrderedSimplicialComplex = stdSimplex 1} ≃
      Bool where
  toFun M := M.1.label ⟨{0, 1}, by
    rw [show M.1.faces = (stdSimplex 1).faces from congrArg (fun K => K.faces) M.2]
    exact ⟨show ({0, 1} : Finset (Fin 2)).Nonempty from Finset.insert_nonempty _ _, by decide⟩⟩
  invFun b := ⟨labStd 1 fun _ => b, rfl⟩
  left_inv := by
    rintro ⟨⟨K, l⟩, hK⟩
    obtain rfl : K = stdSimplex 1 := hK
    refine Subtype.ext ?_
    change LabelledSimplicialComplex.mk _ _ = LabelledSimplicialComplex.mk _ _
    congr 1
    funext e
    have h2 : e.1.card = 2 := e.2.2
    have he : e.1 = Finset.univ := Finset.eq_univ_of_card _ (by simpa using h2)
    show l ⟨{0, 1}, _⟩ = l e
    exact congrArg l (Subtype.ext (by
      rw [he]; exact (show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide)))
  right_inv _ := rfl

/-- A labelling of `Δ¹` by `Bool` is exactly one label on its one edge: there are two. -/
theorem card_labelled_delta1 :
    Nat.card {M : LabelledSimplicialComplex (Fin 2) Bool //
      M.toOrderedSimplicialComplex = stdSimplex 1} = 2 := by
  rw [Nat.card_congr labelDelta1Equiv, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The identity is compatible with any labelling, for any duality. -/
theorem isCompatibleIsomorphism_id {ι I : Type*} [DecidableEq ι] (dual : I → I)
    (M : LabelledSimplicialComplex ι I) : M.IsCompatibleIsomorphism dual M id := by
  refine ⟨⟨fun s hs => by simpa using hs, fun _ _ _ _ h => h, fun t ht => ⟨t, ht, by simp⟩⟩,
    fun v w h => ⟨fun _ => rfl, fun h' => ?_⟩⟩
  obtain ⟨s, hs, hv, hw⟩ := M.exists_mem_of_lt h
  exact (M.irrefl v (M.trans s hs v hv w hw v hv h h')).elim

/-- Test (uniqueness): on `Δ¹`, the identity is compatible from label `b` to label `b'`
only if `b' = b`. -/
theorem isCompatibleIsomorphism_id_iff (b b' : Bool) :
    (labStd 1 fun _ => b).IsCompatibleIsomorphism (!·) (labStd 1 fun _ => b') id ↔ b' = b :=
  ⟨fun h => (h.2 0 1 (show (0 : Fin 2) < 1 by decide)).1 (show (0 : Fin 2) < 1 by decide),
    fun h => by subst h; exact isCompatibleIsomorphism_id _ _⟩

lemma isCombinatorialIsomorphism_rev :
    (stdSimplex 1).IsCombinatorialIsomorphism (stdSimplex 1).toPreAbstractSimplicialComplex
      Fin.rev :=
  ⟨fun _ hs => Finset.Nonempty.image hs _, fun _ _ _ _ h => Fin.rev_injective h,
    fun t ht => ⟨t.image Fin.rev, Finset.Nonempty.image ht _, by
      rw [Finset.image_image]; simp [Function.comp_def]⟩⟩

/-- The flip of `Δ¹` reverses its edge, so it is compatible from label `b` to label `!b`. -/
theorem isCompatibleIsomorphism_rev (b : Bool) :
    (labStd 1 fun _ => b).IsCompatibleIsomorphism (!·) (labStd 1 fun _ => !b) Fin.rev :=
  ⟨isCombinatorialIsomorphism_rev, fun _ _ h =>
    ⟨fun h' => absurd h (lt_asymm (Fin.rev_lt_rev.1 h')), fun _ => rfl⟩⟩

/-- Non-instance: the flip of `Δ¹` is not compatible from label `b` to the same label `b`. -/
theorem not_isCompatibleIsomorphism_rev (b : Bool) :
    ¬ (labStd 1 fun _ => b).IsCompatibleIsomorphism (!·) (labStd 1 fun _ => b) Fin.rev := by
  intro h
  have := (h.2 0 1 (show (0 : Fin 2) < 1 by decide)).2
    (show Fin.rev (1 : Fin 2) < Fin.rev 0 by decide)
  change b = !b at this
  cases b <;> simp at this

/-- Degenerate: the collapse of `Δ¹` onto the vertex `0` is a combinatorial map but not a
combinatorial isomorphism (it is not injective on vertices). -/
theorem not_isCombinatorialIsomorphism_const :
    ¬ (stdSimplex 1).IsCombinatorialIsomorphism (stdSimplex 1).toPreAbstractSimplicialComplex
      fun _ => 0 := by
  rintro ⟨-, hinj, -⟩
  have h := @hinj 0 (show ({0} : Finset (Fin 2)).Nonempty from Finset.singleton_nonempty _)
    1 (show ({1} : Finset (Fin 2)).Nonempty from Finset.singleton_nonempty _) rfl
  exact absurd h (by decide)

/-- Test spaces `H(a, b, c) = ℚ^a`. -/
def Hq : ℕ → ℕ → ℕ → ModuleCat.{0} ℚ := fun a _ _ => ModuleCat.of ℚ (Fin a → ℚ)

/-- The positively oriented triangle has state space `H(a,b,c)` itself (not its dual). -/
theorem triangleStateSpace_one {k : Type} [Field k] {I : Type*} (H : I → I → I → ModuleCat.{0} k)
    (a b c : I) : triangleStateSpace H 1 a b c = H a b c :=
  if_pos rfl

/-- The negatively oriented triangle has state space the dual `H(a,b,c)*`. -/
theorem triangleStateSpace_neg_one {k : Type} [Field k] {I : Type*}
    (H : I → I → I → ModuleCat.{0} k) (a b c : I) :
    triangleStateSpace H (-1) a b c = ModuleCat.of k (Module.Dual k (H a b c)) :=
  if_neg (by decide)

/-- `H(2,3,5)* = (ℚ²)*` has dimension `2`: the labels keep their order `∂₀ ↦ a`. -/
theorem finrank_triangleStateSpace_neg :
    Module.finrank ℚ (triangleStateSpace Hq (-1) 2 3 5) = 2 := by
  rw [triangleStateSpace_neg_one]
  change Module.finrank ℚ (Module.Dual ℚ (Fin 2 → ℚ)) = 2
  rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]

instance isEmpty_triangles_delta1 {I : Type*} (f : Finset (Fin 2) → I) :
    IsEmpty ((labStd 1 f).OrderedSimplex 2) :=
  ⟨fun t => by
    have := Fintype.card_le_of_injective t.1
      (show StrictMono t.1 from fun i j h => t.2.1 i j h).injective
    simp at this⟩

/-- Degenerate: a complex without triangles (`Δ¹`) has state space the ground field. -/
theorem finrank_stateSpace_delta1 (ε : (labStd 1 fun _ => (0 : ℕ)).OrderedSimplex 2 → ℤˣ) :
    Module.finrank ℚ ((labStd 1 fun _ => (0 : ℕ)).stateSpace Hq ε) = 1 := by
  rw [(PiTensorProduct.isEmptyEquiv _).finrank_eq, Module.finrank_self]

/-- One negative triangle `Δ²` with `∂₀ ↦ 3, ∂₁ ↦ 2, ∂₂ ↦ 1` (vertex sums): state space `(ℚ³)*`. -/
theorem finrank_stateSpace_delta2_neg :
    Module.finrank ℚ
      ((labStd 2 fun e => e.sum fun i => (i : ℕ)).stateSpace Hq fun _ => -1) = 3 := by
  rw [(PiTensorProduct.subsingletonEquiv default).finrank_eq]
  change Module.finrank ℚ (triangleStateSpace Hq (-1) 3 2 1) = 3
  rw [triangleStateSpace_neg_one]
  change Module.finrank ℚ (Module.Dual ℚ (Fin 3 → ℚ)) = 3
  rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]

open scoped Classical in
/-- The vertex list of an ordered `n`-simplex of `M`, realised as basis vectors, is an ordered
face of the realisation of `M`. -/
lemma isOrderedFace_orderedSimplex {ι : Type*} {n : ℕ} (M : SimplicialManifold ι n)
    (t : M.OrderedSimplex n) :
    (SimplicialComplex.onFinsupp (𝕜 := ℝ) M.toPreAbstractSimplicialComplex).IsOrderedFace
      (fun i => Finsupp.single (t.1 i) (1 : ℝ)) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · have h : t.1 i = t.1 j := Finsupp.single_left_injective one_ne_zero hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact M.irrefl _ (h ▸ t.2.1 i j hlt)
    · exact M.irrefl _ (h ▸ t.2.1 j i hlt)
  · obtain ⟨s, hs, hts⟩ := t.2.2
    refine ⟨Finset.univ.image t.1, (M.isRelLowerSet_faces hs).2
      (fun v hv => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv; exact hts i)
      (Finset.univ_nonempty.image _), ?_⟩
    change Finset.image (fun i => Finsupp.single i (1 : ℝ)) (Finset.univ.image t.1) = _
    rw [Finset.image_image]
    rfl

open scoped Classical in
/-- The sign of an ordered top simplex is the value of the orientation on its vertex list. -/
theorem coe_sign {ι : Type*} {n : ℕ} (M : SimplicialManifold ι n) (t : M.OrderedSimplex n) :
    ((M.sign t : ℤˣ) : ℤ) = M.orientation.toFun (fun i => Finsupp.single (t.1 i) (1 : ℝ)) := by
  unfold SimplicialManifold.sign
  rcases M.orientation.toFun_eq_one_or _ (isOrderedFace_orderedSimplex M t) with h | h <;>
    simp [h]

open scoped Classical in
/-- Reversing the orientation of `M` negates the sign of every ordered top simplex. -/
theorem sign_reverse {ι : Type*} {n : ℕ} (M : SimplicialManifold ι n) (t : M.OrderedSimplex n) :
    ({ M with orientation := M.orientation.reverse } : SimplicialManifold ι n).sign t =
      -M.sign t := by
  apply Units.ext
  rw [Units.val_neg, coe_sign, coe_sign]
  rfl

open scoped Classical in
/-- `SimplicialManifold.sign` agrees with the imported `SimplicialManifold.simplexSign` on the
vertex set of the ordered simplex: the vertex of rank `i` in `{t 0, …, t n}` is `t i`. -/
theorem sign_eq_simplexSign {ι : Type*} [DecidableEq ι] {n : ℕ} (M : SimplicialManifold ι n)
    (t : M.OrderedSimplex n) :
    M.sign t = M.simplexSign (Finset.univ.image t.1) := by
  obtain ⟨s, hs, hts⟩ := t.2.2
  have hlt : ∀ j k, M.lt (t.1 j) (t.1 k) ↔ j < k := fun j k =>
    ⟨fun h => lt_of_not_ge fun hkj => (hkj.lt_or_eq).elim
      (fun hkj => M.irrefl _ (M.trans s hs _ (hts j) _ (hts k) _ (hts j) h (t.2.1 k j hkj)))
      (fun hkj => M.irrefl _ (hkj ▸ h)), t.2.1 j k⟩
  have hinj : Function.Injective t.1 := fun j k h =>
    le_antisymm (not_lt.1 fun hkj => M.irrefl _ (h ▸ (hlt k j).2 hkj))
      (not_lt.1 fun hjk => M.irrefl _ (h ▸ (hlt j k).2 hjk))
  have hrank : ∀ j, ((Finset.univ.image t.1).filter fun w => M.lt w (t.1 j)).card = j := by
    intro j
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    simp only [hlt]
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have hf : (fun i : Fin (n + 1) => ∑ v ∈ (Finset.univ.image t.1).filter
      (fun v => ((Finset.univ.image t.1).filter fun w => M.lt w v).card = i),
        Finsupp.single v (1 : ℝ)) = fun i => Finsupp.single (t.1 i) 1 := by
    funext i
    rw [show (Finset.univ.image t.1).filter
        (fun v => ((Finset.univ.image t.1).filter fun w => M.lt w v).card = i) = {t.1 i} by
      ext v
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, rfl⟩, hj⟩
        rw [hrank, Fin.val_inj] at hj
        rw [hj]
      · rintro rfl
        exact ⟨⟨i, rfl⟩, hrank i⟩, Finset.sum_singleton]
  unfold SimplicialManifold.sign SimplicialManifold.simplexSign
  simp only [hf]

/-- Typing regression (BW Definition 1.5):
`Z₊ : H(e₂₃,e₀₃,e₀₂) ⊗ H(e₁₂,e₀₂,e₀₁) → H(e₂₃,e₁₃,e₁₂) ⊗ H(e₁₃,e₀₃,e₀₁)`. -/
theorem pos_type {k : Type} [Field k] {I : Type*} {H : I → I → I → ModuleCat.{0} k}
    (Z : TetrahedronPartitionFunction H) (e : SimplexLabelling 3 I) :
    ∃ f : (H (e ⟨(2, 3), by decide⟩) (e ⟨(0, 3), by decide⟩) (e ⟨(0, 2), by decide⟩) ⊗[k]
        H (e ⟨(1, 2), by decide⟩) (e ⟨(0, 2), by decide⟩) (e ⟨(0, 1), by decide⟩)) →ₗ[k]
      (H (e ⟨(2, 3), by decide⟩) (e ⟨(1, 3), by decide⟩) (e ⟨(1, 2), by decide⟩) ⊗[k]
        H (e ⟨(1, 3), by decide⟩) (e ⟨(0, 3), by decide⟩) (e ⟨(0, 1), by decide⟩)), f = Z.pos e :=
  ⟨_, rfl⟩

/-- Typing regression (BW Definition 1.5): `Z₋` goes the reverse way, from the `+` faces to the
`-` faces. -/
theorem neg_type {k : Type} [Field k] {I : Type*} {H : I → I → I → ModuleCat.{0} k}
    (Z : TetrahedronPartitionFunction H) (e : SimplexLabelling 3 I) :
    ∃ f : (H (e ⟨(2, 3), by decide⟩) (e ⟨(1, 3), by decide⟩) (e ⟨(1, 2), by decide⟩) ⊗[k]
        H (e ⟨(1, 3), by decide⟩) (e ⟨(0, 3), by decide⟩) (e ⟨(0, 1), by decide⟩)) →ₗ[k]
      (H (e ⟨(2, 3), by decide⟩) (e ⟨(0, 3), by decide⟩) (e ⟨(0, 2), by decide⟩) ⊗[k]
        H (e ⟨(1, 2), by decide⟩) (e ⟨(0, 2), by decide⟩) (e ⟨(0, 1), by decide⟩)), f = Z.neg e :=
  ⟨_, rfl⟩

/-- Degenerate: zero maps form a partition function, so the structure imposes no hidden laws. -/
theorem nonempty_tetrahedronPartitionFunction {k : Type} [Field k] {I : Type*}
    (H : I → I → I → ModuleCat.{0} k) : Nonempty (TetrahedronPartitionFunction H) :=
  ⟨⟨fun _ => 0, fun _ => 0⟩⟩

/-- Characterisation: a partition function is determined by its two families `Z₊`, `Z₋`. -/
theorem tetrahedronPartitionFunction_ext_iff {k : Type} [Field k] {I : Type*}
    {H : I → I → I → ModuleCat.{0} k} (Z Z' : TetrahedronPartitionFunction H) :
    Z = Z' ↔ Z.pos = Z'.pos ∧ Z.neg = Z'.neg := by
  rcases Z with ⟨p, n⟩
  rcases Z' with ⟨p', n'⟩
  simp

/-- The four face spaces of `Δ³` with edge `{i, j}` labelled `lab {i, j}`, as in BW
Definition 1.5 (`H(∂₁A) = H(e₂₃, e₀₃, e₀₂)`, …). -/
theorem faceSpace_std {k : Type} [Field k] {I : Type*} (H : I → I → I → ModuleCat.{0} k)
    (lab : Finset (Fin 4) → I) :
    let e := (labStd 3 lab).simplexLabelling default
    e.faceSpace H 0 = H (lab {2, 3}) (lab {1, 3}) (lab {1, 2}) ∧
    e.faceSpace H 1 = H (lab {2, 3}) (lab {0, 3}) (lab {0, 2}) ∧
    e.faceSpace H 2 = H (lab {1, 3}) (lab {0, 3}) (lab {0, 1}) ∧
    e.faceSpace H 3 = H (lab {1, 2}) (lab {0, 2}) (lab {0, 1}) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The face `∂₁` of the top simplex of `Δ³` omits vertex `1`: its vertex list is `0, 2, 3`. -/
theorem orderedSimplex_face_one {I : Type*} (lab : Finset (Fin 4) → I) :
    ((default : (labStd 3 lab).OrderedSimplex 3).face 1).1 = ![0, 2, 3] := by
  funext i
  fin_cases i <;> rfl

/-- The labelling `e_ij = 10 i + j` of the standard tetrahedron: all six edge labels differ. -/
def tenLabelling : SimplexLabelling 3 ℕ := fun p => 10 * p.1.1.val + p.1.2.val

/-- Test (BW Definition 1.5): the label triples `(e₁₂, e₀₂, e₀₁)` of the faces `∂₀, …, ∂₃` of
the tetrahedron labelled `e_ij = 10 i + j` are those of `H(e₂₃,e₁₃,e₁₂)`, `H(e₂₃,e₀₃,e₀₂)`,
`H(e₁₃,e₀₃,e₀₁)`, `H(e₁₂,e₀₂,e₀₁)`: `∂_i` omits vertex `i`. Catches a face map numbering the
omitted vertex the wrong way round (`∂_i` omitting vertex `3 - i`), which reverses the list.
Catalogue: qt-def-partition-function-of-a-labelled-tetrahedron. -/
theorem face_tenLabelling :
    [0, 1, 2, 3].map (fun i : Fin 4 =>
      (SimplexLabelling.face tenLabelling i ⟨(1, 2), by decide⟩,
        SimplexLabelling.face tenLabelling i ⟨(0, 2), by decide⟩,
        SimplexLabelling.face tenLabelling i ⟨(0, 1), by decide⟩)) =
      [(23, 13, 12), (23, 3, 2), (13, 3, 1), (12, 2, 1)] := by
  decide

/-- One-dimensional test spaces `H(a,b,c) = ℚ`. -/
def H1 : Unit → Unit → Unit → ModuleCat.{0} ℚ := fun _ _ _ => ModuleCat.of ℚ ℚ

instance finite_H1 (a b c : Unit) : Module.Finite ℚ (H1 a b c) :=
  inferInstanceAs (Module.Finite ℚ ℚ)

/-- BW Definition 1.5 imposes no law on `Z₊`, `Z₋`: they are arbitrary linear maps, and with the
nonzero spaces `H(a,b,c) = ℚ` both may vanish on every labelling. Catches a notion requiring the
partition functions to be linear isomorphisms (never zero between nonzero spaces).
Catalogue: qt-def-partition-function-of-a-labelled-tetrahedron. -/
theorem exists_tetrahedronPartitionFunction_zero :
    ∃ Z : TetrahedronPartitionFunction H1, ∀ e, Z.pos e = 0 ∧ Z.neg e = 0 :=
  ⟨⟨fun _ => 0, fun _ => 0⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- Scalar partition functions `Z₊ = 2`, `Z₋ = 3`. -/
def Z23 : TetrahedronPartitionFunction H1 :=
  ⟨fun _ => (2 : ℚ) • LinearMap.id, fun _ => (3 : ℚ) • LinearMap.id⟩

instance uniqueStates {ι : Type*} [DecidableEq ι] (M : LabelledSimplicialComplex ι Unit) :
    Unique (∀ t : M.OrderedSimplex 2,
      Fin (Module.finrank ℚ ((M.simplexLabelling t).triangleSpace H1))) :=
  @Pi.unique _ _ fun _ => by
    change Unique (Fin (Module.finrank ℚ ℚ))
    rw [Module.finrank_self]
    infer_instance

lemma coeff_Z23 (e : SimplexLabelling 3 Unit) (ε : ℤˣ)
    (x : ∀ i, Fin (Module.finrank ℚ (e.faceSpace H1 i))) :
    Z23.coeff e ε x = if ε = 1 then 2 else 3 := by
  have h0 : 0 < Module.finrank ℚ ℚ := by rw [Module.finrank_self]; exact Nat.one_pos
  obtain rfl : x = fun _ => ⟨0, h0⟩ := funext fun i =>
    Fin.ext (Nat.lt_one_iff.1 ((x i).2.trans_eq (Module.finrank_self ℚ)))
  rw [TetrahedronPartitionFunction.coeff]
  dsimp only
  split_ifs
  · change ((Module.finBasis ℚ ℚ).tensorProduct (Module.finBasis ℚ ℚ)).repr ((2 : ℚ) •
      (Module.finBasis ℚ ℚ ⟨0, h0⟩ ⊗ₜ[ℚ] Module.finBasis ℚ ℚ ⟨0, h0⟩)) (⟨0, h0⟩, ⟨0, h0⟩) = 2
    simp [Module.Basis.tensorProduct_repr_tmul_apply]
  · change ((Module.finBasis ℚ ℚ).tensorProduct (Module.finBasis ℚ ℚ)).repr ((3 : ℚ) •
      (Module.finBasis ℚ ℚ ⟨0, h0⟩ ⊗ₜ[ℚ] Module.finBasis ℚ ℚ ⟨0, h0⟩)) (⟨0, h0⟩, ⟨0, h0⟩) = 3
    simp [Module.Basis.tensorProduct_repr_tmul_apply]

/-- The single positive tetrahedron `+Δ³` with `Z₊ = 2`: the state sum is `2`. -/
theorem stateSum_delta3_pos : (labStd 3 fun _ => ()).stateSum (fun _ => 1) Z23 = 2 := by
  rw [LabelledSimplicialComplex.stateSum, finsum_unique, finprod_unique, coeff_Z23, if_pos rfl]

/-- The single negative tetrahedron `-Δ³` with `Z₋ = 3`: the state sum is `3`. -/
theorem stateSum_delta3_neg : (labStd 3 fun _ => ()).stateSum (fun _ => -1) Z23 = 3 := by
  rw [LabelledSimplicialComplex.stateSum, finsum_unique, finprod_unique, coeff_Z23,
    if_neg (by decide)]

/-- A vertex type with no vertices and no `DecidableEq` instance of its own. -/
inductive NoVertex : Type

/-- The empty complex. -/
def emptyComplex : OrderedSimplicialComplex NoVertex where
  faces := ∅
  isRelLowerSet_faces := fun _ h => h.elim
  lt := fun _ _ => False
  exists_mem_of_lt := False.elim
  irrefl := fun _ h => h
  trans := fun _ h => h.elim
  total := fun _ h => h.elim

open scoped Classical in
lemma onFinsupp_empty_faces :
    (SimplicialComplex.onFinsupp (𝕜 := ℝ)
      emptyComplex.toPreAbstractSimplicialComplex).faces = ∅ := by
  change (emptyComplex.toPreAbstractSimplicialComplex.map _).faces = ∅
  simp [PreAbstractSimplicialComplex.map, emptyComplex]

open scoped Classical in
lemma emptyComplex_closed : (SimplicialComplex.onFinsupp (𝕜 := ℝ)
    emptyComplex.toPreAbstractSimplicialComplex).IsCombinatorialManifold 3 :=
  ⟨by rw [onFinsupp_empty_faces]; exact Set.finite_empty,
    fun v hv => by simp [SimplicialComplex.mem_vertices, onFinsupp_empty_faces] at hv⟩

instance isEmpty_tetrahedra_delta2 {I : Type*} (f : Finset (Fin 3) → I) :
    IsEmpty ((labStd 2 f).OrderedSimplex 3) :=
  ⟨fun t => by
    have := Fintype.card_le_of_injective t.1
      (show StrictMono t.1 from fun i j h => t.2.1 i j h).injective
    simp at this⟩

/-- Degenerate: `Δ²` has no tetrahedra, so its state sum is the trace of the identity of `V(Δ²)`,
the dimension of `H(e₁₂, e₀₂, e₀₁)`, whatever the signs and partition functions. A state sum
over each tetrahedron's own face states (`∏_τ Σ_x`, no triangle states shared) gives `1`. -/
theorem stateSum_delta2 {k : Type} [Field k] {I : Type*} {H : I → I → I → ModuleCat.{0} k}
    [∀ a b c, Module.Finite k (H a b c)] (lab : Finset (Fin 3) → I)
    (ε : (labStd 2 lab).OrderedSimplex 3 → ℤˣ) (Z : TetrahedronPartitionFunction H) :
    (labStd 2 lab).stateSum ε Z = Module.finrank k (H (lab {1, 2}) (lab {0, 2}) (lab {0, 1})) := by
  classical
  rw [LabelledSimplicialComplex.stateSum, finsum_eq_sum_of_fintype]
  simp only [finprod_of_isEmpty, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.prod_unique, Fintype.card_fin, nsmul_one]
  rfl

/-- The vertex cochain `c = (0, 1, 0, 0)` on `Fin 4`. -/
def cDW : Fin 4 → ZMod 2 := ![0, 1, 0, 0]

/-- The vertex function `c' = (1, 1, 0, 0)` on `Fin 4`. -/
def cOne : Fin 4 → ZMod 2 := ![1, 1, 0, 0]

/-- `Δ³` with the edge `{v, w}` labelled by the ℤ/2 coboundary `c v + c w` of `cDW`: `1` on the
three edges at the vertex `1`, `0` on the three others. -/
abbrev tetraDW : LabelledSimplicialComplex (Fin 4) (ZMod 2) := labStd 3 fun e => e.sum cDW

/-- `Δ³` with the edge `{v, w}` labelled `c' v * c' w`: `1` on `{0, 1}` only. -/
abbrev tetraOne : LabelledSimplicialComplex (Fin 4) (ZMod 2) := labStd 3 fun e => e.prod cOne

/-- The edge `{0, 1}` of `Δ³`. -/
def edge01 : {e : Finset (Fin 4) // e ∈ (stdSimplex 3).faces ∧ e.card = 2} :=
  ⟨{0, 1}, Finset.insert_nonempty _ _, by decide⟩

/-- The edge `{0, 2}` of `Δ³`. -/
def edge02 : {e : Finset (Fin 4) // e ∈ (stdSimplex 3).faces ∧ e.card = 2} :=
  ⟨{0, 2}, Finset.insert_nonempty _ _, by decide⟩

/-- The labelling of `tetraDW` is not constant: `e₀₁ = 1`, `e₀₂ = 0`. -/
theorem tetraDW_label : tetraDW.label edge01 = 1 ∧ tetraDW.label edge02 = 0 := by decide

/-- `tetraOne` carries `1` on `{0, 1}` and `0` on `{0, 2}`. -/
theorem tetraOne_label : tetraOne.label edge01 = 1 ∧ tetraOne.label edge02 = 0 := by decide

/-- The ℤ/2 sum `e₁₂ + e₀₂ + e₀₁` of the three edge labels of a labelled triangle (the arguments
of its state space `H(e₁₂, e₀₂, e₀₁)`). -/
def faceSum (f : SimplexLabelling 2 (ZMod 2)) : ZMod 2 :=
  f ⟨(1, 2), by decide⟩ + f ⟨(0, 2), by decide⟩ + f ⟨(0, 1), by decide⟩

/-- A labelled tetrahedron is *flat* (admissible for ℤ/2 Dijkgraaf–Witten) when each of its four
faces has edge-label sum `0`. -/
abbrev IsFlat (e : SimplexLabelling 3 (ZMod 2)) : Prop := ∀ i : Fin 4, faceSum (e.face i) = 0

/-- The ℤ/2 coboundary `{v, w} ↦ c v + c w` of a vertex cochain `c` is flat on every ordered
triangle of any complex: the three edge labels sum to `2 (c t₀ + c t₁ + c t₂) = 0`. -/
theorem faceSum_coboundary {ι : Type*} [DecidableEq ι] (M : LabelledSimplicialComplex ι (ZMod 2))
    (c : ι → ZMod 2) (hM : ∀ e, M.label e = e.1.sum c) (t : M.OrderedSimplex 2) :
    faceSum (M.simplexLabelling t) = 0 := by
  have key : ∀ (i j : Fin 3) (h : i < j),
      M.simplexLabelling t ⟨(i, j), h⟩ = c (t.1 i) + c (t.1 j) := by
    intro i j h
    have hne : t.1 i ≠ t.1 j := fun heq => by
      have h' := t.2.1 i j h
      rw [heq] at h'
      exact M.irrefl _ h'
    rw [show M.simplexLabelling t ⟨(i, j), h⟩ = M.label (M.edgeOfLt (t.2.1 i j h)) from rfl, hM]
    exact Finset.sum_pair hne
  have h2 : ∀ x y z : ZMod 2, y + z + (x + z) + (x + y) = 0 := by decide
  unfold faceSum
  rw [key 1 2, key 0 2, key 0 1]
  exact h2 _ _ _

/-- Every tetrahedron of a coboundary-labelled complex is flat (its faces are the labelled
triangles `∂ᵢ τ`). -/
theorem isFlat_coboundary {ι : Type*} [DecidableEq ι] (M : LabelledSimplicialComplex ι (ZMod 2))
    (c : ι → ZMod 2) (hM : ∀ e, M.label e = e.1.sum c) (τ : M.OrderedSimplex 3) :
    IsFlat (M.simplexLabelling τ) := fun i =>
  faceSum_coboundary M c hM (τ.face i)

/-- One-dimensional state spaces `H(a, b, c) = ℚ` for all ℤ/2 labels. -/
def HDW : ZMod 2 → ZMod 2 → ZMod 2 → ModuleCat.{0} ℚ := fun _ _ _ => ModuleCat.of ℚ ℚ

instance finite_HDW (a b c : ZMod 2) : Module.Finite ℚ (HDW a b c) :=
  inferInstanceAs (Module.Finite ℚ ℚ)

/-- The ℤ/2 Dijkgraaf–Witten weight of a labelled tetrahedron: `1` if it is flat, `0` otherwise. -/
def dwWeight (e : SimplexLabelling 3 (ZMod 2)) : ℚ := if IsFlat e then 1 else 0

/-- The ℤ/2 Dijkgraaf–Witten partition functions on the one-dimensional spaces `HDW`:
`Z₊(e) = Z₋(e) = dwWeight e`, non-constant in the labelling. -/
def dw : TetrahedronPartitionFunction HDW :=
  ⟨fun e => dwWeight e • LinearMap.id, fun e => dwWeight e • LinearMap.id⟩

/-- The zero labelling of `Δ³` is flat. -/
theorem isFlat_zero : IsFlat fun _ => (0 : ZMod 2) := by decide

/-- The labelled tetrahedron `tetraOne` (only `e₀₁ = 1`) is not flat: its face `∂₃`
has edge sum `1`. -/
theorem not_isFlat_tetraOne : ¬ IsFlat (tetraOne.simplexLabelling default) := by decide

/-- The labelled tetrahedron `tetraDW` is flat. -/
theorem isFlat_tetraDW : IsFlat (tetraDW.simplexLabelling default) :=
  isFlat_coboundary tetraDW cDW (fun _ => rfl) default

/-- `Z₊` of the flat zero labelling is the identity (weight `1`). -/
theorem dw_pos_zero : dw.pos (fun _ => (0 : ZMod 2)) = LinearMap.id := by
  change dwWeight (fun _ => (0 : ZMod 2)) • LinearMap.id = LinearMap.id
  rw [dwWeight, if_pos isFlat_zero, one_smul]

/-- `Z₊` of the non-flat labelling of `tetraOne` is zero: the weights are not constant. -/
theorem dw_pos_tetraOne : dw.pos (tetraOne.simplexLabelling default) = 0 := by
  change dwWeight (tetraOne.simplexLabelling default) • LinearMap.id = 0
  rw [dwWeight, if_neg not_isFlat_tetraOne, zero_smul]

/-- The matrix coefficient of `dw` on any labelled tetrahedron is its Dijkgraaf–Witten weight,
for either sign (the state spaces are one-dimensional, so each face has one basis state). -/
lemma coeff_dw (e : SimplexLabelling 3 (ZMod 2)) (ε : ℤˣ)
    (x : ∀ i, Fin (Module.finrank ℚ (e.faceSpace HDW i))) :
    dw.coeff e ε x = dwWeight e := by
  have h0 : 0 < Module.finrank ℚ ℚ := by rw [Module.finrank_self]; exact Nat.one_pos
  obtain rfl : x = fun _ => ⟨0, h0⟩ := funext fun i =>
    Fin.ext (Nat.lt_one_iff.1 ((x i).2.trans_eq (Module.finrank_self ℚ)))
  rw [TetrahedronPartitionFunction.coeff]
  dsimp only
  split_ifs
  · change ((Module.finBasis ℚ ℚ).tensorProduct (Module.finBasis ℚ ℚ)).repr (dwWeight e •
      (Module.finBasis ℚ ℚ ⟨0, h0⟩ ⊗ₜ[ℚ] Module.finBasis ℚ ℚ ⟨0, h0⟩)) (⟨0, h0⟩, ⟨0, h0⟩) =
        dwWeight e
    simp [Module.Basis.tensorProduct_repr_tmul_apply]
  · change ((Module.finBasis ℚ ℚ).tensorProduct (Module.finBasis ℚ ℚ)).repr (dwWeight e •
      (Module.finBasis ℚ ℚ ⟨0, h0⟩ ⊗ₜ[ℚ] Module.finBasis ℚ ℚ ⟨0, h0⟩)) (⟨0, h0⟩, ⟨0, h0⟩) =
        dwWeight e
    simp [Module.Basis.tensorProduct_repr_tmul_apply]

/-- With one-dimensional spaces every labelled complex has exactly one state. -/
instance uniqueStatesDW {ι : Type*} [DecidableEq ι] (M : LabelledSimplicialComplex ι (ZMod 2)) :
    Unique (∀ t : M.OrderedSimplex 2,
      Fin (Module.finrank ℚ ((M.simplexLabelling t).triangleSpace HDW))) :=
  @Pi.unique _ _ fun _ => by
    change Unique (Fin (Module.finrank ℚ ℚ))
    rw [Module.finrank_self]
    infer_instance

/-- The flat tetrahedron `+tetraDW`: its state sum is the weight `1`. -/
theorem stateSum_tetraDW : tetraDW.stateSum (fun _ => 1) dw = 1 := by
  rw [LabelledSimplicialComplex.stateSum, finsum_unique, finprod_unique]
  have h : dwWeight (tetraDW.simplexLabelling default) = 1 := if_pos isFlat_tetraDW
  exact (coeff_dw _ _ _).trans h

/-- The non-flat tetrahedron `+tetraOne`: its state sum is the weight `0`. The state sum is
not constant in the labelling. -/
theorem stateSum_tetraOne : tetraOne.stateSum (fun _ => 1) dw = 0 := by
  rw [LabelledSimplicialComplex.stateSum, finsum_unique, finprod_unique]
  have h : dwWeight (tetraOne.simplexLabelling default) = 0 := if_neg not_isFlat_tetraOne
  exact (coeff_dw _ _ _).trans h

end LabelledComplexSanity

open Geometry Geometry.SimplicialComplex TensorProduct

noncomputable section

namespace QT.Witnesses.Topology.PiecewiseLinear.LabelledComplex

section PL

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

lemma map_mem_space {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} [DecidableEq F]
    (A : E →ₗ[ℝ] F) (hA : ∀ s ∈ K.faces, s.image A ∈ L.faces) {x : E} (hx : x ∈ K.space) :
    A x ∈ L.space := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  refine mem_space_iff.2 ⟨s.image A, hA s hs, ?_⟩
  rw [Finset.coe_image, ← LinearMap.image_convexHull]
  exact ⟨x, hxs, rfl⟩

lemma inv_eq_of_mem_space {K : SimplicialComplex ℝ E} (A : E →ₗ[ℝ] F) (B : F →ₗ[ℝ] E)
    (hBA : ∀ s ∈ K.faces, ∀ x ∈ s, B (A x) = x) {x : E} (hx : x ∈ K.space) : B (A x) = x := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  have : convexHull ℝ (s : Set E) ⊆ (LinearMap.eqLocus (B ∘ₗ A) LinearMap.id : Set E) :=
    convexHull_min (fun y hy => hBA s hs y hy) (Submodule.convex _)
  exact this hxs

/-- Linear maps `A`, `B` matching the faces of finite complexes `K`, `L` and inverse on their
vertices give a PL homeomorphism `|K| ≃ |L|`. -/
def plEquivOfLinear [DecidableEq E] [DecidableEq F] (K : SimplicialComplex ℝ E)
    (L : SimplicialComplex ℝ F) (A : E →ₗ[ℝ] F) (B : F →ₗ[ℝ] E) (hK : K.faces.Finite)
    (hL : L.faces.Finite) (hA : ∀ s ∈ K.faces, s.image A ∈ L.faces)
    (hB : ∀ t ∈ L.faces, t.image B ∈ K.faces) (hBA : ∀ s ∈ K.faces, ∀ x ∈ s, B (A x) = x)
    (hAB : ∀ t ∈ L.faces, ∀ y ∈ t, A (B y) = y) : PLEquiv K L where
  toFun x := ⟨A x, map_mem_space A hA x.2⟩
  invFun y := ⟨B y, map_mem_space B hB y.2⟩
  left_inv x := Subtype.ext (inv_eq_of_mem_space A B hBA x.2)
  right_inv y := Subtype.ext (inv_eq_of_mem_space B A hAB y.2)
  isPLMap_toFun := ⟨hK, K, hK, rfl, fun _ _ => ⟨A.toAffineMap, fun _ _ => rfl⟩⟩
  isPLMap_invFun := ⟨hL, L, hL, rfl, fun _ _ => ⟨B.toAffineMap, fun _ _ => rfl⟩⟩

end PL

/-- The gauge-trivial flat `ℤ/3`-labelling of `Δ³`: the edge `{i, j}`, `i < j`, gets `j - i`. -/
def flatLabel (s : Finset (Fin 4)) : ZMod 3 :=
  (((s.sup id : Fin 4) : ℕ) : ZMod 3) - (((s.inf id : Fin 4) : ℕ) : ZMod 3)

/-- Barrett–Westbury's standard tetrahedron `Δ³ = (0123)`, its edge `{i, j}` (`i < j`) labelled
`j - i ∈ ℤ/3`. -/
def tetrahedron : LabelledSimplicialComplex (Fin 4) (ZMod 3) :=
  LabelledComplexSanity.labStd 3 flatLabel

instance : Unique (tetrahedron.OrderedSimplex 3) := LabelledComplexSanity.uniqueTop 3 flatLabel

/-- The labels of `tetrahedron` are not constant: `e₀₁ = 1`, `e₀₂ = 2`, `e₀₃ = 0`. -/
theorem tetrahedron_labels :
    tetrahedron.simplexLabelling (default : tetrahedron.OrderedSimplex 3) ⟨(0, 1), by decide⟩ = 1 ∧
    tetrahedron.simplexLabelling (default : tetrahedron.OrderedSimplex 3) ⟨(0, 2), by decide⟩ = 2 ∧
    tetrahedron.simplexLabelling (default : tetrahedron.OrderedSimplex 3) ⟨(0, 3), by decide⟩ = 0 :=
  by decide

/-- The vertex schema of `∂Δ²`: the nonempty proper subsets of `{0, 1, 2}`. -/
def circleSchema : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, by rintro rfl; exact hs.2 (Finset.univ_subset_iff.1 hts)⟩⟩

/-- The vertex `i` of `ℝ^{(n)}`. -/
abbrev vx {n : ℕ} (i : Fin n) : Fin n →₀ ℝ := Finsupp.single i 1

lemma vx_injective {n : ℕ} : Function.Injective (vx (n := n)) :=
  Finsupp.single_left_injective one_ne_zero

lemma image_lmapDomain {m n : ℕ} [DecidableEq (Fin m →₀ ℝ)] [DecidableEq (Fin n →₀ ℝ)]
    (p : Fin m → Fin n) (s : Finset (Fin m)) :
    (s.image vx).image (Finsupp.lmapDomain ℝ ℝ p) = (s.image p).image vx := by
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext i
  simp [Finsupp.mapDomain_single]

/-- `q v`: the two vertices other than `v`, in the cyclic order after `v`. -/
def q (v : Fin 3) (i : Fin 2) : Fin 3 := v + 1 + i.castSucc

/-- `p v`: a left inverse of `q v`. -/
def p (v : Fin 3) (j : Fin 3) : Fin 2 := if j - v = 2 then 1 else 0

/-- Classical decidable equality on `ℝ^{(3)}`, the one `SimplicialManifold` is stated with. -/
instance (priority := high) decEqE : DecidableEq (Fin 3 →₀ ℝ) :=
  @Finsupp.instDecidableEq (Fin 3) ℝ _ (fun a b => Classical.propDecidable (a = b)) Real.decidableEq

/-- The realisation of `∂Δ²` in `ℝ^{(3)}` (with the classical decidable equality on vertices). -/
abbrev circleK : SimplicialComplex ℝ (Fin 3 →₀ ℝ) :=
  @SimplicialComplex.onFinsupp ℝ (Fin 3) (fun a b => Classical.propDecidable (a = b)) _ _ _ _
    circleSchema

lemma faces_finite_of {n : ℕ} [DecidableEq (Fin n →₀ ℝ)] {K : SimplicialComplex ℝ (Fin n →₀ ℝ)}
    (h : ∀ t ∈ K.faces, ∃ s : Finset (Fin n), t = s.image vx) : K.faces.Finite :=
  ((Set.finite_univ (α := Finset (Fin n))).image fun s => s.image vx).subset fun t ht =>
    let ⟨s, hs⟩ := h t ht; ⟨s, Set.mem_univ _, hs.symm⟩

lemma circle_link_faces {v : Fin 3} {t : Finset (Fin 3 →₀ ℝ)}
    (ht : t ∈ (circleK.link {vx v}).faces) :
    ∃ s : Finset (Fin 3), t = s.image vx ∧ s.Nonempty ∧ v ∉ s ∧ insert v s ≠ Finset.univ := by
  obtain ⟨⟨s, hs, rfl⟩, hd, hu⟩ := ht
  refine ⟨s, rfl, hs.1, fun hv => Finset.disjoint_left.1 hd (Finset.mem_singleton_self _)
    (Finset.mem_image_of_mem _ hv), ?_⟩
  obtain ⟨s', hs', he⟩ := hu
  beta_reduce at he
  rw [← Finset.image_singleton vx v, ← Finset.image_union, Finset.singleton_union] at he
  rw [← Finset.image_injective vx_injective he]
  exact hs'.2

lemma circle_link_sphere (v : Fin 3) :
    (circleK.link {vx v}).IsCombinatorialSphere 0 :=
  ⟨plEquivOfLinear _ _ (Finsupp.lmapDomain ℝ ℝ (p v)) (Finsupp.lmapDomain ℝ ℝ (q v))
    (faces_finite_of fun t ht => let ⟨s, hs, _⟩ := circle_link_faces ht; ⟨s, hs⟩)
    (faces_finite_of fun t ⟨s, _, hs⟩ => ⟨s, hs.symm⟩)
    (fun t ht => by
      obtain ⟨s, rfl, hs, hv, hi⟩ := circle_link_faces ht
      rw [image_lmapDomain]
      have key : ∀ v : Fin 3, ∀ s : Finset (Fin 3), s.Nonempty → v ∉ s →
          insert v s ≠ Finset.univ →
            (s.image (p v)).Nonempty ∧ s.image (p v) ≠ Finset.univ := by decide
      exact ⟨s.image (p v), key v s hs hv hi, rfl⟩)
    (fun t ⟨u, hu, ht⟩ => by
      subst ht
      beta_reduce
      rw [image_lmapDomain]
      have key : ∀ v : Fin 3, ∀ u : Finset (Fin 2), u.Nonempty → u ≠ Finset.univ →
          (u.image (q v)).Nonempty ∧ u.image (q v) ≠ Finset.univ ∧ v ∉ u.image (q v) ∧
            insert v (u.image (q v)) ≠ Finset.univ := by decide
      obtain ⟨h1, h2, h3, h4⟩ := key v u hu.1 hu.2
      refine ⟨⟨u.image (q v), ⟨h1, h2⟩, rfl⟩, ?_, ?_⟩
      · rw [Finset.disjoint_singleton_left]
        exact fun h => h3 (Finset.mem_image.1 h |>.elim fun j hj =>
          vx_injective hj.2 ▸ hj.1)
      · refine ⟨insert v (u.image (q v)), ⟨Finset.insert_nonempty _ _, h4⟩, ?_⟩
        show (insert v (u.image (q v))).image vx = _
        rw [Finset.image_insert, Finset.insert_eq])
    (fun t ht x hx => by
      obtain ⟨s, rfl, -, hv, -⟩ := circle_link_faces ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      have key : ∀ v j : Fin 3, j ≠ v → q v (p v j) = j := by decide
      simp [Finsupp.mapDomain_single, key v j fun h => hv (h ▸ hj)])
    (fun t ⟨u, _, ht⟩ y hy => by
      subst ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      have key : ∀ v : Fin 3, ∀ i : Fin 2, p v (q v i) = i := by decide
      simp [Finsupp.mapDomain_single, key v i])⟩

lemma circle_isCombinatorialManifoldWithBoundary :
    circleK.IsCombinatorialManifoldWithBoundary 1 := by
  refine ⟨faces_finite_of fun t ⟨s, _, hs⟩ => ⟨s, hs.symm⟩, fun x hx => Or.inl ?_⟩
  obtain ⟨s, hs, hx⟩ := hx
  replace hx : s.image vx = {x} := hx
  obtain ⟨v, rfl⟩ : ∃ v, s = {v} := by
    obtain ⟨v, hv⟩ := hs.1
    refine ⟨v, Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => vx_injective ?_⟩⟩
    have h1 := hx ▸ Finset.mem_image_of_mem vx hw
    have h2 := hx ▸ Finset.mem_image_of_mem vx hv
    rw [Finset.mem_singleton] at h1 h2
    exact h1.trans h2.symm
  rw [Finset.image_singleton] at hx
  rw [← Finset.singleton_inj.1 hx]
  exact circle_link_sphere v

/-- The cyclic orientation weight of an ordered edge `(a, b)` of `∂Δ²`: `+1` along
`0 → 1 → 2 → 0`, `-1` against it. -/
def cyc (a b : Fin 3) : ℤ := if b = a + 1 then 1 else if a = b + 1 then -1 else 0

open scoped Classical in
/-- The cyclic orientation of `∂Δ²`, on lists `f = (vx a, vx b)`. -/
def circleOrientationFun (f : Fin 2 → Fin 3 →₀ ℝ) : ℤ :=
  ∑ φ : Fin 2 → Fin 3, if f = vx ∘ φ then cyc (φ 0) (φ 1) else 0

lemma circleOrientationFun_vx (φ : Fin 2 → Fin 3) :
    circleOrientationFun (vx ∘ φ) = cyc (φ 0) (φ 1) := by
  classical
  unfold circleOrientationFun
  simp_rw [(vx_injective.comp_left (α := Fin 2)).eq_iff]
  rw [Finset.sum_ite_eq]
  simp

lemma circleOrientationFun_of_not {f : Fin 2 → Fin 3 →₀ ℝ} (h : ¬∃ φ, f = vx ∘ φ) :
    circleOrientationFun f = 0 :=
  Finset.sum_eq_zero fun φ _ => if_neg fun hf => h ⟨φ, hf⟩

lemma circle_isOrderedFace_iff (f : Fin 2 → Fin 3 →₀ ℝ) :
    circleK.IsOrderedFace f ↔
      ∃ φ : Fin 2 → Fin 3, f = vx ∘ φ ∧ φ 0 ≠ φ 1 := by
  constructor
  · rintro ⟨hinj, s, -, hs⟩
    replace hs : s.image vx = Finset.univ.image f := hs
    have hmem : ∀ i, ∃ j, f i = vx j := fun i => by
      have : f i ∈ s.image vx := hs ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
      exact ⟨j, hj.symm⟩
    choose φ hφ using hmem
    refine ⟨φ, funext hφ, fun h => ?_⟩
    exact absurd (hinj (by rw [hφ, hφ, h])) (by decide : (0 : Fin 2) ≠ 1)
  · rintro ⟨φ, rfl, hφ⟩
    refine ⟨vx_injective.comp (fun i j h => ?_), Finset.univ.image φ, ⟨Finset.univ_nonempty.image _,
      ?_⟩, by show (Finset.univ.image φ).image vx = _; rw [Finset.image_image]⟩
    · fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · revert φ; decide

lemma perm_two (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

/-- The cyclic orientation `0 → 1 → 2 → 0` of the circle `∂Δ²`. -/
def circleOrientation :
    circleK.Orientation 1 where
  toFun := circleOrientationFun
  toFun_eq_zero f hf := by
    by_cases h : ∃ φ, f = vx ∘ φ
    · obtain ⟨φ, rfl⟩ := h
      have h0 : φ 0 = φ 1 := by_contra fun h0 => hf ((circle_isOrderedFace_iff _).2 ⟨φ, rfl, h0⟩)
      rw [circleOrientationFun_vx, h0]
      revert φ; simp [cyc]
    · exact circleOrientationFun_of_not h
  toFun_eq_one_or f hf := by
    obtain ⟨φ, rfl, hφ⟩ := (circle_isOrderedFace_iff _).1 hf
    rw [circleOrientationFun_vx]
    revert hφ; generalize φ 0 = a; generalize φ 1 = b; revert a b; decide
  toFun_comp_perm f σ := by
    by_cases h : ∃ φ, f = vx ∘ φ
    · obtain ⟨φ, rfl⟩ := h
      rw [Function.comp_assoc, circleOrientationFun_vx, circleOrientationFun_vx]
      rcases perm_two σ with rfl | rfl
      · simp
      · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
        generalize φ 0 = a; generalize φ 1 = b; revert a b; decide
    · rw [circleOrientationFun_of_not h, circleOrientationFun_of_not, mul_zero]
      rintro ⟨φ, hφ⟩
      refine h ⟨φ ∘ σ.symm, ?_⟩
      rw [← Function.comp_assoc, ← hφ, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id]
  opposite a b g hab _ ha hb := by
    obtain ⟨φ, hφ, hφ0⟩ := (circle_isOrderedFace_iff _).1 ha
    obtain ⟨ψ, hψ, hψ0⟩ := (circle_isOrderedFace_iff _).1 hb
    rw [hφ, hψ, circleOrientationFun_vx, circleOrientationFun_vx]
    have ha' : a = vx (φ 0) := by simpa using congrFun hφ 0
    have hb' : b = vx (ψ 0) := by simpa using congrFun hψ 0
    have hg : vx (φ 1) = vx (ψ 1) := by
      have h1 := congrFun hφ 1
      have h2 := congrFun hψ 1
      simp only [Function.comp_apply] at h1 h2
      exact h1.symm.trans h2
    have h01 : φ 0 ≠ ψ 0 := fun h => hab (by rw [ha', hb', h])
    rw [vx_injective hg] at hφ0 ⊢
    revert h01 hφ0 hψ0
    generalize φ 0 = x; generalize ψ 0 = y; generalize ψ 1 = z; revert x y z; decide

/-- `1` if the labelled triangle `(a, b, c) = (e₁₂, e₀₂, e₀₁)` is flat (`e₀₂ = e₀₁ + e₁₂`). -/
def flatDim (a b c : ZMod 3) : ℕ := if b = c + a then 1 else 0

/-- The triangle state spaces: `ℚ` on flat triangles, `0` otherwise. -/
def dwSpace (a b c : ZMod 3) : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin (flatDim a b c) → ℚ)

/-- The all-ones matrix `ℚ^n → ℚ^m`, the identity when `m = n = 1`. -/
def ones (m n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ) := Matrix.toLin' (Matrix.of fun _ _ => 1)

/-- Shorthand: the flatness dimension of the face `∂_i` of a labelled tetrahedron. -/
abbrev fd (e : SimplexLabelling 3 (ZMod 3)) (i : Fin 4) : ℕ :=
  flatDim (e.face i ⟨(1, 2), by decide⟩) (e.face i ⟨(0, 2), by decide⟩)
    (e.face i ⟨(0, 1), by decide⟩)

/-- The untwisted `ℤ/3` gauge-theory (Dijkgraaf–Witten) partition functions: `Z₊`, `Z₋` are the
identity `ℚ ⊗ ℚ → ℚ ⊗ ℚ` when all four faces are flat, `0` otherwise. -/
def dwPartitionFunction : TetrahedronPartitionFunction dwSpace where
  pos e := TensorProduct.map (ones (fd e 0) (fd e 1)) (ones (fd e 2) (fd e 3))
  neg e := TensorProduct.map (ones (fd e 1) (fd e 0)) (ones (fd e 3) (fd e 2))

/-- The labelling of `Δ³` by `e_ij = j - i` is flat on every face, so its face spaces are `ℚ`. -/
theorem fd_tetrahedron (i : Fin 4) :
    fd (tetrahedron.simplexLabelling (default : tetrahedron.OrderedSimplex 3)) i = 1 := by
  revert i; decide

/-- A non-flat face (`e₀₁ = e₀₂ = e₁₂ = 1`) has state space `0`. -/
theorem flatDim_one : flatDim 1 1 1 = 0 := by decide

end QT.Witnesses.Topology.PiecewiseLinear.LabelledComplex

namespace LabelledComplexSanity

/-- The ordered triangle `(0, 2, 3)` of the standard tetrahedron `Δ³`: the vertex list
`0 < 2 < 3`, which lies in the face `{0, 1, 2, 3}`. -/
def tri023 : (stdSimplex 3).OrderedSimplex 2 :=
  ⟨![0, 2, 3], fun i j h => (show ∀ i j : Fin 3, i < j → ![(0 : Fin 4), 2, 3] i < ![0, 2, 3] j by
    decide) i j h, ⟨Finset.univ, Finset.univ_nonempty, fun _ => Finset.mem_univ _⟩⟩

/-- The labels of the edges of the triangle `Δ²` in `ℤ/3`: the edge `{v, w}` with `v < w` gets
`w - v` (so `{0, 1} ↦ 1`, `{1, 2} ↦ 1`, `{0, 2} ↦ 2`). -/
def diffLabel3 (e : Finset (Fin 3)) : ZMod 3 :=
  (((e.sup id : Fin 3) : ℕ) : ZMod 3) - (((e.inf id : Fin 3) : ℕ) : ZMod 3)

/-- In the standard tetrahedron `Δ³`, the edge spanned by the vertices `1 < 3` is the
two-element face `{1, 3}`, and the one spanned by `0 < 2` is `{0, 2}` (Barrett–Westbury's
edge with vertices `v < w` is the set `{v, w}`). A definition returning a fixed edge, or one
that forgets a vertex, gives another set for one of the two.
Catalogue: qt-def-labelled-simplicial-complex. -/
theorem edgeOfLt_std_one_three :
    ((stdSimplex 3).edgeOfLt (of_decide_eq_true rfl : (1 : Fin 4) < 3)).1 = {1, 3} ∧
      ((stdSimplex 3).edgeOfLt (of_decide_eq_true rfl : (0 : Fin 4) < 2)).1 = {0, 2} :=
  ⟨rfl, rfl⟩

/-- The ordered edges of `Δ³` are the increasing vertex lists in a face: `(0, 2)` is one,
and `(2, 0)` is not (its vertices come in the wrong order). An empty type fails the first half; a
type of all vertex lists, unordered, fails the second.
Catalogue: qt-def-labelled-simplicial-complex. -/
theorem orderedSimplex_zero_two_not_two_zero :
    (∃ t : (stdSimplex 3).OrderedSimplex 1, t.1 = ![0, 2]) ∧
      ¬ ∃ t : (stdSimplex 3).OrderedSimplex 1, t.1 = ![2, 0] := by
  refine ⟨⟨⟨![0, 2], fun i j h => (show ∀ i j : Fin 2, i < j → ![(0 : Fin 4), 2] i < ![0, 2] j by
    decide) i j h, ⟨Finset.univ, Finset.univ_nonempty, fun _ => Finset.mem_univ _⟩⟩, rfl⟩, ?_⟩
  rintro ⟨⟨f, hf, -⟩, rfl⟩
  exact absurd (hf 0 1 (by decide)) (show ¬ ((2 : Fin 4) < 0) by decide)

/-- The faces of the ordered triangle `(0, 2, 3)` of `Δ³`: `∂₀` omits the vertex in
place `0` and is the edge `(2, 3)`; `∂₂` omits the vertex in place `2` and is `(0, 2)` (Barrett–Westbury Definition 1.5: `∂_i` omits the `i`-th vertex). A face map that always drops the
last vertex, or numbers the places from the other end, gives `(0, 2)` for `∂₀`.
Catalogue: qt-def-partition-function-of-a-labelled-tetrahedron. -/
theorem face_tri023 : (tri023.face 0).1 = ![2, 3] ∧ (tri023.face 2).1 = ![0, 2] :=
  ⟨funext fun i => by fin_cases i <;> rfl, funext fun i => by fin_cases i <;> rfl⟩

/-- The triangle labelled `e_ij = 10 i + j` has edge labels `e₀₁ = 1`, `e₀₂ = 2`,
`e₁₂ = 12`; the edge `(0, 1)` of its face `∂₀` is its edge `(1, 2)`, of `∂₁` its edge `(0, 2)`,
of `∂₂` its edge `(0, 1)`: the labels `12, 2, 1` (Barrett–Westbury Definition 1.5).
Restricting along the first places for every face gives `1, 1, 1`; numbering the omitted vertex
from the other end gives `1, 2, 12`.
Catalogue: qt-def-partition-function-of-a-labelled-tetrahedron. -/
theorem face_triangle_ten :
    [0, 1, 2].map (fun i : Fin 3 => SimplexLabelling.face
      (fun p => 10 * p.1.1.val + p.1.2.val : SimplexLabelling 2 ℕ) i
        ⟨(0, 1), of_decide_eq_true rfl⟩) = [12, 2, 1] := by
  decide

/-- The rotation `i ↦ i + 1` of the triangle `Δ²` is a combinatorial isomorphism of `Δ²`
onto itself, while the inclusion `Δ¹ → Δ²` by `0 ↦ 0, 1 ↦ 1` is not one onto `Δ²`, though it
is a combinatorial map injective on vertices: no face of `Δ¹` goes onto the face `{0, 1, 2}`.
A notion without the clause ⸤onto all simplices⸥ holds of the inclusion.
Catalogue: qt-def-combinatorial-isomorphism-compatible-with-labellings. -/
theorem isCombinatorialIsomorphism_rotate_not_castSucc :
    (stdSimplex 2).IsCombinatorialIsomorphism (stdSimplex 2).toPreAbstractSimplicialComplex
        (fun i => i + 1) ∧
      ¬ (stdSimplex 1).IsCombinatorialIsomorphism (stdSimplex 2).toPreAbstractSimplicialComplex
        Fin.castSucc := by
  refine ⟨⟨fun _ hs => Finset.Nonempty.image hs _, fun _ _ _ _ h => add_right_cancel h,
    fun t ht => ⟨t.image fun i => i - 1, Finset.Nonempty.image ht _, ?_⟩⟩, ?_⟩
  · rw [Finset.image_image]
    simp [Function.comp_def]
  · rintro ⟨-, -, h⟩
    obtain ⟨s, -, hs⟩ := h Finset.univ Finset.univ_nonempty
    have h2 : (2 : Fin 3) ∈ s.image Fin.castSucc := hs ▸ Finset.mem_univ _
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h2
    revert hi
    revert i
    decide

/-- On `Δ³` with the edge `{v, w}` labelled `v + w` (the complex is pinned by the
hypotheses: its faces and order are those of `Δ³`, its labels the vertex sums), the ordered
triangle `(0, 2, 3)` inherits `e₀₁ = 0 + 2 = 2`, `e₁₂ = 2 + 3 = 5`, `e₀₂ = 0 + 3 = 3` (not proved here; `e_ij` is the label of the edge `{t i, t j}`). A definition reading the places `{i, j}`
in place of the vertices `{t i, t j}` gives `1, 3, 2`; a constant one gives one value thrice.
Catalogue: qt-def-labelled-simplicial-complex. -/
theorem simplexLabelling_tri023_vertexSum (M : LabelledSimplicialComplex (Fin 4) ℕ)
    (hK : M.toOrderedSimplicialComplex = stdSimplex 3)
    (hl : ∀ e, M.label e = e.1.sum fun i => (i : ℕ)) (t : M.OrderedSimplex 2)
    (ht : t.1 = ![0, 2, 3]) :
    List.map (fun p : {p : Fin 3 × Fin 3 // p.1 < p.2} => M.simplexLabelling t p)
      [⟨(0, 1), of_decide_eq_true rfl⟩, ⟨(1, 2), of_decide_eq_true rfl⟩,
        ⟨(0, 2), of_decide_eq_true rfl⟩] = [2, 5, 3] := by
  obtain ⟨K, l⟩ := M
  obtain rfl : K = stdSimplex 3 := hK
  obtain rfl : l = fun e => e.1.sum fun i => (i : ℕ) := funext hl
  obtain ⟨f, hf⟩ := t
  obtain rfl : f = ![0, 2, 3] := ht
  exact (by decide : List.map (fun p : {p : Fin 3 × Fin 3 // p.1 < p.2} =>
      (labStd 3 fun e => e.sum fun i => (i : ℕ)).simplexLabelling tri023 p)
    [⟨(0, 1), of_decide_eq_true rfl⟩, ⟨(1, 2), of_decide_eq_true rfl⟩,
      ⟨(0, 2), of_decide_eq_true rfl⟩] = [2, 5, 3])

/-- `Δ²` with the edge `{v, w}`, `v < w`, labelled `w - v ∈ ℤ/3` (the complex is pinned
by the hypotheses: faces and order of `Δ²`, labels `diffLabel3`): the rotation
`i ↦ i + 1` keeps the order of the edge `(0, 1)` (to `(1, 2)`, label `1 = 1`) and reverses
`(1, 2)` (to `(0, 2)`, label `2 = -1`) and `(0, 2)` (to `(0, 1)`, label `1 = -2`): so it is
compatible for the duality `a ↦ -a`, and not for the trivial duality `a ↦ a` (`2 ≠ 1`). A notion
that drops the dual on reversed edges, or puts it on kept ones, fails one half.
Catalogue: qt-def-combinatorial-isomorphism-compatible-with-labellings. -/
theorem isCompatibleIsomorphism_rotate_diff (M : LabelledSimplicialComplex (Fin 3) (ZMod 3))
    (hK : M.toOrderedSimplicialComplex = stdSimplex 2) (hl : ∀ e, M.label e = diffLabel3 e.1) :
    M.IsCompatibleIsomorphism (fun a => -a) M (fun i => i + 1) ∧
      ¬ M.IsCompatibleIsomorphism id M (fun i => i + 1) := by
  obtain ⟨K, l⟩ := M
  obtain rfl : K = stdSimplex 2 := hK
  obtain rfl : l = fun e => diffLabel3 e.1 := funext hl
  have key : ∀ v w : Fin 3, v < w →
      (v + 1 < w + 1 → diffLabel3 {v + 1, w + 1} = diffLabel3 {v, w}) ∧
        (w + 1 < v + 1 → diffLabel3 {w + 1, v + 1} = -diffLabel3 {v, w}) := by
    decide
  refine ⟨⟨isCombinatorialIsomorphism_rotate_not_castSucc.1, fun v w h =>
    ⟨fun h' => (key v w h).1 h', fun h' => (key v w h).2 h'⟩⟩, fun h => ?_⟩
  have h12 := (h.2 1 2 (show (1 : Fin 3) < 2 by decide)).2
    (show (2 : Fin 3) + 1 < 1 + 1 by decide)
  change diffLabel3 {2 + 1, 1 + 1} = diffLabel3 {1, 2} at h12
  revert h12
  decide

/-- Test spaces `H(a, b, c) = ℚ^(100 a + 10 b + c)`: for labels below `10` the dimension spells
the three labels in their order, so it tells every argument apart. -/
def Habc : ℕ → ℕ → ℕ → ModuleCat.{0} ℚ := fun a b c =>
  ModuleCat.of ℚ (Fin (100 * a + 10 * b + c) → ℚ)

/-- With `H(a, b, c) = ℚ^(100 a + 10 b + c)`, the positive triangle `+T(1, 2, 3)` has
state space `H(1, 2, 3) = ℚ^123` itself and the negative one `-T(1, 2, 3)` its dual `(ℚ^123)*`
(not proved here; Barrett–Westbury Definition 1.4: `H` for `+`, `H*` for `-`, labels kept in order). A
definition ignoring the sign, swapping the two cases, or relabelling `-T` as `H(3, 2, 1)` fails
one half.
Catalogue: qt-def-state-space-of-a-labelled-triangle. -/
theorem triangleStateSpace_Habc_signs :
    triangleStateSpace Habc 1 1 2 3 = ModuleCat.of ℚ (Fin 123 → ℚ) ∧
      triangleStateSpace Habc (-1) 1 2 3 = ModuleCat.of ℚ (Module.Dual ℚ (Fin 123 → ℚ)) :=
  ⟨if_pos rfl, if_neg (by decide)⟩

/-- The triangle labelled `e_ij = i + 2 j` has `e₁₂ = 5`, `e₀₂ = 4`, `e₀₁ = 2`, so its
space `H(e₁₂, e₀₂, e₀₁)` for `H(a, b, c) = ℚ^(100 a + 10 b + c)` is `ℚ^542` (not proved here;
Barrett–Westbury Definition 1.4). Reading the labels in the reverse order gives `ℚ^245`; a
constant or zero space gives another dimension.
Catalogue: qt-def-state-space-of-a-labelled-triangle. -/
theorem triangleSpace_Habc_542 :
    Module.finrank ℚ (SimplexLabelling.triangleSpace Habc
      (fun p => p.1.1.val + 2 * p.1.2.val : SimplexLabelling 2 ℕ)) = 542 := by
  change Module.finrank ℚ (Fin 542 → ℚ) = 542
  exact Module.finrank_fin_fun ℚ

/-- The triangle `Δ²` with the edge `{v, w}` labelled `v + w` and sign `+` has labels
`e₁₂ = 3`, `e₀₂ = 2`, `e₀₁ = 1` on its one ordered triangle, so its state space is
`H(3, 2, 1) = ℚ^321` for `H(a, b, c) = ℚ^(100 a + 10 b + c)` (Barrett–Westbury
Definition 3.10: the tensor product over the triangles, one factor here). The ground field gives
dimension `1`; reading the places `(1, 2), (0, 2), (0, 1)` reversed gives `ℚ^123`.
Catalogue: qt-def-state-space-of-a-labelled-simplicial-surface. -/
theorem stateSpace_delta2_Habc :
    Module.finrank ℚ
      ((labStd 2 fun e => e.sum fun i => (i : ℕ)).stateSpace Habc fun _ => 1) = 321 := by
  rw [(PiTensorProduct.subsingletonEquiv default).finrank_eq]
  change Module.finrank ℚ (triangleStateSpace Habc 1 3 2 1) = 321
  rw [triangleStateSpace, if_pos rfl]
  change Module.finrank ℚ (Fin 321 → ℚ) = 321
  exact Module.finrank_fin_fun ℚ

/-- The tetrahedron labelled `e_ij = i + j` has `e₀₁ = 1`, `e₀₂ = 2`, `e₀₃ = 3`,
`e₁₂ = 3`, `e₁₃ = 4`, `e₂₃ = 5`; its face spaces `H(∂₀) = H(e₂₃, e₁₃, e₁₂)`,
`H(∂₁) = H(e₂₃, e₀₃, e₀₂)`, `H(∂₂) = H(e₁₃, e₀₃, e₀₁)`, `H(∂₃) = H(e₁₂, e₀₂, e₀₁)` are, for
`H(a, b, c) = ℚ^(100 a + 10 b + c)`, of dimensions `543, 532, 431, 321` (Barrett–Westbury Definition 1.5). Numbering the omitted vertex from the other end reverses the
list; a face space read off the first three vertices alone gives `321` four times.
Catalogue: qt-def-partition-function-of-a-labelled-tetrahedron. -/
theorem faceSpace_Habc_sum :
    [0, 1, 2, 3].map (fun i : Fin 4 => Module.finrank ℚ (SimplexLabelling.faceSpace Habc
      (fun p => p.1.1.val + p.1.2.val : SimplexLabelling 3 ℕ) i)) = [543, 532, 431, 321] := by
  simp only [List.map_cons, List.map_nil]
  change [Module.finrank ℚ (Fin 543 → ℚ), Module.finrank ℚ (Fin 532 → ℚ),
    Module.finrank ℚ (Fin 431 → ℚ), Module.finrank ℚ (Fin 321 → ℚ)] = _
  simp only [Module.finrank_fin_fun]

/-- The matrix coefficients of the ℤ/2 Dijkgraaf–Witten partition function `dw`: on the
flat tetrahedron `tetraDW` with sign `+` every coefficient is `1`, on the non-flat `tetraOne` it
is `0`; and for `Z₊ = 2`, `Z₋ = 3` on one-dimensional spaces the coefficient of the negative
tetrahedron is `3` (not proved here; Barrett–Westbury Definition 1.6: on one-dimensional spaces the
coefficient of `Z_ε = c • id` is `c`, and `ε = -` reads `Z₋`). A zero or constant coefficient
fails one of the first two; one that reads `Z₊` for both signs gives `2` in the third.
Catalogue: qt-def-simplicial-invariant-z-m-of-a-labelled-manifold. -/
theorem coeff_dw_Z23_values :
    dw.coeff (tetraDW.simplexLabelling default) 1 = (fun _ => 1) ∧
      dw.coeff (tetraOne.simplexLabelling default) 1 = (fun _ => 0) ∧
        Z23.coeff (fun _ => ()) (-1) = (fun _ => 3) := by
  have h0 : 0 < Module.finrank ℚ ℚ := by rw [Module.finrank_self]; exact Nat.one_pos
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
  · obtain rfl : x = fun _ => ⟨0, h0⟩ := funext fun i =>
      Fin.ext (Nat.lt_one_iff.1 ((x i).2.trans_eq (Module.finrank_self ℚ)))
    refine Eq.trans (b := dwWeight (tetraDW.simplexLabelling default)) ?_ (if_pos isFlat_tetraDW)
    rw [TetrahedronPartitionFunction.coeff]
    dsimp only
    split_ifs with h
    · change ((Module.finBasis ℚ ℚ).tensorProduct (Module.finBasis ℚ ℚ)).repr
        (dwWeight (tetraDW.simplexLabelling default) •
          (Module.finBasis ℚ ℚ ⟨0, h0⟩ ⊗ₜ[ℚ] Module.finBasis ℚ ℚ ⟨0, h0⟩)) (⟨0, h0⟩, ⟨0, h0⟩) =
        dwWeight (tetraDW.simplexLabelling default)
      simp [Module.Basis.tensorProduct_repr_tmul_apply]
    · exact absurd rfl h
  · obtain rfl : x = fun _ => ⟨0, h0⟩ := funext fun i =>
      Fin.ext (Nat.lt_one_iff.1 ((x i).2.trans_eq (Module.finrank_self ℚ)))
    refine Eq.trans (b := dwWeight (tetraOne.simplexLabelling default)) ?_
      (if_neg not_isFlat_tetraOne)
    rw [TetrahedronPartitionFunction.coeff]
    dsimp only
    split_ifs with h
    · change ((Module.finBasis ℚ ℚ).tensorProduct (Module.finBasis ℚ ℚ)).repr
        (dwWeight (tetraOne.simplexLabelling default) •
          (Module.finBasis ℚ ℚ ⟨0, h0⟩ ⊗ₜ[ℚ] Module.finBasis ℚ ℚ ⟨0, h0⟩)) (⟨0, h0⟩, ⟨0, h0⟩) =
        dwWeight (tetraOne.simplexLabelling default)
      simp [Module.Basis.tensorProduct_repr_tmul_apply]
    · exact absurd rfl h
  · obtain rfl : x = fun _ => ⟨0, h0⟩ := funext fun i =>
      Fin.ext (Nat.lt_one_iff.1 ((x i).2.trans_eq (Module.finrank_self ℚ)))
    rw [TetrahedronPartitionFunction.coeff]
    dsimp only
    split_ifs with h
    · exact absurd h (by decide)
    · change ((Module.finBasis ℚ ℚ).tensorProduct (Module.finBasis ℚ ℚ)).repr ((3 : ℚ) •
        (Module.finBasis ℚ ℚ ⟨0, h0⟩ ⊗ₜ[ℚ] Module.finBasis ℚ ℚ ⟨0, h0⟩)) (⟨0, h0⟩, ⟨0, h0⟩) = 3
      simp [Module.Basis.tensorProduct_repr_tmul_apply]

/-- The vertex list of an ordered simplex is an order embedding: `t x` precedes `t y` only when
`x < y`. -/
lemma lt_of_lt_orderedSimplex {ι : Type*} {K : OrderedSimplicialComplex ι} {m : ℕ}
    (t : K.OrderedSimplex m) {x y : Fin (m + 1)} (h : K.lt (t.1 x) (t.1 y)) : x < y := by
  obtain ⟨s, hs, hts⟩ := t.2.2
  refine lt_of_not_ge fun hyx => (hyx.lt_or_eq).elim (fun hyx => ?_) (fun hyx => ?_)
  · exact K.irrefl _ (K.trans s hs _ (hts x) _ (hts y) _ (hts x) h (t.2.1 y x hyx))
  · exact K.irrefl _ (hyx ▸ h)

/-- Two ordered simplices of one complex whose vertex lists differ by a map `π` of the places
are equal. -/
lemma orderedSimplex_eq_of_comp {ι : Type*} {K : OrderedSimplicialComplex ι} {m : ℕ}
    (t t' : K.OrderedSimplex m) (π : Fin (m + 1) → Fin (m + 1)) (h : t'.1 = t.1 ∘ π) :
    t = t' := by
  have hπ : StrictMono π := fun x y hxy => by
    have h' := t'.2.1 x y hxy
    rw [h] at h'
    exact lt_of_lt_orderedSimplex t h'
  refine Subtype.ext ?_
  rw [h, strictMono_eq_id hπ]
  rfl

open scoped Classical in
/-- Two distinct top simplices `τ`, `τ'` of an oriented simplicial `(n+1)`-manifold with a
shared face `∂_i τ = ∂_j τ'` induce opposite orientations on it: the induced sign
`sign τ · (-1)^i` of the face is minus `sign τ' · (-1)^j` (Barrett–Westbury p. 3: the boundary
of `±σ` is `±∑ (-1)^i ∂_i σ`, and each triangle of an oriented closed 3-manifold is in the
boundary of two tetrahedra with each sign once).
Catalogue: qt-def-simplicial-invariant-z-m-of-a-labelled-manifold. -/
theorem sign_face_opposite {ι : Type*} {n : ℕ} (M : SimplicialManifold ι (n + 1))
    (τ τ' : M.OrderedSimplex (n + 1)) (i j : Fin (n + 2)) (hne : τ ≠ τ')
    (h : τ.face i = τ'.face j) :
    (M.sign τ : ℤ) * (-1) ^ (i : ℕ) = -((M.sign τ' : ℤ) * (-1) ^ (j : ℕ)) := by
  obtain ⟨g, hg⟩ : ∃ g, τ.1 ∘ i.succAbove = g := ⟨_, rfl⟩
  have hg' : τ'.1 ∘ j.succAbove = g := by rw [← hg]; exact (congrArg Subtype.val h).symm
  have hτ : τ.1 = Fin.cons (τ.1 i) g ∘ i.cycleRange := by
    rw [Fin.cons_comp_cycleRange, ← hg]; exact (Fin.insertNth_self_removeNth i τ.1).symm
  have hτ' : τ'.1 = Fin.cons (τ'.1 j) g ∘ j.cycleRange := by
    rw [Fin.cons_comp_cycleRange, ← hg']; exact (Fin.insertNth_self_removeNth j τ'.1).symm
  have hab : τ.1 i ≠ τ'.1 j := fun hab => hne <| orderedSimplex_eq_of_comp τ τ'
    (fun x => i.cycleRange.symm (j.cycleRange x)) (funext fun x => by
      rw [hτ', ← hab]
      simp only [Function.comp_apply]
      rw [hτ]
      simp)
  have hs : ∀ (t : M.OrderedSimplex (n + 1)) (a : ι) (c : Equiv.Perm (Fin (n + 2))),
      t.1 = Fin.cons a g ∘ c → (M.sign t : ℤ) = (Equiv.Perm.sign c : ℤ) *
        M.orientation.toFun (Fin.cons (Finsupp.single a (1 : ℝ))
          (fun k => Finsupp.single (g k) (1 : ℝ))) := by
    intro t a c ht
    rw [coe_sign, ← M.orientation.toFun_comp_perm]
    congr 1
    rw [ht]
    funext k
    exact congrFun (Fin.comp_cons (fun x => Finsupp.single x (1 : ℝ)) a g) (c k)
  have hsi := hs τ _ _ hτ
  have hsj := hs τ' _ _ hτ'
  rw [Fin.sign_cycleRange, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hsi hsj
  obtain ⟨G, hG⟩ : ∃ G : Fin (n + 1) → ι →₀ ℝ, (fun k => Finsupp.single (g k) (1 : ℝ)) = G :=
    ⟨_, rfl⟩
  rw [hG] at hsi hsj
  have hA := not_not.1 fun hA => Units.ne_zero (M.sign τ) (hsi.trans (by
    rw [M.orientation.toFun_eq_zero (Fin.cons (Finsupp.single (τ.1 i) (1 : ℝ)) G) hA, mul_zero]))
  have hB := not_not.1 fun hB => Units.ne_zero (M.sign τ') (hsj.trans (by
    rw [M.orientation.toFun_eq_zero (Fin.cons (Finsupp.single (τ'.1 j) (1 : ℝ)) G) hB, mul_zero]))
  have hface := SimplicialComplex.down_closed hA.2
    (show Finset.univ.image G ⊆ Finset.univ.image (Fin.cons (Finsupp.single (τ.1 i) (1 : ℝ)) G :
        Fin (n + 2) → ι →₀ ℝ) from fun x hx => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_image.2 ⟨k.succ, Finset.mem_univ _, Fin.cons_succ _ _ _⟩)
    (Finset.univ_nonempty.image _)
  have hopp := M.orientation.opposite _ _ G
    (fun he => hab (Finsupp.single_left_injective one_ne_zero he)) hface hA hB
  have hsq : ∀ k : ℕ, ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := fun k => by
    rw [← mul_pow]; norm_num
  rw [hsi, hsj]
  linear_combination hopp + M.orientation.toFun (Fin.cons (Finsupp.single (τ.1 i) (1 : ℝ)) G) *
    hsq i + M.orientation.toFun (Fin.cons (Finsupp.single (τ'.1 j) (1 : ℝ)) G) * hsq j

/-- The same law in `ℤˣ`: `(-1)^i · sign τ = -((-1)^j · sign τ')` for two distinct top
simplices with `∂_i τ = ∂_j τ'`.
Catalogue: qt-def-simplicial-invariant-z-m-of-a-labelled-manifold. -/
theorem sign_face_opposite_units {ι : Type*} {n : ℕ} (M : SimplicialManifold ι (n + 1))
    (τ τ' : M.OrderedSimplex (n + 1)) (i j : Fin (n + 2)) (hne : τ ≠ τ')
    (h : τ.face i = τ'.face j) :
    (-1 : ℤˣ) ^ (i : ℕ) * M.sign τ = -((-1 : ℤˣ) ^ (j : ℕ) * M.sign τ') := by
  apply Units.ext
  simp only [Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one]
  linear_combination sign_face_opposite M τ τ' i j hne h

/-- The labelling of the standard tetrahedron by the ℤ/2 coboundary of `cDW`: the edge on the
vertices `i < j` gets `c i + c j`, so `e₀₁ = e₁₂ = e₁₃ = 1` and the three others `0`. -/
def dwLabelling : SimplexLabelling 3 (ZMod 2) := fun p => cDW p.1.1 + cDW p.1.2

/-- The face of the labelling that an ordered simplex inherits is the labelling inherited by its
face: `e_ij` of `∂_i t` is the label of the edge on the vertices `i < j` of `∂_i t` (not proved here;
Barrett–Westbury Definition 1.5). A face of labellings numbering the omitted vertex otherwise
than the face of ordered simplices breaks it.
Catalogue: qt-def-partition-function-of-a-labelled-tetrahedron. -/
theorem LabelledSimplicialComplex.simplexLabelling_face {ι I : Type*} [DecidableEq ι]
    (M : LabelledSimplicialComplex ι I) {n : ℕ} (t : M.OrderedSimplex (n + 1))
    (i : Fin (n + 2)) :
    M.simplexLabelling (t.face i) = (M.simplexLabelling t).face i :=
  rfl

/-- Dictionary (Barrett–Westbury Definition 1.5): for any labelled tetrahedron the face spaces
`H(∂₀A), …, H(∂₃A)` are `H(e₂₃,e₁₃,e₁₂)`, `H(e₂₃,e₀₃,e₀₂)`, `H(e₁₃,e₀₃,e₀₁)`, `H(e₁₂,e₀₂,e₀₁)`,
the factors of the printed displays, with `e_ij` the label of the edge on the vertices `i < j`.
A face map numbering the omitted vertex from the other end, or a triangle space reading its
labels in another order, breaks it.
Catalogue: qt-def-partition-function-of-a-labelled-tetrahedron. -/
theorem SimplexLabelling.faceSpace_eq {k : Type} [Field k] {I : Type*}
    {H : I → I → I → ModuleCat.{0} k} (e : SimplexLabelling 3 I) :
    e.faceSpace H 0 = H (e ⟨(2, 3), of_decide_eq_true rfl⟩) (e ⟨(1, 3), of_decide_eq_true rfl⟩)
        (e ⟨(1, 2), of_decide_eq_true rfl⟩) ∧
      e.faceSpace H 1 = H (e ⟨(2, 3), of_decide_eq_true rfl⟩)
        (e ⟨(0, 3), of_decide_eq_true rfl⟩) (e ⟨(0, 2), of_decide_eq_true rfl⟩) ∧
      e.faceSpace H 2 = H (e ⟨(1, 3), of_decide_eq_true rfl⟩)
        (e ⟨(0, 3), of_decide_eq_true rfl⟩) (e ⟨(0, 1), of_decide_eq_true rfl⟩) ∧
      e.faceSpace H 3 = H (e ⟨(1, 2), of_decide_eq_true rfl⟩)
        (e ⟨(0, 2), of_decide_eq_true rfl⟩) (e ⟨(0, 1), of_decide_eq_true rfl⟩) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Under the literal reading of the source, the labels `e₂₃, e₀₃, e₀₂` of the printed factor
`H(e₂₃, e₀₃, e₀₂)` go to the edges `{0, 1}`, `{1, 2}`, `{1, 3}` (the complements): together
they touch all four vertices, so they are not the three edges of one face (a face has three
vertices). -/
theorem literal_edges_no_face : ({2, 3}ᶜ ∪ {0, 3}ᶜ ∪ {0, 2}ᶜ : Finset (Fin 4)).card = 4 := by
  decide

/-- For every label `e_ab` of the face `∂_i` (its places `a < b` sent to the tetrahedron's
vertices by `i.succAbove`), the vertex `i` is not among them, so the literal edge `∂a ∂b σ`
(the complement) contains `i`: the three literal edges of a face meet in the vertex `i`, a star,
not a face. -/
theorem SimplexLabelling.literal_edges_meet (i : Fin 4) (p : {p : Fin 3 × Fin 3 // p.1 < p.2}) :
    i ∉ ({i.succAbove p.1.1, i.succAbove p.1.2} : Finset (Fin 4)) := by
  simp

/-- A sound, non-degenerate object: the flat ℤ/2 labelling `dwLabelling` (non-constant:
`e₀₁ = e₁₂ = e₁₃ = 1`, the others `0`) has face labellings `(e₁₂, e₀₂, e₀₁)` equal to
`(0, 1, 1)`, `(0, 0, 0)`, `(1, 0, 1)`, `(1, 0, 1)` on `∂₀, …, ∂₃` (not proved here; Barrett–Westbury
Definition 1.5: `∂_i` omits vertex `i`, `e_ij` labels the edge on the vertices `i < j`).
Numbering the omitted vertex from the other end reverses the list.
Catalogue: qt-def-partition-function-of-a-labelled-tetrahedron. -/
theorem face_dwLabelling :
    [0, 1, 2, 3].map (fun i : Fin 4 =>
      (dwLabelling.face i ⟨(1, 2), of_decide_eq_true rfl⟩,
        dwLabelling.face i ⟨(0, 2), of_decide_eq_true rfl⟩,
        dwLabelling.face i ⟨(0, 1), of_decide_eq_true rfl⟩)) =
      [(0, 1, 1), (0, 0, 0), (1, 0, 1), (1, 0, 1)] := by
  decide

/-- Test space over `ℚ`: the finitely supported sequences, a countable space. -/
def Hseq : Unit → Unit → Unit → ModuleCat.{0} ℚ := fun _ _ _ =>
  ModuleCat.of ℚ (ℕ →₀ ℚ)

/-- The dual of the space of finitely supported sequences over `ℚ` is not countable: the
functionals `v ↦ ∑ n ∈ s, v n`, for `s` a set of natural numbers, are pairwise distinct. -/
theorem not_countable_dual_finsupp : ¬ Countable (Module.Dual ℚ (ℕ →₀ ℚ)) := by
  classical
  intro h
  obtain ⟨g, hg⟩ := exists_injective_nat (Module.Dual ℚ (ℕ →₀ ℚ))
  refine Function.cantor_injective (fun s : Set ℕ =>
    g (Finsupp.linearCombination ℚ fun n => if n ∈ s then (1 : ℚ) else 0)) ?_
  intro s t hst
  have h1 := hg hst
  ext n
  have h2 := LinearMap.congr_fun h1 (Finsupp.single n 1)
  simp only [Finsupp.linearCombination_single, one_smul] at h2
  by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all

/-- The positive triangle keeps the space and the negative one gets its dual, and the two are
told apart: for the countable space of finitely supported sequences over `ℚ`, the state space of
`+T` is countable and the state space of `-T` is not. -/
theorem countable_triangleStateSpace_pos_not_neg :
    Countable (triangleStateSpace Hseq 1 () () ()) ∧
      ¬ Countable (triangleStateSpace Hseq (-1) () () ()) := by
  refine ⟨?_, ?_⟩
  · rw [triangleStateSpace_one]
    show Countable (ℕ →₀ ℚ)
    infer_instance
  · rw [triangleStateSpace_neg_one]
    exact not_countable_dual_finsupp

/-- The ordered 2-simplex of `Δ²` lists its vertices in increasing order, so its labelling reads
the edge labels as `e₀₁`, `e₀₂`, `e₁₂`: the entry at `i < j` is the label of the edge on the
`i`-th and `j`-th vertices. -/
theorem simplexLabelling_delta2 {I : Type*} (lab : Finset (Fin 3) → I)
    (t : (labStd 2 lab).OrderedSimplex 2) :
    (labStd 2 lab).simplexLabelling t ⟨(0, 1), by decide⟩ = lab {0, 1} ∧
      (labStd 2 lab).simplexLabelling t ⟨(0, 2), by decide⟩ = lab {0, 2} ∧
      (labStd 2 lab).simplexLabelling t ⟨(1, 2), by decide⟩ = lab {1, 2} := by
  obtain rfl := Unique.eq_default t
  exact ⟨rfl, rfl, rfl⟩

/-- The standard `1`-simplex has one edge and the standard tetrahedron has six, and a labelling
gives one label to each edge: with two labels there are `2` labellings of the former and
`2⁶ = 64` of the latter. A label for either direction of an edge gives `4` and `4096`. -/
theorem natCard_simplexLabelling_zmod_two :
    Nat.card (SimplexLabelling 1 (ZMod 2)) = 2 ∧ Nat.card (SimplexLabelling 3 (ZMod 2)) = 64 := by
  have h1 : Nat.card {p : Fin 2 × Fin 2 // p.1 < p.2} = 1 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h3 : Nat.card {p : Fin 4 × Fin 4 // p.1 < p.2} = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  constructor
  · rw [Nat.card_fun, h1, Nat.card_zmod]; norm_num
  · rw [Nat.card_fun, h3, Nat.card_zmod]; norm_num

/-- The three edges of the standard triangle. -/
lemma eq_edge_of_card_eq_two :
    ∀ s : Finset (Fin 3), s.card = 2 → s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} := by
  decide

/-- A labelling of the standard `2`-simplex is the same thing as a labelled simplicial complex on
the standard ordered triangle `Δ²`: every labelling is the one that exactly one such complex
gives to its ordered `2`-simplex. So the labelling carries the labels of the three edges of the
triangle and nothing else. -/
theorem existsUnique_labelled_delta2 {I : Type*} (e : SimplexLabelling 2 I) :
    ∃! M : LabelledSimplicialComplex (Fin 3) I,
      M.toOrderedSimplicialComplex = stdSimplex 2 ∧ ∀ t, M.simplexLabelling t = e := by
  have h02 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h12 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} ∧ ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
  refine ⟨labStd 2 fun s => if s = {0, 1} then e ⟨(0, 1), by decide⟩
    else if s = {0, 2} then e ⟨(0, 2), by decide⟩ else e ⟨(1, 2), by decide⟩,
    ⟨rfl, fun t => ?_⟩, ?_⟩
  · obtain rfl := Unique.eq_default t
    funext ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
  · rintro ⟨K, l⟩ ⟨hK, hl⟩
    obtain rfl : K = stdSimplex 2 := hK
    change LabelledSimplicialComplex.mk _ _ = LabelledSimplicialComplex.mk _ _
    congr 1
    funext ⟨s, hs, hs2⟩
    have h := hl ⟨id, fun _ _ h => h, Finset.univ, Finset.univ_nonempty, fun _ => Finset.mem_univ _⟩
    rcases eq_edge_of_card_eq_two s hs2 with rfl | rfl | rfl
    · refine (congrFun h ⟨(0, 1), by decide⟩).trans ?_
      simp
    · refine (congrFun h ⟨(0, 2), by decide⟩).trans ?_
      simp [h02]
    · refine (congrFun h ⟨(1, 2), by decide⟩).trans ?_
      simp [h12.1, h12.2]

end LabelledComplexSanity
