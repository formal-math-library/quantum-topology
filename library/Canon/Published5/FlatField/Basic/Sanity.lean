import Canon.Lemmas.Links5.Connection.FlatField
import Canon.Lemmas.Links5.Connection.FlatTensor
import Canon.Lemmas.Published5.ConnectionSum
import Canon.Lemmas.Published5.UnitaryConnection
import Canon.Published5.FlatField.Basic

/-!
# Tests for flat fields

* Example: identity matrices. Combinations, composites and adjoints of flat fields are flat.
* The matrices at the base vertex determine a flat field.
* The flat fields of the trivial connection are the constants.
* Between the connections of two unitary matrices there may be no flat field but zero.
* The flat elements of the source are the parts of flat fields at the even vertices.
* The flat fields of a sum of two connections are block matrices of flat fields.
-/

namespace Published5.FlatFieldSanity

open scoped Matrix

variable {K L : PointedGraph} {α β γ : Connection K L}

/-- Example. The identity matrices are a flat field. -/
theorem exists_val_eq_one (α : Connection K L) : ∃ u : FlatField α α, ∀ x z, u.val x z = 1 :=
  ⟨Links5.idFlat α, fun _ _ => rfl⟩

/-- The flat fields between two connections form a vector space. -/
theorem exists_val_eq_smul_add (c : ℂ) (u v : FlatField α β) :
    ∃ u' : FlatField α β, ∀ x z, u'.val x z = c • u.val x z + v.val x z := by
  refine ⟨⟨fun x z => c • u.val x z + v.val x z, fun k m m' l => ?_⟩, fun _ _ => rfl⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, add_mul,
    Finset.sum_add_distrib, mul_left_comm _ c, mul_assoc c, ← Finset.mul_sum, u.flat, v.flat]

/-- Composites of flat fields. -/
theorem exists_val_eq_mul (u : FlatField α β) (v : FlatField β γ) :
    ∃ u' : FlatField α γ, ∀ x z, u'.val x z = v.val x z * u.val x z :=
  ⟨Links5.compFlat u v, fun _ _ => rfl⟩

/-- The adjoint of a flat field. -/
theorem exists_val_eq_conjTranspose (u : FlatField α β) :
    ∃ v : FlatField β α, ∀ x z, v.val x z = (u.val x z)ᴴ := by
  refine ⟨Links5.flatField (fun x z => (u.val x z)ᴴ) fun x w => ?_, fun _ _ => rfl⟩
  have h := congrArg Matrix.conjTranspose (u.whisker_mul_matrix x w)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, whisker_conjTranspose,
    amplify_conjTranspose] at h
  rw [← Matrix.one_mul (whisker _ _ _), ← α.matrix_mul_conjTranspose x w,
    Matrix.mul_assoc (α.matrix x w), h, Matrix.mul_assoc, Matrix.mul_assoc,
    β.conjTranspose_mul_matrix, Matrix.mul_one]

/-- The matrices at the base vertex determine a flat field. -/
theorem val_eq_of_base {u v : FlatField α β} (h : ∀ z, u.val K.base z = v.val K.base z)
    (x : K.Vertex) :
    ∀ z, u.val x z = v.val x z := by
  induction K.connected x with
  | refl => exact h
  | @tail x y _ k h =>
    obtain ⟨k⟩ := k
    intro w
    ext m' m
    have h1 := (u.whisker_mul_matrix x w).trans ((congrArg (β.matrix x w * amplify L.Edge · w)
      (funext h)).trans (v.whisker_mul_matrix x w).symm)
    have h2 := congrArg (· * (α.matrix x w)ᴴ) h1
    simp only [Matrix.mul_assoc, α.matrix_mul_conjTranspose, Matrix.mul_one] at h2
    have h3 := congrFun (congrFun h2 ⟨y, k, m'⟩) ⟨y, k, m⟩
    rwa [whisker_apply, whisker_apply, if_pos rfl, if_pos rfl] at h3

/-- The flat fields of the trivial connection are the constants. -/
theorem exists_val_eq_smul_one (u : FlatField (Connection.one K) (Connection.one K)) :
    ∃ c : ℂ, ∀ x z, u.val x z = c • 1 := by
  obtain ⟨i, hi⟩ := exists_val_eq_one (Connection.one K)
  obtain ⟨v, hv⟩ := exists_val_eq_smul_add (u.val K.base K.base ⟨rfl⟩ ⟨rfl⟩ - 1) i i
  have h : ∀ x z, v.val x z = u.val K.base K.base ⟨rfl⟩ ⟨rfl⟩ • 1 := fun x z => by
    rw [hv, hi, sub_smul, one_smul, sub_add_cancel]
  refine ⟨_, fun x z => (val_eq_of_base (v := v) (fun z => ?_) x z).trans (h x z)⟩
  rw [h]
  ext ⟨rfl⟩ ⟨_⟩
  exact (mul_one _).symm

theorem eq_zero_of_unitary {m : ℕ} [NeZero m] {U : Matrix.unitaryGroup (Fin m) ℂ} {b : ℂ}
    (h : ∀ i j, b * U.1 i j = 0) : b = 0 := by
  have h1 : b • U.1 = 0 := Matrix.ext h
  have h2 := congrArg (· * star U.1) h1
  rw [Matrix.smul_mul, Matrix.mem_unitaryGroup_iff.1 U.2, Matrix.zero_mul] at h2
  simpa using congrFun (congrFun h2 0) 0

/-- Value. If a unitary matrix is a multiple of another one, there is a flat field between their
connections. -/
theorem exists_val_eq_of_eq_smul {m : ℕ} [NeZero m] {U V : Matrix.unitaryGroup (Fin m) ℂ} {c : ℂ}
    (hc : V.1 = c • U.1) : star c * c = 1 ∧
    ∃ u : FlatField (unitaryConnection U) (unitaryConnection V),
      ∀ x z, u.val x z = Matrix.of fun _ _ => bif x then c else 1 := by
  have hc1 : star c * c = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.1 V.2
    rw [hc, star_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mem_unitaryGroup_iff'.1 U.2,
      smul_smul] at h
    simpa using congrFun (congrFun h 0) 0
  refine ⟨hc1, ⟨fun x _ => Matrix.of fun _ _ => bif x then c else 1, fun {x y z w} k n n' l => ?_⟩,
    fun _ _ => rfl⟩
  obtain ⟨rfl⟩ := n
  obtain ⟨rfl⟩ := n'
  refine ((Fintype.sum_eq_single ⟨rfl⟩ fun _ h => absurd rfl h)).trans
    (Eq.trans ?_ (Fintype.sum_eq_single ⟨rfl⟩ fun _ h => absurd rfl h).symm)
  obtain rfl := Bool.eq_not.2 k.2.symm
  have h := congrFun (congrFun hc k.1) l.1
  cases x
  · exact (mul_one _).trans h
  · refine Eq.trans (congrArg (star · * c) h) ?_
    rw [Matrix.smul_apply, smul_eq_mul, star_mul', mul_right_comm, hc1]
    rfl

/-- Non-example. Between the connections of two unitary matrices all flat fields are zero, unless
one matrix is a multiple of the other. -/
theorem exists_val_ne_zero_iff {m : ℕ} [NeZero m] (U V : Matrix.unitaryGroup (Fin m) ℂ) :
    (∃ u : FlatField (unitaryConnection U) (unitaryConnection V), u.val ≠ 0) ↔ ∃ c : ℂ, V.1 =
    c • U.1 := by
  let a : (parallelGraph m).Vertex := false
  let b : (parallelGraph m).Vertex := true
  constructor
  · rintro ⟨u, hu⟩
    have h1 : ∀ i j, V.1 i j * u.val a a ⟨rfl⟩ ⟨rfl⟩ = u.val b b ⟨rfl⟩ ⟨rfl⟩ * U.1 i j := fun i j =>
      ((Fintype.sum_eq_single (⟨rfl⟩ : PLift (a = a)) fun _ h => absurd rfl h).symm.trans
      (u.flat (x := a)
        (y := b) (z := a) (w := b) ⟨i, Bool.false_ne_true⟩ ⟨rfl⟩ ⟨rfl⟩
        ⟨j, Bool.false_ne_true⟩)).trans
          (Fintype.sum_eq_single (⟨rfl⟩ : PLift (b = b)) fun _ h => absurd rfl h)
    have h2 : u.val a a ⟨rfl⟩ ⟨rfl⟩ ≠ 0 := fun h => hu <| by
      have h3 : u.val b b ⟨rfl⟩ ⟨rfl⟩ = 0 := eq_zero_of_unitary fun i j => by rw [← h1, h, mul_zero]
      funext x z
      ext ⟨rfl⟩ ⟨_⟩
      cases x
      · exact h
      · exact h3
    refine ⟨u.val b b ⟨rfl⟩ ⟨rfl⟩ / u.val a a ⟨rfl⟩ ⟨rfl⟩, Matrix.ext fun i j => ?_⟩
    rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← h1, mul_div_cancel_right₀ _ h2]
  · rintro ⟨c, hc⟩
    obtain ⟨-, u, hu⟩ := exists_val_eq_of_eq_smul hc
    exact ⟨u, fun h =>
      one_ne_zero (congrFun (congrFun ((hu a a).symm.trans (congrFun (congrFun h a) a)) ⟨rfl⟩)
      ⟨rfl⟩)⟩

/-- Flat elements, which the source defines for one connection: matrices `c` between the vertical
edges at the even vertices that may be moved across two cells, and so across any even number of
cells. Two cells next to each other have together the number `∑ o, α.val k m o l * α.val k' o n
l'`. -/
def IsFlatElement (α β : Connection K L) (c : ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ) : Prop :=
  ∀ {x y x' : K.Vertex} {z w z' : L.Vertex} (k : K.Edge x y) (k' : K.Edge y x') (m : α.Edge x z)
    (m' : β.Edge x' z') (l : L.Edge z w) (l' : L.Edge w z'), K.odd x = false →
    ∑ n, (∑ o, β.val k n o l * β.val k' o m' l') * c x z n m =
      ∑ n, c x' z' m' n * ∑ o, α.val k m o l * α.val k' o n l'

theorem exchange_mul_amplify_apply (α : Connection K L) {x y x' : K.Vertex} {w z' : L.Vertex}
    {Q : L.Vertex → Type} (D : ∀ w, Matrix (Prolong (K.Edge x) α.Edge w) (Q w) ℂ) (k : K.Edge x y)
    (k' : K.Edge y x') (n : α.Edge x' z') (q : Q w) (l' : L.Edge w z') :
    (exchange (K.Edge x) α.matrix z' * amplify L.Edge D z') ⟨x', ⟨y, k, k'⟩, n⟩ ⟨w, q, l'⟩ =
      ∑ o, α.val k' o n l' * D w ⟨y, k, o⟩ q := by
  rw [mul_amplify_apply, Fintype.sum_sigma, Finset.sum_eq_single y, Fintype.sum_prod_type,
    Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun o _ => ?_
    rw [exchange_apply, if_pos rfl]
    rfl
  · exact fun k₁ _ h => Finset.sum_eq_zero fun o _ =>
      by rw [exchange_apply, if_neg h.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ k) h
  · exact fun y₁ _ h => Finset.sum_eq_zero fun o _ => by
      rw [exchange_apply_of_ne z' h.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ y) h

theorem IsFlatElement.exists_eq_whisker {c : ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ}
    (h : IsFlatElement α β c) : ∃ d : ∀ y w, Matrix (β.Edge y w) (α.Edge y w) ℂ,
      (∀ y, K.odd y = false → d y = 0) ∧ ∀ x w, K.odd x = false →
        whisker (K.Edge x) d w * α.matrix x w = β.matrix x w * amplify L.Edge (c x) w := by
  choose t ht using L.exists_edge
  let e := fun w => (ht w).some
  let T := fun y z' => (β.matrix y z')ᴴ * (whisker (K.Edge y) c z' * α.matrix y z')
  let d : ∀ y w, Matrix (β.Edge y w) (α.Edge y w) ℂ := fun y w =>
    if K.odd y then Matrix.of fun m n => T y (t w) ⟨w, m, e w⟩ ⟨w, n, e w⟩ else 0
  refine ⟨d, fun y hy => funext fun w => if_neg (by simp [hy]), fun x w hx => ?_⟩
  let S := fun w => β.matrix x w * amplify L.Edge (c x) w * (α.matrix x w)ᴴ
  have h1 : ∀ z', exchange (K.Edge x) β.matrix z' *
      amplify L.Edge (fun w => β.matrix x w * amplify L.Edge (c x) w) z' =
        whisker (Prolong (K.Edge x) K.Edge) c z' *
          (exchange (K.Edge x) α.matrix z' * amplify L.Edge (α.matrix x) z') := fun z' => by
    ext ⟨x', ⟨y, k, k'⟩, m'⟩ ⟨w, ⟨z, m, l⟩, l'⟩
    rw [exchange_mul_amplify_apply, whisker_mul_apply]
    refine Eq.trans ?_ ((h k k' m m' l l' hx).trans ?_)
    · simp only [mul_amplify_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun o _ => ?_
      show β.val k' o m' l' * (β.val k n o l * c x z n m) = _
      ring
    · refine Finset.sum_congr rfl fun n _ => congrArg (c x' z' m' n * ·) ?_
      rw [exchange_mul_amplify_apply]
      exact Finset.sum_congr rfl fun o _ => mul_comm _ _
  have h2 : ∀ z', amplify L.Edge S z' = exchange (K.Edge x) T z' := fun z' => by
    have e1 := conjTranspose_exchange_mul_exchange (P := K.Edge x) β.conjTranspose_mul_matrix z'
    have e2 := amplify_mul_conjTranspose_amplify (E := L.Edge) (α.matrix_mul_conjTranspose x) z'
    calc amplify L.Edge S z' = amplify L.Edge (fun w => β.matrix x w * amplify L.Edge (c x) w) z' *
          (amplify L.Edge (α.matrix x) z')ᴴ := by rw [amplify_conjTranspose, ← amplify_mul]
      _ = (exchange (K.Edge x) β.matrix z')ᴴ * (exchange (K.Edge x) β.matrix z' *
          amplify L.Edge (fun w => β.matrix x w * amplify L.Edge (c x) w) z') *
          (amplify L.Edge (α.matrix x) z')ᴴ := by rw [← Matrix.mul_assoc _ᴴ, e1, Matrix.one_mul]
      _ = (exchange (K.Edge x) β.matrix z')ᴴ * (whisker (Prolong (K.Edge x) K.Edge) c z' *
          exchange (K.Edge x) α.matrix z') := by
        rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, e2, Matrix.mul_one]
      _ = exchange (K.Edge x) T z' := by
        rw [whisker_prolong, exchange_conjTranspose, exchange_mul, exchange_mul]
  have h3 : S w = whisker (K.Edge x) d w := by
    ext ⟨y, k, m⟩ ⟨y₁, k₁, n⟩
    have h4 := congrFun (congrFun (h2 (t w)) ⟨w, ⟨y, k, m⟩, e w⟩) ⟨w, ⟨y₁, k₁, n⟩, e w⟩
    rw [amplify_apply, if_pos rfl] at h4
    refine h4.trans ?_
    by_cases hy : y = y₁
    · subst hy
      rw [exchange_apply, whisker_apply]
      have h5 : d y w = Matrix.of fun m n => T y (t w) ⟨w, m, e w⟩ ⟨w, n, e w⟩ :=
        if_pos ((K.odd_of_edge k).trans (by rw [hx]; rfl))
      rw [h5]
      rfl
    · rw [exchange_apply_of_ne _ hy, whisker_apply_of_ne _ _ hy]
  rw [← h3, Matrix.mul_assoc, α.conjTranspose_mul_matrix, Matrix.mul_one]

/-- Relation with the source. The flat elements are the parts of flat fields at the even
vertices. -/
theorem isFlatElement_iff (c : ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ) :
    IsFlatElement α β c ↔ ∃ u : FlatField α β, ∀ x z, K.odd x = false → u.val x z = c x z := by
  constructor
  · intro h
    obtain ⟨d, h1, h2⟩ := h.exists_eq_whisker
    let c' : ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ := fun x => if K.odd x then 0 else c x
    have h3 : ∀ x w, whisker (K.Edge x) d w * α.matrix x w =
        β.matrix x w * amplify L.Edge (c' x) w := fun x w => by
      cases hx : K.odd x
      · rw [h2 x w hx, show c' x = c x from if_neg (by simp [hx])]
      · have h4 : whisker (K.Edge x) d w = 0 := Links5.whisker_eq_zero fun v k =>
          congrFun (h1 v ((K.odd_of_edge k).trans (by rw [hx]; rfl))) w
        rw [h4, show c' x = 0 from if_pos hx, amplify_zero, Matrix.zero_mul, Matrix.mul_zero]
    refine ⟨Links5.flatField (c' + d) fun x w => ?_, fun x z hx => ?_⟩
    · rw [Links5.whisker_add, Matrix.add_mul, Links5.flat_symm h3, h3, Pi.add_apply, amplify_add,
        Matrix.mul_add, add_comm]
    · show c' x z + d x z = c x z
      rw [h1 x hx, show c' x = c x from if_neg (by simp [hx])]
      exact add_zero _
  · rintro ⟨u, hu⟩ x y x' z w z' k k' m m' l l' hx
    have hx' : K.odd x' = false := by rw [K.odd_of_edge k', K.odd_of_edge k, hx]; rfl
    rw [← hu x z hx, ← hu x' z' hx']
    calc _ = ∑ o, β.val k' o m' l' * ∑ n, β.val k n o l * u.val x z n m := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ o, β.val k' o m' l' * ∑ p, u.val y w o p * α.val k m p l :=
          Finset.sum_congr rfl fun o _ => congrArg _ (u.flat k m o l)
      _ = ∑ p, (∑ o, β.val k' o m' l' * u.val y w o p) * α.val k m p l := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun n _ => by ring
      _ = _ := by
          simp only [u.flat, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun n _ => by ring

/-- The flat fields of a sum of two connections are the block matrices of flat fields between the
summands. -/
theorem exists_val_sum_iff (a : ∀ x z, Matrix (α.Edge x z) (α.Edge x z) ℂ)
    (b : ∀ x z, Matrix (α.Edge x z) (β.Edge x z) ℂ) (c : ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ)
    (d : ∀ x z, Matrix (β.Edge x z) (β.Edge x z) ℂ) :
    (∃ u : FlatField (α.sum β) (α.sum β), ∀ x z,
      u.val x z = Matrix.fromBlocks (a x z) (b x z) (c x z) (d x z)) ↔
        (∃ u : FlatField α α, u.val = a) ∧ (∃ u : FlatField β α, u.val = b) ∧
          (∃ u : FlatField α β, u.val = c) ∧ ∃ u : FlatField β β, u.val = d := by
  constructor
  · rintro ⟨u, hu⟩
    have h := @u.flat
    simp only [Connection.sum_edge_sum, hu] at h
    refine ⟨⟨⟨a, fun k m m' l => ?_⟩, rfl⟩, ⟨⟨b, fun k m m' l => ?_⟩, rfl⟩,
      ⟨⟨c, fun k m m' l => ?_⟩, rfl⟩,
      ⟨d, fun k m m' l => ?_⟩, rfl⟩
    · simpa [Connection.sum, Connection.sumVal] using h k (.inl m) (.inl m') l
    · simpa [Connection.sum, Connection.sumVal] using h k (.inr m) (.inl m') l
    · simpa [Connection.sum, Connection.sumVal] using h k (.inl m) (.inr m') l
    · simpa [Connection.sum, Connection.sumVal] using h k (.inr m) (.inr m') l
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩⟩
    refine ⟨⟨fun x z => .fromBlocks (a.val x z) (b.val x z) (c.val x z) (d.val x z),
      fun k m m' l => ?_⟩,
      fun _ _ => rfl⟩
    rw [Connection.sum_edge_sum, Connection.sum_edge_sum]
    rcases m with m | m <;> rcases m' with m' | m' <;>
      simp [Connection.sum, Connection.sumVal, a.flat, b.flat, c.flat, d.flat]

end Published5.FlatFieldSanity
