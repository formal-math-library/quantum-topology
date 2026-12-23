import Canon.Topology.Homotopy.Excision
import Canon.AlgebraicTopology.CellularHomology.Basic
import Canon.Topology.Homotopy.HomotopyGroup.Whitehead

universe u

open Set unitInterval Topology Topology.Homotopy

namespace HomotopyExcision.Sanity

/-- Degenerate case: the empty space carries exactly one triad, `(∅; ∅, ∅)`. This catches a triad
that carries a basepoint in `A ∩ B`. Catalogue: ht-def-triad. -/
theorem triad_empty : Nonempty (Triad Empty) ∧ Subsingleton (Triad Empty) :=
  ⟨⟨⟨∅, ∅⟩⟩, ⟨fun S T ↦ by
    obtain ⟨A, B⟩ := S
    obtain ⟨A', B'⟩ := T
    congr <;> ext e <;> exact e.elim⟩⟩

/-- Non-instance of a triple: `(Bool; {true}, {false})` is a triad with neither subspace
contained in the other. This catches a triad defined as a triple `B ⊆ A ⊆ X`.
Catalogue: ht-def-triad. -/
theorem exists_triad_not_triple :
    ∃ T : Triad Bool, ¬ T.left ⊆ T.right ∧ ¬ T.right ⊆ T.left :=
  ⟨⟨{true}, {false}⟩, by simp only [singleton_subset_iff, mem_singleton_iff, Bool.true_eq_false,
    not_false_eq_true], by simp only [singleton_subset_iff, mem_singleton_iff, Bool.false_eq_true,
    not_false_eq_true]⟩

section CW

variable {X : Type u} [TopologicalSpace X] [CWSpace X]

/-- The two subspaces of a CW triad are closed (they are subcomplexes). A bare triad need not have
closed subspaces. Catalogue: ht-def-cw-triad. -/
theorem cwTriad_isClosed (T : CWTriad X) :
    IsClosed (T.left : Set X) ∧ IsClosed (T.right : Set X) :=
  ⟨T.left.closed, T.right.closed⟩

/-- Non-instance: on a nonempty CW complex, `(X; ∅, ∅)` is not a CW triad. This catches the
covering condition `X = A ∪ B` being dropped. Catalogue: ht-def-cw-triad. -/
theorem not_exists_cwTriad_empty_empty [Nonempty X] :
    ¬ ∃ T : CWTriad X, (T.left : Set X) = ∅ ∧ (T.right : Set X) = ∅ := by
  rintro ⟨T, hA, hB⟩
  have h := T.union_eq
  rw [hA, hB, empty_union] at h
  exact empty_ne_univ h

/-- Every CW complex has the CW triad `(X; ∅, X)`, whose subcomplexes are the `0`-skeleton `∅` and
`X` itself. So a CW triad needs neither `B ⊆ A` nor a point of `A ∩ B`; on the empty complex this
is the triad `(∅; ∅, ∅)`. Catalogue: ht-def-cw-triad. -/
theorem exists_cwTriad_empty_univ :
    ∃ T : CWTriad X, (T.left : Set X) = ∅ ∧ (T.right : Set X) = univ :=
  ⟨⟨RelCWComplex.skeletonLT (univ : Set X) 0, RelCWComplex.skeletonLT (univ : Set X) ⊤, by
      rw [CWComplex.skeletonLT_zero_eq_empty, RelCWComplex.skeletonLT_top, empty_union]⟩,
    CWComplex.skeletonLT_zero_eq_empty, RelCWComplex.skeletonLT_top⟩

end CW

/-- The point `y ∈ Iᵐ` with its `k`-th coordinate scaled by `s`. -/
def squash {m : ℕ} (k : Fin m) (s : I) (y : I^(Fin m)) : I^(Fin m) :=
  Function.update y k (s * y k)

/-- `squash` is jointly continuous. -/
theorem continuous_squash {m : ℕ} (k : Fin m) :
    Continuous fun p : I × I^(Fin m) ↦ squash k p.1 p.2 :=
  continuous_snd.update k (continuous_induced_rng.2 ((continuous_subtype_val.comp
    continuous_fst).mul (continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd))))

/-- `squash` scales coordinate `k`. -/
theorem squash_self {m : ℕ} (k : Fin m) (s : I) (y : I^(Fin m)) : squash k s y k = s * y k :=
  Function.update_self _ _ _

/-- `squash` fixes the other coordinates. -/
theorem squash_ne {m : ℕ} {k j : Fin m} (h : j ≠ k) (s : I) (y : I^(Fin m)) :
    squash k s y j = y j :=
  Function.update_of_ne h _ _

/-- If `f` is `x` where coordinate `k` vanishes and scaling coordinate `k` preserves `P`,
then `f` is homotopic through `P` to the constant map at `x`. -/
theorem homotopicWith_const_of_squash {X : Type u} [TopologicalSpace X] {m : ℕ}
    {P : C(I^(Fin m), X) → Prop} (f : C(I^(Fin m), X)) (k : Fin m) (x : X)
    (h0 : ∀ y : I^(Fin m), y k = 0 → f y = x)
    (hP : ∀ s : I, P ⟨fun y ↦ f (squash k s y),
      f.continuous.comp ((continuous_squash k).comp (continuous_const.prodMk continuous_id))⟩) :
    ContinuousMap.HomotopicWith (ContinuousMap.const _ x) f P :=
  ⟨{ toFun := fun p ↦ f (squash k p.1 p.2)
     continuous_toFun := f.continuous.comp (continuous_squash k)
     map_zero_left := fun y ↦ h0 _ ((squash_self k 0 y).trans (zero_mul _))
     map_one_left := fun y ↦ by
       show f (squash k 1 y) = f y
       simp only [squash, one_mul, Function.update_eq_self]
     prop' := hP }⟩

section TriadHomotopy

variable {X : Type u} [TopologicalSpace X]

/-- Degenerate case `B = X`: `π_{n+2}(X; A, X)` is a single point, since `P(X; *, X)` and
`P(A; *, A)` are contractible. The contraction pushes the path coordinate to `0`. This catches
dropping the face `I^{q-1} × {0} ↦ *`. Catalogue: ht-def-triad-homotopy-groups. -/
theorem subsingleton_of_right_eq_univ (T : Triad X) (hB : T.right = univ) (n : ℕ)
    (x : ↥(T.left ∩ T.right)) : Subsingleton (T.HomotopyGroup n x) := by
  have hA : (Fin.last n).castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
  have key : ∀ f : {f // T.IsTetradMap x n f},
      ContinuousMap.HomotopicWith (ContinuousMap.const _ (x : X)) f.1 (T.IsTetradMap x n) :=
    fun f ↦ homotopicWith_const_of_squash f.1 (Fin.last (n + 1)) x
      (fun y hy ↦ f.2.2.2 y (Or.inl hy)) fun s ↦ by
        refine ⟨fun y hy ↦ f.2.1 _ ((squash_ne hA s y).trans hy), fun y _ ↦ ?_, ?_⟩
        · show f.1 _ ∈ T.right
          exact eq_univ_iff_forall.mp hB _
        · rintro y (hy | hy | ⟨i, hy⟩)
          · exact f.2.2.2 _ (Or.inl ((squash_self _ s y).trans (by rw [hy, mul_zero])))
          · exact f.2.2.2 _ (Or.inr (Or.inl ((squash_ne hA s y).trans hy)))
          · exact f.2.2.2 _ (Or.inr (Or.inr ⟨i, by
              rwa [squash_ne (Fin.castSucc_lt_last _).ne]⟩))
  exact ⟨fun a b ↦ Quotient.inductionOn₂ a b fun f g ↦
    Quotient.sound ((key f).symm.trans (key g))⟩

/-- Degenerate case `A = X`: `π_{n+2}(X; X, B)` is a single point, since it is
`π_{n+1}(P(X; *, B), P(X; *, B))`. The contraction pushes coordinate `q - 1` to `0`. This catches
dropping the face `I^{q-2} × {0} × I ↦ *`. Catalogue: ht-def-triad-homotopy-groups. -/
theorem subsingleton_of_left_eq_univ (T : Triad X) (hA : T.left = univ) (n : ℕ)
    (x : ↥(T.left ∩ T.right)) : Subsingleton (T.HomotopyGroup n x) := by
  have hT : Fin.last (n + 1) ≠ (Fin.last n).castSucc := (Fin.castSucc_lt_last _).ne'
  have hI : ∀ i : Fin n, i.castSucc.castSucc ≠ (Fin.last n).castSucc :=
    fun i h ↦ (Fin.castSucc_lt_last i).ne (Fin.castSucc_injective _ h)
  have key : ∀ f : {f // T.IsTetradMap x n f},
      ContinuousMap.HomotopicWith (ContinuousMap.const _ (x : X)) f.1 (T.IsTetradMap x n) :=
    fun f ↦ homotopicWith_const_of_squash f.1 (Fin.last n).castSucc x
      (fun y hy ↦ f.2.2.2 y (Or.inr (Or.inl hy))) fun s ↦ by
        refine ⟨fun y _ ↦ ?_, fun y hy ↦ f.2.2.1 _ ((squash_ne hT s y).trans hy), ?_⟩
        · show f.1 _ ∈ T.left
          exact eq_univ_iff_forall.mp hA _
        · rintro y (hy | hy | ⟨i, hy⟩)
          · exact f.2.2.2 _ (Or.inl ((squash_ne hT s y).trans hy))
          · exact f.2.2.2 _ (Or.inr (Or.inl ((squash_self _ s y).trans (by rw [hy, mul_zero]))))
          · exact f.2.2.2 _ (Or.inr (Or.inr ⟨i, by rwa [squash_ne (hI i)]⟩))
  exact ⟨fun a b ↦ Quotient.inductionOn₂ a b fun f g ↦
    Quotient.sound ((key f).symm.trans (key g))⟩

/-- Agreement with `π_q(X, *)`: for the triad `(X; {*}, {*})` the maps of tetrads are exactly the
based `q`-cubes (`GenLoop`), those sending all of `∂I^q` to `*`. So `π_q(X; *, *)` is `π_q(X, *)` at
the level of representatives. This catches dropping any of the faces `∂I^{q-2} × I`,
`I^{q-2} × {0} × I` or `I^{q-1} × {0}`. Catalogue: ht-def-triad-homotopy-groups. -/
theorem isTetradMap_point_iff (x : X) (n : ℕ) (f : C(I^(Fin (n + 2)), X)) :
    (⟨{x}, {x}⟩ : Triad X).IsTetradMap x n f ↔ f ∈ GenLoop (Fin (n + 2)) X x := by
  constructor
  · rintro ⟨hA, hB, h0⟩ y ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last =>
      rcases hi with hi | hi
      exacts [h0 y (Or.inl hi), hB y hi]
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        rcases hi with hi | hi
        exacts [h0 y (Or.inr (Or.inl hi)), hA y hi]
      | cast k => exact h0 y (Or.inr (Or.inr ⟨k, hi⟩))
  · intro hf
    refine ⟨fun y hy ↦ hf y ⟨_, Or.inr hy⟩, fun y hy ↦ hf y ⟨_, Or.inr hy⟩, fun y hy ↦ hf y ?_⟩
    rcases hy with hy | hy | ⟨i, hy⟩
    exacts [⟨_, Or.inl hy⟩, ⟨_, Or.inl hy⟩, ⟨_, hy⟩]

/-- On representatives, the maps of tetrads for `(X; {x}, {x})` are the based `q`-cubes. -/
def pointTetradEquiv (x : X) (n : ℕ) :
    {f // (⟨{x}, {x}⟩ : Triad X).IsTetradMap x n f} ≃ GenLoop (Fin (n + 2)) X x :=
  Equiv.subtypeEquivRight (isTetradMap_point_iff x n)

/-- Agreement with `π_q(X, *)` up to homotopy: for the triad `(X; {*}, {*})`, two maps of tetrads
are homotopic through maps of tetrads exactly when they are homotopic rel `∂I^q` as based cubes.
So the quotient identifies exactly what `π_q(X, *)` identifies. This catches unrestricted
homotopies, which identify any two cubes in a path-connected `X`, and homotopies rel `∂I^q` on the permissive side. Catalogue: ht-def-triad-homotopy-groups. -/
theorem homotopySetoid_point_iff (x : X) (n : ℕ)
    (f g : {f // (⟨{x}, {x}⟩ : Triad X).IsTetradMap x n f}) :
    ((⟨{x}, {x}⟩ : Triad X).homotopySetoid n x).r f g ↔
      GenLoop.Homotopic (pointTetradEquiv x n f) (pointTetradEquiv x n g) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨{ toHomotopy := H.toHomotopy
             prop' := fun t y hy ↦ ((isTetradMap_point_iff x n _).1 (H.prop t) y hy).trans
               ((pointTetradEquiv x n f).2 y hy).symm }⟩
  · rintro ⟨K⟩
    exact ⟨{ toHomotopy := K.toHomotopy
             prop' := fun t ↦ (isTetradMap_point_iff x n _).2 fun y hy ↦
               (K.prop t y hy).trans ((pointTetradEquiv x n f).2 y hy) }⟩

/-- Agreement with `π_q(X, *)` on classes: `π_q(X; {*}, {*}) ≃ π_q(X, *)`, the class of a map of
tetrads going to the class of the same cube. Catalogue: ht-def-triad-homotopy-groups. -/
def pointHomotopyGroupEquiv (x : X) (n : ℕ) :
    (⟨{x}, {x}⟩ : Triad X).HomotopyGroup n ⟨x, rfl, rfl⟩ ≃ HomotopyGroup.Pi (n + 2) X x :=
  Quotient.congr (pointTetradEquiv x n) (homotopySetoid_point_iff x n)

/-- Replacing coordinate `i` of the first `n` coordinates of `y ∈ I^{n+2}` and appending
the last two is replacing coordinate `i` of `y`. -/
theorem append_update_castAdd {n : ℕ} (y : I^(Fin (n + 2))) (i : Fin n) (a : I) :
    Fin.append (Function.update (fun k ↦ y (Fin.castAdd 2 k)) i a)
      (fun j ↦ y (Fin.natAdd n j)) = Function.update y (Fin.castAdd 2 i) a := by
  funext j
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
  · rw [Fin.append_left]
    by_cases h : k = i
    · subst h
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne fun e ↦ h (Fin.castAdd_inj.mp e)]
  · rw [Fin.append_right, Function.update_of_ne fun e ↦ by
      have := congrArg Fin.val e
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega]

/-- Agreement with `π_q(X, *)` as groups for `q ≥ 3`: `π_q(X; {*}, {*}) ≃* π_q(X, *)`. This catches
a group law on `π_q(X; A, B)` that is not concatenation in a cube coordinate. (The target is
abelian, so this does not see the order of the factors; `mk_mul_mk` does.)
Catalogue: ht-def-triad-homotopy-groups. -/
def pointHomotopyGroupMulEquiv (x : X) (n : ℕ) :
    (⟨{x}, {x}⟩ : Triad X).HomotopyGroup (n + 1) ⟨x, rfl, rfl⟩ ≃* HomotopyGroup.Pi (n + 3) X x where
  toEquiv := pointHomotopyGroupEquiv x (n + 1)
  map_mul' a b := Quotient.inductionOn₂ a b fun f g ↦ by
    refine Eq.trans ?_ (mul_comm _ _)
    change pointHomotopyGroupEquiv x (n + 1) ((Triad.homotopyGroupEquiv _ _ _).symm
        (((· * ·) : _ → _ → HomotopyGroup.Pi (n + 1) _ _) ⟦Triad.curryEquiv _ _ _ g⟧
          ⟦Triad.curryEquiv _ _ _ f⟧)) =
      ((· * ·) : _ → _ → HomotopyGroup.Pi (n + 3) X x) ⟦pointTetradEquiv x (n + 1) g⟧
        ⟦pointTetradEquiv x (n + 1) f⟧
    rw [HomotopyGroup.mul_spec (i := 0), HomotopyGroup.mul_spec (i := Fin.castAdd 2 0)]
    change Quotient.mk _ (pointTetradEquiv x (n + 1) ((Triad.curryEquiv _ (n + 1) _).symm
      (GenLoop.transAt 0 (Triad.curryEquiv _ _ _ f) (Triad.curryEquiv _ _ _ g)))) = _
    refine congrArg _ (GenLoop.ext _ _ fun y ↦ ?_)
    change (GenLoop.transAt 0 (Triad.curryEquiv _ _ _ f) (Triad.curryEquiv _ _ _ g)
      (fun i ↦ y (Fin.castAdd 2 i))).1 (fun j ↦ y (Fin.natAdd (n + 1) j)) =
        GenLoop.transAt (Fin.castAdd 2 0) (pointTetradEquiv x (n + 1) f)
          (pointTetradEquiv x (n + 1) g) y
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs
    · exact congrArg f.1 (append_update_castAdd y 0 _)
    · exact congrArg g.1 (append_update_castAdd y 0 _)

/-- The product of `π_q(X; A, B)`, `q ≥ 3`, on representatives, in the field's order
(CONVENTIONS-ht): for maps of tetrads `f, g : I^q → X`, `[f] * [g]` is the class of the
concatenation ⸢`f`, then `g`⸣ in coordinate `0` (the first coordinate of `I^{q-2}`), i.e. of any
map of tetrads `h` with `h y = f (2y₀, y₁, …)` for `y₀ ≤ 1/2` and `h y = g (2y₀ - 1, y₁, …)` for
`y₀ ≥ 1/2`. This catches Mathlib's reversed order (`[f] * [g]` = `g` followed by `f`).
Catalogue: ht-def-triad-homotopy-groups. -/
theorem mk_mul_mk (T : Triad X) (n : ℕ) (x : ↥(T.left ∩ T.right))
    (f g h : {f : C(I^(Fin (n + 3)), X) // T.IsTetradMap x (n + 1) f})
    (hh : ∀ y : I^(Fin (n + 3)), h.1 y = if (y 0 : ℝ) ≤ 1 / 2
      then f.1 (Function.update y 0 (projIcc 0 1 zero_le_one (2 * y 0)))
      else g.1 (Function.update y 0 (projIcc 0 1 zero_le_one (2 * y 0 - 1)))) :
    Triad.HomotopyGroup.mk f * Triad.HomotopyGroup.mk g = Triad.HomotopyGroup.mk h := by
  change (T.homotopyGroupEquiv (n + 1) x).symm
      (((· * ·) : _ → _ → HomotopyGroup.Pi (n + 1) _ _) ⟦T.curryEquiv _ x g⟧
        ⟦T.curryEquiv _ x f⟧) = _
  rw [HomotopyGroup.mul_spec (i := 0)]
  change Quotient.mk _ ((T.curryEquiv (n + 1) x).symm
    (GenLoop.transAt 0 (T.curryEquiv _ x f) (T.curryEquiv _ x g))) = Quotient.mk _ h
  refine congrArg _ (Subtype.ext (ContinuousMap.ext fun y ↦ ?_))
  change (GenLoop.transAt 0 (T.curryEquiv _ x f) (T.curryEquiv _ x g)
    (fun i ↦ y (Fin.castAdd 2 i))).1 (fun j ↦ y (Fin.natAdd (n + 1) j)) = h.1 y
  rw [hh]
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs with h1 h2 h2
  · exact congrArg f.1 (append_update_castAdd y 0 _)
  · exact (h2 h1).elim
  · exact (h1 h2).elim
  · exact congrArg g.1 (append_update_castAdd y 0 _)

/-- The identity of the group `π_q(X; A, B)` (`q ≥ 3`) is the class of the constant map.
Catalogue: ht-def-triad-homotopy-groups. -/
theorem one_eq_default (T : Triad X) (n : ℕ) (x : ↥(T.left ∩ T.right)) :
    (1 : T.HomotopyGroup (n + 1) x) = default :=
  rfl

end TriadHomotopy

/-- The class `ι_m ∈ π_m(S^m)` of the quotient map `I^m → S^m = I^m/∂I^m`. -/
def sphereClass (m : ℕ) :
    Ω^ (Fin m) (Cube.BoundaryQuot (Fin m)) (Cube.BoundaryQuot.base (Fin m)) :=
  ⟨⟨fun y ↦ Cube.BoundaryQuot.mk y, continuous_quot_mk⟩,
    fun _ ⟨i, hi⟩ ↦ Quot.sound ⟨⟨i, hi⟩, ⟨i, Or.inl rfl⟩⟩⟩

/-- A point of `∂I^{m+1}` either has its first `m` coordinates in `∂I^m` or has last
coordinate `0` or `1`. -/
theorem boundary_succ {m : ℕ} (u : I^(Fin (m + 1))) (hu : u ∈ Cube.boundary (Fin (m + 1))) :
    (Cube.BoundaryQuot.mk fun i ↦ u i.castSucc) = Cube.BoundaryQuot.base (Fin m) ∨
      u (Fin.last m) = 0 ∨ u (Fin.last m) = 1 := by
  obtain ⟨i, hi⟩ := hu
  induction i using Fin.lastCases with
  | last => exact Or.inr hi
  | cast j => exact Or.inl (Quot.sound ⟨⟨j, hi⟩, ⟨j, Or.inl rfl⟩⟩)

/-- `S^{m+1} → S^m ∧ S¹ = ΣS^m`, `[y] ↦ [[y₁, …, y_m], y_{m+1}]`. This is May's
identification `S^{q+1} ≅ S^q ∧ S¹`, with the last cube coordinate as the `S¹` coordinate. -/
def sphereSuspend (m : ℕ) : C(Cube.BoundaryQuot (Fin (m + 1)),
    ReducedSuspension (Cube.BoundaryQuot (Fin m)) (Cube.BoundaryQuot.base (Fin m))) where
  toFun := Quot.lift (fun y : I^(Fin (m + 1)) ↦
      Quot.mk _ (Cube.BoundaryQuot.mk fun i ↦ y i.castSucc, y (Fin.last m)))
    fun u v h ↦ Quot.sound ⟨boundary_succ u h.1, boundary_succ v h.2⟩
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    ((continuous_quot_mk.comp (continuous_pi fun i ↦ continuous_apply i.castSucc)).prodMk
      (continuous_apply _)))

/-- For `X = S^q` (`q ≥ 1`), `Σ : π_q(S^q) → π_{q+1}(ΣS^q)` sends the class of the
identity to the class of the identity of `S^{q+1}`, read through `S^{q+1} ≅ S^q ∧ S¹`. This
catches the suspension coordinate placed first (`S¹ ∧ S^q`) and a reversed suspension coordinate
`t ↦ 1 - t`. Catalogue: ht-con-suspension-homomorphism. -/
theorem suspension_sphereClass (n : ℕ) :
    HomotopyGroup.mapHom (x₀ := Cube.BoundaryQuot.base _) (y₀ := ReducedSuspension.base _ _)
        (sphereSuspend (n + 1)) rfl (n + 1) (Quotient.mk _ (sphereClass (n + 2))) =
      HomotopyGroup.suspension (n + 1) (Quotient.mk _ (sphereClass (n + 1))) :=
  rfl

/-- In a quotient collapsing `{p | P p}` to a point, two classes agree exactly when the
points agree or both are collapsed. -/
theorem quot_mk_eq_iff {α : Type*} (P : α → Prop) {a b : α} :
    Quot.mk (fun p q ↦ P p ∧ P q) a = Quot.mk _ b ↔ a = b ∨ P a ∧ P b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hS : Equivalence fun a b : α ↦ a = b ∨ P a ∧ P b := by
      refine ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.imp Eq.symm And.symm, fun h k ↦ ?_⟩
      rcases h with rfl | ⟨ha, hb'⟩ <;> rcases k with rfl | ⟨hb, hc⟩
      exacts [Or.inl rfl, Or.inr ⟨hb, hc⟩, Or.inr ⟨ha, hb'⟩, Or.inr ⟨ha, hc⟩]
    exact hS.eqvGen_iff.1 ((Quot.eqvGen_exact h).mono fun _ _ ↦ Or.inr)
  · rintro (rfl | h)
    exacts [rfl, Quot.sound h]

/-- A point of `I^{m+1}` whose first `m` coordinates lie in `∂I^m`, or whose last
coordinate is `0` or `1`, lies in `∂I^{m+1}`. -/
theorem mem_boundary_succ {m : ℕ} {u : I^(Fin (m + 1))}
    (hu : (fun i ↦ u (Fin.castSucc i)) ∈ Cube.boundary (Fin m) ∨ u (Fin.last m) = 0 ∨
      u (Fin.last m) = 1) : u ∈ Cube.boundary (Fin (m + 1)) := by
  rcases hu with ⟨i, hi⟩ | hu
  exacts [⟨_, hi⟩, ⟨_, hu⟩]

/-- In `S^{m+1} = I^{m+1}/∂I^{m+1}` the basepoint is exactly the class of the boundary. -/
theorem boundaryQuot_mk_eq_base_iff {m : ℕ} (w : I^(Fin (m + 1))) :
    Cube.BoundaryQuot.mk w = Cube.BoundaryQuot.base (Fin (m + 1)) ↔
      w ∈ Cube.boundary (Fin (m + 1)) := by
  refine ((quot_mk_eq_iff (· ∈ Cube.boundary (Fin (m + 1)))).trans ?_)
  refine ⟨?_, fun h ↦ Or.inr ⟨h, 0, Or.inl rfl⟩⟩
  rintro (rfl | ⟨h, -⟩)
  exacts [⟨0, Or.inl rfl⟩, h]

/-- `sphereSuspend` is a bijection `S^{q+1} → S^q ∧ S¹` for `q ≥ 1`, so `suspension_sphereClass`
reads through a genuine identification. (For `q = 0` the cube model's `I^0/∂I^0` is a point, not
`S^0`.) Catalogue: ht-con-suspension-homomorphism. -/
theorem sphereSuspend_bijective (n : ℕ) : Function.Bijective (sphereSuspend (n + 1)) := by
  refine ⟨fun a b h ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := Quot.exists_rep a
    obtain ⟨v, rfl⟩ := Quot.exists_rep b
    change Quot.mk _ (Cube.BoundaryQuot.mk fun i : Fin (n + 1) ↦ u i.castSucc, u (Fin.last _)) =
      Quot.mk _ (Cube.BoundaryQuot.mk fun i : Fin (n + 1) ↦ v i.castSucc, v (Fin.last _)) at h
    have key : ∀ w : I^(Fin (n + 2)), (Cube.BoundaryQuot.mk (fun i : Fin (n + 1) ↦ w i.castSucc) =
        Cube.BoundaryQuot.base _ ∨ w (Fin.last _) = 0 ∨ w (Fin.last _) = 1) →
        w ∈ Cube.boundary (Fin (n + 2)) :=
      fun w hw ↦ mem_boundary_succ (hw.imp_left (boundaryQuot_mk_eq_base_iff _).1)
    rcases (quot_mk_eq_iff (fun p : Cube.BoundaryQuot (Fin (n + 1)) × I ↦
        p.1 = Cube.BoundaryQuot.base _ ∨ p.2 = 0 ∨ p.2 = 1)).1 h with h | ⟨hu, hv⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rcases (quot_mk_eq_iff (· ∈ Cube.boundary (Fin (n + 1)))).1 h1 with h1 | ⟨hu, hv⟩
      · refine congrArg _ (funext fun i ↦ ?_)
        induction i using Fin.lastCases with
        | last => exact h2
        | cast j => exact congrFun h1 j
      · exact Quot.sound ⟨mem_boundary_succ (Or.inl hu), mem_boundary_succ (Or.inl hv)⟩
    · exact Quot.sound ⟨key u hu, key v hv⟩
  · obtain ⟨⟨w, t⟩, rfl⟩ := Quot.exists_rep s
    obtain ⟨w, rfl⟩ := Quot.exists_rep w
    refine ⟨Quot.mk _ (Fin.snoc w t : I^(Fin (n + 2))), ?_⟩
    change Quot.mk _ (Cube.BoundaryQuot.mk fun i : Fin (n + 1) ↦
        (Fin.snoc w t : I^(Fin (n + 2))) i.castSucc,
      (Fin.snoc w t : I^(Fin (n + 2))) (Fin.last _)) = _
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rfl

/-- Naturality: for a based map `f : (X, x₀) → (Y, y₀)`, `Σ ∘ f_* = (Σf)_* ∘ Σ` on `π_q(X, x₀)`,
`q ≥ 1`, with `Σf = f ∧ id` the induced map of reduced suspensions. This catches a suspension
that does not act on the `X` factor alone. Catalogue: ht-con-suspension-homomorphism. -/
theorem suspension_mapHom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X}
    {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) (a : HomotopyGroup.Pi (n + 1) X x₀) :
    HomotopyGroup.suspension (n + 1) (HomotopyGroup.mapHom f hf n a) =
      HomotopyGroup.mapHom (ReducedSuspension.map f hf)
        (congrArg (fun y ↦ Quot.mk _ (y, 0)) hf) (n + 1) (HomotopyGroup.suspension (n + 1) a) :=
  Quotient.inductionOn a fun _ ↦ rfl

end HomotopyExcision.Sanity
