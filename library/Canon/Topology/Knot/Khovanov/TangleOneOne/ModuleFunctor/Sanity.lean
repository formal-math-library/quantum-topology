/-
Tests of the functor `F_M`.
-/
import Canon.Lemmas.BarNatan.IntervalMonoidal
import Canon.Topology.Knot.Khovanov.TangleOneOne.Basic.Sanity
import Canon.Topology.Knot.Khovanov.TangleOneOne.ModuleFunctor
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tests of `F_M`

The tensor products behind the states, the values on the elementary surfaces, monoidality, and
the fact that these determine the functor. The last section reads these values off
`intervalFunctor` itself, at the bare interval, at `M = 0` and at `M = A`.
-/

namespace Khovanov.ModuleFunctorSanity

universe u

open CategoryTheory BarNatan BarNatan.Cobordism Finset
open scoped TensorProduct

open GradedAModule

/-- The basis vector of the factor of the circle `i` in the state `S`. -/
def vec (R : Type*) [CommRing R] {L : Type*} [DecidableEq L] (S : Finset L) (i : L) :
    DualNumber R :=
  if i ∈ S then DualNumber.eps else 1

/-- The basis `1`, `X` of the dual numbers. -/
noncomputable def basisA : Module.Basis Bool GroundRing (DualNumber GroundRing) :=
  .ofEquivFun
    { toFun := fun a b => cond b a.snd a.fst
      map_add' := fun x y => funext fun b => by cases b <;> rfl
      map_smul' := fun r x => funext fun b => by cases b <;> rfl
      invFun := fun f => TrivSqZeroExt.inl (f false) + TrivSqZeroExt.inr (f true)
      left_inv := fun a => TrivSqZeroExt.inl_fst_add_inr_snd_eq a
      right_inv := fun f => funext fun b => by cases b <;> simp }

/-- A state as a choice of `1` or `X` for every circle. -/
def stateChoice (L : Type) [Fintype L] [DecidableEq L] : Finset L ≃ (L → Bool) where
  toFun S l := decide (l ∈ S)
  invFun f := univ.filter fun l => f l = true
  left_inv S := by ext l; simp
  right_inv f := funext fun l => by simp

variable (M : GradedAModule.{u})

/-- The states with values in `M` are `A^{⊗n} ⊗ M`. -/
noncomputable def tensorEquiv (O : Smoothing 2) :
    ((⨂[GroundRing] _ : O.Loop, DualNumber GroundRing) ⊗[GroundRing] M.carrier) ≃ₗ[GroundRing]
      (Finset O.Loop → M.carrier) :=
  (TensorProduct.equivFinsuppOfBasisLeft (Basis.piTensorProduct fun _ : O.Loop => basisA)).trans
    ((Finsupp.linearEquivFunOnFinite GroundRing M.carrier (O.Loop → Bool)).trans
      (LinearEquiv.funCongrLeft GroundRing M.carrier (stateChoice O.Loop)))

/-- A state with value `m` is the tensor of `X` on the circles of the state, of `1` on the others
and of `m`. -/
theorem tensorEquiv_tmul (O : Smoothing 2) (S : Finset O.Loop) (m : M.carrier) :
    tensorEquiv M O ((⨂ₜ[GroundRing] i, vec GroundRing S i) ⊗ₜ m) = Pi.single S m := by
  have hb : (⨂ₜ[GroundRing] i, vec GroundRing S i) =
      Basis.piTensorProduct (fun _ : O.Loop => basisA) (stateChoice O.Loop S) := by
    rw [Basis.piTensorProduct_apply]
    congr 1
    funext i
    by_cases h : i ∈ S <;> ext <;> simp [vec, basisA, stateChoice, h]
  funext T
  change TensorProduct.equivFinsuppOfBasisLeft _ _ (stateChoice O.Loop T) = _
  rw [hb, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Module.Basis.repr_self]
  by_cases h : T = S
  · rw [h, Finsupp.single_eq_same, one_smul, Pi.single_eq_same]
  · rw [Finsupp.single_eq_of_ne ((stateChoice O.Loop).injective.ne h), zero_smul,
      Pi.single_eq_of_ne h]

/-- `A` acts on the factor `M` alone. -/
theorem tensorEquiv_smul (O : Smoothing 2) (a : DualNumber GroundRing) (S : Finset O.Loop)
    (m : M.carrier) :
    tensorEquiv M O ((⨂ₜ[GroundRing] i, vec GroundRing S i) ⊗ₜ (a • m)) =
      a • tensorEquiv M O ((⨂ₜ[GroundRing] i, vec GroundRing S i) ⊗ₜ m) := by
  rw [tensorEquiv_tmul, tensorEquiv_tmul, ← Pi.single_smul]

/-- The basis vectors `1` and `X` of the factors of the circles have the degrees `1` and `-1`. -/
theorem vec_mem_grading {L : Type} [DecidableEq L] (S : Finset L) (i : L) :
    vec GroundRing S i ∈ frobeniusGrading (if i ∈ S then -1 else 1) := by
  have h1 : (1 : GroundRing) ∈ GroundRing.grading 0 := SetLike.GradedOne.one_mem
  unfold vec
  split_ifs
  · exact ⟨by rw [DualNumber.fst_eps]; exact zero_mem _,
      by rw [DualNumber.snd_eps]; exact h1⟩
  · exact ⟨by rw [TrivSqZeroExt.fst_one]; exact h1,
      by rw [TrivSqZeroExt.snd_one]; exact zero_mem _⟩

/-- Degrees add: a state with a value of degree `j` has degree the sum of all of them. -/
theorem grading_add (O : Smoothing 2) (S : Finset O.Loop) {j : ℤ} {m : M.carrier}
    (hm : m ∈ M.grading j) :
    (Pi.single S m : Finset O.Loop → M.carrier) ∈
      (M.statesModule O).grading ((∑ i : O.Loop, if i ∈ S then -1 else 1) + j) := by
  intro T _
  by_cases h : T = S
  · subst h
    rw [Pi.single_eq_same]
    have hs : (∑ i : O.Loop, if i ∈ T then (-1 : ℤ) else 1) = O.loopDegree T := by
      rw [sum_ite, filter_mem_eq_inter, univ_inter, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset
          (subset_univ T), card_univ, Nat.cast_sub (card_le_univ T), Smoothing.loopDegree]
      ring
    rw [hs]
    simpa [add_sub_cancel_left] using hm
  · rw [Pi.single_eq_of_ne h]
    exact zero_mem _

/-- The functor on an object and on a morphism. -/
theorem functor_values {α β : IntervalCob} (f : α ⟶ β) :
    (M.intervalFunctor.obj α).1 = M.statesModule α.smoothing ∧
      AllDegrees.homToLinearMap (M.intervalFunctor.map f) =
        (M.surfaceMap (IntervalCob.surface f)).restrictScalars GroundRing :=
  ⟨rfl, rfl⟩

/-- The bare interval goes to `M`, and a zero module to zero modules. -/
theorem degenerate_cases :
    Nonempty ((Finset interval.Loop → M.carrier) ≃ₗ[DualNumber GroundRing] M.carrier) ∧
      (Subsingleton M.carrier → ∀ O, Subsingleton (M.statesModule O).carrier) :=
  ⟨⟨haveI : Unique (Finset interval.Loop) :=
      ⟨⟨∅⟩, fun _ => Finset.ext fun l => l.elim0⟩
    LinearEquiv.funUnique _ _ _⟩,
    fun _ O => inferInstanceAs (Subsingleton (Finset O.Loop → M.carrier))⟩

/-- A sum over the states of the bare interval. -/
theorem sum_interval {N : Type*} [AddCommMonoid N] (f : Finset interval.Loop → N) :
    ∑ S, f S = f ∅ := by
  rw [show (univ : Finset (Finset interval.Loop)) = {∅} by decide, sum_singleton]

/-- The circle of `circleInterval`. -/
def theCircle : circleInterval.Loop := Sum.inl (0 : Fin 1)

/-- A sum over the states of one circle beside the interval. -/
theorem sum_circleInterval {N : Type*} [AddCommMonoid N]
    (f : Finset circleInterval.Loop → N) : ∑ S, f S = f ∅ + f {theCircle} := by
  rw [show (univ : Finset (Finset circleInterval.Loop)) = {∅, {theCircle}} by decide,
    sum_pair (by decide)]

/-- The coefficient of a connected surface of genus `0` with at most two marks. -/
theorem entry_connected {O O' : Smoothing 2} (S : Finset O.Loop) (S' : Finset O'.Loop) {m b : ℕ}
    (hm : S.card + S'ᶜ.card = m) (hb : Fintype.card O'.Loop = b) :
    intervalEntry GroundRing.c (connected O O' 0) S S' =
      TrivSqZeroExt.inl (if m = 0 then 1 else 0) + TrivSqZeroExt.inr
        (if m = 1 then 1 else if m = 0 then (b : GroundRing) * GroundRing.c else 0) := by
  rw [intervalEntry_connected, hm, hb]
  congr 2 <;> simp [deformedFactor]

/-- The vector of one circle beside the interval as an element of `A ⊗ M`. -/
noncomputable def pairTensor (v : Finset circleInterval.Loop → M.carrier) :
    DualNumber GroundRing ⊗[GroundRing] M.carrier :=
  ∑ S, vec GroundRing S theCircle ⊗ₜ v S

/-- `T1` goes to `Δ_M`. -/
theorem map_saddleSplit (v : Finset interval.Loop → M.carrier) :
    pairTensor M (M.surfaceMap saddleSplit v) = deformedCoaction M.carrier GroundRing.c (v ∅) := by
  have e0 : intervalEntry GroundRing.c saddleSplit ∅ (∅ : Finset circleInterval.Loop) =
      DualNumber.eps := by
    rw [saddleSplit, entry_connected (m := 1) (b := 1) _ _ (by decide) (by decide)]
    exact TrivSqZeroExt.ext (by simp) (by simp)
  have e1 : intervalEntry GroundRing.c saddleSplit ∅ ({theCircle} : Finset circleInterval.Loop) =
      1 + GroundRing.c • DualNumber.eps := by
    rw [saddleSplit, entry_connected (m := 0) (b := 1) _ _ (by decide) (by decide)]
    exact TrivSqZeroExt.ext (by simp) (by simp)
  rw [pairTensor, sum_circleInterval, surfaceMap_apply, surfaceMap_apply, sum_interval,
    sum_interval, e0, e1]
  simp [vec, deformedCoaction, add_smul, smul_assoc, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  abel

/-- `T2` goes to `m_M`. -/
theorem map_saddleMerge (v : Finset circleInterval.Loop → M.carrier) :
    M.surfaceMap saddleMerge v ∅ = actionMul M.carrier (pairTensor M v) := by
  have e0 : intervalEntry GroundRing.c saddleMerge (∅ : Finset circleInterval.Loop) ∅ = 1 := by
    rw [saddleMerge, entry_connected (m := 0) (b := 0) _ _ (by decide) (by decide)]
    exact TrivSqZeroExt.ext (by simp) (by simp)
  have e1 : intervalEntry GroundRing.c saddleMerge ({theCircle} : Finset circleInterval.Loop) ∅ =
      DualNumber.eps := by
    rw [saddleMerge, entry_connected (m := 1) (b := 0) _ _ (by decide) (by decide)]
    exact TrivSqZeroExt.ext (by simp) (by simp)
  rw [pairTensor, sum_circleInterval, surfaceMap_apply, sum_circleInterval, e0, e1]
  simp [vec, actionMul]

/-- A handle on the strip goes to multiplication by `2X`; the strip to the identity. -/
theorem map_handle (v : Finset interval.Loop → M.carrier) :
    M.surfaceMap (connected interval interval 1) v =
        ((2 : GroundRing) • (DualNumber.eps : DualNumber GroundRing)) • v ∧
      M.surfaceMap (Cobordism.id interval) v = v := by
  refine ⟨funext fun S' => ?_, LinearMap.congr_fun (M.surfaceMap_id interval) v⟩
  obtain rfl : S' = ∅ := Finset.ext fun l => l.elim0
  have e : intervalEntry GroundRing.c (connected interval interval 1) ∅ ∅ =
      (2 : GroundRing) • DualNumber.eps := by
    rw [intervalEntry_connected,
      show (∅ : Finset interval.Loop).card + (∅ : Finset interval.Loop)ᶜ.card = 0 by decide]
    exact TrivSqZeroExt.ext (by simp [deformedFactor]) (by simp [deformedFactor])
  rw [surfaceMap_apply, sum_interval, e]
  rfl

/-- `T1` and `T2` lower the degree by `1`, as `Δ_M` and `m_M` do. -/
theorem saddle_degree {j : ℤ} (v : Finset interval.Loop → M.carrier)
    (w : Finset circleInterval.Loop → M.carrier) (hv : v ∈ (M.statesModule interval).grading j)
    (hw : w ∈ (M.statesModule circleInterval).grading j) :
    M.surfaceMap saddleSplit v ∈ (M.statesModule circleInterval).grading (j - 1) ∧
      M.surfaceMap saddleMerge w ∈ (M.statesModule interval).grading (j - 1) := by
  have h1 : saddleSplit.closeInterval.deg = -1 := by decide +kernel
  have h2 : saddleMerge.closeInterval.deg = -1 := by decide +kernel
  constructor
  · rw [sub_eq_neg_add, ← h1]
    exact M.surfaceMap_mem saddleSplit hv
  · rw [sub_eq_neg_add, ← h2]
    exact M.surfaceMap_mem saddleMerge hw

section Circles

variable {R : Type*} [CommRing R] (c : R)

/-- The `i`-th circle. -/
def circ {n : ℕ} (i : Fin n) : (Smoothing.circles n).Loop := i

/-- The coefficient of the connected surface of genus `0` between two collections of circles. -/
theorem entry_elementary {i j m : ℕ} (h : i + j ≠ 0) (S : Finset (Smoothing.circles j).Loop)
    (S' : Finset (Smoothing.circles i).Loop) (hm : S.card + S'ᶜ.card = m) :
    deformedEntry c (elementary i j) S S' =
      if m = 1 then 1 else if m = 0 then ((i : R) - 1) * c else 0 := by
  rw [elementary_eq_connected h]
  have x : Port (Smoothing.circles j) (Smoothing.circles i) :=
    if hj : j = 0 then Sum.inr (Sum.inr (circ ⟨0, by omega⟩))
    else Sum.inr (Sum.inl (circ ⟨0, by omega⟩))
  rw [deformedEntry_connected c 0 x, hm, card_circles]
  simp [deformedFactor]

theorem states_one (S : Finset (Smoothing.circles 1).Loop) : S = ∅ ∨ S = {circ (0 : Fin 1)} := by
  revert S
  decide

theorem states_two (S : Finset (Smoothing.circles 2).Loop) :
    S = ∅ ∨ S = {circ (0 : Fin 2)} ∨ S = {circ (1 : Fin 2)} ∨
      S = {circ (0 : Fin 2), circ (1 : Fin 2)} := by
  revert S
  decide

theorem sum_one {N : Type*} [AddCommMonoid N] (f : Finset (Smoothing.circles 1).Loop → N) :
    ∑ S, f S = f ∅ + f {circ (0 : Fin 1)} := by
  rw [show (univ : Finset (Finset (Smoothing.circles 1).Loop)) = {∅, {circ (0 : Fin 1)}} by decide,
    sum_pair (by decide)]

theorem sum_two {N : Type*} [AddCommMonoid N] (f : Finset (Smoothing.circles 2).Loop → N) :
    ∑ S, f S = f ∅ + (f {circ (0 : Fin 2)} +
      (f {circ (1 : Fin 2)} + f {circ (0 : Fin 2), circ (1 : Fin 2)})) := by
  rw [show (univ : Finset (Finset (Smoothing.circles 2).Loop)) = {∅, {circ (0 : Fin 2)},
      {circ (1 : Fin 2)}, {circ (0 : Fin 2), circ (1 : Fin 2)}} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]

theorem circ_ne : (circ (0 : Fin 2)) ≠ circ (1 : Fin 2) := by decide

/-- The merge of two circles goes to `m`. -/
theorem map_merge (S : Finset (Smoothing.circles 2).Loop) :
    vec R S (circ 0) * vec R S (circ 1) =
      ∑ S' : Finset (Smoothing.circles 1).Loop,
        deformedEntry c (elementary 1 2) S S' • vec R S' (circ 0) := by
  rw [sum_one, entry_elementary c (by omega) S ∅ rfl, entry_elementary c (by omega) S _ rfl]
  rcases states_two S with rfl | rfl | rfl | rfl <;>
    simp [vec, circ_ne, circ_ne.symm, card_compl, card_circles, card_insert_of_notMem,
      DualNumber.eps_mul_eps]

/-- The split of a circle goes to `Δ`. -/
theorem map_split (S : Finset (Smoothing.circles 1).Loop) :
    deformedComul R c (vec R S (circ 0)) =
      ∑ S' : Finset (Smoothing.circles 2).Loop,
        deformedEntry c (elementary 2 1) S S' • (vec R S' (circ 0) ⊗ₜ[R] vec R S' (circ 1)) := by
  rw [sum_two, entry_elementary c (by omega) S ∅ rfl,
    entry_elementary c (by omega) S {circ (0 : Fin 2)} rfl,
    entry_elementary c (by omega) S {circ (1 : Fin 2)} rfl,
    entry_elementary c (by omega) S {circ (0 : Fin 2), circ (1 : Fin 2)} rfl]
  have h2 : ((2 : R) - 1) * c = c := by ring
  rcases states_one S with rfl | rfl <;>
    simp [vec, circ_ne, circ_ne.symm, card_compl, card_circles, deformedComul, comul,
      TensorProduct.smul_tmul', h2]
  abel

/-- The cup goes to `ι`. -/
theorem map_cup :
    (1 : DualNumber R) =
      ∑ S' : Finset (Smoothing.circles 1).Loop,
        deformedEntry c (elementary 1 0) ∅ S' • vec R S' (circ 0) := by
  rw [sum_one, entry_elementary c (by omega) _ ∅ rfl, entry_elementary c (by omega) _ _ rfl]
  simp [vec, card_compl, card_circles]

/-- The cap goes to `ε`: `1` to `-c` and `X` to `1`. -/
theorem map_cap (S : Finset (Smoothing.circles 1).Loop) :
    deformedEntry c (elementary 0 1) S ∅ = deformedCounit R c (vec R S (circ 0)) := by
  rw [entry_elementary c (by omega) S ∅ rfl]
  rcases states_one S with rfl | rfl <;>
    simp [vec, card_circles, deformedCounit, counit]

/-- The exchange of two circles goes to the transposition, the cylinder to the identity. -/
theorem map_swap (S S' : Finset (Smoothing.circles 2).Loop)
    (T T' : Finset (Smoothing.circles 1).Loop) :
    deformedEntry c (ofIso (O₁ := Smoothing.circles 2) (O₁' := Smoothing.circles 2)
        ⟨fun _ => rfl, (Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2)⟩) S S' =
        (if S = S'.map (Equiv.swap (circ (0 : Fin 2)) (circ 1)).toEmbedding then 1 else 0) ∧
      deformedEntry c (Cobordism.id (Smoothing.circles 1)) T T' = if T = T' then 1 else 0 := by
  refine ⟨?_, deformedEntry_id c _ T T'⟩
  rw [ofIso, deformedEntry_transport, deformedEntry_id]
  congr 1
  revert S S'
  decide +kernel

end Circles

/-- Disjoint union goes to the tensor product of the value of `F` and the value of `F_M`. -/
theorem map_disjointUnion {A A' : Smoothing 0} {B B' : Smoothing 2}
    (P : BarNatan.Cobordism A A') (D : BarNatan.Cobordism B B') (f : Finset A.Loop → GroundRing)
    (v : Finset B.Loop → M.carrier) (S' : Finset (A'.union B').Loop) :
    M.surfaceMap (P.disjointUnion D)
        (fun S => f (Finset.toLeft S) • v (Finset.toRight S)) S' =
      (∑ L, deformedEntry GroundRing.c P L (Finset.toLeft S') * f L) •
        M.surfaceMap D v (Finset.toRight S') := by
  let e : Finset A.Loop × Finset B.Loop ≃ Finset (A.union B).Loop :=
    Finset.sumEquiv.symm.toEquiv
  rw [surfaceMap_apply, surfaceMap_apply, sum_smul]
  simp only [smul_sum]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine sum_congr rfl fun L _ => sum_congr rfl fun T _ => ?_
  have hl : Finset.toLeft (e (L, T)) = L := congrArg Prod.fst (e.symm_apply_apply (L, T))
  have hr : Finset.toRight (e (L, T)) = T := congrArg Prod.snd (e.symm_apply_apply (L, T))
  rw [intervalEntry_disjointUnion, hl, hr, smul_assoc, mul_smul, smul_comm (intervalEntry _ _ _ _)]

/-- **The values on building blocks and functoriality determine the functor**: matrices with the
values of `T1`, `T2` and the strip, that send disjoint unions to products and renamings to
renamings, and compose, are those of `F_M`. -/
theorem map_unique
    (G : ∀ {O O' : Smoothing 2}, BarNatan.Cobordism O O' → Finset O.Loop → Finset O'.Loop →
      DualNumber GroundRing)
    (hI : ∀ S S', G (Cobordism.id interval) S S' = 1)
    (h1 : ∀ S S', G saddleSplit S S' = intervalEntry GroundRing.c saddleSplit S S')
    (h2 : ∀ S S', G saddleMerge S S' = intervalEntry GroundRing.c saddleMerge S S')
    (hU : ∀ {A A' : Smoothing 0} {B B' : Smoothing 2} (P : BarNatan.Cobordism A A'),
      IsCirclePiece P → ∀ (D : BarNatan.Cobordism B B') S S',
        G (P.disjointUnion D) S S' =
          deformedEntry GroundRing.c P (Finset.toLeft S) (Finset.toLeft S') •
            G D (Finset.toRight S) (Finset.toRight S'))
    (hR : ∀ {O O' Q Q' : Smoothing 2} (C : BarNatan.Cobordism O O') (a : O.Iso Q) (b : O'.Iso Q')
      S S', G (C.transport a b) S S' =
        G C (S.map a.loop.symm.toEmbedding) (S'.map b.loop.symm.toEmbedding))
    (hC : ∀ {O O' O'' : Smoothing 2} (C : BarNatan.Cobordism O O')
      (C' : BarNatan.Cobordism O' O'') S S'', G (C.comp C') S S'' = ∑ T, G C S T * G C' T S'')
    {O O' : Smoothing 2} (C : BarNatan.Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) :
    G C S S' = intervalEntry GroundRing.c C S S' := by
  have hC0 := isGenerated C
  induction hC0 with
  | @block O O' B hB =>
    induction hB with
    | idInterval =>
      rw [hI, intervalEntry_id, if_pos (Finset.ext fun l => l.elim0)]
    | split => exact h1 S S'
    | merge => exact h2 S S'
    | @disjointUnion A A' O O' P B hP _ ih => rw [hU P hP, intervalEntry_disjointUnion, ih]
    | rename a b _ ih => rw [hR, intervalEntry_transport, ih]
  | comp _ _ ih ih' =>
    rw [hC, intervalEntry_comp]
    exact sum_congr rfl fun T _ => by rw [ih, ih']

section Functor

/-- The bare interval as an object of `M1`. -/
def bareInterval : IntervalCob := ⟨interval⟩

/-- One circle beside the interval as an object of `M1`. -/
def circleAndInterval : IntervalCob := ⟨circleInterval⟩

/-- `F_M(T1) = Δ_M`. -/
theorem intervalFunctor_map_saddleSplit (v : Finset interval.Loop → M.carrier) :
    pairTensor M (AllDegrees.homToLinearMap
        (M.intervalFunctor.map (IntervalCob.homMk saddleSplit : bareInterval ⟶ circleAndInterval))
          v) =
      deformedCoaction M.carrier GroundRing.c (v ∅) :=
  map_saddleSplit M v

/-- `F_M(T2) = m_M`. -/
theorem intervalFunctor_map_saddleMerge (v : Finset circleInterval.Loop → M.carrier) :
    (AllDegrees.homToLinearMap
        (M.intervalFunctor.map (IntervalCob.homMk saddleMerge : circleAndInterval ⟶ bareInterval))
          v : Finset interval.Loop → M.carrier) ∅ =
      actionMul M.carrier (pairTensor M v) :=
  map_saddleMerge M v

/-- A handle on the strip goes to multiplication by `2X`. -/
theorem intervalFunctor_map_handle (v : Finset interval.Loop → M.carrier) :
    (AllDegrees.homToLinearMap
        (M.intervalFunctor.map
          (IntervalCob.homMk (connected interval interval 1) : bareInterval ⟶ bareInterval))
          v : Finset interval.Loop → M.carrier) =
      ((2 : GroundRing) • (DualNumber.eps : DualNumber GroundRing)) • v :=
  (map_handle M v).1

/-- **No circles**: the bare interval goes to `M`, by evaluation at the empty state, linearly
over `A` and preserving every degree. -/
theorem intervalFunctor_obj_bareInterval :
    ∃ e : (M.intervalFunctor.obj bareInterval).1.carrier ≃ₗ[DualNumber GroundRing] M.carrier,
      ∀ (j : ℤ) x, x ∈ (M.intervalFunctor.obj bareInterval).1.grading j ↔ e x ∈ M.grading j := by
  let u : Unique (Finset interval.Loop) := ⟨⟨∅⟩, fun _ => Finset.ext fun l => l.elim0⟩
  refine ⟨(LinearEquiv.funUnique (Finset interval.Loop) (DualNumber GroundRing) M.carrier :
    (Finset interval.Loop → M.carrier) ≃ₗ[DualNumber GroundRing] M.carrier), fun j x => ?_⟩
  have hd : j - interval.loopDegree ∅ = j := by
    rw [show interval.loopDegree ∅ = 0 by decide, sub_zero]
  refine ⟨fun h => ?_, fun h S _ => ?_⟩
  · exact hd ▸ h (∅ : Finset interval.Loop) (Set.mem_univ _)
  · obtain rfl : S = (∅ : Finset interval.Loop) := Finset.ext fun l => l.elim0
    show (x : Finset interval.Loop → M.carrier) ∅ ∈ M.grading (j - interval.loopDegree ∅)
    rw [congrArg M.grading hd]
    exact h

/-- The zero module goes to zero modules. -/
theorem intervalFunctor_obj_subsingleton [Subsingleton M.carrier] (α : IntervalCob) :
    Subsingleton (M.intervalFunctor.obj α).1.carrier :=
  inferInstanceAs (Subsingleton (Finset α.smoothing.Loop → M.carrier))

/-- The vector of `A^{⊗ n} ⊗ A = A^{⊗ (n + 1)}` on the closure: the marked circle carries `1` on
the constant parts of the values and `X` on their `X`-parts. -/
def closeVec {O : Smoothing 2} (v : Finset O.Loop → DualNumber GroundRing)
    (T : Finset O.closeInterval.Loop) : GroundRing :=
  if O.markedLoop ∈ T then (v (univ.filter fun l => O.otherLoop l ∈ T)).snd
  else (v (univ.filter fun l => O.otherLoop l ∈ T)).fst

theorem closeVec_plainState {O : Smoothing 2} (v : Finset O.Loop → DualNumber GroundRing)
    (S : Finset O.Loop) : closeVec v (Smoothing.plainState S) = (v S).fst := by
  have h : (univ.filter fun l => O.otherLoop l ∈ Smoothing.plainState S) = S := by
    ext l
    simp [Smoothing.plainState]
  rw [closeVec, h, if_neg (show O.markedLoop ∉ Smoothing.plainState S from
    Smoothing.markedLoop_notMem S)]

theorem closeVec_markedState {O : Smoothing 2} (v : Finset O.Loop → DualNumber GroundRing)
    (S : Finset O.Loop) : closeVec v (Smoothing.markedState S) = (v S).snd := by
  have hne : ∀ l, O.otherLoop l ≠ O.markedLoop := fun l => Option.some_ne_none l
  have h : (univ.filter fun l => O.otherLoop l ∈ Smoothing.markedState S) = S := by
    ext l
    simp [Smoothing.markedState, hne]
  rw [closeVec, h, if_pos (show O.markedLoop ∈ Smoothing.markedState S from mem_insert_self _ _)]

/-- **`M = A` is the closure**: `F_A` of a surface is the value of `F` on the surface closed up
along the interval. -/
theorem intervalFunctor_frobenius_map_closeInterval {α β : IntervalCob} (f : α ⟶ β)
    (v : Finset α.smoothing.Loop → DualNumber GroundRing)
    (S' : Finset β.smoothing.Loop) :
    let w : Finset β.smoothing.Loop → DualNumber GroundRing := AllDegrees.homToLinearMap
      ((TangleOneOneSanity.frobeniusAModule).intervalFunctor.map f) v
    closeVec w (Smoothing.plainState S') =
        ∑ T, deformedEntry GroundRing.c (IntervalCob.surface f).closeInterval T
          (Smoothing.plainState S') * closeVec v T ∧
      closeVec w (Smoothing.markedState S') =
        ∑ T, deformedEntry GroundRing.c (IntervalCob.surface f).closeInterval T
          (Smoothing.markedState S') * closeVec v T := by
  intro w
  have hw : w S' = ∑ S, intervalEntry GroundRing.c (IntervalCob.surface f) S S' * v S :=
    surfaceMap_apply TangleOneOneSanity.frobeniusAModule (IntervalCob.surface f) v S'
  constructor
  · rw [closeVec_plainState, sum_closeInterval_states, hw, TrivSqZeroExt.fst_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [closeVec_plainState, closeVec_markedState, deformedEntry_marked_plain,
      TrivSqZeroExt.fst_mul, fst_intervalEntry, zero_mul, add_zero]
  · rw [closeVec_markedState, sum_closeInterval_states, hw, TrivSqZeroExt.snd_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [closeVec_plainState, closeVec_markedState, deformedEntry_marked_marked,
      DualNumber.snd_mul, fst_intervalEntry, snd_intervalEntry, add_comm]

/-- **The objects** `A^{⊗ n} ⊗ M`: the pure tensor of `1` and `X` on the circles and of `m` is
the state with the value `m`, `A` acts on the factor `M`, and the degree is the sum of those of
the factors, `1` for `1` and `-1` for `X`. -/
theorem intervalFunctor_obj_tensor (α : IntervalCob) :
    ∃ e : ((⨂[GroundRing] _ : α.smoothing.Loop, DualNumber GroundRing) ⊗[GroundRing] M.carrier)
        ≃ₗ[GroundRing] (M.intervalFunctor.obj α).1.carrier,
      ∀ (S : Finset α.smoothing.Loop) (a : DualNumber GroundRing) (m : M.carrier),
        e ((⨂ₜ[GroundRing] i, vec GroundRing S i) ⊗ₜ (a • m)) =
            a • e ((⨂ₜ[GroundRing] i, vec GroundRing S i) ⊗ₜ m) ∧
          ∀ j : ℤ, m ∈ M.grading j →
            e ((⨂ₜ[GroundRing] i, vec GroundRing S i) ⊗ₜ m) ∈
              (M.intervalFunctor.obj α).1.grading
                ((∑ i : α.smoothing.Loop, if i ∈ S then -1 else 1) + j) := by
  refine ⟨tensorEquiv M α.smoothing, fun S a m => ⟨tensorEquiv_smul M α.smoothing a S m,
    fun j hm => ?_⟩⟩
  have h := grading_add M α.smoothing S hm
  rw [← tensorEquiv_tmul] at h
  exact h

/-- **Monoidality**: the disjoint union of a surface between circles and a surface of `M1` goes
to the tensor product of the value of `F` and the value of `F_M`. -/
theorem intervalFunctor_map_disjointUnion {A A' : Smoothing 0} {B B' : Smoothing 2}
    (P : BarNatan.Cobordism A A') (D : BarNatan.Cobordism B B') (f : Finset A.Loop → GroundRing)
    (v : Finset B.Loop → M.carrier) (S' : Finset (A'.union B').Loop) :
    (AllDegrees.homToLinearMap (M.intervalFunctor.map
        (IntervalCob.homMk (P.disjointUnion D) : IntervalObject.mk (A.union B) ⟶ ⟨A'.union B'⟩))
        (fun S => f (Finset.toLeft S) • v (Finset.toRight S)) :
          Finset (A'.union B').Loop → M.carrier) S' =
      (∑ L, deformedEntry GroundRing.c P L (Finset.toLeft S') * f L) •
        (AllDegrees.homToLinearMap (M.intervalFunctor.map
          (IntervalCob.homMk D : IntervalObject.mk B ⟶ ⟨B'⟩)) v : Finset B'.Loop → M.carrier)
            (Finset.toRight S') :=
  map_disjointUnion M P D f v S'

/-- A circle surface beside the strip, on the state `S` of its circles with the value `m`. -/
noncomputable def besideStrip {A A' : Smoothing 0} (P : BarNatan.Cobordism A A') (S : Finset A.Loop)
    (m : M.carrier) (T : Finset A'.Loop) : M.carrier :=
  (AllDegrees.homToLinearMap (M.intervalFunctor.map
      (IntervalCob.homMk (P.disjointUnion (Cobordism.id interval)) :
        IntervalObject.mk (A.union interval) ⟶ ⟨A'.union interval⟩))
      (fun U => (if Finset.toLeft U = S then (1 : GroundRing) else 0) • m) :
        Finset (A'.union interval).Loop → M.carrier) (T.disjSum ∅)

theorem besideStrip_eq {A A' : Smoothing 0} (P : BarNatan.Cobordism A A') (S : Finset A.Loop)
    (m : M.carrier) (T : Finset A'.Loop) :
    besideStrip M P S m T = deformedEntry GroundRing.c P S T • m := by
  rw [besideStrip]
  refine (intervalFunctor_map_disjointUnion M P (Cobordism.id interval)
    (fun L => if L = S then 1 else 0) (fun _ => m) (T.disjSum ∅)).trans ?_
  congr 1
  · rw [Finset.toLeft_disjSum]
    simp
  · exact congrFun (map_handle M fun _ => m).2 _

/-- **The circle surfaces beside the strip** go to `m ⊗ id`, `Δ ⊗ id`, `ι ⊗ id` and `ε ⊗ id`. -/
theorem intervalFunctor_map_circlePieces (m : M.carrier)
    (S : Finset (Smoothing.circles 1).Loop) (S₂ : Finset (Smoothing.circles 2).Loop) :
    (∑ T, vec GroundRing T (circ (0 : Fin 1)) ⊗ₜ[GroundRing]
        besideStrip M (elementary 1 2) S₂ m T =
      (vec GroundRing S₂ (circ 0) * vec GroundRing S₂ (circ 1)) ⊗ₜ m) ∧
    (∑ T, (vec GroundRing T (circ (0 : Fin 2)) ⊗ₜ[GroundRing] vec GroundRing T (circ 1)) ⊗ₜ[GroundRing]
        besideStrip M (elementary 2 1) S m T =
      deformedComul GroundRing GroundRing.c (vec GroundRing S (circ 0)) ⊗ₜ m) ∧
    (∑ T, vec GroundRing T (circ (0 : Fin 1)) ⊗ₜ[GroundRing]
        besideStrip M (elementary 1 0) ∅ m T = (1 : DualNumber GroundRing) ⊗ₜ m) ∧
    besideStrip M (elementary 0 1) S m ∅ =
      deformedCounit GroundRing GroundRing.c (vec GroundRing S (circ 0)) • m := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_merge GroundRing.c S₂, TensorProduct.sum_tmul]
    exact sum_congr rfl fun T _ => by rw [besideStrip_eq, TensorProduct.smul_tmul]
  · rw [map_split GroundRing.c S, TensorProduct.sum_tmul]
    exact sum_congr rfl fun T _ => by rw [besideStrip_eq, TensorProduct.smul_tmul]
  · rw [map_cup GroundRing.c, TensorProduct.sum_tmul]
    exact sum_congr rfl fun T _ => by rw [besideStrip_eq, TensorProduct.smul_tmul]
  · rw [besideStrip_eq, map_cap GroundRing.c S]

end Functor

end Khovanov.ModuleFunctorSanity
