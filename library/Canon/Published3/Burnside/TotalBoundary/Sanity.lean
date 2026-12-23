/-
Tests for the boundary of the total complex of a Burnside functor.
-/
import Canon.Lemmas.Burnside.CubeCochain
import Canon.Lemmas.Khovanov.SignAssignments
import Canon.Lemmas.Links3.Burnside.TotalBoundary
import Canon.Published3.Burnside.TotalBoundary

/-!
# Tests for the boundary of the total complex

* The linearisation counts elements: its coefficients are numbers of elements, it is a functor, it
  is dual to the pull-back of functions, and between points it multiplies by the number of elements.
* Sign assignments are those with anticommuting squares, and exist; the constant signs on the square
  are none.
* There are no chains below the degree `k`, and the boundary squares to zero for a sign assignment.
* For the functor on the cube of dimension one given by a correspondence the boundary is, up to
  sign, its linearisation.
* The boundary is dual to the differential of the cochains of the functor.
-/

namespace Published3.BurnsideFunctor.Sanity

universe u

open CategoryTheory Burnside

section Linearization

variable {X Y Z : FiniteSet.{u}}

/-- The coefficient of `y` in the image of `x` is the number of elements of the correspondence from
`x` to `y`. -/
theorem linearization_coefficient (A : Correspondence X Y) (x : X.carrier) (y : Y.carrier) :
    linearization A (Finsupp.single x 1) y =
      Nat.card {a : A.carrier // A.source a = x ∧ A.target a = y} := by
  classical
  have := A.finite
  have := Fintype.ofFinite A.carrier
  rw [linearization_single, Finsupp.finsetSum_apply, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : A.source a = x <;> by_cases h2 : A.target a = y <;> simp [h1, h2]

/-- The identity correspondence gives the identity. -/
theorem linearization_id (x : X.carrier) :
    linearization (Correspondence.id X) (Finsupp.single x 1) = Finsupp.single x 1 := by
  rw [linearization, Finsupp.linearCombination_single, one_smul]
  exact finsum_mem_singleton

/-- A composite gives the composite. -/
theorem linearization_composite (B : Correspondence Y Z) (A : Correspondence X Y)
    (x : X.carrier →₀ ℤ) :
    linearization (B.comp A) x = linearization B (linearization A x) :=
  LinearMap.congr_fun (linearization_comp B A) x

/-- The linearisation is dual to the pull-back of functions along the correspondence. -/
theorem linearCombination_linearization (A : Correspondence X Y) (φ : Y.carrier → ℤ)
    (c : X.carrier →₀ ℤ) :
    Finsupp.linearCombination ℤ φ (linearization A c) =
      Finsupp.linearCombination ℤ (A.pullback ℤ ℤ φ) c := by
  classical
  have := A.finite
  have := Fintype.ofFinite A.carrier
  refine LinearMap.congr_fun (f := Finsupp.linearCombination ℤ φ ∘ₗ linearization A)
    (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_) c
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [linearization_single, map_sum, Finsupp.linearCombination_single, one_smul,
    Correspondence.pullback_apply_eq_sum_ite]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : A.source a = x <;> simp [h]

end Linearization

section Signs

variable {n : ℕ}

/-- Sign assignments are the choices of signs on the edges for which every square anticommutes. -/
theorem isCubeSignAssignment_iff (s : (Fin n → Bool) → (Fin n → Bool) → ZMod 2) :
    IsCubeSignAssignment s ↔
      Khovanov.IsSignAssignment fun J x => (-1) ^ (s (Function.update J x true) J).val := by
  have hne : ∀ (w : Fin n → Bool) (i j : Fin n), i ≠ j → w i = false →
      Function.update w i true ≠ Function.update w j true := fun w i j hij hi he => by
    have := congrFun he i
    rw [Function.update_self, Function.update_of_ne hij, hi] at this
    exact absurd this (by simp)
  have hdec : ∀ a b c d : ZMod 2, (a + b + (c + d) = 1 ↔
      (-1 : ℤˣ) ^ b.val * (-1 : ℤˣ) ^ a.val = -((-1 : ℤˣ) ^ d.val * (-1 : ℤˣ) ^ c.val)) := by
    decide
  constructor
  · intro hs w i j hij hi hj
    have h1 := hs (Function.update (Function.update w i true) j true) w
      ((lt_update_true hi).trans (lt_update_true (by rw [Function.update_of_ne hij.symm, hj])))
      (by
        rw [weight_update_true (by rw [Function.update_of_ne hij.symm, hj]),
          weight_update_true hi])
    rw [Ioo_update_update hij hi hj, finsum_mem_pair (hne w i j hij hi)] at h1
    rw [hdec] at h1
    beta_reduce
    rw [Function.update_comm hij.symm true true w]
    exact h1
  · intro hs u w h hw
    obtain ⟨i, j, hij, hi, hj, rfl⟩ := exists_eq_update_update h.le hw
    rw [Ioo_update_update hij hi hj, finsum_mem_pair (hne w i j hij hi), hdec]
    have h1 := hs w i j hij hi hj
    beta_reduce at h1
    rwa [Function.update_comm hij.symm true true w] at h1

/-- Every cube has a sign assignment. -/
theorem exists_isCubeSignAssignment (n : ℕ) :
    ∃ s : (Fin n → Bool) → (Fin n → Bool) → ZMod 2, IsCubeSignAssignment s := by
  obtain ⟨σ, hσ⟩ := Khovanov.exists_isSignAssignment (X := Fin n)
  classical
  refine ⟨fun u v => ∑ i, if v i = false ∧ u i = true ∧ σ v i = -1 then 1 else 0, ?_⟩
  rw [isCubeSignAssignment_iff]
  refine fun w i j hij hi hj => ?_
  have key : ∀ (v : Fin n → Bool) (i : Fin n), v i = false →
      (-1 : ℤˣ) ^ (∑ l, if v l = false ∧ Function.update v i true l = true ∧ σ v l = -1 then
        (1 : ZMod 2) else 0).val = σ v i := by
    intro v i hv
    rw [Finset.sum_eq_single i]
    · rcases Int.units_eq_one_or (σ v i) with h | h
      · simp [h]
      · rw [if_pos ⟨hv, Function.update_self i true v, h⟩, h]
        rfl
    · intro l _ hl
      refine if_neg fun h => ?_
      rw [Function.update_of_ne hl, h.1] at h
      exact absurd h.2.1 (by simp)
    · exact fun h => absurd (Finset.mem_univ i) h
  beta_reduce
  rw [key w i hi, key w j hj, key _ j (by rw [Function.update_of_ne hij.symm, hj]),
    key _ i (by rw [Function.update_of_ne hij, hi])]
  exact hσ w i j hij hi hj

/-- The constant signs are no sign assignment of the square. -/
theorem not_isCubeSignAssignment_zero :
    ¬ IsCubeSignAssignment fun _ _ : Fin 2 → Bool => 0 := by
  rw [isCubeSignAssignment_iff]
  intro h
  exact absurd (h (fun _ => false) 0 1 (by decide) rfl rfl) (by decide)

end Signs

section Boundary

/-- There are no chains of a degree below `k`. -/
theorem subsingleton_chain_of_lt {n : ℕ}
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}) {k m : ℕ}
    (h : m < k) : Subsingleton (Chain F k m) :=
  ⟨fun _ _ => funext fun v => absurd v.2 (by omega)⟩

/-- For a sign assignment the square of the boundary is zero. -/
theorem boundary_boundary_eq_zero {n : ℕ}
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u})
    {s : (Fin n → Bool) → (Fin n → Bool) → ZMod 2} (hs : IsCubeSignAssignment s) (k m : ℕ)
    (c : Chain F k (m + 2)) : boundary F s k m (boundary F s k (m + 1) c) = 0 :=
  boundary_boundary F k m hs c

/-- For the functor on the cube of dimension one given by a correspondence, the boundary from the
degree `k + 1` to the degree `k` is the linearisation of the correspondence up to the sign of the
edge. -/
theorem boundary_cubeArrowFunctor {X Y : FiniteSet.{u}} (A : X ⟶ Y)
    (s : (Fin 1 → Bool) → (Fin 1 → Bool) → ZMod 2) (k : ℕ)
    (c : Chain (cubeArrowFunctor A) k (k + 1)) :
    boundary (cubeArrowFunctor A) s k k c ⟨⟨fun _ => false⟩, Nat.zero_add k⟩ =
      (-1 : ℤ) ^ (s (fun _ => true) fun _ => false).val •
        linearization A (c ⟨⟨fun _ => true⟩, Nat.add_comm 1 k⟩) :=
  boundary_arrow A s k c

open scoped Classical in
/-- The boundary is dual to the differential of the cochains of the functor: a cochain `g` takes on
the boundary of the element `x` over the vertex `u` the value of its differential at `x`. -/
theorem sum_boundary_single {n : ℕ}
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u})
    (s : (Fin n → Bool) → (Fin n → Bool) → ZMod 2) (m : ℕ) (g : CubeCochain.Cochain F ℤ m)
    (u : {v : Cube n // v.weight = m + 1}) (x : (F.obj ⟨u.1⟩).carrier) :
    ∑ᶠ v : {v : Cube n // v.weight = m}, Finsupp.linearCombination ℤ (g v)
        (boundary F s 0 m (Pi.single u (Finsupp.single x 1)) v) =
      CubeCochain.differential F ℤ ℤ
        (fun J i => (-1) ^ (s (Function.update J i true) J).val) m g u x := by
  have h1 : ∀ v : {v : Cube n // v.weight = m},
      boundary F s 0 m (Pi.single u (Finsupp.single x 1)) v =
        if h : v.1.vertex ≤ u.1.vertex then
          (-1 : ℤ) ^ (s u.1.vertex v.1.vertex).val •
            linearization (F.map (⟨⟨⟨h⟩⟩⟩ : (⟨u.1⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨v.1⟩))
              (Finsupp.single x 1)
        else 0 := by
    intro v
    rw [boundary_apply, Fintype.sum_eq_single u.1.vertex]
    · by_cases h : v.1.vertex ≤ u.1.vertex
      · rw [dif_pos ⟨h, u.2⟩, dif_pos h]
        congr 2
        exact Pi.single_eq_same (M := fun v : {v : Cube n // v.weight + 0 = m + 1} =>
          ((F.obj ⟨v.1⟩).carrier →₀ ℤ)) u (Finsupp.single x 1)
      · rw [dif_neg fun h' => h h'.1, dif_neg h]
    · intro w hw
      by_cases h : v.1.vertex ≤ w ∧ (Cube.mk w).weight + 0 = m + 1
      · rw [dif_pos h]
        have h2 : (Pi.single u (Finsupp.single x 1) : Chain F 0 (m + 1)) ⟨⟨w⟩, h.2⟩ = 0 :=
          Pi.single_eq_of_ne (fun he => hw (congrArg (fun v => v.1.vertex) he)) _
        rw [h2, map_zero, smul_zero]
      · exact dif_neg h
  let e : {i : Fin n // u.1.vertex i = true} → {v : Cube n // v.weight = m} := fun i =>
    ⟨⟨Function.update u.1.vertex i.1 false⟩, CubeCochain.weight_update_false u.2 i.2⟩
  have he : Function.Injective e := fun i j hij => by
    by_contra hne
    have h2 := congrFun (congrArg (fun v => v.1.vertex) hij) i.1
    change Function.update u.1.vertex i.1 false i.1 = Function.update u.1.vertex j.1 false i.1 at h2
    rw [Function.update_self, Function.update_of_ne fun h => hne (Subtype.ext h), i.2] at h2
    exact absurd h2 (by simp)
  have hr : ∀ v : {v : Cube n // v.weight = m}, v.1.vertex ≤ u.1.vertex → v ∈ Set.range e := by
    intro v hv
    have hex : ∃ i, v.1.vertex i = false ∧ u.1.vertex i = true := by
      by_contra hcon
      have h3 : v.1 = u.1 := congrArg Cube.mk (funext fun i => by
        have h4 := hv i
        have h5 : ¬(v.1.vertex i = false ∧ u.1.vertex i = true) := fun h => hcon ⟨i, h⟩
        revert h4 h5
        cases v.1.vertex i <;> cases u.1.vertex i <;> simp)
      have h4 := u.2
      rw [← h3, v.2] at h4
      omega
    obtain ⟨i, hi, hi'⟩ := hex
    refine ⟨⟨i, hi'⟩, ?_⟩
    by_contra hne
    have hle : v.1.vertex ≤ Function.update u.1.vertex i false := fun l => by
      by_cases hl : l = i
      · rw [hl, hi]
        exact Bool.false_le _
      · rw [Function.update_of_ne hl]
        exact hv l
    have h3 := weight_lt_weight (lt_of_le_of_ne hle fun h => hne (Subtype.ext
      (congrArg Cube.mk h.symm)))
    rw [CubeCochain.weight_update_false u.2 hi'] at h3
    exact absurd v.2 h3.ne
  have h2 : ∀ v : {v : Cube n // v.weight = m}, Finsupp.linearCombination ℤ (g v)
      (boundary F s 0 m (Pi.single u (Finsupp.single x 1)) v) ≠ 0 → v ∈ Set.range e := by
    intro v hv
    refine hr v ?_
    by_contra h
    rw [h1, dif_neg h, map_zero] at hv
    exact hv rfl
  rw [← finsum_mem_univ, ← finsum_mem_inter_support_eq' _ (Set.range e) Set.univ
    fun v hv => iff_of_true (h2 v hv) (Set.mem_univ v), finsum_mem_range he,
    CubeCochain.differential_apply, finsum_eq_sum_of_fintype, Finset.sum_apply]
  have h3 : ∀ i : Fin n, (if h : u.1.vertex i = true then
      ((-1 : ℤ) ^ (s (Function.update (Function.update u.1.vertex i false) i true)
        (Function.update u.1.vertex i false)).val) •
        (F.map (CubeCochain.edge u.1 i)).pullback ℤ ℤ (g ⟨⟨Function.update u.1.vertex i false⟩,
          CubeCochain.weight_update_false u.2 h⟩) else 0) x =
      if h : u.1.vertex i = true then Finsupp.linearCombination ℤ (g (e ⟨i, h⟩))
        (boundary F s 0 m (Pi.single u (Finsupp.single x 1)) (e ⟨i, h⟩)) else 0 := by
    intro i
    by_cases h : u.1.vertex i = true
    · have hle : (e ⟨i, h⟩).1.vertex ≤ u.1.vertex := fun l => by
        change Function.update u.1.vertex i false l ≤ _
        by_cases hl : l = i
        · rw [hl, Function.update_self]
          exact Bool.false_le _
        · rw [Function.update_of_ne hl]
      rw [dif_pos h, dif_pos h, h1, dif_pos hle, map_zsmul, linearCombination_linearization,
        Finsupp.linearCombination_single, one_smul, Function.update_idem,
        Function.update_eq_self_iff.2 h.symm]
      rfl
    · rw [dif_neg h, dif_neg h]
      rfl
  rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.sum_filter_of_ne
    (p := fun i => u.1.vertex i = true) fun i _ hi => by
      by_contra h
      exact hi (dif_neg h), Finset.sum_subtype (p := fun i => u.1.vertex i = true) _
    (fun i => by simp)]
  exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]

end Boundary

end Published3.BurnsideFunctor.Sanity
