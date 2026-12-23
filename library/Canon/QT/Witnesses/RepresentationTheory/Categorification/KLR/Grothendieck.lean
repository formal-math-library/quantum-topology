import Canon.RepresentationTheory.Categorification.KLR.Grothendieck
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open QuiverHecke TensorProduct

namespace QT.Witnesses.RepresentationTheory.Categorification.KLR.Grothendieck

variable {k : Type*} [CommRing k] (Q : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) k))

/-- The only labelling of `n` strands by the one vertex. -/
def lab (n : ℕ) : Fin n → Fin 1 := fun _ => 0

theorem map_evalMul {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] (φ : A →ₐ[k] B)
    {m : ℕ} (f : MvPolynomial (Fin m) k) (y : Fin m → A) (e : A) :
    φ (evalMul f y e) = evalMul f (fun j => φ (y j)) (φ e) := by
  simp [evalMul, map_list_prod, List.map_ofFn, Function.comp_def]

theorem map_braidRHS {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] (φ : A →ₐ[k] B)
    (f : MvPolynomial (Fin 2) k) (x₀ x₁ x₂ e : A) :
    φ (braidRHS f x₀ x₁ x₂ e) = braidRHS f (φ x₀) (φ x₁) (φ x₂) (φ e) := by
  simp [braidRHS]

/-- The relation presenting `Hull Q n ∅`. -/
abbrev hullRel (n : ℕ) : FreeAlgebra k (Gen (Fin 1) n) → FreeAlgebra k (Gen (Fin 1) n) → Prop :=
  fun a b => Rel Q a b ∨ a ∈ (∅ : Set (FreeAlgebra k (Gen (Fin 1) n))) ∧ b = 0

theorem hull_rel {n : ℕ} {x y : FreeAlgebra k (Gen (Fin 1) n)} (h : Rel Q x y) :
    RingQuot.mkAlgHom k (hullRel Q n) x = RingQuot.mkAlgHom k (hullRel Q n) y :=
  RingQuot.mkAlgHom_rel k (Or.inl h)

section shift

variable {m n : ℕ} (s : ℕ) (hs : s + m ≤ n)

/-- The index map `a ↦ s + a`. -/
def ix (a : Fin m) : Fin n := ⟨s + a, by have := a.isLt; omega⟩

/-- The crossing index map `c ↦ s + c`. -/
def cx (c : Fin (m - 1)) : Fin (n - 1) := ⟨s + c, by have := c.isLt; omega⟩

theorem ix_lft (c : Fin (m - 1)) : ix s hs (lft c) = lft (cx s hs c) := rfl

theorem ix_rgt (c : Fin (m - 1)) : ix s hs (rgt c) = rgt (cx s hs c) :=
  Fin.ext (by simp only [ix, rgt, cx]; omega)

theorem ix_injective : Function.Injective (ix (m := m) s hs) := fun a b h =>
  Fin.ext (by simpa [ix] using congrArg Fin.val h)

theorem ix_sw (c : Fin (m - 1)) (a : Fin m) : ix s hs (sw c a) = sw (cx s hs c) (ix s hs a) := by
  rw [sw, sw, (ix_injective s hs).map_swap, ix_lft, ix_rgt]

theorem ix_eq_lft (c : Fin (m - 1)) (a : Fin m) : ix s hs a = lft (cx s hs c) ↔ a = lft c := by
  rw [← ix_lft, (ix_injective s hs).eq_iff]

theorem ix_eq_rgt (c : Fin (m - 1)) (a : Fin m) : ix s hs a = rgt (cx s hs c) ↔ a = rgt c := by
  rw [← ix_rgt, (ix_injective s hs).eq_iff]

/-- The generator `g` of `NH_m`, moved right by `s` strands into `NH_n`. -/
def shiftGen : Gen (Fin 1) m → Gen (Fin 1) n
  | .idem _ => .idem (lab n)
  | .dot a _ => .dot (ix s hs a) (lab n)
  | .cross c _ => .cross (cx s hs c) (lab n)

/-- `shiftGen` on the free algebras. -/
def shiftFree : FreeAlgebra k (Gen (Fin 1) m) →ₐ[k] FreeAlgebra k (Gen (Fin 1) n) :=
  FreeAlgebra.lift k fun g => FreeAlgebra.ι k (shiftGen s hs g)

theorem shiftFree_ι (g : Gen (Fin 1) m) :
    shiftFree (k := k) s hs (FreeAlgebra.ι k g) = FreeAlgebra.ι k (shiftGen s hs g) :=
  FreeAlgebra.lift_ι_apply _ _

@[simp] theorem lab_comp (f : Fin n → Fin n) : lab n ∘ f = lab n := rfl

@[simp] theorem lab_apply (a : Fin n) : lab n a = 0 := rfl

theorem vec2 {A B : Type*} (f : A → B) (a b : A) : (fun j => f (![a, b] j)) = ![f a, f b] := by
  funext j; fin_cases j <;> rfl

theorem shiftFree_rel {x y : FreeAlgebra k (Gen (Fin 1) m)} (h : Rel Q x y) :
    RingQuot.mkAlgHom k (hullRel Q n) (shiftFree s hs x) =
      RingQuot.mkAlgHom k (hullRel Q n) (shiftFree s hs y) := by
  cases h with
  | idem ν ν' =>
    obtain rfl : ν = lab m := Subsingleton.elim _ _
    obtain rfl : ν' = lab m := Subsingleton.elim _ _
    simpa [shiftFree_ι, shiftGen] using hull_rel Q (Rel.idem (lab n) (lab n))
  | dot a ν =>
    simpa [shiftFree_ι, shiftGen] using hull_rel Q (Rel.dot (ix s hs a) (lab n))
  | cross c ν =>
    simpa [shiftFree_ι, shiftGen] using hull_rel Q (Rel.cross (cx s hs c) (lab n))
  | dot_comm a b ν =>
    simpa [shiftFree_ι, shiftGen] using hull_rel Q (Rel.dot_comm (ix s hs a) (ix s hs b) (lab n))
  | quad c ν =>
    obtain rfl : ν = lab m := Subsingleton.elim _ _
    simpa [shiftFree_ι, shiftGen, map_evalMul, vec2, ix_lft, ix_rgt, lab_comp] using
      hull_rel Q (Rel.quad (cx s hs c) (lab n))
  | far c c' ν h =>
    simpa [shiftFree_ι, shiftGen] using hull_rel Q (Rel.far (cx s hs c) (cx s hs c') (lab n)
      (by simp only [cx]; omega))
  | braid c c' ν h =>
    obtain rfl : ν = lab m := Subsingleton.elim _ _
    simpa [shiftFree_ι, shiftGen, map_braidRHS, ix_lft, ix_rgt, lab_comp] using
      hull_rel Q (Rel.braid (cx s hs c) (cx s hs c') (lab n) (by simp only [cx]; omega))
  | mixed c a ν =>
    obtain rfl : ν = lab m := Subsingleton.elim _ _
    have := hull_rel Q (Rel.mixed (cx s hs c) (ix s hs a) (lab n))
    simp only [lab_apply, if_true] at this
    simp only [ix_eq_lft, ix_eq_rgt] at this
    rw [← ix_sw] at this
    convert this using 1
    · simp only [map_sub, map_mul, shiftFree_ι, shiftGen, lab_comp]
    · simp only [lab_apply, if_true]
      split_ifs <;> simp [shiftFree_ι, shiftGen]

/-- The unital shift `NH_m → NH_n`, `g ↦` the generator `g` on strands `s, …, s + m - 1`. -/
def shiftHom : Hull Q m ∅ →ₐ[k] Hull Q n ∅ :=
  RingQuot.liftAlgHom k ⟨(RingQuot.mkAlgHom k (hullRel Q n)).comp (shiftFree s hs), by
    rintro x y (h | ⟨h, -⟩)
    · exact shiftFree_rel Q s hs h
    · exact absurd h (Set.notMem_empty _)⟩

theorem shiftHom_gen (g : Gen (Fin 1) m) :
    shiftHom Q s hs (Hull.gen Q m ∅ g) = Hull.gen Q n ∅ (shiftGen s hs g) := by
  simp [shiftHom, Hull.gen, shiftFree_ι]

end shift

section incl

variable {n : ℕ}

/-- `1_{ν,ν'} = 1_{i⋯i}`, the one idempotent of `NH_n`. -/
abbrev unitIdem (n : ℕ) : Hull Q n ∅ := Hull.gen Q n ∅ (.idem (lab n))

theorem gen_eq_mk (g : Gen (Fin 1) n) :
    Hull.gen Q n ∅ g = RingQuot.mkAlgHom k (hullRel Q n) (FreeAlgebra.ι k g) := rfl

theorem unitIdem_mul_self : unitIdem Q n * unitIdem Q n = unitIdem Q n := by
  simpa [gen_eq_mk] using hull_rel Q (Rel.idem (lab n) (lab n))

theorem unitIdem_mul_gen (g : Gen (Fin 1) n) :
    unitIdem Q n * Hull.gen Q n ∅ g = Hull.gen Q n ∅ g ∧
      Hull.gen Q n ∅ g * unitIdem Q n = Hull.gen Q n ∅ g := by
  have he := unitIdem_mul_self Q (n := n)
  have hee : ∀ x, unitIdem Q n * (unitIdem Q n * x) = unitIdem Q n * x := fun x => by
    rw [← mul_assoc, he]
  cases g with
  | idem ν =>
    obtain rfl : ν = lab n := Subsingleton.elim _ _
    exact ⟨he, he⟩
  | dot a ν =>
    obtain rfl : ν = lab n := Subsingleton.elim _ _
    have h : Hull.gen Q n ∅ (.dot a (lab n)) =
        unitIdem Q n * Hull.gen Q n ∅ (.dot a (lab n)) * unitIdem Q n := by
      simpa [gen_eq_mk] using hull_rel Q (Rel.dot a (lab n))
    constructor <;> rw [h] <;> simp only [mul_assoc, he, hee]
  | cross c ν =>
    obtain rfl : ν = lab n := Subsingleton.elim _ _
    have h : Hull.gen Q n ∅ (.cross c (lab n)) =
        unitIdem Q n * Hull.gen Q n ∅ (.cross c (lab n)) * unitIdem Q n := by
      simpa [gen_eq_mk] using hull_rel Q (Rel.cross c (lab n))
    constructor <;> rw [h] <;> simp only [mul_assoc, he, hee]

theorem commute_of_gen {m : ℕ} {A : Type*} [Ring A] [Algebra k A] (F : Hull Q m ∅ →ₐ[k] A)
    (a : A) (h : ∀ g, Commute (F (Hull.gen Q m ∅ g)) a) (x : Hull Q m ∅) : Commute (F x) a := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k (hullRel Q m) x
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; exact Algebra.commute_algebraMap_left r a
  | grade1 g => exact h g
  | mul x y hx hy => rw [map_mul, map_mul]; exact hx.mul_left hy
  | add x y hx hy => rw [map_add, map_add]; exact hx.add_left hy

theorem unitIdem_comm (x : Hull Q n ∅) : Commute x (unitIdem Q n) :=
  commute_of_gen Q (AlgHom.id k _) _ (fun g => by
    change _ * _ = _ * _
    rw [AlgHom.id_apply, (unitIdem_mul_gen Q g).1, (unitIdem_mul_gen Q g).2]) x

theorem dot_cross_comm (c : Fin (n - 1)) (a : Fin n) (h1 : a ≠ lft c) (h2 : a ≠ rgt c) :
    Commute (Hull.gen Q n ∅ (.dot a (lab n))) (Hull.gen Q n ∅ (.cross c (lab n))) := by
  have := hull_rel Q (Rel.mixed c a (lab n))
  simp only [lab_apply, if_true, if_neg h1, if_neg h2, lab_comp, map_sub, map_mul,
    map_zero] at this
  rw [sw, Equiv.swap_apply_of_ne_of_ne h1 h2, sub_eq_zero] at this
  exact this.symm

theorem shift_comm {m m' : ℕ} (hF : 0 + m ≤ n) (hG : m + m' ≤ n) (x : Hull Q m ∅)
    (y : Hull Q m' ∅) : Commute (shiftHom Q 0 hF x) (shiftHom Q m hG y) := by
  refine commute_of_gen Q _ _ (fun g => ?_) x
  refine (commute_of_gen Q _ _ (fun g' => ?_) y).symm
  rw [shiftHom_gen, shiftHom_gen]
  cases g with
  | idem _ => exact unitIdem_comm Q _
  | dot a _ =>
    cases g' with
    | idem _ => exact (unitIdem_comm Q _).symm
    | dot b _ =>
      have := hull_rel Q (Rel.dot_comm (ix m hG b) (ix 0 hF a) (lab n))
      simp only [map_mul] at this
      exact this
    | cross c' _ =>
      refine (dot_cross_comm Q (cx m hG c') (ix 0 hF a) ?_ ?_).symm <;>
        simp only [ne_eq, Fin.ext_iff, ix, cx, lft, rgt] <;> omega
  | cross c _ =>
    cases g' with
    | idem _ => exact (unitIdem_comm Q _).symm
    | dot b _ =>
      refine dot_cross_comm Q (cx 0 hF c) (ix m hG b) ?_ ?_ <;>
        simp only [ne_eq, Fin.ext_iff, ix, cx, lft, rgt] <;> omega
    | cross c' _ =>
      have := hull_rel Q (Rel.far (cx m hG c') (cx 0 hF c) (lab n)
        (Or.inr (by simp only [cx]; omega)))
      simp only [map_mul, lab_comp] at this
      exact this

variable {m m' : ℕ} (hd : m + m' = n)

/-- `x ⊗ y ↦ 1_{ν,ν'} · F(x) G(y)`, `F`, `G` the shifts by `0` and `m` strands. -/
def inclHom : Hull Q m ∅ ⊗[k] Hull Q m' ∅ →ₙ+* Hull Q n ∅ where
  toFun z := unitIdem Q n *
    Algebra.TensorProduct.lift (shiftHom Q 0 (by omega)) (shiftHom Q m hd.le) (shift_comm Q _ _) z
  map_mul' z w := by
    rw [map_mul, ← mul_assoc (unitIdem Q n * _), mul_assoc (unitIdem Q n) _ (unitIdem Q n),
      (unitIdem_comm Q _).eq, ← mul_assoc (unitIdem Q n) (unitIdem Q n), unitIdem_mul_self,
      mul_assoc]
  map_zero' := by simp
  map_add' := by simp [mul_add]

theorem inclHom_apply (z : Hull Q m ∅ ⊗[k] Hull Q m' ∅) : inclHom Q hd z = unitIdem Q n *
    Algebra.TensorProduct.lift (shiftHom Q 0 (by omega)) (shiftHom Q m hd.le)
      (shift_comm Q _ _) z :=
  rfl

theorem inclHom_tmul (x : Hull Q m ∅) (y : Hull Q m' ∅) : inclHom Q hd (x ⊗ₜ y) =
    unitIdem Q n * (shiftHom Q 0 (by omega) x * shiftHom Q m hd.le y) := by
  rw [inclHom_apply, Algebra.TensorProduct.lift_tmul]

end incl

/-- `KLR.seq` at `|ν|` for one vertex: the single sequence `i⋯i`. -/
theorem seq_eq (ν : Fin 1 →₀ ℕ) : KLR.seq ν.degree ν = {lab ν.degree} := by
  ext i
  obtain rfl : i = lab _ := Subsingleton.elim _ _
  simp only [Set.mem_singleton_iff, iff_true]
  show Finset.univ.val.map (fun _ => (0 : Fin 1)) = Finsupp.toMultiset ν
  rw [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin, eq_comm,
    Multiset.eq_replicate]
  exact ⟨(Finsupp.card_toMultiset ν).trans rfl, fun b _ => Subsingleton.elim _ _⟩

theorem klrUnit_eq (ν : Fin 1 →₀ ℕ) : (⊥ : SimpleGraph (Fin 1)).klrUnit k ν =
    Hull.gen _ _ ∅ (.idem (lab ν.degree)) := by
  rw [SimpleGraph.klrUnit, seq_eq, finsum_mem_singleton]

/-- The parabolic inclusion `ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(μ)` for the quiver with one vertex
(`R(n·i) = NH_n`, the nil affine Hecke algebra), any `ν`, `ν'`, `μ = ν + ν'`. -/
def klrParabolicOneVertex (ν ν' μ : Fin 1 →₀ ℕ) (h : ν + ν' = μ) :
    (⊥ : SimpleGraph (Fin 1)).KlrParabolicInclusion k ν ν' μ h :=
  have hd : ν.degree + ν'.degree = μ.degree := by rw [← h, map_add]
  { toHom := inclHom _ hd
    map_smul := fun c x => by
      rw [inclHom_apply, inclHom_apply, map_smul, mul_smul_comm]
    map_unit_left := fun y => by
      rw [inclHom_tmul, inclHom_tmul, map_one, klrUnit_eq, shiftHom_gen, one_mul]
      change _ = unitIdem (k := k) _ _ * (unitIdem (k := k) _ _ * _)
      rw [← mul_assoc, unitIdem_mul_self]
    map_unit_right := fun x => by
      rw [inclHom_tmul, inclHom_tmul, map_one, klrUnit_eq, shiftHom_gen, mul_one]
      change _ = unitIdem (k := k) _ _ * (_ * unitIdem (k := k) _ _)
      rw [(unitIdem_comm _ _).eq, ← mul_assoc, unitIdem_mul_self]
    map_sideLeft := fun g j _ _ => by
      rw [inclHom_tmul, shiftHom_gen, shiftHom_gen]
      change unitIdem (k := k) _ _ * (_ * unitIdem (k := k) _ _) = _
      rw [(unitIdem_mul_gen _ _).2, (unitIdem_mul_gen _ _).1]
      congr 1
      cases g with
      | idem i => exact congrArg Gen.idem (Subsingleton.elim _ _)
      | dot a i => exact congrArg₂ Gen.dot (Fin.ext (by simp [ix])) (Subsingleton.elim _ _)
      | cross c i => exact congrArg₂ Gen.cross (Fin.ext (by simp [cx])) (Subsingleton.elim _ _)
    map_sideRight := fun i g _ _ => by
      rw [inclHom_tmul, shiftHom_gen, shiftHom_gen]
      change unitIdem (k := k) _ _ * (unitIdem (k := k) _ _ * _) = _
      rw [← mul_assoc, unitIdem_mul_self, (unitIdem_mul_gen _ _).1]
      congr 1
      cases g with
      | idem j => exact congrArg Gen.idem (Subsingleton.elim _ _)
      | dot b j => exact congrArg₂ Gen.dot (Fin.ext (by simp [ix])) (Subsingleton.elim _ _)
      | cross c j => exact congrArg₂ Gen.cross (Fin.ext (by simp [cx])) (Subsingleton.elim _ _) }

/-- The parabolic inclusion `ι_{2i,i} : R(2i) ⊗ R(i) → R(3i)`, i.e. `NH_2 ⊗ NH_1 → NH_3` over
`ℚ`, for the quiver with one vertex `i` (Khovanov–Lauda, *A diagrammatic approach to
categorification of quantum groups I*, §2.6): a dot or crossing of `NH_2` stays on strands `1, 2`,
the dot of `NH_1` moves to strand `3`, and `ι(1 ⊗ 1) = 1_{iii}`. -/
def nhParabolic :
    (⊥ : SimpleGraph (Fin 1)).KlrParabolicInclusion ℚ (Finsupp.single 0 2) (Finsupp.single 0 1)
      (Finsupp.single 0 3) (by rw [← Finsupp.single_add]) :=
  klrParabolicOneVertex _ _ _ _

end QT.Witnesses.RepresentationTheory.Categorification.KLR.Grothendieck
