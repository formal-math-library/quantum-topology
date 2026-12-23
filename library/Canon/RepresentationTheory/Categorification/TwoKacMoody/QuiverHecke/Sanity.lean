import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke
import Canon.Algebra.QuiverHeckeAlgebra.Sanity

/-!
# Tests for the presentation of the quiver Hecke algebra `H_n(Q)`

The relations `QuiverHecke.Rel Q` and the algebra `QuiverHecke.algebra Q n` that they present
inside the algebra with a unit `QuiverHecke.Hull Q n ∅`.

* The strands of a crossing and its transposition.
* The relations in the algebra with a unit, in the forms in which they are used: orthogonal
  idempotents, commuting dots, the relation of the nil Hecke algebra with its two signs for
  strands of the same colour, dots sliding through crossings of different colours, the double
  crossing for a zero, a constant and a linear entry of `Q`, distant crossings, the braid
  relation when the outer colours differ, and the identity from the proof of Rouquier's
  Theorem 3.7.
* The universal property of the algebra with a unit, also with extra relations, and of
  `algebra Q n` among the algebras without unit.
* `algebra Q n` holds the generators and not `1`, and with `1` it spans the algebra with a
  unit; it has a unit when `I` is finite, none for one strand and infinite `I`, and it is `k`
  without strands.
* The presentation is that of `QuiverHeckeAlgebra`: the two algebras with a unit are isomorphic
  by a map that exchanges the generators and the two subalgebras.
* An example with three strands and two colours joined by an arrow, acting on a module of rank
  `3`, where the right sides of the quadratic and of the braid relation are computed.
-/
noncomputable section

namespace QuiverHecke.Sanity

open QuiverHeckeAlgebra (Envelope toTwin ofTwin twoColours threeStrands)

open MvPolynomial (X C)

variable {k : Type*} [CommRing k] {I : Type*} {n : ℕ}

section Strands

/-- The transposition of a crossing sends its left strand to its right strand. -/
theorem sw_apply_lft (i : Fin (n - 1)) : sw i (lft i) = rgt i :=
  Equiv.swap_apply_left _ _

/-- The transposition of a crossing sends its right strand to its left strand. -/
theorem sw_apply_rgt (i : Fin (n - 1)) : sw i (rgt i) = lft i :=
  Equiv.swap_apply_right _ _

/-- The transposition of a crossing fixes the other strands. -/
theorem sw_apply_of_ne (i : Fin (n - 1)) (a : Fin n) (h₁ : a ≠ lft i) (h₂ : a ≠ rgt i) :
    sw i a = a :=
  Equiv.swap_apply_of_ne_of_ne h₁ h₂

/-- The right strand of a crossing is the one after its left strand. -/
theorem rgt_val (i : Fin (n - 1)) : (rgt i : ℕ) = (lft i : ℕ) + 1 :=
  rfl

/-- On three strands the two crossings exchange the strands `0`, `1` and `1`, `2`. -/
theorem sw_three : sw (n := 3) 0 = Equiv.swap 0 1 ∧ sw (n := 3) 1 = Equiv.swap 1 2 :=
  ⟨rfl, rfl⟩

/-- The transposition of a crossing is not the identity. -/
theorem sw_ne_one (i : Fin (n - 1)) : sw i ≠ 1 := fun h => by
  have h₁ := congrArg (fun σ : Equiv.Perm (Fin n) => (σ (lft i) : ℕ)) h
  simp only [sw_apply_lft, rgt_val, Equiv.Perm.coe_one, id_eq] at h₁
  omega

/-- Exchanging two neighbours of the same colour does not change a sequence. -/
theorem comp_sw_of_eq (i : Fin (n - 1)) (ν : Fin n → I) (h : ν (lft i) = ν (rgt i)) :
    ν ∘ sw i = ν :=
  QuiverHeckeAlgebra.comp_swap_of_eq i ν h

end Strands

variable (Q : Matrix I I (MvPolynomial (Fin 2) k))

section Relations

/-- A relation holds between the classes of its two sides in the algebra with a unit. -/
theorem mk_eq_of_rel {p q : FreeAlgebra k (Gen I n)} (h : Rel Q p q) :
    RingQuot.mkAlgHom k (fun a b => Rel Q a b ∨ a ∈ (∅ : Set _) ∧ b = 0) p =
      RingQuot.mkAlgHom k _ q :=
  RingQuot.mkAlgHom_rel k (Or.inl h)

/-- The `1_ν` are orthogonal idempotents. -/
theorem idem_mul_idem [DecidableEq I] (ν ν' : Fin n → I) :
    Hull.gen Q n ∅ (.idem ν) * Hull.gen Q n ∅ (.idem ν') =
      if ν = ν' then Hull.gen Q n ∅ (.idem ν) else 0 := by
  have h := mk_eq_of_rel Q (Rel.idem (Q := Q) ν ν')
  split_ifs with hν
  · simpa [hν, Hull.gen] using h
  · simpa [hν, Hull.gen] using h

/-- A crossing goes from `ν` to `ν ∘ sw i`, and a dot from `ν` to `ν`. -/
theorem cross_eq_and_dot_eq (i : Fin (n - 1)) (a : Fin n) (ν : Fin n → I) :
    Hull.gen Q n ∅ (.cross i ν) =
        Hull.gen Q n ∅ (.idem (ν ∘ sw i)) * Hull.gen Q n ∅ (.cross i ν) *
          Hull.gen Q n ∅ (.idem ν) ∧
      Hull.gen Q n ∅ (.dot a ν) =
        Hull.gen Q n ∅ (.idem ν) * Hull.gen Q n ∅ (.dot a ν) * Hull.gen Q n ∅ (.idem ν) :=
  ⟨by simpa [Hull.gen] using mk_eq_of_rel Q (Rel.cross (Q := Q) i ν),
    by simpa [Hull.gen] using mk_eq_of_rel Q (Rel.dot (Q := Q) a ν)⟩

/-- The dots on one sequence commute. -/
theorem dot_mul_dot (a b : Fin n) (ν : Fin n → I) :
    Hull.gen Q n ∅ (.dot a ν) * Hull.gen Q n ∅ (.dot b ν) =
      Hull.gen Q n ∅ (.dot b ν) * Hull.gen Q n ∅ (.dot a ν) := by
  simpa [Hull.gen] using mk_eq_of_rel Q (Rel.dot_comm (Q := Q) a b ν)

/-- Crossings of disjoint pairs of strands commute. -/
theorem cross_mul_cross_of_far (i j : Fin (n - 1)) (ν : Fin n → I)
    (h : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    Hull.gen Q n ∅ (.cross i (ν ∘ sw j)) * Hull.gen Q n ∅ (.cross j ν) =
      Hull.gen Q n ∅ (.cross j (ν ∘ sw i)) * Hull.gen Q n ∅ (.cross i ν) := by
  simpa [Hull.gen] using mk_eq_of_rel Q (Rel.far (Q := Q) i j ν h)

/-- The relation of the nil Hecke algebra on two strands of the same colour, for the left one:
`τ x_i - x_{i+1} τ = -1_ν`. -/
theorem cross_mul_dot_lft (i : Fin (n - 1)) (ν : Fin n → I) (h : ν (lft i) = ν (rgt i)) :
    Hull.gen Q n ∅ (.cross i ν) * Hull.gen Q n ∅ (.dot (lft i) ν) -
        Hull.gen Q n ∅ (.dot (rgt i) ν) * Hull.gen Q n ∅ (.cross i ν) =
      -Hull.gen Q n ∅ (.idem ν) := by
  have h' := mk_eq_of_rel Q (Rel.mixed (Q := Q) i (lft i) ν)
  rw [if_pos h, if_pos rfl, comp_sw_of_eq i ν h, sw_apply_lft] at h'
  simpa [Hull.gen] using h'

/-- The relation of the nil Hecke algebra on two strands of the same colour, for the right one:
`τ x_{i+1} - x_i τ = 1_ν`. -/
theorem cross_mul_dot_rgt (i : Fin (n - 1)) (ν : Fin n → I) (h : ν (lft i) = ν (rgt i)) :
    Hull.gen Q n ∅ (.cross i ν) * Hull.gen Q n ∅ (.dot (rgt i) ν) -
        Hull.gen Q n ∅ (.dot (lft i) ν) * Hull.gen Q n ∅ (.cross i ν) =
      Hull.gen Q n ∅ (.idem ν) := by
  have h' := mk_eq_of_rel Q (Rel.mixed (Q := Q) i (rgt i) ν)
  have hne : rgt i ≠ lft i := fun h => (QuiverHeckeAlgebra.fst_ne_snd i) h.symm
  rw [if_pos h, if_neg hne, if_pos rfl, comp_sw_of_eq i ν h, sw_apply_rgt] at h'
  simpa [Hull.gen] using h'

/-- A dot slides through a crossing of two strands of different colours. -/
theorem cross_mul_dot_of_ne (i : Fin (n - 1)) (a : Fin n) (ν : Fin n → I)
    (h : ν (lft i) ≠ ν (rgt i)) :
    Hull.gen Q n ∅ (.cross i ν) * Hull.gen Q n ∅ (.dot a ν) =
      Hull.gen Q n ∅ (.dot (sw i a) (ν ∘ sw i)) * Hull.gen Q n ∅ (.cross i ν) := by
  have h' := mk_eq_of_rel Q (Rel.mixed (Q := Q) i a ν)
  rw [if_neg h] at h'
  exact sub_eq_zero.mp (by simpa [Hull.gen] using h')

/-- When the diagonal of `Q` is zero, the crossing of two strands of the same colour has square
zero. -/
theorem cross_mul_cross_of_eq (hQ : ∀ i, Q i i = 0) (i : Fin (n - 1)) (ν : Fin n → I)
    (h : ν (lft i) = ν (rgt i)) :
    Hull.gen Q n ∅ (.cross i ν) * Hull.gen Q n ∅ (.cross i ν) = 0 := by
  have h' := mk_eq_of_rel Q (Rel.quad (Q := Q) i ν)
  rw [comp_sw_of_eq i ν h, h, hQ] at h'
  simpa [Hull.gen, evalMul] using h'

/-- When `Q_{ν_i,ν_{i+1}}` is a constant `c`, the double crossing is `c` times `1_ν`. -/
theorem cross_mul_cross_of_C (i : Fin (n - 1)) (ν : Fin n → I) (c : k)
    (hQ : Q (ν (lft i)) (ν (rgt i)) = C c) :
    Hull.gen Q n ∅ (.cross i (ν ∘ sw i)) * Hull.gen Q n ∅ (.cross i ν) =
      c • Hull.gen Q n ∅ (.idem ν) := by
  have h' := mk_eq_of_rel Q (Rel.quad (Q := Q) i ν)
  rw [hQ, ← QuiverHeckeAlgebra.evalAt_eq_evalMul, QuiverHeckeAlgebra.evalAt_C] at h'
  simpa [Hull.gen] using h'

/-- When `Q_{ν_i,ν_{i+1}} = u - v`, the double crossing is `x_i - x_{i+1}`. -/
theorem cross_mul_cross_of_X_sub_X (i : Fin (n - 1)) (ν : Fin n → I)
    (hQ : Q (ν (lft i)) (ν (rgt i)) = X 0 - X 1) :
    Hull.gen Q n ∅ (.cross i (ν ∘ sw i)) * Hull.gen Q n ∅ (.cross i ν) =
      Hull.gen Q n ∅ (.dot (lft i) ν) - Hull.gen Q n ∅ (.dot (rgt i) ν) := by
  classical
  have h' := mk_eq_of_rel Q (Rel.quad (Q := Q) i ν)
  rw [hQ, ← QuiverHeckeAlgebra.evalAt_eq_evalMul, map_sub, QuiverHeckeAlgebra.evalAt_X_zero,
    QuiverHeckeAlgebra.evalAt_X_one] at h'
  have e : ∀ a, Hull.gen Q n ∅ (.dot a ν) * Hull.gen Q n ∅ (.idem ν) =
      Hull.gen Q n ∅ (.dot a ν) := fun a => by
    have h₁ := (cross_eq_and_dot_eq Q i a ν).2
    have h₂ := idem_mul_idem Q ν ν
    rw [if_pos rfl] at h₂
    nth_rewrite 1 [h₁]
    rw [mul_assoc, h₂, ← h₁]
  rw [← e (lft i), ← e (rgt i)]
  simpa [Hull.gen] using h'

/-- The identity in the proof of Rouquier's Theorem 3.7, from the two ways of reading
`τ_{i,ν} τ_{i,s_i(ν)} τ_{i,ν}`: a crossing carries `Q_{ν_i,ν_{i+1}}(x_i, x_{i+1})` on `ν` to
`Q_{ν_{i+1},ν_i}(x_i, x_{i+1})` on `s_i(ν)`. -/
theorem evalMul_mul_cross (i : Fin (n - 1)) (ν : Fin n → I) :
    evalMul (Q (ν (rgt i)) (ν (lft i)))
          ![Hull.gen Q n ∅ (.dot (lft i) (ν ∘ sw i)), Hull.gen Q n ∅ (.dot (rgt i) (ν ∘ sw i))]
          (Hull.gen Q n ∅ (.idem (ν ∘ sw i))) *
        Hull.gen Q n ∅ (.cross i ν) =
      Hull.gen Q n ∅ (.cross i ν) *
        evalMul (Q (ν (lft i)) (ν (rgt i)))
          ![Hull.gen Q n ∅ (.dot (lft i) ν), Hull.gen Q n ∅ (.dot (rgt i) ν)]
          (Hull.gen Q n ∅ (.idem ν)) := by
  have key : ∀ μ : Fin n → I,
      Hull.gen Q n ∅ (.cross i (μ ∘ sw i)) * Hull.gen Q n ∅ (.cross i μ) =
        evalMul (Q (μ (lft i)) (μ (rgt i)))
          ![Hull.gen Q n ∅ (.dot (lft i) μ), Hull.gen Q n ∅ (.dot (rgt i) μ)]
          (Hull.gen Q n ∅ (.idem μ)) := fun μ => by
    have h := mk_eq_of_rel Q (Rel.quad (Q := Q) i μ)
    rw [← QuiverHeckeAlgebra.evalAt_eq_evalMul, QuiverHeckeAlgebra.map_evalAt, map_mul] at h
    rw [← QuiverHeckeAlgebra.evalAt_eq_evalMul]
    exact h
  have hν : (ν ∘ sw i) ∘ sw i = ν := by
    funext a
    simp [sw]
  have h₁ := key (ν ∘ sw i)
  rw [hν, Function.comp_apply, Function.comp_apply, sw_apply_lft, sw_apply_rgt] at h₁
  rw [← h₁, ← key ν, mul_assoc]

/-- The braid relation holds when the outer strands have different colours. Here `j = i + 1`. -/
theorem braid_of_ne (i j : Fin (n - 1)) (ν : Fin n → I) (h : j.1 = i.1 + 1)
    (hν : ν (lft i) ≠ ν (rgt j)) :
    Hull.gen Q n ∅ (.cross j (ν ∘ sw j ∘ sw i)) * Hull.gen Q n ∅ (.cross i (ν ∘ sw j)) *
        Hull.gen Q n ∅ (.cross j ν) =
      Hull.gen Q n ∅ (.cross i (ν ∘ sw i ∘ sw j)) * Hull.gen Q n ∅ (.cross j (ν ∘ sw i)) *
        Hull.gen Q n ∅ (.cross i ν) := by
  have h' := mk_eq_of_rel Q (Rel.braid (Q := Q) i j ν h)
  rw [if_neg hν] at h'
  exact sub_eq_zero.mp (by simpa [Hull.gen] using h')

end Relations

section Universal

/-- The generators of the algebra with a unit satisfy the relations. -/
theorem lift_gen_eq_of_rel {p q : FreeAlgebra k (Gen I n)} (h : Rel Q p q) :
    FreeAlgebra.lift k (Hull.gen Q n ∅) p = FreeAlgebra.lift k (Hull.gen Q n ∅) q := by
  have key : FreeAlgebra.lift k (Hull.gen Q n ∅) = RingQuot.mkAlgHom k _ := by
    ext g
    simp [Hull.gen]
  rw [key]
  exact mk_eq_of_rel Q h

/-- The universal property of the algebra with a unit: elements `f g` of a `k`-algebra that
satisfy the relations are the images of the generators by exactly one homomorphism. -/
theorem existsUnique_algHom {A : Type*} [Ring A] [Algebra k A] (f : Gen I n → A)
    (hf : ∀ p q, Rel Q p q → FreeAlgebra.lift k f p = FreeAlgebra.lift k f q) :
    ∃! φ : Hull Q n ∅ →ₐ[k] A, ∀ g, φ (Hull.gen Q n ∅ g) = f g := by
  have hf' : ∀ ⦃p q⦄, (Rel Q p q ∨ p ∈ (∅ : Set (FreeAlgebra k (Gen I n))) ∧ q = 0) →
      FreeAlgebra.lift k f p = FreeAlgebra.lift k f q := by
    rintro p q (h | ⟨h, -⟩)
    · exact hf p q h
    · exact absurd h (Set.notMem_empty p)
  have hφ : ∀ g, RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, hf'⟩ (Hull.gen Q n ∅ g) = f g :=
    fun g => (RingQuot.liftAlgHom_mkAlgHom_apply k _ hf' (FreeAlgebra.ι k g)).trans
      (FreeAlgebra.lift_ι_apply f g)
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, hf'⟩, hφ, fun ψ hψ => ?_⟩
  apply RingQuot.ringQuot_ext'
  ext g
  exact (hψ g).trans (hφ g).symm

/-- With extra relations `r = 0` for `r ∈ R` the algebra with a unit is the quotient of the one
without them by the two-sided ideal of `R`: its homomorphisms are those of `Hull Q n ∅` that
vanish on `R`. -/
theorem existsUnique_algHom_quotient (R : Set (FreeAlgebra k (Gen I n))) {A : Type*} [Ring A]
    [Algebra k A] (f : Hull Q n ∅ →ₐ[k] A) (hf : ∀ r ∈ R, f (RingQuot.mkAlgHom k _ r) = 0) :
    ∃! φ : Hull Q n R →ₐ[k] A, ∀ g, φ (Hull.gen Q n R g) = f (Hull.gen Q n ∅ g) := by
  have hf' : ∀ ⦃p q⦄, (Rel Q p q ∨ p ∈ R ∧ q = 0) →
      f.comp (RingQuot.mkAlgHom k _) p = f.comp (RingQuot.mkAlgHom k _) q := by
    rintro p q (h | ⟨h, rfl⟩)
    · exact congrArg f (mk_eq_of_rel Q h)
    · rw [AlgHom.comp_apply, hf p h, map_zero]
  refine ⟨RingQuot.liftAlgHom k ⟨f.comp (RingQuot.mkAlgHom k _), hf'⟩,
    fun g => RingQuot.liftAlgHom_mkAlgHom_apply k _ hf' (FreeAlgebra.ι k g), fun ψ hψ => ?_⟩
  apply RingQuot.ringQuot_ext'
  ext g
  exact (hψ g).trans (RingQuot.liftAlgHom_mkAlgHom_apply k _ hf' (FreeAlgebra.ι k g)).symm

end Universal

section Twin

/-- The presentation is that of `QuiverHeckeAlgebra`: the two algebras with a unit are
isomorphic by a map that exchanges the generators of the same name and carries
`QuiverHeckeAlgebra Q n` onto `algebra Q n`. -/
theorem exists_algEquiv_envelope :
    ∃ φ : Envelope Q n ≃ₐ[k] Hull Q n ∅,
      (∀ g, φ (Envelope.gen Q g) = Hull.gen Q n ∅ (toTwin g)) ∧
        (QuiverHeckeAlgebra Q n).map (φ : Envelope Q n →ₐ[k] Hull Q n ∅) = algebra Q n :=
  QuiverHeckeAlgebra.exists_algEquiv_twin Q

/-- Elements of a `k`-algebra that satisfy the relations of `QuiverHeckeAlgebra` are the images
of the generators of the same name by a homomorphism from the algebra with a unit. -/
theorem exists_algHom_of_satisfies {A : Type*} [Ring A] [Algebra k A]
    (f : QuiverHeckeAlgebra.Generator I n → A) (hf : QuiverHeckeAlgebra.Satisfies Q f) :
    ∃ ρ : Hull Q n ∅ →ₐ[k] A, ∀ g, ρ (Hull.gen Q n ∅ g) = f (ofTwin g) := by
  obtain ⟨φ, hφ, -⟩ := exists_algEquiv_envelope Q (n := n)
  refine ⟨(RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, hf⟩ : Envelope Q n →ₐ[k] A).comp
    (φ.symm : Hull Q n ∅ →ₐ[k] Envelope Q n), fun g => ?_⟩
  have h : φ.symm (Hull.gen Q n ∅ g) = Envelope.gen Q (ofTwin g) := by
    rw [AlgEquiv.symm_apply_eq, hφ]
    cases g <;> rfl
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ hf (FreeAlgebra.ι k _)).trans
    (FreeAlgebra.lift_ι_apply f _)

end Twin

section Subalgebra

/-- The generators are in `algebra Q n`. -/
theorem gen_mem_algebra (g : Gen I n) : Hull.gen Q n ∅ g ∈ algebra Q n :=
  NonUnitalAlgebra.subset_adjoin k ⟨g, rfl⟩

/-- The unit of the algebra with a unit is not in `algebra Q n`: the presentation is one of
algebras without unit. -/
theorem one_notMem_algebra [Nontrivial k] : (1 : Hull Q n ∅) ∉ algebra Q n := by
  obtain ⟨φ, -, hmap⟩ := exists_algEquiv_envelope Q (n := n)
  intro h
  rw [← hmap] at h
  obtain ⟨x, hx, hx1⟩ := h
  have hx' : x = 1 := φ.injective (hx1.trans (map_one φ).symm)
  exact QuiverHeckeAlgebra.one_notMem Q (hx' ▸ hx)

/-- The algebra with a unit is `algebra Q n` with a unit adjoined: each of its elements is a
multiple of `1` plus an element of `algebra Q n`. -/
theorem exists_eq_algebraMap_add (z : Hull Q n ∅) :
    ∃ (c : k) (h : Hull Q n ∅), h ∈ algebra Q n ∧ z = algebraMap k (Hull Q n ∅) c + h := by
  obtain ⟨φ, -, hmap⟩ := exists_algEquiv_envelope Q (n := n)
  obtain ⟨c, h, hz⟩ := QuiverHeckeAlgebra.exists_eq_algebraMap_add Q (φ.symm z)
  refine ⟨c, φ h, ?_, ?_⟩
  · rw [← hmap]
    exact ⟨h, h.2, rfl⟩
  · have h' := congrArg φ hz
    rwa [AlgEquiv.apply_symm_apply, map_add, AlgEquiv.commutes] at h'

/-- Rouquier's Remark 3.5: when `I` is finite, the sum of the `1_ν` is a unit of
`algebra Q n`. -/
theorem sum_idem_mul [Fintype I] (h : Hull Q n ∅) (hh : h ∈ algebra Q n) :
    (∑ ν, Hull.gen Q n ∅ (.idem ν)) * h = h ∧ h * ∑ ν, Hull.gen Q n ∅ (.idem ν) = h := by
  obtain ⟨φ, hφ, hmap⟩ := exists_algEquiv_envelope Q (n := n)
  rw [← hmap] at hh
  obtain ⟨x, hx, rfl⟩ := hh
  have hsum : φ ((∑ ν, QuiverHeckeAlgebra.idem Q ν : QuiverHeckeAlgebra Q n) : Envelope Q n) =
      ∑ ν, Hull.gen Q n ∅ (.idem ν) := by
    rw [AddSubmonoidClass.coe_finsetSum, map_sum]
    exact Finset.sum_congr rfl fun ν _ => hφ _
  have h₁ := congrArg (fun y : QuiverHeckeAlgebra Q n => φ (y : Envelope Q n))
    (QuiverHeckeAlgebra.sum_idem_mul Q ⟨x, hx⟩)
  have h₂ := congrArg (fun y : QuiverHeckeAlgebra Q n => φ (y : Envelope Q n))
    (QuiverHeckeAlgebra.mul_sum_idem Q ⟨x, hx⟩)
  simp only [MulMemClass.coe_mul, map_mul, hsum] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- `algebra Q 1` has no unit when `I` is infinite: the algebra is not unitary in general. -/
theorem not_exists_left_unit [Infinite I] [Nontrivial k] :
    ¬∃ e ∈ algebra Q 1, ∀ h ∈ algebra Q 1, e * h = h := by
  rintro ⟨e, he, hunit⟩
  obtain ⟨φ, -, hmap⟩ := exists_algEquiv_envelope Q (n := 1)
  rw [← hmap] at he
  obtain ⟨x, hx, rfl⟩ := he
  refine QuiverHeckeAlgebra.not_exists_left_unit Q ⟨⟨x, hx⟩, fun h => Subtype.ext ?_⟩
  apply φ.injective
  rw [MulMemClass.coe_mul, map_mul]
  exact hunit (φ h) (hmap ▸ ⟨h, h.2, rfl⟩)

/-- The universal property of `algebra Q n` among the `k`-algebras without unit: elements `f g`
of such an algebra `B` that satisfy the relations, read in the algebra `B` with a unit
adjoined, are the images of the generators by exactly one homomorphism `algebra Q n → B`. -/
theorem existsUnique_nonUnitalAlgHom {B : Type*} [NonUnitalRing B] [Module k B]
    [IsScalarTower k B B] [SMulCommClass k B B] (f : Gen I n → B)
    (hf : ∀ p q, Rel Q p q → FreeAlgebra.lift k (fun g => (f g : Unitization k B)) p =
      FreeAlgebra.lift k (fun g => (f g : Unitization k B)) q) :
    ∃! φ : algebra Q n →ₙₐ[k] B, ∀ g, φ ⟨Hull.gen Q n ∅ g, gen_mem_algebra Q g⟩ = f g := by
  obtain ⟨L, hL, -⟩ := existsUnique_algHom Q _ hf
  have hfst : ∀ h ∈ algebra Q n, (L h).fst = 0 := by
    intro h hh
    induction hh using NonUnitalAlgebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [hL, Unitization.fst_inr]
    | add x y _ _ hx hy => rw [map_add, Unitization.fst_add, hx, hy, add_zero]
    | zero => rw [map_zero, Unitization.fst_zero]
    | mul x y _ _ hx hy => rw [map_mul, Unitization.fst_mul, hx, hy, mul_zero]
    | smul c x _ hx => rw [map_smul, Unitization.fst_smul, hx, smul_zero]
  refine ⟨{ toFun := fun h => (L h.1).snd
            map_smul' := fun c h => by simp
            map_zero' := by simp
            map_add' := fun x y => by simp
            map_mul' := fun x y => by simp [Unitization.snd_mul, hfst] }, fun g => ?_,
    fun ψ hψ => ?_⟩
  · change (L (Hull.gen Q n ∅ g)).snd = f g
    rw [hL, Unitization.snd_inr]
  · ext ⟨x, hx⟩
    change ψ ⟨x, hx⟩ = (L x).snd
    induction hx using NonUnitalAlgebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [hL, Unitization.snd_inr]
      exact hψ g
    | add x y hx hy px py =>
      have h : (⟨x + y, add_mem hx hy⟩ : algebra Q n) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [h, map_add, px, py, map_add, Unitization.snd_add]
    | zero =>
      have h : (⟨0, zero_mem _⟩ : algebra Q n) = 0 := rfl
      rw [h, map_zero, map_zero, Unitization.snd_zero]
    | mul x y hx hy px py =>
      have h : (⟨x * y, mul_mem hx hy⟩ : algebra Q n) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [h, map_mul, px, py, map_mul, Unitization.snd_mul, hfst x hx, hfst y hy, zero_smul,
        zero_smul, zero_add, zero_add]
    | smul c x hx px =>
      have h : (⟨c • x, SMulMemClass.smul_mem c hx⟩ : algebra Q n) = c • ⟨x, hx⟩ := rfl
      rw [h, map_smul, px, map_smul, Unitization.snd_smul]

/-- Without strands the algebra is the ring of scalars, `H_0(Q) = k`: a homomorphism to `k`
sends `1_∅` to `1`, and each element `h` of `algebra Q 0` is its value times `1_∅`. -/
theorem exists_algHom_zero :
    ∃ ρ : Hull Q 0 ∅ →ₐ[k] k, ρ (Hull.gen Q 0 ∅ (.idem ![])) = 1 ∧
      ∀ h ∈ algebra Q 0, h = ρ h • Hull.gen Q 0 ∅ (.idem ![]) := by
  classical
  obtain ⟨ρ, hρ, -⟩ := existsUnique_algHom Q (n := 0) (fun _ => (1 : k)) (by
    intro p q h
    cases h with
    | idem ν ν' => simp [Subsingleton.elim ν ν']
    | dot a ν => exact a.elim0
    | cross i ν => exact i.elim0
    | dot_comm a b ν => exact a.elim0
    | quad i ν => exact i.elim0
    | far i j ν h => exact i.elim0
    | braid i j ν h => exact i.elim0
    | mixed i a ν => exact i.elim0)
  refine ⟨ρ, hρ _, fun h hh => ?_⟩
  have hidem := idem_mul_idem Q (n := 0) ![] ![]
  rw [if_pos rfl] at hidem
  induction hh using NonUnitalAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rw [hρ, one_smul]
    cases g with
    | idem ν => rw [Subsingleton.elim ν ![]]
    | dot a ν => exact a.elim0
    | cross i ν => exact i.elim0
  | add x y _ _ hx hy => rw [map_add, add_smul, ← hx, ← hy]
  | zero => rw [map_zero, zero_smul]
  | mul x y _ _ hx hy =>
    nth_rewrite 1 [hx, hy]
    rw [smul_mul_smul_comm, hidem, map_mul]
  | smul c x _ hx => rw [map_smul, smul_assoc, ← hx]

open Polynomial in
/-- On one strand each `1_ν` is not zero and its dot is not nilpotent, whatever `Q` is: there is
a homomorphism to the polynomials with `1_ν₀ ↦ 1`, `x_{1,ν₀} ↦ X` and `1_ν ↦ 0` for the other
`ν`. -/
theorem exists_algHom_polynomial [DecidableEq I] (ν₀ : Fin 1 → I) :
    ∃ ρ : Hull Q 1 ∅ →ₐ[k] k[X], ρ (Hull.gen Q 1 ∅ (.idem ν₀)) = 1 ∧
      ρ (Hull.gen Q 1 ∅ (.dot 0 ν₀)) = Polynomial.X ∧
        ∀ ν, ν ≠ ν₀ → ρ (Hull.gen Q 1 ∅ (.idem ν)) = 0 := by
  obtain ⟨ρ, hρ⟩ := exists_algHom_of_satisfies Q _ (QuiverHeckeAlgebra.satisfies_polynomial Q ν₀)
  refine ⟨ρ, ?_, ?_, fun ν hν => ?_⟩
  · exact (hρ _).trans (if_pos rfl)
  · exact (hρ _).trans (if_pos rfl)
  · exact (hρ _).trans (if_neg hν)

end Subalgebra

section ThreeStrands

/-- An example with three strands and two colours joined by an arrow, `Q_{0,1} = u - v` and
`Q_{1,0} = v - u`: the algebra acts on a module of rank `3` by the matrices
`QuiverHeckeAlgebra.threeStrands`. -/
theorem exists_algHom_threeStrands :
    ∃ ρ : Hull (twoColours ℤ) 3 ∅ →ₐ[ℤ] Matrix (Fin 3) (Fin 3) ℤ,
      ∀ g, ρ (Hull.gen (twoColours ℤ) 3 ∅ g) = threeStrands (ofTwin g) :=
  exists_algHom_of_satisfies _ _ QuiverHeckeAlgebra.satisfies_threeStrands

/-- In the example `1_{(0,1,0)}` is not zero. -/
theorem idem_ne_zero : Hull.gen (twoColours ℤ) 3 ∅ (.idem ![0, 1, 0]) ≠ 0 := by
  obtain ⟨ρ, hρ⟩ := exists_algHom_threeStrands
  intro h
  have h' := congrArg ρ h
  rw [map_zero, hρ] at h'
  revert h'
  decide +kernel

/-- The braid relation computed in the example at `ν = (0, 1, 0)`: the divided difference of
`Q_{0,1} = u - v` is `1`, so the two sides differ by `1_ν`. -/
theorem braid_twoColours :
    Hull.gen (twoColours ℤ) 3 ∅ (.cross 1 ![0, 0, 1]) *
          Hull.gen (twoColours ℤ) 3 ∅ (.cross 0 ![0, 0, 1]) *
        Hull.gen (twoColours ℤ) 3 ∅ (.cross 1 ![0, 1, 0]) -
      Hull.gen (twoColours ℤ) 3 ∅ (.cross 0 ![1, 0, 0]) *
          Hull.gen (twoColours ℤ) 3 ∅ (.cross 1 ![1, 0, 0]) *
        Hull.gen (twoColours ℤ) 3 ∅ (.cross 0 ![0, 1, 0]) =
      Hull.gen (twoColours ℤ) 3 ∅ (.idem ![0, 1, 0]) := by
  obtain ⟨φ, hφ, -⟩ := exists_algEquiv_envelope (twoColours ℤ) (n := 3)
  have h := congrArg (fun y : QuiverHeckeAlgebra (twoColours ℤ) 3 => φ (y : Envelope _ 3))
    QuiverHeckeAlgebra.braid_twoColours
  simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, map_sub, map_mul,
    QuiverHeckeAlgebra.coe_cross, QuiverHeckeAlgebra.coe_idem, hφ] at h
  exact h

/-- In the example the braid relation does not hold: `τ_2 τ_1 τ_2 ≠ τ_1 τ_2 τ_1` on
`1_{(0,1,0)}`. -/
theorem braid_ne :
    Hull.gen (twoColours ℤ) 3 ∅ (.cross 1 ![0, 0, 1]) *
          Hull.gen (twoColours ℤ) 3 ∅ (.cross 0 ![0, 0, 1]) *
        Hull.gen (twoColours ℤ) 3 ∅ (.cross 1 ![0, 1, 0]) ≠
      Hull.gen (twoColours ℤ) 3 ∅ (.cross 0 ![1, 0, 0]) *
          Hull.gen (twoColours ℤ) 3 ∅ (.cross 1 ![1, 0, 0]) *
        Hull.gen (twoColours ℤ) 3 ∅ (.cross 0 ![0, 1, 0]) := by
  intro h
  apply idem_ne_zero
  rw [← braid_twoColours]
  exact sub_eq_zero.mpr h

/-- The quadratic relation computed in the example at `ν = (0, 0, 1)` for the last two strands,
of colours `0` and `1`: `τ_2 τ_2 = x_2 - x_3`, the value of `Q_{0,1} = u - v`. -/
theorem cross_mul_cross_twoColours :
    Hull.gen (twoColours ℤ) 3 ∅ (.cross 1 ![0, 1, 0]) *
        Hull.gen (twoColours ℤ) 3 ∅ (.cross 1 ![0, 0, 1]) =
      Hull.gen (twoColours ℤ) 3 ∅ (.dot 1 ![0, 0, 1]) -
        Hull.gen (twoColours ℤ) 3 ∅ (.dot 2 ![0, 0, 1]) := by
  obtain ⟨φ, hφ, -⟩ := exists_algEquiv_envelope (twoColours ℤ) (n := 3)
  have h := congrArg (fun y : QuiverHeckeAlgebra (twoColours ℤ) 3 => φ (y : Envelope _ 3))
    QuiverHeckeAlgebra.cross_mul_cross_twoColours
  simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, map_sub, map_mul,
    QuiverHeckeAlgebra.coe_cross, QuiverHeckeAlgebra.coe_dot, hφ] at h
  exact h

/-- In the example the two crossings of neighbouring pairs do not commute. -/
theorem cross_mul_cross_ne :
    Hull.gen (twoColours ℤ) 3 ∅ (.cross 1 ![0, 0, 1]) *
        Hull.gen (twoColours ℤ) 3 ∅ (.cross 0 ![0, 0, 1]) ≠
      Hull.gen (twoColours ℤ) 3 ∅ (.cross 0 ![0, 1, 0]) *
        Hull.gen (twoColours ℤ) 3 ∅ (.cross 1 ![0, 0, 1]) := by
  obtain ⟨ρ, hρ⟩ := exists_algHom_threeStrands
  intro h
  have h' := congrArg ρ h
  rw [map_mul, map_mul, hρ, hρ, hρ] at h'
  revert h'
  decide +kernel

end ThreeStrands

end QuiverHecke.Sanity

end
