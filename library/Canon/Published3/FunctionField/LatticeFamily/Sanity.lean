import Canon.Lemmas.AlgebraicSet.RatFuncPlaces
import Canon.Lemmas.Links3.FunctionField.Order
import Canon.Lemmas.Links3.FunctionField.Uniformizer
import Canon.Published3.FunctionField.Divisor
import Canon.Published3.FunctionField.LatticeFamily

/-!
# Tests of vector bundles as families of lattices

A basis of the generic fibre gives a trivial bundle, and a divisor gives a line bundle. The
functions on the projective line with simple poles anywhere are no bundle, nor are those with poles
of any order at infinity.
-/

namespace Published3.FunctionField.LatticeFamilySanity

open AlgebraicSet Module

section

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V]

/-- The lattice of a basis consists of the vectors with regular coordinates. -/
theorem mem_basisLattice_iff {ι : Type*} {b : Basis ι K V} {x : Place k K} {v : V} :
    v ∈ basisLattice b x ↔ ∀ i, b.repr v i ∈ x.ring :=
  Submodule.mem_iInf _

/-- The lattice of a basis is a module over the local ring of the place. -/
theorem smul_mem_basisLattice {ι : Type*} {b : Basis ι K V} {x : Place k K} {v : V} {f : K}
    (hf : f ∈ x.ring) (hv : v ∈ basisLattice b x) : f • v ∈ basisLattice b x := by
  refine mem_basisLattice_iff.2 fun i => ?_
  rw [map_smul]
  exact mul_mem hf (mem_basisLattice_iff.1 hv i)

/-- Any basis of the generic fibre gives a trivial bundle. -/
theorem isLatticeFamily_basisLattice {ι : Type*} [Finite ι] (b : Basis ι K V) :
    IsLatticeFamily fun x : Place k K => basisLattice b x := by
  have := Fintype.ofFinite ι
  have h (x : Place k K) : basisLattice b x = basisLattice
      (b.reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm)) x := by
    ext v
    simp_rw [mem_basisLattice_iff, Basis.repr_reindex_apply]
    exact ((Equiv.forall_congr_left _).trans (Iff.of_eq rfl))
  exact ⟨fun x => ⟨_, h x⟩, _, .of_forall h⟩

private theorem eventually_mem_ring [Algebra.EssFiniteType k K] (hK : Algebra.trdeg k K = 1)
    (f : K) : ∀ᶠ x : Place k K in Filter.cofinite, f ∈ x.ring := by
  have : CurveField.IsCurveField k K := ⟨hK⟩
  exact Filter.eventually_cofinite.2 ((finite_support_ord f).subset fun x hx h0 =>
    hx (x.ord_nonneg_iff.1 h0.ge))

/-- On a curve every constant function is an adele of a vector bundle. -/
theorem const_mem_adeles [Algebra.EssFiniteType k K] (hK : Algebra.trdeg k K = 1)
    {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) (v : V) : (fun _ => v) ∈ adeles L := by
  obtain ⟨-, b, hb⟩ := hL
  have h := Filter.eventually_all.2 fun i => eventually_mem_ring (k := k) hK (b.repr v i)
  exact (hb.and h).mono fun x hx => hx.1 ▸ mem_basisLattice_iff.2 hx.2

/-- In a function field of one variable, two bases give the same lattices at almost all places, so
that any basis can be used for the condition there. -/
theorem eventually_basisLattice_eq [Algebra.EssFiniteType k K] (hK : Algebra.trdeg k K = 1)
    {ι : Type*} [Finite ι] (b b' : Basis ι K V) :
    ∀ᶠ x : Place k K in Filter.cofinite, basisLattice b x = basisLattice b' x := by
  have := Fintype.ofFinite ι
  have hle (b b' : Basis ι K V) :
      ∀ᶠ x : Place k K in Filter.cofinite, basisLattice b x ≤ basisLattice b' x := by
    have h := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      eventually_mem_ring (k := k) hK (b'.repr (b j) i)
    refine h.mono fun x hx v hv => mem_basisLattice_iff.2 fun i => ?_
    rw [← b.sum_repr v, map_sum, Finsupp.finsetSum_apply]
    refine sum_mem fun j _ => ?_
    rw [map_smul]
    exact mul_mem (mem_basisLattice_iff.1 hv j) (hx i j)
  exact (hle b b').mp ((hle b' b).mono fun x h h' => le_antisymm h' h)

/-- A bundle of rank at least one does not contain all vectors of the generic fibre at a place. -/
theorem not_isLatticeFamily_of_eq_top [Nontrivial V] {L : Place k K → Submodule k V} {x : Place k K}
    (h : L x = ⊤) : ¬ IsLatticeFamily L := by
  rintro ⟨hL, -⟩
  obtain ⟨b, hb⟩ := hL x
  obtain ⟨f, hf⟩ := x.exists_notMem_ring
  obtain ⟨i⟩ := b.index_nonempty
  have h1 : f • b i ∈ basisLattice b x := by
    rw [← hb, h]
    trivial
  have h2 := mem_basisLattice_iff.1 h1 i
  rw [map_smul, Basis.repr_self, Finsupp.smul_single_one, Finsupp.single_eq_same] at h2
  exact hf h2

/-- A rational function gives a lattice in the field. -/
theorem exists_mem_basisLattice_iff {f : K} (hf : f ≠ 0) :
    ∃ b : Basis (Fin (finrank K K)) K K, ∀ (x : Place k K) (g : K),
      g ∈ basisLattice b x ↔ f * g ∈ x.ring := by
  refine ⟨((Basis.singleton (Fin 1) K).isUnitSMul fun _ => (inv_ne_zero hf).isUnit).reindex
    (finCongr (finrank_self K).symm), fun x g => ?_⟩
  have : Nonempty (Fin (finrank K K)) := by
    rw [finrank_self]
    infer_instance
  simp_rw [mem_basisLattice_iff, Basis.repr_reindex_apply, Basis.repr_isUnitSMul,
    Basis.singleton_repr, forall_const, Units.smul_def, Units.val_inv_eq_inv_val,
    IsUnit.unit_spec, inv_inv, smul_eq_mul]

/-- A divisor gives a line bundle. -/
theorem isLatticeFamily_divisorLattice (D : Place k K →₀ ℤ) :
    IsLatticeFamily (divisorLattice D) := by
  have h (x : Place k K) {f : K} (hf : f ≠ 0) (hfx : x.ord f = D x) (g : K) :
      g ∈ divisorLattice D x ↔ f * g ∈ x.ring := by
    rw [← x.ord_nonneg_iff]
    change g = 0 ∨ -D x ≤ x.ord g ↔ _
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    · rw [x.ord_mul hf hg, hfx, or_iff_right hg, neg_le_iff_add_nonneg']
  constructor
  · intro x
    obtain ⟨f, hf, hfx⟩ := x.exists_ord_eq (D x)
    obtain ⟨b, hb⟩ := exists_mem_basisLattice_iff (k := k) hf
    exact ⟨b, Submodule.ext fun g => (h x hf hfx g).trans (hb x g).symm⟩
  · obtain ⟨b, hb⟩ := exists_mem_basisLattice_iff (k := k) (one_ne_zero (α := K))
    refine ⟨b, Filter.eventually_cofinite.2 (D.hasFiniteSupport.subset fun x hx => ?_)⟩
    by_contra hD
    exact hx (Submodule.ext fun g => (h x one_ne_zero
      (x.ord_one.trans (Function.notMem_support.1 hD).symm) g).trans (hb x g).symm)

end

section ProjectiveLine

variable {k : Type*} [Field k]

/-- The rational functions with arbitrary poles at infinity are not a bundle on the projective
line. -/
theorem not_isLatticeFamily_update_top [DecidableEq (Place k (RatFunc k))] :
    ¬ IsLatticeFamily (Function.update (localRing (k := k) (K := RatFunc k)) (placeInfty k) ⊤) :=
  not_isLatticeFamily_of_eq_top (Function.update_self _ _ _)

/-- The rational functions with at most a simple pole at each place are not a bundle on the
projective line. -/
theorem not_isLatticeFamily_simplePoles :
    ¬ IsLatticeFamily fun x : Place k (RatFunc k) => divisorLattice (Finsupp.single x 1) x := by
  rintro ⟨-, b, hb⟩
  obtain ⟨i⟩ := b.index_nonempty
  obtain ⟨x, hx, h1⟩ := (hb.and (Filter.eventually_cofinite.2 (finite_setOf_notMem_ring
    (b i)))).exists
  obtain ⟨g, hg, hgx⟩ := x.exists_ord_eq (-1)
  have h3 : (g * (b i)⁻¹) • b i ∈ basisLattice b x := by
    rw [← hx, smul_eq_mul, inv_mul_cancel_right₀ (b.ne_zero i)]
    exact Or.inr (by rw [hgx, Finsupp.single_eq_same])
  have h4 := mem_basisLattice_iff.1 h3 i
  rw [map_smul, Basis.repr_self, Finsupp.smul_single_one, Finsupp.single_eq_same] at h4
  have h5 := x.ord_nonneg_iff.2 (mul_mem h4 h1)
  rw [inv_mul_cancel_right₀ (b.ne_zero i), hgx] at h5
  omega

end ProjectiveLine

end Published3.FunctionField.LatticeFamilySanity
