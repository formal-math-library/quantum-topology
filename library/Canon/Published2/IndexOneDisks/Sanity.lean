import Canon.Published2.IndexOneDisks
import Canon.Models.FloerAnalysis.SineBigonDifferential

/-!
# Tests for the rigid holomorphic disks between two generators

The coefficients of the differential `∂⁻` are the numbers modulo two of the disks with given
multiplicities; a disk has one family of multiplicities only; there is no disk for a path that is
not almost complex, and none from the crossing of a meridian and a longitude of the torus to itself,
where all classes have index zero; and for a meridian and a sine wave there is exactly one disk with
multiplicity zero at the basepoint.
-/

namespace Published2.IndexOneDisks.Sanity

open scoped Manifold
open HeegaardFloer

section General

/-- The number of elements of a finite disjoint union is the sum of the numbers of elements. -/
theorem natCard_sigma_eq_finsum {ι : Type*} {β : ι → Type*} [Finite (Σ i, β i)] :
    (Nat.card (Σ i, β i)) = ∑ᶠ i, Nat.card (β i) := by
  classical
  set s : Set ι := {i | Nonempty (β i)} with hs
  have hfin : s.Finite := by
    refine (Set.finite_range (Sigma.fst : (Σ i, β i) → ι)).subset ?_
    rintro i ⟨b⟩
    exact ⟨⟨i, b⟩, rfl⟩
  have hβ (i : ι) : Finite (β i) :=
    Finite.of_injective (fun b => (⟨i, b⟩ : Σ i, β i)) sigma_mk_injective
  have : Fintype s := hfin.fintype
  have e : (Σ i, β i) ≃ Σ i : s, β i :=
    { toFun := fun p => ⟨⟨p.1, ⟨p.2⟩⟩, p.2⟩
      invFun := fun p => ⟨p.1.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma, finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
  · exact (Finset.sum_subtype hfin.toFinset (fun i => hfin.mem_toFinset)
      fun i => Nat.card (β i)).symm
  · intro i hi
    rw [Set.Finite.coe_toFinset]
    by_contra h
    rw [hs, Set.mem_ofPred_eq, not_nonempty_iff] at h
    exact hi Nat.card_of_isEmpty

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} {a b : Fin d → Set S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {w : Fin l → S}

/-- The classes that the differential counts. -/
theorem natCard_disksOver {x y : SymmetricProductSpace S d} (k : Fin l → ℕ)
    [Finite (DisksOver a b J w x y k)] :
    (Nat.card (DisksOver a b J w x y k) : ZMod 2) =
      diskCount SymmetricProductSpace.mk a b J x y fun φ =>
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
          ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔ n = k i := by
  classical
  set C : Set (WhitneyClass (torus a) (torus b) x y) := {φ | IsIndexOneOver a b w k φ} with hC
  have h1 : Nat.card (DisksOver a b J w x y k) = ∑ᶠ φ, Set.indicator C (fun φ =>
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).ncard) φ := by
    rw [natCard_sigma_eq_finsum, ← finsum_mem_def C fun φ =>
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).ncard,
      ← finsum_set_coe_eq_finsum_mem]
    exact finsum_congr fun φ => Nat.card_coe_set_eq _
  have h2 : (Function.support (Set.indicator C fun φ =>
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).ncard)).Finite := by
    refine (Set.finite_range fun p : DisksOver a b J w x y k => p.1.1).subset fun φ hφ => ?_
    obtain ⟨h, h'⟩ := Set.indicator_apply_ne_zero.1 hφ
    obtain ⟨O, hO⟩ := Set.nonempty_of_ncard_ne_zero h'
    exact ⟨⟨⟨φ, h⟩, ⟨O, hO⟩⟩, rfl⟩
  rw [h1]
  refine ((Nat.castAddMonoidHom (ZMod 2)).map_finsum h2).trans (finsum_congr fun φ => ?_)
  by_cases h : φ ∈ C
  · rw [Set.indicator_of_mem h, if_pos]
    · rfl
    · exact ⟨(h.1 1).2 rfl, fun μ hμ => (h.1 μ).1 hμ, h.2⟩
  · rw [Set.indicator_of_notMem h, if_neg, map_zero]
    exact fun h' => h ⟨fun μ => ⟨h'.2.1 μ, fun e => e ▸ h'.1⟩, h'.2.2⟩

/-- The disks with given multiplicities are disks of Maslov index one. -/
def toDisks {x y : SymmetricProductSpace S d} {k : Fin l → ℕ} (p : DisksOver a b J w x y k) :
    Disks a b J x y :=
  ⟨⟨p.1.1, p.1.2.1⟩, p.2⟩

/-- A disk has one family of multiplicities only. -/
theorem eq_of_toDisks_eq {x y : SymmetricProductSpace S d} {k k' : Fin l → ℕ}
    {p : DisksOver a b J w x y k} {p' : DisksOver a b J w x y k'} (h : toDisks p = toDisks p') :
    k = k' := by
  have h1 : p.1.1 = p'.1.1 := congrArg (fun q : Disks a b J x y => q.1.1) h
  funext i
  have h2 := (p.1.2.2 i (k i)).2 rfl
  rw [h1] at h2
  exact_mod_cast (p'.1.2.2 i (k i)).1 h2

/-- A disk is determined by itself. -/
theorem toDisks_injective {x y : SymmetricProductSpace S d} {k : Fin l → ℕ} :
    Function.Injective (toDisks : DisksOver a b J w x y k → Disks a b J x y) := by
  rintro ⟨⟨φ, h⟩, O⟩ ⟨⟨φ', h'⟩, O'⟩ e
  obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 e
  obtain rfl : φ = φ' := congrArg Subtype.val e1
  obtain rfl := eq_of_heq e2
  rfl

/-- **The differential.** If finitely many disks of index one leave the generator `x`, then the
coefficient of `U^k y` in `∂⁻ x` is the number modulo two of the disks from `x` to `y` with
multiplicities `k`. -/
theorem coeff_minusDifferential (x y : ↥(torus a ∩ torus b)) (k : Fin l →₀ ℕ)
    [Finite (Σ y : ↥(torus a ∩ torus b), Disks a b J x.1 y.1)] :
    MvPolynomial.coeff k (minusDifferential a b w J (Finsupp.single x 1) y) =
      (Nat.card (DisksOver a b J w x.1 y.1 k) : ZMod 2) := by
  classical
  have hfin (y : ↥(torus a ∩ torus b)) : Finite (Disks a b J x.1 y.1) :=
    Finite.of_injective (Sigma.mk (β := fun y : ↥(torus a ∩ torus b) => Disks a b J x.1 y.1) y)
      sigma_mk_injective
  have hfin' (y : ↥(torus a ∩ torus b)) (k : Fin l → ℕ) : Finite (DisksOver a b J w x.1 y.1 k) :=
    Finite.of_injective _ toDisks_injective
  set c : ↥(torus a ∩ torus b) → (Fin l →₀ ℕ) → ZMod 2 := fun y k =>
    (Nat.card (DisksOver a b J w x.1 y.1 k) : ZMod 2) with hc
  have hne {y : ↥(torus a ∩ torus b)} {k : Fin l →₀ ℕ} (h : c y k ≠ 0) :
      Nonempty (DisksOver a b J w x.1 y.1 k) := by
    by_contra h'
    rw [not_nonempty_iff] at h'
    exact h (by simp [hc])
  have h1 : minusDifferential a b w J (Finsupp.single x 1) =
      ∑ᶠ y, Finsupp.single y (∑ᶠ k, MvPolynomial.monomial k (c y k)) := by
    have h0 : minusDifferential a b w J =
        Finsupp.linearCombination (MvPolynomial (Fin l) (ZMod 2)) fun x : ↥(torus a ∩ torus b) =>
          ∑ᶠ y : ↥(torus a ∩ torus b), Finsupp.single y
            (∑ᶠ k : Fin l →₀ ℕ, MvPolynomial.monomial k
              (diskCount SymmetricProductSpace.mk a b J x.1 y.1 fun φ =>
                (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
                  ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔
                    n = k i)) := rfl
    rw [h0, Finsupp.linearCombination_single, one_smul]
    refine finsum_congr fun y => congrArg _ (finsum_congr fun k => congrArg _ ?_)
    have := hfin' y k
    exact (natCard_disksOver (w := w) (k : Fin l → ℕ)).symm
  have h2 (y : ↥(torus a ∩ torus b)) :
      (Function.support fun k => MvPolynomial.monomial k (c y k)).Finite := by
    have h3 : (Set.range fun k : {k : Fin l →₀ ℕ // c y k ≠ 0} =>
        toDisks (hne k.2).some).Finite := Set.toFinite _
    have h4 : Function.Injective fun k : {k : Fin l →₀ ℕ // c y k ≠ 0} =>
        toDisks (hne k.2).some := fun k k' h =>
      Subtype.ext (DFunLike.coe_injective (eq_of_toDisks_eq h))
    have h5 : Finite {k : Fin l →₀ ℕ // c y k ≠ 0} := (Set.finite_range_iff h4).1 h3
    have h6 : {k | c y k ≠ 0}.Finite := h5
    refine h6.subset fun k hk h => hk ?_
    show MvPolynomial.monomial k (c y k) = 0
    rw [h, map_zero]
  have h3 : (Function.support fun y =>
      Finsupp.single y (∑ᶠ k, MvPolynomial.monomial k (c y k))).Finite := by
    refine (Set.finite_range (Sigma.fst :
      (Σ y : ↥(torus a ∩ torus b), Disks a b J x.1 y.1) → _)).subset fun y hy => ?_
    by_contra h
    refine hy ?_
    show Finsupp.single y (∑ᶠ k, MvPolynomial.monomial k (c y k)) = 0
    rw [finsum_eq_zero_of_forall_eq_zero, Finsupp.single_zero]
    intro k
    by_contra h'
    have h6 : c y k ≠ 0 := fun h6 => h' (by rw [h6, map_zero])
    exact h ⟨⟨y, toDisks (hne h6).some⟩, rfl⟩
  rw [h1, ← Finsupp.applyAddHom_apply, AddMonoidHom.map_finsum _ h3, finsum_eq_single _ y]
  · rw [Finsupp.applyAddHom_apply, Finsupp.single_eq_same, ← MvPolynomial.coeffAddMonoidHom_apply,
      AddMonoidHom.map_finsum _ (h2 y), finsum_eq_single _ k]
    · exact MvPolynomial.coeff_monomial k k _ |>.trans (if_pos rfl)
    · exact fun k' hk' => (MvPolynomial.coeff_monomial k k' _).trans (if_neg hk')
  · exact fun y' hy' => Finsupp.single_eq_of_ne hy'.symm

/-- With multiplicity zero at all basepoints these are the classes of the hat complex: index one and
no basepoint met. -/
theorem isIndexOneOver_zero_iff {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus a) (torus b) x y} :
    IsIndexOneOver a b w (fun _ => 0) φ ↔ IsIndexOne a b φ ∧ FloerAnalysis.IsWFree a b w φ :=
  Iff.rfl

/-- There are no disks for a family of endomorphisms that are no complex structures. -/
theorem isEmpty_disks_of_not_isAlmostComplexPath (hJ : ¬ IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (x y : SymmetricProductSpace S d) : IsEmpty (Disks a b J x y) :=
  ⟨fun p => by
    obtain ⟨u, ⟨h, -⟩, -⟩ := p.2.2
    exact hJ h⟩

end General

/-! ### Curves on the torus -/

section Cross

variable (c c' : Circle)
  (x y : ↥(torus (TorusModel.meridian c) ∩ torus (TorusModel.longitude c')))

/-- On the torus with a meridian and a longitude no class of disks has Maslov index one: all have
index zero. -/
theorem not_isIndexOne_meridian_longitude
    (φ : WhitneyClass (torus (TorusModel.meridian c)) (torus (TorusModel.longitude c')) x.1 y.1) :
    ¬ IsIndexOne (TorusModel.meridian c) (TorusModel.longitude c') φ := fun h => by
  have h1 := (TorusModel.isMaslovIndex_iff x.2 y.2 φ 1).1 ((h 1).2 rfl)
  norm_num at h1

/-- Nor has one index one and given multiplicities. -/
theorem not_isIndexOneOver_meridian_longitude (l : ℕ) (w : Fin l → AngleTorus) (k : Fin l → ℕ)
    (φ : WhitneyClass (torus (TorusModel.meridian c)) (torus (TorusModel.longitude c')) x.1 y.1) :
    ¬ IsIndexOneOver (TorusModel.meridian c) (TorusModel.longitude c') w k φ :=
  fun h => not_isIndexOne_meridian_longitude c c' x y φ h.1

variable (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)

/-- **No disk.** So there is no disk of Maslov index one, for any path of endomorphisms. -/
theorem isEmpty_disks_meridian_longitude :
    IsEmpty (Disks (TorusModel.meridian c) (TorusModel.longitude c') J x.1 y.1) :=
  ⟨fun p => not_isIndexOne_meridian_longitude c c' x y p.1.1 p.1.2⟩

/-- Hence there is none with any multiplicities at any basepoints. -/
theorem isEmpty_disksOver_meridian_longitude (l : ℕ) (w : Fin l → AngleTorus) (k : Fin l → ℕ) :
    IsEmpty (DisksOver (TorusModel.meridian c) (TorusModel.longitude c') J w x.1 y.1 k) :=
  ⟨fun p => (isEmpty_disks_meridian_longitude c c' x y J).false (toDisks p)⟩

end Cross

open FloerAnalysis FloerAnalysis.SineBigon

/-- On the torus with a meridian and a sine wave and a basepoint in one of their two bigons, the
class of the other bigon has Maslov index one and multiplicity zero at the basepoint, not one. -/
theorem isIndexOneOver_bigonClass_iff (k : ℕ) :
    IsIndexOneOver (Set.range ∘ diagram.lower) (Set.range ∘ diagram.upper) diagram.w (fun _ => k)
      bigonClass ↔ k = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ ⟨isMaslovIndex_bigonClass_iff,
    fun _ n => hasClassMultiplicity_bigonClass_iff n⟩⟩
  exact_mod_cast (hasClassMultiplicity_bigonClass_iff k).1 ((h.2 0 k).2 rfl)

/-- **One disk.** For these curves there is exactly one holomorphic disk of Maslov index one that
has multiplicity zero at the basepoint, from the one crossing to the other: the bigon. -/
theorem natCard_disksOver_sineBigon :
    Nat.card (DisksOver (Set.range ∘ diagram.lower) (Set.range ∘ diagram.upper)
      (complexStructurePath (SymmetricProductSpace diagram.Surface diagram.d)) diagram.w
      startGenerator.1 finishGenerator.1 fun _ => 0) = 1 := by
  refine Eq.trans ?_ ncard_unparametrizedModuli_bigonClass
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_congr (Equiv.ofBijective (fun O => ⟨⟨bigonClass, isMaslovIndex_bigonClass_iff,
    fun _ n => hasClassMultiplicity_bigonClass_iff n⟩, O⟩) ⟨fun O O' h => ?_, ?_⟩)).symm
  · exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
  · rintro ⟨⟨φ, h, h'⟩, O⟩
    obtain rfl : φ = bigonClass := eq_bigonClass_of_mem_unparametrizedModuli ((h' 0 0).2 rfl) O.2
    exact ⟨O, rfl⟩

end Published2.IndexOneDisks.Sanity
